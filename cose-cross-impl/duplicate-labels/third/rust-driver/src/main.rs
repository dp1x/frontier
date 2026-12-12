//! Minimal offline driver for the pinned `coset` 0.4.2 crate.
//!
//! Input:  one `<fixture_id><TAB><message_hex>` per stdin line.
//! Output: one JSON object per line with raw-ciborium observations, coset
//!         decode observations, and coset signature-verification observations.
//!
//! Cryptography is supplied by `ed25519-dalek` through the verifier closure
//! required by `CoseSign1::verify_signature`; coset itself has no key store.

use ciborium::Value;
use coset::{AsCborValue, CoseSign1, TaggedCborSerializable};
use ed25519_dalek::{Signature, Verifier, VerifyingKey};
use std::io::{self, BufRead, Write};

const DRIVER_VERSION: &str = "coset-driver/0.1.0";
const PUB: [u8; 32] = [
    0xd7, 0x5a, 0x98, 0x01, 0x82, 0xb1, 0x0a, 0xb7, 0xd5, 0x4b, 0xfe, 0xd3, 0xc9, 0x64, 0x07,
    0x3a, 0x0e, 0xe1, 0x72, 0xf3, 0xda, 0xa6, 0x23, 0x25, 0xaf, 0x02, 0x1a, 0x68, 0xf7, 0x07,
    0x51, 0x1a,
];

fn to_hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        out.push(DIGITS[(byte >> 4) as usize] as char);
        out.push(DIGITS[(byte & 0x0f) as usize] as char);
    }
    out
}

fn from_hex(text: &str) -> Result<Vec<u8>, String> {
    if text.len() % 2 != 0 {
        return Err(format!("odd hex length {}", text.len()));
    }
    let bytes = text.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for pair in bytes.chunks(2) {
        let hi = (pair[0] as char).to_digit(16).ok_or_else(|| format!("bad hex byte {:?}", pair[0]))?;
        let lo = (pair[1] as char).to_digit(16).ok_or_else(|| format!("bad hex byte {:?}", pair[1]))?;
        out.push(((hi << 4) | lo) as u8);
    }
    Ok(out)
}

fn json_string(value: &str) -> String {
    let mut out = String::with_capacity(value.len() + 2);
    out.push('"');
    for ch in value.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn json_bool(value: Option<bool>) -> String {
    match value {
        Some(true) => "true".to_owned(),
        Some(false) => "false".to_owned(),
        None => "null".to_owned(),
    }
}

fn map_pairs(value: &Value) -> Option<&Vec<(Value, Value)>> {
    if let Value::Map(pairs) = value {
        Some(pairs)
    } else {
        None
    }
}

fn duplicate_keys(pairs: &[(Value, Value)]) -> usize {
    let mut seen: Vec<&Value> = Vec::new();
    let mut count = 0usize;
    for (key, _) in pairs {
        if seen.iter().any(|old| *old == key) {
            count += 1;
        } else {
            seen.push(key);
        }
    }
    count
}

fn map_info(value: Option<&Value>) -> (String, usize, usize) {
    match value.and_then(map_pairs) {
        Some(pairs) => (
            "map".to_owned(),
            pairs.len(),
            duplicate_keys(pairs),
        ),
        None => ("not_map".to_owned(), 0, 0),
    }
}

fn header_entry_count(header: &coset::Header) -> i64 {
    match header.clone().to_cbor_value() {
        Ok(Value::Map(pairs)) => pairs.len() as i64,
        _ => -1,
    }
}

fn run_one(id: &str, message: &[u8]) -> String {
    // Layer 1: raw CBOR via ciborium, before COSE semantics.
    let mut cbor_error = String::new();
    let mut outer_shape = "not_parsed".to_owned();
    let mut protected_info = ("not_parsed".to_owned(), 0usize, 0usize);
    let mut unprotected_info = ("not_parsed".to_owned(), 0usize, 0usize);
    let parsed: Result<Value, _> = ciborium::de::from_reader(&mut io::Cursor::new(message));
    let cbor_ok = match parsed {
        Ok(Value::Tag(tag, inner)) => {
            outer_shape = format!("tag{}_array{}", tag, match &*inner {
                Value::Array(items) => items.len() as i64,
                _ => -1i64,
            });
            if let Value::Array(items) = &*inner {
                let protected = if let Some(Value::Bytes(bytes)) = items.first() {
                    if bytes.is_empty() {
                        ("empty_bstr".to_owned(), 0, 0)
                    } else {
                        let nested = ciborium::de::from_reader::<Value, _>(&mut io::Cursor::new(bytes));
                        match nested {
                            Ok(value) => map_info(Some(&value)),
                            Err(err) => (format!("nested_error:{}", err), 0, 0),
                        }
                    }
                } else {
                    ("not_bstr".to_owned(), 0, 0)
                };
                protected_info = protected;
                unprotected_info = map_info(items.get(1));
            }
            true
        }
        Ok(other) => {
            outer_shape = format!("not_tag:{}", match other {
                Value::Array(_) => "array",
                Value::Map(_) => "map",
                Value::Bytes(_) => "bstr",
                Value::Text(_) => "tstr",
                Value::Integer(_) => "integer",
                _ => "other",
            });
            true
        }
        Err(err) => {
            cbor_error = err.to_string();
            false
        }
    };

    // Layer 2: COSE decode and signature verification via coset.
    let decoded = <CoseSign1 as TaggedCborSerializable>::from_tagged_slice(message);
    let mut decode_ok = false;
    let mut decode_error = String::new();
    let mut phdr_entries = -1i64;
    let mut uhdr_entries = -1i64;
    let mut phdr_alg = String::new();
    let mut uhdr_alg = String::new();
    let mut tbs_hex = String::new();
    let mut verify_ok = None;
    let mut verify_error = String::new();

    match decoded {
        Ok(sign1) => {
            decode_ok = true;
            phdr_entries = header_entry_count(&sign1.protected.header);
            uhdr_entries = header_entry_count(&sign1.unprotected);
            phdr_alg = format!("{:?}", sign1.protected.header.alg);
            uhdr_alg = format!("{:?}", sign1.unprotected.alg);
            tbs_hex = to_hex(&sign1.tbs_data(&[]));
            let key = VerifyingKey::from_bytes(&PUB).expect("fixed test public key");
            let result = sign1.verify_signature(&[], |signature, data| {
                let parsed_signature = Signature::from_slice(signature)
                    .map_err(|err| format!("signature_parse:{}", err))?;
                key.verify(data, &parsed_signature)
                    .map_err(|err| format!("ed25519_verify:{}", err))
            });
            match result {
                Ok(()) => verify_ok = Some(true),
                Err(err) => {
                    verify_ok = Some(false);
                    verify_error = err;
                }
            }
        }
        Err(err) => decode_error = format!("{:?}", err),
    }

    format!(
        concat!(
            "{{\"driver\":{},\"fixture_id\":{},",
            "\"cbor_ok\":{},\"cbor_error\":{},\"cbor_outer_shape\":{},",
            "\"cbor_protected_kind\":{},\"cbor_protected_pairs\":{},",
            "\"cbor_protected_duplicate_keys\":{},",
            "\"cbor_unprotected_kind\":{},\"cbor_unprotected_pairs\":{},",
            "\"cbor_unprotected_duplicate_keys\":{},",
            "\"coset_decode_ok\":{},\"coset_decode_error\":{},",
            "\"coset_protected_entries\":{},\"coset_unprotected_entries\":{},",
            "\"coset_protected_alg\":{},\"coset_unprotected_alg\":{},",
            "\"coset_tbs_hex\":{},\"coset_verify_ok\":{},\"coset_verify_error\":{}}}"
        ),
        json_string(DRIVER_VERSION),
        json_string(id),
        cbor_ok,
        json_string(&cbor_error),
        json_string(&outer_shape),
        json_string(&protected_info.0),
        protected_info.1,
        protected_info.2,
        json_string(&unprotected_info.0),
        unprotected_info.1,
        unprotected_info.2,
        decode_ok,
        json_string(&decode_error),
        phdr_entries,
        uhdr_entries,
        json_string(&phdr_alg),
        json_string(&uhdr_alg),
        json_string(&tbs_hex),
        json_bool(verify_ok),
        json_string(&verify_error),
    )
}

fn main() -> io::Result<()> {
    let mut failures = 0usize;
    let stdout = io::stdout();
    let mut out = stdout.lock();
    for line in io::stdin().lock().lines() {
        let line = line?;
        if line.trim().is_empty() {
            continue;
        }
        let mut parts = line.splitn(2, '\t');
        let id = parts.next().unwrap_or("");
        let hex = parts.next().unwrap_or("");
        match from_hex(hex) {
            Ok(message) => {
                writeln!(out, "{}", run_one(id, &message))?;
            }
            Err(err) => {
                eprintln!("{}: input error: {}", id, err);
                failures += 1;
            }
        }
    }
    if failures > 0 {
        std::process::exit(2);
    }
    Ok(())
}
