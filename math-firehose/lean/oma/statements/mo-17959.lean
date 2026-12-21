import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Effect on connectivity when partitioning a graph

Source: https://mathoverflow.net/questions/17959 (Opt, 2010).
Credit: @William7743

The author's clarification permits disconnected partition classes. Vertices and
classes have consecutive identifiers, and the input lists each undirected edge
once, in arbitrary order. Deleting a terminal destroys all surviving paths
between the terminals. A terminal retained when both terminals coincide has
the length-zero path to itself.

The question asks for a worst-case linear bound for the whole list. We use a
uniform deterministic word-RAM, with logarithmic word width and unit cost per
instruction, including each output word. The program receives only the raw
graph, class labels, and terminals. Its program and constants are fixed before
the instance is given.
-/

namespace OMA.S_mo_17959

/-- A finite simple graph with a partition into nonempty vertex classes.
The classes may be disconnected, as the author clarifies on MathOverflow. -/
structure GraphInput where
  n : ℕ
  k : ℕ
  s : Fin n
  t : Fin n
  color : Fin n → Fin k
  color_surjective : Function.Surjective color
  edges : List (Fin n × Fin n)
  edges_nodup : edges.Nodup
  edges_ordered : ∀ e ∈ edges, e.1 < e.2

/-- Interpret each listed edge as undirected. -/
def GraphInput.graph (input : GraphInput) : SimpleGraph (Fin input.n) where
  Adj u v := (u, v) ∈ input.edges ∨ (v, u) ∈ input.edges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h =>
    (lt_irrefl u) (input.edges_ordered (u, u) (h.elim id id))⟩

/-- The input graph is connected before any deletion. -/
def GraphInput.Connected (input : GraphInput) : Prop := input.graph.Connected

/-- Raw input words: vertex count, class count, edge count, the two endpoints,
the class labels in vertex order, and the two endpoints of each listed edge. -/
def GraphInput.serialize (input : GraphInput) : List ℕ :=
  [input.n, input.k, input.edges.length, input.s.val, input.t.val] ++
    (List.finRange input.n).map (fun v => (input.color v).val) ++
    input.edges.flatMap (fun e => [e.1.val, e.2.val])

/-- Vertices remaining after deleting a whole class. -/
def GraphInput.remaining (input : GraphInput) (c : Fin input.k) : Set (Fin input.n) :=
  {v | input.color v ≠ c}

/-- A surviving path requires both endpoints to remain. If they coincide, a
length-zero path suffices. -/
def GraphInput.survives (input : GraphInput) (c : Fin input.k) : Prop :=
  ∃ (hs : input.s ∈ input.remaining c) (ht : input.t ∈ input.remaining c),
    (input.graph.induce (input.remaining c)).Reachable ⟨input.s, hs⟩ ⟨input.t, ht⟩

/-- The answer lists exactly the class labels whose deletion leaves no surviving
path. The equivalence over natural numbers also excludes out-of-range labels. -/
def GraphInput.CorrectAnswer (input : GraphInput) (out : List ℕ) : Prop :=
  out.Nodup ∧ ∀ j : ℕ, j ∈ out ↔ ∃ c : Fin input.k, c.val = j ∧ ¬ input.survives c

/-!
The machine uses unsigned words in [0, 2^width). The program counter indexes the finite
program. Branch targets and register operands are fixed by the program. Data
addresses are words. Each fetched instruction, including halt and emit,
costs one step. The Lean representation of machine storage does not affect this
step count.
-/

/-- A binary operation on two unsigned words. -/
inductive RAMBinOp where
  | add | sub | mul | div | mod
  | eq | lt
  | bitAnd | bitOr | bitXor | shl | shr

/-- Register operands are fixed indices. Memory addresses come from registers. -/
inductive RAMInstr where
  | set (dest value : Nat)
  | copy (dest src : Nat)
  | binary (op : RAMBinOp) (dest lhs rhs : Nat)
  | load (dest address : Nat)
  | store (address src : Nat)
  | loadInput (dest address : Nat)
  | jump (target : Nat)
  | jumpIfZero (src target : Nat)
  | emit (src : Nat)
  | halt

abbrev RAMProgram := Array RAMInstr

structure RAMState where
  pc : Nat := 0
  registers : List (Nat × Nat) := []
  memory : List (Nat × Nat) := []
  outputRev : List Nat := []

inductive RAMStep where
  | invalid
  | next (state : RAMState)
  | halted (outputRev : List Nat)

private def readRAMCell (cells : List (Nat × Nat)) (index : Nat) : Nat :=
  (cells.lookup index).getD 0

private def writeRAMCell (cells : List (Nat × Nat)) (index value : Nat) :
    List (Nat × Nat) :=
  (index, value) :: cells.filter (fun entry => entry.1 != index)

/-- Arithmetic results are reduced modulo the word modulus when written. Division
by zero returns zero, and remainder after division by zero returns the dividend. -/
private def evalRAMBinOp (width modulus : Nat) (op : RAMBinOp) (x y : Nat) : Nat :=
  match op with
  | .add => x + y
  | .sub => x + modulus - y
  | .mul => x * y
  | .div => x / y
  | .mod => x % y
  | .eq => if x = y then 1 else 0
  | .lt => if x < y then 1 else 0
  | .bitAnd => Nat.land x y
  | .bitOr => Nat.lor x y
  | .bitXor => Nat.xor x y
  | .shl => if y < width then Nat.shiftLeft x y else 0
  | .shr => if y < width then Nat.shiftRight x y else 0

/-- Fetch and execute one instruction. Fetch beyond the finite program is invalid.
Unread input outside its bounds has value zero. -/
def stepRAM (program : RAMProgram) (width : Nat) (input : Array Nat)
    (state : RAMState) : RAMStep :=
  let modulus := 2 ^ width
  let read := readRAMCell state.registers
  let advance := { state with pc := state.pc + 1 }
  let assign := fun dest value =>
    RAMStep.next { advance with
      registers := writeRAMCell state.registers dest (value % modulus) }
  match program[state.pc]? with
  | none => .invalid
  | some (.set dest value) => assign dest value
  | some (.copy dest src) => assign dest (read src)
  | some (.binary op dest lhs rhs) =>
    assign dest (evalRAMBinOp width modulus op (read lhs) (read rhs))
  | some (.load dest address) => assign dest (readRAMCell state.memory (read address))
  | some (.store address src) =>
    .next { advance with memory := writeRAMCell state.memory (read address) (read src) }
  | some (.loadInput dest address) => assign dest ((input[read address]?).getD 0)
  | some (.jump target) => .next { state with pc := target }
  | some (.jumpIfZero src target) =>
    .next (if read src = 0 then { state with pc := target } else advance)
  | some (.emit src) => .next { advance with outputRev := read src :: state.outputRev }
  | some .halt => .halted state.outputRev

/-- Run from PC 0 with all registers and working memory zeroed. Success requires
executing an explicit halt within the fuel budget. Output is in reverse emission order. -/
def runRAM (program : RAMProgram) (width : Nat) (input : List Nat) (fuel : Nat) :
    Option (List Nat) :=
  loop input.toArray fuel {}
where
  loop (data : Array Nat) : Nat → RAMState → Option (List Nat)
    | 0, _ => none
    | steps + 1, state =>
      match stepRAM program width data state with
      | .invalid => none
      | .next nextState => loop data steps nextState
      | .halted outputRev => some outputRev

/-- One program lists exactly the separating classes on every connected input
within a fixed linear number of RAM instructions. -/
theorem main :
    ∃ (program : RAMProgram) (wordFactor timeFactor : ℕ), 0 < wordFactor ∧
      ∀ I : GraphInput, I.Connected →
        ∃ answer : List ℕ,
          runRAM program (wordFactor * (Nat.log2 I.serialize.length + 1))
            I.serialize (timeFactor * (I.n + I.edges.length)) = some answer ∧
          I.CorrectAnswer answer := by
  sorry

end OMA.S_mo_17959
