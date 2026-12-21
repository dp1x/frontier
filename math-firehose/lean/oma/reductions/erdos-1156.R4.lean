import OMAStatements.S_erdos_1156

namespace OMA.R_erdos_1156_R4
open Filter Classical Finset OMA.S_erdos_1156

/- We use the same family of weighted trials in all four estimates. A trial
is an eight-tuple of the index set, source weights, raw masses, normalizer,
near-pair relation, far costs, truncation limit and close-pair bound.
The following existence and uniqueness lemma specifies membership pointwise
and proves that both bounds are positive. All constructions are local. -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
lemma trialSets (n : ℕ) :
  let F := Finset (Finset (Fin n))
  let I := F × F
  let T := Finset I × (I → SimpleGraph (Fin n) → ℝ) × (I → ℝ) × ℝ ×
    (I → I → Prop) × (I → I → ℝ) × ℝ × ℝ
  ∃! A : ℕ → ℝ → ℕ → F → Set T,
    (∀ b x k H t, t ∈ A b x k H ↔
      let Graph (n:ℕ):=SimpleGraph (Fin n)
      have powN (n:ℕ) (x:ℝ):=(n:ℝ)^x
      have err (n:ℕ):ℝ:=min (1/100) (1/Real.log n)
      have L (n:ℕ):ℝ:=Real.log n/Real.log 2
      have g (n:ℕ):ℝ:=2*L n-2*Real.log (L n)/Real.log 2-2
      have Win (n k:ℕ):Prop:=
       2<=k∧k<=n∧|(n:ℝ)/k-g n|<=1/Real.sqrt (L n)
      have Base (n k:ℕ):Prop:=Win n (k+1)
      have num {α:Type} (s:Finset α) (P:α->Prop):ℝ:=
       ((s.filter P).card:ℝ)
      have mass {α:Type} (s:Finset α) (P:α->Prop):ℝ:=
       num s P/s.card
      have av {α:Type} (s:Finset α) (Z:α->ℝ):ℝ:=
       (∑ a∈s,Z a)/s.card
      have fiber {n : ℕ} {β:Type} [DecidableEq β] (Y:Graph n->β) (b:β):=
       Finset.univ.filter fun G=>Y G=b
      let Block (n:ℕ):=Finset (Fin n)
      let Fam (n:ℕ):=Finset (Block n)
      let Trial (n : ℕ) :=
        let I := Fam n × Fam n
        Finset I × (I → Graph n → ℝ) × (I → ℝ) × ℝ × (I → I → Prop) × (I → I → ℝ) × ℝ × ℝ
      let Item (n:ℕ):=Fam n×Fam n
      have indep {n : ℕ} (G:Graph n) (U:Block n):Prop:=
       ∀ u∈U,∀ v∈U,¬ G.Adj u v
      have family {n : ℕ} (a:ℕ) (G:Graph n):Fam n:=
       Finset.univ.filter fun U=>U.card=a∧indep G U
      have d (a:ℕ):ℝ:=Nat.choose a 2
      have nu (M a:ℕ):ℝ:=(Nat.choose M a:ℝ)*(2:ℝ)^(-d a)
      have pwr (a:ℕ):ℝ:=(2:ℝ)^a
      have fibers {n : ℕ} (a:ℕ) (H:Fam n):=fiber (family a) H
      have tiny (n:ℕ):=powN n (1/1000)
      have pairs {n : ℕ} (U:Block n):=U.powersetCard 2
      have inside {n : ℕ} (P:Fam n):=P.biUnion pairs
      have unionV {n : ℕ} (P:Fam n):Block n:=P.biUnion id
      have leftV {n : ℕ} (P:Fam n):Block n:=Finset.univ\unionV P
      have disj {n : ℕ} (P:Fam n):Prop:=(P:Set (Block n)).Pairwise Disjoint
      have bins {n : ℕ} (S:Block n) (k a:ℕ):Finset (Fam n):=
       univ.filter fun P=>
         disj P∧unionV P=S∧P.card=k∧∀ U∈P,1<=U.card∧U.card<=a
      have wt (z:ℝ) (i:ℕ):ℝ:=z^i*(2:ℝ)^(-d i)/i.factorial
      have Hpoly (c:ℕ) (z:ℝ):=∑ i∈Icc 1 c,wt z i
      have distSize (c:ℕ) (z:ℝ) (i:ℕ):=wt z i/Hpoly c z
      have Saddle (M K c:ℕ) (z:ℝ):Prop:=
       0 < z∧(∑ i∈Icc 1 c,(i:ℝ)*distSize c z i)=(M:ℝ)/K
      have zeta (M K c:ℕ):=Classical.epsilon (Saddle M K c)
      have S (M K c:ℕ):ℝ:=
       let z:=zeta M K c
       M*Real.log M-M-K*Real.log K+K+K*Real.log (Hpoly c z)-M*Real.log z
      have topCount (M K c:ℕ):ℝ:=K*distSize c (zeta M K c) c
      have Dscore (n M K c:ℕ):=S M K c-(topCount M K c)^2/(2*nu n c)
      let Profile:=ℕ->ℕ
      have shapes {n : ℕ} (R:Block n) (K c:ℕ) (r:Profile):Finset (Fam n):=
       (bins R K c).filter fun P=>∀ i∈Icc 1 c,
         (P.filter fun U=>U.card=i).card=r i
      have edgesIn (c:ℕ) (r:Profile):ℝ:=
       ∑ i∈Icc 1 c,(r i:ℝ)*d i
      have multiplicity (M c:ℕ) (r:Profile):ℝ:=
       M.factorial/(∏ i∈Icc 1 c,(i.factorial:ℝ)^(r i)*(r i).factorial)
      have Rounded (n M K c:ℕ) (r:Profile):Prop:=
       (∑ i∈Icc 1 c,r i)=K∧(∑ i∈Icc 1 c,i*r i)=M ∧
       (∀ i∈Icc 1 c,0 < r i->|(i:ℝ)-(M:ℝ)/K|<=10*Real.sqrt (L n)) ∧
       (∀ i∈Icc 1 c,i≠M/K->i≠M/K+1 ->
         r i=⌊K*distSize c (zeta M K c) i⌋₊) ∧
       (∑ i∈Icc 1 c,|(r i:ℝ)-K*distSize c (zeta M K c) i|)<=(L n)^4
      have Params (n M K c:ℕ):Prop:=
       85*n<=100*M∧M<=n∧0 < K ∧
       |(M:ℝ)/K-g n|<=1∧13/10<=(c:ℝ)-M/(K:ℝ)∧(c:ℝ)-M/(K:ℝ)<=3
      let ProfileOK (n M K c:ℕ) (r:Profile):Prop:=
       Rounded n M K c r ∧
       |Real.log (multiplicity M c r)-edgesIn c r*Real.log 2-S M K c|<=(L n)^8
      have component {n : ℕ} (H:Fam n) (U:Block n):Fam n:=
       H.filter fun V=>Relation.ReflTransGen
         (fun X Y=>X∈H∧Y∈H∧¬ Disjoint X Y) U V
      have regular (n A:ℕ) (H:Fam n):Prop:=
       (H.card:ℝ)<=2*nu n A ∧
       (∀ U∈H,U.card=A∧(component H U).card<=1100) ∧
       ∀ U∈H,∀ V∈H,U≠V->(U∩V).card<=1
      have typical (n A:ℕ) (H:Fam n):Prop:=
       regular n A H∧num H (fun U=>1 < (component H U).card) <=
         nu n A*powN n (-2/1000)
      have matchings {n : ℕ} (H:Fam n) (j:ℕ):=H.powerset.filter fun P=>P.card=j∧disj P
      have maxSet {n : ℕ} (H:Fam n):Finset ℕ:=
       (range (H.card+1)).filter fun j=>(matchings H j).Nonempty
      have value {n : ℕ} (A k:ℕ) (H:Fam n) (j:ℕ):ℝ:=
       Dscore n (n-A*j) (k-j) (A-1)+Real.log (matchings H j).card
      have sparseD {n : ℕ} (A k:ℕ) (H:Fam n):ℝ:=
       if h:(maxSet H).Nonempty then (maxSet H).sup' h (value A k H) else 0
      have thinT (n:ℕ):=powN n (1/4)
      have admissS {n : ℕ} (H P:Fam n):Prop:=
       ∀ U∈P,(U∩unionV H).card<=1100 ∧
         ∀ V∈H,(U∩unionV (component H V)).card<=1
      have Ipair {n : ℕ} (P Q:Fam n):ℝ:=(inside P∩inside Q).card
      have bigJ {n : ℕ} (c:ℕ) (P Q:Fam n):ℝ:=
       num (P×ˢQ) fun UV=>3*c < 4*(UV.1∩UV.2).card
      have cores {n : ℕ} (P Q:Fam n):ℝ:=
       ∑ uv∈P×ˢQ,if 3*L n<=2*((uv.1∩uv.2).card:ℝ)
         then ((uv.1∩uv.2).card:ℝ) else 0
      have tokens {n : ℕ} (D:Finset (Fam n)) (K c:ℕ) (r:Profile)
         (ok:Fam n->Prop):Finset (Item n):=
       univ.filter fun i=>
         i.1∈D∧i.2∈shapes (leftV i.1) K c r∧ok i.2
      have tiltWeight {n : ℕ} (A B:Fam n) (h q l z:ℝ) (G:Graph n):=
       Real.exp (min h 0*num A (indep G)-max q 0*num B (indep G)+l) /
         max z 0
      have sparseTrial {n : ℕ} (A k:ℕ) (H:Fam n) (j:ℕ) (r:Profile):Trial n:=
       let B:=A-1
       let M:=n-A*j
       let D:=matchings H j
       let R:=leftV H
       let N:=d n
       let V:=nu R.card B
       let f:=edgesIn B r
       let q:=(r B:ℝ)/V
       let h:=2*(q*V*d B-f)/N
       let extn:=(r B:ℝ)*n/pwr B
       let lam:=(r B:ℝ)^2/nu M B
       let l:=-q*(A*nu n A-V)-h*(N/2)
       let a:=Real.exp (-f*Real.log 2-f^2/(2*N)-(r B:ℝ)^2/(2*nu M B)-extn)
       (tokens D (k-j) B r (admissS H),
         fun _=>tiltWeight (pairs univ) (R.powersetCard B) h q l 1,
         fun _=>a,
         D.card*multiplicity M B r*a,
         fun i u=>(1-Real.exp (-1000000))*M < cores i.2 u.2,
         fun i u=>
           let I:=Ipair i.2 u.2
           let J:=bigJ B i.2 u.2
           Real.exp (I*Real.log 2-f^2/N-lam+2*f*I/N+2*q*J+2*J*n/pwr B),
         Real.exp (2*powN n (249/1000)),
         Real.exp (powN n (1/10)))
      have frac (y:ℝ):ℝ:=
       ((if y<=75/1000 then 54 else if y<=16/100 then 77 else if y<=25/100 then 89 else
         if y<=33/100 then 102 else if y<=40/100 then 118 else if y<=46/100 then 128
         else 140:ℕ):ℝ)/1000+2/1000
      have available {n : ℕ} (b:ℕ) (H:Fam n):=H ∪
       (univ.filter fun U:Block n=>U.card=b+1∧U.powersetCard b⊆H)
      have packs {n : ℕ} (b:ℕ) (H:Fam n) (p:ℝ):=
       (available b H).powerset.filter fun P=>disj P∧((unionV P).card:ℝ)<=p*n
      have logWt {n : ℕ} (b k:ℕ) (P:Fam n):=S (leftV P).card (k-P.card) (b-1)
      have ZZ {n : ℕ} (b k:ℕ) (H:Fam n) (p:ℝ):=
       ∑ P∈packs b H p,Real.exp (logWt b k P)
      have bigT (n:ℕ):=powN n (21/100)
      have tests {n : ℕ} (b:ℕ) (H:Fam n):=(univ:Block n).powersetCard b\H
      have free {n : ℕ} (H:Fam n) (U:Block n):=pairs U\inside H
      have exceptional {n : ℕ} (b:ℕ) (H:Fam n):=
       (tests b H).filter fun U=>2<=(pairs U∩inside H).card
      have fair {n : ℕ} (F:Fam n):=1/pwr F.card
      have LocalB {n : ℕ} (b:ℕ) (y:ℝ) (H:Fam n):Prop:=
       (∀ v:Fin n,num (inside H) (fun e=>v∈e)<=powN n (max 0 y+1/10000)) ∧
       (∑ U∈exceptional b H,fair (free H U))<=powN n (56/100)
      have RegularB {n : ℕ} (b:ℕ) (y:ℝ) (H:Fam n):Prop:=
       (H.card:ℝ)<=powN n (1+y+1/10000)∧LocalB b y H
      have bias {n : ℕ} (b:ℕ) (H:Fam n) (e:Block n):=
       2*mass (fibers b H) (fun G=>indep G e)-1
      have theta (n b:ℕ):=nu n b*d b/d n
      have bitTilt {n : ℕ} (b:ℕ) (H:Fam n):Prop:=
       let D:=free H univ
       (∑ e∈D,|bias b H e+theta n b|)<=powN n (105/100) ∧
       ∀ h:Block n->ℝ,(∀ e∈D,|h e|<=(L n)^6/n) ->
         |Real.log (av (fibers b H) (fun G=>
             Real.exp (∑ e∈D,if indep G e then h e else 0))) -
           (∑ e∈D,(h e*(1+bias b H e)/2+(h e)^2/8))|<=err n/10000
      have goodPack {n : ℕ} (b:ℕ) (H P:Fam n):Prop:=
       (-(powN n (109/100))<=∑ e∈pairs (leftV P),bias b H e) ∧
       num H (fun U=>68*b<=100*(U\leftV P).card∧∀ V∈P,¬ U⊆V)<=powN n (6/100)
      have chosen {n : ℕ} (b _k:ℕ) (y:ℝ) (H:Fam n):=
       (packs b H (frac y)).filter (goodPack b H)
      have HalfGood {n : ℕ} (b k:ℕ) (y:ℝ) (H:Fam n):Prop:=
       ZZ b k H (frac y)/2<=∑ P∈chosen b k y H,Real.exp (logWt b k P)
      have Good {n : ℕ} (b k:ℕ) (y:ℝ) (H:Fam n):Prop:=
       RegularB b y H∧((available b H\H).card:ℝ)<=powN n (53/100)∧HalfGood b k y H
      have retained {n : ℕ} (b k:ℕ) (y:ℝ) (H:Fam n) (M K:ℕ):=
       (chosen b k y H).filter fun P=>(leftV P).card=M∧P.card+K=k
      have ordinary {n : ℕ} (b:ℕ) (H:Fam n):=tests b H\exceptional b H
      have localTheta {n : ℕ} (b:ℕ) (H:Fam n) (e:Block n):=
       ∑ U∈ordinary b H with e∈free H U,fair (free H U)
      have penalty {n : ℕ} (b:ℕ) (H:Fam n) (e:Block n):=
       localTheta b H e*(1-(d b-1)*theta n b)+(theta n b)^2/2
      have capOK {n : ℕ} (H P:Fam n):Prop:=∀ U∈P,(pairs U∩inside H).card<=4
      have partWeight {n : ℕ} (b:ℕ) (H P:Fam n):ℝ:=
       if capOK H P then
         ∏ e∈inside P,if e∈inside H then (2:ℝ) else Real.exp (-penalty b H e)
       else 0
      have normalizer {n : ℕ} (b:ℕ) (H:Fam n) (K:ℕ) (r:Profile) (R:Block n):=
       av (shapes R K (b-1) r) (partWeight b H)
      have star {n : ℕ} (U:Block n) (v:Fin n):=pairs (insert v U)\pairs U
      have stars {n : ℕ} (c:ℕ) (H P:Fam n):=
       (P×ˢ(univ:Block n)).filter fun uv=>
         uv.1.card=c∧uv.2∉uv.1∧Disjoint (pairs (insert uv.2 uv.1)) (inside H)
      have admB {n : ℕ} (b:ℕ) (H P:Fam n):Prop:=
       let W:=inside P\inside H
       let E:=exceptional b H
       capOK H P∧Ipair H P<=powN n (55/100) ∧
       (∑ U∈E with ¬ Disjoint (free H U) W,fair (free H U\W))<=powN n (-1/10) ∧
       (∑ uv∈stars (b-1) H P,
          ∑ U∈E with ¬ Disjoint (free H U) (star uv.1 uv.2),
            fair (free H U∪star uv.1 uv.2))<=powN n (-1/10)
      have clean {n : ℕ} (c:ℕ) (H:Fam n) (R:Block n):=
       (R.powersetCard c).filter fun U=>Disjoint (pairs U) (inside H)
      have centerB {n : ℕ} (b:ℕ) (H:Fam n) (R:Block n):=
       ∑ V∈clean (b-1) H R,∑ U∈ordinary b H,
         (fair (pairs V∪free H U)-fair (pairs V)*fair (free H U))
      have countIn {n : ℕ} (c:ℕ) (P:Fam n) (R:Block n):=
       num P (fun U=>U.card=c∧U⊆R)
      have denseTrial {n : ℕ} (b k:ℕ) (y:ℝ) (H:Fam n) (M K:ℕ) (r:Profile):Trial n:=
       let c:=b-1
       let D:=retained b k y H M K
       let N:=d M
       let V:=nu M c
       let f:=edgesIn c r
       let q:=if y<=46/100 then (r c:ℝ)/V else 0
       let h:=2*(q*V*d c-f)/N
       let xi:=-f/N
       let a:=Real.exp (-f*Real.log 2-f^2/(2*N)-(r c:ℝ)^2/(2*V)-r c*n/pwr c)
       let z:=normalizer b H K r
       (tokens D K c r (admB b H),
         fun i=>
           let R:=leftV i.1
           let l:=h*(∑ e∈free H R,(1+bias b H e)/2) -
             q*((clean c H R).card/pwr (Nat.choose c 2))+q*centerB b H R
           tiltWeight (free H R) (clean c H R) h q (-l) (z R),
         fun i=>a*partWeight b H i.2/z (leftV i.1),
         D.card*multiplicity M c r*a,
         fun i u=>98/100*(M:ℝ) < cores i.2 u.2,
         fun i u=>
           let R:=leftV i.1
           let T:=leftV u.1
           let l:=(R∩T).card
           let I:=Ipair i.2 u.2
           Real.exp (I*(Real.log 2+powN n (-45/100)) +
             xi^2*d l+q^2*nu l c +
             xi*(((inside i.2∩pairs T).card:ℝ)+(inside u.2∩pairs R).card) -
             q*(countIn c i.2 T+countIn c u.2 R)),
         Real.exp (2*powN n (1/5)),
         Real.exp (powN n (1/10)))
      have Thin {n : ℕ} (b k:ℕ) (H:Fam n) (j:ℕ) (r:Profile):Prop:=
       j<=k∧j∈maxSet H∧typical n b H ∧
       thinT n<=value b k H j∧value b k H j=sparseD b k H ∧
       ((H.card-j:ℕ):ℝ)<=2*nu n b*powN n (-1/750) ∧
       ProfileOK n (n-b*j) (k-j) (b-1) r
      have Thick {n : ℕ} (b k:ℕ) (y:ℝ) (H:Fam n) (M K:ℕ) (r:Profile):Prop:=
       Good b k y H∧bitTilt b H∧(retained b k y H M K).Nonempty ∧
       Params n M K (b-1) ∧
       bigT n-4*Real.log n<=Real.log (retained b k y H M K).card+S M K (b-1) ∧
       ProfileOK n M K (b-1) r
      have RangeOK (n b:ℕ) (x:ℝ) :=
       nu n b=powN n x ∧
       504/1000<=x ∧
       x<=151/100 ∧
       ((2378/1000<=(b:ℝ)-g n)∧(b:ℝ)-g n<=3378/1000) ∧
       10^16<=Real.log n ∧
       (19999/10000*L n<=b∧(b:ℝ)<=20001/10000*L n) ∧
       (L n<=tiny n∧(b:ℝ)<=tiny n∧Real.log n<=tiny n∧1000<=tiny n)
      RangeOK n b x ∧ 2 ≤ b ∧ Base n k ∧ (fibers b H).Nonempty ∧
      ((x ≤ 996/1000 ∧ ∃ j r, Thin b k H j r ∧ t = sparseTrial b k H j r) ∨
       (996/1000 < x ∧ ∃ M K r, Thick b k (x-1) H M K r ∧ t = denseTrial b k (x-1) H M K r))) ∧
    (∀ b x k H t, t ∈ A b x k H →
      0 < t.2.2.2.2.2.2.1 ∧ 0 < t.2.2.2.2.2.2.2) := by
  intro F I T
  suffices ∀ R : ℕ → ℝ → ℕ → F → T → Prop,
      (∀ b x k H t, R b x k H t →
        0 < t.2.2.2.2.2.2.1 ∧ 0 < t.2.2.2.2.2.2.2) →
      ∃! A : ℕ → ℝ → ℕ → F → Set T,
        (∀ b x k H t, t ∈ A b x k H ↔ R b x k H t) ∧
        (∀ b x k H t, t ∈ A b x k H →
          0 < t.2.2.2.2.2.2.1 ∧ 0 < t.2.2.2.2.2.2.2) by
    apply this
    rintro b x k H t ⟨_,_,_,_,⟨_,j,r,_,rfl⟩|⟨_,M,K,r,_,rfl⟩⟩ <;>
      exact ⟨Real.exp_pos _, Real.exp_pos _⟩
  intro R pos
  refine ⟨fun b x k H => {t | R b x k H t}, ⟨fun _ _ _ _ _ => Iff.rfl, pos⟩, ?_⟩
  intro A h
  funext b x k H
  exact Set.ext (h.1 b x k H)

/- Location in a nonempty range via the scarce, narrow and regular estimates. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let L := Real.log n / Real.log 2
    let z := 2*L - 2*Real.log L / Real.log 2 - 2
    let δ := (n : ℝ)^(1/1000 : ℝ)
    let rangeOK (b : ℕ) (x : ℝ) :=
      (n.choose b : ℝ)*(2:ℝ)^(-(b.choose 2 : ℝ)) = (n:ℝ)^x ∧
      504/1000 ≤ x ∧ x ≤ 151/100 ∧
      (2378/1000 ≤ (b:ℝ)-z ∧ (b:ℝ)-z ≤ 3378/1000) ∧ 10^16 ≤ Real.log n ∧
      (19999/10000*L ≤ b ∧ (b:ℝ) ≤ 20001/10000*L) ∧
      (L ≤ δ ∧ (b:ℝ) ≤ δ ∧ Real.log n ≤ δ ∧ 1000 ≤ δ)
    (∃ b x, rangeOK b x) ∧
    ∀ b x, rangeOK b x → ∀ a : ℝ,
    let B := Finset (Fin n)
    let G := SimpleGraph (Fin n)
    have independent (g : G) (U : B) := ∀ u ∈ U, ∀ v ∈ U, ¬ g.Adj u v
    have family (g : G) := univ.filter fun U : B => U.card = b ∧ independent g U
    have pr (P : G → Prop) := ((univ.filter P).card : ℝ) / Fintype.card G
    let p := probNear n a ((n:ℝ)^(1/100:ℝ)/3)
    p ≤ 1/10 ∨ ∃ k : ℕ,
      let hot (H : Finset B) := ((trialSets n).exists.choose b x k H).Nonempty
      p ≤ 1/10 + pr (fun g => hot (family g) ∧ k < chi g)

/- Retained mass, validity, the edge flip bound and both overlap sums. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ b x k H t, t ∈ (trialSets n).exists.choose b x k H →
    let B := Finset (Fin n)
    let F := Finset B
    let G := SimpleGraph (Fin n)
    have independent (g : G) (U : B) := ∀ u ∈ U, ∀ v ∈ U, ¬ g.Adj u v
    have family (g : G) := univ.filter fun U : B => U.card = b ∧ independent g U
    let s := univ.filter fun g : G => family g = H
    let C := t.1
    let W := t.2.1
    let r := t.2.2.1
    let near := t.2.2.2.2.1
    let cost := t.2.2.2.2.2.1
    let loss := t.2.2.2.2.2.2.1
    let m := t.2.2.2.1
    let cap := t.2.2.2.2.2.2.2
    let ε : ℝ := 1/100
    have proper (g : G) (P : F) := ∀ U ∈ P, independent g U
    let Z (i : F × F) (g : G) := if proper g i.2 then min (W i g) loss else 0
    let A (f : G → ℝ) := (∑ g ∈ s, f g) / s.card
    let E (P : F) := P.biUnion fun U => U.powersetCard 2
    let q (i j : F × F) := 1 / (2 : ℝ)^(E j.2 \ (E i.2 ∪ E H)).card
    s.Nonempty ∧ 0 < m ∧ loss*cap ≤ ε*m ∧ (1-ε)*m ≤ ∑ i ∈ C, r i ∧
    (∀ g ∈ s, k < chi g → (∑ i ∈ C, Z i g) = 0) ∧
    (∀ i ∈ C, ∀ g, 0 ≤ min (W i g) loss) ∧
    (∀ i ∈ C, ∀ j ∈ C, A (fun g => Z i g * Z j g) ≤ A (Z i)*loss*q i j) ∧
    (∑ i ∈ C, ∑ j ∈ C with ¬near i j, r i*r j*cost i j) ≤ (1+ε)*m^2 ∧
    ∀ i ∈ C, (∑ j ∈ C with near i j, q i j) ≤ cap

/- Sparse planting. Conditional averaging and the single and pair bounds. -/
def H3 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ b x k H t, t ∈ (trialSets n).exists.choose b x k H →
    x ≤ 996/1000 →
    let B := Finset (Fin n)
    let F := Finset B
    let G := SimpleGraph (Fin n)
    have independent (g : G) (U : B) := ∀ u ∈ U, ∀ v ∈ U, ¬ g.Adj u v
    have family (g : G) := univ.filter fun U : B => U.card = b ∧ independent g U
    let s := univ.filter fun g : G => family g = H
    let C := t.1
    let W := t.2.1
    let r := t.2.2.1
    let near := t.2.2.2.2.1
    let cost := t.2.2.2.2.2.1
    let loss := t.2.2.2.2.2.2.1
    let p := (s.card : ℝ) / Fintype.card G
    let force (P : F) (w : G → ℝ) :=
      let E := (H ∪ P).biUnion fun U => U.powersetCard 2
      have proper (g : G) (P : F) := ∀ U ∈ P, independent g U
      let D := univ.filter fun g : G => proper g (H ∪ P)
      Real.exp (-(E.card : ℝ) * Real.log 2) *
        ((∑ g ∈ D, if family g = H then w g else 0) / D.card)
    let ε : ℝ := 1/100
    have good (g : G) (P : F) := ∀ U ∈ P, independent g U
    (∀ P : F, ∀ w : G → ℝ,
      force P w = ((∑ g ∈ s, if good g P then w g else 0) / s.card) * p) ∧
    ((∀ i ∈ C,
        let m := r i * p
        (1-ε/2)*m ≤ force i.2 (W i) ∧
        ∃ u : ℝ, 0 ≤ u ∧ force i.2 (fun g => W i g * (W i g / loss)^u) ≤ ε/2*m) ∧
      (∀ i ∈ C, ∀ j ∈ C, ¬near i j →
        force (i.2 ∪ j.2) (fun g => W i g * W j g) ≤ (1+ε)*(r i*r j*cost i j)*p))

/- Dense planting. Conditional averaging and the single and pair bounds. -/
def H4 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ b x k H t, t ∈ (trialSets n).exists.choose b x k H →
    996/1000 < x →
    let B := Finset (Fin n)
    let F := Finset B
    let G := SimpleGraph (Fin n)
    have independent (g : G) (U : B) := ∀ u ∈ U, ∀ v ∈ U, ¬ g.Adj u v
    have family (g : G) := univ.filter fun U : B => U.card = b ∧ independent g U
    let s := univ.filter fun g : G => family g = H
    let C := t.1
    let W := t.2.1
    let r := t.2.2.1
    let near := t.2.2.2.2.1
    let cost := t.2.2.2.2.2.1
    let loss := t.2.2.2.2.2.2.1
    let p := (s.card : ℝ) / Fintype.card G
    let force (P : F) (w : G → ℝ) :=
      let E := (H ∪ P).biUnion fun U => U.powersetCard 2
      have proper (g : G) (P : F) := ∀ U ∈ P, independent g U
      let D := univ.filter fun g : G => proper g (H ∪ P)
      Real.exp (-(E.card : ℝ) * Real.log 2) *
        ((∑ g ∈ D, if family g = H then w g else 0) / D.card)
    let ε : ℝ := 1/100
    have good (g : G) (P : F) := ∀ U ∈ P, independent g U
    (∀ P : F, ∀ w : G → ℝ,
      force P w = ((∑ g ∈ s, if good g P then w g else 0) / s.card) * p) ∧
    ((∀ i ∈ C,
        let m := r i * p
        (1-ε/2)*m ≤ force i.2 (W i) ∧
        ∃ u : ℝ, 0 ≤ u ∧ force i.2 (fun g => W i g * (W i g / loss)^u) ≤ ε/2*m) ∧
      (∀ i ∈ C, ∀ j ∈ C, ¬near i j →
        force (i.2 ∪ j.2) (fun g => W i g * W j g) ≤ (1+ε)*(r i*r j*cost i j)*p))

theorem L7 {α:Type} (s:Finset α) (P:α->Prop) :
   ((s.filter P).card:ℝ)=∑ x∈s,if P x then (1:ℝ) else 0:=by
 rw[<-Finset.sum_filter]
 simp
lemma missBound {α:Type} {s:Finset α} (hs:s.Nonempty)
   (P:α->Prop) (Z:α->ℝ) {e m:ℝ}
   (hz:∀ x∈s,P x->Z x=0) (hp:0 < m) (he:0<=e) (hu:e<=1)
   (h₁:(1-e)^2*m<=((∑ x∈s,Z x) / s.card))
   (h₂:((∑ x∈s,(Z x)^2) / s.card)<=(1+e)^2*m^2+e*m*((∑ x∈s,Z x) / s.card)) :
   ((s.filter P).card:ℝ) / s.card<=8*e:=by
 have hc:(0:ℝ) < s.card:=by exact_mod_cast Finset.card_pos.mpr hs
 have ha:=(le_div_iff₀ hc).mp h₁
 have hb:=(div_le_iff₀ hc).mp h₂
 rw[add_mul,mul_assoc (e*m),div_mul_cancel₀ _ hc.ne'] at hb
 have hi:(∑ x∈s,(if P x then (1:ℝ) else 0)*m^2) <=
     ∑ x∈s,((Z x)^2-(2*m)*Z x+m^2):=by
   apply Finset.sum_le_sum
   intro x hx
   by_cases h:P x
   · simp[h,hz x hx h]
   simp only[if_neg h,zero_mul]
   nlinarith[sq_nonneg (Z x-m)]
 rw[<-Finset.sum_mul,<-L7,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   <-Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hi
 apply(div_le_iff₀ hc).mpr
 apply le_of_mul_le_mul_right _ (by exact pow_pos hp 2:0 < m^2)
 have h₃:=mul_le_mul_of_nonneg_left ha (show 0<=(2-e)*m from
   mul_nonneg (by linarith) hp.le)
 have h₄:(1+e)^2+1-(2-e)*(1-e)^2<=8*e:=by
   nlinarith[mul_nonneg (sq_nonneg e) (sub_nonneg.mpr hu)]
 linarith only[hi,hb,h₃,mul_le_mul_of_nonneg_right h₄ (mul_nonneg (sq_nonneg m) hc.le)]
lemma disintegrate {α β:Type} [Fintype β] [DecidableEq β] (s:Finset α) (Y:α->β) (P:α->Prop)
   {d:ℝ} (hd:0<=d)
   (h:∀ b,let t:=s.filter λ x=>Y x=b;t.Nonempty->((t.filter P).card:ℝ) / t.card<=d):((s.filter P).card:ℝ) / s.card<=d:=by
 by_cases he:s.Nonempty
 · have c:(0:ℝ) < s.card:=by exact_mod_cast Finset.card_pos.mpr he
   apply(div_le_iff₀ c).mpr
   have step (b:β):let t:=s.filter λ x=>Y x=b;((t.filter P).card:ℝ)<=d*t.card:=by
     let t:=s.filter λ x=>Y x=b
     by_cases hb:t.Nonempty
     · exact(div_le_iff₀ (by exact_mod_cast Finset.card_pos.mpr hb:(0:ℝ)<t.card)).mp (h b hb)
     change ((t.filter P).card:ℝ)<=d*t.card
     simp[Finset.not_nonempty_iff_eq_empty.mp hb]
   have z:=Finset.sum_le_sum (s:=Finset.univ) (λ b _=>step b)
   simp only[L7,<-Finset.mul_sum] at z
   rw[Finset.sum_fiberwise s Y,<-Nat.cast_sum,Finset.sum_card_fiberwise_eq_card_filter s Finset.univ Y,
     <-L7] at z
   simpa using z
 simp[Finset.not_nonempty_iff_eq_empty.mp he,hd]
lemma truncateMean (w u t:ℝ)(hw:0<=w)(hu:0 < u)(ht:0<=t) :
   w-w*(w/u)^t<=min w u:=by
 have h:=Real.rpow_nonneg (div_nonneg hw hu.le) t
 refine le_min (sub_le_self _ (mul_nonneg hw h)) ?_
 rcases le_total w u with l|l
 · exact(sub_le_self _ (mul_nonneg hw h)).trans l
 have:=mul_le_mul_of_nonneg_left (Real.one_le_rpow ((one_le_div hu).mpr l) ht) hw
 linarith

set_option maxHeartbeats 1500000 in
lemma trialMiss {G I : Type} (s : Finset G) (hs : s.Nonempty) (P : G → Prop)
    (C : Finset I) (Z : I → G → ℝ) (r : I → ℝ) (near : I → I → Prop)
    (cost q : I → I → ℝ) (loss cap m : ℝ) :
    let ε : ℝ := 1/100
    let A (f : G → ℝ) := (∑ g ∈ s, f g) / s.card
    let X (g : G) := ∑ i ∈ C, Z i g
    0 < m → 0 < loss → loss*cap ≤ ε*m → (1-ε)*m ≤ ∑ i ∈ C, r i →
    (∀ g ∈ s, P g → X g = 0) →
    (∀ i ∈ C, ∀ g, 0 ≤ Z i g) →
    (∀ i ∈ C, ∀ j ∈ C, A (fun g => Z i g * Z j g) ≤ A (Z i)*loss*q i j) →
    (∑ i ∈ C, ∑ j ∈ C with ¬near i j, r i*r j*cost i j) ≤ (1+ε)*m^2 →
    (∀ i ∈ C, (∑ j ∈ C with near i j, q i j) ≤ cap) →
    (∀ i ∈ C, (1-ε)*r i ≤ A (Z i)) →
    (∀ i ∈ C, ∀ j ∈ C, ¬near i j →
      A (fun g => Z i g * Z j g) ≤ (1+ε)*(r i*r j*cost i j)) →
    ((s.filter P).card:ℝ) / s.card ≤ 8*ε := by
  intro ε A X hp hl sm ret hz hpos pair farSum closeSum first far
  refine missBound hs P X hz hp (by norm_num [ε]) (by norm_num [ε]) ?_ ?_
  · have h := sum_le_sum first
    unfold A at h
    rw [← mul_sum, ← sum_div, sum_comm] at h
    rw [sq, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ret (by norm_num [ε])).trans h
  have f : (∑ i ∈ C, ∑ j ∈ C with ¬near i j, A (fun g => Z i g * Z j g)) ≤ (1+ε)^2*m^2 := by
    rw [sq, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left farSum (by norm_num [ε]))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum]
    exact sum_le_sum fun j hj => far i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2
  have po (i) (hi : i ∈ C) : 0 ≤ A (Z i) :=
    div_nonneg (sum_nonneg fun g _ => hpos i hi g) (Nat.cast_nonneg _)
  have u : (∑ i ∈ C, ∑ j ∈ C with near i j, A (fun g => Z i g * Z j g)) ≤ ε*m*A X := by
    calc
      _ ≤ ∑ i ∈ C, A (Z i)*loss*cap := by
        refine sum_le_sum fun i hi => ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (closeSum i hi) (mul_nonneg (po i hi) hl.le))
        rw [mul_sum]
        exact sum_le_sum fun j hj => pair i hi j (mem_filter.mp hj).1
      _ = loss*cap*∑ i ∈ C, A (Z i) := by rw [← sum_mul, ← sum_mul, mul_assoc, mul_comm]
      _ ≤ ε*m*∑ i ∈ C, A (Z i) := mul_le_mul_of_nonneg_right sm (sum_nonneg po)
      _ = ε*m*A X := by unfold A X; rw [← sum_div, sum_comm]
  have h := add_le_add u f
  rw [← sum_add_distrib] at h
  simp only [sum_filter_add_sum_filter_not] at h
  rw [add_comm]
  refine le_trans (le_of_eq ?_) h
  change A (fun g => (X g)^2) = _
  simp only [A,X,sq,sum_mul,mul_sum,← sum_div]
  rw [sum_comm (s:=s)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_comm]

/- Pass from the planting estimates to the two truncated estimates. -/
set_option maxHeartbeats 1200000 in
lemma truncated {G B : Type} [DecidableEq B]
    (s : Finset G) (good : G → Finset B → Prop)
    (both : ∀ g P Q, good g (P ∪ Q) ↔ good g P ∧ good g Q)
    (C : Finset (Finset B × Finset B)) (W : Finset B × Finset B → G → ℝ)
    (r : Finset B × Finset B → ℝ) (near : Finset B × Finset B → Finset B × Finset B → Prop)
    (cost : Finset B × Finset B → Finset B × Finset B → ℝ) (loss p : ℝ)
    (force : Finset B → (G → ℝ) → ℝ) :
    let ε : ℝ := 1/100
    let A (f : G → ℝ) := (∑ g ∈ s, f g) / s.card
    let Z (i : Finset B × Finset B) (g : G) :=
      if good g i.2 then min (W i g) loss else 0
    0 < loss → 0 < p → (∀ i ∈ C, ∀ g, 0 ≤ min (W i g) loss) →
    (∀ P : Finset B, ∀ w : G → ℝ,
      force P w = ((∑ g ∈ s, if good g P then w g else 0) / s.card) * p) →
    (∀ i ∈ C,
        let m := r i * p
        (1-ε/2)*m ≤ force i.2 (W i) ∧
        ∃ u : ℝ, 0 ≤ u ∧ force i.2 (fun g => W i g * (W i g / loss)^u) ≤ ε/2*m) →
    (∀ i ∈ C, ∀ j ∈ C, ¬near i j →
        force (i.2 ∪ j.2) (fun g => W i g * W j g) ≤ (1+ε)*(r i*r j*cost i j)*p) →
    (∀ i ∈ C, (1-ε)*r i ≤ A (Z i)) ∧
    (∀ i ∈ C, ∀ j ∈ C, ¬near i j →
      A (fun g => Z i g * Z j g) ≤ (1+ε)*(r i*r j*cost i j)) := by
  intro ε A Z hl hp tilt planting one two
  have nn i hi g : 0 ≤ W i g := (tilt i hi g).trans (min_le_left _ _)
  constructor
  · intro i hi
    obtain ⟨a,t,h,b⟩ := one i hi
    rw [planting] at a b
    apply le_of_mul_le_mul_right _ hp
    have step :
        ((∑ g ∈ s, if good g i.2 then W i g else 0) / s.card) -
        ((∑ g ∈ s, if good g i.2 then W i g*(W i g/loss)^t else 0) / s.card) ≤ A (Z i) := by
      unfold A
      rw [← sub_div, ← sum_sub_distrib]
      refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
      intro g _
      by_cases e : good g i.2
      · simpa only [Z,if_pos e] using truncateMean _ _ _ (nn i hi g) hl h
      simp [Z,e]
    rw [show (1-ε)*r i*p = (1-ε/2)*(r i*p) - ε/2*(r i*p) by ring]
    refine (sub_le_sub a b).trans ?_
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right step hp.le
  intro i hi j hj h
  have d := two i hi j hj h
  rw [planting] at d
  apply le_of_mul_le_mul_right _ hp
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hp.le) d
  unfold A
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro g _
  by_cases e : good g i.2
  · by_cases f : good g j.2
    · simp only [Z,both,e,f,true_and,if_true]
      exact mul_le_mul (min_le_left _ _) (min_le_left _ _) (tilt j hj g) (nn i hi g)
    simp [Z,both,f]
  simp [Z,both,e]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_erdos_1156.main := by
  intro locate control sparse dense
  have hw : Tendsto (fun n : ℕ => (n : ℝ)^(1/100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/100)).comp tendsto_natCast_atTop_atTop
  refine ⟨fun n => (n : ℝ)^(1/100 : ℝ)/3, hw.atTop_div_const (by norm_num : (0 : ℝ) < 3), fun f => ?_⟩
  filter_upwards [locate, control, sparse, dense] with n h control' sp de
  obtain ⟨b,x,hx⟩ := h.1
  rcases h.2 b x hx (f n) with low | ⟨k,high⟩
  · exact lt_of_le_of_lt low (by norm_num)
  let B := Finset (Fin n)
  let F := Finset B
  let G := SimpleGraph (Fin n)
  let independent (g : G) (U : B) := ∀ u ∈ U, ∀ v ∈ U, ¬ g.Adj u v
  let families (D : G → B → Prop) (g : G) := univ.filter fun U : B => U.card = b ∧ D g U
  let family := families independent
  let good (g : G) (P : F) := ∀ U ∈ P, independent g U
  let hot (H : F) := ((trialSets n).exists.choose b x k H).Nonempty
  let bad (g : G) := hot (family g) ∧ k < chi g
  let ε : ℝ := 1/100
  let num (P : G → Prop) := ((univ.filter P).card : ℝ)
  have hb : num bad / Fintype.card G ≤ 8*ε := by
    rw [← card_univ]
    refine disintegrate univ family bad (by norm_num [ε]) ?_
    intro H s hs
    by_cases hh : hot H
    · obtain ⟨t,ht⟩ := hh
      obtain ⟨_,pos,sm,ret,valid,tilt,pair,fs,cs⟩ := control' b x k H t ht
      have hp := ((trialSets n).exists.choose_spec.2 b x k H t ht).1
      have both (g : G) (P Q : F) : good g (P ∪ Q) ↔ good g P ∧ good g Q := by
        constructor
        · intro h
          exact ⟨fun U hu => h U (mem_union.mpr (Or.inl hu)),
            fun U hu => h U (mem_union.mpr (Or.inr hu))⟩
        rintro ⟨a,b'⟩ U hu
        exact (mem_union.mp hu).elim (a U) (b' U)
      have freq : 0 < (s.card : ℝ) / Fintype.card G :=
        div_pos (Nat.cast_pos.mpr (card_pos.mpr hs)) (by positivity)
      have plant := (show x ≤ 996/1000 ∨ 996/1000 < x from le_or_gt _ _).elim
        (sp b x k H t ht) (de b x k H t ht)
      obtain ⟨law,one,two⟩ := plant
      obtain ⟨first,far⟩ := truncated s good both _ _ _ _ _ _ _ _ hp freq tilt law one two
      refine trialMiss s hs bad _ _ _ _ _ _ _ _ _ pos hp sm ret
        (fun g m v => valid g m v.2) ?_ pair fs cs first far
      intro i hi g
      dsimp only
      split
      · exact tilt i hi g
      exact le_rfl
    rw [L7,sum_eq_zero,zero_div]
    · norm_num [ε]
    intro g hg
    apply if_neg
    intro hg'
    have eq := (mem_filter.mp hg).2
    apply hh
    rw [← eq]
    exact hg'.1
  apply lt_of_le_of_lt high
  exact (add_le_add le_rfl hb).trans_lt (by norm_num [ε])

end OMA.R_erdos_1156_R4
