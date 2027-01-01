module

public import SymPlGH.Hardness.Ordinary.MomentReaderPair
public import SymPlGH.Hardness.Ordinary.MomentModulusApprox

/-!
# The theta tensor is approximable

See Lemma 37.4. The plane network of the
theta graph, assembled from approximable even pieces in plane order:

* the reader pair (`rpClass_approxEven`), its outer legs led to the outer
  class of the physical mark and to a tag mark by the outer code
  projection, its two output corners tied by the code `F`, and an `F`-port
  mark tied by `F` to one output corner (`rpA`, `rpB`: the port on either
  side of the tag);
* glued along its two output corners to two consecutive marks of the band
  glued with its conjugate reflection (`bandTensorCyclic`), which gives the
  disc of the cable of the port and the tag (`thetaDiscA`, `thetaDiscB`);
* the theta graph: the selected pump on the middle path between the two
  junctions, the disc of one cable and the conjugate reflection of the disc
  of the other on the outer paths, the ports and tags outside, in the plane
  order (port α, tag α, port β, tag β) (`thetaNet`).

`thetaNet_approxEven` proves that this four-mark tensor is approximable even.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-! ### Plane operations at fixed arities -/

/-- The first of six marks is linked by a binary to a new last mark. -/
theorem ApproxEven.link6 {T : (Fin 6 → Fin L.order) → ℂ} {B : (Fin 2 → Fin L.order) → ℂ}
    (hT : T ∈ ApproxEven P L 6) (hB : B ∈ ApproxEven P L 2) :
    (fun x : Fin 6 → Fin L.order => ∑ c, B ![x 5, c] * T ![c, x 0, x 1, x 2, x 3, x 4]) ∈
      ApproxEven P L 6 := by
  have J := ApproxEven.juxt hB hT
  have R := ApproxEven.rotateBlocks (a := 1) (b := 7) J
  have Cp := ApproxEven.cap (k := 6) R
  refine ApproxEven.congr Cp fun x => Finset.sum_congr rfl fun c _ => ?_
  simp only [Function.comp_def]
  congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- The first of five marks is linked by a binary to a new last mark. -/
theorem ApproxEven.link5 {T : (Fin 5 → Fin L.order) → ℂ} {B : (Fin 2 → Fin L.order) → ℂ}
    (hT : T ∈ ApproxEven P L 5) (hB : B ∈ ApproxEven P L 2) :
    (fun x : Fin 5 → Fin L.order => ∑ c, B ![x 4, c] * T ![c, x 0, x 1, x 2, x 3]) ∈
      ApproxEven P L 5 := by
  have J := ApproxEven.juxt hB hT
  have R := ApproxEven.rotateBlocks (a := 1) (b := 6) J
  have Cp := ApproxEven.cap (k := 5) R
  refine ApproxEven.congr Cp fun x => Finset.sum_congr rfl fun c _ => ?_
  simp only [Function.comp_def]
  congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- A binary between the last and the first of three marks. -/
theorem ApproxEven.mul_wrap3 {T : (Fin 3 → Fin L.order) → ℂ} {B : (Fin 2 → Fin L.order) → ℂ}
    (hT : T ∈ ApproxEven P L 3) (hB : B ∈ ApproxEven P L 2) :
    (fun t : Fin 3 → Fin L.order => T t * B ![t 2, t 0]) ∈ ApproxEven P L 3 := by
  have hJ := ApproxEven.juxt hT hB
  have h1 := ApproxEven.rotate (a := 3) hJ
  have h2 := ApproxEven.merge (a := 3) (b := 1) h1
  have h3 := ApproxEven.rotate (a := 2) (ApproxEven.rotate (a := 2) h2)
  have h4 := ApproxEven.merge (a := 2) (b := 1) h3
  have h5 := ApproxEven.rotate (a := 1) h4
  refine ApproxEven.congr h5 fun t => ?_
  simp only [Function.comp_def, copyGatherPins]
  congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- **Gluing two four-mark tensors along two consecutive marks.** -/
theorem ApproxEven.glue44 {A B : (Fin 4 → Fin L.order) → ℂ}
    (hA : A ∈ ApproxEven P L 4) (hB : B ∈ ApproxEven P L 4) :
    (fun x : Fin 4 → Fin L.order => ∑ c', ∑ c, A ![x 2, x 3, c', c] * B ![c, c', x 0, x 1]) ∈
      ApproxEven P L 4 := by
  have J := ApproxEven.juxt hA hB
  have R1 := ApproxEven.rotateBlocks (a := 3) (b := 5) J
  have C1 := ApproxEven.cap (k := 6) R1
  have R2 := ApproxEven.rotateBlocks (a := 5) (b := 1) C1
  have C2 := ApproxEven.cap (k := 4) R2
  refine ApproxEven.congr C2 fun x => Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [Function.comp_def]
  congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> rfl

variable {X : Matrix (Fin L.order) (Fin L.order) ℝ} (C : SeparatedChart P L X)

/-! ### The network -/

/-- The reader pair with its outer legs led to the outer class of the output
corners and to the tag `t`, and its output corners `u`, `v` tied by `F`. -/
def rpLinked (n : ℕ) (u v t : Fin L.order) : ℂ :=
  (∑ c', codeO C ![t, c'] * ∑ c, codeO C ![t, c] * ∑ e, codeO C ![u, e] *
    ∑ g, codeO C ![v, g] * rpClass P L n ![g, v, c, c', u, e]) * codeF C ![u, v]

/-- The reader pair with the port `m` tied to `u`, at marks `(v, t, m, u)`. -/
def rpA (n : ℕ) (v t m u : Fin L.order) : ℂ := codeF C ![m, u] * rpLinked C n u v t

/-- The reader pair with the port `m` tied to `v`, at marks `(m, t, u, v)`. -/
def rpB (n : ℕ) (m t u v : Fin L.order) : ℂ := codeF C ![v, m] * rpLinked C n u v t

/-- The disc of the first cable, at marks `(t, m, v', u')`. -/
def thetaDiscA (n : ℕ) (t m v' u' : Fin L.order) : ℂ :=
  ∑ c', ∑ c, bandTensorCyclic C ![v', u', c', c] * rpA C n c' t m c

/-- The disc of the second cable, at marks `(m, t, v', u')`. -/
def thetaDiscB (n : ℕ) (m t v' u' : Fin L.order) : ℂ :=
  ∑ c', ∑ c, bandTensorCyclic C ![v', u', c', c] * rpB C n m t c c'

/-- **The theta network** at marks `(m₁, t₁, m₃, t₃)`: port and tag of the
first cable, port and tag of the second. -/
def thetaNet (n : ℕ) (x : Fin 4 → Fin L.order) : ℂ :=
  ∑ v', ∑ u', thetaDiscA C n (x 1) (x 0) v' u' * (X v' u' : ℂ) * conj (thetaDiscB C n (x 2) (x 3) v' u')

/-- For a non-hard presentation, an extremal pump and unit diagonal, the linked reader pair is even
    approximable. -/
theorem rpLinked_approxEven (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (hdiag : ∀ a, L.core a a = 1) (n : ℕ) :
    (fun x : Fin 3 → Fin L.order => rpLinked C n (x 0) (x 1) (x 2)) ∈ ApproxEven P L 3 := by
  have hO := codeO_approxEven C nh hX
  have hF := codeF_approxEven C nh hX
  have S1 := ApproxEven.merge (a := 4) (b := 1)
    (ApproxEven.rotateBlocks (a := 1) (b := 5) (ApproxEven.link6 (rpClass_approxEven P L hdiag n) hO))
  have S2 := ApproxEven.merge (a := 3) (b := 1)
    (ApproxEven.link5 (ApproxEven.rotateBlocks (a := 3) (b := 2) S1) hO)
  have S3 := ApproxEven.merge43 (ApproxEven.link4
    (ApproxEven.link4 (ApproxEven.rotateBlocks (a := 1) (b := 3) S2) hO) hO)
  have S4 := ApproxEven.rotateBlocks (a := 2) (b := 1)
    (ApproxEven.mul_wrap3 (ApproxEven.rotateBlocks (a := 1) (b := 2) S3) hF)
  refine ApproxEven.congr S4 fun x => ?_
  rfl

/-- For a non-hard presentation, an extremal pump and unit core diagonal, the first reader-pair
    half is even approximable. -/
theorem rpA_approxEven (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (hdiag : ∀ a, L.core a a = 1) (n : ℕ) :
    (fun x : Fin 4 → Fin L.order => rpA C n (x 0) (x 1) (x 2) (x 3)) ∈ ApproxEven P L 4 := by
  have J := ApproxEven.juxt (codeF_approxEven C nh hX) (rpLinked_approxEven C nh hX hdiag n)
  have R := ApproxEven.merge (a := 3) (b := 1) (ApproxEven.rotateBlocks (a := 3) (b := 2) J)
  refine ApproxEven.congr R fun x => ?_
  rfl

/-- For a non-hard presentation, an extremal pump and unit core diagonal, the second reader-pair
    half is even approximable. -/
theorem rpB_approxEven (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (hdiag : ∀ a, L.core a a = 1) (n : ℕ) :
    (fun x : Fin 4 → Fin L.order => rpB C n (x 0) (x 1) (x 2) (x 3)) ∈ ApproxEven P L 4 := by
  have J := ApproxEven.juxt (codeF_approxEven C nh hX)
    (ApproxEven.rotate (a := 1) (rpLinked_approxEven C nh hX hdiag n))
  have R := ApproxEven.merge (a := 3) (b := 1) (ApproxEven.rotateBlocks (a := 1) (b := 4) J)
  refine ApproxEven.congr R fun x => ?_
  rfl

/-- For a non-hard presentation, an extremal pump and unit core diagonal, the first theta disc is
    even approximable. -/
theorem thetaDiscA_approxEven (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (hdiag : ∀ a, L.core a a = 1) (n : ℕ) :
    (fun x : Fin 4 → Fin L.order => thetaDiscA C n (x 0) (x 1) (x 2) (x 3)) ∈ ApproxEven P L 4 := by
  have G := ApproxEven.glue44 (bandApproxCyclic C nh hX hdiag)
    (ApproxEven.rotate (a := 2) (rpA_approxEven C nh hX hdiag n))
  refine ApproxEven.congr G fun x => ?_
  rfl

/-- For a non-hard presentation, an extremal pump and unit core diagonal, the second theta disc is
    even approximable. -/
theorem thetaDiscB_approxEven (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (hdiag : ∀ a, L.core a a = 1) (n : ℕ) :
    (fun x : Fin 4 → Fin L.order => thetaDiscB C n (x 0) (x 1) (x 2) (x 3)) ∈ ApproxEven P L 4 := by
  have G := ApproxEven.glue44 (bandApproxCyclic C nh hX hdiag)
    (ApproxEven.rotate (a := 2) (ApproxEven.rotate (a := 2) (rpB_approxEven C nh hX hdiag n)))
  refine ApproxEven.congr G fun x => ?_
  rfl

/-- **The theta network is approximable even** (Lemma 37.4). -/
theorem thetaNet_approxEven (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (hdiag : ∀ a, L.core a a = 1) (n : ℕ) : thetaNet C n ∈ ApproxEven P L 4 := by
  have hXb : (fun x : Fin 2 → Fin L.order => (X (x 0) (x 1) : ℂ)) ∈ ApproxEven P L 2 :=
    ApproxEven.classActual hX.1.2
  have DA := ApproxEven.rotate (a := 2) (ApproxEven.rotate (a := 2) (ApproxEven.rotate (a := 2)
    (ApproxEven.mul_wrap (ApproxEven.rotate (a := 2) (thetaDiscA_approxEven C nh hX hdiag n)) hXb)))
  have DB := ApproxEven.reflect (ApproxEven.conj (thetaDiscB_approxEven C nh hX hdiag n))
  have G := ApproxEven.reflect (ApproxEven.glue44 DA DB)
  refine ApproxEven.congr G fun x => ?_
  rfl

end SymPlGH.Hardness.Ordinary.Moments
