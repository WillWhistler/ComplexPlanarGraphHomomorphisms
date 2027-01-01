module

public import SymPlGH.Hardness.Ordinary.MomentBandApprox
public import SymPlGH.Hardness.Ordinary.ResidualCodes

/-!
# The band tensor is approximable

Lemma 36.1: the
band glued with its conjugate reflection. The four-mark tensor in its plane
cyclic order `(u, w, z, v)` is a constant times the class tensor of the
physical band gadget (`bandClass_approxEven`) multiplied by the four code
projections on the consecutive pairs `(u, w)`, `(w, z)`, `(z, v)`, `(v, u)`
(`bandTensor_eq_gadget`). A binary attached between the last and the first
mark is a juxtaposition followed by two identifications of consecutive
marks (`ApproxEven.mul_wrap`); rotations move every consecutive pair to that
position. So the band tensor is approximable even as soon as the `F`- and
`G`-code projections are (`bandApproxCyclic_of_codes`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **A binary between the last and the first of four marks.** -/
theorem ApproxEven.mul_wrap {T : (Fin 4 → Fin L.order) → ℂ} {B : (Fin 2 → Fin L.order) → ℂ}
    (hT : T ∈ ApproxEven P L 4) (hB : B ∈ ApproxEven P L 2) :
    (fun t : Fin 4 → Fin L.order => T t * B ![t 3, t 0]) ∈ ApproxEven P L 4 := by
  have hJ := ApproxEven.juxt hT hB
  have h1 := ApproxEven.rotate (a := 4) hJ
  have h2 := ApproxEven.merge (a := 4) (b := 1) h1
  have h3 := ApproxEven.rotate (a := 3) (ApproxEven.rotate (a := 3) (ApproxEven.rotate (a := 3) h2))
  have h4 := ApproxEven.merge (a := 3) (b := 1) h3
  have h5 := ApproxEven.rotate (a := 2) h4
  refine ApproxEven.congr h5 fun t => ?_
  simp only [Function.comp_def, copyGatherPins]
  congr 1
  · congr 1
    funext i
    fin_cases i <;> rfl
  · congr 1
    funext i
    fin_cases i <;> rfl

/-- Rotation of four marks by one place. -/
theorem ApproxEven.rot4 {T : (Fin 4 → Fin L.order) → ℂ} (hT : T ∈ ApproxEven P L 4) :
    (fun t : Fin 4 → Fin L.order => T ![t 1, t 2, t 3, t 0]) ∈ ApproxEven P L 4 := by
  refine ApproxEven.congr (ApproxEven.rotate (a := 2) hT) fun t => ?_
  congr 1
  funext i
  fin_cases i <;> rfl

variable {X : Matrix (Fin L.order) (Fin L.order) ℝ} (C : SeparatedChart P L X)

/-- The `F`-code projection as a binary. -/
def codeF (x : Fin 2 → Fin L.order) : ℂ := by
  classical
  exact if sameF C (x 0) (x 1) then 1 else 0

/-- The `G`-code projection as a binary. -/
def codeG (x : Fin 2 → Fin L.order) : ℂ := by
  classical
  exact if sameG C (x 0) (x 1) then 1 else 0

/-- The same-F relation is symmetric. -/
theorem sameF_comm (u v : Fin L.order) : sameF C u v ↔ sameF C v u := by
  unfold sameF; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩

/-- The same-G relation is symmetric. -/
theorem sameG_comm (u v : Fin L.order) : sameG C u v ↔ sameG C v u := by
  unfold sameG; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩

/-- **The band tensor is approximable** in its plane cyclic order `(u, w, z, v)`,
given the approximability of the `F`- and `G`-code projections. -/
theorem bandApproxCyclic_of_codes (hdiag : ∀ a, L.core a a = 1)
    (hF : codeF C ∈ ApproxEven P L 2) (hG : codeG C ∈ ApproxEven P L 2) :
    bandTensorCyclic C ∈ ApproxEven P L 4 := by
  have A1 := ApproxEven.mul_wrap (bandClass_approxEven hdiag) hG
  have A3 := ApproxEven.mul_wrap (ApproxEven.rot4 A1) hF
  have A5 := ApproxEven.mul_wrap (ApproxEven.rot4 A3) hG
  have A7 := ApproxEven.mul_wrap (ApproxEven.rot4 A5) hF
  have A8 := ApproxEven.smul (ApproxEven.rot4 A7)
    ((C.s : ℂ) * ((2 : ℂ) ^ C.e) ^ 2 * (C.h : ℂ) ^ 3)⁻¹
  refine ApproxEven.congr A8 fun t => ?_
  unfold bandTensorCyclic
  rw [bandTensor_eq_gadget]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, codeF, codeG, codeCycle]
  have e : (![t 0, t 1, t 2, t 3] : Fin 4 → Fin L.order) = t := by
    funext i; fin_cases i <;> rfl
  rw [e]
  by_cases h1 : sameF C (t 0) (t 1) <;> by_cases h2 : sameF C (t 3) (t 2) <;>
    by_cases h3 : sameG C (t 0) (t 3) <;> by_cases h4 : sameG C (t 1) (t 2) <;>
    simp_all [sameF_comm C (t 2) (t 3), sameG_comm C (t 3) (t 0)]

/-- **The band tensor is approximable** (Lemma 36.1), in its plane
cyclic order `(u, w, z, v)`. -/
theorem bandApproxCyclic (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (hdiag : ∀ a, L.core a a = 1) : bandTensorCyclic C ∈ ApproxEven P L 4 := by
  refine bandApproxCyclic_of_codes C hdiag ?_ ?_
  · refine ApproxEven.congr (approxEven_fIndicator nh hX C) fun x => ?_
    unfold fIndicator codeF
    split_ifs with h1 h2 h2 <;> simp_all [fClass, sameF, Prod.ext_iff]
  · refine ApproxEven.congr (approxEven_gInd nh hX C) fun x => ?_
    unfold NoPump.gInd codeG
    split_ifs with h1 h2 h2 <;> simp_all [NoPump.gKey, sameG, Prod.ext_iff]

end SymPlGH.Hardness.Ordinary.Moments
