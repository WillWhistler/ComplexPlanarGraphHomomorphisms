module

public import SymPlGH.Paper.Section17StepsSlidingMaps

/-!
# Lemma 17.13 (sliding)

`sliding_maps`: let `U` be a map of `𝒩` to itself obtained, by composition, by `⊗_𝒩` and by closures of strings
of colour wires, from maps `1 ⊗ f` with `f` structural and from the maps `atnum γ` and their adjoints (the class
`Built`). Then `U` is the multiplication by an element `ζ` of the centre, and for every colour wire `c` and two base
points `e`, `e'` that `c` links (`e (𝒩 ⊗ C) e' ≠ 0`), the characters of `ζ` at `e` and at `e'` agree; hence the
character of `ζ` is the same at all base points of a linked class.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumbering
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

local notation "H" => (Fin (n + 2) → F.X s)
local notation "O" => F.regularProjection s n
local notation "m" => F.regularMul s n

/-- An element of the centre that slides through a wire `K` gives the sliding equation of its right
multiplication: `P_{𝒩K} (ρ_z ⊗ 1) = (1 ⊗ ρ_z) P_{𝒩K}`. -/
theorem slide_of_colPassK {YK : Type} [Fintype YK] [DecidableEq YK] (K : F.Carrier YK) {z : H → ℂ}
    (cz : ∀ v u : YK, colPassK F s n K v u z = if v = u then z else 0) :
    numPass F s n (K.pass s) * (rightMulM m z ⊗ₖ (1 : Matrix YK YK ℂ)) =
      ((1 : Matrix YK YK ℂ) ⊗ₖ rightMulM m z) * numPass F s n (K.pass s) := by
  have key : ∀ (u'' u : YK) (x : H → ℂ),
      colPassK F s n K u'' u (prod F s n x z) = prod F s n (colPassK F s n K u'' u x) z := by
    intro u'' u x
    rw [colPassK_mul]
    simp only [cz]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hv; simp [hv, prod_zero_r]
    · simp
  ext ⟨u'', k⟩ ⟨h, u⟩
  have e := congrFun (key u'' u (Pi.single h 1)) k
  have col : ∀ k', colPassK F s n K u'' u (Pi.single h 1) k' = numK F s n K (u'', k') (h, u) := by
    intro k'
    simp [colPassK, Pi.single_apply]
  have rowz : ∀ h', prod F s n (Pi.single h 1) z h' = rightMulM m z h' h := by
    intro h'
    simp [prod, rightMulM, Pi.single_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  calc ∑ x, ∑ y, numPass F s n (K.pass s) (u'', k) (x, y) *
        (rightMulM m z x h * if y = u then 1 else 0)
      = colPassK F s n K u'' u (prod F s n (Pi.single h 1) z) k := by
        simp only [colPassK, rowz]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single u]
        · simp
        · intro b _ hb; simp [hb]
        · simp
    _ = prod F s n (colPassK F s n K u'' u (Pi.single h 1)) z k := e
    _ = _ := by
        rw [← rightMulM_mulVec_eq_prod]
        simp only [Matrix.mulVec, dotProduct, col]
        rw [Finset.sum_eq_single u'']
        · simp
        · intro b _ hb
          refine Finset.sum_eq_zero fun _ _ => ?_
          simp [Ne.symm hb]
        · simp

/-- An element of the centre that slides through the colour wire `c` gives the sliding equation of its right
multiplication: `P_{𝒩C} (ρ_z ⊗ 1) = (1 ⊗ ρ_z) P_{𝒩C}`. -/
theorem slide_of_colPass (c : σ) {z : H → ℂ} (cz : ∀ v u : F.X c, col_pass F s n c v u z = if v = u then z else 0) :
    numPass F s n ((F.lineCarrier c).pass s) * (rightMulM m z ⊗ₖ (1 : Matrix (F.X c) (F.X c) ℂ)) =
      ((1 : Matrix (F.X c) (F.X c) ℂ) ⊗ₖ rightMulM m z) * numPass F s n ((F.lineCarrier c).pass s) :=
  slide_of_colPassK F s n (F.lineCarrier c) cz

/-- A closed element that slides through `K` passes `K` unchanged. -/
theorem colPassK_of_slidesK_unit {YK : Type} [Fintype YK] [DecidableEq YK] (K : F.Carrier YK)
    {t : (Wire.unit F).Y → (Wire.unit F).Y → H → ℂ} (hS : SlidesK F s n K (unitPassK YK) (unitPassK YK) t) :
    ∀ v u : YK, colPassK F s n K v u (t () ()) = if v = u then t () () else 0 := by
  intro v u
  have e := hS v () () u
  simp only [Fintype.univ_unit, Finset.sum_singleton, passK_unit, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  exact e.symm

/-- **Lemma 17.13 (sliding).** Let `U` be a map of `𝒩` to itself that is obtained, by composition, by `⊗_𝒩` and
by closures of strings of colour wires, from maps `1 ⊗ f` with `f` structural and from the maps `atnum γ` and their
adjoints. Then `U` is the multiplication by an element `ζ` of the centre of `𝒩`, and for every colour wire `c` the
characters of `ζ` agree at two base points `e`, `e'` that `c` links, `e (𝒩 ⊗ C) e' ≠ 0`: the character of `ζ` is the
same at all base points of a linked class. -/
theorem sliding_maps (full : Fintype.card (F.X s) = n + 2) {U : MapN F s n (Wire.unit F) (Wire.unit F)}
    (hU : Built F s n (Wire.unit F) (Wire.unit F) U) :
    ∃ ζ : H → ℂ, IsCentral F s n ζ ∧ (∀ k k' : H, U (k, ()) (k', ()) = (leftMulM m ζ * O) k k') ∧
      ∀ (c : σ) (e e' : H → ℂ), BasePoint F s n e → BasePoint F s n e' →
        leftAct F s n e * rightAct F s n ((F.lineCarrier c).pass s) e' ≠ 0 →
        ∀ r r' : ℂ, prod F s n e ζ = r • e → prod F s n e' ζ = r' • e' → r = r' := by
  obtain ⟨t, ⟨hN, hR, hS⟩, rfl⟩ := built_good F s n full hU
  set z := t () () with hz
  have zN : InN F s n z := hN () ()
  have cen : ∀ w, InN F s n w → prod F s n w z = prod F s n z w := by
    intro w hw
    have e := hR w hw () ()
    simp only [Fintype.univ_unit, Finset.sum_singleton, pv_unit F s n hw] at e
    exact e
  have hcen : IsCentral F s n z := ⟨zN, fun w hw => (cen w hw).symm⟩
  have hUO : rightMulM m z * O = rightMulM m z := rightMulM_regularProjection F s n z
  have hl : ∀ x, InN F s n x → rightMulM m z * leftMulM m x = leftMulM m x * rightMulM m z :=
    fun x _ => SymPlGH.Paper.NumberedWires.rightMulM_leftMulM F s n x z
  have hr : ∀ x, InN F s n x → rightMulM m z * rightMulM m x = rightMulM m x * rightMulM m z := by
    intro x hx
    rw [rightMulM_mul_rightMulM, rightMulM_mul_rightMulM, cen x hx]
  have hlm : rightMulM m z = leftMulM m z * O := rightMulM_eq_leftMulM_of_central F s n hcen
  refine ⟨z, hcen, fun k k' => ?_, fun c e e' he he' hlink r r' hr₁ hr₂ => ?_⟩
  · simp only [toMap, Matrix.of_apply]
    rw [← hz, hlm]
  · have cz : ∀ v u : F.X c, col_pass F s n c v u z = if v = u then z else 0 :=
      colPassK_of_slidesK_unit F s n (F.lineCarrier c) (hS c)
    obtain ⟨ζ, hζ, hUζ, link⟩ := sliding F s n (F.lineCarrier c) (rightMulM m z) hUO hl hr
      (slide_of_colPass F s n c cz)
    have eq : ζ = z := by
      have h1 := leftMulM_proj_unit F s n ζ hζ.1
      rw [← hUζ, rightMulM_unit F s n zN] at h1
      exact h1.symm
    rw [← eq] at hr₁ hr₂
    exact link e e' he he' hlink r r' hr₁ hr₂

end SymPlGH.Paper.Section17Steps
