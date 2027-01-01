module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedSubCode

@[expose] public section

attribute [local simp] Function.swap

/-!
# A sub-code given by a code in coordinates of its range (Lemma 15.17)

Lemma 13.28 and Section 15 (codes on ranges).

A special dagger Frobenius product `m₀` with unit `η₀` and identity `1` on `Fin k` inflates along an isometry
`W : X → Fin k` to a special dagger Frobenius product `W m₀ (Wᴴ ⊗ Wᴴ)` with unit `W η₀` and identity `W Wᴴ`
(`specialDaggerFrobeniusMatrix_inflate`, `supportedUnitalProduct_inflate`). So the data of a sub-code of a new code
`L` is given by a code `K₀` on `Fin k` with projection `1` and an isometry `v` into the space of `L` such that the
product and the unit of `K₀` are those of `L` read through `v` and rescaled by `κ`, `κ⁻¹` (`SubCodeData.ofCompressed`):
the projection is `v vᴴ`, and the product and unit cut to it are the inflations of those of `K₀`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

/-! ### Inflating a code along an isometry -/

section Inflate

variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ}

/-- For an isometry `W`, compressing the left unit insertion of `W η₀` by `Wᴴ ⊗ Wᴴ` gives the left
unit insertion of `η₀` times `Wᴴ`. -/
theorem adj_kronecker_mul_insertLeftUnit (W : Matrix X (Fin k) ℂ) (hW : Wᴴ * W = 1) (η₀ : Matrix (Fin k) Unit ℂ) :
    (Wᴴ ⊗ₖ Wᴴ) * insertLeftUnit (W * η₀) = insertLeftUnit η₀ * Wᴴ := by
  have h : Wᴴ * (W * η₀) = η₀ := by rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
  ext ⟨i, j⟩ b
  have e := congrFun (congrFun h i) ()
  simp only [insertLeftUnit, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.submatrix_apply,
    id, Matrix.one_apply, Matrix.conjTranspose_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, ite_mul,
    zero_mul, one_mul]
  rw [← e, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.conjTranspose_apply, Matrix.mul_apply]
  ring

/-- For an isometry `W`, compressing the right unit insertion of `W η₀` by `Wᴴ ⊗ Wᴴ` gives the right
unit insertion of `η₀` times `Wᴴ`. -/
theorem adj_kronecker_mul_insertRightUnit (W : Matrix X (Fin k) ℂ) (hW : Wᴴ * W = 1)
    (η₀ : Matrix (Fin k) Unit ℂ) :
    (Wᴴ ⊗ₖ Wᴴ) * insertRightUnit (W * η₀) = insertRightUnit η₀ * Wᴴ := by
  have h : Wᴴ * (W * η₀) = η₀ := by rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
  ext ⟨i, j⟩ b
  have e := congrFun (congrFun h j) ()
  simp only [insertRightUnit, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.submatrix_apply, id, Matrix.one_apply, Matrix.conjTranspose_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, ite_mul,
    zero_mul, one_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← e, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.conjTranspose_apply, Matrix.mul_apply]
  ring

/-- The leg passed by `multiplyFirstPair` commutes with a map on it. -/
theorem multiplyFirstPair_passing {Y : Type} [Fintype Y] [DecidableEq Y] (m : Matrix Y (Y × Y) ℂ)
    (A : Matrix Y Y ℂ) :
    multiplyFirstPair m * ((1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ A)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ A) * multiplyFirstPair m := by
  ext ⟨x, y⟩ ⟨a, b, c⟩
  simp only [multiplyFirstPair, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.submatrix_apply, id, Matrix.one_apply, Equiv.prodAssoc_symm_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
  rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
  rw [Finset.sum_eq_single y (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp only [ite_true]
  ring

/-- **`multiplyFirstPair` of an inflated product**: up to the projection `W Wᴴ` on the passed leg, it is the
inflation of `multiplyFirstPair`. -/
theorem multiplyFirstPair_inflate (W : Matrix X (Fin k) ℂ) (m₀ : Matrix (Fin k) (Fin k × Fin k) ℂ) :
    (W ⊗ₖ W) * multiplyFirstPair m₀ * (Wᴴ ⊗ₖ (Wᴴ ⊗ₖ Wᴴ)) =
      multiplyFirstPair (W * m₀ * (Wᴴ ⊗ₖ Wᴴ)) * ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ (W * Wᴴ))) := by
  ext ⟨x, y⟩ ⟨a, b, c⟩
  simp only [multiplyFirstPair, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.submatrix_apply, id, Matrix.one_apply, Equiv.prodAssoc_symm_apply, Matrix.conjTranspose_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  symm
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
  rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
  rw [Finset.sum_eq_single y (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp only [ite_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  ring

section Laws

variable (W : Matrix X (Fin k) ℂ) (hW : Wᴴ * W = 1) (m₀ : Matrix (Fin k) (Fin k × Fin k) ℂ)
  (η₀ : Matrix (Fin k) Unit ℂ)

include hW in
/-- For an isometry `W`, `(Wᴴ ⊗ Wᴴ)(W ⊗ W) = 1`. -/
theorem inflate_kron_adj_kron : (Wᴴ ⊗ₖ Wᴴ) * (W ⊗ₖ W) = 1 := by
  rw [← Matrix.mul_kronecker_mul, hW, Matrix.one_kronecker_one]

include hW in
/-- The inflated product absorbs `(Wᴴ ⊗ Wᴴ)(W ⊗ W)` on the right. -/
theorem inflate_mul_kron : W * m₀ * (Wᴴ ⊗ₖ Wᴴ) * (W ⊗ₖ W) = W * m₀ := by
  rw [Matrix.mul_assoc, inflate_kron_adj_kron W hW, Matrix.mul_one]

include hW in
/-- Compressing the inflated product on the left by `Wᴴ` gives `m₀ (Wᴴ ⊗ Wᴴ)`. -/
theorem inflate_adj_mul : Wᴴ * (W * m₀ * (Wᴴ ⊗ₖ Wᴴ)) = m₀ * (Wᴴ ⊗ₖ Wᴴ) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hW, Matrix.one_mul]

include hW in
/-- The range projection `W Wᴴ` fixes the inflated product on the output. -/
theorem inflate_output : W * Wᴴ * (W * m₀ * (Wᴴ ⊗ₖ Wᴴ)) = W * m₀ * (Wᴴ ⊗ₖ Wᴴ) := by
  rw [Matrix.mul_assoc W, inflate_adj_mul W hW, Matrix.mul_assoc]

include hW in
/-- The inflated product absorbs `W Wᴴ ⊗ 1` on the input. -/
theorem inflate_input_left :
    W * m₀ * (Wᴴ ⊗ₖ Wᴴ) * ((W * Wᴴ) ⊗ₖ (1 : Matrix X X ℂ)) = W * m₀ * (Wᴴ ⊗ₖ Wᴴ) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, Matrix.mul_one]

include hW in
/-- The inflated product absorbs `1 ⊗ W Wᴴ` on the input. -/
theorem inflate_input_right :
    W * m₀ * (Wᴴ ⊗ₖ Wᴴ) * ((1 : Matrix X X ℂ) ⊗ₖ (W * Wᴴ)) = W * m₀ * (Wᴴ ⊗ₖ Wᴴ) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, Matrix.mul_one]

include hW in
/-- **A special dagger Frobenius product with identity `1` inflates along an isometry**: `W m₀ (Wᴴ ⊗ Wᴴ)` with unit
`W η₀` is special dagger Frobenius with identity `W Wᴴ`. -/
theorem specialDaggerFrobeniusMatrix_inflate (base : SpecialDaggerFrobeniusMatrix m₀ η₀ 1) :
    SpecialDaggerFrobeniusMatrix (W * m₀ * (Wᴴ ⊗ₖ Wᴴ)) (W * η₀) (W * Wᴴ) := by
  have hmadj : (W * m₀ * (Wᴴ ⊗ₖ Wᴴ))ᴴ = (W ⊗ₖ W) * m₀ᴴ * Wᴴ := by
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hPmadj : ((1 : Matrix X X ℂ) ⊗ₖ (W * Wᴴ)) * (W * m₀ * (Wᴴ ⊗ₖ Wᴴ))ᴴ = (W * m₀ * (Wᴴ ⊗ₖ Wᴴ))ᴴ := by
    rw [hmadj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_assoc W, hW, Matrix.mul_one]
  have hm1P : W * m₀ * (Wᴴ ⊗ₖ Wᴴ) * ((1 : Matrix X X ℂ) ⊗ₖ (W * Wᴴ)) = W * m₀ * (Wᴴ ⊗ₖ Wᴴ) :=
    inflate_input_right W hW m₀
  have hFP := multiplyFirstPair_inflate W m₀
  have hpass := multiplyFirstPair_passing (W * m₀ * (Wᴴ ⊗ₖ Wᴴ)) (W * Wᴴ)
  have hmFP : W * m₀ * (Wᴴ ⊗ₖ Wᴴ) * multiplyFirstPair (W * m₀ * (Wᴴ ⊗ₖ Wᴴ)) =
      W * (m₀ * multiplyFirstPair m₀) * (Wᴴ ⊗ₖ (Wᴴ ⊗ₖ Wᴴ)) := by
    calc W * m₀ * (Wᴴ ⊗ₖ Wᴴ) * multiplyFirstPair (W * m₀ * (Wᴴ ⊗ₖ Wᴴ))
        = W * m₀ * (Wᴴ ⊗ₖ Wᴴ) * ((1 : Matrix X X ℂ) ⊗ₖ (W * Wᴴ)) *
            multiplyFirstPair (W * m₀ * (Wᴴ ⊗ₖ Wᴴ)) := by rw [hm1P]
      _ = W * m₀ * (Wᴴ ⊗ₖ Wᴴ) * ((W ⊗ₖ W) * multiplyFirstPair m₀ * (Wᴴ ⊗ₖ (Wᴴ ⊗ₖ Wᴴ))) := by
          rw [hFP, Matrix.mul_assoc _ ((1 : Matrix X X ℂ) ⊗ₖ (W * Wᴴ)), hpass]
      _ = W * (m₀ * multiplyFirstPair m₀) * (Wᴴ ⊗ₖ (Wᴴ ⊗ₖ Wᴴ)) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, inflate_mul_kron W hW m₀]
          simp only [Matrix.mul_assoc]
  constructor
  · rw [Matrix.mul_assoc (W * m₀), adj_kronecker_mul_insertLeftUnit W hW, ← Matrix.mul_assoc,
      Matrix.mul_assoc W m₀, base.leftUnit, Matrix.mul_one]
  · rw [Matrix.mul_assoc (W * m₀), adj_kronecker_mul_insertRightUnit W hW, ← Matrix.mul_assoc,
      Matrix.mul_assoc W m₀, base.rightUnit, Matrix.mul_one]
  · rw [hmFP, base.assoc]
    have e : W * m₀ * (Wᴴ ⊗ₖ Wᴴ) * ((1 : Matrix X X ℂ) ⊗ₖ (W * m₀ * (Wᴴ ⊗ₖ Wᴴ))) =
        W * m₀ * ((Wᴴ ⊗ₖ (Wᴴ * (W * m₀ * (Wᴴ ⊗ₖ Wᴴ))))) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [e, inflate_adj_mul W hW m₀,
      show Wᴴ ⊗ₖ (m₀ * (Wᴴ ⊗ₖ Wᴴ)) = ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ m₀) * (Wᴴ ⊗ₖ (Wᴴ ⊗ₖ Wᴴ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
    simp only [Matrix.mul_assoc]
  · rw [hmadj]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Wᴴ ⊗ₖ Wᴴ), inflate_kron_adj_kron W hW, Matrix.one_mul, ← Matrix.mul_assoc m₀,
      base.special, Matrix.one_mul]
  · have lhs : (W * m₀ * (Wᴴ ⊗ₖ Wᴴ))ᴴ * (W * m₀ * (Wᴴ ⊗ₖ Wᴴ)) =
        (W ⊗ₖ W) * (m₀ᴴ * m₀) * (Wᴴ ⊗ₖ Wᴴ) := by
      rw [hmadj]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul]
    rw [lhs, base.frobenius, conjTranspose_kronecker, conjTranspose_one, conjTranspose_kronecker,
      conjTranspose_one, ← hPmadj]
    have e2 : ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ (W * Wᴴ))) *
        ((1 : Matrix X X ℂ) ⊗ₖ (W * m₀ * (Wᴴ ⊗ₖ Wᴴ))ᴴ) =
        (1 : Matrix X X ℂ) ⊗ₖ (((1 : Matrix X X ℂ) ⊗ₖ (W * Wᴴ)) * (W * m₀ * (Wᴴ ⊗ₖ Wᴴ))ᴴ) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [← e2, ← Matrix.mul_assoc (multiplyFirstPair (W * m₀ * (Wᴴ ⊗ₖ Wᴴ))), ← hFP, hmadj]
    have e3 : (Wᴴ ⊗ₖ (Wᴴ ⊗ₖ Wᴴ)) * ((1 : Matrix X X ℂ) ⊗ₖ ((W ⊗ₖ W) * m₀ᴴ * Wᴴ)) =
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ m₀ᴴ) * (Wᴴ ⊗ₖ Wᴴ) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        inflate_kron_adj_kron W hW, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc _ (Wᴴ ⊗ₖ (Wᴴ ⊗ₖ Wᴴ)), e3]
    simp only [Matrix.mul_assoc]

include hW in
/-- **A unital product with identity `1` inflates along an isometry** to a product supported on `W Wᴴ`. -/
theorem supportedUnitalProduct_inflate (base : SpecialDaggerFrobeniusMatrix m₀ η₀ 1) :
    SupportedUnitalProduct (W * Wᴴ) (W * m₀ * (Wᴴ ⊗ₖ Wᴴ)) (W * η₀) where
  output := inflate_output W hW m₀
  left_input := inflate_input_left W hW m₀
  right_input := inflate_input_right W hW m₀
  unitSupport := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
  leftUnit := (specialDaggerFrobeniusMatrix_inflate W hW m₀ η₀ base).leftUnit
  rightUnit := (specialDaggerFrobeniusMatrix_inflate W hW m₀ η₀ base).rightUnit
  assoc := (specialDaggerFrobeniusMatrix_inflate W hW m₀ η₀ base).assoc

end Laws

end Inflate

/-! ### The data of a sub-code from a code in coordinates of its range -/

section OfCompressed

variable {q : ℕ} {P : SymPlGH.TwoSorted.Presentation q q} {R₀ : SymPlGH.TwoSorted.ResiduePalette P}
  {D : SymPlGH.TwoSorted.FramedProductData P R₀} {period : ℕ} [NeZero period]
  {pair : OddSupportPair (SymPlGH.TwoSorted.FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

set_option hygiene false in
local notation "Lp" => SymPlGH.TwoSorted.FramedCyclicPresentation.localPalette D period

open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces Word in
/-- **The data of a sub-code from a code on `Fin k` with identity `1`** (Lemma 15.17): an isometry `v` into the
space of `L` reading the product and the unit of `L` as those of the code, rescaled by `κ` and `κ⁻¹`; the range
`v vᴴ` under the projection of `L`, kept by the half-passages of `L` and by the passages of the outer codes, its
opened range a member natural for the outer codes. -/
def SubCodeData.ofCompressed (L : LeftOpenedCode S) {k : ℕ} (m₀ : Matrix (Fin k) (Fin k × Fin k) ℂ)
    (η₀ : Matrix (Fin k) Unit ℂ) (base : SpecialDaggerFrobeniusMatrix m₀ η₀ 1) (κ : ℂ)
    (κ_field : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = κ)
    (v : Matrix L.code.H (Fin k) ℂ) (v_iso : vᴴ * v = 1) (v_algebraic : ∀ i a, IsAlgebraic ℚ (v i a))
    (hm₀ : m₀ = κ • (vᴴ * L.code.m * (v ⊗ₖ v))) (hη₀ : η₀ = κ⁻¹ • (vᴴ * L.code.η))
    (hPv : L.code.P * v = v)
    (passKeep : ∀ g, MatrixPassNatural (L.passW g) (L.passW g) (v * vᴴ))
    (mixKeep : ∀ o, MatrixPassNatural (oldMix S L.code L.word L.emb o)ᴴ (oldMix S L.code L.word L.emb o)ᴴ (v * vᴴ))
    (full : L.emb * (v * vᴴ) * L.embᴴ ∈ (Lp).currentCodeMapBank (shores (openedKeptWord D period L.word))
      (shores (openedKeptWord D period L.word)) (currents (openedKeptWord D period L.word))
      (currents (openedKeptWord D period L.word)) (openedKeptChart S L.word) (openedKeptChart S L.word))
    (oldQ : Carrier.Hom (oldCarrier S L.word) (oldCarrier S L.word) (L.emb * (v * vᴴ) * L.embᴴ)) :
    SubCodeData L k where
  Q := v * vᴴ
  m₁ := v * m₀ * (vᴴ ⊗ₖ vᴴ)
  η₁ := v * η₀
  idem := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc vᴴ, v_iso, Matrix.one_mul]
  adj := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  supp := supportedUnitalProduct_inflate v v_iso m₀ η₀ base
  frob := specialDaggerFrobeniusMatrix_inflate v v_iso m₀ η₀ base
  κ := κ
  κ_field := κ_field
  hm := by
    rw [hm₀, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_assoc]
  hη := by rw [hη₀, Matrix.mul_smul, Matrix.mul_assoc]
  hQP := by rw [← Matrix.mul_assoc, hPv]
  v := v
  v_iso := v_iso
  v_range := rfl
  v_algebraic := v_algebraic
  passKeep := passKeep
  mixKeep := mixKeep
  full := full
  oldQ := oldQ

end OfCompressed

end SymPlGH.Evaluation.Odd.Record
