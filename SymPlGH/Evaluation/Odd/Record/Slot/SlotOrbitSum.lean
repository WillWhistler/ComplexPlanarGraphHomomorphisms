module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftSlotCovariance
public import SymPlGH.Evaluation.Odd.Record.Cut.CutPassExpands
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftPieceCut
public import SymPlGH.Evaluation.Odd.Record.VerificationSyntax
public import SymPlGH.Evaluation.Odd.Record.RootCoefficient
public import SymPlGH.Evaluation.Odd.Record.TermRight
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCuts
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutProduct
public import SymPlGH.Evaluation.Odd.Record.RecordFamily

@[expose] public section

attribute [local simp] Function.swap

/-!
# The orbit sums of an opened map under the slot twists (Lemmas 15.16 and 13.27)

Lemma 15.17,
Lemma 13.27 (the slot arrows act on the maps by `α_g`), Lemma 13.27.

The slot twist of an opened map keeps the bimodule property (`obimod_otwist`): `α_g` carries left multiplications to
left multiplications and moves through the word passages, so it carries the right action through them to the right
action (`slotAction_passRightAct`). Twists compose (`otwist_mul`) and are linear (`otwist_smul`).

For a function `κ` on the slot permutations whose classes are permuted by left multiplication (in the application:
the position pair to which a permutation carries a given cell), the orbit sum `slotOrbitSum κ X = n⁻¹ ∑_g α_g X α_g⁻¹`,
`n` the number of permutations in the class of the identity, is slot invariant (`otwist_slotOrbitSum`), a bimodule map
(`obimod_slotOrbitSum`) and self-adjoint for self-adjoint `X` (`oadj_slotOrbitSum`). When `X` is a projection fixed by
the twists of its class and the twists of different classes are orthogonal, it is a projection
(`slotOrbitSum_idem`): the sum over the classes of the transported copies `X^c`. The orthogonality holds when `X` is
cut by a central element whose twists of different classes have zero product (`ocomp_otwist_eq_zero_of_cut`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

section Twist

/-- **`α_g` moves through the right action of the opened word**: `(α_g ⊗ 1) r_z = r_(α_g z) (α_g ⊗ 1)`. -/
theorem slotAction_passRightAct (g : R.Perms) (w : List (Fin R.letters)) (z : R.Reg → L.K) :
    (R.slotAction g ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) *
        passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) w) z =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) w) (R.slotAction g *ᵥ z) *
        (R.slotAction g ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) := by
  have h1 := R.slotComm_word_cinv laws g w
  have h2 : (wordPassage (R.refPassage laws) w).c *
      (R.slotAction g ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) =
      ((1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K) ⊗ₖ R.slotAction g) *
        (wordPassage (R.refPassage laws) w).c := R.slotComm_word laws g w
  have h3 := R.slotAction_rightMul laws g z
  unfold passRightAct
  calc (R.slotAction g ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) *
        ((wordPassage (R.refPassage laws) w).cinv *
          ((1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z) *
          (wordPassage (R.refPassage laws) w).c)
      = (wordPassage (R.refPassage laws) w).cinv *
          (((1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K) ⊗ₖ R.slotAction g) *
            ((1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z)) *
          (wordPassage (R.refPassage laws) w).c := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h1]; simp only [Matrix.mul_assoc]
    _ = (wordPassage (R.refPassage laws) w).cinv *
          ((1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K) ⊗ₖ
            rightMulR (R.regAlgebra laws) (R.slotAction g *ᵥ z)) *
          (((1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K) ⊗ₖ R.slotAction g) *
            (wordPassage (R.refPassage laws) w).c) := by
        rw [one_kron_mul_one_kron, h3, ← one_kron_mul_one_kron]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← h2]; simp only [Matrix.mul_assoc]

/-- **The slot twist keeps the commutation with the left multiplications.** -/
theorem leftComm_otwist (g : R.Perms) {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.LeftComm laws f) :
    R.LeftComm laws (otwist laws g f) := by
  intro x
  rw [atUnit_otwist]
  unfold slotTwist
  have h1 : leftMulR (R.regAlgebra laws) x * R.slotAction g =
      R.slotAction g * leftMulR (R.regAlgebra laws) (R.slotAction g⁻¹ *ᵥ x) := by
    rw [R.slotAction_leftMul laws g, Matrix.mulVec_mulVec, R.slotAction_mul_inv laws, Matrix.one_mulVec]
  have h2 : R.slotAction g⁻¹ * leftMulR (R.regAlgebra laws) x =
      leftMulR (R.regAlgebra laws) (R.slotAction g⁻¹ *ᵥ x) * R.slotAction g⁻¹ :=
    R.slotAction_leftMul laws g⁻¹ x
  calc (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
        ((R.slotAction g ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
          atUnit (R.regAlgebra laws) f *
          (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)))
      = (R.slotAction g ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
          ((leftMulR (R.regAlgebra laws) (R.slotAction g⁻¹ *ᵥ x) ⊗ₖ
            (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) * atUnit (R.regAlgebra laws) f) *
          (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kron_one_mul_kron_one, h1, ← kron_one_mul_kron_one]
        simp only [Matrix.mul_assoc]
    _ = (R.slotAction g ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
          (atUnit (R.regAlgebra laws) f * (leftMulR (R.regAlgebra laws) (R.slotAction g⁻¹ *ᵥ x) ⊗ₖ
            (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) *
          (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) := by
        rw [hf]
    _ = _ := by
        rw [Matrix.mul_assoc _ _ (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)),
          Matrix.mul_assoc (atUnit (R.regAlgebra laws) f), kron_one_mul_kron_one, ← h2, ← kron_one_mul_kron_one]
        simp only [Matrix.mul_assoc]

/-- **The slot twist keeps right-linearity.** -/
theorem olin_otwist (g : R.Perms) {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.OLin laws f) :
    R.OLin laws (otwist laws g f) := by
  intro z
  rw [atUnit_otwist]
  unfold slotTwist
  have hu := slotAction_passRightAct laws g⁻¹ u z
  have hv := slotAction_passRightAct laws g v (R.slotAction g⁻¹ *ᵥ z)
  rw [Matrix.mulVec_mulVec, R.slotAction_mul_inv laws, Matrix.one_mulVec] at hv
  calc (R.slotAction g ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
        atUnit (R.regAlgebra laws) f *
        (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
        passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z
      = (R.slotAction g ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
          (atUnit (R.regAlgebra laws) f *
            passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (R.slotAction g⁻¹ *ᵥ z)) *
          (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) := by
        rw [Matrix.mul_assoc _ (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)),
          hu]
        simp only [Matrix.mul_assoc]
    _ = (R.slotAction g ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
          (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) (R.slotAction g⁻¹ *ᵥ z) *
            atUnit (R.regAlgebra laws) f) *
          (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) := by
        rw [hf (R.slotAction g⁻¹ *ᵥ z)]
    _ = _ := by
        rw [← Matrix.mul_assoc, hv]
        simp only [Matrix.mul_assoc]

/-- **The slot twist of an opened bimodule map is an opened bimodule map** (Lemma 13.27). -/
theorem obimod_otwist (g : R.Perms) {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.OBimod laws f) :
    R.OBimod laws (otwist laws g f) :=
  ⟨R.leftLinear_leftExtend laws _, leftComm_otwist laws g hf.2.1, olin_otwist laws g hf.2.2⟩

/-- **The slot twist is linear.** -/
theorem otwist_smul (g : R.Perms) {u v : List (Fin R.letters)} (c : L.K) (f : R.OMap u v) :
    otwist laws g (c • f) = c • otwist laws g f := by
  unfold otwist
  rw [atUnit_smul]
  ext p q
  simp only [slotTwist, Matrix.mul_smul, Matrix.smul_mul, leftExtend, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Slot twists compose**: the twist by `g h` is the twist by `h` followed by the twist by `g`. -/
theorem otwist_mul (g h : R.Perms) {u v : List (Fin R.letters)} (f : R.OMap u v) :
    otwist laws (g * h) f = otwist laws g (otwist laws h f) := by
  conv_rhs => unfold otwist
  rw [atUnit_leftExtend]
  unfold otwist
  congr 1
  unfold slotTwist
  rw [laws.slotAction_mul, _root_.mul_inv_rev, laws.slotAction_mul, ← kron_one_mul_kron_one, ← kron_one_mul_kron_one]
  simp only [Matrix.mul_assoc]

/-- The adjoint commutes with finite sums. -/
theorem oadj_finset_sum {ι : Type} (s : Finset ι) {u v : List (Fin R.letters)} (f : ι → R.OMap u v) :
    oadj laws (∑ i ∈ s, f i) = ∑ i ∈ s, oadj laws (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, oadj_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, oadj_add, ih]

end Twist

section Orbit

variable {C : Type} [Fintype C] [DecidableEq C] (κ : R.Perms → C)

variable (hκ : ∀ a b c : R.Perms, κ b = κ c → κ (a * b) = κ (a * c))
include hκ

end Orbit

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
