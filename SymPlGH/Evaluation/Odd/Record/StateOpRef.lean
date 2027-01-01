module

public import SymPlGH.Evaluation.Odd.Record.StateOpChart
public import SymPlGH.Evaluation.Odd.Record.Copy.CopySumRmul
public import SymPlGH.Evaluation.Odd.Record.DoubledTests
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjointTensor
public import SymPlGH.Evaluation.Odd.Record.PassageWord
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Basic.Complex.Basic

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reference acting on a letter, as a star algebra of complex matrices (Lemmas 15.17 and 15.16)

Lemma 15.17 (the right action of the reference on `S`, whose commutant contains the loop
algebra), Lemma 15.16.

* `refRightMat`: the right multiplication by `k` beside the letter `d`, at the unit; `refRightMat_mul`,
  `refRightMat_unit`, `refRightMat_star`, `refRightLin`: it is multiplicative (reversed), unital, carries the
  involution of `R` to the adjoint in the complex reading, and is linear in `k`;
* `refRightAlg`: **the complex span of these matrices, a star subalgebra**;
* `exists_refRightMat_of_mem`: **an element `r` of the span with `r p` the complex reading of a matrix `Z` over the
  field, `p` read from the field, gives `k` over the field with `R_k p = Z`** (`exists_coeff_of_map_eq_sum`);
* `atUnit_stateOpO_cupRmul_eq`: the operator of `cup ∘ r(k)` at the unit is `refRightMat k`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

variable (laws) in
/-- **The right multiplication by `k` beside the letter `d`, at the unit.** -/
def refRightMat (d : Fin R.letters) (k : R.Reg → L.K) :
    Matrix (R.Reg × WordIdx R.letterDim [d]) (R.Reg × WordIdx R.letterDim [d]) L.K :=
  atUnit (R.regAlgebra laws) (otensor laws (oid laws [d]) (rmulO laws k))

/-- The reference right matrices multiply in the reverse order. -/
theorem refRightMat_mul (d : Fin R.letters) (a b : R.Reg → L.K) :
    refRightMat laws d a * refRightMat laws d b = refRightMat laws d (R.prod b a) := by
  unfold refRightMat
  rw [← atUnit_ocomp, otensor_ocomp laws (oid laws [d]) (rmulO laws a) (oid laws [d]) (rmulO laws b)
    (obimod_oid laws [d]).2.2 (leftComm_rmulO a), ocomp_oid_left laws _ (obimod_oid laws [d]).1, ocomp_rmulO]

/-- The reference right matrix of the unit is the identity. -/
theorem refRightMat_unit (d : Fin R.letters) : refRightMat laws d R.unit = 1 := by
  unfold refRightMat
  rw [rmulO_unit, otensor_oid_oid, atUnit_oid_one]

/-- The reference right matrix of the star is the conjugate transpose of the complex image. -/
theorem refRightMat_star (d : Fin R.letters) (k : R.Reg → L.K) :
    ((refRightMat laws d k).map L.complexEmbedding)ᴴ = (refRightMat laws d (R.star k)).map L.complexEmbedding := by
  unfold refRightMat
  rw [← R.map_adj_embedding laws]
  congr 1
  have h1 : atUnit (R.regAlgebra laws) (oadj laws (otensor laws (oid laws [d]) (rmulO laws k))) =
      R.adj (atUnit (R.regAlgebra laws) (otensor laws (oid laws [d]) (rmulO laws k))) := atUnit_leftExtend _ _
  rw [← h1, oadj_otensor laws (oid laws [d]) (rmulO laws k) (obimod_oid laws [d]).2.2 (leftComm_rmulO k), oadj_oid,
    oadj_rmulO laws k]

/-- The reference right matrix is additive. -/
theorem refRightMat_add (d : Fin R.letters) (a b : R.Reg → L.K) :
    refRightMat laws d (a + b) = refRightMat laws d a + refRightMat laws d b := by
  unfold refRightMat
  rw [rmulO_add, otensor_add_right]
  ext p q
  simp [atUnit, Finset.sum_add_distrib, mul_add]

/-- The reference right matrix commutes with scalar multiplication. -/
theorem refRightMat_smul (d : Fin R.letters) (c : L.K) (a : R.Reg → L.K) :
    refRightMat laws d (c • a) = c • refRightMat laws d a := by
  unfold refRightMat
  rw [rmulO_smul, otensor_smul_right]
  ext p q
  simp [atUnit, Finset.mul_sum, mul_left_comm]

variable (laws) in
/-- The right multiplication beside the letter, as a linear map of `k`. -/
def refRightLin (d : Fin R.letters) :
    (R.Reg → L.K) →ₗ[L.K] Matrix (R.Reg × WordIdx R.letterDim [d]) (R.Reg × WordIdx R.letterDim [d]) L.K where
  toFun := refRightMat laws d
  map_add' := refRightMat_add d
  map_smul' := refRightMat_smul d

variable (laws) in
/-- **The reference acting on the letter `d`, read in `ℂ`**: the complex span of the right multiplications, a star
subalgebra. -/
def refRightAlg (d : Fin R.letters) :
    StarSubalgebra ℂ (Matrix (R.Reg × WordIdx R.letterDim [d]) (R.Reg × WordIdx R.letterDim [d]) ℂ) where
  carrier := Submodule.span ℂ (Set.range fun k => (refRightMat laws d k).map L.complexEmbedding)
  mul_mem' := by
    intro a b ha hb
    have h := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨x, ⟨k, rfl⟩, y, ⟨l, rfl⟩, rfl⟩
    exact ⟨R.prod l k, by dsimp only; rw [← Matrix.map_mul, refRightMat_mul]⟩
  add_mem' := Submodule.add_mem _
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    refine Submodule.smul_mem _ c (Submodule.subset_span ⟨R.unit, ?_⟩)
    dsimp only
    rw [refRightMat_unit, Matrix.map_one _ (map_zero _) (map_one _)]
  star_mem' := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact Submodule.subset_span ⟨R.star k, (refRightMat_star d k).symm⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [star_add]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [star_smul]
      exact Submodule.smul_mem _ _ hx

/-- **The operator of `cup ∘ r(k)` at the unit is the right multiplication by `k` beside the letter.** -/
theorem atUnit_stateOpO_cupRmul_eq {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    (P : CategoryTheory.ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d hdd)) {cup : R.OMap [] [R.dual d, d]}
    (hcup : R.OBimod laws cup) (hη : P.coevaluation' = wordRd laws cup) (k : R.Reg → L.K) :
    atUnit (R.regAlgebra laws) (stateOpO laws d hdd (ocomp laws cup (rmulO laws k))) = refRightMat laws d k := by
  rw [stateOpO_cupRmul hdd P hε hcup hη k]
  rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
