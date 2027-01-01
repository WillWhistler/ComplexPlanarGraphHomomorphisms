module

public import SymPlGH.Evaluation.Structural.CupTable
public import SymPlGH.Evaluation.Structural.OpenedFusionOff
public import SymPlGH.Evaluation.Structural.OpenedPointCopy
public import SymPlGH.Evaluation.Structural.OpenedComponentLaws

/-!
# The cup table on a unit component

Lemma 17.15, with the group law: on a unit component,
once the fusion table is a group law with the vacuum label as identity, the cup identity reads
`ω (P̂_a ⊗ 1) = ω (1 ⊗ P̂_(a⁻¹))` (`cupTable_inverse`). The cup is COPY after the unit vector
(`CupCopyReading`), and the unit vector lies in the vacuum grade Theorem 13.16.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames
open scoped ComplexOrder

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

/-- **The cup of the strand is COPY after the unit vector**, on the ranges. -/
def CupCopyReading (unit_mem : (fun (_ : Fin (F₁.dim ())) (_ : Unit) => (1 : ℂ)) ∈
      F₁.homSpan .empty (.letter ()))
    (copy_mem : copyMatrix (Fin (F₁.dim ())) ∈
      F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ()))) : Prop :=
  strandCup Φ = strandUnit Φ unit_mem ≫ strandCopy Φ copy_mem

/-- The monoidal structure on `K.Opened₁`. -/
local instance ctInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance ctInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance ctInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib
/-- The braiding on `K.Opened₁`. -/
local instance ctInst4 : BraidedCategory K.Opened₁ := K.openedBraided

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal

attribute [local instance] strandPairingC

variable {copy_mem : copyMatrix (Fin (F₁.dim ())) ∈
    F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ()))}
  (L : CodeLibrary Φ Kin copy_mem)

include L in
/-- **The cup table is the inverse of the group law** (Lemma 17.15): if the fusion table of the
opened projectors is a group law on the labels with the vacuum label as identity, then
`ω (P̂_a ⊗ 1) = ω (1 ⊗ P̂_(a⁻¹))`. -/
theorem cupTable_inverse [Group K.Point] (hc : CapReading (Φ := Φ) (Kin := Kin)) (d : ℕ) (hd : 0 < d)
    (hm : K.ReaderAction d) (hu : K.UnitReading d) (closure : K.OpenedClosure χ d)
    (cupVacuum : CupVacuumReading (Kin := Kin))
    (unit_mem : (fun (_ : Fin (F₁.dim ())) (_ : Unit) => (1 : ℂ)) ∈ F₁.homSpan .empty (.letter ()))
    (vacuum : K.OpenedVacuum χ unit_mem d K.vac)
    (cupCopy : CupCopyReading (Φ := Φ) unit_mem copy_mem)
    (off : ∀ a b c, c ≠ a * b →
      K.projC χ d c ≫ (K.copyC χ copy_mem ≫ (K.projC χ d a ⊗ₘ K.projC χ d b)) = 0)
    (hvac : K.vac = 1) (a : K.Point) :
    K.inComponent χ (strandCup Φ) ≫ (K.projC χ d a ▷ K.strandC χ) =
      K.inComponent χ (strandCup Φ) ≫ (K.strandC χ ◁ K.projC χ d a⁻¹) := by
  have cv := K.cupVacuum_of χ d cupVacuum
  have pw := K.cupRead_finitePowers χ L (K.pointCopy χ) d hd
  obtain ⟨j, -, cupId, nz⟩ := exists_cupPermutation (K.componentClosedRead χ).toPositiveRead (K.projC χ d)
    (fun a => projC_adjoint χ hc d a) (projC_mul K χ d hd hm) (projC_sum K χ d hd hu) d hd K.vac
    closure cv pw
  have unitGrade : ∀ c, c ≠ K.vac →
      K.inComponent χ (strandUnit Φ unit_mem) ≫ K.projC χ d c = 0 := by
    intro c hc1
    rw [← vacuum, Category.assoc, projC_mul K χ d hd hm, ite_eq_right (Ne.symm hc1), Limits.comp_zero]
  have hcup : η_ (K.strandC χ) (K.strandC χ) =
      K.inComponent χ (strandUnit Φ unit_mem) ≫ K.copyC χ copy_mem := by
    rw [coevaluation_strandC, cupCopy, inComponent_map_comp]
  have hj : ∀ a, j a = a⁻¹ := by
    intro a
    have h := cupPermutation_inverse (K.projC χ d) (K.copyC χ copy_mem)
      (K.inComponent χ (strandUnit Φ unit_mem)) K.vac (projC_sum K χ d hd hu) hcup unitGrade
      (fun a b => a * b) off a (j a) ((nz a (j a)).mpr rfl)
    rw [hvac] at h
    exact eq_inv_of_mul_eq_one_right h
  have e := cupId a
  rw [hj] at e
  exact e

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
