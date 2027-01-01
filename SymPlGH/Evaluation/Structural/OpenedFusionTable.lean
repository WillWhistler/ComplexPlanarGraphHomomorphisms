module

public import SymPlGH.Evaluation.Structural.ComponentScalars
public import SymPlGH.Evaluation.Structural.FusionTableCore
public import SymPlGH.Evaluation.Structural.StrandPairing
public import SymPlGH.Evaluation.Structural.OpenedClosures

/-!
# The fusion table on a unit component

See Lemma 17.15. On a unit component of the first opening the closed
arrows are scalars read by the unit character (`componentClosedRead`), and the native cup and cap
of the strand make it self-dual (`strandPairingC`). The fusion table `off` then follows from the
closed-read argument of `exists_fusion_of_reads`, once the closure, the exposed row, the vacuum
row, the symmetry of the vacuum projector under the cup, the Frobenius identity of COPY, the bent
row and the finiteness of the rays of the pointwise powers of the cup table and of the Gram table
hold on the component (`exists_off_of_component`).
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

/-- The monoidal structure on `K.Opened₁`. -/
local instance ftInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance ftInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance ftInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib
/-- The braiding on `K.Opened₁`. -/
local instance ftInst4 : BraidedCategory K.Opened₁ := K.openedBraided

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal

/-- The read of closed arrows on the component, a faithful positive read. -/
def componentClosedRead : ClosedRead (K.componentDagger χ) where
  read :=
    { toFun := K.componentRead χ
      map_add' := K.componentRead_add χ
      map_smul' := K.componentRead_smul χ }
  eq_smul := K.eq_componentRead_smul χ
  read_id := K.componentRead_id χ
  nonneg := fun f => K.componentRead_square χ f
  faithful := fun f h => K.eq_zero_of_componentRead χ f h

/-- **The strand is self-dual on the component**, by the native cup and cap. -/
@[instance_reducible]
def strandPairingC : ExactPairing (K.strandC χ) (K.strandC χ) where
  coevaluation' := K.inComponent χ (strandCup Φ)
  evaluation' := K.inComponent χ (strandCap Φ)
  coevaluation_evaluation' := by
    have h := congrArg (K.inComponent χ) (strandCup_snake_right (Φ := Φ))
    rw [inComponent_map_comp, inComponent_map_comp, inComponent_map_comp, inComponent_whiskerLeft,
      inComponent_whiskerRight] at h
    exact h
  evaluation_coevaluation' := by
    have h := congrArg (K.inComponent χ) (strandCup_snake_left (Φ := Φ))
    rw [inComponent_map_comp, inComponent_map_comp, inComponent_map_comp, inComponent_whiskerLeft,
      inComponent_whiskerRight] at h
    exact h

attribute [local instance] strandPairingC

/-- The coevaluation of the strand on the component is the strand cup. -/
theorem coevaluation_strandC :
    η_ (K.strandC χ) (K.strandC χ) = K.inComponent χ (strandCup Φ) := rfl

variable (copy_mem : copyMatrix (Fin (F₁.dim ())) ∈
    F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ())))

/-- **The fusion table on a unit component** (Lemma 17.15), from the readings on the component. -/
theorem exists_off_of_component (hc : CapReading (Φ := Φ) (Kin := Kin)) (d : ℕ) (hd : 0 < d)
    (hm : K.ReaderAction d) (hu : K.UnitReading d)
    (closure : K.OpenedClosure χ d)
    (exposed : ∀ a, K.copyC χ copy_mem ≫ (K.projC χ d a ▷ K.strandC χ) ≫
      (K.componentDagger χ).adjoint (K.copyC χ copy_mem) = ((Fintype.card K.Point : ℂ))⁻¹ • 𝟙 _)
    (vacuum : ∀ a, K.copyC χ copy_mem ≫ (K.projC χ d a ⊗ₘ K.projC χ d K.vac) ≫
      (K.componentDagger χ).adjoint (K.copyC χ copy_mem) =
        ((Fintype.card K.Point : ℂ))⁻¹ • K.projC χ d a)
    (cupVacuum : K.inComponent χ (strandCup Φ) ≫ (K.projC χ d K.vac ▷ K.strandC χ) =
      K.inComponent χ (strandCup Φ) ≫ (K.strandC χ ◁ K.projC χ d K.vac))
    (frobenius : (K.copyC χ copy_mem ▷ K.strandC χ) ≫ (α_ _ _ _).hom ≫
      (K.strandC χ ◁ K.inComponent χ (strandCap Φ)) ≫ (ρ_ _).hom =
        (K.componentDagger χ).adjoint (K.copyC χ copy_mem))
    (bent : ∀ b, K.copyC χ copy_mem ≫ (K.strandC χ ◁ pairMate (K.projC χ d b)) ≫
      (K.componentDagger χ).adjoint (K.copyC χ copy_mem) = ((Fintype.card K.Point : ℂ))⁻¹ • 𝟙 _)
    (powersU : (projectiveRay ℂ '' Set.range (fun n : ℕ =>
      (fun p : K.Point × K.Point => cupRead (K.componentClosedRead χ).toPositiveRead (K.projC χ d) p.1 p.2) ^
        (n + 1))).Finite)
    (powersG : (projectiveRay ℂ '' Set.range (fun n : ℕ =>
      (fun p : K.Point × K.Point × K.Point =>
        gramRead (K.componentClosedRead χ).toPositiveRead (K.projC χ d) (K.copyC χ copy_mem) p) ^ (n + 1))).Finite) :
    ∃ out : K.Point → K.Point → K.Point,
      (∀ a b c, c ≠ out a b →
        K.projC χ d c ≫ (K.copyC χ copy_mem ≫ (K.projC χ d a ⊗ₘ K.projC χ d b)) = 0) ∧
      (∀ a, out a K.vac = a) ∧
      (∀ a b, K.projC χ d (out a b) ≫ (K.copyC χ copy_mem ≫
        (K.projC χ d a ⊗ₘ K.projC χ d b)) ≠ 0) ∧
      ∀ c a b, gramRead (K.componentClosedRead χ).toPositiveRead (K.projC χ d) (K.copyC χ copy_mem) (c, a, b) =
        if c = out a b then (d : ℂ) * ((Fintype.card K.Point : ℂ))⁻¹ else 0 :=
  exists_fusion_of_reads (K.componentClosedRead χ).toPositiveRead (K.projC χ d) (K.copyC χ copy_mem)
    (Fintype.card K.Point) d K.vac (fun a => projC_adjoint χ hc d a) (projC_mul K χ d hd hm)
    (projC_sum K χ d hd hu) (Fintype.card_pos_iff.mpr ⟨K.vac⟩) hd closure exposed vacuum cupVacuum
    frobenius bent powersU powersG

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
