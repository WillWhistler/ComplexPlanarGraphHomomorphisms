module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryOpenCharge
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryWordMenus
public import SymPlGH.Problem.TwoSorted.TwoSortedStripTerminalMarks

/-!
# Finite raw type in the retained colours

Read each physical tensor at the reference discarded colour at its
ports. The boundary phase is then one, and the linear reading keeps
the target ray. Terminal marks contribute only finitely many
coordinatewise products at the fixed joint two-primary period.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift.Open

open SymPlGH
open scoped Classical BigOperators

noncomputable section

variable {q m n arity : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {word : Fin arity → Bool} (D : TwoPrimaryMarkLift (m := m) (n := n) P R)

/-- The colour of the reference row on each shore over a retained colour. -/
def referenceColour : (Fin n ⊕ Fin n) → (Fin q ⊕ Fin q) :=
  Sum.map (fun x => (D.powered.onShore false).rowNumber.symm (D.reference false,x))
    (fun y => (D.powered.onShore true).rowNumber.symm (D.reference true,y))

/-- The quotient of a reference colour is itself. -/
theorem quotient_reference (x : Fin n ⊕ Fin n) : quotientColour D (referenceColour D x) = x := by
  cases x <;> simp [quotientColour,referenceColour,retained]

/-- Read an actual physical tensor at the fixed reference colours. -/
def referenceRead (arity : ℕ) :
    ((Fin arity → Fin q ⊕ Fin q) → P.field.K) →ₗ[P.field.K]
      ((Fin arity → Fin n ⊕ Fin n) → P.field.K) where
  toFun f colour := f (referenceColour D ∘ colour)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (G : ResidueBoundaryGadget D.inducedGrading word)

private theorem diagonal_reference (colour : Fin arity → Fin n ⊕ Fin n) :
    diagonal D G (referenceColour D ∘ colour) = 1 := by
  unfold diagonal
  apply Finset.prod_eq_one
  intro i _
  rcases read : colour i with x | y
  · simpa only [boundaryGauge,residualGauge,Function.comp_def,read,referenceColour,
      Sum.map_inl,Sum.elim_inl] using D.gaugeRatio_pow_reference false x
        (TwinPhaseCompletionData.boundaryVertexDegree G.input.graph.val (G.ports i))
  · simpa only [boundaryGauge,residualGauge,Function.comp_def,read,referenceColour,
      Sum.map_inr,Sum.elim_inr] using D.gaugeRatio_pow_reference true y
        (TwinPhaseCompletionData.boundaryVertexDegree G.input.graph.val (G.ports i))

/-- The assembled tensor at reference colours is the scale times the original tensor. -/
theorem assemble_reference_tensor (bare : G.UnmarkedTerminals) :
    referenceRead D arity (assemble D G).tensor =
      @SMul.smul P.field.K ((Fin arity → Fin n ⊕ Fin n) → P.field.K) _
        (scale D G : P.field.K) G.tensor := by
  funext colour
  change (assemble D G).tensor (referenceColour D ∘ colour) =
    Mul.mul (α := P.field.K) (scale D G : P.field.K) (G.tensor colour)
  rw [assemble_tensor D G bare,diagonal_reference,mul_one]
  have pin : quotientColour D ∘ (referenceColour D ∘ colour) = colour :=
    funext (fun i => quotient_reference D (colour i))
  rw [pin]

private theorem scale_ne_zero (positive : 0 < q) : (scale D G : P.field.K) ≠ 0 := by
  intro zero
  have z : (scale D G : ℂ) = 0 :=
    by simpa only [map_natCast,map_zero] using congrArg P.field.complexEmbedding zero
  exact Nat.cast_ne_zero.mpr (scale_pos D G positive).ne' z

omit G in
/-- The lift sends each projected unmarked charge frame to one
specific source frame, and projects its rays back by one linear map. -/
theorem finite_unmarkedRaysAt_of_source (positive : 0 < q)
    (charge : ResidueBoundaryGadget.ChargeWord D.inducedGrading word)
    (finite : (ResidueBoundaryGadget.unmarkedRaysAt R word (liftCharge D charge)).Finite) :
    (ResidueBoundaryGadget.unmarkedRaysAt D.inducedGrading word charge).Finite := by
  let source : Set ((Fin arity → Fin q ⊕ Fin q) → P.field.K) :=
    {f | ∃ H : ResidueBoundaryGadget R word,
      H.UnmarkedTerminals ∧ H.charge = liftCharge D charge ∧ H.tensor ≠ 0 ∧ H.tensor = f}
  have eq : projectiveRay P.field.K '' source =
      ResidueBoundaryGadget.unmarkedRaysAt R word (liftCharge D charge) := by
    ext ray
    constructor
    · rintro ⟨_,⟨H,bare,grade,live,rfl⟩,rfl⟩
      exact ⟨H,bare,grade,live,rfl⟩
    · rintro ⟨H,bare,grade,live,rfl⟩
      exact ⟨H.tensor,⟨H,bare,grade,live,rfl⟩,rfl⟩
  have image := finite_projectiveRay_image P.field.K (referenceRead D arity) source (eq.symm ▸ finite)
  apply image.subset
  rintro _ ⟨H,bare,grade,live,rfl⟩
  have actualLive : (assemble D H).tensor ≠ 0 := by
    intro zero
    have h := assemble_reference_tensor D H bare
    rw [zero,map_zero] at h
    let value : (Fin arity → Fin n ⊕ Fin n) → P.field.K := H.tensor
    have vanishes : (scale D H : P.field.K) • value = 0 := h.symm
    exact live ((smul_eq_zero.mp vanishes).resolve_left (scale_ne_zero D H positive))
  have liftedGrade : (assemble D H).charge = liftCharge D charge :=
    (assemble_charge D H bare).trans (congrArg (liftCharge D) grade)
  refine ⟨_,⟨(assemble D H).tensor,⟨assemble D H,assemble_unmarked D H,liftedGrade,actualLive,rfl⟩,rfl⟩,?_⟩
  rw [assemble_reference_tensor D H bare]
  let value : (Fin arity → Fin n ⊕ Fin n) → P.field.K := H.tensor
  exact projectiveRay_smul_nonzero P.field.K _ (scale_ne_zero D H positive) value

omit G in
/-- Finitely many unmarked rays of the source give finitely many unmarked rays of the induced
    palette. -/
theorem finite_unmarkedRays_of_source (positive : 0 < q)
    (finite : (ResidueBoundaryGadget.unmarkedRays R word).Finite) :
    (ResidueBoundaryGadget.unmarkedRays D.inducedGrading word).Finite := by
  apply (ResidueBoundaryGadget.unmarkedRays_finite_iff_all_charges D.inducedGrading word).mpr
  intro charge
  exact finite_unmarkedRaysAt_of_source D positive charge
    ((ResidueBoundaryGadget.unmarkedRays_finite_iff_all_charges R word).mp finite (liftCharge D charge))

private abbrev TerminalTable :=
  {f : Fin n ⊕ Fin n → P.field.K // ∀ x, f x = 0 ∨ f x ^ D.period.twoPeriod = 1}

private def terminalTable
    (roots : ∀ side, ShoreMarkRoots P side D.period.fullPeriod)
    (vertex : ShoreVertices G.input.graph.val) : TerminalTable D := by
  let H := D.inducedProductRoots roots
  cases vertex with
  | inl v =>
    refine ⟨Sum.elim (gradedProductTable D.inducedPalette.leftFields (G.input.leftMarks v)) (fun _ => 1),?_⟩
    rintro (x | y)
    · exact gradedProductTable_rootOrZero _ _ H.leftRootOrZero _ x
    · exact Or.inr (one_pow _)
  | inr v =>
    refine ⟨Sum.elim (fun _ => 1) (gradedProductTable D.inducedPalette.rightFields (G.input.rightMarks v)),?_⟩
    rintro (x | y)
    · exact Or.inr (one_pow _)
    · exact gradedProductTable_rootOrZero _ _ H.rightRootOrZero _ y

private def terminalAction (labels : Fin arity → TerminalTable D) :
    ((Fin arity → Fin n ⊕ Fin n) → P.field.K) →ₗ[P.field.K]
      ((Fin arity → Fin n ⊕ Fin n) → P.field.K) where
  toFun f colour := (∏ i, (labels i).val (colour i)) * f colour
  map_add' f g := by funext colour; simp only [Pi.add_apply,mul_add]
  map_smul' scalar f := by funext colour; simp [smul_eq_mul,mul_left_comm]

end
end SymPlGH.TwoSorted.TwoPrimaryMarkLift.Open
