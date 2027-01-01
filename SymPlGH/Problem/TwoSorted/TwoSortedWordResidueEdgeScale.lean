module

public import SymPlGH.Problem.TwoSorted.TwoSortedSingleResidueEdgeScale

/-!
# Fixed edge scalars for legal mark words

Scaling the binary table leaves all mark words and their degree
certificates intact. Each physical edge contributes one power of the
fixed scalar, including every occurrence of a parallel edge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev TwoSortedWordResidueEdgeScale.ValueBits (F : ExactFieldPresentation) : BitEncoding F.K :=
  valueBitEncoding F.toValueCodecPresentation
open TwoSortedWordResidueEdgeScale

/-- Read the same certified word as an input of the edge-scaled palette. -/
def ResiduePalette.wordEdgeScaleEquiv (scale : P.field.K) :
    ResidueInput R ≃ ResidueInput (R.edgeScaled scale) where
  toFun input := ⟨⟨input.val.graph,input.val.leftMarks,input.val.rightMarks⟩,input.property⟩
  invFun input := ⟨⟨input.val.graph,input.val.leftMarks,input.val.rightMarks⟩,input.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Word edge scaling keeps the graph. -/
@[simp] theorem ResiduePalette.wordEdgeScaleEquiv_graph (scale : P.field.K) (input : ResidueInput R) :
    (R.wordEdgeScaleEquiv scale input).val.graph = input.val.graph := rfl

/-- Edge scaling does not change the bit encoding of a residue input. -/
@[simp] theorem ResiduePalette.wordEdgeScaleEquiv_encode (scale : P.field.K) (input : ResidueInput R) :
    (residueInputBits (R.edgeScaled scale)).encode (R.wordEdgeScaleEquiv scale input) =
      (residueInputBits R).encode input := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Edge scaling multiplies the residue value by the scale to the number of edges. -/
theorem ResiduePalette.wordEdgeScaleEquiv_value (scale : P.field.K) (input : ResidueInput R) :
    residueValue (R.edgeScaled scale) (R.wordEdgeScaleEquiv scale input) =
      scale ^ input.val.graph.val.edges.length * residueValue R input := by
  unfold residueValue fieldedValue
  simp only [ResiduePalette.wordEdgeScaleEquiv, Equiv.coe_fn_mk, Presentation.edgeScaled,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_assoc, Finset.mul_sum]

def wordScaleProgram (scale : P.field.K) :
    Program (ResidueInput R) (ResidueInput (R.edgeScaled scale))
      (residueInputBits R) (residueInputBits (R.edgeScaled scale)) :=
  Program.ofPolytime _ _ (R.wordEdgeScaleEquiv scale) (by
    apply PolytimeComputable.transport_encoding (inputMap := id)
      (raw := (Program.identity (residueInputBits R)).polytime)
    · intro _; rfl
    · intro _; rfl)

def wordUnscaleProgram (scale : P.field.K) :
    Program (ResidueInput (R.edgeScaled scale)) (ResidueInput R)
      (residueInputBits (R.edgeScaled scale)) (residueInputBits R) :=
  Program.ofPolytime _ _ (R.wordEdgeScaleEquiv scale).symm (by
    apply PolytimeComputable.transport_encoding (inputMap := id)
      (raw := (Program.identity (residueInputBits (R.edgeScaled scale))).polytime)
    · intro _; rfl
    · intro _; rfl)

def multiplyWordEdgePower (scale : P.field.K) :
    Program (ResidueInput R × P.field.K) P.field.K
      (prodBitEncoding (residueInputBits R) (ValueBits P.field)) (ValueBits P.field) := by
  let graph := (PlaneInput.publicToNumericProgram.comp (fieldedGraphProgram P)).restrictInput
    (predicate := R.Law)
  let read := graph.comp (projectFirst (residueInputBits R) (ValueBits P.field))
  let scalePower := (graphEdgeScalarPowerProgram P.field scale).comp read
  exact (bitizedFieldMultiplicationProgram P.field.toValueCodecPresentation).comp
    (scalePower.fanout (projectSecond (residueInputBits R) (ValueBits P.field)))

set_option backward.isDefEq.respectTransparency false in
theorem multiplyWordEdgePower_run (scale : P.field.K) (input : ResidueInput R) (answer : P.field.K) :
    (multiplyWordEdgePower R scale).run (input,answer) =
      scale ^ input.val.graph.val.edges.length * answer := by
  change (bitizedFieldMultiplicationProgram P.field.toValueCodecPresentation).run
    ((graphEdgeScalarPowerProgram P.field scale).run (PlaneInput.publicToNumericProgram.run
      ((fieldedGraphProgram P).run input.val)),answer) = _
  rw [bitizedFieldMultiplicationProgram_run,fieldedGraphProgram_run,graphEdgeScalarPowerProgram_run]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the unscaled word by one scaled query and the inverse
edge-count power. -/
def ResiduePalette.wordToEdgeScaledFiniteQuery (scale : P.field.K) (nonzero : scale ≠ 0) :
    StructuredFiniteQuery (residueInputBits R) (residueInputBits (R.edgeScaled scale))
      (ValueBits P.field) (ValueBits P.field) (residueValue R) (residueValue (R.edgeScaled scale)) :=
  (ProgramRecovery.toStructuredFiniteQuery {
    transformProgram := wordScaleProgram R scale
    recoverProgram := multiplyWordEdgePower R scale⁻¹
    correct := fun input => by
      change (multiplyWordEdgePower R scale⁻¹).run
        (input,residueValue (P := P.edgeScaled scale) (R.edgeScaled scale) (R.wordEdgeScaleEquiv scale input)) =
          residueValue (P := P) R input
      rw [multiplyWordEdgePower_run,R.wordEdgeScaleEquiv_value,inv_pow,← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ nonzero),one_mul] } 0)

set_option backward.isDefEq.respectTransparency false in
/-- Recover the scaled value by multiplying the unchanged word's
unscaled answer by the edge-count power. -/
def ResiduePalette.edgeScaledToWordFiniteQuery (scale : P.field.K) :
    StructuredFiniteQuery (residueInputBits (R.edgeScaled scale)) (residueInputBits R)
      (ValueBits P.field) (ValueBits P.field) (residueValue (R.edgeScaled scale)) (residueValue R) :=
  (ProgramRecovery.toStructuredFiniteQuery {
    transformProgram := wordUnscaleProgram R scale
    recoverProgram := multiplyWordEdgePower (R.edgeScaled scale) scale
    correct := fun input => by
      let original := (R.wordEdgeScaleEquiv scale).symm input
      change (multiplyWordEdgePower (R.edgeScaled scale) scale).run
        (input,residueValue (P := P) R original) = residueValue (P := P.edgeScaled scale) (R.edgeScaled scale) input
      rw [multiplyWordEdgePower_run]
      have forward := R.wordEdgeScaleEquiv_value scale original
      rw [Equiv.apply_symm_apply] at forward
      exact forward.symm } 0)

end SymPlGH.TwoSorted
