module

public import SymPlGH.Bridge.PaletteActual.PaletteActualReflectedReducedGram
public import SymPlGH.Diagram.OrderedGadgetCoefficientChange
public import SymPlGH.Source.ShapeReverseAllPortsPlanarity

/-!
# Actual ordinary conjugate reflections from the palette

Reflect the ordered rows of the source shape, swap the two shores,
and select the stated conjugate-reversed label at each vertex. The
product of the individual label multipliers is the exact scalar of
the reflected boundary tensor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH.Source

variable {K : Type} {d n : ℕ}

/-- Reverse all port rows of a gadget and its local signature arguments. -/
def reverseAllPorts (gadget : OrderedGadget K d n) : OrderedGadget K d n where
  shape := gadget.shape.reverseAllPorts
  boundaryCount_eq := gadget.boundaryCount_eq
  wellFormed := gadget.shape.reverseAllPorts_wellFormed gadget.wellFormed
  signature vertex := ShapeCode.reverseVertexSignature (gadget.signature vertex)

/-- The outer-plane convention is preserved with the whole boundary
rotation reflected together with the vertex rotations. -/
theorem reverseAllPorts_planar (gadget : OrderedGadget K d n)
    (plane : gadget.IsComponentwiseOuterPlane) : gadget.reverseAllPorts.IsComponentwiseOuterPlane :=
  gadget.shape.reverseAllPorts_planar gadget.wellFormed plane

/-- Reversing all ports reads the gadget at the reversed assignment. -/
theorem evaluate_reverseAllPorts [CommSemiring K] (gadget : OrderedGadget K d n)
    (assignment : Fin n → Domain d) :
    gadget.reverseAllPorts.evaluate assignment = gadget.evaluate (assignment ∘ Fin.revPerm) := by
  let code := gadget.shape.reverseVertexPorts
  let well := gadget.shape.reverseVertexPorts_wellFormed gadget.wellFormed
  let signature (v : Fin code.vertexCount) : Signature K d (code.arity v) :=
    ShapeCode.reverseVertexSignature (gadget.signature v)
  change (code.reverseBoundary.denote (code.reverseBoundary_wellFormed well) signature).evaluate
      (assignment ∘ gadget.boundaryEquiv) = gadget.evaluate (assignment ∘ Fin.revPerm)
  have hrev :
      (assignment ∘ gadget.boundaryEquiv) ∘ Fin.revPerm =
        (assignment ∘ Fin.revPerm) ∘ gadget.boundaryEquiv := by
    rcases gadget with ⟨shape, count, valid, table⟩
    cases count
    rfl
  have hboundary := ShapeCode.evaluate_denote_reverseBoundary code well signature
    (assignment ∘ gadget.boundaryEquiv)
  exact hboundary.trans ((congrArg ((code.denote well signature).evaluate) hrev).trans
    (ShapeCode.evaluate_reverseVertexPorts gadget.shape gadget.wellFormed gadget.signature _))

/-- Supply a fixed scalar multiplier to each vertex table. -/
def scaleVertexSignatures [Mul K] (gadget : OrderedGadget K d n)
    (scalar : Fin gadget.shape.vertexCount → K) : OrderedGadget K d n :=
  { gadget with signature := fun v assignment => scalar v * gadget.signature v assignment }

/-- Vertex scalars factor out of the entire ordinary boundary tensor. -/
theorem evaluate_scaleVertexSignatures [CommSemiring K] (gadget : OrderedGadget K d n)
    (scalar : Fin gadget.shape.vertexCount → K) (assignment : Fin n → Domain d) :
    (gadget.scaleVertexSignatures scalar).evaluate assignment =
      (∏ vertex, scalar vertex) * gadget.evaluate assignment := by
  classical
  unfold evaluate HalfEdge.evaluate
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro flags _
  let G := gadget.shape.denote gadget.wellFormed gadget.signature
  let scaled := gadget.scaleVertexSignatures scalar
  let H := scaled.shape.denote scaled.wellFormed scaled.signature
  by_cases h : G.Compatible flags (assignment ∘ gadget.boundaryEquiv)
  · have hs : H.Compatible flags (assignment ∘ scaled.boundaryEquiv) := h
    rw [ite_eq_left hs, ite_eq_left h]
    change (d : K) ^ gadget.shape.circles *
        (∏ v, scalar v * gadget.signature v (G.vertexAssignment flags v)) =
      (∏ v, scalar v) * ((d : K) ^ gadget.shape.circles *
        ∏ v, gadget.signature v (G.vertexAssignment flags v))
    rw [Finset.prod_mul_distrib]
    ac_rfl
  · have hs : ¬ H.Compatible flags (assignment ∘ scaled.boundaryEquiv) := h
    rw [ite_eq_right hs, ite_eq_right h, mul_zero]

end SymPlGH.Diagram.OrderedGadget

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open scoped BigOperators

variable {K : Type} [Field K] {d : ℕ}

/-- An opposite-shore palette label for each conjugate-reversed
primitive table. Each supplied multiple is nonzero in the original
coefficient field. -/
structure OrdinaryPaletteReflectionResources
    (palette : Palette K d) (conjugate : K →+* K) where
  oppositeLabel : (side : Bool) → Fin (paletteSide palette side).length →
    Fin (paletteSide palette (!side)).length
  arity_eq : ∀ side i, ((paletteSide palette (!side)).get (oppositeLabel side i)).arity =
    ((paletteSide palette side).get i).arity
  scalar : (side : Bool) → Fin (paletteSide palette side).length → Kˣ
  table_eq : ∀ side i (assignment : Fin ((paletteSide palette side).get i).arity → Domain d),
    ((paletteSide palette (!side)).get (oppositeLabel side i)).table
      (assignment ∘ Fin.cast (arity_eq side i)) =
      (scalar side i : K) * conjugate
        (((paletteSide palette side).get i).table (assignment ∘ Fin.rev))

namespace OrdinaryPaletteReflectionResources

variable {palette : Palette K d} {conjugate : K →+* K}

private theorem decode_palette_index (side : Bool) (label : Fin (paletteSide palette side).length)
    (arity : ℕ) (ha : ((paletteSide palette side).get label).arity = arity)
    (assignment : Fin arity → Domain d) :
    closedPaletteSignature palette arity (side, label.val) assignment =
      ((paletteSide palette side).get label).table (assignment ∘ Fin.rev ∘ Fin.cast ha) := by
  unfold closedPaletteSignature
  have hi : label.val < (if side then palette.right else palette.left).length := label.isLt
  simp only [hi, dite_true]
  change (if h : arity = ((paletteSide palette side).get label).arity then
    ((paletteSide palette side).get label).table
      (fun port => assignment (Fin.rev (Fin.cast h.symm port))) else 0) = _
  rw [dite_eq_left ha.symm]
  rfl

theorem decoded_opposite_table
    (R : OrdinaryPaletteReflectionResources palette conjugate)
    (side : Bool) (label : Fin (paletteSide palette side).length)
    (arity : ℕ) (ha : ((paletteSide palette side).get label).arity = arity)
    (assignment : Fin arity → Domain d) :
    closedPaletteSignature palette arity (!side, (R.oppositeLabel side label).val) assignment =
      (R.scalar side label : K) *
        conjugate (closedPaletteSignature palette arity (side, label.val) (assignment ∘ Fin.rev)) := by
  subst arity
  rw [decode_palette_index (!side) (R.oppositeLabel side label) _ (R.arity_eq side label),
    decode_palette_index side label _ rfl]
  exact R.table_eq side label (assignment ∘ Fin.rev)

set_option backward.isDefEq.respectTransparency false in
/-- A literal mirror of any actual ordered palette boundary realizes
its conjugate-reversed tensor up to the product of the local scalars. -/
def reflect (R : OrdinaryPaletteReflectionResources palette conjugate)
    {n : ℕ} {word : Fin n → Bool} (source : PaletteFormalBoundary palette word) :
    ActualOrdinaryConjugateReflection conjugate source := by
  let side (v : Fin source.gadget.shape.vertexCount) := (source.cert.labels v).1
  let index (v : Fin source.gadget.shape.vertexCount) :
      Fin (paletteSide palette (side v)).length := (source.cert.supported v).choose
  let mirrorIndex (v : Fin source.gadget.shape.vertexCount) :
      Fin (paletteSide palette (!(side v))).length := R.oppositeLabel (side v) (index v)
  let labels (v : Fin source.gadget.shape.vertexCount) := (!(side v), (mirrorIndex v).val)
  let scale (v : Fin source.gadget.shape.vertexCount) : K := R.scalar (side v) (index v)
  let gadget := (source.gadget.reverseAllPorts.mapCoefficients conjugate).scaleVertexSignatures scale
  have harity (v : Fin source.gadget.shape.vertexCount) :
      ((paletteSide palette (side v)).get (index v)).arity = source.gadget.shape.arity v :=
    (source.cert.supported v).choose_spec.2
  let cert : PaletteFlagGadget palette gadget :=
    { labels := labels
      supported := fun v => ⟨mirrorIndex v, rfl, (R.arity_eq (side v) (index v)).trans (harity v)⟩
      decoded := by
        intro v
        funext assignment
        change scale v * conjugate (source.gadget.signature v (assignment ∘ Fin.rev)) =
          closedPaletteSignature palette (source.gadget.shape.arity v) (labels v) assignment
        have hlabel : (side v, (index v).val) = source.cert.labels v :=
          Prod.ext rfl (source.cert.supported v).choose_spec.1
        rw [source.cert.decoded v, ← hlabel]
        exact (R.decoded_opposite_table (side v) (index v) _ (harity v) assignment).symm
      flagColour := fun flag => !source.cert.flagColour flag
      boundaryColour := fun p => !source.cert.boundaryColour (Fin.rev p)
      alternating := fun flag eq => source.cert.alternating flag (Bool.not_injective eq)
      vertexColour := fun v p => congrArg Bool.not (source.cert.vertexColour v (Fin.rev p))
      boundaryColour_eq := fun p => congrArg Bool.not (source.cert.boundaryColour_eq (Fin.rev p)) }
  have hword : cert.typedColour = oppositeReversedWord word := by
    funext p
    change (!source.cert.boundaryColour (Fin.rev (gadget.codePort p))) = (!word (Fin.rev p))
    have hport : Fin.rev (gadget.codePort p) = source.gadget.codePort (Fin.rev p) := by
      apply Fin.ext
      simp only [Fin.val_rev, PaletteFlagGadget.codePort_val, gadget.boundaryCount_eq]
    rw [hport]
    exact congrArg Bool.not (congrFun source.word (Fin.rev p))
  let diagram : PaletteFormalBoundary palette (oppositeReversedWord word) :=
    ⟨gadget, source.gadget.reverseAllPorts_planar source.planar, cert, hword⟩
  refine { diagram := diagram, scalar := ∏ v, scale v
           scalar_ne_zero := Finset.prod_ne_zero_iff.mpr (fun v _ => (R.scalar (side v) (index v)).ne_zero)
           sourceValue_eq := ?_ }
  intro assignment
  change (source.gadget.reverseAllPorts.mapCoefficients conjugate |>.scaleVertexSignatures scale).evaluate
      assignment = _
  rw [OrderedGadget.evaluate_scaleVertexSignatures, OrderedGadget.evaluate_mapCoefficients,
    OrderedGadget.evaluate_reverseAllPorts]
  rfl

end OrdinaryPaletteReflectionResources

end SymPlGH.Bridge
