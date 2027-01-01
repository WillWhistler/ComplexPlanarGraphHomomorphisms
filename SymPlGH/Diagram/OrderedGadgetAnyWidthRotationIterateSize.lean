module

public import SymPlGH.Diagram.OrderedGadgetAnyWidthMachine
public import SymPlGH.Diagram.CodeRawBackedSameSize
public import SymPlGH.Diagram.OrderedGadgetRotation

/-!
# Uniform size envelope for repeated boundary rotation

One rotation preserves all shape dimensions and every vertex label.
Consequently, any number of rotations has the same polynomial encoded-size
bound in the *initial* gadget word. This bound applies to every intermediate
state of a unary-controlled rotation loop.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity

variable {R : Type} {d : ℕ}

private theorem rotateExternal_shape_dimensions
    {n : ℕ} (gadget : OrderedGadget R d n) :
    gadget.rotateExternal.shape.flag_count = gadget.shape.flag_count ∧
    gadget.rotateExternal.shape.vertexCount = gadget.shape.vertexCount ∧
    gadget.rotateExternal.shape.boundaryCount = gadget.shape.boundaryCount ∧
    gadget.rotateExternal.shape.portCount = gadget.shape.portCount ∧
    gadget.rotateExternal.shape.circles = gadget.shape.circles := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Repeated rotation preserves every shape dimension and its circle count. -/
theorem rotateExternalN_shape_dimensions
    {n : ℕ} (steps : ℕ) (gadget : OrderedGadget R d n) :
    (gadget.rotateExternalN steps).shape.flag_count = gadget.shape.flag_count ∧
    (gadget.rotateExternalN steps).shape.vertexCount = gadget.shape.vertexCount ∧
    (gadget.rotateExternalN steps).shape.boundaryCount = gadget.shape.boundaryCount ∧
    (gadget.rotateExternalN steps).shape.portCount = gadget.shape.portCount ∧
    (gadget.rotateExternalN steps).shape.circles = gadget.shape.circles := by
  induction steps generalizing gadget with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ steps induction =>
      rw [rotateExternalN_succ]
      have h := induction gadget.rotateExternal
      have hstep := rotateExternal_shape_dimensions gadget
      exact ⟨h.1.trans hstep.1,
        h.2.1.trans hstep.2.1,
        h.2.2.1.trans hstep.2.2.1,
        h.2.2.2.1.trans hstep.2.2.2.1,
        h.2.2.2.2.trans hstep.2.2.2.2⟩

private theorem rotateExternalN_labelSize
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    {n : ℕ} (steps : ℕ) (gadget : OrderedGadget R d n) :
    (finitePiBitEncoding
      (fun vertex : Fin (gadget.rotateExternalN steps).shape.vertexCount =>
        signatureEncoding
          ((gadget.rotateExternalN steps).shape.arity vertex))).size
        (gadget.rotateExternalN steps).signature =
      (finitePiBitEncoding
        (fun vertex : Fin gadget.shape.vertexCount =>
          signatureEncoding (gadget.shape.arity vertex))).size
            gadget.signature := by
  induction steps generalizing gadget with
  | zero => rfl
  | succ steps induction =>
      rw [rotateExternalN_succ]
      calc
        _ = (finitePiBitEncoding
            (fun vertex : Fin gadget.rotateExternal.shape.vertexCount =>
              signatureEncoding
                (gadget.rotateExternal.shape.arity vertex))).size
              gadget.rotateExternal.signature := induction gadget.rotateExternal
        _ = _ := rfl

/-- A gadget can be rotated any input-paid number of times without its
intermediate raw-backed representation growing beyond one fixed polynomial
of the initial complete word. -/
theorem rotateExternalN_rawBacked_size_le
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    {n : ℕ} (steps : ℕ) (gadget : OrderedGadget R d n) :
    (rawBackedBitEncoding signatureEncoding).size
        (gadget.rotateExternalN steps) ≤
      (2 * (1000 * 125001 ^ 3) + 2) *
        ((rawBackedBitEncoding signatureEncoding).size gadget + 1) ^ 9 := by
  let inputSize := (rawBackedBitEncoding signatureEncoding).size gadget
  let shapeSize := ShapeCode.rawBackedBitEncoding.size gadget.shape
  let labelSize :=
    (finitePiBitEncoding
      (fun vertex : Fin gadget.shape.vertexCount =>
        signatureEncoding (gadget.shape.arity vertex))).size
          gadget.signature
  have hdimensions := rotateExternalN_shape_dimensions steps gadget
  have hshape := ShapeCode.rawBacked_size_le_of_same_dimensions
    gadget.shape (gadget.rotateExternalN steps).shape
    hdimensions.1 hdimensions.2.1 hdimensions.2.2.1
    hdimensions.2.2.2.1 hdimensions.2.2.2.2
  have hlabels := rotateExternalN_labelSize
    signatureEncoding steps gadget
  have hinput : inputSize = 2 * shapeSize + 1 + labelSize := by
    change (LabelledCode.rawBackedBitEncoding signatureEncoding).size
      gadget.toLabelledCode = _
    rw [LabelledCode.rawBackedBitEncoding_size]
    rfl
  have houtput :
      (rawBackedBitEncoding signatureEncoding).size
          (gadget.rotateExternalN steps) =
        2 * ShapeCode.rawBackedBitEncoding.size
          (gadget.rotateExternalN steps).shape + 1 + labelSize := by
    change (LabelledCode.rawBackedBitEncoding signatureEncoding).size
      (gadget.rotateExternalN steps).toLabelledCode = _
    rw [LabelledCode.rawBackedBitEncoding_size]
    change 2 * ShapeCode.rawBackedBitEncoding.size
        (gadget.rotateExternalN steps).shape + 1 +
      (finitePiBitEncoding
        (fun vertex : Fin (gadget.rotateExternalN steps).shape.vertexCount =>
          signatureEncoding
            ((gadget.rotateExternalN steps).shape.arity vertex))).size
          (gadget.rotateExternalN steps).signature = _
    rw [hlabels]
  have hshapeInput : shapeSize ≤ inputSize := by omega
  have hlabelInput : labelSize ≤ inputSize := by omega
  have hshapePower :
      (shapeSize + 1) ^ 9 ≤ (inputSize + 1) ^ 9 := by gcongr
  have hbase : inputSize + 1 ≤ (inputSize + 1) ^ 9 := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by omega : 1 ≤ inputSize + 1)
        (by omega : 1 ≤ 9))
  have hshapeFinal :
      ShapeCode.rawBackedBitEncoding.size
          (gadget.rotateExternalN steps).shape ≤
        (1000 * 125001 ^ 3) * (inputSize + 1) ^ 9 := by
    exact hshape.trans (Nat.mul_le_mul_left _ hshapePower)
  rw [houtput]
  dsimp [inputSize] at *
  omega

end SymPlGH.Diagram.OrderedGadget
