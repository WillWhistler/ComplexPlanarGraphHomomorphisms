module

public import SymPlGH.Problem.Placed.PlacedAnchorCap
public import SymPlGH.Problem.Cyclic.CyclicFineWire

/-!
# The copied mask point is transparent on its original neutral shore

The literal mask cap reads the stochastic anchor matrix. Its
positive parallel powers live at the same two-port boundary. The
unit entry at a mask colour fixes their scale, and the whole
neutral passage is an isometry at that point.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.PlacedNeutralClassRectangle

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding)
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}

local notation "read" => P.field.complexEmbedding
local notation "H₀" => (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b))
local notation "Code" => Fin (Fintype.card (Fin q) / S.card)
local notation "word" => (operatorContour (fun _ : Fin 1 => true) (fun _ : Fin 1 => true))

/-- Physical finite ray type makes the copied point transparent
through every original neutral carrier colour. -/
theorem transparent_at_mask {C : MaskedHadamardClassNumbering H₀ S} (G : PlacedNeutralClassRectangle C R)
    (F : MaskedDoubleHadamardForm C) (hadamard : Matrix.IsHadamard H₀) (support : BalancedClassSupport H₀ S)
    {f : Fin q → P.field.K} (M : PlacedUnaryField R true 0 (f ∘ rightUnaryIndex))
    (maskRead : ∀ i, read (f i) = if i ∈ S then 1 else 0)
    (wire : UniformNeutralMarkedOperator R true 1 1) (w : P.field.K) (wLive : w ≠ 0)
    (wireRead : ∀ a b : Fin q, wire.table (controlEmbedding q q a) (controlEmbedding q q b) =
      if a = b then w else 0)
    (finite : (ResidueBoundaryGadget.rays R word).Finite) (j : Code) :
    passageBlock C.neutralPassage j C.referenceClass = if j = C.referenceClass then 1 else 0 := by
  let pins (a b : Fin q) := operatorContour (controlEmbedding q q b) (controlEmbedding q q a)
  let cap := G.placedAnchorCap M wire
  let s := w^2 * M.scale^2 * G.scalar⁻¹ * (S.card : P.field.K)
  have cardLive : (S.card : P.field.K) ≠ 0 := (map_ne_zero read).mp (by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨C.anchor.val,C.anchor.property⟩).ne')
  have live : read s ≠ 0 := (map_ne_zero read).mpr
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ wLive) (pow_ne_zero _ M.scaleLive))
      (inv_ne_zero G.scalarLive)) cardLive)
  have placed (a b : Fin q) : read (cap.gadget.tensor (pins a b)) = read s * (C.anchorCap a b : ℂ) :=
    G.placedAnchorCap_read M maskRead wire w wireRead a b
  have normalized : C.anchorCap = 1 := cap.gadget.anchoredTable_eq_one finite pins C.anchorCap
    (read s) live placed C.anchorCap_nonneg (C.anchorCap_rowSum F hadamard)
    (C.anchorCap_diagonal_ne_zero F hadamard) C.anchor.val (C.anchorCap_at_mask F hadamard _ C.anchor.property)
  have identity : passageBlock C.neutralPassage C.referenceClass C.referenceClass = 1 := by
    ext a b
    rw [← C.anchorCap_read,normalized]
    by_cases same : a = b <;> simp [Matrix.one_apply,same]
  exact transparent_of_anchorCap C.neutralPassage (C.neutralPassage_unitary F hadamard support).1
    C.referenceClass identity j

/-- A common positive period gives the actual neutral carrier wire
used with the two literal mask attachments. -/
theorem transparentAtMask_of_commonPeriod {C : MaskedHadamardClassNumbering H₀ S}
    (G : PlacedNeutralClassRectangle C R) (F : MaskedDoubleHadamardForm C)
    (hadamard : Matrix.IsHadamard H₀) (support : BalancedClassSupport H₀ S)
    {f : Fin q → P.field.K} (M : PlacedUnaryField R true 0 (f ∘ rightUnaryIndex))
    (maskRead : ∀ i, read (f i) = if i ∈ S then 1 else 0)
    (common : R.rightOrder = R.leftOrder) (periodic : ∀ a b, P.block a b ^ R.leftOrder = 1)
    (finite : (ResidueBoundaryGadget.rays R word).Finite) (j : Code) :
    passageBlock C.neutralPassage j C.referenceClass = if j = C.referenceClass then 1 else 0 := by
  let J := cyclicRightFineWire R R.leftOrder R.leftPositive (dvd_refl _) (common ▸ dvd_refl _) 0
  have zero : (fun _ : Fin 1 => ((0 : ℕ) : R.PortCurrent)) = fun _ => 0 := by
    funext i
    exact Nat.cast_zero
  let wire := J.castWordsAndCurrents rfl rfl zero zero
  let w := cyclicFineWireScale (P := P) R.leftOrder 1 0
  have wireRead (a b : Fin q) : wire.table (controlEmbedding q q a) (controlEmbedding q q b) =
      if a = b then w else 0 := by
    rw [show wire.table = J.table from table_castWordsAndCurrents _ _ _ _ _]
    have exactRead := cyclicRightFineWire_table (H := P) R R.leftOrder R.leftPositive (dvd_refl _)
      (common ▸ dvd_refl _) (RingHom.id _) 1 (fun _ _ => by simp) periodic hadamard 0 (.inr a) (.inr b)
    have side : shoreSide (Sum.inr b : Fin q ⊕ Fin q) = true := rfl
    change (cyclicRightFineWire R R.leftOrder R.leftPositive (dvd_refl _) (common ▸ dvd_refl _) 0).table
      (fun _ => .inr a) (fun _ => .inr b) = if a = b then cyclicFineWireScale (P := P) R.leftOrder 1 0 else 0
    simpa only [side,Sum.inr.injEq,and_true] using exactRead
  exact G.transparent_at_mask F hadamard support M maskRead wire w
    (cyclicFineWireScale_ne_zero (P := P) R.leftOrder 1 (Fin.pos C.anchor.val) one_ne_zero 0)
    wireRead finite j

end SymPlGH.TwoSorted.PlacedNeutralClassRectangle
