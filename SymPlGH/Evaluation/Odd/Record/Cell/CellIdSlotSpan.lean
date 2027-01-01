module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftSlotSpanUnit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeSlotSpan
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostBaseNat
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPassMovesColumns
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeTensor
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinCell
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The transport of the identity of every word of the cell reads only the slots of the cell (Section 15)

See Section 15.

* `cellTransport_id_slotSpan`: **the transport of the identity of every word over the alphabet of the cell lies in the
  span of the readings of the slots of the cell beside matrices of the coordinates**: the letters of the wire transport
  to `1`, the probes and the vacuum lifts read only the slots of the cell (`copyTransport_probeL_slotSpan`,
  `copyTransport_probeR_slotSpan`, `cellTransport_lift_slotSpan`), and the span is kept by the tensor rule of the
  transport (`cellTransport_tensorHom`, `slotSpan_rtensor`, `slotSpan_ltensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.FId Notation.LObjY
  Notation.AlphY Notation.CTY Notation.ExtCY_2 Notation.RngY Notation.WAY Notation.CBaseY Notation.LiftsY_2
  Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.bw Notation.EActY Notation.VacY
  Notation.Xc Notation.Wv Notation.SSY

/-- The transport of the identity of a letter of the wire, or of the empty word, lies in the span. -/
theorem cellTransport_id_wire_slotSpan {U : Detectors.Alpha.AWords (LObjY)} (hU : cellWireWords Y U) :
    (CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ U) ∈ SSY U :=
  (congrArg (· ∈ SSY U) (cellTransport_id_wire Y hU)).mpr slotSpan_one

/-- **The span is kept by the tensor rule of open maps**: the right whiskering of a member followed by the left
whiskering of a member through the passage of the reference, read through equivalences of the coordinates. -/
theorem slotSpan_whisker_reix {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {O : OuterOpening F}
    {I : ∀ s : σ, Set (Fin (F.slotCount O.sort s))} {A A' B B' Ua Ub : Type} [Fintype A] [DecidableEq A]
    [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] (P : F.Carrier A)
    {G : Matrix (Fin O.k × A') (Fin O.k × A) ℂ}
    {H : Matrix (Fin O.k × B') (Fin O.k × B) ℂ} (hG : G ∈ slotSpan O I A A') (hH : H ∈ slotSpan O I B B')
    (eu : Ua ≃ A × B) (ev : Ub ≃ A' × B') :
    reix (X := Fin O.k) eu ev (openWhiskerRight B' G * openWhiskerLeft (O.pass P) H) ∈ slotSpan O I Ua Ub := by
  have r := slotSpan_rtensor B' hG
  have l := slotSpan_ltensor (P := P) hH
  rw [← openWhiskerRight_eq_rtensorMat] at r
  rw [ltensorMat_eq_openWhiskerLeft] at l
  exact slotSpan_submatrix (slotSpan_mul r l) ev eu

/-- **The transports of two maps of words reading only the slots of the cell read only them on the tensor
product** (`cellTransport_tensorHom`). -/
theorem cellTransport_tensorHom_slotSpan {U' V W W' : Detectors.Alpha.AWords (LObjY)} (g : U' ⟶ V) (h : W ⟶ W')
    (hg : (CTY) g ∈ slotSpan Y.O (cellSlots Y) (Wv U') (Wv V))
    (hh : (CTY) h ∈ slotSpan Y.O (cellSlots Y) (Wv W) (Wv W')) :
    (CTY) (g ⊗ₘ h) ∈ slotSpan Y.O (cellSlots Y) _ _ := by
  have m := slotSpan_whisker_reix (O := Y.O) (I := cellSlots Y)
    (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U'))) hg hh ((WAY) ((AlphY).rword U') ((AlphY).rword W))
    ((WAY) ((AlphY).rword V) ((AlphY).rword W'))
  have e := cellTransport_tensorHom Y g h
  exact (congrArg (· ∈ slotSpan Y.O (cellSlots Y) _ _) e).mpr m

/-- Membership of the transport of the identity in the span moves along an equality of words. -/
theorem copyTransport_id_mem_of_eq (A B : Detectors.Alpha.AWords (FObjY)) (e : A = B)
    (h : copyTransport Y (𝟙 B) ∈ slotSpan Y.O (cellSlots Y) (FYw[B]) (FYw[B])) :
    copyTransport Y (𝟙 A) ∈ slotSpan Y.O (cellSlots Y) (FYw[A]) (FYw[A]) := by
  subst e
  exact h

/-- The transport of the identity of a probe of the cell carried to the pair of the cell reads only the slots of the
cell. -/
theorem copyTransport_probe_pair₀_slotSpan (b : Bool) :
    copyTransport Y (𝟙 (copyWordAt Y (cellPair₀ Y) (FreeMonoidalCategory.of (Sum.inr (Sum.inl b))))) ∈
      slotSpan Y.O (cellSlots Y) (FYw[copyWordAt Y (cellPair₀ Y) (FreeMonoidalCategory.of (Sum.inr (Sum.inl b)))])
        (FYw[copyWordAt Y (cellPair₀ Y) (FreeMonoidalCategory.of (Sum.inr (Sum.inl b)))]) := by
  cases b
  · exact copyTransport_id_mem_of_eq Y (copyWordAt Y (cellPair₀ Y) (FreeMonoidalCategory.of (Sum.inr (Sum.inl false))))
      (copyProbe Y (.inl Y.lastSlotR)) (copyWordAt_probe Y (cellPair₀ Y) false) (copyTransport_probeL_slotSpan Y)
  · exact copyTransport_id_mem_of_eq Y (copyWordAt Y (cellPair₀ Y) (FreeMonoidalCategory.of (Sum.inr (Sum.inl true))))
      (copyProbe Y (.inr Y.lastSlotL)) (copyWordAt_probe Y (cellPair₀ Y) true) (copyTransport_probeR_slotSpan Y)

/-- **The transport of the identity of every word over the alphabet of the cell reads only the slots of the cell.** -/
theorem cellTransport_id_slotSpan (U : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) :
    (CTY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ U) ∈ SSY U := by
  induction U with
  | of l =>
    rcases l with b | b | x
    · exact cellTransport_id_wire_slotSpan Y (U := FreeMonoidalCategory.of (Sum.inl b)) rfl
    · exact cellTransport_letter_mem Y (Sum.inr (Sum.inl b)) (copyTransport_probe_pair₀_slotSpan Y b)
    · exact cellTransport_lift_slotSpan Y x
  | unit => exact cellTransport_id_wire_slotSpan Y (U := FreeMonoidalCategory.unit) trivial
  | tensor U V hU hV =>
    have h := cellTransport_tensorHom_slotSpan Y (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ U)
      (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ V) hU hV
    have e := MonoidalCategory.id_tensorHom_id (C := Detectors.Alpha.AWords (LObjY)) U V
    exact (congrArg (fun f => (CTY) f ∈ slotSpan Y.O (cellSlots Y) _ _) e).mp h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
