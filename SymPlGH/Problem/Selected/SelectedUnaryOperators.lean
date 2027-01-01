module

public import SymPlGH.Problem.Selected.SelectedUnaryComparisons
public import SymPlGH.Problem.Native.NativeAnchoredProjections

/-!
# Native operator transport under selected unary augmentation

Use the compensated current at the incident shore of each terminal.
This keeps the same charged operator cuts and matching rules. On a
neutral cut the same normalized anchored channel is available on
both palettes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Matrix Classical

variable {l r a b n : ℕ} {P : Presentation l r} {R : ResiduePalette P}

namespace PlacedUnaryPalette

variable (A : PlacedUnaryPalette R)

theorem assemble_current {word : Fin n → Bool} (H : ResidueBoundaryGadget A.residuePalette word)
    (i : Fin n) :
    if word i then ((OpenInput.assemble A H).portCurrent i).2 = (H.portCurrent i).2
    else ((OpenInput.assemble A H).portCurrent i).1 = (H.portCurrent i).1 := by
  have type := (H.typed i).symm
  cases port : H.ports i with
  | inl v =>
    have shore : word i = false := type.trans (congrArg shoreSide port)
    simpa only [shore,Bool.false_eq_true,ite_false] using OpenInput.assemble_leftPortCurrent A H port
  | inr v =>
    have shore : word i = true := type.trans (congrArg shoreSide port)
    simpa only [shore,ite_true] using OpenInput.assemble_rightPortCurrent A H port

theorem neutral_add_of_current (side : Bool) (new old signed : R.PortCurrent)
    (same : if side then new.2 = old.2 else new.1 = old.1)
    (h : R.CurrentNeutral side (old + signed)) : R.CurrentNeutral side (new + signed) := by
  cases side
  · exact (congrArg (fun t : ZMod R.leftOrder => t+signed.1=0) (show new.1=old.1 from same)).mpr h
  · exact (congrArg (fun t : ZMod R.rightOrder => t+signed.2=0) (show new.2=old.2 from same)).mpr h

theorem neutral_sub_of_current (side : Bool) (new old signed : R.PortCurrent)
    (same : if side then new.2 = old.2 else new.1 = old.1)
    (h : R.CurrentNeutral side (old - signed)) : R.CurrentNeutral side (new - signed) := by
  cases side
  · exact (congrArg (fun t : ZMod R.leftOrder => t-signed.1=0) (show new.1=old.1 from same)).mpr h
  · exact (congrArg (fun t : ZMod R.rightOrder => t-signed.2=0) (show new.2=old.2 from same)).mpr h

variable {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  (G : MarkedRectangularOperator A.residuePalette u v p q)

/-- Replace every augmented mark by its actual old-palette gadget
on the same ordered input and output currents. -/
def assembleOperator : MarkedRectangularOperator R u v p q where
  gadget := OpenInput.assemble A G.gadget
  entry i := by
    let k := Fin.castAdd b i.rev
    have type : operatorContour u v k = u i := by simp [k,operatorContour]
    have same := A.assemble_current G.gadget k
    rw [type] at same
    exact neutral_add_of_current (u i) ((OpenInput.assemble A G.gadget).portCurrent k)
      (G.gadget.portCurrent k) (p i) same (G.entry i)
  exit i := by
    let k := Fin.natAdd a i
    have type : operatorContour u v k = v i := Fin.append_right _ _ _
    have same := A.assemble_current G.gadget k
    rw [type] at same
    exact neutral_sub_of_current (v i) ((OpenInput.assemble A G.gadget).portCurrent k)
      (G.gadget.portCurrent k) (q i) same (G.exit i)

/-- The transported operator has the same map up to its explicit
nonzero site multiplier. -/
theorem assembleOperator_table :
    (A.assembleOperator G).table = OpenInput.totalScale A G.gadget •
      (show Matrix (Fin b → Fin l ⊕ Fin r) (Fin a → Fin l ⊕ Fin r) P.field.K from G.table) := by
  ext y x
  exact OpenInput.assemble_tensor A G.gadget (operatorContour x y)

end PlacedUnaryPalette

namespace SelectedUnaryBank

variable (B : SelectedUnaryBank R) (roots : ProductRootResources B.seed.presentation)

local notation "Augmented" => PlacedUnaryPalette.product (SelectedUnaryBank.seed B) roots
local notation "Q" => PlacedUnaryPalette.presentation Augmented
local notation "S" => PlacedUnaryPalette.residuePalette Augmented

variable {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  (G : MarkedRectangularOperator R u v p q)

end SelectedUnaryBank

end SymPlGH.TwoSorted
