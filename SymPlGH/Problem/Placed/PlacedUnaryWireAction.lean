module

public import SymPlGH.Problem.Placed.PlacedUnaryField
public import SymPlGH.Problem.Marked.MarkedOpenSiteArc
public import SymPlGH.Problem.CurrentCodeMapBank
public import SymPlGH.Problem.Marked.MarkedChartSupport

/-!
# A unary acting on an original wire

Identifying the unary root with the output of the wire multiplies
each wire row by the literal unary value. The shared output
carries the sum of the two original port currents.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {grade : ZMod (R.shoreOrder side)} {f : UnmarkedUnary.Colour l r side → P.field.K}

local notation "site" => (fun _ : Fin 1 => side)

variable {p q : Fin 1 → R.PortCurrent}
  (W : MarkedRectangularOperator R (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) p q)
  (F : PlacedUnaryField R side grade f)

abbrev unionWord (s : Bool) : Fin 3 → Bool :=
  Fin.append (operatorContour (fun _ : Fin 1 => s) (fun _ : Fin 1 => s)) (fun _ : Fin 1 => s)

abbrev PlacedUnaryWireAction.union : ResidueBoundaryGadget R (unionWord side) := W.gadget.disjointMarked F.gadget
open PlacedUnaryWireAction

theorem tail_typed (i : Fin 2) : unionWord side (Fin.natAdd 1 i) = side := by
  fin_cases i <;> rfl

abbrev gathered := (union W F).gatherMarkedCopy (a := 1) (b := 1) side tail_typed

theorem PlacedUnaryWireAction.word : copyGatherWord (a := 1) (b := 1) (unionWord side) side =
    operatorContour site site := by
  funext i
  fin_cases i <;> rfl

/-- Attach the original unary to the output of the original wire,
retaining the input current and adding the output current. -/
def weightOutputByUnary :
    MarkedRectangularOperator R site site p (fun i => q i + F.gadget.portCurrent 0) where
  gadget := word ▸ gathered W F
  entry i := by
    have h := W.entry 0
    rw [castMarkedWord_current,show i = 0 from Fin.eq_zero i]
    change R.CurrentNeutral side ((gathered W F).portCurrent 0 + p 0)
    rw [show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) from rfl,gatherMarkedCopy_keptCurrent]
    rw [disjointMarked_portCurrent]
    exact h
  exit i := by
    have root := (union W F).gatherMarkedCopy_current_sum (a := 1) (b := 1) side tail_typed
    have h := W.exit 0
    rw [Fin.sum_univ_two,disjointMarked_portCurrent] at root
    rw [castMarkedWord_current,show i = 0 from Fin.eq_zero i]
    change R.CurrentNeutral side ((gathered W F).portCurrent 1 - (q 0 + F.gadget.portCurrent 0))
    change R.CurrentNeutral side ((gathered W F).portCurrent 1 -
      (W.gadget.portCurrent 1 + F.gadget.portCurrent 0)) at root
    have h' : R.CurrentNeutral side (W.gadget.portCurrent 1 - q 0) := h
    rw [show (gathered W F).portCurrent 1 - (q 0 + F.gadget.portCurrent 0) =
      ((gathered W F).portCurrent 1 - (W.gadget.portCurrent 1 + F.gadget.portCurrent 0)) +
        (W.gadget.portCurrent 1 - q 0) from by abel]
    exact R.currentNeutral_add side root h'

/-- The gathered row keeps the original wire coefficient and
the original unary read at exactly that output colour. -/
theorem table_weightOutputByUnary (y x : Fin 1 → Fin l ⊕ Fin r) :
    (W.weightOutputByUnary F).table y x = W.table y x * F.gadget.tensor (fun _ => y 0) := by
  change (MarkedRectangularOperator.weightOutputByUnary W F).gadget.tensor (operatorContour x y) = _
  rw [weightOutputByUnary,castMarkedWord_tensor,gathered,gatherMarkedCopy_tensor]
  have read : SymPlGH.copyGatherPins (a := 1) (b := 1) (operatorContour x y) =
      Fin.append (operatorContour x y) (fun _ : Fin 1 => y 0) := by
    funext i
    fin_cases i <;> rfl
  rw [read,union,disjointMarked_tensor]
  simp only [Function.comp_def,Fin.append_left,Fin.append_right,MarkedRectangularOperator.table,Matrix.of_apply]

end SymPlGH.TwoSorted.MarkedRectangularOperator

namespace SymPlGH.TwoSorted.PlacedUnaryField

open Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {grade : ZMod (R.shoreOrder side)} {f : UnmarkedUnary.Colour l r side → P.field.K}
  (F : PlacedUnaryField R side grade f)

local notation "site" => (fun _ : Fin 1 => side)
local notation "emb" => P.field.complexEmbedding

/-- The action on the full occupied colour chart is the
field's diagonal with its original compensating output current. -/
theorem diagonal_mem_currentCodeMapBank {X : Type} [Fintype X] [DecidableEq X]
    (pins : X ↪ (Fin 1 → Fin l ⊕ Fin r))
    (typed : ∀ x, shoreSide (pins x 0) = side)
    (complete : ∀ y, (∀ j, shoreSide (y j) = side) → y ∈ Set.range pins)
    {p q : Fin 1 → R.PortCurrent}
    (wire : (1 : Matrix X X ℂ) ∈ R.currentCodeMapBank site site p q (physicalPinChart pins) (physicalPinChart pins)) :
    let J := physicalPinChart pins
    Matrix.diagonal (fun x => emb (f ⟨pins x 0,typed x⟩)) ∈
      R.currentCodeMapBank site site p (fun i => q i + F.gadget.portCurrent 0) J J := by
  intro J
  obtain ⟨G,s,sLive,read⟩ := wire
  let D := Matrix.diagonal (fun x => emb (f ⟨pins x 0,typed x⟩))
  let T := G.weightOutputByUnary F
  have pin : J.submatrix pins id = 1 := physicalPinChart_read pins
  have wireRead : (G.table.submatrix pins pins).map emb = emb s • (1 : Matrix X X ℂ) := by
    rw [← Matrix.submatrix_map,read,Matrix.mul_one]
    change emb s • ((J * Jᴴ).submatrix pins pins) = _
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,← Matrix.conjTranspose_submatrix,pin,
      Matrix.conjTranspose_one,Matrix.mul_one]
  refine ⟨T,s*F.scale,mul_ne_zero sLive F.scaleLive,T.table_map_numberedSupport pins pins complete complete emb D _ ?_⟩
  ext x y
  change emb (T.table (pins x) (pins y)) = emb (s*F.scale) * D x y
  have entry := congrFun₂ wireRead x y
  change emb (G.table (pins x) (pins y)) = emb s * (1 : Matrix X X ℂ) x y at entry
  rw [G.table_weightOutputByUnary,F.read ⟨pins x 0,typed x⟩,map_mul,entry,map_mul,map_mul]
  by_cases same : x = y <;> simp [D,Matrix.one_apply,same,mul_assoc]

end SymPlGH.TwoSorted.PlacedUnaryField
