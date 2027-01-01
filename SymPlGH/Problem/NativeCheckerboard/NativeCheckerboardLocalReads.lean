module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardBodyRoster
public import SymPlGH.Problem.Fielded.FieldedOccurrenceChart
public import SymPlGH.Problem.NativeSeam.NativeSeamRosterSelectedMarks

/-!
# Exact local vertex reads of the checkerboard roster

The physical port row of a literal template recovers the old
vertex at each contour index. Lifting equal local reads keeps
the original graph, marks and private-vertex set.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator NativeRailPiece
open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)

/-- The physical local read of a site coupon. -/
abbrev physicalRead {n : ℕ} (c : CheckerboardSiteCoupon n) : LocalCoupon P :=
  let row := (names D n).literalTemplate c
  (row.1,row.2.1)

/-- The physical read of a coupon lists the socket numbers of its ports. -/
theorem physicalRead_port {n : ℕ} (c : CheckerboardSiteCoupon n) (i : Port c) :
    (physicalRead D c).2[i.val]? = some (localSocketNumber ((pieces D c).ports i)) := by
  change (List.ofFn (localSocketNumber ∘ (pieces D c).gadget.ports))[i.val]? = _
  have bound : i.val < (pieces D c).width := i.isLt
  rw [List.getElem?_ofFn,dite_eq_left bound]
  rfl

/-- The physical read of the root coupon is the read of the root gadget. -/
theorem physicalRead_root (n : ℕ) :
    physicalRead D (.inl (0 : Fin 1) : CheckerboardSiteCoupon n) = readCoupon (D.rootAt n).gadget :=
  congrArg (fun row => (row.1,row.2.1)) (root_template D (n := n) 0)

/-- The physical read of the first split coupon is the read of the split gadget. -/
theorem physicalRead_split (n : ℕ) :
    physicalRead D (.inr (.inl ((0 : Fin (n+1)),false))) = readCoupon (D.splitAt n).gadget := by
  have read := congrArg (fun row => (row.1,row.2.1)) (split_template D (0 : Fin (n+1)))
  exact read.trans (by simp only [Fin.val_zero,Nat.sub_zero]; rfl)

/-- The physical read of the first head coupon is the read of the head gadget. -/
theorem physicalRead_firstHead (n : ℕ) :
    physicalRead D (.inr (.inl ((0 : Fin (n+1)),true))) = readCoupon D.head.gadget :=
  congrArg (fun row => (row.1,row.2.1)) (head_template D (0 : Fin (n+1)))

/-- The physical read of the last head coupon is the read of the head gadget. -/
theorem physicalRead_lastHead (n : ℕ) :
    physicalRead D (.inr (.inr (0 : Fin 1)) : CheckerboardSiteCoupon n) = readCoupon D.head.gadget :=
  congrArg (fun row => (row.1,row.2.1)) (last_head_template D (n := n) 0)

/-- Read a common old vertex through an exact equality of local inputs. -/
def sameLocalInput {I J : FieldedInput P} (same : I = J) : FieldedIncidenceEquiv I J :=
  (FieldedOccurrenceChart.refl I).between ((FieldedOccurrenceChart.refl I).castInput same)

/-- Transporting along an equality of fielded inputs preserves local socket numbers of vertices. -/
theorem sameLocalInput_number {I J : FieldedInput P} (same : I = J) (v : ShoreVertices I.graph.val) :
    localSocketNumber ((sameLocalInput same).incidence.vertex v) = localSocketNumber v := by
  subst J
  rfl

/-- Transporting along an equality of fielded inputs preserves edge numbers. -/
theorem sameLocalInput_edgeNumber {I J : FieldedInput P} (same : I = J) (e : Fin I.graph.val.edges.length) :
    ((sameLocalInput same).incidence.edge e).val = e.val := by
  subst J
  rfl

/-- Local socket numbers are injective. -/
theorem localSocket_injective {G : GraphCode} : Function.Injective (localSocketNumber (graph := G)) := by
  rintro (i|i) (j|j) read
  · exact congrArg Sum.inl (Fin.ext (congrArg Prod.snd read))
  · exact (Bool.false_ne_true (congrArg Prod.fst read)).elim
  · exact (Bool.false_ne_true (congrArg Prod.fst read).symm).elim
  · exact congrArg Sum.inr (Fin.ext (congrArg Prod.snd read))

variable {n : ℕ}

private theorem coupon_port_read {k : ℕ} {word : Fin k → Bool} (G : ResidueBoundaryGadget R word) (i : Fin k) :
    (readCoupon G).2[i.val]? = some (localSocketNumber (G.ports i)) := by
  change (List.ofFn (localSocketNumber ∘ G.ports))[i.val]? = _
  rw [List.getElem?_ofFn,dite_eq_left i.isLt]
  rfl

/-- An atomic original gadget and its roster coupon have identical
local port addresses at each physical position. -/
theorem sameRead_port {k : ℕ} {word : Fin k → Bool} (G : ResidueBoundaryGadget R word)
    (c : CheckerboardSiteCoupon n) (read : physicalRead D c = readCoupon G)
    (order : Fin k ≃ Port c) (index : ∀ i, (order i).val = i.val) (i : Fin k) :
    (sameLocalInput (I := G.input) (J := (pieces D c).gadget.input)
      (congrArg Prod.fst read.symm)).incidence.vertex (G.ports i) = (pieces D c).ports (order i) := by
  apply localSocket_injective
  refine (sameLocalInput_number (I := G.input) (J := (pieces D c).gadget.input)
    (congrArg Prod.fst read.symm) (G.ports i)).trans ?_
  have original := coupon_port_read G i
  have written := physicalRead_port D c (order i)
  rw [read,index] at written
  exact Option.some.inj (original.symm.trans written)

/-- Relocating a tail coupon preserves its literal local input, all its
old incidences, and the position of each old physical port. -/
def advanceLocalIncidence (c : BodyCoupon n) :
    FieldedIncidenceEquiv ((bodyNative D n).input c) ((bodyNative D (n+1)).input (advanceCoupon c)) :=
  sameLocalInput (congrArg Prod.fst (advance_local_read D c).symm)

/-- The advance incidence sends the `i`-th port of a coupon to the advanced port of the advanced
    coupon in the next body. -/
theorem advanceLocalIncidence_port (c : BodyCoupon n) (i : Port (.inr c)) :
    (advanceLocalIncidence D c).incidence.vertex ((bodyNative D n).ports c i) =
      (bodyNative D (n+1)).ports (advanceCoupon c) (advancePort c i) := by
  apply localSocket_injective
  refine (sameLocalInput_number
    (I := (bodyNative D n).input c) (J := (bodyNative D (n+1)).input (advanceCoupon c))
    (congrArg Prod.fst (advance_local_read D c).symm) ((bodyNative D n).ports c i)).trans ?_
  have old := physicalRead_port D (.inr c) i
  have new := physicalRead_port D (.inr (advanceCoupon c)) (advancePort c i)
  rw [show (advancePort c i).val = i.val from rfl] at new
  have same := congrArg (fun t : LocalCoupon P => t.2[i.val]?) (advance_local_read D c)
  exact Option.some.inj (old.symm.trans (same.symm.trans new))

end SymPlGH.Record.CheckerboardSiteCoupon
