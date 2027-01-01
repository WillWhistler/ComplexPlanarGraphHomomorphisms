module

public import SymPlGH.Problem.BlackFace.BlackFaceSeededNativeSiteBands
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSocketCurrent

/-!
# Currents of the serialized checkerboard sites

The numbered contour reads each physical arm and each paired
matrix rail on its original shore. The exit current is compared
at that same boundary vertex of the marked circuit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativeOrderedRailPiece
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
variable (source : SeededCheckerboardInput P)
    (well : (publicBlockFaceMap source.source.graph).WellFormed)
    (v : PublicExteriorSite source.source.graph)

abbrev BlackFaceNumberedSiteCurrent.graph := source.source.graph
open BlackFaceNumberedSiteCurrent
private abbrev nameShore := checkerboardNativeWireShore (graph source) source.success ∘
  checkerboardNativeSocketWire (graph source) source.success source.seed (.inl v)

variable {grade leaf : R.PortCurrent}

private theorem named_exit {n : ℕ}
    (count : (checkerboardArmWord (checkerboardPrintedSiteRow (graph source) v)).length = n+1)
    (site : MarkedRectangularOperator R Fin.elim0 (checkerboardSiteShore (shoreSide v) false n) Fin.elim0
      (checkerboardSiteCurrent grade leaf n))
    (typed : operatorContour (Fin.elim0 : Fin 0 → Bool) (checkerboardSiteShore (shoreSide v) false n) =
      nameShore source v ∘ checkerboardReversedSiteOrder (graph source) well source.success source.seed v n count)
    (p : CheckerboardSiteRailSlot (graph source) v) :
    R.CurrentNeutral (nameShore source v p)
      ((nameSockets site.gadget _ typed).socketCurrent p - checkerboardNativeSiteSocketGrade grade leaf p) := by
  let C := checkerboardReversedSiteArmOrder (graph source) well source.success v n count
  let W := checkerboardNativeExchangedSiteWord (graph source) well source.success source.seed v n count C
  let O := checkerboardReversedSiteOrder (graph source) well source.success source.seed v n count
  obtain ⟨i,rfl⟩ := W.surjective p
  have cast : (finCongr (Nat.zero_add (checkerboardSiteArity n))) (Fin.natAdd 0 i) = i :=
    Fin.ext (by simp)
  have read : O (Fin.natAdd 0 i) = W i := congrArg W cast
  have shore : nameShore source v (W i) = checkerboardSiteShore (shoreSide v) false n i := by
    rw [← read]
    exact (congrFun typed (Fin.natAdd 0 i)).symm.trans (Fin.append_right _ _ _)
  have current : (nameSockets site.gadget O typed).socketCurrent (W i) =
      site.gadget.portCurrent (Fin.natAdd 0 i) :=
    (congrArg (nameSockets site.gadget O typed).socketCurrent read.symm).trans
      (nameSockets_current_at site.gadget O typed _)
  change R.CurrentNeutral (nameShore source v (W i))
    ((nameSockets site.gadget O typed).socketCurrent (W i) - checkerboardNativeSiteSocketGrade grade leaf (W i))
  rw [current,shore]
  obtain ⟨⟨a,k⟩,rfl⟩ := (checkerboardSiteTripleIndex n).surjective i
  have localRead (j : Fin 3) := site.exit (checkerboardSiteTripleIndex n (a,j))
  simp only [checkerboardSiteCurrent_at_triple] at localRead
  refine Fin.cases ?_ (fun j => ?_) k
  · have arm : W (checkerboardSiteTripleIndex n (a,0)) = .inl (C a) :=
      checkerboardNativeExchangedSiteWord_arm (graph source) well source.success source.seed v n count C a
    rw [arm]
    exact localRead 0
  · have black : W (checkerboardSiteTripleIndex n (a,j.succ)) =
        .inr (checkerboardExchangedSiteLeafPair (graph source) source.success source.seed v well (C a),j) :=
      checkerboardNativeExchangedSiteWord_leaf (graph source) well source.success source.seed v n count C a j
    rw [black]
    have choices : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    rcases choices j with rfl | rfl
    · exact localRead 1
    · exact localRead 2

variable (menu : CheckerboardSiteCouponMenu R (shoreSide v) false grade leaf)
    (perArm : shoreComponent R (shoreSide v) grade = -2)
    (legal : R.Law source.source)
    (even : Even (v.elim (graph source).val.leftDegree (graph source).val.rightDegree))

/-- The literal emitted site's named currents satisfy its declared
signed arm and compensating matrix leg grades. -/
theorem checkerboardNumberedExchangedSite_socketGrade (p : CheckerboardSiteRailSlot (graph source) v) :
    R.CurrentNeutral (checkerboardNativeWireShore (graph source) source.success
      (checkerboardNativeSocketWire (graph source) source.success source.seed (.inl v) p))
      ((checkerboardNumberedExchangedSite source well v menu perArm legal even).socketCurrent p -
        checkerboardNativeSiteSocketGrade grade leaf p) := by
  rw [checkerboardNumberedExchangedSite]
  split
  · rename_i empty
    have isolated := checkerboardPrintedArmCount_zero_isolated (graph source) source.success well v empty
    exact ((checkerboardSiteRailSlot_isEmpty source v isolated).false p).elim
  · exact named_exit source well v _ _ _ p

end SymPlGH.Record
