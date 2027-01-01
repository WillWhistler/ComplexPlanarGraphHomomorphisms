module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardFineSiteTable
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSeededWireRead

/-!
# Fine-colour coefficients at the printed checkerboard sites

The exchanged contour sends each arm to its literal negative
edge and keeps the row and column order of its paired leaf.
All assignments read the original marked word on the fine
site colour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.CheckerboardSiteCoupon SymPlGH.TwoSorted.NativeOrderedRailPiece
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {grade leaf : R.PortCurrent}
    (input : SeededCheckerboardInput P)
    (well : (publicBlockFaceMap input.source.graph).WellFormed)
    (v : PublicExteriorSite input.source.graph)

abbrev graph_blackFaceNativeSeededSiteRead := input.source.graph
abbrev BlackFaceNativeSeededSiteRead.armCount := (checkerboardArmWord (checkerboardPrintedSiteRow (graph_blackFaceNativeSeededSiteRead input) v)).length
open BlackFaceNativeSeededSiteRead
abbrev BlackFaceNativeSeededSiteRead.markedWord := checkerboardOriginalMarkedWord P input v
private abbrev marks := NumberedShoreWord.ofMarks (shoreSide v) (markedWord input v)
private abbrev order (n : ℕ) (count : armCount input v = n+1) :=
  checkerboardReversedSiteOrder (graph_blackFaceNativeSeededSiteRead input) well input.success input.seed v n count
private abbrev place (n : ℕ) (count : armCount input v = n+1) :=
  checkerboardReversedSiteArmOrder (graph_blackFaceNativeSeededSiteRead input) well input.success v n count
private abbrev leafPair :=
  checkerboardExchangedSiteLeafPair (graph_blackFaceNativeSeededSiteRead input) input.success input.seed v well

variable (D : CheckerboardSiteCouponMenu R (shoreSide v) false grade leaf)
    (perArm : shoreComponent R (shoreSide v) grade = -2) (legal : R.Law input.source)
    (even : Even (v.elim (graph_blackFaceNativeSeededSiteRead input).val.leftDegree (graph_blackFaceNativeSeededSiteRead input).val.rightDegree))
    (pins : CheckerboardSiteRailSlot (graph_blackFaceNativeSeededSiteRead input) v → Fin l ⊕ Fin r)

abbrev signedPin (a : CheckerboardPrintedArms (graph_blackFaceNativeSeededSiteRead input) v) := pins (.inl a)
abbrev BlackFaceNativeSeededSiteRead.leafPin (k : Fin 2) (f : CheckerboardPrintedLeaves (graph_blackFaceNativeSeededSiteRead input) v) := pins (.inr (f,k))

private theorem exact_site_contour (n : ℕ) (count : armCount input v = n+1) :
    pins ∘ order input well v n count =
      operatorContour Fin.elim0 (checkerboardSitePins n (fun i =>
        let a := place input well v n count i
        let f := leafPair input well v a
        checkerboardAtomPins (signedPin input v pins a) (leafPin input v pins 0 f) (leafPin input v pins 1 f))) := by
  funext i
  refine Fin.addCases (fun j => j.elim0) (fun j => ?_) i
  rw [operatorContour,Fin.append_right]
  let chart := place input well v n count
  let names := checkerboardNativeExchangedSiteWord (graph_blackFaceNativeSeededSiteRead input) well input.success input.seed v n count chart
  have cast : (finCongr (Nat.zero_add (checkerboardSiteArity n))) (Fin.natAdd 0 j) = j := Fin.ext (by simp)
  change pins (names ((finCongr (Nat.zero_add _)) (Fin.natAdd 0 j))) = _
  rw [cast]
  obtain ⟨⟨a,k⟩,rfl⟩ := (checkerboardSiteTripleIndex n).surjective j
  rw [checkerboardSitePins_at_triple]
  have rail : ∀ k : Fin 3, k = 0 ∨ k = (0 : Fin 2).succ ∨ k = (1 : Fin 2).succ := by decide
  rcases rail k with rfl | rfl | rfl
  · rw [show names (checkerboardSiteTripleIndex n (a,0)) = .inl (chart a) from
      checkerboardNativeExchangedSiteWord_arm (graph_blackFaceNativeSeededSiteRead input) well input.success input.seed v n count chart a]
    rfl
  · rw [show names (checkerboardSiteTripleIndex n (a,(0 : Fin 2).succ)) =
      .inr (leafPair input well v (chart a),0) from
      checkerboardNativeExchangedSiteWord_leaf (graph_blackFaceNativeSeededSiteRead input) well input.success input.seed v n count chart a 0]
    rfl
  · rw [show names (checkerboardSiteTripleIndex n (a,(1 : Fin 2).succ)) =
      .inr (leafPair input well v (chart a),1) from
      checkerboardNativeExchangedSiteWord_leaf (graph_blackFaceNativeSeededSiteRead input) well input.success input.seed v n count chart a 1]
    rfl

variable (T : FineSiteRead D)

attribute [local irreducible] checkerboardNumberedExchangedSite
  numberedCheckerboardProgram publicExteriorRawShapeProgram MapCode.orbitPortList otherBlackFaceRoots

/-- Evaluate the source site at its named arms and paired
host leaves after retaining only the original fine site colour. -/
def checkerboardFineSiteValue (n : ℕ) : P.field.K :=
  T.scale n * ∑ x : Colour l r (shoreSide v),
    (T.phase x^(n+1) * shoreWordValue P (shoreSide v) (markedWord input v) x) *
      ((∏ a, T.arm x (signedPin input v pins a)) *
        ∏ f, T.primal x (leafPin input v pins 0 f) * T.dual x (leafPin input v pins 1 f))

private theorem read_named_site (n : ℕ) (count : armCount input v = n+1)
    (balanced : shoreComponent R (shoreSide v) (checkerboardWorkCurrent grade n) =
      -(EffectiveProduct.markGrade R (shoreSide v) ((marks input v).labels (shoreSide v)) :
        ZMod (R.shoreOrder (shoreSide v)))) :
    (closeNumberedMarkedRoot (numberedSite D n) ((marks input v).labels (shoreSide v)) balanced).gadget.tensor
      (pins ∘ order input well v n count) = checkerboardFineSiteValue input v D pins T n := by
  rw [exact_site_contour input well v pins n count]
  let chart := place input well v n count
  let leaves := chart.trans (leafPair input well v)
  change (closeNumberedMarkedRoot (numberedSite D n) ((marks input v).labels (shoreSide v)) balanced).table
    (checkerboardSitePins n (fun i => checkerboardAtomPins (signedPin input v pins (chart i))
      (leafPin input v pins 0 (leaves i)) (leafPin input v pins 1 (leaves i)))) Fin.elim0 = _
  rw [numberedSiteClosed_fineTable D T n (marks input v) balanced]
  unfold checkerboardFineSiteValue
  rw [NumberedShoreWord.labels_ofMarks]
  apply congrArg (T.scale n * ·)
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg ((_ * _) * ·)
  exact congrArg₂ (· * ·)
    (chart.prod_comp (T.arm x ∘ signedPin input v pins))
    (leaves.prod_comp (fun f => T.primal x (leafPin input v pins 0 f) * T.dual x (leafPin input v pins 1 f)))

/-- At positive degree the actual printed site reads the fine
arm components at their named sockets. Each paired host leaf
appears once in its original row-column roles. -/
theorem checkerboardNumberedExchangedSite_fineRead (n : ℕ) (count : armCount input v = n+1) :
    (checkerboardNumberedExchangedSite input well v D perArm legal even).socketTensor pins =
      checkerboardFineSiteValue input v D pins T n := by
  have active : armCount input v ≠ 0 := fun zero => Nat.succ_ne_zero n (count.symm.trans zero)
  have degree : n = armCount input v-1 := (Nat.sub_eq_of_eq_add count).symm
  have numbered : armCount input v = armCount input v-1+1 :=
    (Nat.sub_add_cancel (Nat.pos_of_ne_zero active)).symm
  have balance : shoreComponent R (shoreSide v) (checkerboardWorkCurrent grade (armCount input v-1)) =
      -(EffectiveProduct.markGrade R (shoreSide v) ((marks input v).labels (shoreSide v)) :
        ZMod (R.shoreOrder (shoreSide v))) := by
    rw [NumberedShoreWord.labels_ofMarks]
    exact checkerboardOriginalPoint_charge P R input v grade perArm legal even _ numbered
  refine Eq.trans ?_ ((read_named_site input well v D pins T _ numbered balance).trans
    (congrArg (checkerboardFineSiteValue input v D pins T) degree.symm))
  unfold checkerboardNumberedExchangedSite
  rw [dite_eq_right active]
  exact nameSockets_socketTensor _ _ _ _

end SymPlGH.Record
