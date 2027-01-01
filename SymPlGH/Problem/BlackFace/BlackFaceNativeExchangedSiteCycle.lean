module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeExchangedSiteWord
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSiteDartOrder
public import SymPlGH.Source.Permutation.PermutationMarkedWordFilter
public import Mathlib.Data.List.NodupEquivFin

/-!
# The exchanged site cycle in the original numbered flags

An arm reads the preceding original leaf. The next arm is the
original mate of that leaf. Filtering the reversed flag cycle
gives exactly this two-step return on the printed arm addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.TwoSorted
open SymPlGH.Bridge.RotationContour (finRotate_value)
open scoped Classical

variable (input : PlaneInput)
    (well : (publicBlockFaceMap input).WellFormed)
    (success : (numberedCheckerboardProgram.run
      (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input) (v : PublicExteriorSite input)

private abbrev map := publicBlockFaceMap input
abbrev BlackFaceNativeExchangedSiteCycle.printed := checkerboardPrintedSiteRow input v
open BlackFaceNativeExchangedSiteCycle
abbrev turn_blackFaceNativeExchangedSiteCycle := (printed input v).formPerm
abbrev BlackFaceNativeExchangedSiteCycle.Arm := CheckerboardPrintedArms input v
abbrev BlackFaceNativeExchangedSiteCycle.Leaf := CheckerboardPrintedLeaves input v
private abbrev oldPair := checkerboardPrintedArmLeafPair input well success v
abbrev newPair := checkerboardExchangedSiteLeafPair input success seed v well
abbrev BlackFaceNativeExchangedSiteCycle.armTurn := checkerboardExchangedSiteArmRotation input success seed v well
abbrev armTag (a : Arm input v) := checkerboardArmAt input a.val
abbrev BlackFaceNativeExchangedSiteCycle.leafTag (b : Leaf input v) := checkerboardLeafAt input b.val
abbrev reversedArms := (checkerboardArmWord (printed input v)).reverse

include success in
theorem printed_flag (f : ExteriorSiteFlag) (member : f ∈ printed input v) :
    (∃ a : Arm input v, armTag input v a = f) ∨ (∃ b : Leaf input v, leafTag input v b = f) := by
  rcases v with v | v
  · rw [printed,checkerboardPrintedSiteRow_left input success] at member
    obtain ⟨d,here,rfl⟩ := List.mem_map.mp member
    cases color : computedCheckerboardBit (map input) d
    · exact Or.inl ⟨⟨d,here,color⟩,by simp only [checkerboardLeftSiteFlag,color,Bool.false_eq_true,ite_false]⟩
    · exact Or.inr ⟨⟨d,here,color⟩,by simp only [checkerboardLeftSiteFlag,color,ite_true]⟩
  · rw [printed,checkerboardPrintedSiteRow_right input success] at member
    obtain ⟨d,kept,pair⟩ := List.mem_flatMap.mp member
    obtain ⟨here,color⟩ := List.mem_filter.mp kept
    rcases List.mem_cons.mp pair with hit | hit
    · exact Or.inl ⟨⟨d,here,color⟩,hit.symm⟩
    · exact Or.inr ⟨⟨d,here,color⟩,(List.mem_singleton.mp hit).symm⟩

theorem armTag_injective : Function.Injective (armTag input v) := by
  intro a b same
  exact Subtype.ext (Fin.ext (congrArg (fun f : ExteriorSiteFlag => f.2.2) same))

include well success in
theorem arm_in_reverse (a : Arm input v) : armTag input v a ∈ reversedArms input v :=
  List.mem_reverse.mpr (List.mem_filter.mpr ⟨(checkerboardPrintedSite_arm_next input well success v a).1,rfl⟩)

include well success in
private theorem previous_leaf (a : Arm input v) :
    ∃ b : Leaf input v, (turn_blackFaceNativeExchangedSiteCycle input v).symm (armTag input v a) = leafTag input v b := by
  let f := (turn_blackFaceNativeExchangedSiteCycle input v).symm (armTag input v a)
  have listed : f ∈ printed input v := by
    apply List.mem_of_formPerm_apply_mem (l := printed input v)
    change (turn_blackFaceNativeExchangedSiteCycle input v) f ∈ _
    rw [show (turn_blackFaceNativeExchangedSiteCycle input v) f = armTag input v a from (turn_blackFaceNativeExchangedSiteCycle input v).apply_symm_apply _]
    exact (checkerboardPrintedSite_arm_next input well success v a).1
  rcases printed_flag input success v f listed with ⟨previous,tag⟩ | ⟨leaf,tag⟩
  · have next : (turn_blackFaceNativeExchangedSiteCycle input v) (armTag input v previous) = armTag input v a :=
      (congrArg (turn_blackFaceNativeExchangedSiteCycle input v) tag).trans ((turn_blackFaceNativeExchangedSiteCycle input v).apply_symm_apply _)
    have impossible := (checkerboardPrintedSite_arm_next input well success v previous).2.symm.trans next
    have bad : true = false := congrArg (fun f : ExteriorSiteFlag => f.2.1) impossible
    cases bad
  · exact ⟨leaf,tag.symm⟩

/-- In the exchanged cycle each arm takes exactly the leaf that
precedes its original flag. This read uses the same physical
socket owners before and after exchanging rail names. -/
theorem checkerboardExchangedSiteLeafPair_printedPredecessor (arm : Arm input v) :
    (turn_blackFaceNativeExchangedSiteCycle input v).symm (armTag input v arm) = leafTag input v (newPair input well success seed v arm) := by
  obtain ⟨leaf,earlier⟩ := previous_leaf input well success v arm
  have next : (turn_blackFaceNativeExchangedSiteCycle input v) (leafTag input v leaf) = armTag input v arm :=
    (congrArg (turn_blackFaceNativeExchangedSiteCycle input v) earlier.symm).trans ((turn_blackFaceNativeExchangedSiteCycle input v).apply_symm_apply _)
  let dart := checkerboardNativeSocketDart input success seed (.inl v)
  let old := (checkerboardNativeRotationRows input success seed).rotation
  let flip := checkerboardNativeDartRailExchange input success
  let exchanged := checkerboardExchangedSiteRotation input success seed v
  have old_read : old (dart (.inl arm)) = dart (.inr (leaf,1)) :=
    (old.eq_symm_apply).mp (checkerboardNativeSiteDart_leaf_exit input well success seed v leaf arm next).symm
  have armFlip : flip (dart (.inl arm)) = dart (.inl arm) :=
    checkerboardNativeDartRailExchange_socket input success seed (.inl v) (.inl arm)
  have leafFlip : flip (dart (.inr (leaf,1))) = dart (.inr (leaf,0)) :=
    checkerboardNativeDartRailExchange_socket input success seed (.inl v) (.inr (leaf,1))
  have exchangedRead : exchanged (.inl arm) = .inr (leaf,0) := by
    apply (checkerboardNativeHostSocket input success seed (.inl v)).injective
    apply Subtype.ext
    change dart (exchanged (.inl arm)) = dart (.inr (leaf,0))
    refine (checkerboardExchangedSiteRotation_dart input success seed v (.inl arm)).trans ?_
    change flip (old (flip (dart (.inl arm)))) = dart (.inr (leaf,0))
    rw [armFlip,old_read,leafFlip]
  have exactLeaf : newPair input well success seed v arm = leaf :=
    congrArg Prod.fst (Sum.inr.inj ((checkerboardExchangedSiteRotation_arm input success seed v well arm).symm.trans
      exchangedRead))
  exact earlier.trans (congrArg (leafTag input v) exactLeaf.symm)

include well success in
private theorem leaf_previous (leaf : Leaf input v) :
    (turn_blackFaceNativeExchangedSiteCycle input v).symm (leafTag input v leaf) = armTag input v ((oldPair input well success v).symm leaf) := by
  apply (turn_blackFaceNativeExchangedSiteCycle input v).injective
  rw [Equiv.apply_symm_apply]
  let arm := (oldPair input well success v).symm leaf
  exact ((checkerboardPrintedSite_arm_next input well success v arm).2.trans
    (congrArg (leafTag input v) ((oldPair input well success v).apply_symm_apply _))).symm

/-- The physical three-port return is the next arm in the
reversed and filtered numbered flag cycle. -/
theorem checkerboardExchangedSiteArmRotation_reversedWord (a : Arm input v) :
    (reversedArms input v).formPerm (armTag input v a) =
      armTag input v (armTurn input well success seed v a) := by
  let word := (printed input v).reverse
  let t := word.formPerm
  let f := armTag input v a
  let leaf := newPair input well success seed v a
  have inverse : t = (turn_blackFaceNativeExchangedSiteCycle input v).symm := List.formPerm_reverse _
  have first : t f = leafTag input v leaf := by
    rw [inverse]
    exact checkerboardExchangedSiteLeafPair_printedPredecessor input well success seed v a
  have second : t (t f) = armTag input v (armTurn input well success seed v a) := by
    rw [first,inverse]
    exact leaf_previous input well success v leaf
  have full : FirstReturnOnMarked t {f | f ∈ word} t := by
    intro d member
    refine ⟨1,Nat.one_pos,?_,?_⟩
    · rw [pow_one]
    · intro k positive earlier
      omega
  have restricted := full.filter_formPerm t (fun f => !f.2.1) word
    (List.nodup_reverse.mpr (checkerboardPrintedSite_nodup input success v))
  have same : word.filter (fun f => !f.2.1) = reversedArms input v :=
    List.filter_reverse
  rw [same] at restricted
  obtain ⟨k,positive,next,avoid⟩ := restricted f (arm_in_reverse input well success v a)
  have notOne : k ≠ 1 := by
    intro one
    have attached : (reversedArms input v).formPerm f ∈ reversedArms input v :=
      List.formPerm_apply_mem_of_mem (arm_in_reverse input well success v a)
    rw [one,pow_one,first] at next
    rw [← next] at attached
    have bad := List.mem_filter.mp (List.mem_reverse.mp attached)
    exact Bool.false_ne_true bad.2
  have notAfter : ¬ 2 < k := by
    intro after
    apply avoid 2 (by decide) after
    rw [pow_two,Equiv.Perm.mul_apply,second]
    exact arm_in_reverse input well success v _
  have two : k = 2 := by omega
  rw [two,pow_two,Equiv.Perm.mul_apply,second] at next
  exact next.symm

variable (n : ℕ)
    (count : (checkerboardArmWord (printed input v)).length = n+1)

def reversedArmTag : Arm input v ≃ {f // f ∈ reversedArms input v} :=
  Equiv.ofBijective (fun a => ⟨armTag input v a,arm_in_reverse input well success v a⟩) (by
    constructor
    · intro a b same
      exact armTag_injective input v (congrArg Subtype.val same)
    · intro f
      obtain ⟨listed,arm⟩ := List.mem_filter.mp (List.mem_reverse.mp f.property)
      rcases printed_flag input success v f.val listed with ⟨a,read⟩ | ⟨b,read⟩
      · exact ⟨a,Subtype.ext read⟩
      · rw [← read] at arm
        exact (Bool.false_ne_true arm).elim)

/-- The exchanged chart starts at the last printed arm and
retains each original arm occurrence exactly once. -/
def checkerboardReversedSiteArmOrder : Fin (n+1) ≃ Arm input v :=
  let word := reversedArms input v
  let width : word.length = n+1 := (List.length_reverse).trans count
  let distinct : word.Nodup := List.nodup_reverse.mpr ((checkerboardPrintedSite_nodup input success v).filter _)
  (finCongr width.symm).trans ((List.Nodup.getEquiv word distinct).trans (reversedArmTag input well success v).symm)

/-- The arm at position `i` of the reversed site arm order has as tag the `i`-th entry of the
    reversed arm list of the site. -/
theorem checkerboardReversedSiteArmOrder_get (i : Fin (n+1)) :
    armTag input v (checkerboardReversedSiteArmOrder input well success v n count i) =
      (reversedArms input v).get (finCongr ((List.length_reverse).trans count).symm i) :=
  congrArg Subtype.val
    ((reversedArmTag input well success v).apply_symm_apply _)

/-- Advancing the numbered reversed arm chart follows exactly
the physical exchanged return, including its final wrap. -/
theorem checkerboardReversedSiteArmOrder_next (i : Fin (n+1)) :
    checkerboardReversedSiteArmOrder input well success v n count (finRotate (n+1) i) =
      armTurn input well success seed v (checkerboardReversedSiteArmOrder input well success v n count i) := by
  let word := reversedArms input v
  have width : word.length = n+1 := (List.length_reverse).trans count
  have distinct : word.Nodup := List.nodup_reverse.mpr ((checkerboardPrintedSite_nodup input success v).filter _)
  apply armTag_injective input v
  rw [← checkerboardExchangedSiteArmRotation_reversedWord,
    checkerboardReversedSiteArmOrder_get,checkerboardReversedSiteArmOrder_get]
  have bounded : i.val < word.length := by rw [width]; exact i.isLt
  have idx : (finRotate (n+1) i).val = (i.val+1) % word.length := by
    rw [finRotate_value,width]
    split
    · exact (Nat.mod_eq_of_lt (by assumption)).symm
    · have last : i.val+1 = n+1 := by have hi := i.isLt; omega
      rw [last,Nat.mod_self]
  have read := List.formPerm_apply_getElem word distinct i.val bounded
  exact (congrArg word.get (Fin.ext idx)).trans read.symm

end SymPlGH.Record
