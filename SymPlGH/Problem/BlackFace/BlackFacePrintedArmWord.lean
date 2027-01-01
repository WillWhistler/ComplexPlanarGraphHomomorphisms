module

public import SymPlGH.Problem.BlackFace.BlackFaceNativePrintedSlots
public import SymPlGH.Problem.BlackFace.BlackFaceIsolatedSlots

/-!
# Original signed arms in printed site order

Each signed arm retains its original dart. The left row selects
white darts and the right row selects black darts. Filtering the
printed flags keeps precisely these occurrences in their order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted
open scoped Classical

/-- Remove the matrix-leaf flags from a printed numeric site row. -/
def checkerboardArmWord (row : List ExteriorSiteFlag) : List ExteriorSiteFlag :=
  row.filter (fun f => !f.2.1)

variable (input : PlaneInput)
abbrev BlackFacePrintedArmWord.map := publicBlockFaceMap input
open BlackFacePrintedArmWord
abbrev BlackFacePrintedArmWord.bit := computedCheckerboardBit (map input)
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)

abbrev BlackFacePrintedArmWord.original := checkerboardOriginalSiteRow input
abbrev atArm := checkerboardArmAt input
private abbrev atLeaf := checkerboardLeafAt input

private theorem emit_left (row : List (Fin (map input).dartCount)) :
    checkerboardArmWord (row.map (checkerboardLeftSiteFlag input)) =
      (row.filter (fun d => !bit input d)).map (atArm input) := by
  induction row with
  | nil => rfl
  | cons d tail ih =>
    cases marker : bit input d <;>
      simp only [checkerboardArmWord,List.map_cons,List.filter_cons,checkerboardLeftSiteFlag,
        marker,Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true,
        show (atArm input d).2.1 = false from rfl,show (atLeaf input d).2.1 = true from rfl] at ih ⊢ <;>
      rw [ih]

private theorem emit_right (row : List (Fin (map input).dartCount)) :
    checkerboardArmWord (row.flatMap (fun d => [atArm input d,atLeaf input d])) = row.map (atArm input) := by
  induction row with
  | nil => rfl
  | cons d tail ih =>
    simp only [checkerboardArmWord,List.flatMap_cons,List.cons_append,List.nil_append,
      List.map_cons,List.filter_cons,show (atArm input d).2.1 = false from rfl,
      show (atLeaf input d).2.1 = true from rfl,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] at ih ⊢
    rw [ih]

def armDarts (v : PublicExteriorSite input) : List (Fin (map input).dartCount) :=
  (original input v).filter (fun d => bit input d == shoreSide v)

include success in
/-- The kept flags are the canonical signed arms of exactly the
named old darts, with no reordering. -/
theorem checkerboardPrintedArmWord_eq (v : PublicExteriorSite input) :
    checkerboardArmWord (checkerboardPrintedSiteRow input v) = (armDarts input v).map (atArm input) := by
  cases v with
  | inl v =>
    rw [checkerboardPrintedSiteRow_left input success,emit_left]
    have keep (d : Fin (map input).dartCount) : (!bit input d) = (bit input d == shoreSide (.inl v : PublicExteriorSite input)) := by
      cases bit input d <;> rfl
    exact congrArg (fun pred => ((original input (.inl v)).filter pred).map (atArm input)) (funext keep)
  | inr v =>
    rw [checkerboardPrintedSiteRow_right input success,emit_right]
    have keep (d : Fin (map input).dartCount) : bit input d = (bit input d == shoreSide (.inr v : PublicExteriorSite input)) := by
      cases bit input d <;> rfl
    exact congrArg (fun pred => ((original input (.inr v)).filter pred).map (atArm input)) (funext keep)

def filteredPositions {A : Type} (source : List A) (keep : A → Bool) (distinct : source.Nodup) :
    Fin (source.filter keep).length ≃ {d : A // d ∈ source ∧ keep d = true} := by
  let row := source.filter keep
  have nodup : row.Nodup := distinct.filter _
  apply Equiv.ofBijective (fun i => ⟨row.get i,List.mem_filter.mp (List.get_mem _ i)⟩)
  constructor
  · intro a b same
    exact nodup.get_inj_iff.mp (congrArg Subtype.val same)
  · intro d
    have here : d.val ∈ row := List.mem_filter.mpr d.property
    obtain ⟨i,inside,read⟩ := List.mem_iff_getElem.mp here
    exact ⟨⟨i,inside⟩,Subtype.ext read⟩

def armDartNumber (v : PublicExteriorSite input) :
    Fin (armDarts input v).length ≃ CheckerboardPrintedArms input v :=
  (filteredPositions (original input v) (fun d => bit input d == shoreSide v)
    (checkerboardOriginalSiteRow_nodup input v)).trans
    (Equiv.subtypeEquivRight (fun _ => and_congr_right (fun _ => beq_iff_eq)))

/-- Read a typed arm at each actual retained numeric position. -/
def checkerboardPrintedArmOrder (v : PublicExteriorSite input) :
    Fin (checkerboardArmWord (checkerboardPrintedSiteRow input v)).length ≃ CheckerboardPrintedArms input v :=
  (finCongr ((congrArg List.length (checkerboardPrintedArmWord_eq input success v)).trans (List.length_map _))).trans
    (armDartNumber input v)

include success in
/-- The arm word of the printed site row of `v` has one entry per printed arm of `v`. -/
theorem checkerboard_printed_arm_count (v : PublicExteriorSite input) :
    (checkerboardArmWord (checkerboardPrintedSiteRow input v)).length = Fintype.card (CheckerboardPrintedArms input v) := by
  exact (Fintype.card_fin _).symm.trans (Fintype.card_congr (checkerboardPrintedArmOrder input success v))

private theorem noSiteDarts_degree_zero (v : PublicExteriorSite input) (empty : original input v = []) :
    v.elim input.val.leftDegree input.val.rightDegree = 0 := by
  let g := input.val.toGraph (Classical.choose input.property)
  cases v with
  | inl v =>
    change (Finset.univ.filter (fun e : Fin input.val.edges.length => (input.val.edges.get e).1 = v.val)).card = 0
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e member
    have atSite : g.src e = .inl v := congrArg Sum.inl (Fin.ext (Finset.mem_filter.mp member).2)
    have host : publicBlockFaceHost input (publicBlockEdgeDart input e true) = .inl v :=
      (publicBlockEdgeDart_host input e true).trans atSite
    have listed := (mem_checkerboardOriginalSiteRow input (.inl v) _).mpr host
    have nil : checkerboardOriginalSiteRow input (.inl v) = [] := empty
    exact List.not_mem_nil (nil ▸ listed)
  | inr v =>
    change (Finset.univ.filter (fun e : Fin input.val.edges.length => (input.val.edges.get e).2 = v.val)).card = 0
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e member
    have atSite : g.dst e = .inr v := congrArg Sum.inr (Fin.ext (Finset.mem_filter.mp member).2)
    have host : publicBlockFaceHost input (publicBlockEdgeDart input e false) = .inr v :=
      (publicBlockEdgeDart_host input e false).trans atSite
    have listed := (mem_checkerboardOriginalSiteRow input (.inr v) _).mpr host
    have nil : checkerboardOriginalSiteRow input (.inr v) = [] := empty
    exact List.not_mem_nil (nil ▸ listed)

include success in
/-- A site with no signed arm is isolated. Alternation pairs the
other corner colour with the absent arm at that same site. -/
theorem checkerboardPrintedArmCount_zero_isolated (well : (map input).WellFormed) (v : PublicExteriorSite input)
    (zero : (checkerboardArmWord (checkerboardPrintedSiteRow input v)).length = 0) :
    v.elim input.val.leftDegree input.val.rightDegree = 0 := by
  have emptyArm := (checkerboard_printed_arm_count input success v).symm.trans zero
  let paired := Fintype.card_congr (checkerboardSiteWhiteBlackNext input well success v)
  have emptyCount (black : Bool) : Fintype.card (CheckerboardSiteCorners input v black) = 0 := by
    change Fintype.card (CheckerboardSiteCorners input v (shoreSide v)) = 0 at emptyArm
    cases side : shoreSide v <;> cases black <;> simp only [side] at emptyArm <;> omega
  apply noSiteDarts_degree_zero input v
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro dart listed
  let _ : IsEmpty (CheckerboardSiteCorners input v (bit input dart)) := Fintype.card_eq_zero_iff.mp (emptyCount _)
  exact isEmptyElim (⟨dart,listed,rfl⟩ : CheckerboardSiteCorners input v (bit input dart))

end SymPlGH.Record
