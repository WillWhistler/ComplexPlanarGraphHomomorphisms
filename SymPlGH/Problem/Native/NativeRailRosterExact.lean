module

public import SymPlGH.Problem.Native.NativeRailRosterProgram
public import SymPlGH.Problem.Native.NativeRailTemplateExact

/-!
# Consecutive private addresses in the written roster

Each local vertex keeps the address printed by the local template
serializer. The ranges of private addresses are disjoint and
together cover exactly the interval after the shared vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeRailPiece

open SymPlGH

variable {l r : ℕ} (P : Presentation l r)
variable (entries : List (TemplateOccurrence P)) (right : Bool) (shared : ℕ)

/-- The private vertices of the first roster entry start at the shared count. -/
@[simp] theorem rosterPrivateStart_zero :
    rosterPrivateStart P right shared entries 0 = shared := rfl

/-- The private start positions of the roster entries are monotone. -/
theorem rosterPrivateStart_mono : Monotone (rosterPrivateStart P right shared entries) := by
  apply monotone_nat_of_le_succ
  intro i
  unfold rosterPrivateStart
  rw [List.take_add_one,List.map_append,List.sum_append]
  omega

/-- Each roster entry starts its private vertices after those of the previous entry. -/
theorem rosterPrivateStart_succ (i : Fin entries.length) :
    rosterPrivateStart P right shared entries (i.val+1) =
      rosterPrivateStart P right shared entries i.val + (entries.get i).privateCount right := by
  unfold rosterPrivateStart
  rw [List.take_succ_eq_append_getElem i.isLt,List.map_append,List.sum_append]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc,List.get_eq_getElem]

/-- The private numbers at a position on one shore. -/
def rosterPrivateRange (i : Fin entries.length) : Set ℕ :=
  Set.Ico (rosterPrivateStart P right shared entries i.val)
    (rosterPrivateStart P right shared entries (i.val+1))

/-- Distinct roster entries have disjoint private address ranges. -/
theorem rosterPrivateRange_disjoint {i j : Fin entries.length} (distinct : i ≠ j) :
    Disjoint (rosterPrivateRange P entries right shared i) (rosterPrivateRange P entries right shared j) := by
  have ordered {a b : Fin entries.length} (before : a.val < b.val) :
      Disjoint (rosterPrivateRange P entries right shared a) (rosterPrivateRange P entries right shared b) := by
    apply Set.disjoint_left.mpr
    intro x insideA insideB
    have endsBefore : rosterPrivateStart P right shared entries (a.val+1) ≤
        rosterPrivateStart P right shared entries b.val :=
      rosterPrivateStart_mono P entries right shared (Nat.succ_le_of_lt before)
    exact (Nat.not_lt_of_ge (endsBefore.trans insideB.1)) insideA.2
  rcases lt_or_gt_of_ne distinct with h | h
  · exact ordered h
  · exact (ordered h).symm

private theorem rosterPrivateStart_cons (entry : TemplateOccurrence P) (i : ℕ) :
    rosterPrivateStart P right shared (entry::entries) (i+1) =
      rosterPrivateStart P right (shared+entry.privateCount right) entries i := by
  simp only [rosterPrivateStart,List.take_succ_cons,List.map_cons,List.sum_cons,add_assoc]

private theorem privateRanges_cover_aux (x : ℕ)
    (inside : x ∈ Set.Ico shared (rosterPrivateStart P right shared entries entries.length)) :
    ∃ i : Fin entries.length, x ∈ rosterPrivateRange P entries right shared i := by
  induction entries generalizing shared with
  | nil => exact False.elim (Nat.not_lt_of_ge inside.1 inside.2)
  | cons entry rest ih =>
    let firstEnd := shared+entry.privateCount right
    have tailEnd : rosterPrivateStart P right shared (entry::rest) (entry::rest).length =
        rosterPrivateStart P right firstEnd rest rest.length :=
      rosterPrivateStart_cons P rest right shared entry rest.length
    by_cases first : x < firstEnd
    · refine ⟨⟨0,Nat.zero_lt_succ _⟩,inside.1,?_⟩
      change x < rosterPrivateStart P right shared (entry::rest) (0+1)
      rw [rosterPrivateStart_cons]
      exact first
    · obtain ⟨i,belongs⟩ := ih firstEnd ⟨Nat.le_of_not_gt first,tailEnd ▸ inside.2⟩
      refine ⟨i.succ,?_⟩
      change rosterPrivateStart P right shared (entry::rest) (i.val+1) ≤ x ∧
        x < rosterPrivateStart P right shared (entry::rest) ((i.val+1)+1)
      rw [rosterPrivateStart_cons,rosterPrivateStart_cons]
      exact belongs

/-- There are no gaps in the private numbering, including rosters
with nullary or entirely shared templates. -/
theorem rosterPrivateRanges_cover :
    (⋃ i : Fin entries.length, rosterPrivateRange P entries right shared i) =
      Set.Ico shared (rosterPrivateStart P right shared entries entries.length) := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨i,inside⟩
    have lower := rosterPrivateStart_mono P entries right shared (Nat.zero_le i.val)
    have upper := rosterPrivateStart_mono P entries right shared (Nat.succ_le_of_lt i.isLt)
    rw [rosterPrivateStart_zero] at lower
    exact ⟨lower.trans inside.1,inside.2.trans_le upper⟩
  · exact privateRanges_cover_aux P entries right shared x

variable (initial : ℕ × ℕ)

/-- The `i`-th piece written by the template roster program is the serialized `i`-th entry at its
    roster start addresses. -/
theorem templateRosterProgram_piece (i : Fin entries.length) :
    ((templateRosterProgram P).run (initial,entries)).2[i.val]? =
      some ((templateSerializer P).run ((entries.get i).1,
        (entries.get i).request (rosterStarts P initial entries i.val))).2 := by
  rw [templateRosterProgram_run]
  change (entries.mapIdx fun j entry =>
    ((templateSerializer P).run (entry.1,entry.request (rosterStarts P initial entries j))).2)[i.val]? = _
  rw [List.getElem?_mapIdx,List.getElem?_eq_getElem i.isLt]
  rfl

/-- Read an original local vertex in the numeric output. -/
def writtenTemplateAddress (layout : NativeRailPlacement) (i : ℕ) (right : Bool) (v : ℕ) : Option ℕ :=
  layout.2[i]?.bind (fun piece => (if right then piece.1.2 else piece.1.1)[v]?)

/-- The roster program writes each template vertex at its requested address. -/
theorem templateRosterProgram_vertexAddress (i : Fin entries.length)
    (v : Fin ((entries.get i).capacity right)) :
    writtenTemplateAddress ((templateRosterProgram P).run (initial,entries)) i.val right v.val =
      some (((entries.get i).request (rosterStarts P initial entries i.val)).vertexAddress
        right ((entries.get i).capacity right) v.val) := by
  let entry := entries.get i
  let args := entry.request (rosterStarts P initial entries i.val)
  unfold writtenTemplateAddress
  rw [templateRosterProgram_piece]
  change (if right then ((templateSerializer P).run (entry.1,args)).2.1.2
    else ((templateSerializer P).run (entry.1,args)).2.1.1)[v.val]? = _
  cases right <;>
    simp only [templateSerializer_run,ofFielded,TemplateOccurrence.capacity,ite_false,ite_true,
      Bool.false_eq_true,List.getElem?_map]
  · have inside : v.val < entry.1.graph.val.leftVertices := v.isLt
    rw [List.getElem?_eq_getElem (by simpa only [List.length_range] using inside),List.getElem_range]
    rfl
  · have inside : v.val < entry.1.graph.val.rightVertices := v.isLt
    rw [List.getElem?_eq_getElem (by simpa only [List.length_range] using inside),List.getElem_range]
    rfl

/-- The address written for a private vertex of roster entry `i` is its private address in that
    entry's request. -/
theorem templateRosterProgram_privateAddress (i : Fin entries.length)
    (v : Fin ((entries.get i).capacity right)) (off : (right,v.val) ∉ (entries.get i).2.1) :
    writtenTemplateAddress ((templateRosterProgram P).run (initial,entries)) i.val right v.val =
      some (((entries.get i).request (rosterStarts P initial entries i.val)).privateAddress
        right ((entries.get i).capacity right) v.val) := by
  rw [templateRosterProgram_vertexAddress]
  let args := (entries.get i).request (rosterStarts P initial entries i.val)
  have absent : ¬ args.1.1.idxOf (right,v.val) < args.1.1.length :=
    fun present => off (List.idxOf_lt_length_iff.mp present)
  exact congrArg some (ite_eq_right absent)

/-- Two private vertices of the same roster entry with the same written address are equal. -/
theorem templateRosterProgram_privateNames_injective (i : Fin entries.length)
    {v w : Fin ((entries.get i).capacity right)}
    (offV : (right,v.val) ∉ (entries.get i).2.1) (offW : (right,w.val) ∉ (entries.get i).2.1)
    (same : writtenTemplateAddress ((templateRosterProgram P).run (initial,entries)) i.val right v.val =
      writtenTemplateAddress ((templateRosterProgram P).run (initial,entries)) i.val right w.val) :
    v = w := by
  rw [templateRosterProgram_privateAddress P entries right initial i v offV,
    templateRosterProgram_privateAddress P entries right initial i w offW] at same
  let entry := entries.get i
  let args := entry.request (rosterStarts P initial entries i.val)
  have rank := Nat.add_left_cancel (Option.some.inj same)
  have atRank : args.privateRank right (entry.capacity right) ⟨v,offV⟩ =
      args.privateRank right (entry.capacity right) ⟨w,offW⟩ := by
    apply Fin.ext
    rw [TemplateAddresses.privateRank_val,TemplateAddresses.privateRank_val]
    exact rank
  exact congrArg Subtype.val ((args.privateRank right (entry.capacity right)).injective atRank)

/-- Exactly the private vertices of this local template attain
its allocated private range in the actual written name map. -/
theorem templateRosterProgram_privateNames (i : Fin entries.length) (x : ℕ) :
    (∃ v : Fin ((entries.get i).capacity right), (right,v.val) ∉ (entries.get i).2.1 ∧
      writtenTemplateAddress ((templateRosterProgram P).run (initial,entries)) i.val right v.val = some x) ↔
      x ∈ rosterPrivateRange P entries right (if right then initial.2 else initial.1) i := by
  let entry := entries.get i
  let args := entry.request (rosterStarts P initial entries i.val)
  let base := rosterPrivateStart P right (if right then initial.2 else initial.1) entries i.val
  have requestBase : (if right then args.2.2 else args.2.1) = base := by
    cases right <;> rfl
  change (∃ v : Fin (entry.capacity right), (right,v.val) ∉ entry.2.1 ∧ _) ↔
      base ≤ x ∧ x < rosterPrivateStart P right (if right then initial.2 else initial.1) entries (i.val+1)
  rw [rosterPrivateStart_succ]
  have count := entry.privateVertices_request (rosterStarts P initial entries i.val) right
  constructor
  · rintro ⟨v,off,read⟩
    have delivered := templateRosterProgram_privateAddress P entries right initial i v off
    have address := Option.some.inj (read.symm.trans delivered)
    have inRange := args.privateAddress_in_range right (entry.capacity right) ⟨v,off⟩
    change (if right then args.2.2 else args.2.1) ≤
        args.privateAddress right (entry.capacity right) v.val ∧ _ at inRange
    rw [← address,requestBase,count] at inRange
    exact inRange
  · intro bound
    let index : Fin (args.privateVertices right (entry.capacity right)).length :=
      ⟨x-base,by
        have size : (args.privateVertices right (entry.capacity right)).length = entry.privateCount right := count
        rw [size]
        have after : base ≤ x := bound.1
        have before : x < base+entry.privateCount right := bound.2
        omega⟩
    obtain ⟨oldVertex,rank⟩ := (args.privateRank right (entry.capacity right)).surjective index
    refine ⟨oldVertex.val,oldVertex.property,?_⟩
    rw [templateRosterProgram_privateAddress P entries right initial i oldVertex.val oldVertex.property]
    apply congrArg some
    change (if right then args.2.2 else args.2.1) +
      (args.privateVertices right (entry.capacity right)).idxOf oldVertex.val.val = x
    rw [requestBase,← args.privateRank_val,rank]
    exact Nat.add_sub_of_le bound.1

end SymPlGH.TwoSorted.NativeRailPiece
