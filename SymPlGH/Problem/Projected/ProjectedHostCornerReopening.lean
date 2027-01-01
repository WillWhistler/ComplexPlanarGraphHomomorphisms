module

public import SymPlGH.Problem.Projected.ProjectedHostCornerWindows

/-!
# Reopen the chosen original corner on the placed tape

The bounded scan returns the exact parent positions and complete
sibling windows, with old strip words held by address. The
tape fixes the instruction and product order at every position.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

/-- A read of a projected host corner: its window and the positioned steps down to it. -/
abbrev ProjectedHostCornerRead := ProjectedHostWindow × List ProjectedHostPositionedStep

abbrev N_projectedHostCornerReopening := natBitEncoding
abbrev W_projectedHostCornerReopening := projectedHostWindowBits
abbrev ProjectedHostCornerReopening.S := projectedHostCornerStepBits
open ProjectedHostCornerReopening
abbrev F_projectedHostCornerReopening := projectedHostPositionedStepBits
abbrev ProjectedHostCornerReopening.Frames := listBitEncoding F_projectedHostCornerReopening
abbrev ProjectedHostCornerReopening.Steps := listBitEncoding S
/-- The bit encoding of `ProjectedHostCornerRead`, as pairs of `W` and `Frames`. -/
abbrev projectedHostCornerReadBits : BitEncoding ProjectedHostCornerRead :=
  prodBitEncoding W_projectedHostCornerReopening Frames
abbrev ProjectedHostCornerReopening.Read := projectedHostCornerReadBits
abbrev ProjectedHostCornerReopening.StepInput := prodBitEncoding Read S
abbrev ProjectedHostCornerReopening.Request := prodBitEncoding W_projectedHostCornerReopening Steps
abbrev ProjectedHostCornerReopening.Mark := liveHostProjectorMarkBits
abbrev ProjectedHostCornerReopening.Tape := listBitEncoding projectedHostTokenBits

private def addFrame (old : ProjectedHostCornerRead) (step : ProjectedHostCornerStep) : ProjectedHostCornerRead :=
  let next := step.descend old.1
  (next.1,old.2 ++ [next.2])

def addFrameProgram : Program (ProjectedHostCornerRead × ProjectedHostCornerStep) ProjectedHostCornerRead
    StepInput Read := by
  let state := projectFirst Read S
  let step := projectSecond Read S
  let current := (projectFirst W_projectedHostCornerReopening Frames).comp state
  let next := projectedHostCornerDescendProgram.comp (current.fanout step)
  let span := (projectFirst W_projectedHostCornerReopening F_projectedHostCornerReopening).comp next
  let new := (singletonFramedList F_projectedHostCornerReopening).comp ((projectSecond W_projectedHostCornerReopening F_projectedHostCornerReopening).comp next)
  let read := (appendFramedList F_projectedHostCornerReopening).comp (((projectSecond W_projectedHostCornerReopening Frames).comp state).fanout new)
  exact span.fanout read

theorem descend_nonexpanding (window : ProjectedHostWindow) (step : ProjectedHostCornerStep) :
    let result := step.descend window
    result.1.1+result.1.2 ≤ window.1+window.2 ∧ result.2.1 ≤ window.1+window.2 ∧
      match result.2.2 with
      | .inl _ => True
      | .inr (_,other) => other.1+other.2 ≤ window.1+window.2 := by
  obtain ⟨start,width⟩ := window
  rcases step with address | ⟨side,siblingWidth⟩
  · change start+(width-1) ≤ start+width ∧ start+width-1 ≤ start+width ∧ True
    exact ⟨Nat.add_le_add_left (Nat.sub_le _ _) _,Nat.sub_le _ _,trivial⟩
  · let taken := min siblingWidth (width-1)
    have fits : taken ≤ width-1 := min_le_right _ _
    cases side
    · change start+(width-1-taken) ≤ start+width ∧ start+width-1 ≤ start+width ∧
        start+(width-1-taken)+taken ≤ start+width
      omega
    · change start+taken+(width-1-taken) ≤ start+width ∧ start+width-1 ≤ start+width ∧
        start+taken ≤ start+width
      omega

private theorem windowSize_le {window : ProjectedHostWindow} {ceiling budget : ℕ}
    (inside : window.1+window.2 ≤ ceiling) (endFit : N_projectedHostCornerReopening.size ceiling ≤ budget) (positive : 1 ≤ budget) :
    W_projectedHostCornerReopening.size window ≤ 4*budget := by
  have start : N_projectedHostCornerReopening.size window.1 ≤ budget := (natBitEncoding_size_mono ((Nat.le_add_right _ _).trans inside)).trans endFit
  have width : N_projectedHostCornerReopening.size window.2 ≤ budget := (natBitEncoding_size_mono ((Nat.le_add_left _ _).trans inside)).trans endFit
  change (prodBitEncoding N_projectedHostCornerReopening N_projectedHostCornerReopening).size window ≤ _
  rw [prodBitEncoding_size N_projectedHostCornerReopening N_projectedHostCornerReopening]
  omega

private theorem descendedFrameSize_le {window : ProjectedHostWindow} {step : ProjectedHostCornerStep}
    {ceiling budget : ℕ} (inside : window.1+window.2 ≤ ceiling) (endFit : N_projectedHostCornerReopening.size ceiling ≤ budget)
    (positive : 1 ≤ budget) (paid : S.size step ≤ budget) :
    F_projectedHostCornerReopening.size (step.descend window).2 ≤ 12*budget := by
  let next := step.descend window
  have safe := descend_nonexpanding window step
  have op : N_projectedHostCornerReopening.size next.2.1 ≤ budget := (natBitEncoding_size_mono (safe.2.1.trans inside)).trans endFit
  let sibling := prodBitEncoding boolBitEncoding W_projectedHostCornerReopening
  let payload := sumBitEncoding N_projectedHostCornerReopening sibling
  change (prodBitEncoding N_projectedHostCornerReopening payload).size next.2 ≤ _
  rw [prodBitEncoding_size N_projectedHostCornerReopening payload]
  have data : payload.size next.2.2 ≤ 8*budget := by
    rcases step with address | ⟨side,width⟩
    · change (sumBitEncoding N_projectedHostCornerReopening sibling).size (.inl address) ≤ _
      change (sumBitEncoding N_projectedHostCornerReopening (prodBitEncoding boolBitEncoding N_projectedHostCornerReopening)).size (.inl address) ≤ _ at paid
      rw [sumBitEncoding_size_inl] at paid ⊢
      omega
    · cases tag : next.2.2 with
      | inl address =>
        cases side <;> cases tag
      | inr branch =>
        change (sumBitEncoding N_projectedHostCornerReopening sibling).size (.inr branch) ≤ _
        have otherSafe := safe.2.2
        change (match next.2.2 with | .inl _ => True | .inr (_,other) => other.1+other.2 ≤ window.1+window.2)
          at otherSafe
        rw [tag] at otherSafe
        obtain ⟨right,other⟩ := branch
        have otherFit := windowSize_le (otherSafe.trans inside) endFit positive
        rw [sumBitEncoding_size_inr,show sibling.size (right,other) = 2*boolBitEncoding.size right+1+W_projectedHostCornerReopening.size other from
          prodBitEncoding_size boolBitEncoding W_projectedHostCornerReopening (right,other),boolBitEncoding_size]
        omega
  omega

private theorem boundedFold (steps : List ProjectedHostCornerStep) (initial : ProjectedHostCornerRead)
    (ceiling budget : ℕ) (positive : 1 ≤ budget) (endFit : N_projectedHostCornerReopening.size ceiling ≤ budget)
    (atWindow : initial.1.1+initial.1.2 ≤ ceiling)
    (atFrames : ∀ frame ∈ initial.2, F_projectedHostCornerReopening.size frame ≤ 12*budget)
    (atStep : ∀ step ∈ steps, S.size step ≤ budget) :
    let out := steps.foldl addFrame initial
    out.1.1+out.1.2 ≤ ceiling ∧
      out.2.length = initial.2.length+steps.length ∧
      ∀ frame ∈ out.2, F_projectedHostCornerReopening.size frame ≤ 12*budget := by
  induction steps generalizing initial with
  | nil => exact ⟨atWindow,by simp,atFrames⟩
  | cons step steps ih =>
    let next := addFrame initial step
    have shrinks : next.1.1+next.1.2 ≤ ceiling := (descend_nonexpanding initial.1 step).1.trans atWindow
    have kept (frame : ProjectedHostPositionedStep) (used : frame ∈ next.2) : F_projectedHostCornerReopening.size frame ≤ 12*budget := by
      rcases List.mem_append.mp used with old | added
      · exact atFrames _ old
      · have actual : frame = (step.descend initial.1).2 := List.mem_singleton.mp added
        rw [actual]
        exact descendedFrameSize_le atWindow endFit positive (atStep _ List.mem_cons_self)
    have result := ih next shrinks kept (fun step present => atStep step (List.mem_cons_of_mem _ present))
    change (steps.foldl addFrame next).1.1+(steps.foldl addFrame next).1.2 ≤ ceiling ∧
      (steps.foldl addFrame next).2.length = initial.2.length+(step::steps).length ∧ _
    refine ⟨result.1,?_,result.2.2⟩
    rw [result.2.1]
    change (initial.2++[(step.descend initial.1).2]).length+steps.length = initial.2.length+(step::steps).length
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

/-- Visit the entire selected path using the framed step count as
the iteration budget. Each saved sibling stays at its own span. -/
def projectedHostCornerWindowsProgram :
    Program (ProjectedHostWindow × List ProjectedHostCornerStep) ProjectedHostCornerRead Request Read := by
  let cap := physicalMonomialBudget Request 48 2
  let start := (projectFirst W_projectedHostCornerReopening Steps).fanout (constant Request Frames [])
  let fold := cappedThreadFold Read S addFrameProgram ((0,0),[])
  exact (projectSecond unaryNatBitEncoding Read).comp (fold.comp
    ((cap.fanout start).fanout (projectSecond W_projectedHostCornerReopening Steps)))

/-- Resolve one original flag's complete enclosing context on the
real placed tape. The output refers to token positions only. -/
def projectedHostCornerReopenProgram :
    Program (LiveHostProjectorMark × List ProjectedHostToken) (Option ProjectedHostCornerRead)
      (prodBitEncoding Mark Tape) (optionBitEncoding Read) := by
  let input := prodBitEncoding Mark Tape
  let pathBits := projectedHostCornerPathBits
  let path := projectedHostCornerLookupProgram
  let tape := projectSecond Mark Tape
  let start := (constant input N_projectedHostCornerReopening 0).fanout ((lengthFramedList projectedHostTokenBits).comp tape)
  let steps := (projectSecond N_projectedHostCornerReopening Steps).comp ((optionGetD pathBits (0,[])).comp path)
  let opened := (optionSome Read).comp (projectedHostCornerWindowsProgram.comp (start.fanout steps))
  exact (selectByBool (optionBitEncoding Read)).comp (((optionIsSome pathBits).comp path).fanout
    (opened.fanout (constant input (optionBitEncoding Read) none)))

/-- Read the original flag from a literal projected instruction. -/
def projectedHostTokenMark : ProjectedHostToken → Option LiveHostProjectorMark
  | .inl (some (.inr mark),_) => some mark
  | _ => none

/-- The marks of the corner occurrences are the marks read along the postorder. -/
theorem projectedHostCornerOccurrences_marks (tree : ProjectedHostTree) :
    (projectedHostCornerOccurrences tree).map Prod.fst = tree.postorder.filterMap projectedHostTokenMark := by
  induction tree with
  | leaf tag choices =>
    cases tag with
    | none => rfl
    | some tag => cases tag <;> rfl
  | unary address choices child ih =>
    simp only [projectedHostCornerOccurrences,List.map_map,Function.comp_def,ProjectedHostCornerOccurrence.below,
      FixedRecordTree.postorder,List.filterMap_append,List.filterMap_cons,projectedHostTokenMark,
      List.filterMap_nil,List.append_nil]
    exact ih
  | binary tag choices left right ihLeft ihRight =>
    simp only [projectedHostCornerOccurrences,List.map_append,List.map_map,Function.comp_def,
      ProjectedHostCornerOccurrence.below,FixedRecordTree.postorder,List.filterMap_append,List.filterMap_cons,
      projectedHostTokenMark,List.filterMap_nil,List.append_nil]
    exact congrArg₂ List.append ihLeft ihRight

end SymPlGH.Record
