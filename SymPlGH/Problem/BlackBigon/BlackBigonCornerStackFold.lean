module

public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStackStep
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# Fold the opened stack with a polynomial-size tape state

A step adds one paid pair or one complete original sibling.
Only the physical frame list is counted. The addressed stage
never expands the product of occupied carrier choices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

private abbrev N := natBitEncoding
private abbrev B := boolBitEncoding
private abbrev U := unitBitEncoding
private abbrev Token := projectedHostTokenBits
private abbrev cornerStackTape := listBitEncoding Token
private abbrev Hints := listBitEncoding U
private abbrev Visit := prodBitEncoding N N
private abbrev Visits := listBitEncoding Visit
abbrev State_blackBigonCornerStackFold := blackBigonStackStateBits
abbrev BlackBigonCornerStackFold.Frame := blackBigonStackFrameBits
open BlackBigonCornerStackFold
abbrev Input_blackBigonCornerStackFold := inputEncoding State_blackBigonCornerStackFold Frame

private theorem stateSize (s : BlackBigonStackState) :
    State_blackBigonCornerStackFold.size s =
      2*N.size s.1+4*cornerStackTape.size s.2.1.1+2*cornerStackTape.size s.2.1.2+Visits.size s.2.2+4 := by
  simp only [State_blackBigonCornerStackFold,blackBigonStackStateBits,prodBitEncoding_size]
  change 2*N.size s.1+1+(2*(2*cornerStackTape.size s.2.1.1+1+cornerStackTape.size s.2.1.2)+1+Visits.size s.2.2) = _
  omega

private theorem tape_unary_size (address : ℕ) (hints : List Unit) :
    Token.size (.inr (.inl (address,hints))) = 2*N.size address+Hints.size hints+3 := by
  change (sumBitEncoding (prodBitEncoding (optionBitEncoding projectedHostLeafBits) Hints)
    (sumBitEncoding (prodBitEncoding N Hints) (prodBitEncoding U Hints))).size (.inr (.inl (address,hints))) = _
  rw [sumBitEncoding_size_inr,sumBitEncoding_size_inl,prodBitEncoding_size]
  change 2*N.size address+1+Hints.size hints+1+1 = _
  omega

private theorem tape_binary_size (hints : List Unit) :
    Token.size (.inr (.inr ((),hints))) = Hints.size hints+3 := by
  change (sumBitEncoding (prodBitEncoding (optionBitEncoding projectedHostLeafBits) Hints)
    (sumBitEncoding (prodBitEncoding N Hints) (prodBitEncoding U Hints))).size (.inr (.inr ((),hints))) = _
  rw [sumBitEncoding_size_inr,sumBitEncoding_size_inr,prodBitEncoding_size,unitBitEncoding_size]
  change 2*0+1+Hints.size hints+1+1 = _
  omega

private theorem singletonSize {T : Type} (encoding : BitEncoding T) (value : T) :
    (listBitEncoding encoding).size [value] = 2*(encoding.size value+2) := by
  simp only [listBitEncoding_size,listEncodingTokenCount]

private theorem stackStep_visitCount (s : BlackBigonStackState) (frame : BlackBigonStackFrame) :
    (blackBigonStackStateStep s frame).2.2.length ≤ s.2.2.length+1 := by
  rcases frame with ⟨address,hints⟩ | ⟨side,sibling,hints⟩
  · simp only [blackBigonStackStateStep,List.length_append,List.length_singleton,le_rfl]
  · cases side <;> exact Nat.le_succ _

private theorem stackStep_first (s : BlackBigonStackState) (frame : BlackBigonStackFrame) :
    (blackBigonStackStateStep s frame).1 = s.1 := by
  rcases frame with ⟨address,hints⟩ | ⟨side,sibling,hints⟩
  · rfl
  · cases side <;> rfl

private theorem stackStep_size (s : BlackBigonStackState) (frame : BlackBigonStackFrame) (width : ℕ)
    (positive : 1 ≤ width) (base : N.size s.1 ≤ width) (visits : s.2.2.length ≤ 2*width)
        (fit : Frame.size frame ≤ width) :
    State_blackBigonCornerStackFold.size (blackBigonStackStateStep s frame) ≤ State_blackBigonCornerStackFold.size s + 400*width := by
  rw [stateSize,stateSize]
  rcases frame with ⟨address,hints⟩ | ⟨side,sibling,hints⟩
  · let next := s.1+2*s.2.2.length
    have nextSize : N.size next ≤ 6*width := by
      have total : N.size next ≤ N.size s.1+N.size (2*s.2.2.length)+1 :=
        natBitEncoding_size_add_le s.1 (2*s.2.2.length)
      have body : N.size (2*s.2.2.length) ≤ 2*s.2.2.length := by
        rw [natBitEncoding_size_eq_natSize]
        exact natSize_le_self _
      omega
    have outSize : N.size (next+1) ≤ 7*width := by
      have add : N.size (next+1) ≤ N.size next+1 := natBitEncoding_size_succ_le next
      omega
    change (sumBitEncoding (prodBitEncoding N Hints)
      (prodBitEncoding B (prodBitEncoding cornerStackTape Hints))).size (.inl (address,hints)) ≤ width at fit
    rw [sumBitEncoding_size_inl,prodBitEncoding_size] at fit
    change (2*N.size address+1+Hints.size hints)+1 ≤ width at fit
    let left : ProjectedHostToken := .inr (.inl (next,hints))
    let right : ProjectedHostToken := .inr (.inl (next+1,hints))
    have leftSize : cornerStackTape.size (s.2.1.1++[left])+2 = cornerStackTape.size s.2.1.1+2*(2*N.size next+Hints.size hints+3+2) := by
      have word : cornerStackTape.size [left] = 2*(2*N.size next+Hints.size hints+3+2) := by
        rw [singletonSize,show Token.size left = 2*N.size next+Hints.size hints+3 from tape_unary_size next hints]
      rw [← word]
      exact listBitEncoding_size_append Token s.2.1.1 [left]
    have rightSize : cornerStackTape.size (s.2.1.2++[right])+2 =
        cornerStackTape.size s.2.1.2+2*(2*N.size (next+1)+Hints.size hints+3+2) := by
      have word : cornerStackTape.size [right] = 2*(2*N.size (next+1)+Hints.size hints+3+2) := by
        rw [singletonSize, show Token.size right = 2*N.size (next+1)+Hints.size hints+3 from tape_unary_size (next+1)
            hints]
      rw [← word]
      exact listBitEncoding_size_append Token s.2.1.2 [right]
    have visitSize : Visits.size (s.2.2++[(address,next)])+2 =
        Visits.size s.2.2+2*(2*N.size address+1+N.size next+2) := by
      have word : Visits.size [(address,next)] = 2*(2*N.size address+1+N.size next+2) := by
        rw [singletonSize,prodBitEncoding_size]
      rw [← word]
      exact listBitEncoding_size_append Visit s.2.2 [(address,next)]
    change 2*N.size s.1+4*cornerStackTape.size (s.2.1.1++[left])+2*cornerStackTape.size (s.2.1.2++[right])+
      Visits.size (s.2.2++[(address,next)])+4 ≤ _
    omega
  · change (sumBitEncoding (prodBitEncoding N Hints)
      (prodBitEncoding B (prodBitEncoding cornerStackTape Hints))).size (.inr (side,sibling,hints)) ≤ width at fit
    rw [sumBitEncoding_size_inr,prodBitEncoding_size,prodBitEncoding_size] at fit
    change (2*B.size side+1+(2*cornerStackTape.size sibling+1+Hints.size hints))+1 ≤ width at fit
    let node : ProjectedHostToken := .inr (.inr ((),hints))
    have nodeSize : cornerStackTape.size [node] = 2*(Hints.size hints+3+2) := by
      rw [singletonSize,show Token.size node = Hints.size hints+3 from tape_binary_size hints]
    cases side
    · have merged := listBitEncoding_size_append Token s.2.1.2 sibling
      have appended := listBitEncoding_size_append Token (s.2.1.2++sibling) [node]
      change 2*N.size s.1+4*cornerStackTape.size s.2.1.1+2*cornerStackTape.size (s.2.1.2++sibling++[node])+
        Visits.size s.2.2+4 ≤ _
      change cornerStackTape.size (s.2.1.2++sibling) + 2 = cornerStackTape.size s.2.1.2 + cornerStackTape.size sibling at merged
      change cornerStackTape.size (s.2.1.2++sibling++[node]) + 2 = cornerStackTape.size (s.2.1.2++sibling) + cornerStackTape.size [node] at appended
      omega
    · have merged := listBitEncoding_size_append Token sibling s.2.1.1
      have appended := listBitEncoding_size_append Token (sibling++s.2.1.1) [node]
      change 2*N.size s.1+4*cornerStackTape.size (sibling++s.2.1.1++[node])+2*cornerStackTape.size s.2.1.2+
        Visits.size s.2.2+4 ≤ _
      change cornerStackTape.size (sibling++s.2.1.1) + 2 = cornerStackTape.size sibling + cornerStackTape.size s.2.1.1 at merged
      change cornerStackTape.size (sibling++s.2.1.1++[node]) + 2 = cornerStackTape.size (sibling++s.2.1.1) + cornerStackTape.size [node] at appended
      omega

private theorem stackFold_size (width : ℕ) (positive : 1 ≤ width) (s : BlackBigonStackState)
    (frames : List BlackBigonStackFrame) (base : N.size s.1 ≤ width)
    (visits : s.2.2.length+frames.length ≤ 2*width) (fit : ∀ f ∈ frames, Frame.size f ≤ width) :
    State_blackBigonCornerStackFold.size (frames.foldl blackBigonStackStateStep s) ≤ State_blackBigonCornerStackFold.size s + frames.length*(400*width) := by
  induction frames generalizing s with
  | nil => simp
  | cons frame frames ih =>
    let next := blackBigonStackStateStep s frame
    have step : State_blackBigonCornerStackFold.size next ≤ State_blackBigonCornerStackFold.size s+400*width :=
      stackStep_size s frame width positive base (by simp only [List.length_cons] at visits; omega)
          (fit _ List.mem_cons_self)
    have bound := stackStep_visitCount s frame
    have left : next.2.2.length+frames.length ≤ 2*width := by
      change next.2.2.length ≤ s.2.2.length+1 at bound
      simp only [List.length_cons] at visits
      omega
    have keeps : N.size next.1 ≤ width := by
      rw [show next.1 = s.1 from stackStep_first s frame]
      exact base
    have later := ih next keeps left (fun f hf => fit f (List.mem_cons_of_mem _ hf))
    change State_blackBigonCornerStackFold.size (frames.foldl blackBigonStackStateStep next) ≤ State_blackBigonCornerStackFold.size s+(frames.length+1)*(400*width)
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem stackFold_prefix :
    IntermediateStateSizeBound State_blackBigonCornerStackFold Frame (fun input => blackBigonStackStateStep input.1 input.2)
      (monomialMajorant 512 2) := by
  intro s frames taken remaining prefixRead
  let size := Input_blackBigonCornerStackFold.size (s,frames)
  have desc : size = 2*State_blackBigonCornerStackFold.size s+1+(listBitEncoding Frame).size frames := prodBitEncoding_size State_blackBigonCornerStackFold _ _
  have prefixLen : taken.length ≤ frames.length := by rw [prefixRead,List.length_append]; omega
  have frameLen : frames.length ≤ (listBitEncoding Frame).size frames := length_le_listBitEncodingSize _ _
  have initLen : s.2.2.length ≤ State_blackBigonCornerStackFold.size s := by
    have rowLen : s.2.2.length ≤ Visits.size s.2.2 := length_le_listBitEncodingSize Visit s.2.2
    rw [stateSize]
    omega
  have current := stackFold_size (size+1) (by omega) s taken
    (by rw [stateSize] at desc; omega)
    (by omega)
    (fun f used => (bitEncoding_size_le_listBitEncoding_size_of_mem Frame frames f
      (prefixRead.symm ▸ List.mem_append_left _ used)).trans (by omega))
  have initCap : State_blackBigonCornerStackFold.size s ≤ size+1 := by omega
  have prefixCap : taken.length ≤ size+1 := by omega
  have product := Nat.mul_le_mul_right (400*(size+1)) prefixCap
  change State_blackBigonCornerStackFold.size (taken.foldl blackBigonStackStateStep s) ≤ _
  rw [monomialMajorant_eval]
  nlinarith only [current,initCap,product,show size+1 ≤ (size+1)^2 by nlinarith]

/-- One actual framed fold processes the whole selected path
with a quadratic bound on the encoded intermediate state. -/
def blackBigonStackFoldProgram : Program (BlackBigonStackState × List BlackBigonStackFrame) BlackBigonStackState Input_blackBigonCornerStackFold
    State_blackBigonCornerStackFold :=
  threadedListFold State_blackBigonCornerStackFold Frame (blackBigonStackStateStepProgram.transport (fun p => blackBigonStackStateStep p.1 p.2)
    (fun p => blackBigonStackStateStepProgram_run p.1 p.2)) 512 2 stackFold_prefix

namespace ProjectedHostCornerContext

end ProjectedHostCornerContext

end SymPlGH.Record
