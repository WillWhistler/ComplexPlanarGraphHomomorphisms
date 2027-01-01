module

public import SymPlGH.Core.Native.NativeWordCursorLocateStep
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Encoding.ListSizeMonotone

/-!
# A paid search for the two pieces of an old word

The clock consists of one entry per written node. Only input
addresses, bounded binary offsets and one path bit per visit
are stored while locating the cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner.WordCursor

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

local notation "N" => natBitEncoding
local notation "B" => boolBitEncoding
local notation "C" => listBitEncoding cursorRowBits
local notation "L" => listBitEncoding N
local notation "D" => listBitEncoding B
local notation "T" => prodBitEncoding C L
local notation "S" => prodBitEncoding N (prodBitEncoding N D)

private theorem stateBits_size (s : LocateState) :
    locateBits.size s = 2*(T).size s.1+1 + (2*(N).size s.2.1+1 + (2*(N).size s.2.2.1+1 + (D).size s.2.2.2)) := by
  simp only [locateBits,prodBitEncoding_size]

private theorem countAt_size (row : List ℕ) (i q : ℕ) (fit : (L).size row ≤ q) :
    (N).size (row[i]?.getD 0) ≤ q := by
  cases read : row[i]? with
  | none => simpa only [Option.getD_none,natBitEncoding_size_eq_natSize,Nat.size_zero] using Nat.zero_le q
  | some n =>
    exact (bitEncoding_size_le_listBitEncoding_size_of_mem N row n (List.mem_of_getElem? read)).trans fit

private theorem child_size (rows : List CursorRow) (i q : ℕ) (fit : (C).size rows ≤ q) :
    let row := rows[i]?.getD (false,false,0,0)
    (N).size row.2.2.1 ≤ q ∧ (N).size row.2.2.2 ≤ q := by
  cases read : rows[i]? with
  | none => simpa only [Option.getD_none,natBitEncoding_size_eq_natSize,Nat.size_zero] using
    (And.intro (Nat.zero_le q) (Nat.zero_le q))
  | some row =>
    have inside := (bitEncoding_size_le_listBitEncoding_size_of_mem cursorRowBits rows row
      (List.mem_of_getElem? read)).trans fit
    simp only [cursorRowBits,prodBitEncoding_size,boolBitEncoding_size] at inside
    change 2*1+1+(2*1+1+(2*(N).size row.2.2.1+1+(N).size row.2.2.2)) ≤ q at inside
    dsimp only [Option.getD_some]
    exact ⟨by omega,by omega⟩

private def Fits (q : ℕ) (s : LocateState) : Prop :=
  (T).size s.1 ≤ q ∧ (N).size s.2.1 ≤ q ∧ (N).size s.2.2.1 ≤ q

private theorem locateStep_fits (s : LocateState) (q : ℕ) (fits : Fits q s) :
    Fits q (locateStep s) ∧ (locateStep s).2.2.2.length ≤ s.2.2.2.length+1 := by
  rcases s with ⟨⟨operators,lengths⟩,address,offset,history⟩
  obtain ⟨table,index,cut⟩ := fits
  change (T).size (operators,lengths) ≤ q at table
  have tableMass : 2*(C).size operators+1+(L).size lengths ≤ q := by
    simpa only [prodBitEncoding_size,Prod.fst,Prod.snd] using table
  have ops : (C).size operators ≤ q := by omega
  have nums : (L).size lengths ≤ q := by omega
  let row := operators[address]?.getD (false,false,0,0)
  let left := lengths[row.2.2.1]?.getD 0
  have children := child_size operators address q ops
  have first : (N).size row.2.2.1 ≤ q := children.1
  have second : (N).size row.2.2.2 ≤ q := children.2
  have dual : (N).size (left-offset) ≤ q := by
    rw [natBitEncoding_size_eq_natSize]
    exact (Nat.size_le_size (Nat.sub_le _ _)).trans (by
      rw [← natBitEncoding_size_eq_natSize]
      exact countAt_size lengths row.2.2.1 q nums)
  have right : (N).size (offset-left) ≤ q := by
    rw [natBitEncoding_size_eq_natSize]
    exact (Nat.size_le_size (Nat.sub_le _ _)).trans (by
      rw [← natBitEncoding_size_eq_natSize]
      exact cut)
  have stays : Fits q ((operators,lengths),address,offset,history) ∧ history.length ≤ history.length+1 :=
    ⟨⟨table,index,cut⟩,Nat.le_succ _⟩
  have transition : locateStep ((operators,lengths),address,offset,history) =
      if offset = 0 then ((operators,lengths),address,offset,history)
      else if offset = lengths[address]?.getD 0 then ((operators,lengths),address,offset,history)
      else if row.1 then
        if row.2.1 then ((operators,lengths),row.2.2.1,left-offset,false::history)
        else if left < offset then ((operators,lengths),row.2.2.2,offset-left,true::history)
        else ((operators,lengths),row.2.2.1,offset,false::history)
      else ((operators,lengths),address,offset,history) := rfl
  rw [transition]
  split_ifs
  · exact stays
  · exact stays
  · exact ⟨⟨table,first,dual⟩,le_rfl⟩
  · exact ⟨⟨table,second,right⟩,le_rfl⟩
  · exact ⟨⟨table,first,cut⟩,le_rfl⟩
  · exact stays

private theorem locateFold_fits (s : LocateState) (clock : List Unit) (q : ℕ) (fits : Fits q s) :
    let out := clock.foldl (fun s _ => locateStep s) s
    Fits q out ∧ out.2.2.2.length ≤ s.2.2.2.length+clock.length := by
  induction clock generalizing s with
  | nil => simpa only [List.foldl_nil,List.length_nil,Nat.add_zero] using And.intro fits le_rfl
  | cons one rest earlier =>
    have step := locateStep_fits s q fits
    have tail := earlier (locateStep s) step.1
    simp only [List.foldl_cons,List.length_cons]
    exact ⟨tail.1,by have := step.2; have := tail.2; omega⟩

theorem size_envelope : IntermediateStateSizeBound locateBits unitBitEncoding locateStepProgram.run
    (monomialMajorant 20 1) := by
  intro s clock consumed remaining split
  let q := (inputEncoding locateBits unitBitEncoding).size (s,clock)
  have read : q = 2*locateBits.size s+1+(listBitEncoding unitBitEncoding).size clock :=
    prodBitEncoding_size _ _ _
  have initial : locateBits.size s ≤ q := by omega
  have first : Fits q s := by
    rw [stateBits_size] at initial
    exact ⟨by omega,by omega,by omega⟩
  have steps : consumed.length ≤ q := by
    have mass := length_le_listBitEncodingSize unitBitEncoding clock
    have prefixLength : consumed.length ≤ clock.length := by
      rw [split,List.length_append]
      exact Nat.le_add_right _ _
    exact prefixLength.trans (mass.trans (by omega))
  have bitsAtStart : s.2.2.2.length ≤ q := by
    have mass := length_le_listBitEncodingSize B s.2.2.2
    rw [stateBits_size] at initial
    omega
  let out := consumed.foldl (fun s _ => locateStep s) s
  obtain ⟨⟨t,a,p⟩,history⟩ := locateFold_fits s consumed q first
  have cutLength : out.2.2.2.length ≤ 2*q := by
    change out.2.2.2.length ≤ s.2.2.2.length+consumed.length at history
    omega
  have cutBits : (D).size out.2.2.2 ≤ 2*((2*q)*2+1) := by
    calc
      _ ≤ 2*(out.2.2.2.length*(1+1)+1) :=
        listBitEncoding_size_le B _ 1 (fun b _ => by rw [boolBitEncoding_size])
      _ ≤ _ := by omega
  simp only [stateAfter,locateStepProgram_run,monomialMajorant_eval]
  change locateBits.size out ≤ 20*(q+1)^1
  rw [stateBits_size,pow_one]
  change (T).size out.1 ≤ q at t
  change (N).size out.2.1 ≤ q at a
  change (N).size out.2.2.1 ≤ q at p
  omega

/-- Inspect one constructor per clock entry. Every intermediate
offset stays bounded by the original binary input. -/
def locateClockedProgram : Program (LocateState × List Unit) LocateState
    (inputEncoding locateBits unitBitEncoding) locateBits :=
  threadedListFold locateBits unitBitEncoding locateStepProgram 20 1 size_envelope

/-- Direct the recorded prefix to the original cut reader. The
clock comes from the old address roster itself. -/
def locateCutProgram :
    Program (LocateRows × (ℕ × ℕ)) (Bool × List Bool)
      (prodBitEncoding T (prodBitEncoding N N)) (prodBitEncoding B D) := by
  let input := prodBitEncoding T (prodBitEncoding N N)
  let rows := projectFirst T (prodBitEncoding N N)
  let source := projectSecond T (prodBitEncoding N N)
  let root := (projectFirst N N).comp source
  let offset := (projectSecond N N).comp source
  let path := constant input D []
  let initial := rows.fanout (root.fanout (offset.fanout path))
  let operators := (projectFirst C L).comp rows
  let clock := (mapFramedList (constant cursorRowBits unitBitEncoding ())).comp operators
  let out := locateClockedProgram.comp (initial.fanout clock)
  let rest := (projectSecond T S).comp out
  let status := (projectSecond N (prodBitEncoding N D)).comp rest
  let after := lessThan.comp ((constant input N 0).fanout ((projectFirst N D).comp status))
  let descent := (reverseFramedList B).comp ((projectSecond N D).comp status)
  exact after.fanout descent

end SymPlGH.NativeOwner.WordCursor
