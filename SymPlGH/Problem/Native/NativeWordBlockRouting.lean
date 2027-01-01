module

public import SymPlGH.Core.Native.NativeWordAddressedProgram
public import SymPlGH.Problem.Record.RecordCappedPostorder
public import SymPlGH.Complexity.Structured.OptionMap
public import SymPlGH.Encoding.FiniteType

/-!
# Right and left block addresses of the original words

The old word handles retain their numbered instructions. The
column reads are computed once at each address, in both orientations.
A concatenation reads the earlier right factor before the left.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold SymPlGH.Record
open scoped BigOperators

/-- The right-to-left and left-to-right routes at one word address. -/
abbrev WordBlockRoute (c : ℕ) := (Fin c → Option (Fin c)) × (Fin c → Option (Fin c))

namespace WordBlockRoute

variable {c : ℕ}

/-- The identity route. -/
def empty : WordBlockRoute c := (some,some)

/-- The route that sends every block nowhere. -/
def missing : WordBlockRoute c := (fun _ => none,fun _ => none)

/-- The composite of two routes. -/
def comp (left right : WordBlockRoute c) : WordBlockRoute c :=
  (fun i => (right.1 i).bind left.1,fun i => (left.2 i).bind right.2)

/-- The empty route is a left identity for composition. -/
@[simp] theorem empty_comp (a : WordBlockRoute c) : empty.comp a = a := by
  ext i <;> simp [empty,comp]

/-- Composing a word block route with the empty route gives the same route. -/
@[simp] theorem comp_empty (a : WordBlockRoute c) : a.comp empty = a := by
  ext i <;> simp [empty,comp]

/-- Composition of block routes is associative. -/
theorem comp_assoc (a b z : WordBlockRoute c) : (a.comp b).comp z = a.comp (b.comp z) := by
  apply Prod.ext <;> funext i <;> simp [comp, Option.bind_assoc]

/-- Swapping a composition composes the swapped routes in reverse order. -/
theorem swap_comp (a b : WordBlockRoute c) : (a.comp b).swap = comp b.swap a.swap := rfl

/-- The semantics of the compact route table. -/
def word (letter : ℕ × Bool → WordBlockRoute c) : List (ℕ × Bool) → WordBlockRoute c
  | [] => empty
  | a :: rest => (letter a).comp (word letter rest)

/-- The route of a concatenated word is the composite of the routes. -/
theorem word_append (letter : ℕ × Bool → WordBlockRoute c) (a b : List (ℕ × Bool)) :
    word letter (a++b) = (word letter a).comp (word letter b) := by
  induction a with
  | nil => exact (empty_comp _).symm
  | cons h t ih => simp only [List.cons_append,word,ih,comp_assoc]

/-- If flipping the sign of a letter swaps its route, the route of the dual word is the swap of the
    route of the word. -/
theorem word_dual (letter : ℕ × Bool → WordBlockRoute c)
    (flips : ∀ a s, letter (a,!s) = (letter (a,s)).swap) (a : List (ℕ × Bool)) :
    word letter (WordNode.dualWord a) = (word letter a).swap := by
  induction a with
  | nil => rfl
  | cons h t ih =>
    rcases h with ⟨a,s⟩
    have shape : WordNode.dualWord ((a,s)::t) = WordNode.dualWord t ++ [(a,!s)] := by
      simp [WordNode.dualWord]
    rw [shape,word_append,ih,word,word,word,comp_empty,flips,swap_comp]

end WordBlockRoute

/-- The bit encoding of `WordBlockRoute c`. -/
abbrev wordBlockRouteBits (c : ℕ) : BitEncoding (WordBlockRoute c) :=
  finiteTypeBitEncoding (WordBlockRoute c)

variable {c : ℕ}

abbrev NativeWordBlockRouting.Name := prodBitEncoding natBitEncoding boolBitEncoding
open NativeWordBlockRouting
abbrev MaybeName := optionBitEncoding Name
abbrev NativeWordBlockRouting.R := addressedWordRowBits
local notation "Routes" => listBitEncoding (wordBlockRouteBits c)

variable (letter : Program (ℕ × Bool) (WordBlockRoute c)
  (prodBitEncoding natBitEncoding boolBitEncoding) (wordBlockRouteBits c))

def blockRouteStep (prior : List (WordBlockRoute c)) (row : AddressedWordRow) :
    List (WordBlockRoute c) :=
  let earlier (i : ℕ) := prior[i]?.getD WordBlockRoute.missing
  prior ++ [if row.2.1 then
    if row.2.2.1 then (earlier row.2.2.2.1).swap
    else (earlier row.2.2.2.1).comp (earlier row.2.2.2.2)
  else (row.1.map letter.run).getD WordBlockRoute.empty]

def blockRouteStepProgram :
    Program (List (WordBlockRoute c) × AddressedWordRow) (List (WordBlockRoute c))
      (prodBitEncoding Routes R) Routes := by
  let bits := wordBlockRouteBits c
  let before := projectFirst Routes R
  let row := projectSecond Routes R
  let name := (projectFirst MaybeName WordCursor.cursorRowBits).comp row
  let operator := (projectSecond MaybeName WordCursor.cursorRowBits).comp row
  let twoN := prodBitEncoding natBitEncoding natBitEncoding
  let tail := (projectSecond boolBitEncoding (prodBitEncoding boolBitEncoding twoN)).comp operator
  let isOperator := (projectFirst boolBitEncoding (prodBitEncoding boolBitEncoding twoN)).comp operator
  let isDual := (projectFirst boolBitEncoding twoN).comp tail
  let children := (projectSecond boolBitEncoding twoN).comp tail
  let read := selectFramedListGetD bits WordBlockRoute.missing
  let first := read.comp (((projectFirst natBitEncoding natBitEncoding).comp children).fanout before)
  let second := read.comp (((projectSecond natBitEncoding natBitEncoding).comp children).fanout before)
  let dual := (ofFiniteDomain bits bits Prod.swap).comp first
  let cat := (ofFiniteDomain (prodBitEncoding bits bits) bits
    (fun a : WordBlockRoute c × WordBlockRoute c => a.1.comp a.2)).comp (first.fanout second)
  let composite := (selectByBool bits).comp (isDual.fanout (dual.fanout cat))
  let atom := (optionGetD bits WordBlockRoute.empty).comp ((mapOptionProgram letter (0,false)).comp name)
  let current := (selectByBool bits).comp (isOperator.fanout (composite.fanout atom))
  exact (appendSingletonFramedList bits).comp (before.fanout current)

private theorem blockRouteStepProgram_run (prior : List (WordBlockRoute c)) (row : AddressedWordRow) :
    (blockRouteStepProgram letter).run (prior,row) = blockRouteStep letter prior row := by
  simp [blockRouteStepProgram,blockRouteStep]
  rfl

/-- Compute the route table without traversing expanded word ribbons. -/
def addressedWordBlockRoutesProgram :
    Program AddressedWord (List (WordBlockRoute c)) addressedWordBits Routes :=
  cappedRecordStackProgram addressedWordRowBits (wordBlockRouteBits c) (blockRouteStepProgram letter)
    (2*((∑ u : WordBlockRoute c, (wordBlockRouteBits c).size u)+2)) 1

private theorem blockRouteFold_length (prior : List (WordBlockRoute c)) (rows : AddressedWord) :
    (rows.foldl (blockRouteStep letter) prior).length = prior.length+rows.length := by
  induction rows generalizing prior with
  | nil => simp
  | cons row rest ih => simp [ih,blockRouteStep,Nat.add_right_comm,Nat.add_assoc]

/-- The block routes program folds the block route step over the rows, starting from the empty
    list. -/
theorem addressedWordBlockRoutesProgram_run (rows : AddressedWord) :
    (addressedWordBlockRoutesProgram letter).run rows = rows.foldl (blockRouteStep letter) [] := by
  classical
  let width := ∑ u : WordBlockRoute c, (wordBlockRouteBits c).size u
  unfold addressedWordBlockRoutesProgram
  rw [cappedRecordStackProgram_run_of_prefixBound]
  · simp only [stateAfter,blockRouteStepProgram_run]
  · intro used left split
    have count : used.length ≤ addressedWordBits.size rows := by
      have shorter : used.length ≤ rows.length := by rw [split,List.length_append]; exact Nat.le_add_right _ _
      exact shorter.trans (length_le_listBitEncodingSize addressedWordRowBits rows)
    simp only [stateAfter,blockRouteStepProgram_run]
    let states := used.foldl (blockRouteStep letter) []
    change (Routes).size states ≤ 2*(width+2)*((addressedWordBits).size rows+1)^1
    have bits : ∀ u ∈ states, (wordBlockRouteBits c).size u ≤ width :=
      fun u _ => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    have countStates : states.length ≤ addressedWordBits.size rows := by
      have countEq : states.length = used.length := by
        simpa only [List.length_nil,Nat.zero_add] using blockRouteFold_length letter [] used
      rw [countEq]
      exact count
    have bound := listBitEncoding_size_le (wordBlockRouteBits c) states width bits
    refine bound.trans ?_
    have sumBound := Nat.mul_le_mul_right (width+1) countStates
    rw [pow_one]
    nlinarith

end SymPlGH.NativeOwner
