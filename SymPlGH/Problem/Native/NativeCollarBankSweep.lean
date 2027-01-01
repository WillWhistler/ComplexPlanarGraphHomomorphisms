module

public import SymPlGH.Problem.Native.NativeCollarBankLookup
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# Print the current label after each marked collar run

The collar writer supplies a direction and a list of unchanged
word addresses. The single computed bank table is read at those
addresses, and the current label is advanced in traversal order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneSegment

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
  SymPlGH.Complexity.TM2ThreadedListFold
open scoped BigOperators

variable {c : ℕ}
abbrev N_nativeCollarBankSweep := natBitEncoding
abbrev B_nativeCollarBankSweep := boolBitEncoding
abbrev F_nativeCollarBankSweep := finBitEncoding c
abbrev NativeCollarBankSweep.O := optionBitEncoding (F_nativeCollarBankSweep (c := c))
open NativeCollarBankSweep
abbrev NativeCollarBankSweep.Route := wordBlockRouteBits c
abbrev Mark_nativeCollarBankSweep := prodBitEncoding (Route (c := c)) B_nativeCollarBankSweep
abbrev State_nativeCollarBankSweep := prodBitEncoding (O (c := c)) (listBitEncoding (O (c := c)))
abbrev NativeCollarBankSweep.Step := prodBitEncoding (State_nativeCollarBankSweep (c := c)) (Mark_nativeCollarBankSweep (c := c))
abbrev Output_nativeCollarBankSweep := prodBitEncoding B_nativeCollarBankSweep (prodBitEncoding addressedWordBits (listBitEncoding N_nativeCollarBankSweep))
abbrev NativeCollarBankSweep.Sweep := prodBitEncoding Output_nativeCollarBankSweep (F_nativeCollarBankSweep (c := c))
abbrev Directed_nativeCollarBankSweep := listBitEncoding (prodBitEncoding N_nativeCollarBankSweep B_nativeCollarBankSweep)
abbrev NativeCollarBankSweep.Passage := prodBitEncoding addressedWordBits Directed_nativeCollarBankSweep

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {lc rc : I ↪ Fin l ⊕ Fin r}
  {C : NativeUniformCodeModel R side (if side then rc else lc) emb} (D : NativeBankShoreData C)
      (number : D.Label ≃ Fin c)

def NativeCollarBankSweep.labelStep (state : Option (Fin c) × List (Option (Fin c))) (row : WordBlockRoute c × Bool) :=
  let next := state.1.bind (fun label => (signedBankReadLabelProgram D number).run (row.1,row.2,label))
  (next,state.2 ++ [next])

def labelStepProgram :
    Program ((Option (Fin c) × List (Option (Fin c))) × (WordBlockRoute c × Bool))
      (Option (Fin c) × List (Option (Fin c))) (Step (c := c)) (State_nativeCollarBankSweep (c := c)) := by
  let item := projectSecond (State_nativeCollarBankSweep (c := c)) (Mark_nativeCollarBankSweep (c := c))
  let state := projectFirst (State_nativeCollarBankSweep (c := c)) (Mark_nativeCollarBankSweep (c := c))
  let current := (projectFirst (O (c := c)) (listBitEncoding (O (c := c)))).comp state
  let labels := (projectSecond (O (c := c)) (listBitEncoding (O (c := c)))).comp state
  let next := (ofFiniteDomain (prodBitEncoding (O (c := c)) (Mark_nativeCollarBankSweep (c := c))) (O (c := c))
    (fun (i : Option (Fin c) × (WordBlockRoute c × Bool)) =>
      i.1.bind (fun a => (signedBankReadLabelProgram D number).run (i.2.1,i.2.2,a)))).comp (current.fanout item)
  exact next.fanout ((appendSingletonFramedList (O (c := c))).comp (labels.fanout next))

@[simp] theorem labelStepProgram_run
    (state : Option (Fin c) × List (Option (Fin c))) (row : WordBlockRoute c × Bool) :
    (labelStepProgram D number).run (state,row) = labelStep D number state row := by
  simp [labelStepProgram,labelStep]

abbrev NativeCollarBankSweep.labelSize (c : ℕ) := ∑ value : Option (Fin c), (O (c := c)).size value

theorem labelStep_bound :
    IntermediateStateSizeBound (State_nativeCollarBankSweep (c := c)) (Mark_nativeCollarBankSweep (c := c))
        (labelStepProgram D number).run (monomialMajorant (8*(labelSize c+2)) 1) := by
  intro initial entries used rest decomposition
  let input := (inputEncoding (State_nativeCollarBankSweep (c := c)) (Mark_nativeCollarBankSweep (c := c))).size (initial,entries)
  let current := stateAfter (labelStepProgram D number).run initial used
  have count (init : Option (Fin c) × List (Option (Fin c))) (more : List (WordBlockRoute c × Bool)) :
      (stateAfter (labelStepProgram D number).run init more).2.length = init.2.length+more.length := by
    induction more generalizing init with
    | nil => simp [stateAfter]
    | cons token tail prior =>
      change (stateAfter (labelStepProgram D number).run ((labelStepProgram D number).run (init, token)) tail).2.length
          = _
      rw [prior,labelStepProgram_run]
      simp only [labelStep,List.length_append,List.length_nil,List.length_cons]
      omega
  have inputSize : input = 2*(State_nativeCollarBankSweep (c := c)).size initial+1+(listBitEncoding (Mark_nativeCollarBankSweep (c := c))).size entries :=
    prodBitEncoding_size (State_nativeCollarBankSweep (c := c)) (listBitEncoding (Mark_nativeCollarBankSweep (c := c))) (initial,entries)
  have stateSize : (State_nativeCollarBankSweep (c := c)).size initial =
      2*(O (c := c)).size initial.1+1+(listBitEncoding (O (c := c))).size initial.2 :=
    prodBitEncoding_size (O (c := c)) (listBitEncoding (O (c := c))) initial
  have before : initial.2.length ≤ input := by
    have length := length_le_listBitEncodingSize (O (c := c)) initial.2
    rw [inputSize,stateSize]
    omega
  have adds : used.length ≤ input := by
    have prior : used.length ≤ entries.length := by rw [decomposition,List.length_append]; exact Nat.le_add_right _ _
    have length := prior.trans (length_le_listBitEncodingSize (Mark_nativeCollarBankSweep (c := c)) entries)
    rw [inputSize]
    omega
  have length : current.2.length ≤ 2*input := by
    change (stateAfter (labelStepProgram D number).run initial used).2.length ≤ _
    rw [count]
    omega
  have element (v : Option (Fin c)) : (O (c := c)).size v ≤ labelSize c :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have trace := listBitEncoding_size_le (O (c := c)) current.2 (labelSize c) (fun v _ => element v)
  have bounded := Nat.mul_le_mul_right (labelSize c+1) length
  change (State_nativeCollarBankSweep (c := c)).size current ≤ (monomialMajorant (8*(labelSize c+2)) 1).eval input
  rw [monomialMajorant_eval,pow_one,prodBitEncoding_size]
  have last := element current.1
  nlinarith

/-- Read the word table once and advance the current in the
physical direction of each successive crossed handle. -/
def directedBankSweepProgram (leafRows : List (WordBlockRoute c)) (default : WordBlockRoute c) :
    Program ((AddressedWord × List (ℕ × Bool)) × Fin c)
      (Option (Fin c) × List (Option (Fin c))) (prodBitEncoding Passage (F_nativeCollarBankSweep (c := c))) (State_nativeCollarBankSweep (c := c)) := by
  let address := prodBitEncoding N_nativeCollarBankSweep B_nativeCollarBankSweep
  let report := projectFirst Passage (F_nativeCollarBankSweep (c := c))
  let words := (projectFirst addressedWordBits Directed_nativeCollarBankSweep).comp report
  let handles := (projectSecond addressedWordBits Directed_nativeCollarBankSweep).comp report
  let read := addressedWordBlockRoutesProgram (finiteSignedBankLetterProgram leafRows default)
  let table := listBitEncoding (Route (c := c))
  let selector := projectSecond table address
  let pick := (selectFramedListGetD (Route (c := c)) WordBlockRoute.missing).comp
    (((projectFirst N_nativeCollarBankSweep B_nativeCollarBankSweep).comp selector).fanout (projectFirst table address))
  let mark := retainedWordRow (pick.fanout ((projectSecond N_nativeCollarBankSweep B_nativeCollarBankSweep).comp selector))
  let initial := ((ofFiniteDomain (F_nativeCollarBankSweep (c := c)) (O (c := c)) some).comp (projectSecond Passage (F_nativeCollarBankSweep (c := c)))).fanout
    (constant (prodBitEncoding Passage (F_nativeCollarBankSweep (c := c))) (listBitEncoding (O (c := c))) [])
  exact (threadedListFold (State_nativeCollarBankSweep (c := c)) (Mark_nativeCollarBankSweep (c := c)) (labelStepProgram D number) (8*(labelSize c+2)) 1
      (labelStep_bound D number)).comp
    (initial.fanout (mark.comp ((read.comp words).fanout handles)))

/-- A run with one traversal direction uses the same bank
updates at every original handle. -/
def signedBankSweepProgram (leafRows : List (WordBlockRoute c)) (default : WordBlockRoute c) :
    Program ((Bool × AddressedWord × List ℕ) × Fin c) (Option (Fin c) × List (Option (Fin c))) (Sweep (c := c))
        (State_nativeCollarBankSweep (c := c)) := by
  let report := projectFirst Output_nativeCollarBankSweep (F_nativeCollarBankSweep (c := c))
  let data := prodBitEncoding addressedWordBits (listBitEncoding N_nativeCollarBankSweep)
  let flag := (projectFirst B_nativeCollarBankSweep data).comp report
  let context := (projectSecond B_nativeCollarBankSweep data).comp report
  let words := (projectFirst addressedWordBits (listBitEncoding N_nativeCollarBankSweep)).comp context
  let handles := (projectSecond addressedWordBits (listBitEncoding N_nativeCollarBankSweep)).comp context
  let mark := retainedWordRow ((projectSecond B_nativeCollarBankSweep N_nativeCollarBankSweep).fanout (projectFirst B_nativeCollarBankSweep N_nativeCollarBankSweep))
  exact (directedBankSweepProgram D number leafRows default).comp
    ((words.fanout (mark.comp (flag.fanout handles))).fanout (projectSecond Output_nativeCollarBankSweep (F_nativeCollarBankSweep (c := c))))

attribute [local irreducible] directedBankSweepProgram

variable {U : Type} {source : U → PlacedCheckerboardSource R false true lc rc emb} {one : U}
  (left : CheckerboardEncoderControl R false lc emb) (right : CheckerboardEncoderControl R true rc emb)
  (letter : ℕ → NativeSourceOneSegment source one) (occupied : ∀ a, Nonempty (letter a).val.Index)

end SymPlGH.TwoSorted.NativeSourceOneSegment
