module

public import SymPlGH.Problem.CaiChen.CaiChenSelfGeneratingPacketStackSource
public import SymPlGH.Problem.CaiChen.CaiChenRuntimeIndexedPacketGrammar

/-!
# Packet-stack construction through the last useful suffix

The recursive packet printer needs a positive remaining prefix. A
stack of length `s` can therefore append at `s + 2 ≤ n`, reaching
length `n - 1` from the empty stack. The generic self-generating
fold below uses exactly this room condition. Its public program
already prints a source-paid unary cap and an input-bounded action
list; no unbounded append hypothesis is needed.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

noncomputable abbrev StackEncoding {d : ℕ}
    (P : Presentation d) (L : WeightedLanguage P.K d) :=
  originalMarginalPacketStackEncoding P L

noncomputable abbrev CaiChenRuntimePacketGrammarPenultimate.StateEncoding {d : ℕ}
    (P : Presentation d) (L : WeightedLanguage P.K d) :=
  prodBitEncoding (checkedRawCSPBitEncoding L)
    (StackEncoding P L)
open CaiChenRuntimePacketGrammarPenultimate

/-- An append client with a positive remaining prefix preserves
exact packets along any finite marker list ending by depth `n-1`. -/
theorem selfGeneratingPacketStackFold_sourcePaid_penultimate
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (next : Program
      (CheckedRawCSP L × OriginalMarginalPacketStack P L)
      (OriginalMarginalPacketStack P L)
      (StateEncoding P L) (StackEncoding P L))
    (hnext : ∀ (input : CheckedRawCSP L)
      (stack : OriginalMarginalPacketStack P L),
      IsSourcePaidOriginalMarginalPacketStack P L fallback
        operation input stack →
      stack.length + 2 ≤ input.val.variableCount →
      let printed := next.run (input, stack)
      IsSourcePaidOriginalMarginalPacketStack P L fallback
        operation input printed ∧
      printed.length = stack.length + 1)
    (input : CheckedRawCSP L)
    (initial : OriginalMarginalPacketStack P L)
    (hinitial : IsSourcePaidOriginalMarginalPacketStack P L
      fallback operation input initial)
    (markers : List Unit)
    (hroom : initial.length + markers.length + 1 ≤
      input.val.variableCount) :
    let output :=
      (foldWords
        (selfGeneratingPacketStackStepProgram P L next).run
        ((input, initial), markers)).2
    IsSourcePaidOriginalMarginalPacketStack P L fallback
      operation input output ∧
    output.length = initial.length + markers.length ∧
    (StackEncoding P L).size output ≤
      uniformSourcePaidPacketStackBitBudget P L
        ((checkedRawCSPBitEncoding L).size input) := by
  induction markers generalizing initial with
  | nil =>
      change IsSourcePaidOriginalMarginalPacketStack P L
          fallback operation input initial ∧
        initial.length = initial.length + 0 ∧
        (StackEncoding P L).size initial ≤
          uniformSourcePaidPacketStackBitBudget P L
            ((checkedRawCSPBitEncoding L).size input)
      exact ⟨hinitial, by omega,
        originalMarginalPacketStack_size_le_source P L input
          initial hinitial.2.1 hinitial.2.2⟩
  | cons marker rest ih =>
      cases marker
      have hstepRoom : initial.length + 2 ≤
          input.val.variableCount := by
        simp only [List.length_cons] at hroom
        omega
      obtain ⟨hpaid, hlen⟩ :=
        hnext input initial hinitial hstepRoom
      have htailRoom :
          (next.run (input, initial)).length +
              rest.length + 1 ≤
            input.val.variableCount := by
        rw [hlen]
        simp only [List.length_cons] at hroom
        omega
      obtain ⟨htail, htailLen, htailSize⟩ :=
        ih (next.run (input, initial)) hpaid htailRoom
      simp only [foldWords, List.foldl_cons,
        selfGeneratingPacketStackStepProgram_run,
        List.length_cons] at *
      refine ⟨htail, ?_, htailSize⟩
      omega

private theorem unitList_eq_replicate
    (markers : List Unit) :
    markers = List.replicate markers.length () := by
  induction markers with
  | nil => rfl
  | cons marker rest ih =>
      cases marker
      simpa only [List.length_cons, List.replicate_succ]
        using congrArg (List.cons ()) ih

/-- Every prefix of the public ordinary fold fits the same cap
paid by the original checked CSP. -/
theorem selfGeneratingPacketStackFold_prefixSize_penultimate
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (next : Program
      (CheckedRawCSP L × OriginalMarginalPacketStack P L)
      (OriginalMarginalPacketStack P L)
      (StateEncoding P L) (StackEncoding P L))
    (hnext : ∀ (input : CheckedRawCSP L)
      (stack : OriginalMarginalPacketStack P L),
      IsSourcePaidOriginalMarginalPacketStack P L fallback
        operation input stack →
      stack.length + 2 ≤ input.val.variableCount →
      let printed := next.run (input, stack)
      IsSourcePaidOriginalMarginalPacketStack P L fallback
        operation input printed ∧
      printed.length = stack.length + 1)
    (input : CheckedRawCSP L)
    (initial : OriginalMarginalPacketStack P L)
    (hinitial : IsSourcePaidOriginalMarginalPacketStack P L
      fallback operation input initial)
    (markers : List Unit)
    (hroom : initial.length + markers.length + 1 ≤
      input.val.variableCount) :
    ∀ consumed remaining,
      markers = consumed ++ remaining →
      (StateEncoding P L).size
        (stateAfter
          (selfGeneratingPacketStackStepProgram P L next).run
          (input, initial) consumed) ≤
      selfGeneratingPacketStackStateBudget P L
        ((checkedRawCSPBitEncoding L).size input) := by
  intro consumed remaining hsplit
  have hconsumed : initial.length + consumed.length + 1 ≤
      input.val.variableCount := by
    rw [hsplit] at hroom
    simp only [List.length_append] at hroom
    omega
  have hpaid := selfGeneratingPacketStackFold_sourcePaid_penultimate
    P L fallback operation next hnext input initial hinitial
    consumed hconsumed
  have hinput := selfGeneratingPacketStackFold_input P L
    next input initial consumed
  rw [← foldWords_eq_stateAfter]
  simp only [StateEncoding, prodBitEncoding_size]
  rw [hinput]
  exact Nat.add_le_add_left hpaid.2.2 _

/-- A source-relative cap disables all resets through the last
useful packet suffix. -/
theorem selfGeneratingPacketStackCappedFold_exact_penultimate
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (next : Program
      (CheckedRawCSP L × OriginalMarginalPacketStack P L)
      (OriginalMarginalPacketStack P L)
      (StateEncoding P L) (StackEncoding P L))
    (reset : CheckedRawCSP L × OriginalMarginalPacketStack P L)
    (hnext : ∀ (input : CheckedRawCSP L)
      (stack : OriginalMarginalPacketStack P L),
      IsSourcePaidOriginalMarginalPacketStack P L fallback
        operation input stack →
      stack.length + 2 ≤ input.val.variableCount →
      let printed := next.run (input, stack)
      IsSourcePaidOriginalMarginalPacketStack P L fallback
        operation input printed ∧
      printed.length = stack.length + 1)
    (input : CheckedRawCSP L)
    (initial : OriginalMarginalPacketStack P L)
    (hinitial : IsSourcePaidOriginalMarginalPacketStack P L
      fallback operation input initial)
    (markers : List Unit)
    (hroom : initial.length + markers.length + 1 ≤
      input.val.variableCount)
    (cap : ℕ)
    (hcap : selfGeneratingPacketStackStateBudget P L
      ((checkedRawCSPBitEncoding L).size input) ≤ cap) :
    (selfGeneratingPacketStackCappedFold P L next reset).run
      ((cap, (input, initial)), markers) =
      (cap, foldWords
        (selfGeneratingPacketStackStepProgram P L next).run
        ((input, initial), markers)) := by
  apply cappedThreadFold_run_of_prefixBound
  intro consumed remaining hsplit
  exact (selfGeneratingPacketStackFold_prefixSize_penultimate
    P L fallback operation next hnext input initial hinitial
    markers hroom consumed remaining hsplit).trans hcap

/-- The public cap-and-marker program produces an exact
packet stack at every requested useful depth. Its weaker append
premise matches the positive-prefix recursive grammar. -/
theorem selfGeneratingPacketStackSourceProgram_sourcePaid_penultimate
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (next : Program
      (CheckedRawCSP L × OriginalMarginalPacketStack P L)
      (OriginalMarginalPacketStack P L)
      (StateEncoding P L) (StackEncoding P L))
    (reset : CheckedRawCSP L × OriginalMarginalPacketStack P L)
    (hnext : ∀ (input : CheckedRawCSP L)
      (stack : OriginalMarginalPacketStack P L),
      IsSourcePaidOriginalMarginalPacketStack P L fallback
        operation input stack →
      stack.length + 2 ≤ input.val.variableCount →
      let printed := next.run (input, stack)
      IsSourcePaidOriginalMarginalPacketStack P L fallback
        operation input printed ∧
      printed.length = stack.length + 1)
    (constant exponent : ℕ)
    (hmajorant : ∀ sourceBits,
      selfGeneratingPacketStackStateBudget P L sourceBits ≤
        constant * (sourceBits + 1) ^ exponent)
    (input : CheckedRawCSP L) (level : ℕ)
    (hlevel : level + 1 ≤ input.val.variableCount) :
    let output :=
      (selfGeneratingPacketStackSourceProgram P L next reset
        constant exponent).run (input, level)
    IsSourcePaidOriginalMarginalPacketStack P L fallback
      operation input output ∧
    output.length = level ∧
    (StackEncoding P L).size output ≤
      uniformSourcePaidPacketStackBitBudget P L
        ((checkedRawCSPBitEncoding L).size input) := by
  let sourceBits := (checkedRawCSPBitEncoding L).size input
  let cap := constant * (sourceBits + 1) ^ exponent
  have hvars : input.val.variableCount ≤ sourceBits := by
    have hraw :=
      input.val.variableCount_le_complexityBitEncoding_size
    change input.val.variableCount ≤ sourceBits
    exact hraw
  have hcap : selfGeneratingPacketStackStateBudget P L
      sourceBits ≤ cap := hmajorant sourceBits
  have hmarker : level ≤ cap := by
    have hsize : sourceBits ≤
        selfGeneratingPacketStackStateBudget P L
          sourceBits := by
      unfold selfGeneratingPacketStackStateBudget
      omega
    omega
  have hmarkerEq :
      min level (constant *
        ((checkedRawCSPBitEncoding L).size input + 1) ^
          exponent) = level := Nat.min_eq_left hmarker
  rw [selfGeneratingPacketStackSourceProgram_run]
  rw [hmarkerEq]
  rw [selfGeneratingPacketStackCappedFold_exact_penultimate
    P L fallback operation next reset hnext input []
    (sourcePaidOriginalMarginalPacketStack_nil P L
      fallback operation input) (List.replicate level ())
    (by simpa using hlevel) cap hcap]
  have hfold :=
    selfGeneratingPacketStackFold_sourcePaid_penultimate P L
      fallback operation next hnext input []
      (sourcePaidOriginalMarginalPacketStack_nil P L fallback
        operation input) (List.replicate level ())
      (by simpa using hlevel)
  simpa only [List.length_nil, Nat.zero_add,
    List.length_replicate] using hfold

/-- The same positive-prefix fold carries any proof-erased invariant
that projects to source-paid packet exactness. This is the induction
used by grammars whose recursive step requires a semantic top-frame
certificate in addition to source-paid packets. -/
theorem selfGeneratingPacketStackFold_invariant_penultimate
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (Invariant : CheckedRawCSP L →
      OriginalMarginalPacketStack P L → Prop)
    (hsource : ∀ input stack, Invariant input stack →
      IsSourcePaidOriginalMarginalPacketStack P L fallback
        operation input stack)
    (next : Program
      (CheckedRawCSP L × OriginalMarginalPacketStack P L)
      (OriginalMarginalPacketStack P L)
      (StateEncoding P L) (StackEncoding P L))
    (hnext : ∀ input stack, Invariant input stack →
      stack.length + 2 ≤ input.val.variableCount →
      Invariant input (next.run (input, stack)) ∧
      (next.run (input, stack)).length = stack.length + 1)
    (input : CheckedRawCSP L)
    (initial : OriginalMarginalPacketStack P L)
    (hinitial : Invariant input initial)
    (markers : List Unit)
    (hroom : initial.length + markers.length + 1 ≤
      input.val.variableCount) :
    let output :=
      (foldWords
        (selfGeneratingPacketStackStepProgram P L next).run
        ((input, initial), markers)).2
    Invariant input output ∧
    output.length = initial.length + markers.length ∧
    (StackEncoding P L).size output ≤
      uniformSourcePaidPacketStackBitBudget P L
        ((checkedRawCSPBitEncoding L).size input) := by
  induction markers generalizing initial with
  | nil =>
      change Invariant input initial ∧
        initial.length = initial.length + 0 ∧
        (StackEncoding P L).size initial ≤
          uniformSourcePaidPacketStackBitBudget P L
            ((checkedRawCSPBitEncoding L).size input)
      exact ⟨hinitial, by omega,
        originalMarginalPacketStack_size_le_source P L input
          initial (hsource input initial hinitial).2.1
          (hsource input initial hinitial).2.2⟩
  | cons marker rest ih =>
      cases marker
      have hstepRoom : initial.length + 2 ≤
          input.val.variableCount := by
        simp only [List.length_cons] at hroom
        omega
      obtain ⟨hnextInv, hlen⟩ :=
        hnext input initial hinitial hstepRoom
      have htailRoom :
          (next.run (input, initial)).length +
              rest.length + 1 ≤
            input.val.variableCount := by
        rw [hlen]
        simp only [List.length_cons] at hroom
        omega
      obtain ⟨htail, htailLen, htailSize⟩ :=
        ih (next.run (input, initial)) hnextInv htailRoom
      simp only [foldWords, List.foldl_cons,
        selfGeneratingPacketStackStepProgram_run,
        List.length_cons] at *
      refine ⟨htail, ?_, htailSize⟩
      omega

/-- Every prefix of an invariant-carrying packet fold fits the
same source-paid state cap used by the ordinary grammar. -/
theorem selfGeneratingPacketStackFold_invariant_prefixSize_penultimate
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (Invariant : CheckedRawCSP L →
      OriginalMarginalPacketStack P L → Prop)
    (hsource : ∀ input stack, Invariant input stack →
      IsSourcePaidOriginalMarginalPacketStack P L fallback
        operation input stack)
    (next : Program
      (CheckedRawCSP L × OriginalMarginalPacketStack P L)
      (OriginalMarginalPacketStack P L)
      (StateEncoding P L) (StackEncoding P L))
    (hnext : ∀ input stack, Invariant input stack →
      stack.length + 2 ≤ input.val.variableCount →
      Invariant input (next.run (input, stack)) ∧
      (next.run (input, stack)).length = stack.length + 1)
    (input : CheckedRawCSP L)
    (initial : OriginalMarginalPacketStack P L)
    (hinitial : Invariant input initial)
    (markers : List Unit)
    (hroom : initial.length + markers.length + 1 ≤
      input.val.variableCount) :
    ∀ consumed remaining,
      markers = consumed ++ remaining →
      (StateEncoding P L).size
        (stateAfter
          (selfGeneratingPacketStackStepProgram P L next).run
          (input, initial) consumed) ≤
      selfGeneratingPacketStackStateBudget P L
        ((checkedRawCSPBitEncoding L).size input) := by
  intro consumed remaining hsplit
  have hconsumed : initial.length + consumed.length + 1 ≤
      input.val.variableCount := by
    rw [hsplit] at hroom
    simp only [List.length_append] at hroom
    omega
  have hfold := selfGeneratingPacketStackFold_invariant_penultimate
    P L fallback operation Invariant hsource next hnext input
    initial hinitial consumed hconsumed
  have hinput := selfGeneratingPacketStackFold_input P L
    next input initial consumed
  rw [← foldWords_eq_stateAfter]
  simp only [StateEncoding, prodBitEncoding_size]
  rw [hinput]
  exact Nat.add_le_add_left hfold.2.2 _

/-- The ordinary source cap leaves an invariant-carrying fold
untruncated through every requested useful suffix level. -/
theorem selfGeneratingPacketStackCappedFold_invariant_exact_penultimate
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (Invariant : CheckedRawCSP L →
      OriginalMarginalPacketStack P L → Prop)
    (hsource : ∀ input stack, Invariant input stack →
      IsSourcePaidOriginalMarginalPacketStack P L fallback
        operation input stack)
    (next : Program
      (CheckedRawCSP L × OriginalMarginalPacketStack P L)
      (OriginalMarginalPacketStack P L)
      (StateEncoding P L) (StackEncoding P L))
    (reset : CheckedRawCSP L × OriginalMarginalPacketStack P L)
    (hnext : ∀ input stack, Invariant input stack →
      stack.length + 2 ≤ input.val.variableCount →
      Invariant input (next.run (input, stack)) ∧
      (next.run (input, stack)).length = stack.length + 1)
    (input : CheckedRawCSP L)
    (initial : OriginalMarginalPacketStack P L)
    (hinitial : Invariant input initial)
    (markers : List Unit)
    (hroom : initial.length + markers.length + 1 ≤
      input.val.variableCount)
    (cap : ℕ)
    (hcap : selfGeneratingPacketStackStateBudget P L
      ((checkedRawCSPBitEncoding L).size input) ≤ cap) :
    (selfGeneratingPacketStackCappedFold P L next reset).run
      ((cap, (input, initial)), markers) =
      (cap, foldWords
        (selfGeneratingPacketStackStepProgram P L next).run
        ((input, initial), markers)) := by
  apply cappedThreadFold_run_of_prefixBound
  intro consumed remaining hsplit
  exact (selfGeneratingPacketStackFold_invariant_prefixSize_penultimate
    P L fallback operation Invariant hsource next hnext input
    initial hinitial markers hroom consumed remaining hsplit).trans
      hcap

/-- The public source-capped program carries any proof-erased
invariant through level `n-1` when its fixed next machine preserves
that invariant at the useful successor depths. -/
theorem selfGeneratingPacketStackSourceProgram_invariant_penultimate
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (Invariant : CheckedRawCSP L →
      OriginalMarginalPacketStack P L → Prop)
    (hsource : ∀ input stack, Invariant input stack →
      IsSourcePaidOriginalMarginalPacketStack P L fallback
        operation input stack)
    (next : Program
      (CheckedRawCSP L × OriginalMarginalPacketStack P L)
      (OriginalMarginalPacketStack P L)
      (StateEncoding P L) (StackEncoding P L))
    (reset : CheckedRawCSP L × OriginalMarginalPacketStack P L)
    (hnext : ∀ input stack, Invariant input stack →
      stack.length + 2 ≤ input.val.variableCount →
      Invariant input (next.run (input, stack)) ∧
      (next.run (input, stack)).length = stack.length + 1)
    (constant exponent : ℕ)
    (hmajorant : ∀ sourceBits,
      selfGeneratingPacketStackStateBudget P L sourceBits ≤
        constant * (sourceBits + 1) ^ exponent)
    (hnil : ∀ input, Invariant input [])
    (input : CheckedRawCSP L) (level : ℕ)
    (hlevel : level + 1 ≤ input.val.variableCount) :
    let output :=
      (selfGeneratingPacketStackSourceProgram P L next reset
        constant exponent).run (input, level)
    Invariant input output ∧
    output.length = level ∧
    (StackEncoding P L).size output ≤
      uniformSourcePaidPacketStackBitBudget P L
        ((checkedRawCSPBitEncoding L).size input) := by
  let sourceBits := (checkedRawCSPBitEncoding L).size input
  let cap := constant * (sourceBits + 1) ^ exponent
  have hvars : input.val.variableCount ≤ sourceBits := by
    have hraw :=
      input.val.variableCount_le_complexityBitEncoding_size
    change input.val.variableCount ≤ sourceBits
    exact hraw
  have hcap : selfGeneratingPacketStackStateBudget P L
      sourceBits ≤ cap := hmajorant sourceBits
  have hmarker : level ≤ cap := by
    have hsize : sourceBits ≤
        selfGeneratingPacketStackStateBudget P L
          sourceBits := by
      unfold selfGeneratingPacketStackStateBudget
      omega
    omega
  have hmarkerEq :
      min level (constant *
        ((checkedRawCSPBitEncoding L).size input + 1) ^
          exponent) = level := Nat.min_eq_left hmarker
  rw [selfGeneratingPacketStackSourceProgram_run]
  rw [hmarkerEq]
  rw [selfGeneratingPacketStackCappedFold_invariant_exact_penultimate
    P L fallback operation Invariant hsource next reset hnext
    input [] (hnil input) (List.replicate level ())
    (by simpa using hlevel) cap hcap]
  have hfold :=
    selfGeneratingPacketStackFold_invariant_penultimate P L
      fallback operation Invariant hsource next hnext input []
      (hnil input) (List.replicate level ())
      (by simpa using hlevel)
  simpa only [List.length_nil, Nat.zero_add,
    List.length_replicate] using hfold

end SymPlGH.Problem.CaiChen
