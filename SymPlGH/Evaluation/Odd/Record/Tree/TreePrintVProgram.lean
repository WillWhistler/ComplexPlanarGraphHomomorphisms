module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintSize

/-!
# The compressed cup tree as a program

Theorem 15.20 and Lemma 15.24 (the cup state compressed to the selected word,
`v′ = P_U v`, printed in polynomial time).

The positions of the word, each with the code of its last recorded reader slot and its letter
(`vEntries`), are folded into the coded cup tree by one reader step each (`vStepE`, `vPrimeN_eq_foldl`).
The step is a program (`vStepProgram`); along the positions the tree grows by its position types and
three tokens per position (`vStep_count`), with fixed bit bounds of its numbers, which gives the
envelope of the fold (`vStep_prefixBound`) and the program `vPrimeProgram`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace TreePrint

open SymPlGH.Complexity SymPlGH.Complexity.Structured TreeFold

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "AB" => prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)
local notation "VE" => prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)

variable (T : PTables)

/-- **One position of the compressed cup tree**, from its code of the last slot and its letter. -/
def vStepE (A : List ℕ × List ℕ) (e : ℕ × (ℕ × ℕ)) : List ℕ × List ℕ :=
  if e.2.1 = 0 then A
  else if e.2.1 - 1 < T.rcNat e.2.2 then
    substFTN (T.twistN T.one) (letterPosN e.1 A.2) (T.readN e.2.2 (e.2.1 - 1)) (canonN [e.2.2]) A
  else A

/-- The positions with the codes of their last slots and their letters. -/
def vEntries (vsc : List XCode) (w : List ℕ) : List (ℕ × (ℕ × ℕ)) :=
  (List.range w.length).map fun q => (q, (lastCode (readerAtC vsc q), w.getD q 0))

/-- The numeric `V'` is the fold of the step over its entries. -/
theorem vPrimeN_eq_foldl (vsc : List XCode) (w : List ℕ) (A : List ℕ × List ℕ) :
    vPrimeN T vsc w A = (vEntries vsc w).foldl (vStepE T) A := by
  unfold vPrimeN vEntries
  rw [List.foldl_map]
  rfl

/-- The number of slots of a letter code, read from the table. -/
def rcProgram : Program ℕ ℕ NB NB :=
  (selectFramedListGetD NB 0).comp ((Program.identity NB).fanout (constant NB NL T.rcTable))

/-- Running `rcProgram` computes the reader code. -/
@[simp] theorem rcProgram_run (a : ℕ) : (rcProgram T).run a = T.rcNat a := by
  simp [rcProgram, selectFramedListGetD_run, PTables.rcNat, List.getD_eq_getElem?_getD]

/-- **One position of the compressed cup tree** as a program. -/
def vStepProgram : Program ((List ℕ × List ℕ) × (ℕ × (ℕ × ℕ))) (List ℕ × List ℕ) (prodBitEncoding AB VE) AB := by
  let I := prodBitEncoding AB VE
  let A : Program ((List ℕ × List ℕ) × (ℕ × (ℕ × ℕ))) (List ℕ × List ℕ) I AB := projectFirst AB VE
  let e : Program ((List ℕ × List ℕ) × (ℕ × (ℕ × ℕ))) (ℕ × (ℕ × ℕ)) I VE := projectSecond AB VE
  let q := (projectFirst NB _).comp e
  let c := (projectFirst NB NB).comp ((projectSecond NB _).comp e)
  let a := (projectSecond NB NB).comp ((projectSecond NB _).comp e)
  let tree := (projectFirst NL NL).comp A
  let ts := (projectSecond NL NL).comp A
  let i := subtract.comp (c.fanout (constant I NB 1))
  let rd := substAt' T (constant I NB T.one) (letterPosProgram.comp (q.fanout ts))
    (affine 5 8 (plusMul T.nL a i)) (canonProgram.comp ((singletonFramedList NB).comp a)) ts tree
  let sel := selectByBool AB
  exact sel.comp ((isNat 0 c).fanout (A.fanout (sel.comp ((lessThan.comp (i.fanout ((rcProgram T).comp a))).fanout
    (rd.fanout A)))))

/-- Running `vStepProgram` performs the step. -/
theorem vStepProgram_run (A : List ℕ × List ℕ) (e : ℕ × (ℕ × ℕ)) :
    (vStepProgram T).run (A, e) = vStepE T A e := by
  simp only [vStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, subtract_run, isNat_run, lessThan_run, rcProgram_run, substAt'_run, letterPosProgram_run,
    canonProgram_run, singletonFramedList_run, affine_run, plusMul_run, selectByBool_run]
  unfold vStepE PTables.readN
  by_cases h0 : e.2.1 = 0
  · simp [h0]
  · by_cases h1 : e.2.1 - 1 < T.rcNat e.2.2
    · simp [h0, h1]
    · simp [h0, h1]

/-! ## The envelope -/

variable {T} {M₀ B : ℕ}

/-- The numbers of a coded tree. -/
def OkA (β γ : ℕ) (A : List ℕ × List ℕ) : Prop := OkN (β + γ) A.1 ∧ OkN (β + 1) A.2

/-- The step keeps the bit bound. -/
theorem vStep_ok (hT : PTBound T M₀ B) {β : ℕ} (hβ : B + 4 ≤ β) {A : List ℕ × List ℕ} {e : ℕ × (ℕ × ℕ)}
    (hA : OkA β (B + 8) A) (he : e.2.1 < 2 ^ β ∧ e.2.2 < 2 ^ β) : OkA β (B + 8) (vStepE T A e) := by
  unfold vStepE
  split_ifs
  · exact hA
  · have hγ : 2 ≤ B + 8 := by omega
    have hone : T.one < 2 ^ β := lt_of_lt_of_le hT.one (pow_le_pow' (by omega))
    have hi : e.2.1 - 1 < 2 ^ β := lt_of_le_of_lt (Nat.sub_le _ _) he.1
    obtain ⟨htw, -, -⟩ := step_nums hT hβ hone he.2 0 (by omega)
    obtain ⟨-, -, hrd⟩ := step_nums hT hβ hi he.2 0 (by omega)
    have hN : OkN (β + 1) (canonN [e.2.2]) := okN_canonN (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact he.2)
    exact okN_substFTN hγ _ _ _ _ A htw hrd hN hA.1 hA.2
  · exact hA

/-- The step grows each list by at most three. -/
theorem vStep_count (A : List ℕ × List ℕ) (e : ℕ × (ℕ × ℕ)) :
    (vStepE T A e).1.length ≤ A.1.length + A.2.length + 3 ∧ (vStepE T A e).2.length ≤ A.2.length + 3 := by
  unfold vStepE
  split_ifs
  · omega
  · have h1 := length_substFTN_fst (T.twistN T.one) (letterPosN e.1 A.2) (T.readN e.2.2 (e.2.1 - 1))
      (canonN [e.2.2]) A
    have h2 := length_substFTN_snd (T.twistN T.one) (letterPosN e.1 A.2) (T.readN e.2.2 (e.2.1 - 1))
      (canonN [e.2.2]) A
    rw [length_canonN] at h1 h2
    simp at h1 h2
    omega
  · omega

/-- Folding the steps keeps the bit bound and grows the lists linearly. -/
theorem vfold_bounds (hT : PTBound T M₀ B) {β : ℕ} (hβ : B + 4 ≤ β) :
    ∀ (es : List (ℕ × (ℕ × ℕ))) (A : List ℕ × List ℕ), OkA β (B + 8) A →
      (∀ e ∈ es, e.2.1 < 2 ^ β ∧ e.2.2 < 2 ^ β) →
      OkA β (B + 8) (es.foldl (vStepE T) A) ∧
        (es.foldl (vStepE T) A).2.length ≤ A.2.length + 3 * es.length ∧
        (es.foldl (vStepE T) A).1.length ≤ A.1.length + es.length * (A.2.length + 3 * es.length + 3)
  | [], A, hA, _ => by simp [hA]
  | e :: es, A, hA, hes => by
    have hA' := vStep_ok hT hβ hA (hes e (List.mem_cons_self ..))
    obtain ⟨c1, c2⟩ := vStep_count (T := T) A e
    obtain ⟨o, l, c⟩ := vfold_bounds hT hβ es (vStepE T A e) hA' (fun x hx => hes x (List.mem_cons_of_mem _ hx))
    rw [List.foldl_cons]
    refine ⟨o, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]
      generalize es.length = k at *
      generalize (vStepE T A e).1.length = a1 at *
      generalize (vStepE T A e).2.length = a2 at *
      generalize A.1.length = b1 at *
      generalize A.2.length = b2 at *
      nlinarith

/-- Every pair of lists satisfies the bound at its own size. -/
theorem okA_size (γ : ℕ) (A : List ℕ × List ℕ) : OkA (BitEncoding.size AB A) γ A := by
  have hA : BitEncoding.size AB A = 2 * BitEncoding.size NL A.1 + 1 + BitEncoding.size NL A.2 :=
    prodBitEncoding_size _ _ _
  have up : ∀ {a b : ℕ}, a < 2 ^ b → ∀ c, a < 2 ^ (b + c) := fun h c =>
    lt_of_lt_of_le h (pow_le_pow' (by omega))
  exact ⟨fun n hn => up (lt_pow_size (by have := mem_size_le natBitEncoding hn; omega)) γ,
    fun n hn => up (lt_pow_size (by have := mem_size_le natBitEncoding hn; omega)) 1⟩

/-- The size of a pair of lists is bounded by its lengths and the bit widths. -/
theorem treeA_size_le {β γ : ℕ} (hγ : 1 ≤ γ) (A : List ℕ × List ℕ) (h : OkA β γ A) :
    BitEncoding.size AB A ≤ 8 * (3 + A.1.length + A.2.length) * (β + γ + 2) := by
  have := tree_size_le hγ (some A) (fun A' h' => by cases h'; exact h)
  rw [optionBitEncoding_size_some] at this
  simp only [cT] at this
  omega

/-- **Every intermediate tree of the compressed cup fold is polynomial in the input.** -/
theorem vStep_prefixBound (hT : PTBound T M₀ B) :
    SymPlGH.Complexity.TM2ThreadedListFold.IntermediateStateSizeBound AB VE
      (fun p => vStepE T p.1 p.2) (monomialMajorant (8 * 20 * (2 * B + 20)) 3) := by
  intro A entries consumed remaining hsplit
  change BitEncoding.size AB (consumed.foldl (vStepE T) A) ≤ _
  subst hsplit
  set Y := (SymPlGH.Complexity.TM2ThreadedListFold.inputEncoding AB VE).size (A, consumed ++ remaining)
  have hY : Y = 2 * BitEncoding.size AB A + 1 + (listBitEncoding VE).size (consumed ++ remaining) :=
    prodBitEncoding_size _ _ _
  set E := (listBitEncoding VE).size (consumed ++ remaining)
  set β := max (BitEncoding.size AB A) (max E (B + 4))
  have hβ : B + 4 ≤ β := by omega
  have hA : OkA β (B + 8) A := by
    obtain ⟨a1, a2⟩ := okA_size (B + 8) A
    have m : BitEncoding.size AB A ≤ β := by omega
    exact ⟨okN_mono (by omega) a1, okN_mono (by omega) a2⟩
  have hes : ∀ e ∈ consumed, e.2.1 < 2 ^ β ∧ e.2.2 < 2 ^ β := by
    intro e he
    have hs := mem_size_le VE (List.mem_append_left remaining he)
    rw [prodBitEncoding_size, prodBitEncoding_size] at hs
    exact ⟨lt_pow_size (show BitEncoding.size natBitEncoding e.2.1 ≤ β by omega),
      lt_pow_size (show BitEncoding.size natBitEncoding e.2.2 ≤ β by omega)⟩
  obtain ⟨hok, hl2, hl1⟩ := vfold_bounds hT hβ consumed A hA hes
  have hsz := treeA_size_le (by omega : 1 ≤ B + 8) _ hok
  have hAsz : BitEncoding.size AB A = 2 * BitEncoding.size NL A.1 + 1 + BitEncoding.size NL A.2 :=
    prodBitEncoding_size _ _ _
  have hlA := len_le_size natBitEncoding A.1
  have hlA2 := len_le_size natBitEncoding A.2
  have ht : consumed.length ≤ E := by
    have := length_le_listBitEncodingSize VE (consumed ++ remaining)
    rw [List.length_append] at this
    omega
  rw [monomialMajorant_eval]
  set x := Y + 1
  have hx1 : 1 ≤ x := by omega
  have h1x : A.1.length ≤ x := by omega
  have h2x : A.2.length ≤ x := by omega
  have htx : consumed.length ≤ x := by omega
  have hBx : β + (B + 8) + 2 ≤ (2 * B + 20) * x := by
    have : β ≤ x + B + 4 := by omega
    have : 2 * B + 20 ≤ (2 * B + 20) * x := Nat.le_mul_of_pos_right _ hx1
    nlinarith
  have hcf : 3 + (consumed.foldl (vStepE T) A).1.length + (consumed.foldl (vStepE T) A).2.length ≤ 20 * x ^ 2 := by
    have h1 : consumed.length * (A.2.length + 3 * consumed.length + 3) ≤ x * (x + 3 * x + 3) :=
      Nat.mul_le_mul htx (by omega)
    have h3 : x ≤ x ^ 2 := by nlinarith
    nlinarith
  calc BitEncoding.size AB (consumed.foldl (vStepE T) A)
      ≤ 8 * (3 + (consumed.foldl (vStepE T) A).1.length + (consumed.foldl (vStepE T) A).2.length) *
          (β + (B + 8) + 2) := hsz
    _ ≤ 8 * (20 * x ^ 2) * ((2 * B + 20) * x) := by
        apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hcf) hBx
    _ = 8 * 20 * (2 * B + 20) * x ^ 3 := by ring

/-- **The compressed cup fold as a program.** -/
def vFoldProgram (hT : PTBound T M₀ B) :
    Program ((List ℕ × List ℕ) × List (ℕ × (ℕ × ℕ))) (List ℕ × List ℕ)
      (SymPlGH.Complexity.TM2ThreadedListFold.inputEncoding AB VE) AB :=
  threadedListFold AB VE (vStepProgram T) (8 * 20 * (2 * B + 20)) 3 (by
    have h : (vStepProgram T).run = fun p => vStepE T p.1 p.2 := funext fun p => by
      rcases p with ⟨A, e⟩
      exact vStepProgram_run T A e
    rw [h]
    exact vStep_prefixBound hT)

/-- Running `vFoldProgram` folds the step. -/
theorem vFoldProgram_run (hT : PTBound T M₀ B) (A : List ℕ × List ℕ) (es : List (ℕ × (ℕ × ℕ))) :
    (vFoldProgram hT).run (A, es) = es.foldl (vStepE T) A := by
  unfold vFoldProgram
  rw [threadedListFold_run]
  induction es generalizing A with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, ← ih]
    change SymPlGH.Complexity.TM2ThreadedListFold.foldWords _ ((vStepProgram T).run (A, e), es) = _
    rw [vStepProgram_run]

local notation "XL" => listBitEncoding (prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
  (prodBitEncoding (optionBitEncoding natBitEncoding) (listBitEncoding (listBitEncoding natBitEncoding))))

/-- The entries of the positions as a program. -/
def vEntriesProgram : Program (List XCode × List ℕ) (List (ℕ × (ℕ × ℕ))) (prodBitEncoding XL NL)
    (listBitEncoding VE) := by
  let I := prodBitEncoding XL NL
  let vsc : Program (List XCode × List ℕ) (List XCode) I XL := projectFirst XL NL
  let w : Program (List XCode × List ℕ) (List ℕ) I NL := projectSecond XL NL
  let idx := (framedPrefixRange NB).comp (((lengthFramedList NB).comp w).fanout w)
  let J := prodBitEncoding NB I
  let q : Program (ℕ × (List XCode × List ℕ)) ℕ J NB := projectFirst NB I
  let ctx : Program (ℕ × (List XCode × List ℕ)) (List XCode × List ℕ) J I := projectSecond NB I
  let client := q.fanout ((lastCodeProgram.comp (readerAtProgram.comp (q.fanout ((projectFirst XL NL).comp ctx)))).fanout
    ((selectFramedListGetD NB 0).comp (q.fanout ((projectSecond XL NL).comp ctx))))
  exact (mapFramedList client).comp ((attachRetainedToFramedList NB I).comp (idx.fanout (Program.identity I)))

/-- Running `vEntriesProgram` computes the entries. -/
theorem vEntriesProgram_run (vsc : List XCode) (w : List ℕ) :
    vEntriesProgram.run (vsc, w) = vEntries vsc w := by
  simp only [vEntriesProgram, Program.comp_run, Program.fanout_run, projectSecond_run,
    lengthFramedList_run, framedPrefixRange_run, min_self, Program.identity_run,
    attachRetainedToFramedList_run, mapFramedList_run, List.map_map, vEntries]
  refine List.map_congr_left fun q _ => ?_
  simp [List.getD_eq_getElem?_getD, readerAtProgram_run, lastCodeProgram_run, selectFramedListGetD_run]

end TreePrint

end SymPlGH.Evaluation.Odd.Record
