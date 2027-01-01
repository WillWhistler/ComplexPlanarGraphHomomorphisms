module

public import SymPlGH.Evaluation.Ordinary.Record.StrandPrograms
public import SymPlGH.Evaluation.Ordinary.Record.StrandGrowth
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Encoding.FinListUniformSize

/-!
# The fold of the list steps

Lemma 17.27: the list steps of a whole strand program as one costed program
(`stepFoldProgram`). The size of the list state after `k` steps is bounded by a fixed multiple of
`(N + 1)^2`, where `N` is the size of the input (`stepL_prefixBound`), by the growth bounds of
`StrandGrowth`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

namespace Strand

variable {m : ℕ}

/-! ## Sizes of the encodings -/

/-- The token count of a list encoding. -/
theorem tokenCount_eq {α : Type} (enc : BitEncoding α) :
    ∀ L : List α, listEncodingTokenCount enc L = (L.map fun x => enc.size x + 1).sum + 1
  | [] => rfl
  | x :: L => by
    simp only [listEncodingTokenCount, List.map_cons, List.sum_cons, tokenCount_eq enc L]
    omega

/-- A size bound for a list from bounds on its entries. -/
theorem listSize_le {α : Type} (enc : BitEncoding α) (L : List α) (g : α → ℕ)
    (h : ∀ x ∈ L, enc.size x ≤ g x) :
    (listBitEncoding enc).size L ≤ 2 * ((L.map g).sum + L.length + 1) := by
  rw [listBitEncoding_size, tokenCount_eq]
  have : (L.map fun x => enc.size x + 1).sum ≤ (L.map g).sum + L.length := by
    induction L with
    | nil => simp
    | cons x L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := h x List.mem_cons_self
      have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      omega
  omega

/-- A size bound for a list from a uniform bound on its entries. -/
theorem listSize_le_const {α : Type} (enc : BitEncoding α) (L : List α) (b : ℕ)
    (h : ∀ x ∈ L, enc.size x ≤ b) : (listBitEncoding enc).size L ≤ 2 * (L.length * (b + 1) + 1) := by
  have := listSize_le enc L (fun _ => b) h
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at this
  nlinarith

/-- The length of a list is at most its encoded size. -/
theorem length_le_listSize {α : Type} (enc : BitEncoding α) (L : List α) :
    L.length ≤ (listBitEncoding enc).size L :=
  SymPlGH.length_le_listBitEncodingSize enc L

/-- The encoding of an element of `ZMod 2` has size at most one. -/
theorem zBits_size_le (z : ZMod 2) : zBits.size z ≤ 1 := by
  fin_cases z <;> decide

/-- A bound on the size of a letter. -/
def letterSizeBound (m : ℕ) : ℕ := 2 * finBitEncodingUniformBound m + 3

/-- The size of a letter is bounded. -/
theorem letterBits_size_le (l : Letter m) : (letterBits m).size l ≤ letterSizeBound m := by
  rcases l with _ | ⟨a, b⟩
  · rw [optionBitEncoding_size_none]; unfold letterSizeBound; omega
  · rw [optionBitEncoding_size_some, prodBitEncoding_size, boolBitEncoding_size]
    have := finBitEncoding_size_le_uniformBound m a
    dsimp only
    unfold letterSizeBound; omega

/-- The size of an arc is bounded by its length. -/
theorem arcBits_size_le (x : List (Letter m) × ZMod 2) :
    (arcBits m).size x ≤ 4 * (x.1.length * (letterSizeBound m + 1)) + 6 := by
  rw [prodBitEncoding_size]
  have h1 : (wordBits m).size x.1 ≤ 2 * (x.1.length * (letterSizeBound m + 1) + 1) :=
    listSize_le_const (letterBits m) x.1 (letterSizeBound m) fun l _ => letterBits_size_le l
  have h2 := zBits_size_le x.2
  omega

/-- The size of a list of arcs is bounded by its letters. -/
theorem arcList_size_le (L : List (List (Letter m) × ZMod 2)) :
    (listBitEncoding (arcBits m)).size L ≤
      2 * (4 * (letterSizeBound m + 1) * letters L + 7 * L.length + 1) := by
  have e : (L.map fun x => 4 * (x.1.length * (letterSizeBound m + 1)) + 6).sum =
      4 * (letterSizeBound m + 1) * letters L + 6 * L.length := by
    induction L with
    | nil => simp [letters]
    | cons x L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, letters] at ih ⊢
      rw [ih]; ring
  have h := listSize_le (arcBits m) L (fun x => 4 * (x.1.length * (letterSizeBound m + 1)) + 6)
    fun x _ => arcBits_size_le x
  omega

/-- The number of letters is at most the size of the arc list. -/
theorem letters_le_size (L : List (List (Letter m) × ZMod 2)) :
    letters L ≤ (listBitEncoding (arcBits m)).size L := by
  rw [listBitEncoding_size, tokenCount_eq]
  have : letters L ≤ (L.map fun x => (arcBits m).size x + 1).sum := by
    induction L with
    | nil => simp [letters]
    | cons x L ih =>
      simp only [List.map_cons, List.sum_cons, letters] at ih ⊢
      have h1 : x.1.length ≤ (wordBits m).size x.1 := length_le_listSize (letterBits m) x.1
      have h2 : (wordBits m).size x.1 ≤ (arcBits m).size x := by rw [prodBitEncoding_size]; omega
      omega
  omega

/-- The size of the encoding of `n` is at most `n`. -/
theorem natSize_le_self (n : ℕ) : natBitEncoding.size n ≤ n := by
  rw [natBitEncoding_size_eq_natSize]
  exact Nat.size_le.mpr (Nat.lt_two_pow_self)

/-- The size of the sum of the slot keys is at most the size of the slot list. -/
theorem natSize_sum_le (L : List (ℕ × ZMod 2)) :
    natBitEncoding.size (L.map Prod.fst).sum ≤ (listBitEncoding slotBits).size L := by
  rw [listBitEncoding_size, tokenCount_eq]
  have : natBitEncoding.size (L.map Prod.fst).sum ≤ (L.map fun x => slotBits.size x + 1).sum := by
    induction L with
    | nil => exact Nat.le_of_eq rfl
    | cons x L ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := natBitEncoding_size_add_le x.1 (L.map Prod.fst).sum
      have h2 : slotBits.size x = 2 * natBitEncoding.size x.1 + 1 + zBits.size x.2 := prodBitEncoding_size _ _ _
      omega
  omega

/-- The size of a slot list from a bound on its keys. -/
theorem slotList_size_le (L : List (ℕ × ZMod 2)) (b : ℕ) (h : ∀ e ∈ L, natBitEncoding.size e.1 ≤ b) :
    (listBitEncoding slotBits).size L ≤ 2 * (L.length * (2 * b + 3) + 1) := by
  have := listSize_le_const slotBits L (2 * b + 2) fun e he => by
    rw [prodBitEncoding_size]; have := h e he; have := zBits_size_le e.2; omega
  simpa [show 2 * b + 2 + 1 = 2 * b + 3 by omega] using this

/-- The size of a list state. -/
theorem cstate_size (c : CState m) :
    (cstateBits m).size c = 2 * (listBitEncoding slotBits).size c.1 + 1 +
      (2 * (listBitEncoding (arcBits m)).size c.2.1 + 1 +
        (2 * (listBitEncoding (arcBits m)).size c.2.2.1 + 1 + zBits.size c.2.2.2)) := by
  simp only [cstateBits, prodBitEncoding_size]

/-! ## The envelope -/

/-- The constant of the state envelope. -/
def foldConstant (m : ℕ) : ℕ := 200 + 64 * (letterSizeBound m + 1)

/-- **The size of the list state after `k` steps** from `c₀` is at most a fixed multiple of
`(size c₀ + k + 1)^2`. -/
theorem growth_size_le {c₀ c : CState m} {k : ℕ} (h : Growth c₀ k c) :
    (cstateBits m).size c ≤ foldConstant m * ((cstateBits m).size c₀ + k + 1) ^ 2 := by
  set N₀ := (cstateBits m).size c₀
  have e₀ := cstate_size c₀
  have hS₀ := length_le_listSize slotBits c₀.1
  have hA₀ := length_le_listSize (arcBits m) c₀.2.1
  have hC₀ := length_le_listSize (arcBits m) c₀.2.2.1
  have hl₀A := letters_le_size c₀.2.1
  have hl₀C := letters_le_size c₀.2.2.1
  have hsum := natSize_sum_le c₀.1
  set M := N₀ + k + 1 with hM
  have hS : c.1.length ≤ 2 * M := by have := h.slots; omega
  have hB : ∀ e ∈ c.1, natBitEncoding.size e.1 ≤ 3 * M := fun e he => by
    have h1 := natBitEncoding_size_mono (h.ids e he)
    have h2 := natBitEncoding_size_add_le ((c₀.1.map Prod.fst).sum) (c₀.2.1.length + k)
    have h3 := natSize_le_self (c₀.2.1.length + k)
    rw [show (c₀.1.map Prod.fst).sum + c₀.2.1.length + k = (c₀.1.map Prod.fst).sum +
      (c₀.2.1.length + k) by omega] at h1
    omega
  have hA : c.2.1.length ≤ 2 * M := by have := h.arcs; omega
  have hC : c.2.2.1.length ≤ 2 * M := by have := h.curves; omega
  have hL : letters c.2.1 + letters c.2.2.1 ≤ 3 * M := by have := h.letters; omega
  have sS := slotList_size_le c.1 (3 * M) hB
  have sA := arcList_size_le c.2.1
  have sC := arcList_size_le c.2.2.1
  have hz := zBits_size_le c.2.2.2
  rw [cstate_size]
  have p1 : c.1.length * (2 * (3 * M) + 3) ≤ 2 * M * (9 * M) := by
    apply Nat.mul_le_mul hS; omega
  have p2 : 4 * (letterSizeBound m + 1) * letters c.2.1 + 4 * (letterSizeBound m + 1) * letters c.2.2.1 ≤
      4 * (letterSizeBound m + 1) * (3 * M) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hL
  have hM1 : 1 ≤ M := by omega
  have q1 : 4 * (letterSizeBound m + 1) * (3 * M) ≤ 12 * (letterSizeBound m + 1) * M ^ 2 := by
    have : M ≤ M ^ 2 := by nlinarith
    nlinarith
  unfold foldConstant
  nlinarith

/-- Iterating the step client folds the list step. -/
theorem stepClient_iterate (c₀ : CState m) (consumed : List (MoveCode m)) :
    stateAfter stepClient.run c₀ consumed =
      (consumed.map MoveCode.decode).foldl (fun c μ => c.stepL (d := 1) μ) c₀ := by
  induction consumed generalizing c₀ with
  | nil => rfl
  | cons μ rest ih =>
    simp only [stateAfter, List.foldl_cons, List.map_cons] at ih ⊢
    rw [stepClient_run]
    exact ih _

/-- **The envelope of the list steps.** -/
theorem stepL_prefixBound :
    IntermediateStateSizeBound (cstateBits m) (moveCodeBits m) stepClient.run
      (monomialMajorant (foldConstant m) 2) := by
  intro initial entries consumed remaining hsplit
  rw [stepClient_iterate]
  have hg := growth_foldl (d := 1) initial (consumed.map MoveCode.decode) initial 0 (growth_zero initial)
  rw [zero_add, List.length_map] at hg
  have hs := growth_size_le hg
  have hk : consumed.length + 1 ≤ (listBitEncoding (moveCodeBits m)).size entries := by
    have := length_le_listSize (moveCodeBits m) entries
    rw [listBitEncoding_size, tokenCount_eq] at this ⊢
    have hl : consumed.length ≤ entries.length := by rw [hsplit]; simp
    have : entries.length ≤ (entries.map fun x => (moveCodeBits m).size x + 1).sum := by
      clear this hl hsplit
      induction entries with
      | nil => simp
      | cons x L ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    omega
  rw [monomialMajorant_eval, show (inputEncoding (cstateBits m) (moveCodeBits m)).size (initial, entries) =
    2 * (cstateBits m).size initial + 1 + (listBitEncoding (moveCodeBits m)).size entries from
      prodBitEncoding_size _ _ _]
  calc (cstateBits m).size _ ≤ foldConstant m * ((cstateBits m).size initial + consumed.length + 1) ^ 2 := hs
    _ ≤ foldConstant m * (2 * (cstateBits m).size initial + 1 +
          (listBitEncoding (moveCodeBits m)).size entries + 1) ^ 2 := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_left
        omega

/-- **The list steps of a strand program**, as one costed program. -/
def stepFoldProgram : Program (CState m × List (MoveCode m)) (CState m)
    (inputEncoding (cstateBits m) (moveCodeBits m)) (cstateBits m) :=
  threadedListFold (cstateBits m) (moveCodeBits m) stepClient (foldConstant m) 2 stepL_prefixBound

/-- The step fold program folds the decoded steps over the state. -/
theorem stepFoldProgram_run (c₀ : CState m) (codes : List (MoveCode m)) :
    stepFoldProgram.run (c₀, codes) =
      (codes.map MoveCode.decode).foldl (fun c μ => c.stepL (d := 1) μ) c₀ := by
  rw [stepFoldProgram, threadedListFold_run, foldWords_eq_stateAfter, stepClient_iterate]

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
