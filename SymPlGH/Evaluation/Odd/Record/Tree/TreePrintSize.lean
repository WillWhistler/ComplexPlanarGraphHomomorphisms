module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintBounds
public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintStepProgram
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeVerticesSize

/-!
# The size of the printing stack

Theorem 15.20 (the two trees are printed in polynomial time).

The encoded size of a printing stack is at most a constant times its count (entries, words,
descriptors, tokens and position types) times the bit bound of its numbers (`stackSize_le`). Along
any word of tokens the position types grow by a bounded number per token and the count by at most
twice the position types plus the token and a constant (`printStep_count`); the numbers keep fixed
bit bounds (`printStep_ok`). This bounds every intermediate stack polynomially
(`printStep_prefixBound`) and gives the printing fold as a program (`printFoldProgram`).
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
local notation "OA" => optionBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding natBitEncoding))
local notation "DB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "PE" => prodBitEncoding (listBitEncoding natBitEncoding) (prodBitEncoding natBitEncoding
  (prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
    (prodBitEncoding (optionBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
      (listBitEncoding natBitEncoding))) (optionBitEncoding (prodBitEncoding
        (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding))))))
local notation "TLB" => prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
  (listBitEncoding natBitEncoding)
local notation "PSB" => listBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding) (prodBitEncoding natBitEncoding
  (prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
    (prodBitEncoding (optionBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
      (listBitEncoding natBitEncoding))) (optionBitEncoding (prodBitEncoding
        (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)))))))

/-- **Bounds of the tables**: the letter tables have at most `M₀` entries, and all numbers of the
tables lie below `2 ^ B`. -/
structure PTBound (T : PTables) (M₀ B : ℕ) : Prop where
  out : ∀ k, (T.outLetters k).length ≤ M₀ ∧ OkN B (T.outLetters k)
  inn : ∀ k, (T.inLetters k).length ≤ M₀ ∧ OkN B (T.inLetters k)
  mul : ∀ a b, T.mulNat a b < 2 ^ B
  inv : ∀ a, T.invNat a < 2 ^ B
  one : T.one < 2 ^ B
  nL : T.nL < 2 ^ B
  nC : T.nC < 2 ^ B

variable {T : PTables} {M₀ B : ℕ}

/-- Powers of two are monotone. -/
theorem pow_le_pow' {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h

/-- The numbers written by a step. -/
theorem step_nums (hT : PTBound T M₀ B) {β : ℕ} (hβ : B + 4 ≤ β) {h k : ℕ} (hh : h < 2 ^ β)
    (hk : k < 2 ^ β) (t : ℕ) (ht : t ≤ 7) :
    (∀ o, o < 2 ^ (β + 1) → 2 * T.twistN h o + 1 < 2 ^ (β + (B + 8))) ∧
      2 * T.kgN t k h + 1 < 2 ^ (β + (B + 8)) ∧ 2 * T.readN k h + 1 < 2 ^ (β + (B + 8)) := by
  have _ := hβ
  have e : β + (B + 8) = β + B + 8 := by omega
  rw [e]
  have hk1 : k < 2 ^ (β + 1) := lt_of_lt_of_le hk (pow_le_pow' (by omega))
  refine ⟨fun o ho => num_lt (by omega) ho hh (hT.nL : T.nL + 1 ≤ 2 ^ B),
    num_lt ht hk1 hh hT.nC.le, ?_⟩
  unfold PTables.readN
  exact num_lt (by omega) hk1 hh hT.nL.le

/-- The canonical lists of the output and input letters of `k` satisfy the bit bound at `β + 1`. -/
theorem okN_canon_table (hT : PTBound T M₀ B) {β : ℕ} (hβ : B + 4 ≤ β) (k : ℕ) :
    OkN (β + 1) (canonN (T.outLetters k)) ∧ OkN (β + 1) (canonN (T.inLetters k)) :=
  ⟨okN_canonN (okN_mono (le_trans (by omega) hβ) (hT.out k).2),
    okN_canonN (okN_mono (le_trans (by omega) hβ) (hT.inn k).2)⟩

/-- **The step of a coded tree keeps the bounds** and grows by the position types and the new types. -/
theorem stepFlat_bound (hT : PTBound T M₀ B) {β : ℕ} (hβ : B + 4 ≤ β) {A A' : List ℕ × List ℕ}
    {d : PDesc} (hd : OkN β d.2) (h1 : OkN (β + (B + 8)) A.1) (h2 : OkN (β + 1) A.2)
    (h : stepFlat T A d = some A') :
    OkN (β + (B + 8)) A'.1 ∧ OkN (β + 1) A'.2 ∧ A'.1.length ≤ A.1.length + A.2.length + (2 * M₀ + 3) ∧
      A'.2.length ≤ A.2.length + (2 * M₀ + 3) := by
  have hγ : 2 ≤ B + 8 := by omega
  have g := fun j => getD_lt_pow hd j
  have hone : T.one < 2 ^ β := lt_of_lt_of_le hT.one (pow_le_pow' (by omega))
  unfold stepFlat at h
  split_ifs at h with h7 hok hin h8 hok8
  · cases h
    obtain ⟨htw, hkg, -⟩ := step_nums hT hβ (g 4) (g 1) 7 (by omega)
    have hN := (okN_canon_table hT hβ (d.2.getD 1 0)).1
    have hl : (canonN (T.outLetters (d.2.getD 1 0))).length ≤ 2 * M₀ + 3 := by
      rw [length_canonN]; have := (hT.out (d.2.getD 1 0)).1; omega
    exact ⟨(okN_substFTN hγ _ _ _ _ A htw hkg hN h1 h2).1, (okN_substFTN hγ _ _ _ _ A htw hkg hN h1 h2).2,
      le_trans (length_substFTN_fst _ _ _ _ A) (by omega), le_trans (length_substFTN_snd _ _ _ _ A) (by omega)⟩
  · cases h
    obtain ⟨htw, hkg, -⟩ := step_nums hT hβ (g 4) (g 1) 3 (by omega)
    have hN := (okN_canon_table hT hβ (d.2.getD 1 0)).1
    have hl : (canonN (T.outLetters (d.2.getD 1 0))).length ≤ 2 * M₀ + 3 := by
      rw [length_canonN]; have := (hT.out (d.2.getD 1 0)).1; omega
    exact ⟨(okN_substFTN hγ _ _ _ _ A htw hkg hN h1 h2).1, (okN_substFTN hγ _ _ _ _ A htw hkg hN h1 h2).2,
      le_trans (length_substFTN_fst _ _ _ _ A) (by omega), le_trans (length_substFTN_snd _ _ _ _ A) (by omega)⟩
  · cases h
    obtain ⟨htw, -, hrd⟩ := step_nums hT hβ hone (g 1) 0 (by omega)
    obtain ⟨-, -, hrd⟩ := step_nums hT hβ (g 5) (g 1) 0 (by omega)
    have hN : OkN (β + 1) (canonN [d.2.getD 1 0]) := okN_canonN (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact g 1)
    have hl : (canonN [d.2.getD 1 0]).length ≤ 2 * M₀ + 3 := by rw [length_canonN]; simp
    exact ⟨(okN_substFTN hγ _ _ _ _ A htw hrd hN h1 h2).1, (okN_substFTN hγ _ _ _ _ A htw hrd hN h1 h2).2,
      le_trans (length_substFTN_fst _ _ _ _ A) (by omega), le_trans (length_substFTN_snd _ _ _ _ A) (by omega)⟩

/-- **The step of a coded cup tree keeps the bounds.** -/
theorem cupStepFlat_bound (hT : PTBound T M₀ B) {β : ℕ} (hβ : B + 4 ≤ β) {A A' : List ℕ × List ℕ}
    {d : PDesc} (hd : OkN β d.2) (h1 : OkN (β + (B + 8)) A.1) (h2 : OkN (β + 1) A.2)
    (h : cupStepFlat T A d = some A') :
    OkN (β + (B + 8)) A'.1 ∧ OkN (β + 1) A'.2 ∧ A'.1.length ≤ A.1.length + A.2.length + (2 * M₀ + 3) ∧
      A'.2.length ≤ A.2.length + (2 * M₀ + 3) := by
  have hγ : 2 ≤ B + 8 := by omega
  have g := fun j => getD_lt_pow hd j
  have hinv : T.invNat (d.2.getD 4 0) < 2 ^ β := lt_of_lt_of_le (hT.inv _) (pow_le_pow' (by omega))
  unfold cupStepFlat at h
  split_ifs at h
  cases h
  obtain ⟨htw, -, -⟩ := step_nums hT hβ hinv (g 1) 4 (by omega)
  obtain ⟨-, hkg, -⟩ := step_nums hT hβ (g 4) (g 1) 4 (by omega)
  have hN := (okN_canon_table hT hβ (d.2.getD 1 0)).2
  have hl : (canonN (T.inLetters (d.2.getD 1 0))).length ≤ 2 * M₀ + 3 := by
    rw [length_canonN]; have := (hT.inn (d.2.getD 1 0)).1; omega
  exact ⟨(okN_substFTN hγ _ _ _ _ A htw hkg hN h1 h2).1, (okN_substFTN hγ _ _ _ _ A htw hkg hN h1 h2).2,
    le_trans (length_substFTN_fst _ _ _ _ A) (by omega), le_trans (length_substFTN_snd _ _ _ _ A) (by omega)⟩

/-! ## Counts and bounds of entries and stacks -/

/-- The count of an optional coded tree. -/
def cT : Option (List ℕ × List ℕ) → ℕ
  | none => 1
  | some A => 3 + A.1.length + A.2.length

/-- The number of position types of an optional coded tree. -/
def lT : Option (List ℕ × List ℕ) → ℕ
  | none => 0
  | some A => A.2.length

/-- The count of an entry. -/
def cE (e : PEntry) : ℕ := 6 + e.1.length + e.2.2.1.2.length + cT e.2.2.2.1 + cT e.2.2.2.2

/-- The position types of an entry. -/
def lE (e : PEntry) : ℕ := lT e.2.2.2.1 + lT e.2.2.2.2

/-- **The count of a stack.** -/
def cS (st : List PEntry) : ℕ := 1 + (st.map fun e => cE e + 1).sum

/-- The position types of a stack. -/
def lS (st : List PEntry) : ℕ := (st.map lE).sum

/-- The numbers of an optional coded tree: tokens below `2 ^ (β + γ)`, types below `2 ^ (β + 1)`. -/
def okT (β γ : ℕ) (o : Option (List ℕ × List ℕ)) : Prop :=
  ∀ A, o = some A → OkN (β + γ) A.1 ∧ OkN (β + 1) A.2

/-- The numbers of an entry. -/
def okE (β γ : ℕ) (e : PEntry) : Prop :=
  OkN β e.1 ∧ e.2.1 < 2 ^ β ∧ e.2.2.1.1 < 2 ^ β ∧ OkN β e.2.2.1.2 ∧ okT β γ e.2.2.2.1 ∧ okT β γ e.2.2.2.2

/-- **The numbers of a stack.** -/
def okS (β γ : ℕ) (st : List PEntry) : Prop := ∀ e ∈ st, okE β γ e

/-- The numbers of a token with its labels. -/
def OkIP (β : ℕ) (tl : ExprToken × List ℕ) : Prop :=
  tl.1.1 < 2 ^ β ∧ OkN β tl.1.2 ∧ tl.1.2.length < 2 ^ β ∧ OkN β tl.2

/-- The size of a tree option is bounded by its count and the bit widths. -/
theorem tree_size_le {β γ : ℕ} (hγ : 1 ≤ γ) (o : Option (List ℕ × List ℕ)) (h : okT β γ o) :
    BitEncoding.size OA o ≤ 8 * cT o * (β + γ + 2) := by
  cases o with
  | none => simp [optionBitEncoding_size_none, cT]; nlinarith
  | some A =>
    obtain ⟨h1, h2⟩ := h A rfl
    rw [optionBitEncoding_size_some, prodBitEncoding_size]
    have a1 := natList_size_le A.1 h1
    have a2 := natList_size_le A.2 h2
    simp only [cT]
    nlinarith

/-- The size of a description is bounded by its length and the bit width. -/
theorem desc_size_le' {β : ℕ} (d : PDesc) (h1 : d.1 < 2 ^ β) (h2 : OkN β d.2) :
    BitEncoding.size DB d ≤ 4 * (2 + d.2.length) * (β + 2) := by
  rw [prodBitEncoding_size]
  have := nat_size_le h1
  have := natList_size_le d.2 h2
  nlinarith

/-- The size of an entry is bounded by its count and the bit widths. -/
theorem entry_size_le {β γ : ℕ} (hγ : 1 ≤ γ) (e : PEntry) (h : okE β γ e) :
    BitEncoding.size PE e ≤ 64 * cE e * (β + γ + 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [prodBitEncoding_size (listBitEncoding natBitEncoding) _ e, prodBitEncoding_size natBitEncoding _ e.2,
    prodBitEncoding_size DB _ e.2.2, prodBitEncoding_size OA OA e.2.2.2]
  have a1 := natList_size_le e.1 h1
  have a2 := nat_size_le h2
  have a3 := desc_size_le' e.2.2.1 h3 h4
  have a4 := tree_size_le hγ _ h5
  have a5 := tree_size_le hγ _ h6
  have c4 : 1 ≤ cT e.2.2.2.1 := by unfold cT; split <;> omega
  have c5 : 1 ≤ cT e.2.2.2.2 := by unfold cT; split <;> omega
  have hX : β + 2 ≤ β + γ + 2 := by omega
  have b1 := le_trans a1 (Nat.mul_le_mul_left (2 * (1 + e.1.length)) hX)
  have b3 := le_trans a3 (Nat.mul_le_mul_left (4 * (2 + e.2.2.1.2.length)) hX)
  simp only [cE]
  generalize β + γ + 2 = X at *
  generalize (listBitEncoding natBitEncoding).size e.1 = sw at *
  generalize natBitEncoding.size e.2.1 = stop at *
  generalize BitEncoding.size DB e.2.2.1 = sd at *
  generalize BitEncoding.size OA e.2.2.2.1 = s4 at *
  generalize BitEncoding.size OA e.2.2.2.2 = s5 at *
  generalize cT e.2.2.2.1 = t4 at *
  generalize cT e.2.2.2.2 = t5 at *
  generalize e.1.length = lw at *
  generalize e.2.2.1.2.length = ld at *
  nlinarith

/-- **The size of a stack** is at most a constant times its count times its bit bound. -/
theorem stackSize_le {β γ : ℕ} (hγ : 1 ≤ γ) (st : List PEntry) (h : okS β γ st) :
    BitEncoding.size PSB st ≤ 128 * cS st * (β + γ + 2) := by
  rw [list_size]
  have hx : (st.map fun e => BitEncoding.size PE e + 1).sum ≤ (st.map fun e => 64 * (β + γ + 2) * cE e + 1).sum :=
    List.sum_le_sum fun e hmem => by have := entry_size_le hγ e (h e hmem); nlinarith
  have hs : (st.map fun e => 64 * (β + γ + 2) * cE e + 1).sum = 64 * (β + γ + 2) * (st.map cE).sum + st.length := by
    rw [List.sum_map_add, List.sum_map_mul_left]; simp
  have hs2 : (st.map fun e => cE e + 1).sum = (st.map cE).sum + st.length := by
    rw [List.sum_map_add]; simp
  simp only [cS]
  rw [hs2]
  nlinarith

/-! ## The numbers of a token step -/

/-- The default entry satisfies the bound. -/
theorem okE_pdflt {β γ : ℕ} : okE β γ pdflt := by
  refine ⟨fun x hx => by simp [pdflt] at hx, Nat.two_pow_pos _, Nat.two_pow_pos _,
    fun x hx => by simp [pdflt] at hx, fun A h => by simp [pdflt] at h, fun A h => by simp [pdflt] at h⟩

/-- Every default read of a bounded stack satisfies the bound. -/
theorem okE_getD {β γ : ℕ} {st : List PEntry} (hs : okS β γ st) (i : ℕ) : okE β γ (st[i]?.getD pdflt) := by
  cases h : st[i]? with
  | none => exact okE_pdflt
  | some e => exact hs e (List.mem_of_getElem? h)

/-- The bound on stacks is closed under suffixes. -/
theorem okS_drop {β γ : ℕ} {st : List PEntry} (hs : okS β γ st) (n : ℕ) : okS β γ (st.drop n) :=
  fun e he => hs e (List.mem_of_mem_drop he)

/-- The empty list satisfies `OkN`. -/
theorem okN_nil {β : ℕ} : OkN β [] := fun x hx => by simp at hx

/-- Prepending an entry below `2 ^ β` keeps `OkN`. -/
theorem okN_cons {β x : ℕ} {l : List ℕ} (hx : x < 2 ^ β) (hl : OkN β l) : OkN β (x :: l) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  · exact hl y hy

/-- Values below sixteen are below `2 ^ β` for `β ≥ 4`. -/
theorem lt_pow_of_le {β c : ℕ} (hc : c < 16) (hβ : 4 ≤ β) : c < 2 ^ β :=
  lt_of_lt_of_le (by omega : c < 2 ^ 4) (pow_le_pow' hβ)

/-- The tensor description satisfies the bit bound. -/
theorem tensD_ok {β c : ℕ} (hβ : 4 ≤ β) {df dg : PDesc} (hc : c < 2 ^ β) (hf : OkN β df.2) (hg : OkN β dg.2) :
    (tensD c df dg).1 < 2 ^ β ∧ OkN β (tensD c df dg).2 := by
  have gf := fun j => getD_lt_pow hf j
  have gg := fun j => getD_lt_pow hg j
  unfold tensD
  split_ifs
  · exact ⟨lt_pow_of_le (by omega) hβ, okN_cons (gf 0) (okN_cons (gg 0) (okN_cons hc (okN_cons (gf 1)
      (okN_cons (gg 1) okN_nil))))⟩
  · exact ⟨lt_pow_of_le (by omega) hβ, okN_cons (gf 0) (okN_cons (gg 0) (okN_cons hc (okN_cons (gf 1)
      (okN_cons (gg 1) (okN_cons (gg 2) okN_nil)))))⟩
  · exact ⟨lt_pow_of_le (by omega) hβ, okN_append hf (okN_cons hc (okN_cons (gg 1) okN_nil))⟩
  · exact ⟨lt_pow_of_le (by omega) hβ, okN_append hf (okN_cons hc (okN_cons (gg 1) okN_nil))⟩
  · exact ⟨lt_pow_of_le (by omega) hβ, okN_nil⟩

/-- The composite flat tree satisfies the bound. -/
theorem okT_compFT (hT : PTBound T M₀ B) {β : ℕ} (hβ : B + 4 ≤ β) (c : ℕ) {f g : PEntry}
    (hf : okE β (B + 8) f) (hg : okE β (B + 8) g) : okT β (B + 8) (compFT T c f g) := by
  intro A' h
  unfold compFT at h
  split_ifs at h
  cases hA : f.2.2.2.1 with
  | none => rw [hA] at h; simp at h
  | some A =>
    rw [hA] at h
    obtain ⟨a1, a2⟩ := hf.2.2.2.2.1 A hA
    obtain ⟨b1, b2, -⟩ := stepFlat_bound hT hβ hg.2.2.2.1 a1 a2 h
    exact ⟨b1, b2⟩

/-- The composite cup tree satisfies the bound. -/
theorem okT_compCup (hT : PTBound T M₀ B) {β : ℕ} (hβ : B + 4 ≤ β) (c : ℕ) {f g : PEntry}
    (hf : okE β (B + 8) f) (hg : okE β (B + 8) g) : okT β (B + 8) (compCup T c f g) := by
  intro A' h
  unfold compCup at h
  split_ifs at h
  cases hA : g.2.2.2.2 with
  | none => rw [hA] at h; simp at h
  | some A =>
    rw [hA] at h
    obtain ⟨a1, a2⟩ := hg.2.2.2.2.2 A hA
    obtain ⟨b1, b2, -⟩ := cupStepFlat_bound hT hβ hf.2.2.2.1 a1 a2 h
    exact ⟨b1, b2⟩

/-- The paired flat tree satisfies the bound. -/
theorem okT_pairFT {β : ℕ} (c : ℕ) {f g : PEntry} (hf : okE β (B + 8) f) (hg : okE β (B + 8) g) :
    okT β (B + 8) (pairFT T c f g) := by
  intro A' h
  rw [pairFT_eq] at h
  split_ifs at h
  cases hA : f.2.2.2.1 with
  | none => rw [hA] at h; simp [pairOptFn] at h
  | some A =>
    cases hA' : g.2.2.2.1 with
    | none => rw [hA, hA'] at h; simp [pairOptFn] at h
    | some A'' =>
      rw [hA, hA'] at h
      simp only [pairOptFn, Option.some.injEq] at h
      subst h
      obtain ⟨a1, a2⟩ := hf.2.2.2.2.1 A hA
      obtain ⟨b1, b2⟩ := hg.2.2.2.2.1 A'' hA'
      exact ⟨okN_cons (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (pow_le_pow' (by omega))) (okN_append a1 b1),
        okN_append a2 b2⟩

/-- **The token step keeps the bounds of the numbers.** -/
theorem printStep_ok (hT : PTBound T M₀ B) {β : ℕ} (hβ : B + 4 ≤ β) {st : List PEntry}
    {tl : ExprToken × List ℕ} (hs : okS β (B + 8) st) (hi : OkIP β tl) : okS β (B + 8) (printStep T st tl) := by
  obtain ⟨i1, i2, i3, i4⟩ := hi
  have hc := getD_lt_pow i4 0
  have hk := getD_lt_pow i2 0
  have h0 := okE_getD hs 0
  have h1 := okE_getD hs 1
  have hr := okS_drop hs 2
  have h4 : 4 ≤ β := by omega
  unfold printStep
  by_cases t3 : tl.1.1 = 3
  · rw [ite_eq_left t3]
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨h0.1, hc, lt_pow_of_le (c := 3) (by omega) h4, okN_nil, okT_compFT hT hβ _ h1 h0,
        okT_compCup hT hβ _ h1 h0⟩
    · exact hr e he
  rw [ite_eq_right t3]
  by_cases t4 : tl.1.1 = 4
  · rw [ite_eq_left t4]
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · obtain ⟨d1, d2⟩ := tensD_ok h4 hc h1.2.2.2.1 h0.2.2.2.1
      exact ⟨okN_append h1.1 h0.1, hc, d1, d2, okT_pairFT _ h1 h0, fun A h => by simp at h⟩
    · exact hr e he
  rw [ite_eq_right t4]
  by_cases t0 : tl.1.1 = 0
  · rw [ite_eq_left t0]
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · refine ⟨okN_mono (by omega) (hT.out _).2, hc, lt_pow_of_le (c := 0) (by omega) h4,
        okN_cons hk (okN_cons hc okN_nil), fun A h => ?_, fun A h => by simp at h⟩
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨-, hkg, -⟩ := step_nums hT hβ hc hk 2 (by omega)
      have hN := (okN_canon_table hT hβ (tl.1.2.getD 0 0)).1
      refine ⟨okN_cons hkg (fun x hx => ?_), hN⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have := hN y hy
      have e2 : 2 ^ (β + 1 + 1) ≤ 2 ^ (β + (B + 8)) := pow_le_pow' (by omega)
      rw [pow_succ] at e2
      omega
    · exact hs e he
  rw [ite_eq_right t0]
  by_cases t1 : tl.1.1 = 1
  · rw [ite_eq_left t1]
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · refine ⟨i2, hc, lt_pow_of_le (c := 1) (by omega) h4, okN_cons i3 (okN_cons hc okN_nil),
        fun A h => by simp at h, fun A h => ?_⟩
      split_ifs at h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨okN_cons (lt_of_lt_of_le (by omega : 3 < 2 ^ 4) (pow_le_pow' (by omega)))
        (okN_cons (Nat.two_pow_pos _) okN_nil), okN_cons (Nat.two_pow_pos _) okN_nil⟩
    · exact hs e he
  rw [ite_eq_right t1]
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨i2, hc, lt_pow_of_le (c := 2) (by omega) h4,
      okN_cons hk (okN_cons hc (okN_cons (getD_lt_pow i4 1) okN_nil)),
      fun A h => by simp at h, fun A h => by simp at h⟩
  · exact hs e he

/-! ## The counts of a token step -/

/-- A step grows the flat lists by at most `2 M₀ + 3`. -/
theorem stepFlat_len (hT : PTBound T M₀ B) {A A' : List ℕ × List ℕ} {d : PDesc}
    (h : stepFlat T A d = some A') :
    A'.1.length ≤ A.1.length + A.2.length + (2 * M₀ + 3) ∧ A'.2.length ≤ A.2.length + (2 * M₀ + 3) := by
  unfold stepFlat at h
  split_ifs at h
  · cases h
    have hl : (canonN (T.outLetters (d.2.getD 1 0))).length ≤ 2 * M₀ + 3 := by
      rw [length_canonN]; have := (hT.out (d.2.getD 1 0)).1; omega
    exact ⟨le_trans (length_substFTN_fst _ _ _ _ A) (by omega), le_trans (length_substFTN_snd _ _ _ _ A) (by omega)⟩
  · cases h
    have hl : (canonN (T.outLetters (d.2.getD 1 0))).length ≤ 2 * M₀ + 3 := by
      rw [length_canonN]; have := (hT.out (d.2.getD 1 0)).1; omega
    exact ⟨le_trans (length_substFTN_fst _ _ _ _ A) (by omega), le_trans (length_substFTN_snd _ _ _ _ A) (by omega)⟩
  · cases h
    have hl : (canonN [d.2.getD 1 0]).length ≤ 2 * M₀ + 3 := by rw [length_canonN]; simp
    exact ⟨le_trans (length_substFTN_fst _ _ _ _ A) (by omega), le_trans (length_substFTN_snd _ _ _ _ A) (by omega)⟩

/-- A cup step grows the flat lists by at most `2 M₀ + 3`. -/
theorem cupStepFlat_len (hT : PTBound T M₀ B) {A A' : List ℕ × List ℕ} {d : PDesc}
    (h : cupStepFlat T A d = some A') :
    A'.1.length ≤ A.1.length + A.2.length + (2 * M₀ + 3) ∧ A'.2.length ≤ A.2.length + (2 * M₀ + 3) := by
  unfold cupStepFlat at h
  split_ifs at h
  cases h
  have hl : (canonN (T.inLetters (d.2.getD 1 0))).length ≤ 2 * M₀ + 3 := by
    rw [length_canonN]; have := (hT.inn (d.2.getD 1 0)).1; omega
  exact ⟨le_trans (length_substFTN_fst _ _ _ _ A) (by omega), le_trans (length_substFTN_snd _ _ _ _ A) (by omega)⟩

/-- The count of a composite flat tree is at most the count of the first tree plus twice its length
    plus `2 (2 M₀ + 3)`, and its length at most the length of the first tree plus `2 M₀ + 3`. -/
theorem compFT_count (hT : PTBound T M₀ B) (c : ℕ) (f g : PEntry) :
    cT (compFT T c f g) ≤ cT f.2.2.2.1 + 2 * lT f.2.2.2.1 + 2 * (2 * M₀ + 3) ∧
      lT (compFT T c f g) ≤ lT f.2.2.2.1 + (2 * M₀ + 3) := by
  unfold compFT
  split_ifs
  · cases hA : f.2.2.2.1 with
    | none => simp [cT, lT]
    | some A =>
      cases h : stepFlat T A g.2.2.1 with
      | none => simp only [h, Option.bind_some, cT, lT]; omega
      | some A' =>
        have := stepFlat_len hT h
        simp only [Option.bind_some, h, cT, lT]
        omega
  · cases f.2.2.2.1 <;> simp only [cT, lT] <;> omega

/-- The count of a composite cup tree is at most the count of the second tree plus twice its length
    plus `2 (2 M₀ + 3)`, and its length at most the length of the second tree plus `2 M₀ + 3`. -/
theorem compCup_count (hT : PTBound T M₀ B) (c : ℕ) (f g : PEntry) :
    cT (compCup T c f g) ≤ cT g.2.2.2.2 + 2 * lT g.2.2.2.2 + 2 * (2 * M₀ + 3) ∧
      lT (compCup T c f g) ≤ lT g.2.2.2.2 + (2 * M₀ + 3) := by
  unfold compCup
  split_ifs
  · cases hA : g.2.2.2.2 with
    | none => simp [cT, lT]
    | some A =>
      cases h : cupStepFlat T A f.2.2.1 with
      | none => simp only [h, Option.bind_some, cT, lT]; omega
      | some A' =>
        have := cupStepFlat_len hT h
        simp only [Option.bind_some, h, cT, lT]
        omega
  · cases g.2.2.2.2 <;> simp only [cT, lT] <;> omega

/-- The count of a pair is at most the sum of the counts. -/
theorem pairFT_count (c : ℕ) (f g : PEntry) :
    cT (pairFT T c f g) ≤ cT f.2.2.2.1 + cT g.2.2.2.1 ∧ lT (pairFT T c f g) ≤ lT f.2.2.2.1 + lT g.2.2.2.1 := by
  rw [pairFT_eq]
  split_ifs
  · cases f.2.2.2.1 <;> cases g.2.2.2.1
    · simp [pairOptFn, cT, lT]
    · simp [pairOptFn, cT, lT]
    · simp [pairOptFn, cT, lT]
    · simp [pairOptFn, cT, lT]; omega
  · cases f.2.2.2.1 <;> cases g.2.2.2.1 <;> simp only [cT, lT] <;> omega

/-- The tensor description grows by at most six. -/
theorem tensD_len (c : ℕ) (df dg : PDesc) : (tensD c df dg).2.length ≤ df.2.length + dg.2.length + 6 := by
  unfold tensD
  split_ifs <;> simp <;> omega

/-- The count of the empty tree is one. -/
theorem cT_none : cT none = 1 := rfl

/-- The length of the empty tree is zero. -/
theorem lT_none : lT none = 0 := rfl

/-- The count of the default entry is eight. -/
theorem cE_pdflt : cE pdflt = 8 := rfl

/-- The length of the default entry is zero. -/
theorem lE_pdflt : lE pdflt = 0 := rfl

/-- The stack measure splits off the top two entries. -/
theorem stack_split (st : List PEntry) :
    cE (st[0]?.getD pdflt) + cE (st[1]?.getD pdflt) + cS (st.drop 2) ≤ cS st + 20 ∧
      lE (st[0]?.getD pdflt) + lE (st[1]?.getD pdflt) + lS (st.drop 2) = lS st := by
  match st with
  | [] => simp [cS, lS, cE_pdflt, lE_pdflt]
  | [a] => simp [cS, lS, cE_pdflt, lE_pdflt]; omega
  | a :: b :: r => simp [cS, lS]; omega

/-- **The counts of a token step.** -/
theorem printStep_count (hT : PTBound T M₀ B) (st : List PEntry) (tl : ExprToken × List ℕ) :
    cS (printStep T st tl) ≤ cS st + 2 * lS st + tl.1.2.length + 4 * (2 * M₀ + 3) + 60 ∧
      lS (printStep T st tl) ≤ lS st + 2 * (2 * M₀ + 3) := by
  obtain ⟨sp1, sp2⟩ := stack_split st
  have hcons : ∀ (e : PEntry) (r : List PEntry), cS (e :: r) = cS r + cE e + 1 ∧ lS (e :: r) = lS r + lE e := by
    intro e r; simp [cS, lS]; omega
  unfold printStep
  by_cases t3 : tl.1.1 = 3
  · rw [ite_eq_left t3]
    obtain ⟨c1, c2⟩ := compFT_count hT (tl.2.getD 0 0) (st[1]?.getD pdflt) (st[0]?.getD pdflt)
    obtain ⟨d1, d2⟩ := compCup_count hT (tl.2.getD 0 0) (st[1]?.getD pdflt) (st[0]?.getD pdflt)
    rw [(hcons _ _).1, (hcons _ _).2]
    simp only [cE, lE] at sp1 sp2 ⊢
    simp only [List.length_nil]
    omega
  rw [ite_eq_right t3]
  by_cases t4 : tl.1.1 = 4
  · rw [ite_eq_left t4]
    obtain ⟨c1, c2⟩ := pairFT_count (T := T) (tl.2.getD 0 0) (st[1]?.getD pdflt) (st[0]?.getD pdflt)
    have dl := tensD_len (tl.2.getD 0 0) (st[1]?.getD pdflt).2.2.1 (st[0]?.getD pdflt).2.2.1
    rw [(hcons _ _).1, (hcons _ _).2]
    simp only [cE, lE] at sp1 sp2 ⊢
    simp only [List.length_append, cT_none, lT_none]
    omega
  rw [ite_eq_right t4]
  by_cases t0 : tl.1.1 = 0
  · rw [ite_eq_left t0]
    rw [(hcons _ _).1, (hcons _ _).2]
    have hl := (hT.out (tl.1.2.getD 0 0)).1
    have hc : (canonN (T.outLetters (tl.1.2.getD 0 0))).length ≤ 2 * M₀ + 1 := by rw [length_canonN]; omega
    simp only [cE, lE, cT, lT, stateFT, List.length_cons, List.length_map, List.length_nil]
    omega
  rw [ite_eq_right t0]
  by_cases t1 : tl.1.1 = 1
  · rw [ite_eq_left t1]
    rw [(hcons _ _).1, (hcons _ _).2]
    simp only [cE, lE, List.length_cons, List.length_nil]
    split_ifs <;> simp only [cT, lT, List.length_cons, List.length_nil] <;> omega
  rw [ite_eq_right t1]
  rw [(hcons _ _).1, (hcons _ _).2]
  simp only [cE, lE, cT, lT, List.length_cons, List.length_nil]
  omega

/-! ## The envelope of the printing fold -/

/-- **The bounds along a word of tokens.** -/
theorem fold_bounds (hT : PTBound T M₀ B) {β E : ℕ} (hβ : B + 4 ≤ β) :
    ∀ (cs : List (ExprToken × List ℕ)) (st : List PEntry), okS β (B + 8) st →
      (∀ tl ∈ cs, OkIP β tl ∧ tl.1.2.length ≤ E) →
      okS β (B + 8) (cs.foldl (printStep T) st) ∧
        lS (cs.foldl (printStep T) st) ≤ lS st + 2 * (2 * M₀ + 3) * cs.length ∧
        cS (cs.foldl (printStep T) st) ≤
          cS st + cs.length * (2 * lS st + 4 * (2 * M₀ + 3) * cs.length + E + 4 * (2 * M₀ + 3) + 60)
  | [], st, hs, _ => by simp [hs]
  | tl :: cs, st, hs, hcs => by
    obtain ⟨hi, hE⟩ := hcs tl (List.mem_cons_self ..)
    have hs' := printStep_ok hT hβ hs hi
    obtain ⟨c1, c2⟩ := printStep_count hT st tl
    obtain ⟨o, l, c⟩ := fold_bounds hT hβ cs (printStep T st tl) hs' (fun t ht => hcs t (List.mem_cons_of_mem _ ht))
    rw [List.foldl_cons]
    refine ⟨o, ?_, ?_⟩
    · simp only [List.length_cons]
      nlinarith
    · simp only [List.length_cons]
      generalize 2 * M₀ + 3 = M at *
      generalize cs.length = k at *
      generalize lS st = L at *
      generalize cS st = C at *
      generalize lS (printStep T st tl) = L' at *
      generalize cS (printStep T st tl) = C' at *
      nlinarith

/-- Every stack satisfies the bound at its own size. -/
theorem okS_size (st : List PEntry) (γ : ℕ) : okS (BitEncoding.size PSB st) γ st := by
  intro e he
  have he' := mem_size_le PE he
  rw [prodBitEncoding_size (listBitEncoding natBitEncoding) _ e, prodBitEncoding_size natBitEncoding _ e.2,
    prodBitEncoding_size DB _ e.2.2, prodBitEncoding_size OA OA e.2.2.2] at he'
  have hd := he'
  rw [prodBitEncoding_size natBitEncoding _ e.2.2.1] at hd
  have up : ∀ {a b : ℕ}, a < 2 ^ b → ∀ c, a < 2 ^ (b + c) := fun h c =>
    lt_of_lt_of_le h (pow_le_pow' (by omega))
  refine ⟨fun n hn => lt_pow_size (by have := mem_size_le natBitEncoding hn; omega), lt_pow_size (by omega),
    lt_pow_size (by omega), fun n hn => lt_pow_size (by have := mem_size_le natBitEncoding hn; omega), ?_, ?_⟩
  · intro A hA
    rw [hA, optionBitEncoding_size_some] at he'
    have hA' : BitEncoding.size AB A = 2 * BitEncoding.size NL A.1 + 1 + BitEncoding.size NL A.2 :=
      prodBitEncoding_size _ _ _
    exact ⟨fun n hn => up (lt_pow_size (by have := mem_size_le natBitEncoding hn; omega)) γ,
      fun n hn => up (lt_pow_size (by have := mem_size_le natBitEncoding hn; omega)) 1⟩
  · intro A hA
    rw [hA, optionBitEncoding_size_some] at he'
    have hA' : BitEncoding.size AB A = 2 * BitEncoding.size NL A.1 + 1 + BitEncoding.size NL A.2 :=
      prodBitEncoding_size _ _ _
    exact ⟨fun n hn => up (lt_pow_size (by have := mem_size_le natBitEncoding hn; omega)) γ,
      fun n hn => up (lt_pow_size (by have := mem_size_le natBitEncoding hn; omega)) 1⟩

/-- The input items are bounded by their encoded size. -/
theorem okIP_size {entries : List (ExprToken × List ℕ)} {it : ExprToken × List ℕ} (h : it ∈ entries) :
    OkIP ((listBitEncoding TLB).size entries) it ∧ it.1.2.length ≤ (listBitEncoding TLB).size entries := by
  have hs := mem_size_le TLB h
  rw [prodBitEncoding_size, prodBitEncoding_size] at hs
  have hl := len_le_size natBitEncoding it.1.2
  refine ⟨⟨lt_pow_size (by omega), fun n hn => lt_pow_size (by have := mem_size_le natBitEncoding hn; omega),
    ?_, fun n hn => lt_pow_size (by have := mem_size_le natBitEncoding hn; omega)⟩, by omega⟩
  calc it.1.2.length < 2 ^ it.1.2.length := Nat.lt_two_pow_self
    _ ≤ _ := pow_le_pow' (by omega)

/-- The count of a tree option is at most its size. -/
theorem cT_le (o : Option (List ℕ × List ℕ)) : cT o ≤ BitEncoding.size OA o := by
  cases o with
  | none => simp [cT, optionBitEncoding_size_none]
  | some A =>
    rw [optionBitEncoding_size_some, prodBitEncoding_size]
    have := len_le_size natBitEncoding A.1
    have := len_le_size natBitEncoding A.2
    simp only [cT]; omega

/-- The count of an entry is at most its size. -/
theorem cE_le (e : PEntry) : cE e ≤ BitEncoding.size PE e := by
  rw [prodBitEncoding_size (listBitEncoding natBitEncoding) _ e, prodBitEncoding_size natBitEncoding _ e.2,
    prodBitEncoding_size DB _ e.2.2, prodBitEncoding_size OA OA e.2.2.2, prodBitEncoding_size natBitEncoding _ e.2.2.1]
  have := len_le_size natBitEncoding e.1
  have := len_le_size natBitEncoding e.2.2.1.2
  have := cT_le e.2.2.2.1
  have := cT_le e.2.2.2.2
  simp only [cE]; omega

/-- The count of a stack is at most its size. -/
theorem cS_le (st : List PEntry) : cS st ≤ BitEncoding.size PSB st := by
  rw [list_size]
  have h2 : (st.map fun e => cE e + 1).sum ≤ (st.map fun e => BitEncoding.size PE e + 1).sum :=
    List.sum_le_sum fun e _ => by have := cE_le e; omega
  simp only [cS]
  omega

/-- The length measure of a stack is at most its count. -/
theorem lS_le_cS (st : List PEntry) : lS st ≤ cS st := by
  unfold lS cS
  have : (st.map lE).sum ≤ (st.map fun e => cE e + 1).sum := List.sum_le_sum fun e _ => by
    unfold lE cE lT cT
    split <;> split <;> omega
  omega

/-- **Every intermediate stack of the printing fold is polynomial in the input.** -/
theorem printStep_prefixBound (hT : PTBound T M₀ B) :
    SymPlGH.Complexity.TM2ThreadedListFold.IntermediateStateSizeBound PSB TLB
      (fun p => printStep T p.1 p.2)
      (monomialMajorant (128 * (8 * (2 * M₀ + 3) + 70) * (2 * B + 20)) 3) := by
  intro st entries consumed remaining hsplit
  change BitEncoding.size PSB (consumed.foldl (printStep T) st) ≤ _
  subst hsplit
  set Y := (SymPlGH.Complexity.TM2ThreadedListFold.inputEncoding PSB TLB).size (st, consumed ++ remaining)
  have hY : Y = 2 * BitEncoding.size PSB st + 1 + (listBitEncoding TLB).size (consumed ++ remaining) :=
    prodBitEncoding_size _ _ _
  set E := (listBitEncoding TLB).size (consumed ++ remaining)
  set β := max (BitEncoding.size PSB st) (max E (B + 4))
  have hβ : B + 4 ≤ β := by omega
  have hs : okS β (B + 8) st := fun e he => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := okS_size st (B + 8) e he
    have m : BitEncoding.size PSB st ≤ β := by omega
    refine ⟨okN_mono m a1, lt_of_lt_of_le a2 (pow_le_pow' m), lt_of_lt_of_le a3 (pow_le_pow' m), okN_mono m a4,
      fun A h => ?_, fun A h => ?_⟩
    · exact ⟨okN_mono (by omega) (a5 A h).1, okN_mono (by omega) (a5 A h).2⟩
    · exact ⟨okN_mono (by omega) (a6 A h).1, okN_mono (by omega) (a6 A h).2⟩
  have hcs : ∀ tl ∈ consumed, OkIP β tl ∧ tl.1.2.length ≤ E := by
    intro tl htl
    obtain ⟨⟨i1, i2, i3, i4⟩, i5⟩ := okIP_size (List.mem_append_left remaining htl)
    have m : E ≤ β := by omega
    exact ⟨⟨lt_of_lt_of_le i1 (pow_le_pow' m), okN_mono m i2, lt_of_lt_of_le i3 (pow_le_pow' m), okN_mono m i4⟩,
      i5⟩
  obtain ⟨hok, -, hc⟩ := fold_bounds hT hβ consumed st hs hcs
  have hsz := stackSize_le (by omega : 1 ≤ B + 8) _ hok
  have hcS := cS_le st
  have hlS := lS_le_cS st
  have ht : consumed.length ≤ E := by
    have := length_le_listBitEncodingSize TLB (consumed ++ remaining)
    rw [List.length_append] at this
    omega
  rw [monomialMajorant_eval]
  set x := Y + 1
  have hx1 : 1 ≤ x := by omega
  have hcSx : cS st ≤ x := by omega
  have hlSx : lS st ≤ x := by omega
  have htx : consumed.length ≤ x := by omega
  have hEx : E ≤ x := by omega
  have hBx : β + (B + 8) + 2 ≤ (2 * B + 20) * x := by
    have : β ≤ x + B + 4 := by omega
    have : 2 * B + 20 ≤ (2 * B + 20) * x := Nat.le_mul_of_pos_right _ hx1
    nlinarith
  generalize 2 * M₀ + 3 = M at *
  have hcf : cS (consumed.foldl (printStep T) st) ≤ (8 * M + 70) * x ^ 2 := by
    have h1 : consumed.length * (2 * lS st + 4 * M * consumed.length + E + 4 * M + 60) ≤
        x * (2 * x + 4 * M * x + x + 4 * M + 60) :=
      Nat.mul_le_mul htx (by have := Nat.mul_le_mul_left (4 * M) htx; omega)
    have h3 : x ≤ x ^ 2 := by nlinarith
    have h4 : M * x ≤ M * x ^ 2 := Nat.mul_le_mul_left M h3
    nlinarith
  calc BitEncoding.size PSB (consumed.foldl (printStep T) st)
      ≤ 128 * cS (consumed.foldl (printStep T) st) * (β + (B + 8) + 2) := hsz
    _ ≤ 128 * ((8 * M + 70) * x ^ 2) * ((2 * B + 20) * x) := by
        apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hcf) hBx
    _ = 128 * (8 * M + 70) * (2 * B + 20) * x ^ 3 := by ring

/-- **The printing fold as a program.** -/
def printFoldProgram (hT : PTBound T M₀ B) :
    Program (List PEntry × List (ExprToken × List ℕ)) (List PEntry)
      (SymPlGH.Complexity.TM2ThreadedListFold.inputEncoding PSB TLB) PSB :=
  threadedListFold PSB TLB (printStepProgram T) (128 * (8 * (2 * M₀ + 3) + 70) * (2 * B + 20)) 3 (by
    have h : (printStepProgram T).run = fun p => printStep T p.1 p.2 := funext fun p => by
      rcases p with ⟨st, tok, labs⟩
      exact printStepProgram_run T st tok labs
    rw [h]
    exact printStep_prefixBound hT)

/-- Running the print fold program folds the print step. -/
theorem printFoldProgram_run (hT : PTBound T M₀ B) (st : List PEntry) (items : List (ExprToken × List ℕ)) :
    (printFoldProgram hT).run (st, items) = items.foldl (printStep T) st := by
  unfold printFoldProgram
  rw [threadedListFold_run]
  induction items generalizing st with
  | nil => rfl
  | cons it items ih =>
    rw [List.foldl_cons, ← ih]
    rcases it with ⟨tok, labs⟩
    change SymPlGH.Complexity.TM2ThreadedListFold.foldWords _ ((printStepProgram T).run (st, (tok, labs)), items) = _
    rw [printStepProgram_run]

end TreePrint

end SymPlGH.Evaluation.Odd.Record
