module

public import SymPlGH.Paper.Section14PlusDiscFamilyCupMove
public import SymPlGH.Paper.Section14PlusDiscFamilyWordCash

/-! Bounds for all intermediate states of a cup insertion. The output
only grows, the unread suffix only shrinks, and a cut can acquire at
most one carry bit per tick above the largest doubled width. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CoreProg (wordLens)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (X : List SItem)

private theorem tick_word_size (l : List (List SItem)) (i : ℕ) :
    swBits.size (l.getD i []) ≤ (listBitEncoding swBits).size l := by
  induction l generalizing i with
  | nil => simp [swBits, listEncodingTokenCount]
  | cons w l ih =>
    rw [listBitEncoding_size_cons']
    cases i with
    | zero => simp only [List.getD_cons_zero]; omega
    | succ i =>
      rw [List.getD_cons_succ]
      have := ih i
      omega

private theorem tick_drop_size (r : List (DTok P)) (i : ℕ) :
    (dtoksBits P).size (r.drop i) ≤ (dtoksBits P).size r := by
  induction r generalizing i with
  | nil => simp
  | cons t r ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.drop_succ_cons]
      apply (ih i).trans
      unfold dtoksBits
      rw [listBitEncoding_size_cons']
      omega

private theorem tick_edit (n : ℕ) (t : DTok P) (r : List (DTok P)) :
    (dtoksBits P).size (cupEdit Cat ws X n t r).2.1 ≤ (dtoksBits P).size (t :: r) ∧
    (cupEdit Cat ws X n t r).2.2 ≤ n + 2 * sWLen Cat ws (t.2.1.getD 2 []) := by
  have hr : (dtoksBits P).size r ≤ (dtoksBits P).size (t :: r) := by
    unfold dtoksBits
    rw [listBitEncoding_size_cons']
    omega
  have he : (dtoksBits P).size [] ≤ (dtoksBits P).size (t :: r) := by
    simpa using (listBitEncoding_size_append_le (dtokBits P) [] (t :: r))
  have ht : (dtoksBits P).size (takeDTrees r).2 ≤ (dtoksBits P).size (t :: r) :=
    (tick_drop_size r (r.foldl dTreeStep (1, 0)).2).trans hr
  unfold cupEdit
  split
  · split
    · exact ⟨he, Nat.zero_le _⟩
    · simp only [cupInterior]
      split
      · refine ⟨ht, ?_⟩
        simp only
        split <;> omega
      split
      · exact ⟨he, Nat.zero_le _⟩
      split
      · refine ⟨hr, ?_⟩
        simp only
        split <;> omega
      exact ⟨hr, Nat.le_add_right _ _⟩
  · simp only [cupBodyEdit]
    split
    · exact ⟨he, Nat.zero_le _⟩
    split
    · split
      · exact ⟨hr, Nat.le_add_right _ _⟩
      · exact ⟨ht, (Nat.sub_le _ _).trans (Nat.le_add_right _ _)⟩
    split
    · exact ⟨he, Nat.zero_le _⟩
    · exact ⟨hr, (Nat.sub_le _ _).trans (Nat.le_add_right _ _)⟩

private theorem tick_control (s : CupScan P) (B : ℕ)
    (hl : LNB.size (wordLens (Cat.plusProgram ws)) ≤ B)
    (hr : (dtoksBits P).size s.2.1 ≤ B) :
    (dtoksBits P).size (cupTick Cat ws X s).2.1 ≤ B ∧
    NB.size (cupTick Cat ws X s).2.2 ≤ max (NB.size s.2.2) (2 * B + 1) + 1 := by
  rcases s with ⟨ps, r, n⟩
  cases r with
  | nil =>
    simp only [cupTick]
    exact ⟨hr, (le_max_left _ _).trans (Nat.le_succ _)⟩
  | cons t r =>
    obtain ⟨hr', hn⟩ := tick_edit Cat ws X n t r
    simp only [cupTick]
    refine ⟨hr'.trans hr, ?_⟩
    have hw : swBits.size (t.2.1.getD 2 []) ≤ B := by
      have h := tick_word_size t.2.1 2
      simp only [dtoksBits, listBitEncoding_size_cons', dtokBits, prodBitEncoding_size] at hr
      omega
    have hd : NB.size (2 * sWLen Cat ws (t.2.1.getD 2 [])) ≤ 2 * B + 1 := by
      rw [two_mul]
      apply (cup_nb_add_max _ _).trans
      have := sWLen_cash_le Cat ws (t.2.1.getD 2 [])
      omega
    exact (cup_nb_le hn).trans ((cup_nb_add_max _ _).trans
      (Nat.add_le_add_right (max_le_max le_rfl hd) _))

private theorem tick_prefix_output (s : CupScan P) (k m : ℕ) (hk : k ≤ m) :
    (dtoksBits P).size ((cupTick Cat ws X)^[k] s).1 ≤
      (dtoksBits P).size ((cupTick Cat ws X)^[m] s).1 := by
  induction m, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    apply ih.trans
    rw [Function.iterate_succ_apply']
    generalize (cupTick Cat ws X)^[m] s = y
    unfold cupTick
    split
    · exact le_rfl
    · exact listBitEncoding_size_append_le _ _ _

private theorem tick_prefix_rest (s : CupScan P) (k B : ℕ)
    (hl : LNB.size (wordLens (Cat.plusProgram ws)) ≤ B) (hi : (cupScanB P).size s ≤ B) :
    (dtoksBits P).size ((cupTick Cat ws X)^[k] s).2.1 ≤ B ∧
    NB.size ((cupTick Cat ws X)^[k] s).2.2 ≤ 2 * B + 1 + k := by
  induction k with
  | zero =>
    simp only [cupScanB, prodBitEncoding_size] at hi
    simp only [Function.iterate_zero_apply]
    omega
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := tick_control Cat ws X _ B hl ih.1
    omega

/-- The final output bound controls every prefix, for arbitrary input tokens. -/
theorem cupTick_prefix (s : CupScan P) (k m : ℕ) (hk : k ≤ m) (B : ℕ) (hB : 2 ≤ B)
    (hl : LNB.size (wordLens (Cat.plusProgram ws)) ≤ B)
    (hi : (cupScanB P).size s ≤ B)
    (hm : (dtoksBits P).size ((cupTick Cat ws X)^[m] s).1 ≤ 100000000 * (B + 1)^4)
    (hf : m ≤ B) :
    (cupScanB P).size ((cupTick Cat ws X)^[k] s) ≤ 1000000000 * (B + 1)^4 := by
  have hout := (tick_prefix_output Cat ws X s k m hk).trans hm
  obtain ⟨hr, hn⟩ := tick_prefix_rest Cat ws X s k B hl hi
  have hlen : 1 ≤ B := le_trans (by decide : 1 ≤ 2) hB
  have hpow := Nat.le_self_pow (n := 4) (by decide) (B + 1)
  simp only [cupScanB, prodBitEncoding_size]
  omega


end SymPlGH.Paper.Section14Record
