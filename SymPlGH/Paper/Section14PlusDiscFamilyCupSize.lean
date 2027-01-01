module

public import SymPlGH.Paper.Section14PlusDiscFamilyInsertPay
public import SymPlGH.Paper.Section14PlusDiscFamilyFrontPeak
public import SymPlGH.Paper.Section14PlusDiscFamilyWordCash

/-! The bit size of all tokens after inserting symbolic cups, including their front lengths. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CoreProg (wordLens)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData}

/-- The length is the last field. Its bits contribute once to the token size. -/
theorem cup_dtok_size (t : DTok P) :
    (dtokBits P).size t = (dtokBits P).size (zeroLen t) + NB.size t.2.2.2.2 := by
  have h0 : NB.size 0 = 0 := rfl
  simp only [dtokBits, zeroLen, prodBitEncoding_size, h0]
  omega

/-- Both maxima are bounded in bits by the input representation. -/
theorem cup_peaks_le_size (ts : List (DTok P)) :
    peakTokens ts ≤ (dtoksBits P).size ts ∧ NB.size (frontPeak ts) ≤ (dtoksBits P).size ts := by
  induction ts with
  | nil =>
    have h0 : NB.size 0 = 0 := rfl
    simp only [frontPeak_nil, peakTokens_nil, h0, Nat.zero_le, and_self]
  | cons t ts ih =>
    have ht := cup_dtok_size t
    simp only [peakTokens_cons, frontPeak_cons, dtoksBits, listBitEncoding_size_cons'] at ih ⊢
    rcases le_total t.2.2.2.2 (frontPeak ts) with h | h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h]
      omega

/-- Combine the count and the two maxima into a bound for the whole list. -/
theorem cup_dtoks_size_le (ts : List (DTok P)) (M N : ℕ) (hp : peakTokens ts ≤ M)
    (hf : NB.size (frontPeak ts) ≤ N) :
    (dtoksBits P).size ts ≤ 2 + ts.length * (2 * (M + N + 1)) := by
  induction ts with
  | nil => simp only [dtoksBits, lsize_nil, List.length_nil, Nat.zero_mul, Nat.add_zero, le_refl]
  | cons t ts ih =>
    rw [peakTokens_cons, max_le_iff] at hp
    rw [frontPeak_cons] at hf
    have h₁ : NB.size t.2.2.2.2 ≤ N := (cup_nb_le (le_max_left _ _)).trans hf
    have h₂ : NB.size (frontPeak ts) ≤ N := (cup_nb_le (le_max_right _ _)).trans hf
    specialize ih hp.2 h₂
    have ht := cup_dtok_size t
    rw [List.length_cons, Nat.succ_mul]
    simp only [dtoksBits, listBitEncoding_size_cons'] at ih ⊢
    omega

variable (Cat : PlusCatalogue P) (ws : WordProgram)

theorem cup_insertAllowance_le (B : ℕ) (hw : programBits.size (Cat.plusProgram ws) ≤ B) :
    insertAllowance Cat ws B ≤ 128 * (B * (8 * B + 24) + 2 + B + 100) := by
  have hlen : (Cat.plusProgram ws).length ≤ B :=
    (length_le_listBitEncodingSize wordNodeBits _).trans hw
  have h := Nat.mul_le_mul hlen
    (show 8 * programBits.size (Cat.plusProgram ws) + 24 ≤ 8 * B + 24 by omega)
  unfold insertAllowance splitAllowance
  omega

private theorem cup_quartic (B : ℕ) :
    2 + (B + 5 * B) * (2 * ((B + B * (128 * (B * (8 * B + 24) + 2 + B + 100))) +
      (2 * B + 2) + 1)) ≤ 50000 * (B + 1)^4 := by
  ring_nf
  omega

/-- A list of cuts contributes linearly to the number of tokens and cubically to
their maximum payload. The binary length fields are bounded separately. -/
theorem sInsertCups_size_tight (d : SDisc P) (n : ℕ) (Xs : List (List SItem)) (B : ℕ)
    (hW : programBits.size (Cat.plusProgram ws) ≤ B)
    (hl : LNB.size (wordLens (Cat.plusProgram ws)) ≤ B)
    (hd : (dtoksBits P).size (Disc.stoks Cat ws d) ≤ B)
    (hx : (listBitEncoding swBits).size Xs ≤ B) :
    (dtoksBits P).size (Disc.stoks Cat ws (sInsertCups Cat ws d n Xs)) ≤ 50000 * (B + 1)^4 := by
  have hcount : Xs.length ≤ B := (length_le_listBitEncodingSize swBits Xs).trans hx
  have hsize : ∀ X ∈ Xs, swBits.size X ≤ B :=
    fun _ h => (elementSize_le_listBitEncodingSize swBits h).trans hx
  obtain ⟨hp, hf⟩ := cup_peaks_le_size (Disc.stoks Cat ws d)
  have hpay := (sInsertCups_peak Cat ws d n Xs B hsize).trans
    (Nat.add_le_add (hp.trans hd) (Nat.mul_le_mul hcount (cup_insertAllowance_le Cat ws B hW)))
  have hfront : NB.size (frontPeak (Disc.stoks Cat ws (sInsertCups Cat ws d n Xs))) ≤ 2 * B + 2 := by
    apply (cup_nb_le (sInsertCups_frontPeak Cat ws d n Xs)).trans
    rw [two_mul]
    apply (cup_nb_add_max _ _).trans
    have hsum := sum_sWLen_cash_le Cat ws Xs
    have hdouble := cup_nb_add_max (Xs.map (sWLen Cat ws)).sum (Xs.map (sWLen Cat ws)).sum
    omega
  have ht := (sInsertCups_count Cat ws d n Xs).trans
    (Nat.add_le_add ((length_le_listBitEncodingSize (dtokBits P) _).trans hd)
      (Nat.mul_le_mul_left 5 hcount))
  exact (cup_dtoks_size_le _ _ _ hpay hfront).trans
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _).trans (cup_quartic B))

/-- A common quartic budget for nested cups. -/
theorem sInsertCups_size (d : SDisc P) (n : ℕ) (Xs : List (List SItem)) (B : ℕ)
    (hW : programBits.size (Cat.plusProgram ws) ≤ B)
    (hl : LNB.size (wordLens (Cat.plusProgram ws)) ≤ B)
    (hd : (dtoksBits P).size (Disc.stoks Cat ws d) ≤ B)
    (hx : (listBitEncoding swBits).size Xs ≤ B) :
    (dtoksBits P).size (Disc.stoks Cat ws (sInsertCups Cat ws d n Xs)) ≤ 1000000 * (B + 1)^4 :=
  (sInsertCups_size_tight Cat ws d n Xs B hW hl hd hx).trans (Nat.mul_le_mul_right _ (by decide))

/-- For a single cup the bounds on the input refer to the string itself. -/
theorem sInsertCup_size (d : SDisc P) (n : ℕ) (X : List SItem) (B : ℕ)
    (hW : programBits.size (Cat.plusProgram ws) ≤ B)
    (hl : LNB.size (wordLens (Cat.plusProgram ws)) ≤ B)
    (hd : (dtoksBits P).size (Disc.stoks Cat ws d) ≤ B)
    (hx : swBits.size X ≤ B) :
    (dtoksBits P).size (Disc.stoks Cat ws (sInsertCup Cat ws d n X)) ≤ 100000000 * (B + 1)^4 := by
  have hs : (listBitEncoding swBits).size [X] ≤ 2 * B + 4 := by
    rw [lsize_singleton]
    omega
  have h := sInsertCups_size_tight Cat ws d n [X] (2 * B + 4)
    (by omega) (by omega) (by omega) hs
  rw [sInsertCups, sInsertCups] at h
  apply h.trans
  ring_nf
  omega

end SymPlGH.Paper.Section14Record
