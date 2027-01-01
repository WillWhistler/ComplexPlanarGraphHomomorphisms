module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenMultLines
public import SymPlGH.Evaluation.Odd.Record.ReadCupRows

/-!
# Numbered parts, strings and duals at Morita lines (Lemmas 14.32, 14.33, 14.38(c))

For Morita lines `M` of a record datum, `M.mult a i b c` is the multiplicity of the selected letter
`Θ_i F(Y_a)`, the numbered part of the letter `a` at the number `i`, between the simple blocks `b` (on its
left) and `c` (on its right).

* `line_matching` (**Lemma 14.32**): a line letter whose numbered part at `i` meets every block on both
  sides matches the blocks bijectively: there is a bijection `e` with `mult a i b c = [b = e c]`;
* `dual_mult`, `lines_dual_matching` (**Lemma 14.33, the duals**): with the transposed lines of the duals, the
  dual letter at the same number has the transposed multiplicities, hence the inverse bijection;
* `card_MIdx` (**Lemma 14.33, strings**): a string of numbered parts with matchings is single, with the
  composite matching;
* `wordPerm_reverse`, `card_MIdx_dual` (**Lemma 14.38(c)**): the string of the duals of the letters in the
  reverse order, each with the number of its letter, has the inverse bijection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsRouteNumbered

open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (M : MoritaLines R laws)

/-- **Lemma 14.32 at Morita lines**: if the numbered part of the line letter `a` at the number `i` meets
every block on its right and every block on its left, it matches the simple blocks on its left
bijectively with those on its right, each pair with multiplicity one: `mult a i b c = [b = e c]`. -/
theorem line_matching (a : Fin R.letters) (hl : M.isLine a) (i : Fin (R.readerCount a))
    (col : ∀ c, ∃ b, 0 < M.mult a i b c) (row : ∀ b, ∃ c, 0 < M.mult a i b c) :
    ∃ e : Equiv.Perm (Fin M.blocks), ∀ b c, M.mult a i b c = if b = e c then 1 else 0 := by
  choose f hf using col
  have surj : Function.Surjective f := by
    intro b
    obtain ⟨c, hc⟩ := row b
    exact ⟨c, M.line_partial a hl i _ _ c (hf c) hc⟩
  have bij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr surj, surj⟩
  refine ⟨Equiv.ofBijective f bij, fun b c => ?_⟩
  simp only [Equiv.ofBijective_apply]
  split_ifs with h
  · subst h
    have h1 := M.line_rankOne a hl i (f c) c
    have h0 := hf c
    omega
  · by_contra hne
    exact h (M.line_partial a hl i _ _ c (Nat.pos_of_ne_zero hne) (hf c))

/-- **The dual letter has the transposed multiplicities** (Lemma 14.33): with the transposed lines of the
duals, the dual letter at the same number has the multiplicity of the letter at the transposed pair. -/
theorem dual_mult (hDL : M.DualLines) (a : Fin R.letters) (i : Fin (R.readerCount a))
    (i' : Fin (R.readerCount (R.dual a))) (hii : i.val = i'.val) (hl : M.isLine a) (hld : M.isLine (R.dual a))
    (b c : Fin M.blocks) : M.mult (R.dual a) i' c b = M.mult a i b c := by
  have iff := hDL a i i' hii hl hld b c
  have h1 := M.line_rankOne a hl i b c
  have h2 := M.line_rankOne (R.dual a) hld i' c b
  omega

/-- **The dual of a numbered part has the inverse matching** (Lemma 14.33). -/
theorem lines_dual_matching (hDL : M.DualLines) (a : Fin R.letters) (i : Fin (R.readerCount a))
    (i' : Fin (R.readerCount (R.dual a))) (hii : i.val = i'.val) (hl : M.isLine a) (hld : M.isLine (R.dual a))
    (e : Equiv.Perm (Fin M.blocks)) (he : ∀ b c, M.mult a i b c = if b = e c then 1 else 0) :
    ∀ b c, M.mult (R.dual a) i' b c = if b = e⁻¹ c then 1 else 0 := by
  intro b c
  rw [dual_mult M hDL a i i' hii hl hld c b, he]
  simp only [Equiv.Perm.inv_def, Equiv.eq_symm_apply, eq_comm]

/-! ### Strings -/

/-- The composite of the matchings of the letters of a word, the first letter outermost. -/
def wordPerm (E : (Σ a : Fin R.letters, Fin (R.readerCount a)) → Equiv.Perm (Fin M.blocks)) :
    SelWord R → Equiv.Perm (Fin M.blocks)
  | [] => 1
  | s :: rest => E s * wordPerm E rest

/-- **Lemma 14.33, strings, at Morita lines**: if every letter of a word has the matching `E s`, the
string is single with the composite matching: it has, between `b` and `c`, the multiplicity one if
`b` is the image of `c` under the composite, and zero otherwise. -/
theorem card_MIdx (E : (Σ a : Fin R.letters, Fin (R.readerCount a)) → Equiv.Perm (Fin M.blocks)) :
    ∀ (sw : SelWord R), (∀ s ∈ sw, ∀ b c, M.mult s.1 s.2 b c = if b = E s c then 1 else 0) →
      ∀ b c, Fintype.card (M.MIdx sw b c) = if b = wordPerm M E sw c then 1 else 0
  | [], _, b, c => by
      unfold MoritaLines.MIdx
      by_cases h : b = c
      · subst h; simp [wordPerm]
      · simp [wordPerm, h]
  | s :: rest, hw, b, c => by
      have ih := card_MIdx E rest (fun s' hs' => hw s' (List.mem_cons_of_mem _ hs'))
      have hs := hw s (List.mem_cons_self)
      obtain ⟨a, i⟩ := s
      change Fintype.card (Σ c' : Fin M.blocks, Fin (M.mult a i b c') × M.MIdx rest c' c) = _
      rw [Fintype.card_sigma]
      change _ = if b = E ⟨a, i⟩ (wordPerm M E rest c) then 1 else 0
      simp only [Fintype.card_prod, Fintype.card_fin, hs, ih]
      rw [Finset.sum_eq_single ((E ⟨a, i⟩)⁻¹ b)]
      · simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, ite_true, one_mul]
        by_cases h : (E ⟨a, i⟩).symm b = wordPerm M E rest c
        · rw [if_pos h, if_pos (by rw [← h, Equiv.apply_symm_apply])]
        · rw [if_neg h, if_neg (fun h' => h (by rw [h', Equiv.symm_apply_apply]))]
      · intro c' _ hc'
        rw [if_neg (fun h => hc' (by rw [h, Equiv.Perm.inv_def, Equiv.symm_apply_apply])), zero_mul]
      · simp

/-- **The composite of the reversed duals is the inverse composite.** -/
theorem wordPerm_reverse (E : (Σ a : Fin R.letters, Fin (R.readerCount a)) → Equiv.Perm (Fin M.blocks))
    (d : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ a : Fin R.letters, Fin (R.readerCount a))) :
    ∀ sw : SelWord R, (∀ s ∈ sw, E (d s) = (E s)⁻¹) →
      wordPerm M E (sw.reverse.map d) = (wordPerm M E sw)⁻¹
  | [], _ => by simp [wordPerm]
  | s :: rest, h => by
      have ih := wordPerm_reverse E d rest (fun s' hs' => h s' (List.mem_cons_of_mem _ hs'))
      have append : ∀ (u v : SelWord R), wordPerm M E (u ++ v) = wordPerm M E u * wordPerm M E v := by
        intro u v
        induction u with
        | nil => simp [wordPerm]
        | cons x u ihu => simp only [List.cons_append, wordPerm, ihu, mul_assoc]
      rw [List.reverse_cons, List.map_append, append, ih]
      simp only [List.map_cons, List.map_nil, wordPerm, mul_one, h s List.mem_cons_self, wordPerm, mul_inv_rev]

/-- **Lemma 14.38(c) at Morita lines**: the string of the duals of the letters of a word in the reverse
order, each with the number of its letter, has the inverse of the composite matching. -/
theorem card_MIdx_dual (E : (Σ a : Fin R.letters, Fin (R.readerCount a)) → Equiv.Perm (Fin M.blocks))
    (d : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ a : Fin R.letters, Fin (R.readerCount a)))
    (sw : SelWord R) (hw : ∀ s ∈ sw, ∀ b c, M.mult s.1 s.2 b c = if b = E s c then 1 else 0)
    (hd : ∀ s ∈ sw, ∀ b c, M.mult (d s).1 (d s).2 b c = if b = E (d s) c then 1 else 0)
    (hinv : ∀ s ∈ sw, E (d s) = (E s)⁻¹) (b c : Fin M.blocks) :
    Fintype.card (M.MIdx (sw.reverse.map d) b c) = if b = (wordPerm M E sw)⁻¹ c then 1 else 0 := by
  rw [card_MIdx M E (sw.reverse.map d) (fun s hs => by
    obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
    exact hd s' (List.mem_reverse.mp hs')), wordPerm_reverse M E d sw hinv]

end SymPlGH.Paper.StepsRouteNumbered
