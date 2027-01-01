module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleComp

/-!
# The leaves that carry runs through are tangles (Lemma 14.40, Lemma 14.22)

An identity pairs each place of its source with the same place of its target (`tangle_identity`); a cup pairs the
place `k` of its target with the place `2L - 1 - k` (`tangle_cup`); a cap does so on its source (`tangle_cap`); and a
crossing of a colour letter, whose continuation is a permutation of the places, pairs each place of its target with
the place of its source that it continues (`tangle_table`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Leaves

variable {n : ℕ} {S : CouponSignature n} {ws : WordProgram}

theorem lettersAt_fst_getD (o m k : ℕ) (b : Bool) (hk : k < m) :
    ((lettersAt o m b).map Prod.fst).getD k (0, 0) = (o, k) := by
  simp [lettersAt, List.getD_eq_getElem?_getD, hk]

theorem lettersAt_rev_fst_getD (o m k : ℕ) (b : Bool) (hk : k < m) :
    (((lettersAt o m b).reverse).map Prod.fst).getD k (0, 0) = (o, m - 1 - k) := by
  simp [lettersAt, List.getD_eq_getElem?_getD, hk]

theorem mem_lettersAt_fst {o m : ℕ} {b : Bool} {x : ℕ × ℕ} :
    x ∈ (lettersAt o m b).map Prod.fst ↔ x.1 = o ∧ x.2 < m := by
  simp only [lettersAt, List.map_map, List.mem_map, List.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨rfl, hi⟩
  · rintro ⟨h1, h2⟩; exact ⟨x.2, h2, by rw [← h1]⟩

theorem letterAt_leaf_iff {c : CExpr S} {o : ℕ} {x : ℕ × ℕ}
    (hc : ∀ f g, c ≠ .comp f g) (hc' : ∀ f g, c ≠ .tensor f g) :
    LetterAt ws c o x ↔ x.1 = o ∧ (x ∈ (runSrc ws c o).map Prod.fst ∨ x ∈ (runTgt ws c o).map Prod.fst) := by
  have hl : leavesFrom c o = [(o, c)] := by
    cases c with
    | comp f g => exact absurd rfl (hc f g)
    | tensor f g => exact absurd rfl (hc' f g)
    | _ => rfl
  simp only [LetterAt, hl, List.mem_singleton]
  constructor
  · rintro ⟨e, rfl, h1, h2⟩; exact ⟨h1.symm, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, rfl, h1.symm, h2⟩

/-! ## Identities -/

/-- The pairing of an identity: the place `k` of its source with the place `k` of its target. -/
def idTPi : TPt → TPt
  | .s k => .t k
  | .t k => .s k
  | .e x => .e x

theorem tangle_identity (w : ℕ × Bool) (o : ℕ) : Tangle ws (CExpr.identity (S := S) w) o idTPi := by
  set L := (portWordAt ws w).length
  have hsrc : runSrc ws (CExpr.identity (S := S) w) o = lettersAt o L false := rfl
  have htgt : runTgt ws (CExpr.identity (S := S) w) o = lettersAt o L false := rfl
  have hends : endsAt (CExpr.identity (S := S) w) o = [] := rfl
  have hlen : (lettersAt o L false).length = L := by simp [lettersAt]
  have hls : ∀ k, k < L → (TPt.s k).letter ws (CExpr.identity (S := S) w) o = (o, k) := fun k hk => by
    simp only [TPt.letter, srcLs, hsrc]; exact lettersAt_fst_getD o L k false hk
  have hlt : ∀ k, k < L → (TPt.t k).letter ws (CExpr.identity (S := S) w) o = (o, k) := fun k hk => by
    simp only [TPt.letter, tgtL, htgt]; exact lettersAt_fst_getD o L k false hk
  have hv : ∀ b : TPt, b.Valid ws (CExpr.identity (S := S) w) o → (∃ k, k < L ∧ (b = .s k ∨ b = .t k)) := by
    intro b hb
    cases b with
    | e x => simp [TPt.Valid, hends] at hb
    | s k => exact ⟨k, by simpa [TPt.Valid, hsrc, hlen] using hb, Or.inl rfl⟩
    | t k => exact ⟨k, by simpa [TPt.Valid, htgt, hlen] using hb, Or.inr rfl⟩
  have hnj : ∀ x y, ¬ JoinsAt ws (CExpr.identity (S := S) w) o x y := fun x y ⟨_, h⟩ => h
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨k, hk, rfl | rfl⟩ := hv b hb
    · show k < _; rw [htgt, hlen]; exact hk
    · show k < _; rw [hsrc, hlen]; exact hk
  · obtain ⟨k, hk, rfl | rfl⟩ := hv b hb <;> rfl
  · obtain ⟨k, hk, rfl | rfl⟩ := hv b hb <;> simp [idTPi]
  · obtain ⟨k, hk, rfl | rfl⟩ := hv b hb
    · rw [show idTPi (.s k) = .t k from rfl, hls k hk, hlt k hk]; exact Relation.EqvGen.refl _
    · rw [show idTPi (.t k) = .s k from rfl, hls k hk, hlt k hk]; exact Relation.EqvGen.refl _
  · obtain ⟨h1, h2⟩ := (letterAt_leaf_iff (fun _ _ h => by cases h) (fun _ _ h => by cases h)).mp hx
    have hx2 : x.2 < L := by
      rw [hsrc, htgt] at h2
      rcases h2 with h2 | h2 <;> exact (mem_lettersAt_fst.mp h2).2
    refine ⟨.s x.2, show x.2 < _ by rw [hsrc, hlen]; exact hx2, ?_⟩
    rw [hls _ hx2, ← h1]; exact Relation.EqvGen.refl _
  · refine ⟨fun x => tanglePair idTPi (.s x.2), fun x y h => absurd h (hnj x y), fun b hb => ?_⟩
    obtain ⟨k, hk, rfl | rfl⟩ := hv b hb
    · rw [hls k hk]
    · rw [hlt k hk]
      funext B; simp only [tanglePair, idTPi, eq_iff_iff]; tauto

/-! ## Cups and caps -/

/-- The pairing of a cup of `L` letters: the place `k` of its target with the place `2L - 1 - k`. -/
def cupTPi (L : ℕ) : TPt → TPt
  | .t k => .t (2 * L - 1 - k)
  | b => b

/-- The pairing of a cap of `L` letters: the place `k` of its source with the place `2L - 1 - k`. -/
def capTPi (L : ℕ) : TPt → TPt
  | .s k => .s (2 * L - 1 - k)
  | b => b

theorem tangle_cup (w : ℕ × Bool) (o : ℕ) :
    Tangle ws (CExpr.cup (S := S) w) o (cupTPi (portWordAt ws w).length) := by
  set L := (portWordAt ws w).length
  have hsrc : runSrc ws (CExpr.cup (S := S) w) o = [] := rfl
  have htgt : runTgt ws (CExpr.cup (S := S) w) o = lettersAt o L false ++ (lettersAt o L true).reverse := rfl
  have hends : endsAt (CExpr.cup (S := S) w) o = [] := rfl
  have hlen : (runTgt ws (CExpr.cup (S := S) w) o).length = 2 * L := by rw [htgt]; simp [lettersAt]; omega
  have hlt : ∀ k, k < 2 * L → (TPt.t k).letter ws (CExpr.cup (S := S) w) o =
      if k < L then (o, k) else (o, 2 * L - 1 - k) := fun k hk => by
    simp only [TPt.letter, tgtL, htgt, List.map_append]
    split
    · next h =>
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [lettersAt]; exact h),
        ← List.getD_eq_getElem?_getD]
      exact lettersAt_fst_getD o L k false h
    · next h =>
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [lettersAt]; omega),
        ← List.getD_eq_getElem?_getD]
      simp only [List.length_map, show (lettersAt o L false).length = L by simp [lettersAt]]
      rw [lettersAt_rev_fst_getD o L (k - L) true (by omega)]
      congr 1; omega
  have hv : ∀ b : TPt, b.Valid ws (CExpr.cup (S := S) w) o → ∃ k, k < 2 * L ∧ b = .t k := by
    intro b hb
    cases b with
    | e x => simp [TPt.Valid, hends] at hb
    | s k => simp [TPt.Valid, hsrc] at hb
    | t k => exact ⟨k, by rw [← hlen]; exact hb, rfl⟩
  have hnj : ∀ x y, ¬ JoinsAt ws (CExpr.cup (S := S) w) o x y := fun x y ⟨_, h⟩ => h
  have hrep : ∀ k, k < 2 * L → (TPt.t k).letter ws (CExpr.cup (S := S) w) o =
      (TPt.t (2 * L - 1 - k)).letter ws (CExpr.cup (S := S) w) o := by
    intro k hk
    rw [hlt k hk, hlt _ (by omega)]
    split <;> split <;> (try simp) <;> omega
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := hv b hb
    show 2 * L - 1 - k < _; rw [hlen]; omega
  · obtain ⟨k, hk, rfl⟩ := hv b hb
    simp only [cupTPi]; congr 1; omega
  · obtain ⟨k, hk, rfl⟩ := hv b hb
    simp only [cupTPi, ne_eq, TPt.t.injEq]; omega
  · obtain ⟨k, hk, rfl⟩ := hv b hb
    rw [show cupTPi L (.t k) = .t (2 * L - 1 - k) from rfl, ← hrep k hk]; exact Relation.EqvGen.refl _
  · obtain ⟨h1, h2⟩ := (letterAt_leaf_iff (fun _ _ h => by cases h) (fun _ _ h => by cases h)).mp hx
    rw [hsrc, htgt] at h2
    have hx2 : x.2 < L := by
      simp only [List.map_nil, List.not_mem_nil, false_or, List.map_append, List.mem_append,
        List.map_reverse, List.mem_reverse] at h2
      rcases h2 with h2 | h2 <;> exact (mem_lettersAt_fst.mp h2).2
    refine ⟨.t x.2, show x.2 < _ by rw [hlen]; omega, ?_⟩
    rw [hlt _ (by omega), if_pos hx2, ← h1]; exact Relation.EqvGen.refl _
  · refine ⟨fun x => tanglePair (cupTPi L) (.t x.2), fun x y h => absurd h (hnj x y), fun b hb => ?_⟩
    obtain ⟨k, hk, rfl⟩ := hv b hb
    rw [hlt k hk]
    split
    · rfl
    · funext B
      simp only [tanglePair, cupTPi, eq_iff_iff]
      rw [show 2 * L - 1 - (2 * L - 1 - k) = k by omega]
      tauto

theorem tangle_cap (w : ℕ × Bool) (o : ℕ) :
    Tangle ws (CExpr.cap (S := S) w) o (capTPi (portWordAt ws w).length) := by
  set L := (portWordAt ws w).length
  have hsrc : runSrc ws (CExpr.cap (S := S) w) o = (lettersAt o L true).reverse ++ lettersAt o L false := rfl
  have htgt : runTgt ws (CExpr.cap (S := S) w) o = [] := rfl
  have hends : endsAt (CExpr.cap (S := S) w) o = [] := rfl
  have hlen : (runSrc ws (CExpr.cap (S := S) w) o).length = 2 * L := by rw [hsrc]; simp [lettersAt]; omega
  have hls : ∀ k, k < 2 * L → (TPt.s k).letter ws (CExpr.cap (S := S) w) o =
      if k < L then (o, L - 1 - k) else (o, k - L) := fun k hk => by
    simp only [TPt.letter, srcLs, hsrc, List.map_append]
    split
    · next h =>
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [lettersAt]; exact h),
        ← List.getD_eq_getElem?_getD]
      exact lettersAt_rev_fst_getD o L k true h
    · next h =>
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [lettersAt]; omega),
        ← List.getD_eq_getElem?_getD]
      simp only [List.length_map, List.length_reverse, show (lettersAt o L true).length = L by simp [lettersAt]]
      exact lettersAt_fst_getD o L (k - L) false (by omega)
  have hv : ∀ b : TPt, b.Valid ws (CExpr.cap (S := S) w) o → ∃ k, k < 2 * L ∧ b = .s k := by
    intro b hb
    cases b with
    | e x => simp [TPt.Valid, hends] at hb
    | s k => exact ⟨k, by rw [← hlen]; exact hb, rfl⟩
    | t k => simp [TPt.Valid, htgt] at hb
  have hnj : ∀ x y, ¬ JoinsAt ws (CExpr.cap (S := S) w) o x y := fun x y ⟨_, h⟩ => h
  have hrep : ∀ k, k < 2 * L → (TPt.s k).letter ws (CExpr.cap (S := S) w) o =
      (TPt.s (2 * L - 1 - k)).letter ws (CExpr.cap (S := S) w) o := by
    intro k hk
    rw [hls k hk, hls _ (by omega)]
    split <;> split <;> (try simp) <;> omega
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := hv b hb
    show 2 * L - 1 - k < _; rw [hlen]; omega
  · obtain ⟨k, hk, rfl⟩ := hv b hb
    simp only [capTPi]; congr 1; omega
  · obtain ⟨k, hk, rfl⟩ := hv b hb
    simp only [capTPi, ne_eq, TPt.s.injEq]; omega
  · obtain ⟨k, hk, rfl⟩ := hv b hb
    rw [show capTPi L (.s k) = .s (2 * L - 1 - k) from rfl, ← hrep k hk]; exact Relation.EqvGen.refl _
  · obtain ⟨h1, h2⟩ := (letterAt_leaf_iff (fun _ _ h => by cases h) (fun _ _ h => by cases h)).mp hx
    rw [hsrc, htgt] at h2
    have hx2 : x.2 < L := by
      simp only [List.map_nil, List.not_mem_nil, or_false, List.map_append, List.mem_append,
        List.map_reverse, List.mem_reverse] at h2
      rcases h2 with h2 | h2 <;> exact (mem_lettersAt_fst.mp h2).2
    refine ⟨.s (L + x.2), show L + x.2 < _ by rw [hlen]; omega, ?_⟩
    rw [hls _ (by omega), if_neg (by omega), ← h1, show L + x.2 - L = x.2 by omega]
    exact Relation.EqvGen.refl _
  · refine ⟨fun x => tanglePair (capTPi L) (.s (L + x.2)), fun x y h => absurd h (hnj x y), fun b hb => ?_⟩
    obtain ⟨k, hk, rfl⟩ := hv b hb
    rw [hls k hk]
    split
    · funext B
      simp only [tanglePair, capTPi, eq_iff_iff]
      rw [show L + (L - 1 - k) = 2 * L - 1 - k by omega, show 2 * L - 1 - (2 * L - 1 - k) = k by omega]
      tauto
    · dsimp only
      rw [show L + (k - L) = k by omega]

/-! ## Crossings of a colour letter -/

theorem mod_succ_pred (m j : ℕ) (hj : j < m) :
    ((j + 1) % m + m - 1) % m = j ∧ ((j + m - 1) % m + 1) % m = j := by
  constructor
  · rcases Nat.lt_or_ge (j + 1) m with h | h
    · rw [Nat.mod_eq_of_lt h, show j + 1 + m - 1 = j + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · rw [show j + 1 = m by omega, Nat.mod_self, show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      omega
  · rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      rw [show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (show m - 1 < m by omega), show m - 1 + 1 = m by omega,
        Nat.mod_self]
    · rw [show j + m - 1 = (j - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show j - 1 < m by omega),
        show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hj]

/-- **The continuation of a crossing is a permutation of the places.** -/
theorem tableCont_perm (s : ℕ × Bool) (m : ℕ) :
    ∃ inv : ℕ → ℕ, ∀ j, j < m → tableCont ws s m j < m ∧ inv j < m ∧ tableCont ws s m (inv j) = j ∧
      inv (tableCont ws s m j) = j := by
  unfold tableCont
  split
  · exact ⟨id, fun j hj => ⟨hj, hj, rfl, rfl⟩⟩
  · split
    · split
      · exact ⟨fun j => (j + 1) % m, fun j hj => ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
          (mod_succ_pred m j hj).1, (mod_succ_pred m j hj).2⟩⟩
      · exact ⟨fun j => (j + m - 1) % m, fun j hj => ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
          (mod_succ_pred m j hj).2, (mod_succ_pred m j hj).1⟩⟩
    · exact ⟨id, fun j hj => ⟨hj, hj, rfl, rfl⟩⟩

/-- The pairing of a crossing of a colour letter: the place `j` of its target with the place of its source that it
continues. -/
def tableTPi (tc inv : ℕ → ℕ) : TPt → TPt
  | .t j => .s (tc j)
  | .s i => .t (inv i)
  | b => b

/-- **A crossing that carries a colour letter is a tangle**, when its source and its target have the same number of
letters and it is no marker. -/
theorem tangle_table (l : ℕ) (s t : ℕ × Bool) (o : ℕ) (hne : (s.2 && t.2 && s == t) = false)
    (hm : (portWordAt ws t).length = (portWordAt ws s).length) :
    ∃ inv : ℕ → ℕ, Tangle ws (CExpr.table (S := S) l s t) o
      (tableTPi (tableCont ws s (portWordAt ws s).length) inv) := by
  set m := (portWordAt ws s).length
  obtain ⟨inv, hinv⟩ := tableCont_perm (ws := ws) s m
  set tc := tableCont ws s m
  refine ⟨inv, ?_⟩
  have hsrc : runSrc ws (CExpr.table (S := S) l s t) o = lettersAt o m false := rfl
  have htgt : runTgt ws (CExpr.table (S := S) l s t) o = (List.range m).map fun j => ((o, m + j), false) := by
    show (List.range (portWordAt ws t).length).map _ = _; rw [hm]
  have hends : endsAt (CExpr.table (S := S) l s t) o = [] := by
    simp only [endsAt, leavesFrom, List.filterMap_cons, List.filterMap_nil, hne]; rfl
  have hls : ∀ k, k < m → (TPt.s k).letter ws (CExpr.table (S := S) l s t) o = (o, k) := fun k hk => by
    simp only [TPt.letter, srcLs, hsrc]; exact lettersAt_fst_getD o m k false hk
  have hlt : ∀ k, k < m → (TPt.t k).letter ws (CExpr.table (S := S) l s t) o = (o, m + k) := fun k hk => by
    simp [TPt.letter, tgtL, htgt, List.getD_eq_getElem?_getD, hk]
  have hv : ∀ b : TPt, b.Valid ws (CExpr.table (S := S) l s t) o → ∃ k, k < m ∧ (b = .s k ∨ b = .t k) := by
    intro b hb
    cases b with
    | e x => simp [TPt.Valid, hends] at hb
    | s k => exact ⟨k, by simpa [TPt.Valid, hsrc, lettersAt] using hb, Or.inl rfl⟩
    | t k => exact ⟨k, by simpa [TPt.Valid, htgt] using hb, Or.inr rfl⟩
  have hj : ∀ x y, JoinsAt ws (CExpr.table (S := S) l s t) o x y →
      ∃ j, j < m ∧ x = (o, m + j) ∧ y = (o, tc j) := by
    rintro x y ⟨φ, j, hj, rfl, rfl, -⟩
    exact ⟨j, by rw [← hm]; exact hj, rfl, rfl⟩
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨k, hk, rfl | rfl⟩ := hv b hb
    · show inv k < _; rw [htgt]; simpa using (hinv k hk).2.1
    · show tc k < _; rw [hsrc]; simpa [lettersAt] using (hinv k hk).1
  · obtain ⟨k, hk, rfl | rfl⟩ := hv b hb
    · simp only [tableTPi]; rw [(hinv k hk).2.2.1]
    · simp only [tableTPi]; rw [(hinv k hk).2.2.2]
  · obtain ⟨k, hk, rfl | rfl⟩ := hv b hb <;> simp [tableTPi]
  · obtain ⟨k, hk, rfl | rfl⟩ := hv b hb
    · rw [show tableTPi tc inv (.s k) = .t (inv k) from rfl, hls k hk, hlt _ (hinv k hk).2.1]
      have := Relation.EqvGen.rel (r := JoinsAt ws (CExpr.table (S := S) l s t) o) _ _
        ⟨false, inv k, by rw [hm]; exact (hinv k hk).2.1, rfl, rfl, rfl⟩
      have e : tableCont ws s (portWordAt ws s).length (inv k) = k := (hinv k hk).2.2.1
      rw [e] at this
      exact Relation.EqvGen.symm _ _ this
    · rw [show tableTPi tc inv (.t k) = .s (tc k) from rfl, hls _ (hinv k hk).1, hlt k hk]
      exact Relation.EqvGen.rel _ _ ⟨false, k, by rw [hm]; exact hk, rfl, rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := (letterAt_leaf_iff (fun _ _ h => by cases h) (fun _ _ h => by cases h)).mp hx
    rw [hsrc, htgt] at h2
    rcases h2 with h2 | h2
    · have hx2 := (mem_lettersAt_fst.mp h2).2
      refine ⟨.s x.2, show x.2 < _ by rw [hsrc]; simpa [lettersAt] using hx2, ?_⟩
      rw [hls _ hx2, ← h1]; exact Relation.EqvGen.refl _
    · simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at h2
      obtain ⟨j, hjm, rfl⟩ := h2
      exact ⟨.t j, show j < _ by rw [htgt]; simpa using hjm, by rw [hlt j hjm]; exact Relation.EqvGen.refl _⟩
  · refine ⟨fun x => if x.2 < m then tanglePair (tableTPi tc inv) (.s x.2)
      else tanglePair (tableTPi tc inv) (.t (x.2 - m)), ?_, fun b hb => ?_⟩
    · intro x y hxy
      obtain ⟨j, hjm, rfl, rfl⟩ := hj x y hxy
      dsimp only
      rw [if_neg (by omega), if_pos (hinv j hjm).1, show m + j - m = j by omega]
      funext B
      simp only [tanglePair, tableTPi, eq_iff_iff]
      rw [(hinv j hjm).2.2.2]
      tauto
    · obtain ⟨k, hk, rfl | rfl⟩ := hv b hb
      · rw [hls k hk]; dsimp only; rw [if_pos hk]
      · rw [hlt k hk]; dsimp only; rw [if_neg (by omega), show m + k - m = k by omega]

end Leaves

end SymPlGH.Paper.Section14Record
