module

public import SymPlGH.Paper.Section14RecordProgramOpsRerootP

/-!
# The machine of re-rooting (proof of Lemma 14.23)

The re-rooting fold keeps its bounds (`rrGood`): its tokens never fall below one and bound the tokens around `H`
and the counts of further legs; its numbers are numbers of the tree, `b +` a key, or counts. So its machine
(`rrTreeP`) computes it on every input, and `rerootInP` re-roots every tree (`rerootInP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run)

/-- The bound of a value of the re-rooting fold, with `B₀` above the numbers of the tree and `b` plus them. -/
def RrQV (B₀ : ℕ) (v : RrV) : Prop :=
  1 ≤ v.1.length ∧ v.2.2.1.length + v.2.2.2.length ≤ v.1.length ∧ ∀ y ∈ v.1 ++ v.2.2.1 ++ v.2.2.2, y ≤ B₀ + v.1.length

theorem sum_length_ge (vs : List RrV) (h : ∀ v ∈ vs, 1 ≤ v.1.length) :
    vs.length ≤ ((vs.map Prod.fst).flatten).length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
      have := h v (List.mem_cons_self ..)
      have := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]; omega

theorem flatten_split (vs : List RrV) (j : ℕ) (hj : j < vs.length) :
    ((vs.map Prod.fst).flatten).length = (((vs.take j).map Prod.fst).flatten).length +
      (vs.getD j ([], false, [], [])).1.length + (((vs.drop (j + 1)).map Prod.fst).flatten).length := by
  conv_lhs => rw [← List.take_append_drop j vs, List.drop_eq_getElem_cons hj]
  rw [List.getD_eq_getElem _ _ hj]
  simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, List.length_append]
  omega

theorem mem_flatten_le {l : List RrV} {X : ℕ} (h : ∀ v ∈ l, ∀ y ∈ v.1, y ≤ X) :
    ∀ y ∈ (l.map Prod.fst).flatten, y ≤ X := by
  intro y hy
  obtain ⟨a, ha, hy⟩ := List.mem_flatten.1 hy
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
  exact h v hv y hy

theorem le_flatten_length {vs : List RrV} {v : RrV} (hv : v ∈ vs) :
    v.1.length ≤ ((vs.map Prod.fst).flatten).length := by
  rw [List.length_flatten]
  exact List.le_sum_of_mem (List.mem_map.2 ⟨v.1, List.mem_map_of_mem hv, rfl⟩)

/-- **The re-rooting fold keeps its bounds.** -/
theorem rrGood (M b k : ℕ) :
    rrAlg.FoldGood M (fun _ => RrQV (M + b + 3)) (fun _ s => s = (b, k)) (fun v => v.1.length) 5 where
  monoV := fun _ _ h => h
  monoS := fun _ _ h => h
  v₀ := fun _ => ⟨by simp [rrAlg], by simp [rrAlg], by intro y hy; simp [rrAlg] at hy; omega⟩
  eq := by
    intro n vs s hv hs
    subst hs
    refine ⟨?_, by show (rrEqP.run _).2 = _; rw [rrEqP_run]⟩
    show RrQV _ (rrEqP.run (vs, (b, k))).1
    rw [rrEqP_run]
    have hge := sum_length_ge vs fun v hv' => (hv v hv').1
    have htok : ∀ y ∈ (vs.map Prod.fst).flatten, y ≤ M + b + 3 + ((vs.map Prod.fst).flatten).length := by
      intro y hy
      obtain ⟨a, ha, hy⟩ := List.mem_flatten.1 hy
      obtain ⟨v, hv', rfl⟩ := List.mem_map.1 ha
      have := (hv v hv').2.2 y (by simp [hy])
      have := le_flatten_length hv'
      omega
    unfold rrEqF
    simp only
    split_ifs with hj
    · have hvj : vs.getD (vs.findIdx fun v => v.2.1) ([], false, [], []) ∈ vs := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      obtain ⟨q1, q2, q3⟩ := hv _ hvj
      have hsp := flatten_split vs _ hj
      refine ⟨by simp, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil] at hsp ⊢
        omega
      · intro y hy
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
        simp only [List.length_append, List.length_cons, List.length_nil]
        rcases hy with ((((rfl | rfl) | hy) | ((hy | (rfl | rfl)) | hy)) | (hy | hy))
        · omega
        · omega
        · have := htok y hy; omega
        · have := q3 y (List.mem_append_left _ (List.mem_append_right _ hy)); have := le_flatten_length hvj; omega
        · omega
        · omega
        · have := htok y (by
            obtain ⟨a, ha, hy'⟩ := List.mem_flatten.1 hy
            obtain ⟨v, hv', rfl⟩ := List.mem_map.1 ha
            exact List.mem_flatten.2 ⟨v.1, List.mem_map_of_mem (List.mem_of_mem_drop hv'), hy'⟩)
          omega
        · have := htok y (by
            obtain ⟨a, ha, hy'⟩ := List.mem_flatten.1 hy
            obtain ⟨v, hv', rfl⟩ := List.mem_map.1 ha
            exact List.mem_flatten.2 ⟨v.1, List.mem_map_of_mem (List.mem_of_mem_take hv'), hy'⟩)
          omega
        · have := q3 y (List.mem_append_right _ hy); have := le_flatten_length hvj; omega
    · refine ⟨by simp, by simp, ?_⟩
      intro y hy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.append_nil] at hy
      simp only [List.length_append, List.length_cons, List.length_nil]
      rcases hy with (rfl | rfl) | hy
      · omega
      · omega
      · have := htok y hy; omega
  cross := by
    intro n f v s hf1 hf2 hv hs
    subst hs
    refine ⟨?_, by show (rrCrossP.run _).2 = _; rw [rrCrossP_run]⟩
    show RrQV _ (rrCrossP.run (f, v, (b, k))).1
    rw [rrCrossP_run]
    obtain ⟨q1, q2, q3⟩ := hv
    refine ⟨by simp [rrCrossF], by simp [rrCrossF]; omega, ?_⟩
    intro y hy
    simp only [rrCrossF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    simp only [rrCrossF, List.length_append, List.length_cons, List.length_nil]
    rcases hy with (((rfl | rfl | rfl | rfl) | hy) | (hy | (rfl | rfl | rfl | rfl))) | hy
    · omega
    · omega
    · omega
    · cases f.2.2 <;> simp <;> omega
    · have := q3 y (by simp [hy]); omega
    · have := q3 y (by simp [hy]); omega
    · omega
    · omega
    · omega
    · cases f.2.2 <;> simp <;> omega
    · have := q3 y (by simp [hy]); omega
  readout := by
    intro n f s h1 h2 h3 h4 hs
    subst hs
    refine ⟨⟨by simp [rrAlg, rrReadoutP], by simp [rrAlg, rrReadoutP], ?_⟩, by simp [rrAlg, rrReadoutP]⟩
    intro y hy
    simp [rrAlg, rrReadoutP] at hy
    simp only [rrAlg, rrReadoutP]
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  corner := by
    intro n c s h1 hs
    subst hs
    refine ⟨⟨by simp [rrAlg, rrCornerP], by simp [rrAlg, rrCornerP], ?_⟩, by simp [rrAlg, rrCornerP]⟩
    intro y hy
    simp [rrAlg, rrCornerP] at hy
    simp only [rrAlg, rrCornerP]
    rcases hy with rfl | rfl <;> simp <;> omega
  μv₀ := by simp [rrAlg]
  μeq := by
    intro n vs s _ _
    show (rrEqP.run (vs, s)).1.1.length ≤ _
    rw [rrEqP_run]
    unfold rrEqF
    simp only
    split_ifs <;> simp [List.length_flatten, Function.comp_def]
  μcross := by
    intro n f v s _ _
    show (rrCrossP.run (f, v, s)).1.1.length ≤ _
    rw [rrCrossP_run]; simp [rrCrossF]
  μreadout := by intro f s; simp [rrAlg, rrReadoutP]
  μcorner := by intro x s; simp [rrAlg, rrCornerP]

/-- The bound of the bits of a value or state of the re-rooting fold. -/
def rrB (Y : ℕ) : ℕ := 2 * (2 * (Y * (Y + 1) + 1)) + 1 + (2 * 1 + 1 + (2 * (2 * (Y * (Y + 1) + 1)) + 1 +
  2 * (Y * (Y + 1) + 1))) + Y

theorem rr_budget_poly (Y : ℕ) (hY : 1 ≤ Y) :
    2 * (2 * (Y * (Y + 1) + 1)) + 1 +
      (2 * (2 * (Y * (16 * (Y + 1) + 2 * (Y * (rrB Y + 1) + 1) + 8 + 1) + 1)) + 1 +
        (2 * (rrB Y + 1) + 1 + rrB Y)) ≤ 10 ^ 6 * Y ^ 4 := by
  have h1 : 1 ≤ Y ^ 4 := Nat.one_le_pow _ _ hY
  have h2 : Y ≤ Y ^ 4 := by simpa using Nat.pow_le_pow_right hY (show 1 ≤ 4 by omega)
  have h3 : Y ^ 2 ≤ Y ^ 4 := Nat.pow_le_pow_right hY (by omega)
  have h4 : Y ^ 3 ≤ Y ^ 4 := Nat.pow_le_pow_right hY (by omega)
  unfold rrB
  ring_nf
  omega

/-- **The machine of the re-rooting fold.** -/
def rrTreeP : Program (RTree × (ℕ × ℕ)) (RrV × (ℕ × ℕ)) (FoldAlg.foldTreeInBits rrSBits)
    (prodBitEncoding rrVBits rrSBits) :=
  rrAlg.treeP (0, 0) (10 ^ 14) 4

theorem rrTreeP_run (t : RTree) (b k : ℕ) : rrTreeP.run (t, (b, k)) = (rrTree b k t, (b, k)) := by
  set sz := (FoldAlg.foldTreeInBits rrSBits).size (t, (b, k)) with hsz
  set M := t.code.foldr max 0 + 1 with hM
  set Y := 100 * (sz + 1) with hY
  have hsz' : sz = 2 * LNB.size t.code + 1 + (2 * NB.size b + 1 + NB.size k) := by
    simp only [hsz, FoldAlg.foldTreeInBits, rrSBits, prodBitEncoding_size]; rfl
  have hL : t.code.length ≤ LNB.size t.code := length_le_listBitEncodingSize natBitEncoding t.code
  have hb : Nat.size b ≤ sz := by
    have := natBitEncoding_size_eq_natSize b; change NB.size b = _ at this; omega
  have hm : Nat.size (t.code.foldr max 0) ≤ sz := by
    rcases foldr_max_mem t.code with h | h
    · rw [h]; simp
    · have := elementSize_le_listBitEncodingSize natBitEncoding h
      rw [natBitEncoding_size_eq_natSize] at this
      change Nat.size _ ≤ LNB.size t.code at this
      omega
  have hMs : Nat.size M ≤ sz + 1 := by
    show Nat.size (t.code.foldr max 0 + 1) ≤ sz + 1
    have := natSize_add_le (t.code.foldr max 0) 1
    have : Nat.size 1 = 1 := by decide
    omega
  have hbits : ∀ y ≤ M + b + 3 + 30 * t.code.length, Nat.size y ≤ Y := by
    intro y hy
    have a1 := natSize_add_le (M + b) (3 + 30 * t.code.length)
    have a2 := natSize_add_le M b
    have a3 := natSize_le_self_nat (3 + 30 * t.code.length)
    have := Nat.size_le_size (show y ≤ M + b + (3 + 30 * t.code.length) by omega)
    have : max (Nat.size M) (Nat.size b) ≤ sz + 1 := max_le hMs (by omega)
    have : max (Nat.size (M + b)) (Nat.size (3 + 30 * t.code.length)) ≤ 31 * sz + 3 :=
      max_le (by omega) (by omega)
    omega
  have hrun := rrAlg.treeP_run (0, 0) (10 ^ 14) 4 t (b, k) M (rrB Y) (rrGood M b k) rfl (by omega)
    (fun y hy => (le_foldr_max_nat hy).trans (by omega))
    (fun n hn v hv hμ => by
      obtain ⟨q1, q2, q3⟩ := hv
      have hlen : v.1.length ≤ Y := by omega
      have hz : ∀ l : List ℕ, l.length ≤ Y → (∀ y ∈ l, y ≤ M + b + 3 + v.1.length) →
          LNB.size l ≤ 2 * (Y * (Y + 1) + 1) := by
        intro l hl hy
        have := lnb_size_le_bits (l := l) (Z := Y) fun y h => hbits y ((hy y h).trans (by omega))
        have : l.length * (Y + 1) ≤ Y * (Y + 1) := Nat.mul_le_mul_right _ hl
        omega
      have ha := hz v.1 hlen fun y h => q3 y (by simp [h])
      have hp := hz v.2.2.1 (by omega) fun y h => q3 y (by simp [h])
      have hs := hz v.2.2.2 (by omega) fun y h => q3 y (by simp [h])
      simp only [rrVBits, prodBitEncoding_size, boolBitEncoding_size, rrB]
      omega)
    (fun n hn s' hs' => by
      subst hs'
      show (prodBitEncoding NB NB).size (b, k) ≤ rrB Y
      rw [prodBitEncoding_size]; unfold rrB; simp only at hsz' ⊢; omega)
    (by
      have hb4 := rr_budget_poly Y (by omega)
      have hst : FoldAlg.foldStateBound M t.code.length (rrB Y) ≤
          2 * (2 * (Y * (Y + 1) + 1)) + 1 +
            (2 * (2 * (Y * (16 * (Y + 1) + 2 * (Y * (rrB Y + 1) + 1) + 8 + 1) + 1)) + 1 +
              (2 * (rrB Y + 1) + 1 + rrB Y)) := by
        unfold FoldAlg.foldStateBound
        have hl : t.code.length ≤ Y := by omega
        have hs : Nat.size M ≤ Y := by omega
        gcongr
      have e : 10 ^ 6 * Y ^ 4 = 10 ^ 14 * (sz + 1) ^ 4 := by rw [hY]; ring
      rw [← hsz]
      omega)
  rw [rrTreeP, hrun, rrAlg_tree]

/-- The value of the re-rooting fold of the tree of the input. -/
def rrValP : Program ((RTree × (ℕ × ℕ)) × RTree) RrV (prodBitEncoding (FoldAlg.foldTreeInBits rrSBits) rtreeBits)
    rrVBits :=
  (projectFirst rrVBits rrSBits).comp (rrTreeP.comp (projectFirst _ rtreeBits))

theorem rrValP_run (t : RTree) (b k : ℕ) (H : RTree) : rrValP.run ((t, (b, k)), H) = rrTree b k t := by
  simp only [rrValP, Program.comp_run, Function.comp_apply, projectFirst_run, rrTreeP_run]

/-- **The machine of re-rooting**: the tree re-rooted at the corner leaf `k` with `H` attached, the keys on the
path under `b +`. -/
def rerootInP : Program ((RTree × (ℕ × ℕ)) × RTree) RTree (prodBitEncoding (FoldAlg.foldTreeInBits rrSBits) rtreeBits)
    rtreeBits :=
  rtreeP (appP (rrPre (rrValP)) (appP (rtreeCodeP (projectSecond _ rtreeBits)) (rrSuf rrValP)))
    (fun j => j.1.1.rerootIn j.1.2.1 j.1.2.2 j.2) fun j => by
      obtain ⟨⟨t, b, k⟩, H⟩ := j
      simp only [appP_run, rrPre_run, rrSuf_run, rrValP_run, projectSecond_run, rtreeCodeP_run]
      rw [(rrTree_spec b k t).2.2 H, List.append_assoc]

theorem rerootInP_run (t : RTree) (b k : ℕ) (H : RTree) : rerootInP.run ((t, (b, k)), H) = t.rerootIn b k H := rfl

end SymPlGH.Paper.Section14Record
