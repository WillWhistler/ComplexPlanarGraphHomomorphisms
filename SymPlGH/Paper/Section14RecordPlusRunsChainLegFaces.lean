module

public import SymPlGH.Paper.Section14RecordPlusRunsChainDeg
public import SymPlGH.Paper.Section14RecordPlusRunsStarts
public import SymPlGH.Paper.Section14RecordPlusRunsFlow

/-!
# The incidences of a letter are bounded by those in its leaf (Lemma 14.40; Section 14.10, Lemma 14.47)

A composite trades each new join for two places that it removes, so a letter of an expression has at most as many
incidences as in its own leaf (`incid_le_leaves`). A letter of a local tensor has one place in its leaf, hence at most
one neighbour in any expression (`occ_nbrs_le_one`): no path passes through it.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Incid

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

theorem incid_out (c : CExpr S) (o : ℕ) (x : ℕ × ℕ) (hx : ¬ (o ≤ x.1 ∧ x.1 < o + leafCount c)) :
    incid ws c o x = 0 := by
  unfold incid
  have e1 : (joinsL ws c o).countP (fun pr => decide (pr.1 = x)) = 0 :=
    List.countP_eq_zero.mpr fun pr hpr h => by
      have := joins_range ws c o pr hpr; simp at h; subst h; exact hx this.1
  have e2 : (joinsL ws c o).countP (fun pr => decide (pr.2 = x)) = 0 :=
    List.countP_eq_zero.mpr fun pr hpr h => by
      have := joins_range ws c o pr hpr; simp at h; subst h; exact hx this.2
  have e3 : ((runSrc ws c o).map Prod.fst).count x = 0 :=
    List.count_eq_zero.mpr fun h => hx (src_range ws c o x h)
  have e4 : ((runTgt ws c o).map Prod.fst).count x = 0 :=
    List.count_eq_zero.mpr fun h => hx (tgt_range ws c o x h)
  omega

theorem incid_le_leaves : ∀ (c : CExpr S) (o : ℕ) (B : ℕ) (x : ℕ × ℕ),
    (∀ e ∈ leavesFrom c o, e.1 = x.1 → incid ws e.2 e.1 x ≤ B) → incid ws c o x ≤ B
  | .comp f g, o, B, x, hc => by
      have hf := incid_le_leaves f o B x fun e he => hc e (by simp [leavesFrom, he])
      have hg := incid_le_leaves g (o + leafCount f) B x fun e he => hc e (by simp [leavesFrom, he])
      unfold incid at hf hg ⊢
      simp only [joinsL, runSrc, runTgt, List.countP_append]
      have z1 := countP_zip_fst (l₁ := (runTgt ws f o).map Prod.fst)
        (l₂ := (runSrc ws g (o + leafCount f)).map Prod.fst) x
      have z2 := countP_zip_snd (l₁ := (runTgt ws f o).map Prod.fst)
        (l₂ := (runSrc ws g (o + leafCount f)).map Prod.fst) x
      by_cases hx : x.1 < o + leafCount f
      · have e1 : (joinsL ws g (o + leafCount f)).countP (fun pr => decide (pr.1 = x)) = 0 :=
          List.countP_eq_zero.mpr fun pr hpr h => by
            have := joins_range ws g _ pr hpr; simp at h; subst h; omega
        have e2 : (joinsL ws g (o + leafCount f)).countP (fun pr => decide (pr.2 = x)) = 0 :=
          List.countP_eq_zero.mpr fun pr hpr h => by
            have := joins_range ws g _ pr hpr; simp at h; subst h; omega
        have e3 : ((runSrc ws g (o + leafCount f)).map Prod.fst).count x = 0 :=
          List.count_eq_zero.mpr fun h => by have := src_range ws g _ x h; omega
        have e4 : ((runTgt ws g (o + leafCount f)).map Prod.fst).count x = 0 :=
          List.count_eq_zero.mpr fun h => by have := tgt_range ws g _ x h; omega
        omega
      · have e1 : (joinsL ws f o).countP (fun pr => decide (pr.1 = x)) = 0 :=
          List.countP_eq_zero.mpr fun pr hpr h => by
            have := joins_range ws f _ pr hpr; simp at h; subst h; omega
        have e2 : (joinsL ws f o).countP (fun pr => decide (pr.2 = x)) = 0 :=
          List.countP_eq_zero.mpr fun pr hpr h => by
            have := joins_range ws f _ pr hpr; simp at h; subst h; omega
        have e3 : ((runSrc ws f o).map Prod.fst).count x = 0 :=
          List.count_eq_zero.mpr fun h => by have := src_range ws f _ x h; omega
        have e4 : ((runTgt ws f o).map Prod.fst).count x = 0 :=
          List.count_eq_zero.mpr fun h => by have := tgt_range ws f _ x h; omega
        omega
  | .tensor f g, o, B, x, hc => by
      have hf := incid_le_leaves f o B x fun e he => hc e (by simp [leavesFrom, he])
      have hg := incid_le_leaves g (o + leafCount f) B x fun e he => hc e (by simp [leavesFrom, he])
      unfold incid at hf hg ⊢
      simp only [joinsL, runSrc, runTgt, List.countP_append, List.map_append, List.count_append]
      by_cases hx : x.1 < o + leafCount f
      · have e1 : (joinsL ws g (o + leafCount f)).countP (fun pr => decide (pr.1 = x)) = 0 :=
          List.countP_eq_zero.mpr fun pr hpr h => by
            have := joins_range ws g _ pr hpr; simp at h; subst h; omega
        have e2 : (joinsL ws g (o + leafCount f)).countP (fun pr => decide (pr.2 = x)) = 0 :=
          List.countP_eq_zero.mpr fun pr hpr h => by
            have := joins_range ws g _ pr hpr; simp at h; subst h; omega
        have e3 : ((runSrc ws g (o + leafCount f)).map Prod.fst).count x = 0 :=
          List.count_eq_zero.mpr fun h => by have := src_range ws g _ x h; omega
        have e4 : ((runTgt ws g (o + leafCount f)).map Prod.fst).count x = 0 :=
          List.count_eq_zero.mpr fun h => by have := tgt_range ws g _ x h; omega
        omega
      · have e1 : (joinsL ws f o).countP (fun pr => decide (pr.1 = x)) = 0 :=
          List.countP_eq_zero.mpr fun pr hpr h => by
            have := joins_range ws f _ pr hpr; simp at h; subst h; omega
        have e2 : (joinsL ws f o).countP (fun pr => decide (pr.2 = x)) = 0 :=
          List.countP_eq_zero.mpr fun pr hpr h => by
            have := joins_range ws f _ pr hpr; simp at h; subst h; omega
        have e3 : ((runSrc ws f o).map Prod.fst).count x = 0 :=
          List.count_eq_zero.mpr fun h => by have := src_range ws f _ x h; omega
        have e4 : ((runTgt ws f o).map Prod.fst).count x = 0 :=
          List.count_eq_zero.mpr fun h => by have := tgt_range ws f _ x h; omega
        omega
  | .occ _, o, B, x, hc | .read _, o, B, x, hc | .select _, o, B, x, hc | .table _ _ _, o, B, x, hc
  | .identity _, o, B, x, hc | .cup _, o, B, x, hc | .cap _, o, B, x, hc => by
      by_cases hx : x.1 = o
      · exact hc (o, _) (by simp [leavesFrom]) hx.symm
      · rw [incid_out ws _ o x (by simp [leafCount]; omega)]; omega

/-- **A letter of a local tensor has one incidence in its leaf.** -/
theorem incid_occ (k : Fin S.coupons) (o : ℕ) (x : ℕ × ℕ) : incid ws (CExpr.occ (S := S) k) o x ≤ 1 := by
  unfold incid
  simp only [joinsL, List.countP_nil, runSrc, runTgt, List.map_map]
  have h1 := count_lettersAt o (S.input k).length false x
  have h2 := count_map_range_le (S.output k).length (fun j => (o, (S.input k).length + j))
    (fun i j h => by simpa using h) x
  by_cases hx : x.2 < (S.input k).length
  · have z : ((List.range (S.output k).length).map fun j => (o, (S.input k).length + j)).count x = 0 :=
      count_map_range_eq_zero _ _ x fun i _ h => by rw [← h] at hx; simp at hx
    simp only [Function.comp_def] at *
    omega
  · have z : ((lettersAt o (S.input k).length false).map Prod.fst).count x = 0 := by
      rw [lettersAt_fst']
      exact count_map_range_eq_zero _ _ x fun i hi h => by rw [← h] at hx; simp at hx; omega
    simp only [Function.comp_def] at *
    omega

/-- **A letter of a local tensor has at most one neighbour.** -/
theorem occ_nbrs_le_one {c : CExpr S} {o : ℕ} {x y₁ y₂ : ℕ × ℕ} (hocc : ∃ k, (x.1, CExpr.occ k) ∈ leavesFrom c o)
    (h₁ : (x, y₁) ∈ joinsL ws c o ∨ (y₁, x) ∈ joinsL ws c o) (h₂ : (x, y₂) ∈ joinsL ws c o ∨ (y₂, x) ∈ joinsL ws c o)
    (n₁ : y₁ ≠ x) (n₂ : y₂ ≠ x) : y₁ = y₂ := by
  obtain ⟨k, hk⟩ := hocc
  have hb : incid ws c o x ≤ 1 := incid_le_leaves ws c o 1 x fun e he hex => by
    have := leavesFrom_eq_of_fst he hk hex
    rw [this]
    exact incid_occ ws k _ x
  by_contra hne
  unfold incid at hb
  have hor := countP_or_le (joinsL ws c o) (fun pr => decide (pr.1 = x)) (fun pr => decide (pr.2 = x))
  have pick : ∀ y, ((x, y) ∈ joinsL ws c o ∨ (y, x) ∈ joinsL ws c o) → y ≠ x →
      ∃ pr ∈ joinsL ws c o, (pr = (x, y) ∨ pr = (y, x)) := fun y h _ => by
    rcases h with h | h; exacts [⟨_, h, Or.inl rfl⟩, ⟨_, h, Or.inr rfl⟩]
  obtain ⟨p₁, m₁, e₁⟩ := pick y₁ h₁ n₁
  obtain ⟨p₂, m₂, e₂⟩ := pick y₂ h₂ n₂
  have other : ∀ (pr : (ℕ × ℕ) × (ℕ × ℕ)) (y : ℕ × ℕ), (pr = (x, y) ∨ pr = (y, x)) → y ≠ x →
      (if pr.1 = x then pr.2 else pr.1) = y := by
    rintro pr y (rfl | rfl) hy <;> simp [hy]
  have hnd : [p₁, p₂].Nodup := by
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    intro h; apply hne; rw [← other p₁ y₁ e₁ n₁, ← other p₂ y₂ e₂ n₂, h]
  have hsat : ∀ pr ∈ [p₁, p₂], pr ∈ joinsL ws c o ∧ (decide (pr.1 = x) || decide (pr.2 = x)) = true := by
    intro pr hpr
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl
    · refine ⟨m₁, ?_⟩; rcases e₁ with rfl | rfl <;> simp
    · refine ⟨m₂, ?_⟩; rcases e₂ with rfl | rfl <;> simp
  have h2 := length_le_countP hnd hsat
  simp only [List.length_cons, List.length_singleton] at h2
  omega

end Incid

end SymPlGH.Paper.Section14Record

/-! ## The inner letters of the local tensors of the expansion with markers -/

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section OccInner

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem readsAt_legTag_sides (i j : ℕ) : ∀ (w : Word) (off ob : ℕ), (∀ a ∈ w, a ∈ Cat.letters) →
    runSrc (Cat.plusProgram ws) (Cat.readsAt ws (Cat.legTag ws i j) off w) ob =
        (List.range w.length).map (fun t => ((ob + t, 0), false)) ∧
      runTgt (Cat.plusProgram ws) (Cat.readsAt ws (Cat.legTag ws i j) off w) ob =
        (List.range w.length).map (fun t => ((ob + t, 1), false)) ∧
      joinsL (Cat.plusProgram ws) (Cat.readsAt ws (Cat.legTag ws i j) off w) ob =
        (List.range w.length).map (fun t => ((ob + t, 1), (ob + t, 0))) ∧
      leafCount (Cat.readsAt ws (Cat.legTag ws i j) off w) = w.length + 1
  | [], off, ob, _ => by
      simp [PlusCatalogue.readsAt, runSrc, runTgt, joinsL, leafCount, lettersAt, portWordAt, Cat.word_emptyAddr ws]
  | a :: w, off, ob, hw => by
      obtain ⟨h1, h2, h3, h4⟩ := readsAt_legTag_sides i j w (off + 1) (ob + 1) (fun b hb => hw b (by simp [hb]))
      have hp : (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, true)).length = 1 := by
        simp [portWordAt, Cat.word_leafAddr ws a (hw a (by simp)), WordNode.dualWord]
      simp only [PlusCatalogue.readsAt, PlusCatalogue.legTag, runSrc, runTgt, joinsL, leafCount, h1, h2, h3, h4,
        lettersAt, hp, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, tableCont,
        ↓reduceIte]
      refine ⟨?_, ?_, ?_, by omega⟩ <;> simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

/-- **The inner letters of a local tensor with its legs** at the first leaf `ob`: the letters of the local tensor, the
targets of the markers of its source and the sources of the markers of its target. -/
def InnerOf (ob : ℕ) (u v : Word) (x : ℕ × ℕ) : Prop :=
  x.1 = ob + u.length + 1 ∨ (∃ t < u.length, x = (ob + t, 1)) ∨ ∃ t < v.length, x = (ob + u.length + 2 + t, 0)

/-- **The inner letters of the expansion with markers**: inner letters of one of its local tensors. -/
inductive OccInner : CExpr P.R.signature → ℕ → ℕ × ℕ → Prop
  | blk {i j : ℕ} {k : Fin P.R.signature.coupons} {u v : Word} {ob : ℕ} {x : ℕ × ℕ} :
      (∀ a ∈ u, a ∈ Cat.letters) → (∀ a ∈ v, a ∈ Cat.letters) → InnerOf ob u v x →
      OccInner (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) ob x
  | compL {f g : CExpr P.R.signature} {o : ℕ} {x : ℕ × ℕ} : OccInner f o x → OccInner (.comp f g) o x
  | compR {f g : CExpr P.R.signature} {o : ℕ} {x : ℕ × ℕ} : OccInner g (o + leafCount f) x → OccInner (.comp f g) o x
  | tensorL {f g : CExpr P.R.signature} {o : ℕ} {x : ℕ × ℕ} : OccInner f o x → OccInner (.tensor f g) o x
  | tensorR {f g : CExpr P.R.signature} {o : ℕ} {x : ℕ × ℕ} : OccInner g (o + leafCount f) x → OccInner (.tensor f g) o x

/-- A letter of a local tensor. -/
def OccL (c : CExpr P.R.signature) (o : ℕ) (y : ℕ × ℕ) : Prop := ∃ k, (y.1, CExpr.occ k) ∈ leavesFrom c o

theorem OccL.mono {c c' : CExpr P.R.signature} {o o' : ℕ} (h : ∀ e ∈ leavesFrom c o, e ∈ leavesFrom c' o') {y : ℕ × ℕ}
    (hy : OccL c o y) : OccL c' o' y := by
  obtain ⟨k, hk⟩ := hy; exact ⟨k, h _ hk⟩

/-- **The facts of the inner letters**: they are not read at the source or at the target, and every join at one of
them is inside one leaf or at a letter of a local tensor. -/
theorem inner_facts : ∀ {c : CExpr P.R.signature} {o : ℕ} {x : ℕ × ℕ}, OccInner Cat ws c o x →
    (o ≤ x.1 ∧ x.1 < o + leafCount c) ∧ x ∉ (runSrc (Cat.plusProgram ws) c o).map Prod.fst ∧
      x ∉ (runTgt (Cat.plusProgram ws) c o).map Prod.fst ∧
      ∀ pr ∈ joinsL (Cat.plusProgram ws) c o, (pr.1 = x ∨ pr.2 = x) →
        pr.1.1 = pr.2.1 ∨ OccL c o pr.1 ∨ OccL c o pr.2
  | _, _, _, .blk (i := i) (j := j) (k := k) (u := u) (v := v) (ob := ob) (x := x) hu hv hx => by
      obtain ⟨su, tu, ju, lu⟩ := readsAt_legTag_sides Cat ws i j u 0 ob hu
      obtain ⟨sv, tv, jv, lv⟩ := readsAt_legTag_sides Cat ws i j v u.length (ob + (u.length + 1) + 1) hv
      have hocc : ∀ y : ℕ × ℕ, y.1 = ob + (u.length + 1) →
          OccL (Cat.wrapOcc ws (Cat.legTag ws i j) k u v) ob y := fun y hy =>
        ⟨k, by simp [PlusCatalogue.wrapOcc, leavesFrom, lu, hy]⟩
      simp only [PlusCatalogue.wrapOcc, runSrc, runTgt, joinsL, leafCount, su, tu, ju, lu, sv, tv, jv, lv]
      simp only [InnerOf] at hx
      refine ⟨by rcases hx with h | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp at * <;> omega, ?_, ?_, ?_⟩
      · simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_def, not_exists, not_and]
        intro t ht h
        rcases hx with h' | ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
        · rw [← h] at h'; simp at h'; try omega
        · simp at h; try omega
        · simp at h; try omega
      · simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_def, not_exists, not_and]
        intro t ht h
        rcases hx with h' | ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
        · rw [← h] at h'; simp at h'; try omega
        · simp at h; try omega
        · simp at h; try omega
      · intro pr hpr _
        simp only [List.mem_append, List.mem_map, List.mem_range] at hpr
        rcases hpr with (⟨t, -, rfl⟩ | (((h | ⟨t, -, rfl⟩) | h))) | h
        · left; rfl
        · simp [joinsL] at h
        · left; rfl
        · right; left
          have := (List.of_mem_zip h).1
          have hr := tgt_range (Cat.plusProgram ws) (CExpr.occ (S := P.R.signature) k) _ _ this
          simp only [leafCount] at hr
          exact hocc _ (by omega)
        · right; right
          have := (List.of_mem_zip h).2
          have hr := src_range (Cat.plusProgram ws) (CExpr.occ (S := P.R.signature) k) _ _ this
          simp only [leafCount] at hr
          exact hocc _ (by omega)
  | _, _, _, .compL (f := f) (g := g) (o := o) (x := x) h => by
      obtain ⟨hr, hs, ht, hj⟩ := inner_facts h
      refine ⟨by simp only [leafCount]; omega, hs, fun h' => by
        have := tgt_range _ g _ x h'; omega, ?_⟩
      intro pr hpr hx
      have mono : ∀ y, OccL f o y → OccL (.comp f g) o y := fun y => OccL.mono fun e he => by
        simp [leavesFrom, he]
      simp only [joinsL, List.mem_append] at hpr
      rcases hpr with (h1 | h1) | h1
      · rcases hj pr h1 hx with e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl (mono _ e))
        · exact Or.inr (Or.inr (mono _ e))
      · have := joins_range _ g _ pr h1; rcases hx with rfl | rfl <;> omega
      · have h2 := List.of_mem_zip h1
        rcases hx with rfl | rfl
        · exact absurd h2.1 ht
        · have := src_range _ g _ _ h2.2; omega
  | _, _, _, .compR (f := f) (g := g) (o := o) (x := x) h => by
      obtain ⟨hr, hs, ht, hj⟩ := inner_facts h
      refine ⟨by simp only [leafCount]; omega, fun h' => by
        have := src_range _ f _ x h'; omega, ht, ?_⟩
      intro pr hpr hx
      have mono : ∀ y, OccL g (o + leafCount f) y → OccL (.comp f g) o y := fun y => OccL.mono fun e he => by
        simp [leavesFrom, he]
      simp only [joinsL, List.mem_append] at hpr
      rcases hpr with (h1 | h1) | h1
      · have := joins_range _ f _ pr h1; rcases hx with rfl | rfl <;> omega
      · rcases hj pr h1 hx with e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl (mono _ e))
        · exact Or.inr (Or.inr (mono _ e))
      · have h2 := List.of_mem_zip h1
        rcases hx with rfl | rfl
        · have := tgt_range _ f _ _ h2.1; omega
        · exact absurd h2.2 hs
  | _, _, _, .tensorL (f := f) (g := g) (o := o) (x := x) h => by
      obtain ⟨hr, hs, ht, hj⟩ := inner_facts h
      refine ⟨by simp only [leafCount]; omega, ?_, ?_, ?_⟩
      · simp only [runSrc, List.map_append, List.mem_append, not_or]
        exact ⟨hs, fun h' => by have := src_range _ g _ x h'; omega⟩
      · simp only [runTgt, List.map_append, List.mem_append, not_or]
        exact ⟨ht, fun h' => by have := tgt_range _ g _ x h'; omega⟩
      intro pr hpr hx
      have mono : ∀ y, OccL f o y → OccL (.tensor f g) o y := fun y => OccL.mono fun e he => by
        simp [leavesFrom, he]
      simp only [joinsL, List.mem_append] at hpr
      rcases hpr with h1 | h1
      · rcases hj pr h1 hx with e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl (mono _ e))
        · exact Or.inr (Or.inr (mono _ e))
      · have := joins_range _ g _ pr h1; rcases hx with rfl | rfl <;> omega
  | _, _, _, .tensorR (f := f) (g := g) (o := o) (x := x) h => by
      obtain ⟨hr, hs, ht, hj⟩ := inner_facts h
      refine ⟨by simp only [leafCount]; omega, ?_, ?_, ?_⟩
      · simp only [runSrc, List.map_append, List.mem_append, not_or]
        exact ⟨fun h' => by have := src_range _ f _ x h'; omega, hs⟩
      · simp only [runTgt, List.map_append, List.mem_append, not_or]
        exact ⟨fun h' => by have := tgt_range _ f _ x h'; omega, ht⟩
      intro pr hpr hx
      have mono : ∀ y, OccL g (o + leafCount f) y → OccL (.tensor f g) o y := fun y => OccL.mono fun e he => by
        simp [leavesFrom, he]
      simp only [joinsL, List.mem_append] at hpr
      rcases hpr with h1 | h1
      · have := joins_range _ f _ pr h1; rcases hx with rfl | rfl <;> omega
      · rcases hj pr h1 hx with e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl (mono _ e))
        · exact Or.inr (Or.inr (mono _ e))

theorem readsAt_legTag_leaves (i j : ℕ) : ∀ (w : Word) (off ob : ℕ) (e : ℕ × CExpr P.R.signature),
    e ∈ leavesFrom (Cat.readsAt ws (Cat.legTag ws i j) off w) ob →
      (∃ t < w.length, e.1 = ob + t ∧ ∃ a, e.2 = Cat.legTag ws i j (off + t) a) ∨
        (e.1 = ob + w.length ∧ e.2 = .identity (Cat.emptyAddr ws, false))
  | [], off, ob, e, h => by
      simp only [PlusCatalogue.readsAt, leavesFrom, List.mem_singleton] at h
      right; rw [h]; simp
  | a :: w, off, ob, e, h => by
      simp only [PlusCatalogue.readsAt, leavesFrom, List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · simp only [PlusCatalogue.legTag, leavesFrom, List.mem_singleton] at h
        left; exact ⟨0, by simp, by rw [h]; simp, a, by rw [h]; simp [PlusCatalogue.legTag]⟩
      · have hlc : leafCount (Cat.legTag ws i j off a) = 1 := rfl
        rw [hlc] at h
        rcases readsAt_legTag_leaves i j w (off + 1) (ob + 1) e h with ⟨t, ht, h1, b, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨t + 1, by simp; omega, by omega, b, by rw [h2]; congr 1; omega⟩
        · right; exact ⟨by simp; omega, h2⟩

theorem not_marker_legTag {i j off : ℕ} {a : Letter} {l : ℕ} {q : ℕ × Bool} :
    Cat.legTag ws i j off a = .table l q q → q = (Cat.leafAddr ws a, true) := by
  intro h; simp only [PlusCatalogue.legTag, CExpr.table.injEq] at h; exact h.2.1.symm

/-- **Every marker and every letter of a local tensor of the expansion with markers is inner or has an inner
letter.** -/
theorem blk_inner {Q : ℕ → ℕ → Word → Word → Prop} : ∀ {c : CExpr P.R.signature}, Blk Cat ws Q c →
    ∀ o, ∀ e ∈ leavesFrom c o,
      ((∃ l q, e.2 = .table l (q, true) (q, true)) → OccInner Cat ws c o (e.1, 0) ∨ OccInner Cat ws c o (e.1, 1)) ∧
      ((∃ k, e.2 = .occ k) → ∀ y : ℕ × ℕ, y.1 = e.1 → OccInner Cat ws c o y)
  | _, .plain (c := c) hc, o, e, he => by
      have hl : IsLeaf c := by cases c <;> simp_all [PlusCatalogue.FlowLeaf, IsLeaf]
      rw [(leavesFrom_leaf hl o).1, List.mem_singleton] at he
      subst he
      refine ⟨fun ⟨l, q, h⟩ => ?_, fun ⟨k, h⟩ => ?_⟩
      · simp only at h; subst h; exact absurd hc.1 (by simp)
      · simp only at h; subst h; exact hc.elim
  | _, .occ (i := i) (j := j) (k := k) (u := u) (v := v) _ hu hv, o, e, he => by
      have lu := (readsAt_legTag_sides Cat ws i j u 0 o hu).2.2.2
      simp only [PlusCatalogue.wrapOcc, leavesFrom, List.mem_append, lu, leafCount] at he
      rcases he with he | he | he
      · rcases readsAt_legTag_leaves Cat ws i j u 0 o e he with ⟨t, ht, h1, a, h2⟩ | ⟨h1, h2⟩
        · refine ⟨fun _ => Or.inr (.blk hu hv (Or.inr (Or.inl ⟨t, ht, by rw [h1]⟩))), fun ⟨k', h⟩ => ?_⟩
          rw [h2] at h; cases h
        · refine ⟨fun ⟨l, q, h⟩ => ?_, fun ⟨k', h⟩ => ?_⟩ <;> rw [h2] at h <;> cases h
      · simp only [leavesFrom, List.mem_singleton] at he
        subst he
        constructor
        · rintro ⟨l, q, h⟩; cases h
        · intro _ y hy; exact OccInner.blk hu hv (Or.inl (by simp at hy; omega))
      · rcases readsAt_legTag_leaves Cat ws i j v u.length _ e he with ⟨t, ht, h1, a, h2⟩ | ⟨h1, h2⟩
        · refine ⟨fun _ => Or.inl (.blk hu hv (Or.inr (Or.inr ⟨t, ht, by rw [h1]; simp; omega⟩))),
            fun ⟨k', h⟩ => ?_⟩
          rw [h2] at h; cases h
        · refine ⟨fun ⟨l, q, h⟩ => ?_, fun ⟨k', h⟩ => ?_⟩ <;> rw [h2] at h <;> cases h
  | _, .comp (f := f) (g := g) hf hg, o, e, he => by
      simp only [leavesFrom, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨h1, h2⟩ := blk_inner hf o e he
        exact ⟨fun h => (h1 h).imp .compL .compL, fun h y hy => .compL (h2 h y hy)⟩
      · obtain ⟨h1, h2⟩ := blk_inner hg _ e he
        exact ⟨fun h => (h1 h).imp .compR .compR, fun h y hy => .compR (h2 h y hy)⟩
  | _, .tensor (f := f) (g := g) hf hg, o, e, he => by
      simp only [leavesFrom, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨h1, h2⟩ := blk_inner hf o e he
        exact ⟨fun h => (h1 h).imp .tensorL .tensorL, fun h y hy => .tensorL (h2 h y hy)⟩
      · obtain ⟨h1, h2⟩ := blk_inner hg _ e he
        exact ⟨fun h => (h1 h).imp .tensorR .tensorR, fun h y hy => .tensorR (h2 h y hy)⟩

end OccInner

end SymPlGH.Paper.Section14Record
