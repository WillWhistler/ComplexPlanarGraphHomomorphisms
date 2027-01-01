module

public import SymPlGH.Paper.Section14RecordPlusRunsChainOcc

/-!
# Every letter of an expression has at most two neighbours on its run (Lemma 14.40, (R3))

The joins of an expression are listed (`joinsL`). Counting for every letter its joins and its places at the source and
the target, a leaf gives at most two (an identity one at each side, a bend two at one side, a side of a crossing its
place and its continuation, when the continuation of the crossing is one to one into its source,
`AllDeg`), and a composite trades each new join for two places that it removes (`incid_le`). So a letter has at most
two neighbours (`nbrs_le_two`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Deg

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **The joins of an expression** whose first leaf is `o`, as pairs of letters (as `RunJoins`). -/
def joinsL : CExpr S → ℕ → List ((ℕ × ℕ) × (ℕ × ℕ))
  | .read _, o => [((o, 1), (o, 0))]
  | .select ls, o => (List.range ls.length).map fun j => ((o, ls.length + j), (o, j))
  | .table _ s t, o => (List.range (portWordAt ws t).length).map fun j =>
      ((o, (portWordAt ws s).length + j), (o, tableCont ws s (portWordAt ws s).length j))
  | .comp f g, o => joinsL f o ++ joinsL g (o + leafCount f) ++
      List.zip ((runTgt ws f o).map Prod.fst) ((runSrc ws g (o + leafCount f)).map Prod.fst)
  | .tensor f g, o => joinsL f o ++ joinsL g (o + leafCount f)
  | _, _ => []

theorem runJoins_mem : ∀ (c : CExpr S) (o : ℕ) {x y : ℕ × ℕ} {φ : Bool}, RunJoins ws c o x y φ → (x, y) ∈ joinsL ws c o
  | .read _, o, x, y, φ, h => by obtain ⟨rfl, rfl, -⟩ := h; simp [joinsL]
  | .select ls, o, x, y, φ, h => by
      obtain ⟨j, hj, rfl, rfl, -⟩ := h
      simp only [joinsL, List.mem_map, List.mem_range]
      exact ⟨j, hj, rfl⟩
  | .table _ s t, o, x, y, φ, h => by
      obtain ⟨j, hj, rfl, rfl, -⟩ := h
      simp only [joinsL, List.mem_map, List.mem_range]
      exact ⟨j, hj, rfl⟩
  | .comp f g, o, x, y, φ, h => by
      simp only [joinsL, List.mem_append]
      rcases h with h | h | ⟨k, a, b, hx, hy, -⟩
      · exact Or.inl (Or.inl (runJoins_mem f o h))
      · exact Or.inl (Or.inr (runJoins_mem g _ h))
      · right
        rw [List.mem_iff_getElem?]
        refine ⟨k, ?_⟩
        rw [List.getElem?_zip_eq_some]
        simp [hx, hy]
  | .tensor f g, o, x, y, φ, h => by
      simp only [joinsL, List.mem_append]
      rcases h with h | h
      · exact Or.inl (runJoins_mem f o h)
      · exact Or.inr (runJoins_mem g _ h)
  | .occ _, _, _, _, _, h => h.elim
  | .identity _, _, _, _, _, h => h.elim
  | .cup _, _, _, _, _, h => h.elim
  | .cap _, _, _, _, _, h => h.elim

/-- **A crossing whose continuation is one to one into its source.** -/
def TableDeg (s t : ℕ × Bool) : Prop :=
  ∀ j < (portWordAt ws t).length, tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length ∧
    ∀ j' < (portWordAt ws t).length,
      tableCont ws s (portWordAt ws s).length j = tableCont ws s (portWordAt ws s).length j' → j = j'

/-- **Every crossing of the expression continues one to one.** -/
def AllDeg : CExpr S → Prop
  | .comp f g => AllDeg f ∧ AllDeg g
  | .tensor f g => AllDeg f ∧ AllDeg g
  | .table _ s t => TableDeg ws s t
  | _ => True

/-- **The incidences of a letter**: its joins, and its places at the source and at the target. -/
def incid (c : CExpr S) (o : ℕ) (x : ℕ × ℕ) : ℕ :=
  (joinsL ws c o).countP (fun pr => decide (pr.1 = x)) + (joinsL ws c o).countP (fun pr => decide (pr.2 = x)) +
    ((runSrc ws c o).map Prod.fst).count x + ((runTgt ws c o).map Prod.fst).count x

theorem countP_le_one {α : Type} {l : List α} (hl : l.Nodup) {p : α → Bool}
    (h : ∀ a ∈ l, ∀ b ∈ l, p a = true → p b = true → a = b) : l.countP p ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.countP_cons]
      have ih' := ih hl.of_cons (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      by_cases ha : p a = true
      · have : l.countP p = 0 := by
          rw [List.countP_eq_zero]
          intro b hb hpb
          have := h a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) ha hpb
          subst this
          exact (List.nodup_cons.mp hl).1 hb
        simp [ha, this]
      · simpa [ha] using ih'

theorem count_map_range_le (m : ℕ) (f : ℕ → ℕ × ℕ) (hf : ∀ i j, f i = f j → i = j) (x : ℕ × ℕ) :
    ((List.range m).map f).count x ≤ 1 := by
  rw [List.count_eq_countP]
  exact countP_le_one ((List.nodup_range).map hf) (fun a _ b _ ha hb => by simp_all)

theorem count_map_range_eq_zero (m : ℕ) (f : ℕ → ℕ × ℕ) (x : ℕ × ℕ) (h : ∀ i < m, f i ≠ x) :
    ((List.range m).map f).count x = 0 := by
  rw [List.count_eq_zero]
  simp only [List.mem_map, List.mem_range, not_exists, not_and]
  exact fun i hi => h i hi

theorem lettersAt_fst' (o m : ℕ) (b : Bool) : (lettersAt o m b).map Prod.fst = (List.range m).map fun i => (o, i) := by
  simp [lettersAt, Function.comp_def]

theorem count_lettersAt (o m : ℕ) (b : Bool) (x : ℕ × ℕ) : ((lettersAt o m b).map Prod.fst).count x ≤ 1 := by
  rw [lettersAt_fst']
  exact count_map_range_le m _ (fun i j h => by simpa using h) x

theorem count_lettersAt_rev (o m : ℕ) (b : Bool) (x : ℕ × ℕ) :
    ((lettersAt o m b).reverse.map Prod.fst).count x ≤ 1 := by
  rw [List.map_reverse, List.count_reverse]; exact count_lettersAt o m b x

/-- The letters of an expression belong to its leaves. -/
theorem src_range : ∀ (c : CExpr S) (o : ℕ) (z : ℕ × ℕ), z ∈ (runSrc ws c o).map Prod.fst →
    o ≤ z.1 ∧ z.1 < o + leafCount c
  | .comp f g, o, z, h => by
      have := src_range f o z h; simp only [leafCount]; omega
  | .tensor f g, o, z, h => by
      simp only [runSrc, List.map_append, List.mem_append] at h
      rcases h with h | h
      · have := src_range f o z h; simp only [leafCount]; omega
      · have := src_range g _ z h; simp only [leafCount]; omega
  | .occ _, o, z, h | .read _, o, z, h | .select _, o, z, h | .table _ _ _, o, z, h | .identity _, o, z, h
  | .cup _, o, z, h | .cap _, o, z, h => by
      simp [runSrc, lettersAt, leafCount] at h ⊢ <;>
      first | omega | (obtain ⟨a, -, rfl⟩ := h; simp) | (rcases h with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;> simp) |
        (rcases h with ⟨a, -, h⟩ | ⟨a, -, h⟩ <;> simp [← h])

theorem tgt_range : ∀ (c : CExpr S) (o : ℕ) (z : ℕ × ℕ), z ∈ (runTgt ws c o).map Prod.fst →
    o ≤ z.1 ∧ z.1 < o + leafCount c
  | .comp f g, o, z, h => by
      have := tgt_range g _ z h; simp only [leafCount]; omega
  | .tensor f g, o, z, h => by
      simp only [runTgt, List.map_append, List.mem_append] at h
      rcases h with h | h
      · have := tgt_range f o z h; simp only [leafCount]; omega
      · have := tgt_range g _ z h; simp only [leafCount]; omega
  | .occ _, o, z, h | .read _, o, z, h | .select _, o, z, h | .table _ _ _, o, z, h | .identity _, o, z, h
  | .cup _, o, z, h | .cap _, o, z, h => by
      simp [runTgt, lettersAt, leafCount] at h ⊢ <;>
      first | omega | (obtain ⟨a, -, rfl⟩ := h; simp) | (rcases h with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;> simp) |
        (rcases h with ⟨a, -, h⟩ | ⟨a, -, h⟩ <;> simp [← h]) | (subst h; simp)

theorem joins_range : ∀ (c : CExpr S) (o : ℕ) (pr : (ℕ × ℕ) × (ℕ × ℕ)), pr ∈ joinsL ws c o →
    (o ≤ pr.1.1 ∧ pr.1.1 < o + leafCount c) ∧ (o ≤ pr.2.1 ∧ pr.2.1 < o + leafCount c)
  | .comp f g, o, pr, h => by
      simp only [joinsL, List.mem_append] at h
      rcases h with (h | h) | h
      · have := joins_range f o pr h; simp only [leafCount]; omega
      · have := joins_range g _ pr h; simp only [leafCount]; omega
      · have h1 := List.of_mem_zip h
        have := tgt_range ws f o _ h1.1
        have := src_range ws g _ _ h1.2
        simp only [leafCount]; omega
  | .tensor f g, o, pr, h => by
      simp only [joinsL, List.mem_append] at h
      rcases h with h | h
      · have := joins_range f o pr h; simp only [leafCount]; omega
      · have := joins_range g _ pr h; simp only [leafCount]; omega
  | .read _, o, pr, h => by simp [joinsL] at h; subst h; simp [leafCount]
  | .select _, o, pr, h => by
      simp [joinsL] at h; obtain ⟨j, -, rfl⟩ := h; simp [leafCount]
  | .table _ _ _, o, pr, h => by
      simp [joinsL] at h; obtain ⟨j, -, rfl⟩ := h; simp [leafCount]
  | .occ _, _, _, h | .identity _, _, _, h | .cup _, _, _, h | .cap _, _, _, h => by simp [joinsL] at h

theorem countP_zip_fst {l₁ l₂ : List (ℕ × ℕ)} (x : ℕ × ℕ) :
    (List.zip l₁ l₂).countP (fun pr => decide (pr.1 = x)) ≤ l₁.count x := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a l ih =>
      cases l₂ with
      | nil => simp
      | cons b l₂ =>
          simp only [List.zip_cons_cons, List.countP_cons, List.count_cons]
          have := ih (l₂ := l₂)
          by_cases h : a = x <;> simp [h] <;> omega

theorem countP_zip_snd {l₁ l₂ : List (ℕ × ℕ)} (x : ℕ × ℕ) :
    (List.zip l₁ l₂).countP (fun pr => decide (pr.2 = x)) ≤ l₂.count x := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a l ih =>
      cases l₂ with
      | nil => simp
      | cons b l₂ =>
          simp only [List.zip_cons_cons, List.countP_cons, List.count_cons]
          have := ih (l₂ := l₂)
          by_cases h : b = x <;> simp [h] <;> omega

theorem countP_map_range_le (m : ℕ) (g : ℕ → (ℕ × ℕ) × (ℕ × ℕ)) (p : (ℕ × ℕ) × (ℕ × ℕ) → Bool)
    (h : ∀ i < m, ∀ j < m, p (g i) = true → p (g j) = true → i = j) : ((List.range m).map g).countP p ≤ 1 := by
  rw [List.countP_map]
  refine countP_le_one List.nodup_range ?_
  intro a ha b hb h1 h2
  exact h a (List.mem_range.mp ha) b (List.mem_range.mp hb) h1 h2

/-- **Every letter has at most two incidences.** -/
theorem incid_le : ∀ (c : CExpr S) (o : ℕ), AllDeg ws c → ∀ x, incid ws c o x ≤ 2
  | .comp f g, o, hc, x => by
      have hf := incid_le f o hc.1 x
      have hg := incid_le g (o + leafCount f) hc.2 x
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
  | .tensor f g, o, hc, x => by
      have hf := incid_le f o hc.1 x
      have hg := incid_le g (o + leafCount f) hc.2 x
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
  | .identity w, o, _, x => by
      unfold incid
      simp only [joinsL, List.countP_nil, runSrc, runTgt]
      have := count_lettersAt o (portWordAt ws w).length false x
      omega
  | .cup w, o, _, x => by
      unfold incid
      simp only [joinsL, List.countP_nil, runSrc, runTgt, List.map_nil, List.count_nil, List.map_append,
        List.count_append]
      have := count_lettersAt o (portWordAt ws w).length false x
      have := count_lettersAt_rev o (portWordAt ws w).length true x
      omega
  | .cap w, o, _, x => by
      unfold incid
      simp only [joinsL, List.countP_nil, runSrc, runTgt, List.map_nil, List.count_nil, List.map_append,
        List.count_append]
      have := count_lettersAt o (portWordAt ws w).length false x
      have := count_lettersAt_rev o (portWordAt ws w).length true x
      omega
  | .occ k, o, _, x => by
      unfold incid
      simp only [joinsL, List.countP_nil, runSrc, runTgt, List.map_map]
      have := count_lettersAt o (S.input k).length false x
      have := count_map_range_le (S.output k).length (fun j => (o, (S.input k).length + j))
        (fun i j h => by simpa using h) x
      simp only [Function.comp_def] at this ⊢
      omega
  | .read _, o, _, x => by
      unfold incid
      simp only [joinsL, runSrc, runTgt, lettersAt, List.range_one, List.map_cons, List.map_nil, List.countP_cons,
        List.countP_nil, List.count_cons, List.count_nil]
      have e0 : ((o, 0) = x) ↔ x = (o, 0) := eq_comm
      have e1 : ((o, 1) = x) ↔ x = (o, 1) := eq_comm
      by_cases h0 : x = (o, 0) <;> by_cases h1 : x = (o, 1) <;> simp only [e0, e1, h0, h1] <;> simp_all
  | .select ls, o, _, x => by
      unfold incid
      simp only [joinsL, runSrc, runTgt, List.map_map]
      rw [lettersAt_fst']
      have a1 := countP_map_range_le ls.length (fun j => ((o, ls.length + j), (o, j)))
        (fun pr => decide (pr.1 = x)) (fun i _ j _ hi hj => by simp at hi hj; rw [← hj] at hi; simpa using hi)
      have a2 := countP_map_range_le ls.length (fun j => ((o, ls.length + j), (o, j)))
        (fun pr => decide (pr.2 = x)) (fun i _ j _ hi hj => by simp at hi hj; rw [← hj] at hi; simpa using hi)
      have a3 := count_map_range_le ls.length (fun i => (o, i)) (fun i j h => by simpa using h) x
      have a4 := count_map_range_le ls.length (fun j => (o, ls.length + j)) (fun i j h => by simpa using h) x
      by_cases hx : x.2 < ls.length
      · have z1 : ((List.range ls.length).map fun j => ((o, ls.length + j), (o, j))).countP
            (fun pr => decide (pr.1 = x)) = 0 := by
          rw [List.countP_eq_zero]; simp only [List.mem_map, List.mem_range]
          rintro _ ⟨j, -, rfl⟩ h; simp at h; rw [← h] at hx; simp at hx
        have z4 : ((List.range ls.length).map fun j => (o, ls.length + j)).count x = 0 :=
          count_map_range_eq_zero _ _ x fun i _ h => by rw [← h] at hx; simp at hx
        simp only [Function.comp_def] at *
        omega
      · have z2 : ((List.range ls.length).map fun j => ((o, ls.length + j), (o, j))).countP
            (fun pr => decide (pr.2 = x)) = 0 := by
          rw [List.countP_eq_zero]; simp only [List.mem_map, List.mem_range]
          rintro _ ⟨j, hj, rfl⟩ h; simp at h; rw [← h] at hx; simp at hx; omega
        have z3 : ((List.range ls.length).map fun i => (o, i)).count x = 0 :=
          count_map_range_eq_zero _ _ x fun i hi h => by rw [← h] at hx; simp at hx; omega
        simp only [Function.comp_def] at *
        omega
  | .table _ s t, o, hc, x => by
      unfold incid
      simp only [joinsL, runSrc, runTgt, List.map_map]
      rw [lettersAt_fst']
      have a1 := countP_map_range_le (portWordAt ws t).length
        (fun j => ((o, (portWordAt ws s).length + j), (o, tableCont ws s (portWordAt ws s).length j)))
        (fun pr => decide (pr.1 = x)) (fun i _ j _ hi hj => by simp at hi hj; rw [← hj] at hi; simpa using hi)
      have a2 := countP_map_range_le (portWordAt ws t).length
        (fun j => ((o, (portWordAt ws s).length + j), (o, tableCont ws s (portWordAt ws s).length j)))
        (fun pr => decide (pr.2 = x)) (fun i hi' j hj' hi hj => by
          simp at hi hj; rw [← hj] at hi; simp at hi; exact (hc i hi').2 j hj' hi)
      have a3 := count_map_range_le (portWordAt ws s).length (fun i => (o, i)) (fun i j h => by simpa using h) x
      have a4 := count_map_range_le (portWordAt ws t).length (fun j => (o, (portWordAt ws s).length + j))
        (fun i j h => by simpa using h) x
      by_cases hx : x.2 < (portWordAt ws s).length
      · have z1 : ((List.range (portWordAt ws t).length).map fun j =>
            ((o, (portWordAt ws s).length + j), (o, tableCont ws s (portWordAt ws s).length j))).countP
            (fun pr => decide (pr.1 = x)) = 0 := by
          rw [List.countP_eq_zero]; simp only [List.mem_map, List.mem_range]
          rintro _ ⟨j, -, rfl⟩ h; simp at h; rw [← h] at hx; simp at hx
        have z4 : ((List.range (portWordAt ws t).length).map fun j => (o, (portWordAt ws s).length + j)).count x = 0 :=
          count_map_range_eq_zero _ _ x fun i _ h => by rw [← h] at hx; simp at hx
        simp only [Function.comp_def] at *
        omega
      · have z2 : ((List.range (portWordAt ws t).length).map fun j =>
            ((o, (portWordAt ws s).length + j), (o, tableCont ws s (portWordAt ws s).length j))).countP
            (fun pr => decide (pr.2 = x)) = 0 := by
          rw [List.countP_eq_zero]; simp only [List.mem_map, List.mem_range]
          rintro _ ⟨j, hj, rfl⟩ h; simp at h; rw [← h] at hx; exact hx (hc j hj).1
        have z3 : ((List.range (portWordAt ws s).length).map fun i => (o, i)).count x = 0 :=
          count_map_range_eq_zero _ _ x fun i hi h => by rw [← h] at hx; exact hx hi
        simp only [Function.comp_def] at *
        omega

theorem countP_or_le {α : Type} (l : List α) (p q : α → Bool) :
    l.countP (fun a => p a || q a) ≤ l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.countP_cons]; cases p a <;> cases q a <;> simp <;> omega

theorem length_le_countP {α : Type} [DecidableEq α] {m l : List α} (hm : m.Nodup) {p : α → Bool}
    (h : ∀ a ∈ m, a ∈ l ∧ p a = true) : m.length ≤ l.countP p := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hm]
  refine (Finset.card_le_card ?_).trans (List.toFinset_card_le _)
  intro a ha
  rw [List.mem_toFinset] at ha ⊢
  exact List.mem_filter.mpr (h a ha)

/-- **A letter has at most two neighbours.** -/
theorem nbrs_le_two {c : CExpr S} (hc : AllDeg ws c) {o : ℕ} {x y₁ y₂ y₃ : ℕ × ℕ}
    (h₁ : (x, y₁) ∈ joinsL ws c o ∨ (y₁, x) ∈ joinsL ws c o) (h₂ : (x, y₂) ∈ joinsL ws c o ∨ (y₂, x) ∈ joinsL ws c o)
    (h₃ : (x, y₃) ∈ joinsL ws c o ∨ (y₃, x) ∈ joinsL ws c o) (n₁ : y₁ ≠ x) (n₂ : y₂ ≠ x) (n₃ : y₃ ≠ x) :
    y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃ := by
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨d12, d13, d23⟩ := hne
  have hb := incid_le ws c o hc x
  unfold incid at hb
  have hor := countP_or_le (joinsL ws c o) (fun pr => decide (pr.1 = x)) (fun pr => decide (pr.2 = x))
  -- the three joins
  have pick : ∀ y, ((x, y) ∈ joinsL ws c o ∨ (y, x) ∈ joinsL ws c o) → y ≠ x →
      ∃ pr ∈ joinsL ws c o, (pr = (x, y) ∨ pr = (y, x)) := fun y h _ => by
    rcases h with h | h; exacts [⟨_, h, Or.inl rfl⟩, ⟨_, h, Or.inr rfl⟩]
  obtain ⟨p₁, m₁, e₁⟩ := pick y₁ h₁ n₁
  obtain ⟨p₂, m₂, e₂⟩ := pick y₂ h₂ n₂
  obtain ⟨p₃, m₃, e₃⟩ := pick y₃ h₃ n₃
  have other : ∀ (pr : (ℕ × ℕ) × (ℕ × ℕ)) (y : ℕ × ℕ), (pr = (x, y) ∨ pr = (y, x)) → y ≠ x →
      (if pr.1 = x then pr.2 else pr.1) = y := by
    rintro pr y (rfl | rfl) hy <;> simp [hy]
  have hnd : [p₁, p₂, p₃].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    refine ⟨⟨fun h => d12 ?_, fun h => d13 ?_⟩, fun h => d23 ?_⟩
    · rw [← other p₁ y₁ e₁ n₁, ← other p₂ y₂ e₂ n₂, h]
    · rw [← other p₁ y₁ e₁ n₁, ← other p₃ y₃ e₃ n₃, h]
    · rw [← other p₂ y₂ e₂ n₂, ← other p₃ y₃ e₃ n₃, h]
  have hsat : ∀ pr ∈ [p₁, p₂, p₃], pr ∈ joinsL ws c o ∧
      (decide (pr.1 = x) || decide (pr.2 = x)) = true := by
    intro pr hpr
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl | rfl
    · refine ⟨m₁, ?_⟩; rcases e₁ with rfl | rfl <;> simp
    · refine ⟨m₂, ?_⟩; rcases e₂ with rfl | rfl <;> simp
    · refine ⟨m₃, ?_⟩; rcases e₃ with rfl | rfl <;> simp
  have h3 := length_le_countP hnd hsat
  simp only [List.length_cons, List.length_singleton] at h3
  omega

/-- **No letter is joined to itself.** -/
theorem joins_ne : ∀ (c : CExpr S) (o : ℕ), AllDeg ws c → ∀ pr ∈ joinsL ws c o, pr.1 ≠ pr.2
  | .comp f g, o, hc, pr, h => by
      simp only [joinsL, List.mem_append] at h
      rcases h with (h | h) | h
      · exact joins_ne f o hc.1 pr h
      · exact joins_ne g _ hc.2 pr h
      · have h1 := List.of_mem_zip h
        have t1 := tgt_range ws f o _ h1.1
        have t2 := src_range ws g _ _ h1.2
        intro he; rw [he] at t1; omega
  | .tensor f g, o, hc, pr, h => by
      simp only [joinsL, List.mem_append] at h
      rcases h with h | h
      · exact joins_ne f o hc.1 pr h
      · exact joins_ne g _ hc.2 pr h
  | .read _, o, _, pr, h => by simp [joinsL] at h; subst h; simp
  | .select _, o, _, pr, h => by
      simp [joinsL] at h; obtain ⟨j, hj, rfl⟩ := h
      intro he; simp only [Prod.mk.injEq] at he; omega
  | .table _ s t, o, hc, pr, h => by
      simp [joinsL] at h; obtain ⟨j, hj, rfl⟩ := h
      have := (hc j hj).1
      simp; omega
  | .occ _, _, _, _, h | .identity _, _, _, _, h | .cup _, _, _, _, h | .cap _, _, _, _, h => by simp [joinsL] at h

/-- **A step joins the first letters of its two blocks**, in one order or the other. -/
theorem join_of_step {c : CExpr S} {Q : ℕ} {B B' : OccBlock} (h : ChainStep ws c Q B B')
    (hL : 0 < (ws.word Q).length) :
    (blockLetter ws Q B 0, blockLetter ws Q B' 0) ∈ joinsL ws c 0 ∨
      (blockLetter ws Q B' 0, blockLetter ws Q B 0) ∈ joinsL ws c 0 := by
  rcases h with ⟨l, s, t, hl, -, -, -, hj⟩ | ⟨T, Sr, hT, hk⟩
  · exact Or.inr (runJoins_mem ws c 0 (runJoins_of_leaf ws c 0 hl (hj 0 hL)))
  · obtain ⟨k, hx, hy⟩ := hk 0 hL
    obtain ⟨φ, hφ⟩ := runJoins_of_compPairs ws c 0 hT hx hy
    exact Or.inl (runJoins_mem ws c 0 hφ)

/-- **An occurrence has at most two neighbours** (by steps of chains, in either direction). -/
theorem blocks_deg2 {c : CExpr S} (hc : AllDeg ws c) {Q : ℕ} (hL : 0 < (ws.word Q).length)
    {v w₁ w₂ w₃ : OccBlock} (hv : OccAt ws c Q v) (h₁' : OccAt ws c Q w₁) (h₂' : OccAt ws c Q w₂)
    (h₃' : OccAt ws c Q w₃) (a₁ : ChainStep ws c Q v w₁ ∨ ChainStep ws c Q w₁ v)
    (a₂ : ChainStep ws c Q v w₂ ∨ ChainStep ws c Q w₂ v) (a₃ : ChainStep ws c Q v w₃ ∨ ChainStep ws c Q w₃ v) :
    w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃ := by
  have jn : ∀ w, (ChainStep ws c Q v w ∨ ChainStep ws c Q w v) →
      (blockLetter ws Q v 0, blockLetter ws Q w 0) ∈ joinsL ws c 0 ∨
        (blockLetter ws Q w 0, blockLetter ws Q v 0) ∈ joinsL ws c 0 := by
    intro w hw
    rcases hw with hw | hw
    · exact join_of_step ws hw hL
    · exact (join_of_step ws hw hL).symm
  have ne : ∀ w, OccAt ws c Q w → (ChainStep ws c Q v w ∨ ChainStep ws c Q w v) →
      blockLetter ws Q w 0 ≠ blockLetter ws Q v 0 := by
    intro w hw hvw he
    rcases jn w hvw with h | h
    · exact joins_ne ws c 0 hc _ h (by simp [he])
    · exact joins_ne ws c 0 hc _ h (by simp [he])
  rcases nbrs_le_two ws hc (jn w₁ a₁) (jn w₂ a₂) (jn w₃ a₃) (ne w₁ h₁' a₁) (ne w₂ h₂' a₂) (ne w₃ h₃' a₃)
    with e | e | e
  · exact Or.inl (blockLetter_zero_inj hL h₁' h₂' e)
  · exact Or.inr (Or.inl (blockLetter_zero_inj hL h₁' h₃' e))
  · exact Or.inr (Or.inr (blockLetter_zero_inj hL h₂' h₃' e))

end Deg

end SymPlGH.Paper.Section14Record
