module

public import SymPlGH.Paper.Section14RecordPlusRunsChainEnds
public import SymPlGH.Paper.Section14RecordPlusRunsStarts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameWords

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

theorem lettersAt_map_fst (o m : ℕ) (b : Bool) : (lettersAt o m b).map Prod.fst = Span.letters (o, 0, m, false) := by
  simp [lettersAt, Span.letters, Function.comp_def]

theorem lettersAt_rev_map_fst (o m : ℕ) (b : Bool) :
    (lettersAt o m b).reverse.map Prod.fst = Span.letters (o, 0, m, true) := by
  apply List.ext_getElem
  · simp [lettersAt, Span.letters]
  · intro i h1 h2
    simp [lettersAt, Span.letters, List.getElem_reverse]

section Spans

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

theorem runSrc_fst : ∀ (c : CExpr S) (o : ℕ), (runSrc ws c o).map Prod.fst = spansLetters (spanSrc ws c o) := by
  intro c
  induction c with
  | comp f g ihf _ => intro o; simp only [runSrc, spanSrc]; exact ihf o
  | tensor f g ihf ihg => intro o; simp only [runSrc, spanSrc, List.map_append, spansLetters, List.flatMap_append]; rw [ihf, ihg]; rfl
  | cap w => intro o; simp only [runSrc, spanSrc, List.map_append, spansLetters, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [lettersAt_map_fst, lettersAt_rev_map_fst]
  | cup w => intro o; simp [runSrc, spanSrc, spansLetters]
  | _ => intro o; simp only [runSrc, spanSrc, spansLetters, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [lettersAt_map_fst]

theorem runTgt_fst : ∀ (c : CExpr S) (o : ℕ), (runTgt ws c o).map Prod.fst = spansLetters (spanTgt ws c o) := by
  intro c
  induction c with
  | comp f g _ ihg => intro o; simp only [runTgt, spanTgt]; exact ihg _
  | tensor f g ihf ihg => intro o; simp only [runTgt, spanTgt, List.map_append, spansLetters, List.flatMap_append]; rw [ihf, ihg]; rfl
  | cup w => intro o; simp only [runTgt, spanTgt, List.map_append, spansLetters, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [lettersAt_map_fst, lettersAt_rev_map_fst]
  | cap w => intro o; simp [runTgt, spanTgt, spansLetters]
  | identity w => intro o; simp only [runTgt, spanTgt, spansLetters, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [lettersAt_map_fst]
  | _ => intro o; simp [runTgt, spanTgt, spansLetters, Span.letters, Function.comp_def]

theorem compPairs_eq : ∀ (c : CExpr S) (o : ℕ),
    compPairs ws c o = (compPairsS ws c o).map fun pr => (spansLetters pr.1, spansLetters pr.2) := by
  intro c
  induction c with
  | comp f g ihf ihg => intro o; simp only [compPairs, compPairsS, List.map_cons, List.map_append]; rw [ihf, ihg, runTgt_fst, runSrc_fst]
  | tensor f g ihf ihg => intro o; simp only [compPairs, compPairsS, List.map_append]; rw [ihf, ihg]
  | _ => intro o; simp [compPairs, compPairsS]

/-! ## The places of a letter in a list of spans -/

/-- The spans of a list, each with the place of its first letter, the first span at the place `β`. -/
def spanBases : List Span → ℕ → List (ℕ × Span)
  | [], _ => []
  | sp :: l, β => (β, sp) :: spanBases l (β + sp.2.2.1)

/-- The letter `x` stands in the span `sp`. -/
def InSpan (sp : Span) (x : ℕ × ℕ) : Prop := sp.1 = x.1 ∧ sp.2.1 ≤ x.2 ∧ x.2 < sp.2.1 + sp.2.2.1

/-- The place of the letter `i` of the leaf in the span `sp`. -/
def spanLoc (sp : Span) (i : ℕ) : ℕ := if sp.2.2.2 then sp.2.1 + sp.2.2.1 - 1 - i else i - sp.2.1

theorem length_span_letters (sp : Span) : sp.letters.length = sp.2.2.1 := by simp [Span.letters]

theorem spanBases_snd : ∀ (l : List Span) (β : ℕ), (spanBases l β).map Prod.snd = l
  | [], _ => rfl
  | sp :: l, β => by simp [spanBases, spanBases_snd l]

theorem mem_posIn_bases : ∀ (l : List Span) (β : ℕ) (x : ℕ × ℕ) (k : ℕ),
    k ∈ (posIn l x).map (· + β) ↔ ∃ q ∈ spanBases l β, InSpan q.2 x ∧ k = q.1 + spanLoc q.2 x.2
  | [], _, _, _ => by simp [posIn, spanBases]
  | sp :: l, β, x, k => by
      have ih := mem_posIn_bases l (β + sp.2.2.1) x k
      have hc : ((posIn l x).map (· + sp.2.2.1)).map (· + β) = (posIn l x).map (· + (β + sp.2.2.1)) := by
        simp only [List.map_map]; congr 1; funext y; simp only [Function.comp_apply]; omega
      simp only [posIn, List.map_append, hc, List.mem_append, ih, spanBases, List.mem_cons, exists_eq_or_imp]
      apply or_congr_left
      by_cases h : sp.1 = x.1 ∧ sp.2.1 ≤ x.2 ∧ x.2 < sp.2.1 + sp.2.2.1
      · simp only [h, and_self, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton, InSpan, spanLoc,
          true_and]
        omega
      · simp only [h, ↓reduceIte, List.map_nil, List.not_mem_nil, InSpan, false_and]

/-- **The places of a letter in a list of spans**. -/
theorem mem_posIn (l : List Span) (x : ℕ × ℕ) (k : ℕ) : k ∈ posIn l x ↔ (spansLetters l)[k]? = some x := by
  induction l generalizing k with
  | nil => simp [posIn, spansLetters]
  | cons sp l ih =>
      have hs : spansLetters (sp :: l) = sp.letters ++ spansLetters l := by simp [spansLetters]
      obtain ⟨v, a, m, rv⟩ := sp
      rw [hs, List.getElem?_append, length_span_letters]
      simp only [posIn, List.mem_append, List.mem_map]
      by_cases hk : k < m
      · simp only [hk, ↓reduceIte, Span.letters, List.getElem?_map, List.getElem?_range, Option.map_some,
          Option.some.injEq]
        have h2 : ¬ ∃ a, a ∈ posIn l x ∧ a + m = k := by rintro ⟨a, -, rfl⟩; omega
        simp only [h2, or_false]
        obtain ⟨x1, x2⟩ := x
        split_ifs with h <;> cases rv <;> simp_all <;> omega
      · simp only [hk, ↓reduceIte]
        rw [← ih]
        have h1 : k ∉ (if v = x.1 ∧ a ≤ x.2 ∧ x.2 < a + m then [if rv then a + m - 1 - x.2 else x.2 - a] else []) := by
          split_ifs <;> simp <;> omega
        simp only [h1, false_or]
        constructor
        · rintro ⟨b, hb, rfl⟩; simpa using hb
        · intro h; exact ⟨k - m, h, by omega⟩

theorem mem_posIn_iff (l : List Span) (x : ℕ × ℕ) (k : ℕ) :
    k ∈ posIn l x ↔ ∃ q ∈ spanBases l 0, InSpan q.2 x ∧ k = q.1 + spanLoc q.2 x.2 := by
  rw [← mem_posIn_bases]; simp

/-! ## Five letters decide a band -/

/-- The letter `p` of a block of `L` letters (as `blockLetter`). -/
def occLetterAt (L : ℕ) (B : OccBlock) (p : ℕ) : ℕ × ℕ :=
  (B.leaf, B.port + if B.rev then B.off + L - 1 - p else B.off + p)

theorem blockLetter_eq_occLetterAt (ws : WordProgram) (Q : ℕ) (B : OccBlock) :
    blockLetter ws Q B = occLetterAt (ws.word Q).length B := rfl

/-- **A block lies in or outside every span of its leaf**. -/
def BlockFits (l : List Span) (L : ℕ) (B : OccBlock) : Prop :=
  ∀ sp ∈ l, sp.1 = B.leaf → (sp.2.1 ≤ B.port + B.off ∧ B.port + B.off + L ≤ sp.2.1 + sp.2.2.1) ∨
    (B.port + B.off + L ≤ sp.2.1 ∨ sp.2.1 + sp.2.2.1 ≤ B.port + B.off)

theorem length_filter_spanBases (l : List Span) (β v : ℕ) :
    ((spanBases l β).filter fun q => q.2.1 = v).length = (l.filter fun sp => sp.1 = v).length := by
  conv_rhs => rw [← spanBases_snd l β]
  rw [List.filter_map, List.length_map]
  rfl

theorem mem_spanBases {l : List Span} {β : ℕ} {q : ℕ × Span} (h : q ∈ spanBases l β) : q.2 ∈ l := by
  rw [← spanBases_snd l β]; exact List.mem_map_of_mem h

/-- Two places along one pair of spans, agreeing at two letters, agree at every letter. -/
theorem band_two_points (L : ℕ) (B B' : OccBlock) (q q' : ℕ × Span)
    (hq : (q.2.2.1 ≤ B.port + B.off ∧ B.port + B.off + L ≤ q.2.2.1 + q.2.2.2.1))
    (hq' : (q'.2.2.1 ≤ B'.port + B'.off ∧ B'.port + B'.off + L ≤ q'.2.2.1 + q'.2.2.2.1))
    {p₁ p₂ : ℕ} (h₁ : p₁ < L) (h₂ : p₂ < L) (hne : p₁ ≠ p₂)
    (e₁ : q.1 + spanLoc q.2 (occLetterAt L B p₁).2 = q'.1 + spanLoc q'.2 (occLetterAt L B' p₁).2)
    (e₂ : q.1 + spanLoc q.2 (occLetterAt L B p₂).2 = q'.1 + spanLoc q'.2 (occLetterAt L B' p₂).2)
    {p : ℕ} (hp : p < L) :
    q.1 + spanLoc q.2 (occLetterAt L B p).2 = q'.1 + spanLoc q'.2 (occLetterAt L B' p).2 := by
  obtain ⟨β, v, a, m, rv⟩ := q
  obtain ⟨β', v', a', m', rv'⟩ := q'
  obtain ⟨bl, bp, bo, br⟩ := B
  obtain ⟨bl', bp', bo', br'⟩ := B'
  simp only [spanLoc, occLetterAt] at *
  cases rv <;> cases rv' <;> cases br <;> cases br' <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega

theorem inSpan_blk {sp : Span} {L : ℕ} {B : OccBlock}
    (h : sp.1 = B.leaf → (sp.2.1 ≤ B.port + B.off ∧ B.port + B.off + L ≤ sp.2.1 + sp.2.2.1) ∨
      (B.port + B.off + L ≤ sp.2.1 ∨ sp.2.1 + sp.2.2.1 ≤ B.port + B.off))
    {p₁ : ℕ} (h₁ : p₁ < L) (hin : InSpan sp (occLetterAt L B p₁)) :
    (sp.2.1 ≤ B.port + B.off ∧ B.port + B.off + L ≤ sp.2.1 + sp.2.2.1) ∧ ∀ p < L, InSpan sp (occLetterAt L B p) := by
  obtain ⟨v, a, m, rv⟩ := sp
  obtain ⟨bl, bp, bo, br⟩ := B
  simp only [InSpan, occLetterAt] at *
  have h' := h hin.1
  have hc : a ≤ bp + bo ∧ bp + bo + L ≤ a + m := by cases br <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega
  refine ⟨hc, fun p hp => ⟨hin.1, ?_⟩⟩
  cases br <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- **Five letters decide a band** (the test of `bandAt`): when every span of the two leaves either holds the whole
block or none of it, and each leaf has at most two spans on each side, a common place for each of the first five
letters (all letters of a shorter block) gives a common place for every letter. -/
theorem band_five (Ts Ss : List Span) (L : ℕ) (B B' : OccBlock) (hT : BlockFits Ts L B) (hS : BlockFits Ss L B')
    (hT2 : (Ts.filter fun sp => sp.1 = B.leaf).length ≤ 2) (hS2 : (Ss.filter fun sp => sp.1 = B'.leaf).length ≤ 2)
    (h5 : ∀ p < min 5 L, ∃ k, k ∈ posIn Ts (occLetterAt L B p) ∧ k ∈ posIn Ss (occLetterAt L B' p)) :
    ∀ p < L, ∃ k, k ∈ posIn Ts (occLetterAt L B p) ∧ k ∈ posIn Ss (occLetterAt L B' p) := by
  classical
  intro p hp
  by_cases hL : L ≤ 5
  · exact h5 p (by omega)
  set A := (spanBases Ts 0).filter fun q => q.2.1 = B.leaf
  set A' := (spanBases Ss 0).filter fun q => q.2.1 = B'.leaf
  have hpair : ∀ p', p' < 5 → ∃ qq : (ℕ × Span) × (ℕ × Span), qq ∈ A ×ˢ A' ∧ InSpan qq.1.2 (occLetterAt L B p') ∧
      InSpan qq.2.2 (occLetterAt L B' p') ∧ qq.1.1 + spanLoc qq.1.2 (occLetterAt L B p').2 = qq.2.1 + spanLoc qq.2.2 (occLetterAt L B' p').2 := by
    intro p' hp'
    obtain ⟨k, hk, hk'⟩ := h5 p' (by omega)
    obtain ⟨q, hq, hin, rfl⟩ := (mem_posIn_iff _ _ _).mp hk
    obtain ⟨q', hq', hin', e⟩ := (mem_posIn_iff _ _ _).mp hk'
    refine ⟨(q, q'), ?_, hin, hin', e⟩
    rw [List.mem_product]
    exact ⟨List.mem_filter.mpr ⟨hq, by simpa [occLetterAt] using hin.1⟩, List.mem_filter.mpr ⟨hq', by simpa [occLetterAt] using hin'.1⟩⟩
  choose! g hg using hpair
  have hcard : (List.toFinset (A ×ˢ A')).card < (Finset.range 5).card := by
    have h1 := List.toFinset_card_le (A ×ˢ A')
    rw [List.length_product] at h1
    have hA : A.length ≤ 2 := by rw [length_filter_spanBases]; exact hT2
    have hA' : A'.length ≤ 2 := by rw [length_filter_spanBases]; exact hS2
    have : A.length * A'.length ≤ 4 := by nlinarith
    simp only [Finset.card_range]; omega
  obtain ⟨p₁, hp₁, p₂, hp₂, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := g) (fun p' hp' => List.mem_toFinset.mpr (hg p' (Finset.mem_range.mp hp')).1)
  rw [Finset.mem_range] at hp₁ hp₂
  obtain ⟨hm₁, hin₁, hin₁', e₁⟩ := hg p₁ hp₁
  obtain ⟨-, hin₂, hin₂', e₂⟩ := hg p₂ hp₂
  rw [← heq] at hin₂ hin₂' e₂
  rw [List.mem_product] at hm₁
  have hqT := mem_spanBases (List.mem_filter.mp hm₁.1).1
  have hqS := mem_spanBases (List.mem_filter.mp hm₁.2).1
  obtain ⟨hc, hall⟩ := inSpan_blk (hT _ hqT) (by omega : p₁ < L) hin₁
  obtain ⟨hc', hall'⟩ := inSpan_blk (hS _ hqS) (by omega : p₁ < L) hin₁'
  refine ⟨(g p₁).1.1 + spanLoc (g p₁).1.2 (occLetterAt L B p).2, (mem_posIn_iff _ _ _).mpr
    ⟨(g p₁).1, (List.mem_filter.mp hm₁.1).1, hall p hp, rfl⟩, (mem_posIn_iff _ _ _).mpr
    ⟨(g p₁).2, (List.mem_filter.mp hm₁.2).1, hall' p hp, ?_⟩⟩
  exact band_two_points L B B' (g p₁).1 (g p₁).2 hc hc' (by omega : p₁ < L) (by omega : p₂ < L) hne e₁ e₂ hp

/-! ## The spans of the leaves -/

theorem spanTgt_leaf : ∀ (c : CExpr S) (o : ℕ) {sp : Span}, sp ∈ spanTgt ws c o →
    ∃ e ∈ leavesFrom c o, sp.1 = e.1 ∧ sp ∈ spanTgt ws e.2 e.1 := by
  intro c
  induction c with
  | comp f g _ ihg =>
      intro o sp h
      obtain ⟨e, he, h1, h2⟩ := ihg _ h
      exact ⟨e, by simp only [leavesFrom, List.mem_append]; exact Or.inr he, h1, h2⟩
  | tensor f g ihf ihg =>
      intro o sp h
      simp only [spanTgt, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨e, he, h1, h2⟩ := ihf _ h
        exact ⟨e, by simp only [leavesFrom, List.mem_append]; exact Or.inl he, h1, h2⟩
      · obtain ⟨e, he, h1, h2⟩ := ihg _ h
        exact ⟨e, by simp only [leavesFrom, List.mem_append]; exact Or.inr he, h1, h2⟩
  | cap w => intro o sp h; simp [spanTgt] at h
  | cup w => intro o sp h; refine ⟨(o, .cup w), by simp [leavesFrom], ?_, h⟩; simp [spanTgt] at h; rcases h with rfl | rfl <;> rfl
  | _ => intro o sp h; refine ⟨(o, _), by simp [leavesFrom], ?_, h⟩; simp [spanTgt] at h; subst h; rfl

theorem spanSrc_leaf : ∀ (c : CExpr S) (o : ℕ) {sp : Span}, sp ∈ spanSrc ws c o →
    ∃ e ∈ leavesFrom c o, sp.1 = e.1 ∧ sp ∈ spanSrc ws e.2 e.1 := by
  intro c
  induction c with
  | comp f g ihf _ =>
      intro o sp h
      obtain ⟨e, he, h1, h2⟩ := ihf _ h
      exact ⟨e, by simp only [leavesFrom, List.mem_append]; exact Or.inl he, h1, h2⟩
  | tensor f g ihf ihg =>
      intro o sp h
      simp only [spanSrc, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨e, he, h1, h2⟩ := ihf _ h
        exact ⟨e, by simp only [leavesFrom, List.mem_append]; exact Or.inl he, h1, h2⟩
      · obtain ⟨e, he, h1, h2⟩ := ihg _ h
        exact ⟨e, by simp only [leavesFrom, List.mem_append]; exact Or.inr he, h1, h2⟩
  | cup w => intro o sp h; simp [spanSrc] at h
  | cap w => intro o sp h; refine ⟨(o, .cap w), by simp [leavesFrom], ?_, h⟩; simp [spanSrc] at h; rcases h with rfl | rfl <;> rfl
  | _ => intro o sp h; refine ⟨(o, _), by simp [leavesFrom], ?_, h⟩; simp [spanSrc] at h; subst h; rfl

theorem leavesFrom_fst_bounds : ∀ (c : CExpr S) (o : ℕ) {e : ℕ × CExpr S}, e ∈ leavesFrom c o →
    o ≤ e.1 ∧ e.1 < o + leafCount c := by
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro o e h
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · have := ihf o h; simp only [leafCount]; omega
      · have := ihg _ h; simp only [leafCount]; omega
  | tensor f g ihf ihg =>
      intro o e h
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · have := ihf o h; simp only [leafCount]; omega
      · have := ihg _ h; simp only [leafCount]; omega
  | _ => intro o e h; simp [leavesFrom] at h; subst h; simp [leafCount]

theorem spanTgt_count : ∀ (c : CExpr S) (o v : ℕ), ((spanTgt ws c o).filter fun sp => sp.1 = v).length ≤ 2 := by
  intro c
  induction c with
  | comp f g _ ihg => intro o v; exact ihg _ v
  | tensor f g ihf ihg =>
      intro o v
      simp only [spanTgt, List.filter_append, List.length_append]
      by_cases hv : v < o + leafCount f
      · have : ((spanTgt ws g (o + leafCount f)).filter fun sp => sp.1 = v) = [] := by
          rw [List.filter_eq_nil_iff]
          intro sp hsp
          obtain ⟨e, he, h1, -⟩ := spanTgt_leaf ws g _ hsp
          have := leavesFrom_fst_bounds g _ he
          simp only [decide_eq_true_eq]; omega
        rw [this]; simpa using ihf o v
      · have : ((spanTgt ws f o).filter fun sp => sp.1 = v) = [] := by
          rw [List.filter_eq_nil_iff]
          intro sp hsp
          obtain ⟨e, he, h1, -⟩ := spanTgt_leaf ws f _ hsp
          have := leavesFrom_fst_bounds f _ he
          simp only [decide_eq_true_eq]; omega
        rw [this]; simpa using ihg _ v
  | _ => intro o v; exact (List.length_filter_le _ _).trans (by simp [spanTgt])

theorem spanSrc_count : ∀ (c : CExpr S) (o v : ℕ), ((spanSrc ws c o).filter fun sp => sp.1 = v).length ≤ 2 := by
  intro c
  induction c with
  | comp f g ihf _ => intro o v; exact ihf o v
  | tensor f g ihf ihg =>
      intro o v
      simp only [spanSrc, List.filter_append, List.length_append]
      by_cases hv : v < o + leafCount f
      · have : ((spanSrc ws g (o + leafCount f)).filter fun sp => sp.1 = v) = [] := by
          rw [List.filter_eq_nil_iff]
          intro sp hsp
          obtain ⟨e, he, h1, -⟩ := spanSrc_leaf ws g _ hsp
          have := leavesFrom_fst_bounds g _ he
          simp only [decide_eq_true_eq]; omega
        rw [this]; simpa using ihf o v
      · have : ((spanSrc ws f o).filter fun sp => sp.1 = v) = [] := by
          rw [List.filter_eq_nil_iff]
          intro sp hsp
          obtain ⟨e, he, h1, -⟩ := spanSrc_leaf ws f _ hsp
          have := leavesFrom_fst_bounds f _ he
          simp only [decide_eq_true_eq]; omega
        rw [this]; simpa using ihg _ v
  | _ => intro o v; exact (List.length_filter_le _ _).trans (by simp [spanSrc])

theorem compPairsS_mem : ∀ (c : CExpr S) (o : ℕ) {Ts Ss : List Span}, (Ts, Ss) ∈ compPairsS ws c o →
    ∃ f o₁ g o₂, Ts = spanTgt ws f o₁ ∧ Ss = spanSrc ws g o₂ ∧ (∀ e ∈ leavesFrom f o₁, e ∈ leavesFrom c o) ∧
      (∀ e ∈ leavesFrom g o₂, e ∈ leavesFrom c o) := by
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro o Ts Ss h
      simp only [compPairsS, List.mem_cons, List.mem_append, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h | h
      · exact ⟨f, o, g, _, rfl, rfl, fun e he => by simp [leavesFrom, he], fun e he => by simp [leavesFrom, he]⟩
      · obtain ⟨f', o₁, g', o₂, h1, h2, h3, h4⟩ := ihf o h
        exact ⟨f', o₁, g', o₂, h1, h2, fun e he => by simp [leavesFrom, h3 e he],
          fun e he => by simp [leavesFrom, h4 e he]⟩
      · obtain ⟨f', o₁, g', o₂, h1, h2, h3, h4⟩ := ihg _ h
        exact ⟨f', o₁, g', o₂, h1, h2, fun e he => by simp [leavesFrom, h3 e he],
          fun e he => by simp [leavesFrom, h4 e he]⟩
  | tensor f g ihf ihg =>
      intro o Ts Ss h
      simp only [compPairsS, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨f', o₁, g', o₂, h1, h2, h3, h4⟩ := ihf o h
        exact ⟨f', o₁, g', o₂, h1, h2, fun e he => by simp [leavesFrom, h3 e he],
          fun e he => by simp [leavesFrom, h4 e he]⟩
      · obtain ⟨f', o₁, g', o₂, h1, h2, h3, h4⟩ := ihg _ h
        exact ⟨f', o₁, g', o₂, h1, h2, fun e he => by simp [leavesFrom, h3 e he],
          fun e he => by simp [leavesFrom, h4 e he]⟩
  | _ => intro o Ts Ss h; simp [compPairsS] at h

/-! ## An occurrence lies inside its port -/

theorem dualWord_length_same (w : Word) : (WordNode.dualWord w).length = w.length := by
  simp [WordNode.dualWord]

/-- **An occurrence of `Q` lies inside the word of `P`** (for every program). -/
theorem subOcc_le_length (Q : ℕ) : ∀ (fuel P : ℕ) (kd : ℕ × Bool), kd ∈ subOcc ws Q fuel P →
    kd.1 + (ws.word Q).length ≤ (ws.word P).length
  | 0, _, _, h => by simp [subOcc] at h
  | fuel + 1, P, kd, h => by
      simp only [subOcc, List.mem_append] at h
      rcases h with h | h
      · split at h
        · subst P; simp at h; subst h; simp
        · simp at h
      · rw [word_eq_readBefore ws P]
        split at h
        · rename_i a b hab
          rw [hab]
          simp only [WordNode.read, List.length_append]
          simp only [List.mem_append] at h
          rcases h with h | h
          · split at h
            · rename_i ha; have := subOcc_le_length Q fuel a kd h; simp only [ha, ↓reduceIte]; omega
            · simp at h
          · split at h
            · rename_i hb
              obtain ⟨kd', h', rfl⟩ := List.mem_map.mp h
              have := subOcc_le_length Q fuel b kd' h'
              simp only [hb, ↓reduceIte]
              split <;> simp <;> omega
            · simp at h
        · rename_i a hd
          rw [hd]
          simp only [WordNode.read, dualWord_length_same]
          split at h
          · rename_i ha
            obtain ⟨kd', h', rfl⟩ := List.mem_map.mp h
            have := subOcc_le_length Q fuel a kd' h'
            simp only [ha, ↓reduceIte]; omega
          · simp at h
        · simp at h

theorem portWordAt_length (p : ℕ × Bool) : (portWordAt ws p).length = (ws.word p.1).length := by
  unfold portWordAt; split <;> simp [dualWord_length_same]

theorem portOccs_le_length (Q : ℕ) (p : ℕ × Bool) (kd : ℕ × Bool) (h : kd ∈ portOccs ws Q p) :
    kd.1 + (ws.word Q).length ≤ (portWordAt ws p).length := by
  rw [portWordAt_length]
  simp only [portOccs, List.mem_map] at h
  obtain ⟨k, hk, rfl⟩ := h
  have := subOcc_le_length ws Q _ _ k hk
  by_cases hp : p.2 <;> simp [hp] <;> omega

/-- The leaf of an occurrence, with its port and the bound of the occurrence in the port. -/
theorem occAt_bound {c : CExpr S} {Q : ℕ} {B : OccBlock} (hB : OccAt ws c Q B) :
    ∃ e ∈ leavesFrom c 0, e.1 = B.leaf ∧ ∃ bp ∈ leafPorts ws e.2, bp.1 = B.port ∧
      B.off + (ws.word Q).length ≤ (portWordAt ws bp.2).length := by
  obtain ⟨e, he, h1, bp, hbp, h2, hkd⟩ := hB
  exact ⟨e, he, h1, bp, hbp, h2, portOccs_le_length ws Q bp.2 _ hkd⟩

theorem leaf_fitsTgt : ∀ (d : CExpr S) (o : ℕ) (bp : ℕ × (ℕ × Bool)), bp ∈ leafPorts ws d → ∀ (off L : ℕ),
    off + L ≤ (portWordAt ws bp.2).length → ∀ sp ∈ spanTgt ws d o,
      (sp.2.1 ≤ bp.1 + off ∧ bp.1 + off + L ≤ sp.2.1 + sp.2.2.1) ∨ (bp.1 + off + L ≤ sp.2.1 ∨ sp.2.1 + sp.2.2.1 ≤ bp.1 + off) := by
  intro d o bp hbp off L hb sp hsp
  cases d <;> simp only [leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp <;>
    simp only [spanTgt, List.mem_cons, List.not_mem_nil, or_false] at hsp
  all_goals (rcases hbp with rfl | rfl <;> rcases hsp with rfl | rfl <;> simp only at hb ⊢ <;> omega)

theorem leaf_fitsSrc : ∀ (d : CExpr S) (o : ℕ) (bp : ℕ × (ℕ × Bool)), bp ∈ leafPorts ws d → ∀ (off L : ℕ),
    off + L ≤ (portWordAt ws bp.2).length → ∀ sp ∈ spanSrc ws d o,
      (sp.2.1 ≤ bp.1 + off ∧ bp.1 + off + L ≤ sp.2.1 + sp.2.2.1) ∨ (bp.1 + off + L ≤ sp.2.1 ∨ sp.2.1 + sp.2.2.1 ≤ bp.1 + off) := by
  intro d o bp hbp off L hb sp hsp
  cases d <;> simp only [leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp <;>
    simp only [spanSrc, List.mem_cons, List.not_mem_nil, or_false] at hsp
  all_goals (rcases hbp with rfl | rfl <;> rcases hsp with rfl | rfl <;> simp only at hb ⊢ <;> omega)

/-! ## The band test is exact -/

theorem fitsTgt {c : CExpr S} {Q : ℕ} {B : OccBlock} {Ts Ss : List Span} (hT : (Ts, Ss) ∈ compPairsS ws c 0)
    (hB : OccAt ws c Q B) : BlockFits Ts (ws.word Q).length B ∧ (Ts.filter fun sp => sp.1 = B.leaf).length ≤ 2 := by
  obtain ⟨f, o₁, g, o₂, rfl, rfl, h3, -⟩ := compPairsS_mem ws c 0 hT
  refine ⟨fun sp hsp hl => ?_, spanTgt_count ws f o₁ _⟩
  obtain ⟨e', he', h1, h2⟩ := spanTgt_leaf ws f o₁ hsp
  obtain ⟨e, he, he1, bp, hbp, hbp1, hb⟩ := occAt_bound ws hB
  have hee : e' = e := leavesFrom_eq_of_fst (h3 e' he') he (by rw [← h1, hl, he1])
  subst hee
  have := leaf_fitsTgt ws e'.2 e'.1 bp hbp B.off _ hb sp h2
  rw [hbp1] at this; exact this

theorem fitsSrc {c : CExpr S} {Q : ℕ} {B : OccBlock} {Ts Ss : List Span} (hT : (Ts, Ss) ∈ compPairsS ws c 0)
    (hB : OccAt ws c Q B) : BlockFits Ss (ws.word Q).length B ∧ (Ss.filter fun sp => sp.1 = B.leaf).length ≤ 2 := by
  obtain ⟨f, o₁, g, o₂, rfl, rfl, -, h4⟩ := compPairsS_mem ws c 0 hT
  refine ⟨fun sp hsp hl => ?_, spanSrc_count ws g o₂ _⟩
  obtain ⟨e', he', h1, h2⟩ := spanSrc_leaf ws g o₂ hsp
  obtain ⟨e, he, he1, bp, hbp, hbp1, hb⟩ := occAt_bound ws hB
  have hee : e' = e := leavesFrom_eq_of_fst (h4 e' he') he (by rw [← h1, hl, he1])
  subst hee
  have := leaf_fitsSrc ws e'.2 e'.1 bp hbp B.off _ hb sp h2
  rw [hbp1] at this; exact this

/-- **A band found by `bandAt` is a band** (five-letter lemma): at a composite, a successful test gives a common place
for every letter of the two occurrences, and the returned place is that of the letter `0`. -/
theorem bandAt_sound {c : CExpr S} {Q : ℕ} {B B' : OccBlock} {Ts Ss : List Span} {k : ℕ}
    (hT : (Ts, Ss) ∈ compPairsS ws c 0) (hB : OccAt ws c Q B) (hB' : OccAt ws c Q B')
    (h : bandAt Ts Ss (ws.word Q).length (blockLetter ws Q B) (blockLetter ws Q B') = some k) :
    (spansLetters Ts)[k]? = some (blockLetter ws Q B 0) ∧ (spansLetters Ss)[k]? = some (blockLetter ws Q B' 0) ∧
      ∀ p < (ws.word Q).length, ∃ kp : ℕ, (spansLetters Ts)[kp]? = some (blockLetter ws Q B p) ∧
        (spansLetters Ss)[kp]? = some (blockLetter ws Q B' p) := by
  unfold bandAt at h
  split_ifs at h with hall
  have hk1 := List.mem_of_find?_eq_some h
  have hk2 := List.find?_some h
  simp only [decide_eq_true_eq] at hk2
  refine ⟨(mem_posIn _ _ _).mp hk1, (mem_posIn _ _ _).mp hk2, ?_⟩
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true, decide_eq_true_eq] at hall
  obtain ⟨hf, hc⟩ := fitsTgt ws hT hB
  obtain ⟨hf', hc'⟩ := fitsSrc ws hT hB'
  rw [blockLetter_eq_occLetterAt] at hall ⊢
  have := band_five Ts Ss _ B B' hf hf' hc hc' hall
  intro p hp
  obtain ⟨kp, h1, h2⟩ := this p hp
  exact ⟨kp, (mem_posIn _ _ _).mp h1, (mem_posIn _ _ _).mp h2⟩

/-- **A band passes the test of `bandAt`**. -/
theorem bandAt_ne_none (Ts Ss : List Span) (L : ℕ) (x y : ℕ → ℕ × ℕ) (hL : 0 < L)
    (h : ∀ p < L, ∃ kp : ℕ, (spansLetters Ts)[kp]? = some (x p) ∧ (spansLetters Ss)[kp]? = some (y p)) :
    bandAt Ts Ss L x y ≠ none := by
  unfold bandAt
  rw [ite_eq_left]
  · intro hn
    rw [List.find?_eq_none] at hn
    obtain ⟨k, h1, h2⟩ := h 0 hL
    exact hn k ((mem_posIn _ _ _).mpr h1) (by simpa using (mem_posIn _ _ _).mpr h2)
  · simp only [List.all_eq_true, List.mem_range, List.any_eq_true, decide_eq_true_eq]
    intro p hp
    obtain ⟨k, h1, h2⟩ := h p (by omega)
    exact ⟨k, (mem_posIn _ _ _).mpr h1, (mem_posIn _ _ _).mpr h2⟩

end Spans

/-! ## Two letters decide a crossing -/

/-- Slope `1` on the first `L` arguments. -/
def SlopeUp (u : ℕ → ℕ) (L : ℕ) : Prop := ∀ p q, p < L → q < L → u p + q = u q + p

/-- Slope `-1` on the first `L` arguments. -/
def SlopeDown (u : ℕ → ℕ) (L : ℕ) : Prop := ∀ p q, p < L → q < L → u p + p = u q + q

theorem slope_of_rev (r : Bool) (a L : ℕ) :
    SlopeUp (fun p => if r then a + L - 1 - p else a + p) L ∨ SlopeDown (fun p => if r then a + L - 1 - p else a + p) L := by
  cases r
  · left; intro p q hp hq; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · right; intro p q hp hq; simp only [↓reduceIte]; omega

theorem mod_extend (m L c : ℕ) (u v : ℕ → ℕ) (hm : 0 < m) (hL : 3 ≤ L) (hu : SlopeUp u L ∨ SlopeDown u L)
    (hv : SlopeUp v L ∨ SlopeDown v L) (hb : ∀ p < L, u p < m) (h0 : u 0 = (v 0 + c) % m)
    (h1 : u 1 = (v 1 + c) % m) : ∀ p < L, u p = (v p + c) % m := by
  intro p hp
  have key : u p ≡ v p + c [MOD m] → u p = (v p + c) % m := fun h => by
    unfold Nat.ModEq at h; rwa [Nat.mod_eq_of_lt (hb p hp)] at h
  have e0 : u 0 ≡ v 0 + c [MOD m] := by unfold Nat.ModEq; rw [Nat.mod_eq_of_lt (hb 0 (by omega))]; exact h0
  have e1 : u 1 ≡ v 1 + c [MOD m] := by unfold Nat.ModEq; rw [Nat.mod_eq_of_lt (hb 1 (by omega))]; exact h1
  have two : ∀ w, ¬ (w + 2 ≡ w [MOD m]) := by
    intro w h
    have h2 : 2 ≡ 0 [MOD m] := Nat.ModEq.add_left_cancel' w (by simpa using h)
    have hLm : L ≤ m := by
      have := hb 0 (by omega); have := hb (L - 1) (by omega)
      rcases hu with hu | hu
      · have := hu (L - 1) 0 (by omega) (by omega); omega
      · have := hu (L - 1) 0 (by omega) (by omega); omega
    unfold Nat.ModEq at h2
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h2
    omega
  apply key
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · have := e0.add_right p
    have a1 := hu p 0 hp (by omega); have a2 := hv p 0 hp (by omega)
    rw [show u p = u 0 + p by omega, show v p + c = v 0 + c + p by omega]; exact this
  · exfalso
    have a1 := hu 1 0 (by omega) (by omega); have a2 := hv 1 0 (by omega) (by omega)
    have h3 : u 0 + 1 ≡ v 1 + c [MOD m] := by rw [show u 0 + 1 = u 1 by omega]; exact e1
    have h4 : u 0 + 1 ≡ v 1 + c + 2 [MOD m] := by
      have := e0.add_right 1; rw [show v 0 + c + 1 = v 1 + c + 2 by omega] at this; exact this
    exact two _ (h4.symm.trans h3)
  · exfalso
    have a1 := hu 1 0 (by omega) (by omega); have a2 := hv 1 0 (by omega) (by omega)
    have h5 : u 1 + 1 ≡ v 0 + c [MOD m] := by rw [show u 1 + 1 = u 0 by omega]; exact e0
    have h6 : u 1 + 1 ≡ v 0 + c + 2 [MOD m] := by
      have := e1.add_right 1; rw [show v 1 + c + 1 = v 0 + c + 2 by omega] at this; exact this
    exact two _ (h6.symm.trans h5)
  · have a1 := hu p 0 hp (by omega); have a2 := hv p 0 hp (by omega)
    have : u p + p ≡ v p + c + p [MOD m] := by
      rw [show u p + p = u 0 by omega, show v p + c + p = v 0 + c by omega]; exact e0
    exact Nat.ModEq.add_right_cancel' p this

/-- **Two letters decide a continuation by a translation**: the continuation is the identity or a cyclic shift by
one place of the `m` letters, the second side lies inside the source (or `m = 0`), and both sides are read with slope
`±1`; agreement at the letters `0` and `1` gives agreement at every letter. -/
theorem cont_extend (m L : ℕ) (u v : ℕ → ℕ) (cont : ℕ → ℕ) (hu : SlopeUp u L ∨ SlopeDown u L)
    (hv : SlopeUp v L ∨ SlopeDown v L)
    (hc : (∀ j, cont j = j) ∨ (∀ j, cont j = (j + m - 1) % m) ∨ (∀ j, cont j = (j + 1) % m))
    (hb : m = 0 ∨ ∀ p < L, u p < m) (h0 : 0 < L → u 0 = cont (v 0)) (h1 : 1 < L → u 1 = cont (v 1)) :
    ∀ p < L, u p = cont (v p) := by
  intro p hp
  by_cases hL2 : L ≤ 2
  · rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · exact h0 (by omega)
    · exact h1 (by omega)
  have h0' := h0 (by omega)
  have h1' := h1 (by omega)
  have lin : (∀ j, cont j = j) ∨ (∀ j, cont j = j - 1) ∨ (∀ j, cont j = j + 1) → u p = cont (v p) := by
    intro hc'
    have b1 : (u p + 0 = u 0 + p ∧ u 1 + 0 = u 0 + 1) ∨ (u p + p = u 0 + 0 ∧ u 1 + 1 = u 0 + 0) := by
      rcases hu with hu | hu
      · exact Or.inl ⟨hu p 0 hp (by omega), hu 1 0 (by omega) (by omega)⟩
      · exact Or.inr ⟨hu p 0 hp (by omega), hu 1 0 (by omega) (by omega)⟩
    have b3 : (v p + 0 = v 0 + p ∧ v 1 + 0 = v 0 + 1) ∨ (v p + p = v 0 + 0 ∧ v 1 + 1 = v 0 + 0) := by
      rcases hv with hv | hv
      · exact Or.inl ⟨hv p 0 hp (by omega), hv 1 0 (by omega) (by omega)⟩
      · exact Or.inr ⟨hv p 0 hp (by omega), hv 1 0 (by omega) (by omega)⟩
    rcases hc' with hc' | hc' | hc' <;> rw [hc'] at h0' h1' ⊢ <;> omega
  rcases hb with hm | hb
  · subst hm
    apply lin
    rcases hc with hc | hc | hc
    · exact Or.inl hc
    · exact Or.inr (Or.inl fun j => by rw [hc]; simp)
    · exact Or.inr (Or.inr fun j => by rw [hc]; simp)
  rcases hc with hc | hc | hc
  · exact lin (Or.inl hc)
  · have hm : 0 < m := by have := hb 0 (by omega); omega
    have e : ∀ j, cont j = (j + (m - 1)) % m := fun j => by rw [hc]; congr 1; omega
    rw [e] at h0' h1' ⊢
    exact mod_extend m L (m - 1) u v hm (by omega) hu hv hb h0' h1' p hp
  · have hm : 0 < m := by have := hb 0 (by omega); omega
    rw [hc] at h0' h1' ⊢
    exact mod_extend m L 1 u v hm (by omega) hu hv hb h0' h1' p hp

theorem tableCont_cases (ws : WordProgram) (s : ℕ × Bool) (m : ℕ) :
    (∀ j, tableCont ws s m j = j) ∨ (∀ j, tableCont ws s m j = (j + m - 1) % m) ∨
      (∀ j, tableCont ws s m j = (j + 1) % m) := by
  unfold tableCont
  split_ifs
  · exact Or.inl fun _ => rfl
  · split
    · split_ifs
      · exact Or.inr (Or.inl fun _ => rfl)
      · exact Or.inr (Or.inr fun _ => rfl)
    · exact Or.inl fun _ => rfl

section Cross

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **Two letters decide a crossing** (the test of `crossAt`): for occurrences at the two sides of a crossing, the
test at the letters `p < min 2 L` holds exactly when the crossing continues every letter of one into the other. -/
theorem crossAt_iff {c : CExpr S} {Q : ℕ} {B B' : OccBlock} {l : ℕ} {s t : ℕ × Bool}
    (hl : (B.leaf, CExpr.table l s t) ∈ leavesFrom c 0) (hB : OccAt ws c Q B) (hB' : OccAt ws c Q B')
    (hleaf : B'.leaf = B.leaf) (hp0 : B.port = 0) (hps : B'.port = (portWordAt ws s).length) :
    crossAt ws B.leaf s t (ws.word Q).length (blockLetter ws Q B') (blockLetter ws Q B) = true ↔
      ∀ p < (ws.word Q).length, ∃ j < (portWordAt ws t).length,
        blockLetter ws Q B' p = (B.leaf, (portWordAt ws s).length + j) ∧
        blockLetter ws Q B p = (B.leaf, tableCont ws s (portWordAt ws s).length j) := by
  unfold crossAt
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h
    set L := (ws.word Q).length
    set m := (portWordAt ws s).length
    obtain ⟨e, he, he1, bp, hbp, hbp1, hb⟩ := occAt_bound ws hB
    obtain ⟨e', he', he1', bp', hbp', hbp1', hb'⟩ := occAt_bound ws hB'
    have hee : e = (B.leaf, CExpr.table l s t) := leavesFrom_eq_of_fst he hl he1
    have hee' : e' = (B.leaf, CExpr.table l s t) := leavesFrom_eq_of_fst he' hl (by rw [he1', hleaf])
    subst hee hee'
    simp only [leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp hbp'
    have HB : B.off + L ≤ m ∨ (m = 0 ∧ B.off + L ≤ (portWordAt ws t).length) := by
      rcases hbp with rfl | rfl
      · exact Or.inl hb
      · simp only at hbp1 hb; exact Or.inr ⟨by omega, hb⟩
    have HB' : 0 < L → B'.off + L ≤ (portWordAt ws t).length := by
      intro hL
      rcases hbp' with rfl | rfl
      · simp only at hbp1' hb'; omega
      · exact hb'
    set u : ℕ → ℕ := fun p => if B.rev then B.off + L - 1 - p else B.off + p with hu
    set v : ℕ → ℕ := fun p => if B'.rev then B'.off + L - 1 - p else B'.off + p with hv
    have ex : ∀ p, blockLetter ws Q B p = (B.leaf, u p) := fun p => by simp [blockLetter, hp0, hu, L]
    have ex' : ∀ p, blockLetter ws Q B' p = (B.leaf, m + v p) := fun p => by
      simp [blockLetter, hleaf, hps, hv, L, m]
    have test : ∀ p < min 2 L, u p = tableCont ws s m (v p) := by
      intro p hp
      have := (h p hp).2.2.2
      rw [ex, ex'] at this
      simp only [Prod.mk.injEq, true_and] at this
      rw [this]; congr 1; omega
    have hall := cont_extend m L u v (tableCont ws s m) (slope_of_rev _ _ _) (slope_of_rev _ _ _)
      (tableCont_cases ws s m)
      (by rcases HB with HB | HB
          · right; intro p hp; simp only [hu]; split <;> omega
          · left; exact HB.1)
      (fun hL => test 0 (by omega)) (fun hL => test 1 (by omega))
    intro p hp
    refine ⟨v p, ?_, ex' p, by rw [ex, hall p hp]⟩
    have := HB' (by omega)
    simp only [hv]; split <;> omega
  · intro h p hp
    obtain ⟨j, hj, h1, h2⟩ := h p (by omega)
    rw [h1, h2]
    simp only [true_and]
    refine ⟨by omega, by omega, ?_⟩
    congr 2; omega

end Cross

/-! ## The step test is exact -/

section Step

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- The crossing part of `stepData`. -/
def stepCross (c : CExpr S) (Q : ℕ) (B B' : OccBlock) : Option StepData :=
  if B.leaf = B'.leaf then
    match ((leavesFrom c 0).find? fun e => e.1 == B.leaf).map Prod.snd with
    | some (.table _ s t) =>
        if B.port = 0 ∧ B'.port = (portWordAt ws s).length ∧
            crossAt ws B.leaf s t (ws.word Q).length (blockLetter ws Q B') (blockLetter ws Q B) then
          some (.cross B.leaf true)
        else if B'.port = 0 ∧ B.port = (portWordAt ws s).length ∧
            crossAt ws B.leaf s t (ws.word Q).length (blockLetter ws Q B) (blockLetter ws Q B') then
          some (.cross B.leaf false)
        else none
    | _ => none
  else none

/-- The band part of `stepData`. -/
def stepBands (c : CExpr S) (Q : ℕ) (B B' : OccBlock) : List StepData :=
  ((compPairsS ws c 0).zipIdx).filterMap fun pr =>
    match bandAt pr.1.1 pr.1.2 (ws.word Q).length (blockLetter ws Q B) (blockLetter ws Q B') with
    | some k => some (.band pr.2 k true)
    | none => (bandAt pr.1.1 pr.1.2 (ws.word Q).length (blockLetter ws Q B') (blockLetter ws Q B)).map
        fun k => .band pr.2 k false

theorem stepData_eq (c : CExpr S) (Q : ℕ) (B B' : OccBlock) :
    stepData ws c Q B B' = match stepCross ws c Q B B' with
      | some d => some d
      | none => (stepBands ws c Q B B').head? := rfl

/-- **A band at the composite `i`** from the occurrence `B` to `B'`: the letter `0` stands at the place `k` of both
boundaries, and every letter `p` at one common place. -/
def BandStep (c : CExpr S) (Q i k : ℕ) (B B' : OccBlock) : Prop :=
  ∃ T Sr, (compPairs ws c 0)[i]? = some (T, Sr) ∧
    T[k]? = some (blockLetter ws Q B 0) ∧ Sr[k]? = some (blockLetter ws Q B' 0) ∧
    ∀ p < (ws.word Q).length, ∃ kp : ℕ, T[kp]? = some (blockLetter ws Q B p) ∧ Sr[kp]? = some (blockLetter ws Q B' p)

/-- **A crossing at the leaf `o`** continuing every letter of the occurrence `B'` at its target into the letter of
`B` at its source. -/
def CrossStep (c : CExpr S) (Q o : ℕ) (B B' : OccBlock) : Prop :=
  ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom c 0 ∧ B.leaf = o ∧ B'.leaf = o ∧ B.port = 0 ∧
    B'.port = (portWordAt ws s).length ∧
    ∀ p < (ws.word Q).length, ∃ j < (portWordAt ws t).length,
      blockLetter ws Q B' p = (o, (portWordAt ws s).length + j) ∧
      blockLetter ws Q B p = (o, tableCont ws s (portWordAt ws s).length j)

theorem chainStep_of_bandStep {c : CExpr S} {Q i k : ℕ} {B B' : OccBlock} (h : BandStep ws c Q i k B B') :
    ChainStep ws c Q B B' := by
  obtain ⟨T, Sr, hT, -, -, hall⟩ := h
  exact Or.inr ⟨T, Sr, List.mem_of_getElem? hT, hall⟩

theorem chainStep_of_crossStep {c : CExpr S} {Q o : ℕ} {B B' : OccBlock} (h : CrossStep ws c Q o B B') :
    ChainStep ws c Q B B' := by
  obtain ⟨l, s, t, hl, h1, h2, h3, h4, h5⟩ := h
  subst h1
  exact Or.inl ⟨l, s, t, hl, h2, h3, h4, fun p hp => by
    obtain ⟨j, hj, e1, e2⟩ := h5 p hp
    exact ⟨j, hj, e1, e2, rfl⟩⟩

theorem find_leaf {c : CExpr S} {o : ℕ} {d : CExpr S} (h : (o, d) ∈ leavesFrom c 0) :
    ((leavesFrom c 0).find? fun e => e.1 == o) = some (o, d) := by
  cases hf : (leavesFrom c 0).find? fun e => e.1 == o with
  | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (by simp) (hf _ h)
  | some e =>
      have h1 := List.mem_of_find?_eq_some hf
      have h2 := List.find?_some hf
      simp only [beq_iff_eq] at h2
      rw [leavesFrom_eq_of_fst h1 h h2]

theorem stepCross_sound {c : CExpr S} {Q : ℕ} {B B' : OccBlock} (hB : OccAt ws c Q B) (hB' : OccAt ws c Q B')
    {sd : StepData} (h : stepCross ws c Q B B' = some sd) :
    match sd with
    | .cross o true => CrossStep ws c Q o B B'
    | .cross o false => CrossStep ws c Q o B' B
    | .band _ _ _ => False := by
  unfold stepCross at h
  split_ifs at h with hl
  split at h
  · rename_i l s t heq
    obtain ⟨e, hf, he⟩ := Option.map_eq_some_iff.mp heq
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [beq_iff_eq] at h2
    have hmem : (B.leaf, CExpr.table l s t) ∈ leavesFrom c 0 := by
      rw [← h2, ← he]; exact h1
    split_ifs at h with c1 c2
    · cases h
      obtain ⟨c1, c2, c3⟩ := c1
      exact ⟨l, s, t, hmem, rfl, hl.symm, c1, c2, (crossAt_iff ws hmem hB hB' hl.symm c1 c2).mp c3⟩
    · cases h
      obtain ⟨d1, d2, d3⟩ := c2
      have hmem' : (B'.leaf, CExpr.table l s t) ∈ leavesFrom c 0 := by rw [← hl]; exact hmem
      rw [hl] at d3
      have := (crossAt_iff ws hmem' hB' hB hl d1 d2).mp d3
      rw [← hl] at this
      exact ⟨l, s, t, hmem, hl.symm, rfl, d1, d2, this⟩
  · simp at h

theorem stepBands_sound {c : CExpr S} {Q : ℕ} {B B' : OccBlock} (hB : OccAt ws c Q B) (hB' : OccAt ws c Q B')
    {sd : StepData} (h : sd ∈ stepBands ws c Q B B') :
    match sd with
    | .band i k true => BandStep ws c Q i k B B'
    | .band i k false => BandStep ws c Q i k B' B
    | .cross _ _ => False := by
  unfold stepBands at h
  obtain ⟨⟨⟨Ts, Ss⟩, i⟩, hpr, hf⟩ := List.mem_filterMap.mp h
  have hget : (compPairsS ws c 0)[i]? = some (Ts, Ss) := List.mem_zipIdx_iff_getElem?.mp hpr
  have hmem := List.mem_of_getElem? hget
  have hcp : (compPairs ws c 0)[i]? = some (spansLetters Ts, spansLetters Ss) := by
    rw [compPairs_eq, List.getElem?_map, hget]; rfl
  simp only at hf
  split at hf
  · rename_i k hk
    cases hf
    obtain ⟨a1, a2, a3⟩ := bandAt_sound ws hmem hB hB' hk
    exact ⟨_, _, hcp, a1, a2, a3⟩
  · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨a1, a2, a3⟩ := bandAt_sound ws hmem hB' hB hk
    exact ⟨_, _, hcp, a1, a2, a3⟩

/-- **A step found by `stepData` is a step**, letter by letter: a band at the composite `i` whose letter `0` stands at
the place `k`, or the crossing at the leaf `o`, in the direction found. -/
theorem stepData_sound {c : CExpr S} {Q : ℕ} {B B' : OccBlock} (hB : OccAt ws c Q B) (hB' : OccAt ws c Q B')
    {sd : StepData} (h : stepData ws c Q B B' = some sd) :
    match sd with
    | .band i k true => BandStep ws c Q i k B B'
    | .band i k false => BandStep ws c Q i k B' B
    | .cross o true => CrossStep ws c Q o B B'
    | .cross o false => CrossStep ws c Q o B' B := by
  rw [stepData_eq] at h
  cases hc : stepCross ws c Q B B' with
  | some d =>
      rw [hc] at h
      have hd : d = sd := Option.some.inj h
      subst hd
      have := stepCross_sound ws hB hB' hc
      rcases d with ⟨i, k, f⟩ | ⟨o, f⟩ <;> cases f <;> simp_all
  | none =>
      rw [hc] at h
      have := stepBands_sound ws hB hB' (List.mem_of_head? h)
      rcases sd with ⟨i, k, f⟩ | ⟨o, f⟩ <;> cases f <;> simp_all

theorem stepCross_isSome_of {c : CExpr S} {Q : ℕ} {B B' : OccBlock} (hB : OccAt ws c Q B) (hB' : OccAt ws c Q B')
    (h : (∃ l s t, (B.leaf, CExpr.table l s t) ∈ leavesFrom c 0 ∧ B'.leaf = B.leaf ∧ B.port = 0 ∧
        B'.port = (portWordAt ws s).length ∧ ∀ p < (ws.word Q).length,
          RunJoins ws (CExpr.table (S := S) l s t) B.leaf (blockLetter ws Q B' p) (blockLetter ws Q B p) false) ∨
      (∃ l s t, (B'.leaf, CExpr.table l s t) ∈ leavesFrom c 0 ∧ B.leaf = B'.leaf ∧ B'.port = 0 ∧
        B.port = (portWordAt ws s).length ∧ ∀ p < (ws.word Q).length,
          RunJoins ws (CExpr.table (S := S) l s t) B'.leaf (blockLetter ws Q B p) (blockLetter ws Q B' p) false)) :
    (stepCross ws c Q B B').isSome = true := by
  rcases h with ⟨l, s, t, hl, h1, h2, h3, hj⟩ | ⟨l, s, t, hl, h1, h2, h3, hj⟩
  · have hx : crossAt ws B.leaf s t (ws.word Q).length (blockLetter ws Q B') (blockLetter ws Q B) = true :=
      (crossAt_iff ws hl hB hB' h1 h2 h3).mpr fun p hp => by
        obtain ⟨j, hj', e1, e2, -⟩ := hj p hp
        exact ⟨j, hj', e1, e2⟩
    unfold stepCross
    rw [ite_eq_left h1.symm, find_leaf hl]
    simp only [Option.map_some]
    rw [ite_eq_left ⟨h2, h3, hx⟩]; rfl
  · have hx : crossAt ws B'.leaf s t (ws.word Q).length (blockLetter ws Q B) (blockLetter ws Q B') = true :=
      (crossAt_iff ws hl hB' hB h1 h2 h3).mpr fun p hp => by
        obtain ⟨j, hj', e1, e2, -⟩ := hj p hp
        exact ⟨j, hj', e1, e2⟩
    rw [← h1] at hx hl
    unfold stepCross
    rw [ite_eq_left h1, find_leaf hl]
    simp only [Option.map_some]
    split_ifs with c1 c2
    · rfl
    · rfl
    · exact absurd ⟨h2, h3, hx⟩ c2

theorem stepBands_ne_nil {c : CExpr S} {Q : ℕ} {B B' : OccBlock} (hL : 0 < (ws.word Q).length)
    (h : (∃ T Sr, (T, Sr) ∈ compPairs ws c 0 ∧ ∀ p < (ws.word Q).length, ∃ k : ℕ,
        T[k]? = some (blockLetter ws Q B p) ∧ Sr[k]? = some (blockLetter ws Q B' p)) ∨
      (∃ T Sr, (T, Sr) ∈ compPairs ws c 0 ∧ ∀ p < (ws.word Q).length, ∃ k : ℕ,
        T[k]? = some (blockLetter ws Q B' p) ∧ Sr[k]? = some (blockLetter ws Q B p))) :
    stepBands ws c Q B B' ≠ [] := by
  have get : ∀ {T Sr : List (ℕ × ℕ)}, (T, Sr) ∈ compPairs ws c 0 → ∃ Ts Ss i,
      ((Ts, Ss), i) ∈ (compPairsS ws c 0).zipIdx ∧ T = spansLetters Ts ∧ Sr = spansLetters Ss := by
    intro T Sr hT
    rw [compPairs_eq] at hT
    obtain ⟨⟨Ts, Ss⟩, hpr, he⟩ := List.mem_map.mp hT
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hpr
    simp only [Prod.mk.injEq] at he
    exact ⟨Ts, Ss, i, List.mem_zipIdx_iff_getElem?.mpr hi, he.1.symm, he.2.symm⟩
  unfold stepBands
  rw [Ne, List.filterMap_eq_nil_iff]
  intro hn
  rcases h with ⟨T, Sr, hT, hall⟩ | ⟨T, Sr, hT, hall⟩
  · obtain ⟨Ts, Ss, i, hmem, rfl, rfl⟩ := get hT
    have hne := bandAt_ne_none Ts Ss _ _ _ hL hall
    have := hn _ hmem
    simp only at this
    split at this
    · simp at this
    · exact hne (by assumption)
  · obtain ⟨Ts, Ss, i, hmem, rfl, rfl⟩ := get hT
    have hne := bandAt_ne_none Ts Ss _ _ _ hL hall
    have := hn _ hmem
    simp only at this
    split at this
    · simp at this
    · exact hne (Option.map_eq_none_iff.mp this)

/-- **The step test is exact** for occurrences of positive length: `stepData` succeeds exactly when a step of a chain
joins the two occurrences, in one direction or the other. -/
theorem stepData_isSome_iff {c : CExpr S} {Q : ℕ} {B B' : OccBlock} (hL : 0 < (ws.word Q).length)
    (hB : OccAt ws c Q B) (hB' : OccAt ws c Q B') :
    (stepData ws c Q B B').isSome = true ↔ ChainStep ws c Q B B' ∨ ChainStep ws c Q B' B := by
  constructor
  · intro h
    obtain ⟨sd, hsd⟩ := Option.isSome_iff_exists.mp h
    have := stepData_sound ws hB hB' hsd
    rcases sd with ⟨i, k, f⟩ | ⟨o, f⟩ <;> cases f
    · exact Or.inr (chainStep_of_bandStep ws this)
    · exact Or.inl (chainStep_of_bandStep ws this)
    · exact Or.inr (chainStep_of_crossStep ws this)
    · exact Or.inl (chainStep_of_crossStep ws this)
  · intro h
    rw [stepData_eq]
    have key : (stepCross ws c Q B B').isSome = true ∨ stepBands ws c Q B B' ≠ [] := by
      rcases h with (hc | hb) | (hc | hb)
      · exact Or.inl (stepCross_isSome_of ws hB hB' (Or.inl hc))
      · exact Or.inr (stepBands_ne_nil ws hL (Or.inl hb))
      · obtain ⟨l, s, t, hl, h1, h2, h3, hj⟩ := hc
        exact Or.inl (stepCross_isSome_of ws hB hB' (Or.inr ⟨l, s, t, hl, h1, h2, h3, hj⟩))
      · exact Or.inr (stepBands_ne_nil ws hL (Or.inr hb))
    cases hc : stepCross ws c Q B B' with
    | some d => rfl
    | none =>
        rw [hc] at key
        simp only [Option.isSome_none, Bool.false_eq_true, false_or] at key
        simp only
        cases hb : stepBands ws c Q B B' with
        | nil => exact absurd hb key
        | cons a l => rfl

end Step

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **Two occurrences of positive length are adjacent exactly when a step of a chain joins them**, in one direction
or the other. -/
theorem Record.occAdj_iff (r : Record) {X : ℕ} (hL : 0 < Record.flen Cat K r X) {B B' : OccBlock}
    (hB : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B)
    (hB' : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B') :
    Record.occAdj Cat K r X B B' = true ↔
      ChainStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B B' ∨
        ChainStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' B :=
  stepData_isSome_iff _ hL hB hB'

end SymPlGH.Paper.Section14Record
