module

public import SymPlGH.Paper.Section14RecordPlusRunsChainOcc
public import SymPlGH.Paper.Section14RecordPlusRunsChainEnds

/-!
# The occurrences of a child inside the occurrences of its parent (Lemma 14.40, (R3); Lemma 14.47)

The block of a child slot inside a block of its parent (`subBlock`) reads the letters of the parent at the places of the
child (`blockLetter_subBlock`); so a step of a chain of the parent is a step of the chain of the child
(`chainStep_subBlock`), and the projection is one to one (`subBlock_inj`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable (ws : WordProgram)

/-- **The letters of a child block are the letters of the parent at the places of the child.** -/
theorem blockLetter_subBlock {i X : ℕ} (d : ℕ) (b : Bool) (B : OccBlock) {p : ℕ}
    (hp : p < (ws.word X).length) (hd : d + (ws.word X).length ≤ (ws.word i).length) :
    blockLetter ws X (subBlock (ws.word i).length d (ws.word X).length b B) p =
      blockLetter ws i B (d + if b then (ws.word X).length - 1 - p else p) := by
  obtain ⟨l, pt, off, rv⟩ := B
  simp only [blockLetter, subBlock, Prod.mk.injEq, true_and]
  cases rv <;> cases b <;> simp <;> omega

theorem subBlock_inj (n d m : ℕ) (b : Bool) {B B' : OccBlock} (h : subBlock n d m b B = subBlock n d m b B')
    (hB : d + m ≤ n) : B = B' := by
  obtain ⟨l, pt, off, rv⟩ := B
  obtain ⟨l', pt', off', rv'⟩ := B'
  simp only [subBlock, OccBlock.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hr : rv = rv' := by cases rv <;> cases rv' <;> cases b <;> simp_all
  subst hr
  refine ⟨h1, h2, ?_, rfl⟩
  cases rv <;> simp at h3 <;> omega

/-- **A step of a chain of the parent is a step of the chain of the child.** -/
theorem chainStep_subBlock {n : ℕ} {S : CouponSignature n} {c : CExpr S} {i X : ℕ} (d : ℕ) (b : Bool)
    (hd : d + (ws.word X).length ≤ (ws.word i).length) {B B' : OccBlock} (h : ChainStep ws c i B B') :
    ChainStep ws c X (subBlock (ws.word i).length d (ws.word X).length b B)
      (subBlock (ws.word i).length d (ws.word X).length b B') := by
  have hq : ∀ p < (ws.word X).length, d + (if b then (ws.word X).length - 1 - p else p) < (ws.word i).length := by
    intro p hp; split <;> omega
  rcases h with ⟨l, s, t, hl, hleaf, hport, hport', hj⟩ | ⟨T, Sr, hT, hk⟩
  · left
    refine ⟨l, s, t, hl, hleaf, hport, hport', fun p hp => ?_⟩
    rw [blockLetter_subBlock ws d b B' hp hd, blockLetter_subBlock ws d b B hp hd]
    exact hj _ (hq p hp)
  · right
    refine ⟨T, Sr, hT, fun p hp => ?_⟩
    rw [blockLetter_subBlock ws d b B hp hd, blockLetter_subBlock ws d b B' hp hd]
    exact hk _ (hq p hp)

/-- **The child `X` at the offset `d`, read reversed when `b`, of the node `i`**: the first part of a concatenation, its
second part after the first (when the first is earlier), or the node of a dual. -/
def SlotAt (i X d : ℕ) (b : Bool) : Prop :=
  (∃ a a', ws.getD i .empty = .cat a a' ∧
    ((X = a ∧ a < i ∧ d = 0 ∧ b = false) ∨
     (X = a' ∧ a' < i ∧ d = (if a < i then (ws.word a).length else 0) ∧ b = false))) ∨
  (ws.getD i .empty = .dual X ∧ X < i ∧ d = 0 ∧ b = true)

theorem slotAt_len {i X d : ℕ} {b : Bool} (h : SlotAt ws i X d b) :
    X < i ∧ d + (ws.word X).length ≤ (ws.word i).length := by
  rcases h with ⟨a, a', hc, ⟨rfl, ha, rfl, -⟩ | ⟨rfl, ha', rfl, -⟩⟩ | ⟨hd, hX, rfl, -⟩
  · rw [cat_facts hc]; simp [ha]
  · rw [cat_facts hc]; simp only [ha', ↓reduceIte, List.length_append]; split <;> simp <;> omega
  · rw [dual_facts hd]; simp [hX, length_dualWord]

/-- The place of the child inside an occurrence of the parent. -/
def compOcc (Li d m : ℕ) (b : Bool) (kd : ℕ × Bool) : ℕ × Bool :=
  (if kd.2 then kd.1 + Li - d - m else kd.1 + d, kd.2 != b)

theorem subOcc_self (i : ℕ) : ∀ f, ∀ k ∈ subOcc ws i (f + 1) i, k = (0, false) := by
  intro f k hk
  simp only [subOcc, List.mem_append] at hk
  rcases hk with hk | hk
  · simpa using hk
  · exfalso
    split at hk
    · rcases mem_cat_arm.mp hk with ⟨ha, hk⟩ | ⟨hb', u, hu, -⟩
      · have := subOcc_le i f _ k hk; omega
      · have := subOcc_le i f _ u hu; omega
    · obtain ⟨ha, u, hu, -⟩ := mem_dual_arm.mp hk
      have := subOcc_le i f _ u hu; omega
    · simp at hk

/-- **The occurrences of the child inside the occurrences of the parent**, in the word of any node. -/
theorem subOcc_comp {i X d : ℕ} {b : Bool} (hs : SlotAt ws i X d b) :
    ∀ (P : ℕ) (kd : ℕ × Bool), kd ∈ subOcc ws i (P + 1) P →
      compOcc (ws.word i).length d (ws.word X).length b kd ∈ subOcc ws X (P + 1) P := by
  obtain ⟨hXi, hlen⟩ := slotAt_len ws hs
  intro P
  induction P using Nat.strong_induction_on with
  | _ P ih =>
  intro kd hkd
  have hkd0 := hkd
  by_cases hPi : P = i
  · subst hPi
    obtain rfl := subOcc_self ws P P kd hkd
    simp only [compOcc, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Bool.false_bne]
    rcases hs with ⟨a, a', hc, ⟨rfl, ha, rfl, rfl⟩ | ⟨rfl, ha', rfl, rfl⟩⟩ | ⟨hd, hX, rfl, rfl⟩
    · simp only [subOcc, List.mem_append]
      right; rw [hc]; refine mem_cat_arm.mpr (Or.inl ⟨ha, ?_⟩)
      rw [subOcc_fuel ws X X P (X + 1) (by omega) (by omega)]
      cases X <;> simp [subOcc]
    · simp only [subOcc, List.mem_append]
      right; rw [hc]; refine mem_cat_arm.mpr (Or.inr ⟨ha', (0, false), ?_, by simp⟩)
      rw [subOcc_fuel ws X X P (X + 1) (by omega) (by omega)]
      cases X <;> simp [subOcc]
    · simp only [subOcc, List.mem_append]
      right; rw [hd]; refine mem_dual_arm.mpr ⟨hX, (0, false), ?_, by simp⟩
      rw [subOcc_fuel ws X X P (X + 1) (by omega) (by omega)]
      cases X <;> simp [subOcc]
  · simp only [subOcc, List.mem_append, hPi, ↓reduceIte, List.not_mem_nil, false_or] at hkd
    have hPX : P ≠ X := by
      intro h; subst h
      have := subOcc_le i (P + 1) P kd hkd0
      omega
    simp only [subOcc, List.mem_append, hPX, ↓reduceIte, List.not_mem_nil, false_or]
    split at hkd
    · rename_i a a' hab
      rcases mem_cat_arm.mp hkd with ⟨ha, hk⟩ | ⟨hb', u, hu, rfl⟩
      · rw [subOcc_fuel ws i a P (a + 1) (by omega) (by omega)] at hk
        have := ih a ha kd hk
        rw [← subOcc_fuel ws X a P (a + 1) (by omega) (by omega)] at this
        exact mem_cat_arm.mpr (Or.inl ⟨ha, this⟩)
      · rw [subOcc_fuel ws i a' P (a' + 1) (by omega) (by omega)] at hu
        have := ih a' hb' u hu
        rw [← subOcc_fuel ws X a' P (a' + 1) (by omega) (by omega)] at this
        refine mem_cat_arm.mpr (Or.inr ⟨hb', _, this, ?_⟩)
        simp only [compOcc]
        split <;> simp <;> omega
    · rename_i a hd
      obtain ⟨ha, u, hu, rfl⟩ := mem_dual_arm.mp hkd
      rw [subOcc_fuel ws i a P (a + 1) (by omega) (by omega)] at hu
      have hb1 := subOcc_inside i (a + 1) a u hu
      have := ih a ha u hu
      rw [← subOcc_fuel ws X a P (a + 1) (by omega) (by omega)] at this
      refine mem_dual_arm.mpr ⟨ha, _, this, ?_⟩
      obtain ⟨u1, u2⟩ := u
      simp only [compOcc] at hb1 ⊢
      cases u2 <;> cases b <;> simp <;> omega
    · simp at hkd

/-- **The occurrences of the child inside the occurrences of the parent**, in a port. -/
theorem portOccs_comp {i X d : ℕ} {b : Bool} (hs : SlotAt ws i X d b) (p : ℕ × Bool) {kd : ℕ × Bool}
    (h : kd ∈ portOccs ws i p) : compOcc (ws.word i).length d (ws.word X).length b kd ∈ portOccs ws X p := by
  obtain ⟨hXi, hlen⟩ := slotAt_len ws hs
  simp only [portOccs, List.mem_map] at h ⊢
  obtain ⟨k, hk, rfl⟩ := h
  have hb1 := subOcc_inside i _ _ k hk
  refine ⟨compOcc (ws.word i).length d (ws.word X).length b k, subOcc_comp ws hs _ k hk, ?_⟩
  obtain ⟨k1, k2⟩ := k
  simp only [compOcc] at hb1 ⊢
  cases hp : p.2 <;> cases k2 <;> cases b <;> simp <;> omega

/-- **The block of a child slot inside an occurrence of the parent is an occurrence of the child.** -/
theorem occAt_subBlock {n : ℕ} {S : CouponSignature n} {c : CExpr S} {i X d : ℕ} {b : Bool}
    (hs : SlotAt ws i X d b) {B : OccBlock} (h : OccAt ws c i B) :
    OccAt ws c X (subBlock (ws.word i).length d (ws.word X).length b B) := by
  obtain ⟨e, he, hel, bp, hbp, hbpo, hkd⟩ := h
  refine ⟨e, he, hel, bp, hbp, hbpo, ?_⟩
  have := portOccs_comp ws hs bp.2 hkd
  simpa [compOcc, subBlock] using this

theorem flatRoots_fuel (n0 : ℕ) : ∀ P f g, P + 1 ≤ f → P + 1 ≤ g → flatRoots ws n0 f P = flatRoots ws n0 g P := by
  intro P
  induction P using Nat.strong_induction_on with
  | _ P ih =>
    intro f g hf hg
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hc : ∀ c, c < P → flatRoots ws n0 f c = flatRoots ws n0 g c := fun c hc => ih c hc f g (by omega) (by omega)
    simp only [flatRoots]
    split
    · rfl
    · cases hn : ws.getD P .empty with
      | cat a b =>
          simp only []
          split_ifs <;> (try rw [hc a (by assumption)]) <;> (try rw [hc b (by assumption)]) <;> rfl
      | dual a =>
          simp only []
          split_ifs <;> (try rw [hc a (by assumption)]) <;> rfl
      | empty => rfl
      | letter c o => rfl

/-- **Every occurrence of a flattened node is a root of its port or lies in an occurrence of a flattened parent.** -/
theorem subOcc_cover (n0 : ℕ) {X : ℕ} (hX : X < n0) : ∀ (P : ℕ) (kd : ℕ × Bool), kd ∈ subOcc ws X (P + 1) P →
    (X, kd.1, kd.2) ∈ flatRoots ws n0 (P + 1) P ∨
    ∃ i d b k, SlotAt ws i X d b ∧ i < n0 ∧ k ∈ subOcc ws i (P + 1) P ∧
      kd = compOcc (ws.word i).length d (ws.word X).length b k := by
  intro P
  induction P using Nat.strong_induction_on with
  | _ P ih =>
  intro kd hkd
  by_cases hPX : P = X
  · subst hPX
    obtain rfl := subOcc_self ws P P kd hkd
    left; simp [flatRoots, hX]
  have hkd' := hkd
  simp only [subOcc, List.mem_append, hPX, ↓reduceIte, List.not_mem_nil, false_or] at hkd'
  -- the lift of a slot occurrence through an arm of `P`
  split at hkd'
  · rename_i a a' hab
    rcases mem_cat_arm.mp hkd' with ⟨ha, hk⟩ | ⟨hb', u, hu, rfl⟩
    · rw [subOcc_fuel ws X a P (a + 1) (by omega) (by omega)] at hk
      rcases ih a ha kd hk with hr | ⟨i, d, b, k, hs, hin, hki, rfl⟩
      · by_cases hP0 : P < n0
        · right
          have ha0 : a < n0 := by omega
          rw [show a + 1 = 0 + a + 1 by omega] at hr
          simp only [flatRoots, ha0, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hr
          obtain ⟨rfl, hk1, hk2⟩ := hr
          refine ⟨P, 0, false, (0, false), Or.inl ⟨_, _, hab, Or.inl ⟨rfl, ha, rfl, rfl⟩⟩, hP0, ?_, ?_⟩
          · cases P <;> simp [subOcc]
          · obtain ⟨k1, k2⟩ := kd; simp only at hk1 hk2; subst hk1 hk2; simp [compOcc]
        · left
          simp only [flatRoots, hP0, ↓reduceIte, hab]
          rw [flatRoots_fuel ws n0 a P (a + 1) (by omega) (by omega)]
          simp [ha, hr]
      · right
        rw [← subOcc_fuel ws i a P (a + 1) (by omega) (by omega)] at hki
        refine ⟨i, d, b, k, hs, hin, ?_, rfl⟩
        have hPi : P ≠ i ∨ P = i := by omega
        simp only [subOcc, List.mem_append]
        right; rw [hab]; exact mem_cat_arm.mpr (Or.inl ⟨ha, hki⟩)
    · rw [subOcc_fuel ws X a' P (a' + 1) (by omega) (by omega)] at hu
      rcases ih a' hb' u hu with hr | ⟨i, d, b, k, hs, hin, hki, rfl⟩
      · by_cases hP0 : P < n0
        · right
          have ha0 : a' < n0 := by omega
          rw [show a' + 1 = 0 + a' + 1 by omega] at hr
          simp only [flatRoots, ha0, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hr
          obtain ⟨rfl, hk1, hk2⟩ := hr
          refine ⟨P, (if a < P then (ws.word a).length else 0), false, (0, false),
            Or.inl ⟨_, _, hab, Or.inr ⟨rfl, hb', rfl, rfl⟩⟩, hP0, ?_, ?_⟩
          · cases P <;> simp [subOcc]
          · obtain ⟨k1, k2⟩ := u; simp only at hk1 hk2; subst hk1 hk2; simp [compOcc]
        · left
          simp only [flatRoots, hP0, ↓reduceIte, hab]
          rw [flatRoots_fuel ws n0 a' P (a' + 1) (by omega) (by omega)]
          simp only [hb', ↓reduceIte, List.mem_append, List.mem_map]
          right
          exact ⟨_, hr, rfl⟩
      · right
        rw [← subOcc_fuel ws i a' P (a' + 1) (by omega) (by omega)] at hki
        have hb1 := subOcc_inside i P a' k hki
        obtain ⟨hXi, hlen⟩ := slotAt_len ws hs
        refine ⟨i, d, b, (k.1 + (if a < P then (ws.word a).length else 0), k.2), hs, hin, ?_, ?_⟩
        · simp only [subOcc, List.mem_append]
          right; rw [hab]; exact mem_cat_arm.mpr (Or.inr ⟨hb', k, hki, rfl⟩)
        · obtain ⟨k1, k2⟩ := k
          simp only [compOcc] at hb1 ⊢
          split <;> cases k2 <;> simp <;> omega
  · rename_i a hd
    obtain ⟨ha, u, hu, rfl⟩ := mem_dual_arm.mp hkd'
    rw [subOcc_fuel ws X a P (a + 1) (by omega) (by omega)] at hu
    have hbu := subOcc_inside X (a + 1) a u hu
    rcases ih a ha u hu with hr | ⟨i, d, b, k, hs, hin, hki, rfl⟩
    · by_cases hP0 : P < n0
      · right
        have ha0 : a < n0 := by omega
        rw [show a + 1 = 0 + a + 1 by omega] at hr
        simp only [flatRoots, ha0, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hr
        obtain ⟨rfl, hk1, hk2⟩ := hr
        refine ⟨P, 0, true, (0, false), Or.inr ⟨hd, ha, rfl, rfl⟩, hP0, ?_, ?_⟩
        · cases P <;> simp [subOcc]
        · obtain ⟨k1, k2⟩ := u; simp only at hk1 hk2; subst hk1 hk2; simp [compOcc]
      · left
        simp only [flatRoots, hP0, ↓reduceIte, hd]
        rw [flatRoots_fuel ws n0 a P (a + 1) (by omega) (by omega)]
        simp only [ha, ↓reduceIte, List.mem_map]
        exact ⟨_, hr, rfl⟩
    · right
      rw [← subOcc_fuel ws i a P (a + 1) (by omega) (by omega)] at hki
      have hb1 := subOcc_inside i P a k hki
      obtain ⟨hXi, hlen⟩ := slotAt_len ws hs
      refine ⟨i, d, b, ((ws.word a).length - k.1 - (ws.word i).length, !k.2), hs, hin, ?_, ?_⟩
      · simp only [subOcc, List.mem_append]
        right; rw [hd]; exact mem_dual_arm.mpr ⟨ha, k, hki, rfl⟩
      · obtain ⟨k1, k2⟩ := k
        simp only [compOcc] at hb1 hbu ⊢
        cases k2 <;> cases b <;> simp at hbu ⊢ <;> omega
  · simp at hkd'

end SymPlGH.Paper.Section14Record
