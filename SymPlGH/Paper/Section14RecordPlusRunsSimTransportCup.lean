module

public import SymPlGH.Paper.Section14RecordPlusRunsSimPrefix
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansFacts
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansLetters
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenamePlus

/-!
# The transport of a current across a port, simulated by the identity of the port

The crossing `B(a, M)` of the current `M` across the port `a` (Lemma 14.39, `A rotation, and the stored
forms`): a crossing table from `a` followed by `M` to the moved current `N` followed by `a`, then the reader of `N`
beside the identity of `a`. Its runs are simulated by those of the identity of `a`, the letters of the current new
(`RunSim.cross`): every letter of the port passes the table to the identity at its place.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Cross

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

/-- The crossing of a current across the port `a`, with the reader of the moved current. -/
def crossRead (l : ℕ) (s t a : ℕ × Bool) (z : Fin n) : CExpr S :=
  .comp (.table l s t) (.tensor (.read z) (.identity a))

/-- The letters of the current in the crossing: the last source letter and the first target letter of the table, and
the reader. -/
def crossNew (m : ℕ) (x : ℕ × ℕ) : Prop := x = (0, m) ∨ x = (0, m + 1) ∨ x.1 = 1

/-- A letter of the crossing back to the identity of the port. -/
def crossBack (m : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 = 0 then (if x.2 < m then (0, x.2) else (0, x.2 - (m + 2))) else (0, x.2)

variable {l : ℕ} {s t a : ℕ × Bool} {z : Fin n} {m : ℕ} (hm : (portWordAt W a).length = m)
  (hs : (portWordAt W s).length = m + 1) (ht : (portWordAt W t).length = m + 1)
  (hc : ∀ j < m + 1, tableCont W s (m + 1) j = (j + m) % (m + 1))
include hm hs ht

theorem runSrc_crossRead : runSrc W (crossRead (S := S) l s t a z) 0 = lettersAt 0 (m + 1) false := by
  simp [crossRead, runSrc, hs]

theorem runTgt_crossRead : runTgt W (crossRead (S := S) l s t a z) 0 = ((1, 1), false) :: lettersAt 2 m false := by
  simp [crossRead, runTgt, leafCount, hm]

theorem letterAt_crossRead {x : ℕ × ℕ} (h : LetterAt W (crossRead (S := S) l s t a z) 0 x) :
    (x.1 = 0 ∧ x.2 < 2 * m + 2) ∨ (x.1 = 1 ∧ x.2 < 2) ∨ (x.1 = 2 ∧ x.2 < m) := by
  obtain ⟨e, he, h1, h2⟩ := h
  simp only [crossRead, leavesFrom, leafCount, List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at he
  have hL : ∀ {o k : ℕ} {b : Bool} {y : ℕ × ℕ}, y ∈ (lettersAt o k b).map Prod.fst → y.1 = o ∧ y.2 < k := by
    intro o k b y hy
    simp only [lettersAt, List.map_map, List.mem_map, List.mem_range, Function.comp] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    exact ⟨rfl, hi⟩
  rcases he with rfl | rfl | rfl
  · simp only [runSrc, runTgt, List.map_map, Function.comp] at h2
    rcases h2 with h2 | h2
    · have := hL h2; left; omega
    · simp only [List.mem_map, List.mem_range] at h2
      obtain ⟨j, hj, rfl⟩ := h2
      left; simp; omega
  · simp only [runSrc, runTgt, List.map_cons, List.map_nil, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at h2
    rcases h2 with h2 | rfl
    · have := hL h2; right; left; omega
    · right; left; simp
  · simp only [runSrc, runTgt] at h2
    rcases h2 with h2 | h2 <;> · have := hL h2; right; right; omega

include hc in
theorem joinsAt_crossRead {x y : ℕ × ℕ} (h : JoinsAt W (crossRead (S := S) l s t a z) 0 x y) :
    (∃ j < m + 1, x = (0, m + 1 + j) ∧ y = (0, (j + m) % (m + 1))) ∨ (x = (1, 1) ∧ y = (1, 0)) ∨
      (x = (0, m + 1) ∧ y = (1, 0)) ∨ (∃ i < m, x = (0, m + 2 + i) ∧ y = (2, i)) := by
  obtain ⟨φ, h⟩ := h
  simp only [crossRead, RunJoins, leafCount] at h
  rcases h with ⟨j, hj, rfl, rfl, -⟩ | (⟨rfl, rfl, -⟩ | h) | ⟨k, a', b', hx, hy, -⟩
  · rw [ht] at hj
    left; exact ⟨j, hj, by rw [hs], by rw [hs, hc j hj]⟩
  · right; left; exact ⟨rfl, rfl⟩
  · exact h.elim
  · obtain ⟨hk, hx⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨hk', hy⟩ := List.getElem?_eq_some_iff.mp hy
    simp only [runTgt, List.length_map, List.length_range, ht] at hk
    simp only [runTgt, List.getElem_map, List.getElem_range, hs, Prod.mk.injEq] at hx
    obtain ⟨rfl, -⟩ := hx
    rcases k with _ | i
    · simp [runSrc, lettersAt] at hy
      right; right; left; exact ⟨by simp, hy.1.symm⟩
    · right; right; right
      simp only [runSrc, lettersAt, List.length_append, List.length_map, List.length_range, hm] at hk'
      simp only [runSrc, lettersAt, hm] at hy
      rw [List.getElem_append_right (by simp)] at hy
      simp at hy
      exact ⟨i, by omega, by ext <;> simp; omega, by rw [← hy.1]; ext <;> simp [leafCount]⟩

omit hm hs ht in
theorem cyc_mod_zero (m : ℕ) : (0 + m) % (m + 1) = m := by
  rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)

omit hm hs ht in
theorem cyc_mod_succ (m i : ℕ) (hi : i < m) : (i + 1 + m) % (m + 1) = i := by
  rw [show i + 1 + m = i + (m + 1) by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)

include hc in
theorem joinsAt_crossRead_table {j : ℕ} (hj : j < m + 1) :
    JoinsAt W (crossRead (S := S) l s t a z) 0 (0, m + 1 + j) (0, (j + m) % (m + 1)) :=
  ⟨false, Or.inl ⟨j, by rw [ht]; exact hj, by rw [hs], by rw [hs, hc j hj], rfl⟩⟩

theorem joinsAt_crossRead_id {i : ℕ} (hi : i < m) :
    JoinsAt W (crossRead (S := S) l s t a z) 0 (0, m + 2 + i) (2, i) := by
  refine ⟨false, Or.inr (Or.inr ⟨i + 1, false, false, ?_, ?_, rfl⟩)⟩
  · simp only [runTgt, hs]
    rw [List.getElem?_map, List.getElem?_range (by rw [ht]; omega)]
    simp; omega
  · simp only [runSrc, leafCount, lettersAt, hm]
    rw [List.getElem?_append_right (by simp)]
    simp [List.getElem?_range hi]

omit hs ht in
theorem letterAt_identity_of {i : ℕ} (hi : i < m) : LetterAt W (CExpr.identity (S := S) a) 0 (0, i) :=
  ⟨(0, .identity a), by simp [leavesFrom], rfl, Or.inl (by simp [runSrc, lettersAt, hm, hi])⟩

/-- The places of the letters of the crossing. -/
def crossPlace (m : ℕ) (x : ℕ × ℕ) : Prop := (x.1 = 0 ∧ x.2 < 2 * m + 2) ∨ (x.1 = 1 ∧ x.2 < 2) ∨ (x.1 = 2 ∧ x.2 < m)

omit hs ht in
theorem crossBack_letter {x : ℕ × ℕ} (hx : crossPlace m x) (hn : ¬ crossNew m x) :
    LetterAt W (CExpr.identity (S := S) a) 0 (crossBack m x) := by
  obtain ⟨x1, x2⟩ := x
  simp only [crossPlace, crossNew, Prod.mk.injEq, not_or] at hx hn
  rcases hx with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · by_cases h' : x2 < m
    · simp only [crossBack, if_true, h']; exact letterAt_identity_of hm h'
    · simp only [crossBack, if_true, h', if_false]; exact letterAt_identity_of hm (by omega)
  · simp at hn
  · simp only [crossBack, show (2 : ℕ) ≠ 0 by omega, if_false]; exact letterAt_identity_of hm h

include hc in
theorem crossPlace_of_joins {x y : ℕ × ℕ} (h : JoinsAt W (crossRead (S := S) l s t a z) 0 x y) :
    crossPlace m x ∧ crossPlace m y := by
  rcases joinsAt_crossRead hm hs ht hc h with ⟨j, hj, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
  · refine ⟨.inl ⟨rfl, by simp; omega⟩, .inl ⟨rfl, ?_⟩⟩
    have := Nat.mod_lt (j + m) (show 0 < m + 1 by omega); simp; omega
  · exact ⟨.inr (.inl ⟨rfl, by simp⟩), .inr (.inl ⟨rfl, by simp⟩)⟩
  · exact ⟨.inl ⟨rfl, by simp; omega⟩, .inr (.inl ⟨rfl, by simp⟩)⟩
  · exact ⟨.inl ⟨rfl, by simp; omega⟩, .inr (.inr ⟨rfl, by simpa using hi⟩)⟩

include hc in
/-- **The crossing of a current across a port is simulated by the identity of the port**, the letters of the current
new. -/
theorem RunSim.cross :
    RunSim W (crossRead (S := S) l s t a z) (.identity a) (crossBack m) (crossNew m) (fun _ => False) := by
  have hJ := fun {x y : ℕ × ℕ} (h : JoinsAt W (crossRead (S := S) l s t a z) 0 x y) => joinsAt_crossRead hm hs ht hc h
  have noJB : ∀ x y, ¬ JoinsAt W (CExpr.identity (S := S) a) 0 x y := fun x y ⟨φ, h⟩ => h
  have place : ∀ x, LJ W (crossRead (S := S) l s t a z) x → crossPlace m x := by
    rintro x (hx | ⟨y, hj | hj⟩)
    · exact letterAt_crossRead hm hs ht hx
    · exact (crossPlace_of_joins hm hs ht hc hj).1
    · exact (crossPlace_of_joins hm hs ht hc hj).2
  refine ⟨fun x y hj => ?_, fun x y hj => absurd hj (noJB x y), fun x hx hn => ⟨crossBack_letter hm
    (letterAt_crossRead hm hs ht hx) hn, id⟩, fun x hx hn => ⟨.inl (crossBack_letter hm (place x hx) hn), id⟩,
    fun x y hj hn => ?_, ⟨id, fun c d hj _ => absurd hj (noJB c d), fun x hx hn => ?_⟩, ?_, ?_⟩
  · rcases hJ hj with ⟨j, hj, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
    · rcases j with _ | i
      · rw [cyc_mod_zero]; simp [crossNew]
      · rw [cyc_mod_succ m i (by omega)]; simp [crossNew]; omega
    · simp [crossNew]
    · simp [crossNew]
    · simp [crossNew]; omega
  · rcases hJ hj with ⟨j, hj, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
    · rcases j with _ | i
      · exact absurd (Or.inr (Or.inl rfl)) hn
      · rw [cyc_mod_succ m i (by omega)]
        have e1 : crossBack m (0, m + 1 + (i + 1)) = (0, i) := by
          simp only [crossBack, if_true, show ¬ m + 1 + (i + 1) < m by omega, if_false]; congr 1; omega
        have e2 : crossBack m (0, i) = (0, i) := by simp only [crossBack, if_true, show i < m by omega]
        rw [e1, e2]; exact Relation.EqvGen.refl _
    · exact absurd (Or.inr (Or.inr rfl)) hn
    · exact absurd (Or.inr (Or.inl rfl)) hn
    · have e1 : crossBack m (0, m + 2 + i) = (0, i) := by
        simp only [crossBack, if_true, show ¬ m + 2 + i < m by omega, if_false]; congr 1; omega
      have e2 : crossBack m (2, i) = (0, i) := by simp [crossBack]
      rw [e1, e2]; exact Relation.EqvGen.refl _
  · obtain ⟨x1, x2⟩ := x
    have hp := letterAt_crossRead hm hs ht hx
    simp only [crossNew, Prod.mk.injEq, not_or] at hn
    rcases hp with ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ <;> simp only at h1 h <;> subst h1
    · by_cases h' : x2 < m
      · simp only [crossBack, if_true, h', id]; exact Relation.EqvGen.refl _
      · obtain ⟨i, rfl⟩ : ∃ i, x2 = m + 2 + i := ⟨x2 - (m + 2), by omega⟩
        have e1 : crossBack m (0, m + 2 + i) = (0, i) := by
          simp only [crossBack, if_true, show ¬ m + 2 + i < m by omega, if_false]; congr 1; omega
        rw [id, e1]
        have := joinsAt_crossRead_table hm hs ht hc (S := S) (l := l) (z := z) (j := i + 1) (by omega)
        rw [cyc_mod_succ m i (by omega), show m + 1 + (i + 1) = m + 2 + i by omega] at this
        exact Relation.EqvGen.rel _ _ this
    · simp at hn
    · have e2 : crossBack m (2, x2) = (0, x2) := by simp [crossBack]
      rw [id, e2]
      have h1 := joinsAt_crossRead_id hm hs ht (S := S) (l := l) (z := z) (i := x2) h
      have h2 := joinsAt_crossRead_table hm hs ht hc (S := S) (l := l) (z := z) (j := x2 + 1) (by omega)
      rw [cyc_mod_succ m x2 h, show m + 1 + (x2 + 1) = m + 2 + x2 by omega] at h2
      exact (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h1)).trans _ _ _ (Relation.EqvGen.rel _ _ h2)
  · rw [runSrc_crossRead hm hs ht]
    simp only [runSrc, hm]
    rw [show lettersAt 0 (m + 1) false = lettersAt 0 m false ++ [((0, m), false)] by
      simp [lettersAt, List.range_succ]]
    rw [List.filter_append]
    simp only [List.filter_cons, List.filter_nil, keepP, crossNew, true_or, decide_true, Bool.not_true,
      Bool.false_eq_true, if_false, List.append_nil]
    simp only [lettersAt, List.filter_map, List.map_map, decide_false, Bool.not_false]
    rw [List.filter_eq_self.mpr, List.filter_eq_self.mpr]
    · apply List.map_congr_left
      intro i hi
      simp only [List.mem_range] at hi
      simp [crossBack, hi]
    · intro i _; simp [keepP]
    · intro i hi
      simp only [List.mem_range] at hi
      simp [keepP, crossNew]; omega
  · rw [runTgt_crossRead hm hs ht]
    simp only [runTgt, hm, List.filter_cons, keepP, crossNew, or_true, decide_true, Bool.not_true,
      Bool.false_eq_true, if_false]
    simp only [lettersAt, List.filter_map, List.map_map, decide_false, Bool.not_false]
    rw [List.filter_eq_self.mpr, List.filter_eq_self.mpr]
    · apply List.map_congr_left
      intro i _
      simp [crossBack]
    · intro i _; simp [keepP]
    · intro i _
      simp [keepP, crossNew]

/-! ## The occurrences -/

/-- An occurrence in the crossing back to the identity of the port: at its offset in the port. -/
def crossBB (β : OccBlock) : OccBlock := ⟨0, 0, if β.leaf = 0 ∧ β.port ≠ 0 then β.off - 1 else β.off, β.rev⟩

/-- An occurrence in the identity of the port forward to the source of the crossing table. -/
def crossBF (β : OccBlock) : OccBlock := ⟨0, 0, β.off, β.rev⟩

omit hs ht in
theorem occAt_identity_iff {Q : ℕ} {β : OccBlock} :
    OccAt W (CExpr.identity (S := S) a) Q β ↔ β.leaf = 0 ∧ β.port = 0 ∧ (β.off, β.rev) ∈ portOccs W Q a := by
  constructor
  · rintro ⟨e, he, h1, bp, hbp, h2, hk⟩
    simp only [leavesFrom, List.mem_singleton] at he
    subst he
    simp only [leafPorts, List.mem_singleton] at hbp
    subst hbp
    exact ⟨h1.symm, h2.symm, hk⟩
  · rintro ⟨h1, h2, hk⟩
    exact ⟨(0, .identity a), by simp [leavesFrom], h1.symm, (0, a), by simp [leafPorts], h2.symm, hk⟩

variable {Q : ℕ} (hos : portOccs W Q s = portOccs W Q a)
  (hot : portOccs W Q t = (portOccs W Q a).map fun kd => (kd.1 + 1, kd.2))

omit hm hs ht in
include hos hot in
theorem occAt_crossRead {β : OccBlock} (h : OccAt W (crossRead (S := S) l s t a z) Q β) :
    (β.leaf = 0 ∧ β.port = 0 ∧ (β.off, β.rev) ∈ portOccs W Q a) ∨
    (β.leaf = 0 ∧ β.port = (portWordAt W s).length ∧ 1 ≤ β.off ∧ (β.off - 1, β.rev) ∈ portOccs W Q a) ∨
    (β.leaf = 2 ∧ β.port = 0 ∧ (β.off, β.rev) ∈ portOccs W Q a) := by
  obtain ⟨e, he, h1, bp, hbp, h2, hk⟩ := h
  simp only [crossRead, leavesFrom, leafCount, List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · simp only [leafPorts, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hbp
    rcases hbp with rfl | rfl
    · left; exact ⟨h1.symm, h2.symm, by rw [← hos]; exact hk⟩
    · right; left
      rw [hot] at hk
      obtain ⟨kd, hkd, he⟩ := List.mem_map.mp hk
      simp only [Prod.mk.injEq] at he
      obtain ⟨e1, e2⟩ := he
      refine ⟨h1.symm, h2.symm, by omega, ?_⟩
      rw [← e1, ← e2, Nat.add_sub_cancel]; exact hkd
  · simp [leafPorts] at hbp
  · simp only [leafPorts, List.mem_singleton] at hbp
    subst hbp
    right; right; exact ⟨h1.symm, h2.symm, hk⟩

omit hm hs ht in
include hos in
theorem occAt_crossRead_src {o : ℕ} {r : Bool} (h : (o, r) ∈ portOccs W Q a) :
    OccAt W (crossRead (S := S) l s t a z) Q ⟨0, 0, o, r⟩ :=
  ⟨(0, .table l s t), by simp [crossRead, leavesFrom], rfl, (0, s), by simp [leafPorts], rfl, by rw [hos]; exact h⟩

omit hm hs ht in
include hot in
theorem occAt_crossRead_tgt {o : ℕ} {r : Bool} (h : (o, r) ∈ portOccs W Q a) :
    OccAt W (crossRead (S := S) l s t a z) Q ⟨0, (portWordAt W s).length, o + 1, r⟩ :=
  ⟨(0, .table l s t), by simp [crossRead, leavesFrom], rfl, ((portWordAt W s).length, t), by simp [leafPorts], rfl,
    by rw [hot]; exact List.mem_map.mpr ⟨(o, r), h, rfl⟩⟩

omit hm hs ht in
theorem occAt_crossRead_id {o : ℕ} {r : Bool} (h : (o, r) ∈ portOccs W Q a) :
    OccAt W (crossRead (S := S) l s t a z) Q ⟨2, 0, o, r⟩ :=
  ⟨(2, .identity a), by simp [crossRead, leavesFrom, leafCount], rfl, (0, a), by simp [leafPorts], rfl, h⟩

/-- The place of the letter `p` of an occurrence inside its port. -/
def occOff (L : ℕ) (o : ℕ) (r : Bool) (p : ℕ) : ℕ := if r then o + L - 1 - p else o + p

omit hs ht in
theorem occOff_lt {o : ℕ} {r : Bool} (h : (o, r) ∈ portOccs W Q a) {p : ℕ} (hp : p < (W.word Q).length) :
    occOff (W.word Q).length o r p < m := by
  have := portOccs_le_length W Q a _ h
  simp only at this
  unfold occOff; split <;> omega

include hc in
theorem chainStep_crossRead_table {o : ℕ} {r : Bool} (h : (o, r) ∈ portOccs W Q a) :
    ChainStep W (crossRead (S := S) l s t a z) Q ⟨0, 0, o, r⟩ ⟨0, (portWordAt W s).length, o + 1, r⟩ := by
  refine .inl ⟨l, s, t, by simp [crossRead, leavesFrom], rfl, rfl, rfl, fun p hp => ?_⟩
  have hl := occOff_lt hm h hp
  have e : (if r then o + 1 + (W.word Q).length - 1 - p else o + 1 + p) = occOff (W.word Q).length o r p + 1 := by
    unfold occOff; split <;> omega
  refine ⟨occOff (W.word Q).length o r p + 1, by rw [ht]; omega, ?_, ?_, rfl⟩
  · simp only [blockLetter, e]
  · simp only [blockLetter, Nat.zero_add, hs]
    rw [hc _ (by omega), show occOff (W.word Q).length o r p + 1 + m = occOff (W.word Q).length o r p + (m + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    unfold occOff; split <;> rfl

theorem chainStep_crossRead_comp {o : ℕ} {r : Bool} (h : (o, r) ∈ portOccs W Q a) :
    ChainStep W (crossRead (S := S) l s t a z) Q ⟨0, (portWordAt W s).length, o + 1, r⟩ ⟨2, 0, o, r⟩ := by
  refine .inr ⟨_, _, List.mem_cons_self .., fun p hp => ?_⟩
  have hl := occOff_lt hm h hp
  have e : (if r then o + 1 + (W.word Q).length - 1 - p else o + 1 + p) = occOff (W.word Q).length o r p + 1 := by
    unfold occOff; split <;> omega
  have e' : (if r then o + (W.word Q).length - 1 - p else o + p) = occOff (W.word Q).length o r p := rfl
  refine ⟨occOff (W.word Q).length o r p + 1, ?_, ?_⟩
  · simp only [runTgt, List.map_map]
    rw [List.getElem?_map, List.getElem?_range (by rw [ht]; omega)]
    simp only [Option.map_some, Function.comp, blockLetter, e]
  · simp only [runSrc, leafCount, lettersAt, hm, List.map_append, List.map_map]
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel, List.getElem?_map,
      List.getElem?_range hl, Option.map_some, Function.comp, blockLetter, e', Nat.zero_add]

omit hs ht in
theorem tgtN_identity_false : tgtN W (CExpr.identity (S := S) a) (fun _ => False) = (List.range m).map fun i => (0, i) := by
  simp only [tgtN, runTgt, lettersAt, hm]
  rw [List.filter_eq_self.mpr (fun _ _ => by simp [keepP])]
  simp [List.map_map, Function.comp_def]

omit hs ht in
theorem srcN_identity_false : srcN W (CExpr.identity (S := S) a) (fun _ => False) = (List.range m).map fun i => (0, i) := by
  simp only [srcN, runSrc, lettersAt, hm]
  rw [List.filter_eq_self.mpr (fun _ _ => by simp [keepP])]
  simp [List.map_map, Function.comp_def]

theorem tgtN_crossRead : tgtN W (crossRead (S := S) l s t a z) (crossNew m) = (List.range m).map fun i => (2, i) := by
  unfold tgtN
  rw [runTgt_crossRead hm hs ht]
  simp only [List.filter_cons, keepP, crossNew, or_true, decide_true, Bool.not_true, Bool.false_eq_true, if_false,
    lettersAt, List.filter_map, List.map_map]
  rw [List.filter_eq_self.mpr (fun i _ => by simp [keepP, crossNew])]
  simp [List.map_map, Function.comp_def]

theorem srcN_crossRead : srcN W (crossRead (S := S) l s t a z) (crossNew m) = (List.range m).map fun i => (0, i) := by
  unfold srcN
  rw [runSrc_crossRead hm hs ht, show lettersAt 0 (m + 1) false = lettersAt 0 m false ++ [((0, m), false)] by
    simp [lettersAt, List.range_succ], List.filter_append]
  simp only [List.filter_cons, List.filter_nil, keepP, crossNew, true_or, decide_true, Bool.not_true,
    Bool.false_eq_true, if_false, List.append_nil, lettersAt, List.filter_map, List.map_map]
  rw [List.filter_eq_self.mpr (fun i hi => by
    simp only [List.mem_range] at hi
    simp [keepP, crossNew, Function.comp_def]; omega)]
  simp [List.map_map, Function.comp_def]

omit hm hs ht in
theorem getElem?_range_pair {c m k : ℕ} {y : ℕ × ℕ} (h : ((List.range m).map fun i => (c, i))[k]? = some y) :
    k < m ∧ y = (c, k) := by
  rw [List.getElem?_map] at h
  by_cases hk : k < m
  · rw [List.getElem?_range hk] at h; simp at h; exact ⟨hk, h.symm⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at h; simp at h

include hc in
/-- **The occurrences of the crossing are simulated by those of the identity of the port**, when the source port of
the table has the occurrences of the port and the target port the same occurrences moved past the current. -/
theorem OccSim.cross {addr : ℕ → ℕ} {GO GB : ℕ → Prop}
    (hos : ∀ q, (GO q ∨ GB q) → portOccs W (addr q) s = portOccs W (addr q) a)
    (hot : ∀ q, (GO q ∨ GB q) → portOccs W (addr q) t = (portOccs W (addr q) a).map fun kd => (kd.1 + 1, kd.2)) :
    OccSim W (crossRead (S := S) l s t a z) (.identity a) (crossBack m) (crossNew m) (fun _ => False) addr GO GB
      (fun _ => crossBB) (fun _ => crossBF) := by
  have chainST : ∀ {Q o : ℕ} {r : Bool}, portOccs W Q s = portOccs W Q a →
      portOccs W Q t = (portOccs W Q a).map (fun kd => (kd.1 + 1, kd.2)) → (o, r) ∈ portOccs W Q a →
      ChainLinked W (crossRead (S := S) l s t a z) Q ⟨0, 0, o, r⟩ ⟨0, (portWordAt W s).length, o + 1, r⟩ :=
    fun h1 h2 h => Relation.EqvGen.rel _ _ ⟨occAt_crossRead_src h1 h, occAt_crossRead_tgt h2 h,
      chainStep_crossRead_table hm hs ht hc h⟩
  have chainTI : ∀ {Q o : ℕ} {r : Bool}, portOccs W Q t = (portOccs W Q a).map (fun kd => (kd.1 + 1, kd.2)) →
      (o, r) ∈ portOccs W Q a →
      ChainLinked W (crossRead (S := S) l s t a z) Q ⟨0, (portWordAt W s).length, o + 1, r⟩ ⟨2, 0, o, r⟩ :=
    fun h2 h => Relation.EqvGen.rel _ _ ⟨occAt_crossRead_tgt h2 h, occAt_crossRead_id h,
      chainStep_crossRead_comp hm hs ht h⟩
  have noStep : ∀ {Q : ℕ} {β β' : OccBlock}, ¬ ChainStep W (CExpr.identity (S := S) a) Q β β' := by
    rintro Q β β' (⟨l', s', t', h, -⟩ | ⟨T, Sr, h, -⟩)
    · simp [leavesFrom] at h
    · simp [compPairs] at h
  refine ⟨fun q hq p x hx => ?_, fun _ _ _ _ _ => id, fun q hq β hβ => ?_,
    fun q hq β β' _ _ h => absurd h noStep, fun q hq β hβ => ?_, fun q hq _ β ks hβ hks => ?_,
    fun q hq _ β ks hβ hks => ?_⟩
  · obtain ⟨hp, β, hβ, rfl⟩ := (occLetter_iff W _ _ p x).mp hx
    have hos' := hos q (.inl hq)
    have hot' := hot q (.inl hq)
    obtain ⟨b1, b2, b3, b4⟩ := β
    rcases occAt_crossRead hos' hot' hβ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ <;>
      simp only at h1 h2 h3 <;> subst h1 h2
    · have hl := occOff_lt hm h3 hp
      have hx' : blockLetter W (addr q) ⟨0, 0, b3, b4⟩ p = (0, occOff (W.word (addr q)).length b3 b4 p) := by
        simp [blockLetter, occOff]
      rw [hx']
      refine ⟨by simp only [crossNew, Prod.mk.injEq, not_or]; omega, _, (occLetter_iff W _ _ p _).mpr
        ⟨hp, ⟨0, 0, b3, b4⟩, (occAt_identity_iff hm).mpr ⟨rfl, rfl, h3⟩, rfl⟩, ?_⟩
      have e : crossBack m (0, occOff (W.word (addr q)).length b3 b4 p) =
          (0, occOff (W.word (addr q)).length b3 b4 p) := by simp only [crossBack, if_true, hl]
      rw [e, hx']
      exact Relation.EqvGen.refl _
    · have hl := occOff_lt hm h4 hp
      have hx' : blockLetter W (addr q) ⟨0, (portWordAt W s).length, b3, b4⟩ p =
          (0, m + 2 + occOff (W.word (addr q)).length (b3 - 1) b4 p) := by
        simp only [blockLetter, occOff, hs]; congr 1; split <;> omega
      rw [hx']
      refine ⟨by simp only [crossNew, Prod.mk.injEq, not_or]; omega, _, (occLetter_iff W _ _ p _).mpr
        ⟨hp, ⟨0, 0, b3 - 1, b4⟩, (occAt_identity_iff hm).mpr ⟨rfl, rfl, h4⟩, rfl⟩, ?_⟩
      have e : crossBack m (0, m + 2 + occOff (W.word (addr q)).length (b3 - 1) b4 p) =
          (0, occOff (W.word (addr q)).length (b3 - 1) b4 p) := by
        simp only [crossBack, if_true, show ¬ m + 2 + occOff (W.word (addr q)).length (b3 - 1) b4 p < m by omega,
          if_false]; congr 1; omega
      rw [e]
      simp only [blockLetter, occOff, Nat.zero_add]
      exact Relation.EqvGen.refl _
    · have hl := occOff_lt hm h3 hp
      have hx' : blockLetter W (addr q) ⟨2, 0, b3, b4⟩ p = (2, occOff (W.word (addr q)).length b3 b4 p) := by
        simp [blockLetter, occOff]
      rw [hx']
      refine ⟨by simp only [crossNew, Prod.mk.injEq, not_or]; omega, _, (occLetter_iff W _ _ p _).mpr
        ⟨hp, ⟨0, 0, b3, b4⟩, (occAt_identity_iff hm).mpr ⟨rfl, rfl, h3⟩, rfl⟩, ?_⟩
      simp only [crossBack, show (2 : ℕ) ≠ 0 by omega, if_false, blockLetter, occOff, Nat.zero_add]
      exact Relation.EqvGen.refl _
  · obtain ⟨b1, b2, b3, b4⟩ := β
    rcases occAt_crossRead (hos q (.inr hq)) (hot q (.inr hq)) hβ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3⟩ <;> simp only at h1 h2 h3 <;> subst h1 h2 <;> refine (occAt_identity_iff hm).mpr ⟨rfl, rfl, ?_⟩
    · simpa [crossBB] using h3
    · simpa [crossBB, hs] using h4
    · simpa [crossBB] using h3
  · obtain ⟨b1, b2, b3, b4⟩ := β
    have hos' := hos q (.inr hq)
    have hot' := hot q (.inr hq)
    rcases occAt_crossRead hos' hot' hβ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ <;>
      simp only at h1 h2 h3 <;> subst h1 h2
    · simp only [crossBF, crossBB]; exact Relation.EqvGen.refl _
    · have e : b3 = b3 - 1 + 1 := by omega
      have := chainST hos' hot' h4
      rw [← e] at this
      simp only [crossBF, crossBB, hs, show m + 1 ≠ 0 by omega, true_and, ne_eq, not_false_eq_true, if_true]
      rw [← hs]
      exact Relation.EqvGen.symm _ _ this
    · simp only [crossBF, crossBB, show (2 : ℕ) ≠ 0 by omega, false_and, if_false]
      exact Relation.EqvGen.symm _ _ ((chainST hos' hot' h3).trans _ _ _ (chainTI hot' h3))
  · obtain ⟨h1, h2, h3⟩ := (occAt_identity_iff hm).mp hβ
    obtain ⟨b1, b2, b3, b4⟩ := β
    simp only at h1 h2 h3
    subst h1 h2
    refine ⟨⟨2, 0, b3, b4⟩, occAt_crossRead_id h3, fun p hp => ?_, ?_⟩
    · have := hks p hp
      rw [tgtN_identity_false hm] at this
      obtain ⟨hk, he⟩ := getElem?_range_pair this
      rw [tgtN_crossRead hm hs ht, List.getElem?_map, List.getElem?_range hk]
      simp only [blockLetter, Prod.mk.injEq] at he ⊢
      simp [he.2]
    · simp only [crossBF]
      exact (chainST (hos q (.inr hq)) (hot q (.inr hq)) h3).trans _ _ _ (chainTI (hot q (.inr hq)) h3)
  · obtain ⟨h1, h2, h3⟩ := (occAt_identity_iff hm).mp hβ
    obtain ⟨b1, b2, b3, b4⟩ := β
    simp only at h1 h2 h3
    subst h1 h2
    refine ⟨⟨0, 0, b3, b4⟩, occAt_crossRead_src (hos q (.inr hq)) h3, fun p hp => ?_, ?_⟩
    · have := hks p hp
      rw [srcN_identity_false hm] at this
      rw [srcN_crossRead hm hs ht]
      exact this
    · simp only [crossBF]; exact Relation.EqvGen.refl _

end Cross

/-! ## The ports of the crossing tables -/

section Ports

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **The occurrences of a flattened node in a concatenation of a port with a letter** are those of the port, moved
past the letter when it comes first. -/
theorem portOccs_transAddr {q : ℕ} (hq : q < Cat.n1 ws) (b : Bool) {M : Letter} (hM : M ∈ Cat.letters) {X : ℕ}
    (hX : X < Cat.n0 ws) (after : Bool) :
    portOccs (Cat.plusProgram ws) X (Cat.transAddr ws q b M after, false) =
      if after then portOccs (Cat.plusProgram ws) X (q, b)
      else (portOccs (Cat.plusProgram ws) X (q, b)).map fun kd => (kd.1 + 1, kd.2) := by
  set T := Cat.transAddr ws q b M after
  have hn01 : Cat.n0 ws < Cat.n1 ws := by unfold PlusCatalogue.n1; omega
  have hT : 18 * Cat.n1 ws ≤ T := by simp only [T, PlusCatalogue.transAddr]; omega
  have hpn := Cat.portNode_lt ws q hq b
  have hla : Cat.leafAddr ws M < Cat.n1 ws := by
    have := List.idxOf_lt_length_iff.mpr hM; unfold PlusCatalogue.leafAddr PlusCatalogue.n1; omega
  have hlet : ∀ f, subOcc (Cat.plusProgram ws) X f (Cat.leafAddr ws M) = [] := fun f =>
    subOcc_of_letter ⟨_, _, getD_of_getElem? (Cat.getElem?_leafAddr ws M hM)⟩
      (by have := leaf_gt_n0 (Cat := Cat) (ws := ws) M; omega) f
  have hnode : (Cat.plusProgram ws).getD T .empty = if after then .cat (Cat.portNode ws q b) (Cat.leafAddr ws M)
      else .cat (Cat.leafAddr ws M) (Cat.portNode ws q b) :=
    getD_of_getElem? (Cat.getElem?_transAddr ws q hq b M hM after)
  have hport : (subOcc (Cat.plusProgram ws) X T (Cat.portNode ws q b)).map (fun kd => kd) = portOccs (Cat.plusProgram ws) X (q, b) := by
    rw [List.map_id', subOcc_fuel (Cat.plusProgram ws) X _ T (Cat.portNode ws q b + 1) (by omega) le_rfl]
    cases b
    · simp only [PlusCatalogue.portNode, Bool.false_eq_true, if_false, portOccs, List.map_id']
    · simp only [PlusCatalogue.portNode, if_true, PlusCatalogue.dualAddr, portOccs]
      rw [subOcc.eq_def]
      simp only [show Cat.n1 ws + q ≠ X by omega, if_false, List.nil_append, Cat.getD_dual ws q hq,
        show q < Cat.n1 ws + q by omega, if_true]
      rw [subOcc_fuel (Cat.plusProgram ws) X _ (Cat.n1 ws + q) (q + 1) (by omega) le_rfl]
  have hport' : subOcc (Cat.plusProgram ws) X T (Cat.portNode ws q b) = portOccs (Cat.plusProgram ws) X (q, b) := by rw [← hport, List.map_id']
  unfold portOccs
  simp only [Bool.false_eq_true, if_false, List.map_id']
  rw [subOcc.eq_def]
  simp only [show T ≠ X by omega, if_false, List.nil_append, hnode]
  cases after
  · simp only [Bool.false_eq_true, if_false, show Cat.leafAddr ws M < T by omega, if_true,
      show Cat.portNode ws q b < T by omega, hlet, List.nil_append, hport', Cat.word_leafAddr ws M hM,
      List.length_singleton]
    rfl
  · simp only [if_true, show Cat.leafAddr ws M < T by omega, show Cat.portNode ws q b < T by omega, hlet,
      List.map_nil, List.append_nil, hport']
    rfl

theorem crossTrans_lens {q : ℕ} (hq : q < Cat.n1 ws) (b : Bool) {M : Letter} (hM : M ∈ Cat.letters) (after : Bool) :
    (portWordAt (Cat.plusProgram ws) (Cat.transAddr ws q b M after, false)).length =
      (portWordAt (Cat.plusProgram ws) (q, b)).length + 1 := by
  rw [show portWordAt (Cat.plusProgram ws) (Cat.transAddr ws q b M after, false) =
      (Cat.plusProgram ws).word (Cat.transAddr ws q b M after) by simp [portWordAt],
    Cat.word_transAddr ws q hq b M hM after, word_portNode (Cat := Cat) (ws := ws) hq b]
  cases after <;> simp

theorem crossTrans_cont {q : ℕ} (hq : q < Cat.n1 ws) (b : Bool) {M : Letter} (hM : M ∈ Cat.letters) :
    ∀ j < (portWordAt (Cat.plusProgram ws) (q, b)).length + 1,
      tableCont (Cat.plusProgram ws) (Cat.transAddr ws q b M true, false)
        ((portWordAt (Cat.plusProgram ws) (q, b)).length + 1) j =
        (j + (portWordAt (Cat.plusProgram ws) (q, b)).length) % ((portWordAt (Cat.plusProgram ws) (q, b)).length + 1) := by
  intro j _
  simp only [tableCont, Bool.false_eq_true, if_false]
  rw [getD_of_getElem? (Cat.getElem?_transAddr ws q hq b M hM true)]
  simp only [if_true, Cat.word_leafAddr ws M hM, List.length_singleton]
  congr 1

/-- **The crossing of a current across a port of the expansion** (on the concatenation tables) is simulated by the
identity of the port, for the runs and for the occurrences of the flattened nodes. -/
theorem crossTrans_sim {q : ℕ} (hq : q < Cat.n1 ws) (b : Bool) {M N : Letter} (hM : M ∈ Cat.letters)
    (hN : N ∈ Cat.letters) (l : ℕ) (z : Fin P.R.letters) {addr : ℕ → ℕ} {GO GB : ℕ → Prop}
    (haddr : ∀ x, (GO x ∨ GB x) → addr x < Cat.n0 ws) :
    RunSim (Cat.plusProgram ws)
      (crossRead (S := P.R.signature) l (Cat.transAddr ws q b M true, false) (Cat.transAddr ws q b N false, false) (q, b) z)
      (.identity (q, b)) (crossBack (portWordAt (Cat.plusProgram ws) (q, b)).length)
      (crossNew (portWordAt (Cat.plusProgram ws) (q, b)).length) (fun _ => False) ∧
    OccSim (Cat.plusProgram ws)
      (crossRead (S := P.R.signature) l (Cat.transAddr ws q b M true, false) (Cat.transAddr ws q b N false, false) (q, b) z)
      (.identity (q, b)) (crossBack (portWordAt (Cat.plusProgram ws) (q, b)).length)
      (crossNew (portWordAt (Cat.plusProgram ws) (q, b)).length) (fun _ => False) addr GO GB
      (fun _ => crossBB) (fun _ => crossBF) := by
  have hs := crossTrans_lens (Cat := Cat) hq b hM true
  have ht := crossTrans_lens (Cat := Cat) hq b hN false
  have hc := crossTrans_cont (Cat := Cat) hq b hM
  refine ⟨RunSim.cross rfl hs ht hc, OccSim.cross rfl hs ht hc (fun x hx => ?_) (fun x hx => ?_)⟩
  · rw [portOccs_transAddr hq b hM (haddr x hx) true]; rfl
  · rw [portOccs_transAddr hq b hN (haddr x hx) false]; rfl

end Ports

end SymPlGH.Paper.Section14Record
