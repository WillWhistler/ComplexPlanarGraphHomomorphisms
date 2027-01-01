module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMergeRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormFlat
public import SymPlGH.Paper.Section14RecordPlusCloseNodes

/-!
# The occurrences at the sides of a merged crossing (Lemma 14.40)

The node `P` of two merged crossings is a concatenation of the nodes of the two crossings, through a dual when their
passages differ (`mergeNodes`). By the occurrences of a node in a concatenation and in a dual of the program of the
expansion (`PlusCatalogue.FlatCat`), the occurrences of an old node at a side of the merged crossing are those at the
same side of the two crossings, the inner one moved on by the letters of the outer (`occ_cat_false`, `occ_cat_true`,
`occ_dual_false`, `occ_dual_true`), each side read through its passage; and the new nodes occur once at each side, at
letters joined across the crossing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} (Cat : PlusCatalogue Pd)

theorem portOccs_true_eq (ws : WordProgram) (Q a : ℕ) :
    portOccs ws Q (a, true) = (portOccs ws Q (a, false)).map
      fun kd => ((ws.word a).length - kd.1 - (ws.word Q).length, !kd.2) := by
  unfold portOccs; simp [List.map_map, Function.comp]

/-- The length of the word of the program of the expansion at the address of a node. -/
abbrev plusLen (ws : WordProgram) (a : ℕ) : ℕ := ((Cat.plusProgram ws).word (Cat.flatAddr ws a)).length

theorem plusOcc_bound {ws : WordProgram} {Q a : ℕ} {b : Bool} {kd : ℕ × Bool}
    (h : kd ∈ portOccs (Cat.plusProgram ws) Q (Cat.flatAddr ws a, b)) :
    kd.1 + ((Cat.plusProgram ws).word Q).length ≤ plusLen Cat ws a := by
  have := portOccs_bound (Cat.plusProgram ws) Q _ kd h
  unfold portWordAt at this
  simp only [] at this
  split_ifs at this
  · rw [length_dualWord] at this; exact this
  · exact this

section Laws

variable {Cat} (hF : Cat.FlatCat) {ws : WordProgram} (hb : Backward ws) {i q : ℕ} (hi : i < ws.length)
  (hq : q < ws.length) (hiq : i ≠ q)
include hF hb hi hq hiq

/-- **The occurrences of an old node in a concatenation, read forwards.** -/
theorem occ_cat_false {a c : ℕ} (hn : ws.getD i .empty = .cat a c) (kd : ℕ × Bool) :
    kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws i, false) ↔
      kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws a, false) ∨
      (plusLen Cat ws a ≤ kd.1 ∧
        (kd.1 - plusLen Cat ws a, kd.2) ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws c, false)) := by
  rw [(hF ws hb i hi q hq).1 a c hn, if_neg hiq, List.nil_append, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨kd', hkd', rfl⟩)
    · exact .inl h
    · exact .inr ⟨by simp, by simpa using hkd'⟩
  · rintro (h | ⟨hle, h⟩)
    · exact .inl h
    · exact .inr ⟨_, h, by simp [Nat.sub_add_cancel hle]⟩

/-- **The occurrences of an old node in a concatenation, read as its dual.** -/
theorem occ_cat_true {a c : ℕ} (hn : ws.getD i .empty = .cat a c)
    (hlen : plusLen Cat ws i = plusLen Cat ws a + plusLen Cat ws c) (kd : ℕ × Bool) :
    kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws i, true) ↔
      kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws c, true) ∨
      (plusLen Cat ws c ≤ kd.1 ∧
        (kd.1 - plusLen Cat ws c, kd.2) ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws a, true)) := by
  rw [portOccs_true_eq, portOccs_true_eq, portOccs_true_eq, (hF ws hb i hi q hq).1 a c hn, if_neg hiq,
    List.nil_append]
  simp only [List.map_append, List.mem_append, List.mem_map, List.map_map, Function.comp]
  simp only [plusLen] at hlen ⊢
  rw [hlen]
  constructor
  · rintro (⟨kd', hkd', rfl⟩ | ⟨kd', hkd', rfl⟩)
    · have hb' := plusOcc_bound Cat hkd'
      simp only [plusLen] at hb'
      right
      refine ⟨by simp; omega, kd', hkd', ?_⟩
      simp only [Prod.mk.injEq, and_true]; omega
    · have hb' := plusOcc_bound Cat hkd'
      simp only [plusLen] at hb'
      left
      exact ⟨kd', hkd', by simp only [Prod.mk.injEq, and_true]; omega⟩
  · rintro (⟨kd', hkd', rfl⟩ | ⟨hle, kd', hkd', e⟩)
    · have hb' := plusOcc_bound Cat hkd'
      simp only [plusLen] at hb'
      right
      exact ⟨(kd'.1, kd'.2), by simpa using hkd', by simp only [Prod.mk.injEq, and_true]; omega⟩
    · have hb' := plusOcc_bound Cat hkd'
      simp only [plusLen] at hb'
      left
      refine ⟨kd', hkd', ?_⟩
      obtain ⟨k, b⟩ := kd
      simp only [Prod.mk.injEq] at e ⊢
      exact ⟨by omega, e.2⟩

/-- **The occurrences of an old node in a dual, read forwards.** -/
theorem occ_dual_false {a : ℕ} (hn : ws.getD i .empty = .dual a) (kd : ℕ × Bool) :
    kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws i, false) ↔
      kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws a, true) := by
  rw [(hF ws hb i hi q hq).2.1 a hn, if_neg hiq, List.nil_append]

/-- **The occurrences of an old node in a dual, read as its dual.** -/
theorem occ_dual_true {a : ℕ} (hn : ws.getD i .empty = .dual a) (hlen : plusLen Cat ws i = plusLen Cat ws a)
    (kd : ℕ × Bool) :
    kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws i, true) ↔
      kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws a, false) := by
  rw [portOccs_true_eq, (hF ws hb i hi q hq).2.1 a hn, if_neg hiq, List.nil_append, portOccs_true_eq]
  simp only [List.map_map, Function.comp, List.mem_map]
  simp only [plusLen] at hlen ⊢
  rw [hlen]
  constructor
  · rintro ⟨kd', hkd', rfl⟩
    have hb' := plusOcc_bound Cat hkd'
    simp only [plusLen] at hb'
    have e : (plusLen Cat ws a - (plusLen Cat ws a - kd'.1 - ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length) -
        ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length, !!kd'.2) = kd' := by
      obtain ⟨k, b⟩ := kd'; simp only [plusLen, Bool.not_not, Prod.mk.injEq, and_true] at hb' ⊢; omega
    rw [e]; exact hkd'
  · intro hkd
    have hb' := plusOcc_bound Cat hkd
    simp only [plusLen] at hb'
    refine ⟨kd, hkd, ?_⟩
    obtain ⟨k, b⟩ := kd; simp only [Bool.not_not, Prod.mk.injEq, and_true] at hb' ⊢; omega

end Laws

/-! ## The lengths and the new nodes -/

section Nodes

variable {Cat} {ws : WordProgram}

theorem plusLen_cat {i a c : ℕ} (hi : i < ws.length) (ha : a < i) (hc : c < i) (hn : ws.getD i .empty = .cat a c) :
    plusLen Cat ws i = plusLen Cat ws a + plusLen Cat ws c := by
  unfold plusLen
  rw [Cat.word_flatAddr _ _ hi, Cat.word_flatAddr _ _ (by omega), Cat.word_flatAddr _ _ (by omega),
    word_eq_readBefore ws i, hn]
  simp [WordNode.read, ha, hc]

theorem plusLen_dual {i a : ℕ} (hi : i < ws.length) (ha : a < i) (hn : ws.getD i .empty = .dual a) :
    plusLen Cat ws i = plusLen Cat ws a := by
  unfold plusLen
  rw [Cat.word_flatAddr _ _ hi, Cat.word_flatAddr _ _ (by omega), word_eq_readBefore ws i, hn]
  simp only [WordNode.read, ha, if_true, Cat.flatMap_wl_dualWord, length_dualWord]

variable (hF : Cat.FlatCat) (hb : Backward ws)
include hF hb

/-- **A concatenation occurs once in itself.** -/
theorem occ_self_cat {i a c : ℕ} (hi : i < ws.length) (ha : a < i) (hc : c < i)
    (hn : ws.getD i .empty = .cat a c) :
    portOccs (Cat.plusProgram ws) (Cat.flatAddr ws i) (Cat.flatAddr ws i, false) = [(0, false)] := by
  rw [(hF ws hb i hi i hi).1 a c hn, if_pos (rfl : i = i),
    portOccs_of_lt _ ((hF ws hb a (by omega) i hi).2.2 ha),
    portOccs_of_lt _ ((hF ws hb c (by omega) i hi).2.2 hc)]
  rfl

/-- **A dual occurs once in itself.** -/
theorem occ_self_dual {i a : ℕ} (hi : i < ws.length) (ha : a < i) (hn : ws.getD i .empty = .dual a) :
    portOccs (Cat.plusProgram ws) (Cat.flatAddr ws i) (Cat.flatAddr ws i, false) = [(0, false)] := by
  rw [(hF ws hb i hi i hi).2.1 a hn, if_pos (rfl : i = i), portOccs_of_lt _ ((hF ws hb a (by omega) i hi).2.2 ha)]
  rfl

end Nodes

theorem portOccs_true_single {ws : WordProgram} {Q a : ℕ} {kd : ℕ × Bool} (h : portOccs ws Q (a, false) = [kd]) :
    portOccs ws Q (a, true) = [((ws.word a).length - kd.1 - (ws.word Q).length, !kd.2)] := by
  rw [portOccs_true_eq, h]; rfl

theorem sideDual_of_lookup {r : Record} {κ : ℕ} {v : Bool} (h : (Record.crossingInvs r).lookup κ = some v) :
    Record.sideDual r κ 0 = !v ∧ Record.sideDual r κ 1 = v := by
  unfold Record.sideDual; rw [h]; exact ⟨rfl, rfl⟩

/-! ## The occurrence facts of a merging -/

/-- **The occurrences at the sides of a merged crossing**: the clauses `lenP`, `occNear`, `occFar` and `newKey` of
`Record.MergeItems`. -/
structure Record.MergeOcc (r r' : Record) (key k₁ k₂ p₁ p₂ P D : ℕ) : Prop where
  lenP : Record.itemLen Cat r P = Record.itemLen Cat r p₁ + Record.itemLen Cat r p₂
  occNear : ∀ q < r.program.length, q ≠ P → q ≠ D → ∀ kd : ℕ × Bool,
    kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program P, Record.sideDual r' key 0) ↔
    kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program p₁, Record.sideDual r k₁ 0) ∨
    (Record.itemLen Cat r p₁ ≤ kd.1 ∧ (kd.1 - Record.itemLen Cat r p₁, kd.2) ∈
      portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
        (Cat.flatAddr r.program p₂, Record.sideDual r k₂ 0))
  occFar : ∀ q < r.program.length, q ≠ P → q ≠ D → ∀ kd : ℕ × Bool,
    kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program P, Record.sideDual r' key 1) ↔
    kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program p₂, Record.sideDual r k₂ 1) ∨
    (Record.itemLen Cat r p₂ ≤ kd.1 ∧ (kd.1 - Record.itemLen Cat r p₂, kd.2) ∈
      portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
        (Cat.flatAddr r.program p₁, Record.sideDual r k₁ 1))
  newKey : ∀ q, (q = P ∨ q = D) → ∃ kd₀ kd₁ : ℕ × Bool,
    (∀ kd, kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program P, Record.sideDual r' key 0) ↔ kd = kd₀) ∧
    (∀ kd, kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program P, Record.sideDual r' key 1) ↔ kd = kd₁) ∧
    ∀ p < Record.itemLen Cat r q, occPos (Record.itemLen Cat r q) kd₀ p + occPos (Record.itemLen Cat r q) kd₁ p + 1 =
      Record.itemLen Cat r p₁ + Record.itemLen Cat r p₂

section Facts

variable {Cat}

theorem itemLen_plus {r : Record} {x : ℕ} (hx : x < r.program.length) :
    Record.itemLen Cat r x = plusLen Cat r.program x := by
  unfold Record.itemLen plusLen; rw [Cat.word_flatAddr _ _ hx]; rfl

theorem occPos_pair {n p : ℕ} (hp : p < n) (a : ℕ) :
    occPos n (a, true) p + occPos n (a, false) p + 1 = 2 * a + n := by
  unfold occPos; simp; omega

variable (hF : Cat.FlatCat) {r r' : Record} (hb : Backward r.program)
include hF hb

/-- The new concatenation occurs once at each side of the merged crossing, read both ways. -/
theorem newKey_self {P a c : ℕ} (hPl : P < r.program.length) (ha : a < P) (hc : c < P)
    (hn : r.program.getD P .empty = .cat a c) (s₀ s₁ : Bool) (hs : s₁ = !s₀) :
    ∃ kd₀ kd₁ : ℕ × Bool,
      (∀ kd, kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program P)
        (Cat.flatAddr r.program P, s₀) ↔ kd = kd₀) ∧
      (∀ kd, kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program P)
        (Cat.flatAddr r.program P, s₁) ↔ kd = kd₁) ∧
      ∀ p < Record.itemLen Cat r P, occPos (Record.itemLen Cat r P) kd₀ p + occPos (Record.itemLen Cat r P) kd₁ p + 1 =
        Record.itemLen Cat r P := by
  have e₀ := occ_self_cat hF hb hPl ha hc hn
  have e₁ := portOccs_true_single e₀
  simp only [Nat.sub_zero, Nat.sub_self, Bool.not_false] at e₁
  subst hs
  cases s₀
  · refine ⟨(0, false), (0, true), by rw [e₀]; simp, by simp only [Bool.not_false]; rw [e₁]; simp, fun p hp => ?_⟩
    have := occPos_pair hp 0; omega
  · refine ⟨(0, true), (0, false), by rw [e₁]; simp, by simp only [Bool.not_true]; rw [e₀]; simp, fun p hp => ?_⟩
    have := occPos_pair hp 0; omega

/-- **The occurrence facts of a merging by one passage**: the node is the concatenation of the two nodes, the outer
first when the passage is inverse. -/
theorem mergeOcc_same {key k₁ k₂ p₁ p₂ P : ℕ} (v : Bool)
    (hl : p₁ < P ∧ p₂ < P ∧ P < r.program.length)
    (hP : r.program.getD P .empty = if v then .cat p₁ p₂ else .cat p₂ p₁)
    (h₁ : (Record.crossingInvs r).lookup k₁ = some v) (h₂ : (Record.crossingInvs r).lookup k₂ = some v)
    (hk : (Record.crossingInvs r').lookup key = some v) :
    Record.MergeOcc Cat r r' key k₁ k₂ p₁ p₂ P P := by
  obtain ⟨hp₁, hp₂, hPl⟩ := hl
  obtain ⟨s₁₀, s₁₁⟩ := sideDual_of_lookup h₁
  obtain ⟨s₂₀, s₂₁⟩ := sideDual_of_lookup h₂
  obtain ⟨sk₀, sk₁⟩ := sideDual_of_lookup hk
  have i₁ : Record.itemLen Cat r p₁ = plusLen Cat r.program p₁ := itemLen_plus (by omega)
  have i₂ : Record.itemLen Cat r p₂ = plusLen Cat r.program p₂ := itemLen_plus (by omega)
  cases v
  · simp only [Bool.false_eq_true, ite_false] at hP
    have hlen := plusLen_cat (Cat := Cat) hPl hp₂ hp₁ hP
    refine ⟨by rw [itemLen_plus hPl, i₁, i₂, hlen]; omega, fun q hq hqP _ kd => ?_, fun q hq hqP _ kd => ?_,
      fun q hq => ?_⟩
    · simp only [i₁, i₂]
      rw [sk₀, s₁₀, s₂₀, Bool.not_false, occ_cat_true hF hb hPl hq (Ne.symm hqP) hP hlen]
    · simp only [i₁, i₂]
      rw [sk₁, s₁₁, s₂₁, occ_cat_false hF hb hPl hq (Ne.symm hqP) hP]
    · have hq' : q = P := by rcases hq with rfl | rfl <;> rfl
      subst hq'
      obtain ⟨kd₀, kd₁, a₀, a₁, a₂⟩ := newKey_self (r := r) hF hb hPl hp₂ hp₁ hP true false rfl
      refine ⟨kd₀, kd₁, by rw [sk₀]; exact a₀, by rw [sk₁]; exact a₁, fun p hp => ?_⟩
      rw [i₁, i₂]
      rw [a₂ p hp, itemLen_plus hPl, hlen]; omega
  · simp only [ite_true] at hP
    have hlen := plusLen_cat (Cat := Cat) hPl hp₁ hp₂ hP
    refine ⟨by rw [itemLen_plus hPl, i₁, i₂, hlen], fun q hq hqP _ kd => ?_, fun q hq hqP _ kd => ?_, fun q hq => ?_⟩
    · simp only [i₁, i₂]
      rw [sk₀, s₁₀, s₂₀, Bool.not_true, occ_cat_false hF hb hPl hq (Ne.symm hqP) hP]
    · simp only [i₁, i₂]
      rw [sk₁, s₁₁, s₂₁, occ_cat_true hF hb hPl hq (Ne.symm hqP) hP hlen]
    · have hq' : q = P := by rcases hq with rfl | rfl <;> rfl
      subst hq'
      obtain ⟨kd₀, kd₁, a₀, a₁, a₂⟩ := newKey_self (r := r) hF hb hPl hp₁ hp₂ hP false true rfl
      refine ⟨kd₀, kd₁, by rw [sk₀]; exact a₀, by rw [sk₁]; exact a₁, fun p hp => ?_⟩
      rw [i₁, i₂]
      rw [a₂ p hp, itemLen_plus hPl, hlen]

/-- **The occurrence facts of a merging of an inverse outer crossing with a direct inner one**: the node is the
inner node followed by the dual of the outer. -/
theorem mergeOcc_tf {key k₁ k₂ p₁ p₂ P D : ℕ}
    (hl : p₁ < D ∧ p₂ < D ∧ D < P ∧ P < r.program.length)
    (hD : r.program.getD D .empty = .dual p₁) (hP : r.program.getD P .empty = .cat p₂ D)
    (h₁ : (Record.crossingInvs r).lookup k₁ = some true) (h₂ : (Record.crossingInvs r).lookup k₂ = some false)
    (hk : (Record.crossingInvs r').lookup key = some false) :
    Record.MergeOcc Cat r r' key k₁ k₂ p₁ p₂ P D := by
  obtain ⟨hp₁, hp₂, hDP, hPl⟩ := hl
  obtain ⟨s₁₀, s₁₁⟩ := sideDual_of_lookup h₁
  obtain ⟨s₂₀, s₂₁⟩ := sideDual_of_lookup h₂
  obtain ⟨sk₀, sk₁⟩ := sideDual_of_lookup hk
  have hDl : D < r.program.length := by omega
  have hlenD := plusLen_dual (Cat := Cat) hDl hp₁ hD
  have hlen := plusLen_cat (Cat := Cat) hPl (by omega) hDP hP
  have i₁ : Record.itemLen Cat r p₁ = plusLen Cat r.program p₁ := itemLen_plus (by omega)
  have i₂ : Record.itemLen Cat r p₂ = plusLen Cat r.program p₂ := itemLen_plus (by omega)
  refine ⟨by rw [itemLen_plus hPl, i₁, i₂, hlen, hlenD]; omega, fun q hq hqP hqD kd => ?_, fun q hq hqP hqD kd => ?_,
    fun q hq => ?_⟩
  · simp only [i₁, i₂]
    rw [sk₀, s₁₀, s₂₀, Bool.not_false, Bool.not_true, occ_cat_true hF hb hPl hq (Ne.symm hqP) hP hlen,
      occ_dual_true hF hb hDl hq (Ne.symm hqD) hD hlenD, hlenD]
  · simp only [i₁, i₂]
    rw [sk₁, s₁₁, s₂₁, occ_cat_false hF hb hPl hq (Ne.symm hqP) hP, occ_dual_false hF hb hDl hq (Ne.symm hqD) hD]
  · rcases hq with rfl | rfl
    · obtain ⟨kd₀, kd₁, a₀, a₁, a₂⟩ := newKey_self (r := r) hF hb hPl (by omega) hDP hP true false rfl
      refine ⟨kd₀, kd₁, by rw [sk₀]; exact a₀, by rw [sk₁]; exact a₁, fun p hp => ?_⟩
      rw [i₁, i₂]
      rw [a₂ p hp, itemLen_plus hPl, hlen, hlenD]; omega
    · have eF : portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program P, false) =
          [(plusLen Cat r.program p₂, false)] := by
        rw [(hF r.program hb P hPl q hDl).1 p₂ q hP, if_neg (by omega),
          portOccs_of_lt _ ((hF r.program hb p₂ (by omega) q hDl).2.2 hp₂), occ_self_dual hF hb hDl hp₁ hD]
        simp
      have eT := portOccs_true_single eF
      have hz : plusLen Cat r.program P - plusLen Cat r.program p₂ - plusLen Cat r.program q = 0 := by
        rw [hlen, hlenD]; omega
      simp only [Bool.not_false] at eT
      refine ⟨(0, true), (plusLen Cat r.program p₂, false), ?_, ?_, fun p hp => ?_⟩
      · intro kd; rw [sk₀, Bool.not_false, eT, List.mem_singleton]
        show kd = (plusLen Cat r.program P - plusLen Cat r.program p₂ - plusLen Cat r.program q, true) ↔ _
        rw [hz]
      · intro kd; rw [sk₁, eF, List.mem_singleton]
      · rw [i₁, i₂, itemLen_plus hDl] at *
        unfold occPos; simp; omega

/-- **The occurrence facts of a merging of a direct outer crossing with an inverse inner one**: the node is the
dual of the inner node followed by the outer. -/
theorem mergeOcc_ft {key k₁ k₂ p₁ p₂ P D : ℕ}
    (hl : p₁ < D ∧ p₂ < D ∧ D < P ∧ P < r.program.length)
    (hD : r.program.getD D .empty = .dual p₂) (hP : r.program.getD P .empty = .cat D p₁)
    (h₁ : (Record.crossingInvs r).lookup k₁ = some false) (h₂ : (Record.crossingInvs r).lookup k₂ = some true)
    (hk : (Record.crossingInvs r').lookup key = some false) :
    Record.MergeOcc Cat r r' key k₁ k₂ p₁ p₂ P D := by
  obtain ⟨hp₁, hp₂, hDP, hPl⟩ := hl
  obtain ⟨s₁₀, s₁₁⟩ := sideDual_of_lookup h₁
  obtain ⟨s₂₀, s₂₁⟩ := sideDual_of_lookup h₂
  obtain ⟨sk₀, sk₁⟩ := sideDual_of_lookup hk
  have hDl : D < r.program.length := by omega
  have hlenD := plusLen_dual (Cat := Cat) hDl hp₂ hD
  have hlen := plusLen_cat (Cat := Cat) hPl hDP (by omega) hP
  have i₁ : Record.itemLen Cat r p₁ = plusLen Cat r.program p₁ := itemLen_plus (by omega)
  have i₂ : Record.itemLen Cat r p₂ = plusLen Cat r.program p₂ := itemLen_plus (by omega)
  refine ⟨by rw [itemLen_plus hPl, i₁, i₂, hlen, hlenD]; omega, fun q hq hqP hqD kd => ?_, fun q hq hqP hqD kd => ?_,
    fun q hq => ?_⟩
  · simp only [i₁, i₂]
    rw [sk₀, s₁₀, s₂₀, Bool.not_false, Bool.not_true, occ_cat_true hF hb hPl hq (Ne.symm hqP) hP hlen,
      occ_dual_true hF hb hDl hq (Ne.symm hqD) hD hlenD]
  · simp only [i₁, i₂]
    rw [sk₁, s₁₁, s₂₁, occ_cat_false hF hb hPl hq (Ne.symm hqP) hP, occ_dual_false hF hb hDl hq (Ne.symm hqD) hD,
      hlenD]
  · rcases hq with rfl | rfl
    · obtain ⟨kd₀, kd₁, a₀, a₁, a₂⟩ := newKey_self (r := r) hF hb hPl hDP (by omega) hP true false rfl
      refine ⟨kd₀, kd₁, by rw [sk₀]; exact a₀, by rw [sk₁]; exact a₁, fun p hp => ?_⟩
      rw [i₁, i₂]
      rw [a₂ p hp, itemLen_plus hPl, hlen, hlenD]; omega
    · have eF : portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program P, false) =
          [(0, false)] := by
        rw [(hF r.program hb P hPl q hDl).1 q p₁ hP, if_neg (by omega), occ_self_dual hF hb hDl hp₂ hD,
          portOccs_of_lt _ ((hF r.program hb p₁ (by omega) q hDl).2.2 hp₁)]
        simp
      have eT := portOccs_true_single eF
      simp only [Bool.not_false, Nat.sub_zero] at eT
      refine ⟨(plusLen Cat r.program p₁, true), (0, false), ?_, ?_, fun p hp => ?_⟩
      · intro kd; rw [sk₀, Bool.not_false, eT, List.mem_singleton]
        show kd = (plusLen Cat r.program P - plusLen Cat r.program q, true) ↔ _
        rw [hlen, hlenD]; simp
      · intro kd; rw [sk₁, eF, List.mem_singleton]
      · rw [i₁, i₂, itemLen_plus hDl, hlenD] at *
        unfold occPos; simp; omega

end Facts

/-! ## New nodes occur nowhere in a renamed record -/

/-- **A node outside a renamed program occurs in none of its nodes.** -/
theorem subOcc_outside {A A' : WordProgram} {σ : ℕ → ℕ} (h : ProgRename A A' σ) {Q : ℕ} (hQ : ∀ a, σ a ≠ Q) :
    ∀ f a, subOcc A' Q f (σ a) = []
  | 0, _ => rfl
  | f + 1, a => by
    simp only [subOcc, hQ a, if_false, List.nil_append]
    rw [h.node a]
    rcases hn : A.getD a .empty with _ | ⟨c, o⟩ | ⟨c, d⟩ | c
    · rfl
    · rfl
    · simp only [WordNode.map]
      rw [subOcc_outside h hQ f c, subOcc_outside h hQ f d]
      simp
    · simp only [WordNode.map]
      rw [subOcc_outside h hQ f c]
      simp

theorem portOccs_outside {A A' : WordProgram} {σ : ℕ → ℕ} (h : ProgRename A A' σ) {Q : ℕ} (hQ : ∀ a, σ a ≠ Q)
    (a : ℕ) (b : Bool) : portOccs A' Q (σ a, b) = [] := by
  unfold portOccs; rw [subOcc_outside h hQ]; rfl

variable (K : RecordKit)

/-- **A node occurs nowhere in a record** whose contents read only renamed ports of a program that the node lies
outside of, and whose crossings and readout leaves are by earlier nodes. -/
theorem Record.absent_of_outside {r : Record} {q : ℕ} {σ : ℕ → ℕ} {A : WordProgram}
    (h : ProgRename A (Cat.plusProgram r.program) σ) (hQ : ∀ a, σ a ≠ Cat.flatAddr r.program q)
    (hports : ∀ f < r.faces.length, ∀ e ∈ leavesFrom (Record.nodeTagged Cat K r (Record.faceContent r f)) 0,
      ∀ bp ∈ leafPorts (Cat.plusProgram r.program) e.2, ∃ a, bp.2.1 = σ a)
    (hcross : ∀ x ∈ Record.crossingItems r, Cat.flatAddr r.program x.2 < Cat.flatAddr r.program q)
    (hread : ∀ x ∈ Record.readoutItems r, Cat.flatAddr r.program x.2.1 < Cat.flatAddr r.program q) :
    (∀ p x, ¬ Record.WOcc Cat K r q p x) ∧ ∀ B, ¬ Record.WBlockAt Cat K r q B := by
  have hnode : ∀ p', ((∃ κ, (κ, p') ∈ Record.crossingItems r) ∨ ∃ κ d, (κ, p', d) ∈ Record.readoutItems r) →
      ∀ b, portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program p', b) = [] := by
    rintro p' (⟨κ, hκ⟩ | ⟨κ, d, hκ⟩) b
    · exact portOccs_of_lt _ (hcross _ hκ)
    · exact portOccs_of_lt _ (hread _ hκ)
  have hport : ∀ f < r.faces.length, ∀ e ∈ leavesFrom (Record.nodeTagged Cat K r (Record.faceContent r f)) 0,
      ∀ bp ∈ leafPorts (Cat.plusProgram r.program) e.2,
        portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) bp.2 = [] := by
    intro f hf e he bp hbp
    obtain ⟨a, ha⟩ := hports f hf e he bp hbp
    rw [show bp.2 = (σ a, bp.2.2) by rw [← ha]]
    exact portOccs_outside h hQ a _
  refine ⟨fun p x hx => ?_, fun B hB => ?_⟩
  · cases x with
    | content f y =>
      obtain ⟨hf, -, e, he, bp, hbp, kd, hkd, -⟩ := hx
      rw [hport f hf e he bp hbp] at hkd; simp at hkd
    | side κ c k =>
      obtain ⟨-, -, p', hp', kd, hkd, -⟩ := hx
      rw [hnode p' (by rcases hp' with h' | ⟨d, h'⟩; exacts [.inl ⟨κ, h'⟩, .inr ⟨κ, d, h'⟩])] at hkd
      simp at hkd
  · cases B with
    | content f X =>
      obtain ⟨hf, e, he, -, bp, hbp, -, hkd⟩ := hB
      rw [hport f hf e he bp hbp] at hkd; simp at hkd
    | side κ c off rev =>
      obtain ⟨-, p', hp', hkd⟩ := hB
      rw [hnode p' (by rcases hp' with h' | ⟨d, h'⟩; exacts [.inl ⟨κ, h'⟩, .inr ⟨κ, d, h'⟩])] at hkd
      simp at hkd

end SymPlGH.Paper.Section14Record
