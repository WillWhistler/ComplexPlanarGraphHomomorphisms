module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitChains
public import SymPlGH.Paper.Section14RecordPlusRunsSimOccParts
public import SymPlGH.Paper.Section14RecordPlusRunsSimTransportCup
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansFacts

/-!
# The occurrences in the emitted vector of an unshaded doubled leaf (Lemma 14.40, (R3))

The emitted vector of the unshaded doubled leaf, before its last rotation, expands to
`B₀ ; ((H₀ ⊗ cup_M) ; (J ⊗ 1_{M^∨}))` on the left side and to `B₀ ; ((cup_{M^∨} ⊗ H₀) ; (1_{M^∨} ⊗ J))` on the
right side (`emitE`), for the base vector `B₀` of the other wire, its gathering map `H₀` and the map `J` of the aligned
form. Its occurrences lie in `B₀`, in `H₀`, at the cup, at the identity or in `J` (`emitE_occ_cases`); those of `J` are
occurrences and chains of the whole moved past `emitOJ` leaves (`emitE_occAt_J`, `emitE_chainLinked_J`), and its
target is that of `J` moved, with the letters of the identity before it on the right side and after it on the left
side (`emitE_runTgt`). An occurrence at the cup is joined to the one at the identity by the band of the composite: on
the left side through the dual half of the cup (`emitE_band_left`), on the right side through its first half
(`emitE_band_right`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section EmitExpr

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

/-- **The expansion of the emitted vector before its last rotation** (see the head of the file). -/
def emitE (side : Bool) (B₀ H₀ J : CExpr S) (fM fD : ℕ) : CExpr S :=
  if side then .comp B₀ (.comp (.tensor (.cup (fD, false)) H₀) (.tensor (.identity (fD, false)) J))
  else .comp B₀ (.comp (.tensor H₀ (.cup (fM, false))) (.tensor J (.identity (fD, false))))

/-- The number of leaves before `J` in the emitted vector. -/
def emitOJ (side : Bool) (B₀ H₀ : CExpr S) : ℕ :=
  if side then leafCount B₀ + (1 + leafCount H₀) + 1 else leafCount B₀ + (leafCount H₀ + 1)

/-- The leaf of the identity in the emitted vector. -/
def emitIL (side : Bool) (B₀ H₀ J : CExpr S) : ℕ :=
  if side then leafCount B₀ + (1 + leafCount H₀) else leafCount B₀ + (leafCount H₀ + 1) + leafCount J

/-- The leaf of the cup in the emitted vector. -/
def emitCL (side : Bool) (B₀ H₀ : CExpr S) : ℕ :=
  if side then leafCount B₀ else leafCount B₀ + leafCount H₀

/-- The port of the cup in the emitted vector. -/
def emitCup (side : Bool) (fM fD : ℕ) : ℕ × Bool := if side then (fD, false) else (fM, false)

theorem occAt_cup_iff {a : ℕ × Bool} {Q : ℕ} {β : OccBlock} :
    OccAt W (CExpr.cup (S := S) a) Q β ↔ β.leaf = 0 ∧ β.port = 0 ∧ (β.off, β.rev) ∈ portOccs W Q a := by
  constructor
  · rintro ⟨e, he, h1, bp, hbp, h2, hk⟩
    simp only [leavesFrom, List.mem_singleton] at he
    subst he
    simp only [leafPorts, List.mem_singleton] at hbp
    subst hbp
    exact ⟨h1.symm, h2.symm, hk⟩
  · rintro ⟨h1, h2, hk⟩
    exact ⟨(0, .cup a), by simp [leavesFrom], h1.symm, (0, a), by simp [leafPorts], h2.symm, hk⟩

theorem occAt_ident_iff {a : ℕ × Bool} {Q : ℕ} {β : OccBlock} :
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

theorem emitShiftB_shiftB (a b : ℕ) (B : OccBlock) : shiftB a (shiftB b B) = shiftB (b + a) B := by
  cases B; simp only [shiftB, OccBlock.mk.injEq, and_true]; omega

theorem unshiftB_unshiftB (a b : ℕ) (B : OccBlock) : unshiftB a (unshiftB b B) = unshiftB (b + a) B := by
  cases B; simp only [unshiftB, OccBlock.mk.injEq, and_true]; omega

theorem leafCount_cup (a : ℕ × Bool) : leafCount (CExpr.cup (S := S) a) = 1 := rfl

theorem leafCount_identity (a : ℕ × Bool) : leafCount (CExpr.identity (S := S) a) = 1 := rfl

/-- **The occurrences of the emitted vector.** -/
theorem emitE_occ_cases {side : Bool} {B₀ H₀ J : CExpr S} {fM fD Q : ℕ} {B : OccBlock}
    (h : OccAt W (emitE side B₀ H₀ J fM fD) Q B) :
    (∃ B', OccAt W B₀ Q B') ∨ (∃ B', OccAt W H₀ Q B') ∨
    (B.leaf = emitCL side B₀ H₀ ∧ B.port = 0 ∧ (B.off, B.rev) ∈ portOccs W Q (emitCup side fM fD)) ∨
    (B.leaf = emitIL side B₀ H₀ J ∧ B.port = 0 ∧ (B.off, B.rev) ∈ portOccs W Q (fD, false)) ∨
    (emitOJ side B₀ H₀ ≤ B.leaf ∧ OccAt W J Q (unshiftB (emitOJ side B₀ H₀) B)) := by
  cases side with
  | true =>
    simp only [emitE, ite_true] at h
    simp only [emitCL, emitIL, emitOJ, emitCup, ite_true]
    rcases occAt_comp0' h with ⟨-, h⟩ | ⟨hl, h⟩
    · exact .inl ⟨_, h⟩
    rcases occAt_comp0' h with ⟨hl1, h⟩ | ⟨hl1, h⟩
    · rcases occAt_tensor0' h with ⟨hl2, h⟩ | ⟨hl2, h⟩
      · obtain ⟨h1, h2, h3⟩ := occAt_cup_iff.mp h
        simp only [unshiftB] at h1 h2 h3
        exact .inr (.inr (.inl ⟨by omega, h2, h3⟩))
      · exact .inr (.inl ⟨_, h⟩)
    · have eT : leafCount (CExpr.tensor (CExpr.cup (S := S) (fD, false)) H₀) = 1 + leafCount H₀ := rfl
      rw [eT] at hl1 h
      rcases occAt_tensor0' h with ⟨hl2, h⟩ | ⟨hl2, h⟩
      · obtain ⟨h1, h2, h3⟩ := occAt_ident_iff.mp h
        simp only [unshiftB] at h1 h2 h3 hl1
        exact .inr (.inr (.inr (.inl ⟨by omega, h2, h3⟩)))
      · have e : unshiftB (leafCount (CExpr.identity (S := S) (fD, false)))
            (unshiftB (1 + leafCount H₀) (unshiftB (leafCount B₀) B)) =
            unshiftB (leafCount B₀ + (1 + leafCount H₀) + 1) B := by
          cases B; simp only [unshiftB, leafCount_identity, OccBlock.mk.injEq, and_true]; omega
        rw [e] at h
        refine .inr (.inr (.inr (.inr ⟨?_, h⟩)))
        simp only [unshiftB, leafCount_identity] at hl2 hl1; omega
  | false =>
    simp only [emitE, Bool.false_eq_true, ite_false] at h
    simp only [emitCL, emitIL, emitOJ, emitCup, Bool.false_eq_true, ite_false]
    rcases occAt_comp0' h with ⟨-, h⟩ | ⟨hl, h⟩
    · exact .inl ⟨_, h⟩
    rcases occAt_comp0' h with ⟨hl1, h⟩ | ⟨hl1, h⟩
    · rcases occAt_tensor0' h with ⟨hl2, h⟩ | ⟨hl2, h⟩
      · exact .inr (.inl ⟨_, h⟩)
      · obtain ⟨h1, h2, h3⟩ := occAt_cup_iff.mp h
        simp only [unshiftB] at h1 h2 h3 hl2
        exact .inr (.inr (.inl ⟨by omega, h2, h3⟩))
    · have eT : leafCount (CExpr.tensor H₀ (CExpr.cup (S := S) (fM, false))) = leafCount H₀ + 1 := rfl
      rw [eT] at hl1 h
      rcases occAt_tensor0' h with ⟨hl2, h⟩ | ⟨hl2, h⟩
      · have e : unshiftB (leafCount H₀ + 1) (unshiftB (leafCount B₀) B) =
            unshiftB (leafCount B₀ + (leafCount H₀ + 1)) B := by
          cases B; simp only [unshiftB, OccBlock.mk.injEq, and_true]; omega
        rw [e] at h
        refine .inr (.inr (.inr (.inr ⟨?_, h⟩)))
        simp only [unshiftB] at hl1; omega
      · obtain ⟨h1, h2, h3⟩ := occAt_ident_iff.mp h
        simp only [unshiftB] at h1 h2 h3 hl1 hl2
        exact .inr (.inr (.inr (.inl ⟨by omega, h2, h3⟩)))

/-- An occurrence of `J` moved is one of the emitted vector. -/
theorem emitE_occAt_J {side : Bool} {B₀ H₀ J : CExpr S} {fM fD Q : ℕ} {B : OccBlock} (h : OccAt W J Q B) :
    OccAt W (emitE side B₀ H₀ J fM fD) Q (shiftB (emitOJ side B₀ H₀) B) := by
  cases side with
  | true =>
    have := occAt_comp_right0 (f := B₀) (occAt_comp_right0 (f := .tensor (.cup (fD, false)) H₀)
      (occAt_tensor_right0 (f := CExpr.identity (S := S) (fD, false)) h))
    simp only [emitShiftB_shiftB, leafCount] at this
    simp only [emitE, emitOJ, ite_true]
    convert this using 2; omega
  | false =>
    have := occAt_comp_right0 (f := B₀) (occAt_comp_right0 (f := .tensor H₀ (.cup (fM, false)))
      (occAt_tensor_left0 (g := CExpr.identity (S := S) (fD, false)) h))
    simp only [emitShiftB_shiftB, leafCount] at this
    simp only [emitE, emitOJ, Bool.false_eq_true, ite_false]
    convert this using 2; omega

/-- A chain of `J` moved is one of the emitted vector. -/
theorem emitE_chainLinked_J {side : Bool} {B₀ H₀ J : CExpr S} {fM fD Q : ℕ} {B B' : OccBlock}
    (h : ChainLinked W J Q B B') :
    ChainLinked W (emitE side B₀ H₀ J fM fD) Q (shiftB (emitOJ side B₀ H₀) B) (shiftB (emitOJ side B₀ H₀) B') := by
  cases side with
  | true =>
    have := chainLinked_comp_right0 B₀ _ (chainLinked_comp_right0 (.tensor (.cup (fD, false)) H₀) _
      (chainLinked_tensor_right0 (CExpr.identity (S := S) (fD, false)) J h))
    simp only [emitShiftB_shiftB, leafCount] at this
    simp only [emitE, emitOJ, ite_true]
    convert this using 2 <;> omega
  | false =>
    have := chainLinked_comp_right0 B₀ _ (chainLinked_comp_right0 (.tensor H₀ (.cup (fM, false))) _
      (chainLinked_tensor_left0 J (CExpr.identity (S := S) (fD, false)) h))
    simp only [emitShiftB_shiftB, leafCount] at this
    simp only [emitE, emitOJ, Bool.false_eq_true, ite_false]
    convert this using 2 <;> omega

/-- An occurrence in the port of the identity is one of the emitted vector. -/
theorem emitE_occAt_ident {side : Bool} {B₀ H₀ J : CExpr S} {fM fD Q : ℕ} {kd : ℕ × Bool}
    (h : kd ∈ portOccs W Q (fD, false)) :
    OccAt W (emitE side B₀ H₀ J fM fD) Q ⟨emitIL side B₀ H₀ J, 0, kd.1, kd.2⟩ := by
  have hI : OccAt W (CExpr.identity (S := S) (fD, false)) Q ⟨0, 0, kd.1, kd.2⟩ := occAt_ident_iff.mpr ⟨rfl, rfl, h⟩
  cases side with
  | true =>
    have := occAt_comp_right0 (f := B₀) (occAt_comp_right0 (f := .tensor (.cup (fD, false)) H₀)
      (occAt_tensor_left0 (g := J) hI))
    simp only [emitShiftB_shiftB, leafCount] at this
    simp only [emitE, emitIL, ite_true]
    convert this using 1
    simp only [shiftB, OccBlock.mk.injEq, and_true]; omega
  | false =>
    have := occAt_comp_right0 (f := B₀) (occAt_comp_right0 (f := .tensor H₀ (.cup (fM, false)))
      (occAt_tensor_right0 (f := J) hI))
    simp only [emitShiftB_shiftB, leafCount] at this
    simp only [emitE, emitIL, Bool.false_eq_true, ite_false]
    convert this using 1
    simp only [shiftB, OccBlock.mk.injEq, and_true]; omega

/-- **The target of the emitted vector.** -/
theorem emitE_runTgt (side : Bool) (B₀ H₀ J : CExpr S) (fM fD : ℕ) :
    runTgt W (emitE side B₀ H₀ J fM fD) 0 =
      if side then lettersAt (emitIL side B₀ H₀ J) (portWordAt W (fD, false)).length false ++
        (runTgt W J 0).map (shiftLB (emitOJ side B₀ H₀))
      else (runTgt W J 0).map (shiftLB (emitOJ side B₀ H₀)) ++
        lettersAt (emitIL side B₀ H₀ J) (portWordAt W (fD, false)).length false := by
  cases side with
  | true =>
    simp only [emitE, emitIL, emitOJ, ite_true, runTgt, leafCount, Nat.zero_add]
    rw [runTgt_offset W J]
  | false =>
    simp only [emitE, emitIL, emitOJ, Bool.false_eq_true, ite_false, runTgt, leafCount, Nat.zero_add]
    rw [runTgt_offset W J]

theorem emitLetters_getElem? {o m i : ℕ} {b : Bool} (h : i < m) : (lettersAt o m b)[i]? = some ((o, i), b) := by
  simp [lettersAt, h]

theorem lettersAt_reverse_getElem? {o m i : ℕ} {b : Bool} (h : i < m) :
    (lettersAt o m b).reverse[i]? = some ((o, m - 1 - i), b) := by
  rw [List.getElem?_reverse (by simp [lettersAt]; omega)]
  simp [lettersAt, show m - 1 - i < m by omega]

/-- **The band from the cup to the identity on the right side**, through the first half of the cup. -/
theorem emitE_band_right {B₀ H₀ J : CExpr S} {fM fD Q off : ℕ} {rev : Bool}
    (hle : off + (W.word Q).length ≤ (portWordAt W (fD, false)).length) :
    ChainStep W (emitE true B₀ H₀ J fM fD) Q ⟨emitCL true B₀ H₀, 0, off, rev⟩ ⟨emitIL true B₀ H₀ J, 0, off, rev⟩ := by
  have hin : ChainStep W (.comp (.tensor (.cup (fD, false)) H₀) (.tensor (.identity (fD, false)) J)) Q
      ⟨0, 0, off, rev⟩ ⟨1 + leafCount H₀, 0, off, rev⟩ := by
    refine Or.inr ⟨_, _, (compPairs_comp0 (W := W) _ _ ▸ List.mem_cons_self), fun p hp => ?_⟩
    have hk : (if rev then off + (W.word Q).length - 1 - p else off + p) < (portWordAt W (fD, false)).length := by
      split <;> omega
    refine ⟨if rev then off + (W.word Q).length - 1 - p else off + p, ?_, ?_⟩
    · simp only [runTgt, List.map_append, Nat.zero_add]
      rw [List.getElem?_append_left (by simp [lettersAt]; omega), List.getElem?_append_left (by simp [lettersAt]; omega),
        List.getElem?_map, emitLetters_getElem? hk]
      simp [blockLetter]
    · simp only [runSrc, List.map_append, leafCount]
      rw [List.getElem?_append_left (by simp [lettersAt]; omega), List.getElem?_map, emitLetters_getElem? hk]
      simp [blockLetter]
  have := chainStep_comp_right0 B₀ _ hin
  simp only [emitE, emitCL, emitIL, ite_true]
  convert this using 2 <;> simp [shiftB] <;> omega

/-- **The band from the cup to the identity on the left side**, through the dual half of the cup. -/
theorem emitE_band_left {B₀ H₀ J : CExpr S} {fM fD Q : ℕ}
    (hQ : (W.word Q).length = (portWordAt W (fM, false)).length)
    (hMD : (portWordAt W (fM, false)).length ≤ (portWordAt W (fD, false)).length)
    (hlen : (runSrc W J 0).length = (runTgt W H₀ 0).length + (portWordAt W (fM, false)).length) :
    ChainStep W (emitE false B₀ H₀ J fM fD) Q ⟨emitCL false B₀ H₀, 0, 0, false⟩
      ⟨emitIL false B₀ H₀ J, 0, 0, true⟩ := by
  set m := (portWordAt W (fM, false)).length with hm
  set t := (runTgt W H₀ 0).length with ht
  have hin : ChainStep W (.comp (.tensor H₀ (.cup (fM, false))) (.tensor J (.identity (fD, false)))) Q
      ⟨leafCount H₀, 0, 0, false⟩ ⟨leafCount H₀ + 1 + leafCount J, 0, 0, true⟩ := by
    refine Or.inr ⟨_, _, (compPairs_comp0 (W := W) _ _ ▸ List.mem_cons_self), fun p hp => ?_⟩
    rw [hQ] at hp
    refine ⟨t + m + (m - 1 - p), ?_, ?_⟩
    · simp only [runTgt, List.map_append, Nat.zero_add]
      have h1 : (List.map Prod.fst (runTgt W H₀ 0)).length = t := by simp [ht]
      rw [List.getElem?_append_right (by omega), h1, show t + m + (m - 1 - p) - t = m + (m - 1 - p) by omega,
        List.getElem?_append_right (by simp [lettersAt, hm]), show (List.map Prod.fst (lettersAt (leafCount H₀)
          (portWordAt W (fM, false)).length false)).length = m by simp [lettersAt, hm],
        show m + (m - 1 - p) - m = m - 1 - p by omega, List.getElem?_map, lettersAt_reverse_getElem? (by omega)]
      simp only [Option.map_some, blockLetter, Bool.false_eq_true, ite_false, Nat.zero_add, Option.some.injEq,
        Prod.mk.injEq, true_and]
      omega
    · simp only [runSrc, List.map_append]
      have h1 : (List.map Prod.fst (runSrc W J (leafCount (CExpr.tensor H₀ (CExpr.cup (S := S) (fM, false)))))).length =
          t + m := by
        rw [runSrc_offset W J]; simp [hlen, ht, hm]
      rw [List.getElem?_append_right (by omega), h1, show t + m + (m - 1 - p) - (t + m) = m - 1 - p by omega,
        List.getElem?_map, emitLetters_getElem? (by omega)]
      simp only [Option.map_some, blockLetter, ite_true, Nat.zero_add, Option.some.injEq, Prod.mk.injEq]
      exact ⟨rfl, by rw [hQ]⟩
  have := chainStep_comp_right0 B₀ _ hin
  simp only [emitE, emitCL, emitIL, Bool.false_eq_true, ite_false]
  convert this using 2 <;> simp [shiftB] <;> omega

end EmitExpr

end SymPlGH.Paper.Section14Record
