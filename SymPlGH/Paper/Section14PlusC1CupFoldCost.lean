module

public import SymPlGH.Paper.Section14PlusC1CupCost

/-!
# The fold of the rows of the cups fits a polynomial cap (Lemma 14.36)

The rows printed at a node cost at most the bill of the node and, once each, the costs of the rows of its children
(`cupNodeP_cost`); the bill is polynomial in the size of the entry (`cupBill_bound`). Every state of the fold then fits
one cap `C · (s + 1) ^ e`, uniform over the runs (`cupFold_fits`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run isNatProgram isNatProgram_run
  singleProgram singleProgram_run)

variable {I : Type} {eI : BitEncoding I}
  (offP : Program (I × (ℕ × List Step)) ℕ (prodBitEncoding eI (prodBitEncoding NB stepsBits)) NB)
  (bodyP : Program (I × (ℕ × ℕ)) (List Item) (prodBitEncoding eI (prodBitEncoding NB NB)) ItemsB)
  (tracesP : Program (I × ℕ) (Option (List (List Step × ℕ))) (prodBitEncoding eI NB)
    (optionBitEncoding (listBitEncoding traceBits)))
  (mcompP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)
  (rotItemsP : Program (I × ℕ) (Option (List Item)) (prodBitEncoding eI NB) (optionBitEncoding ItemsB))
  (rotPathP : Program (I × ℕ) (Option (List Step)) (prodBitEncoding eI NB) (optionBitEncoding stepsBits))
  (portLeafP : Program (I × (ℕ × ℕ)) ℕ (prodBitEncoding eI (prodBitEncoding NB NB)) NB)
  (placePortP : Program (I × ℕ) (Option ℕ) (prodBitEncoding eI NB) (optionBitEncoding NB))
  (cupLenP : Program (I × ℕ) ℕ (prodBitEncoding eI NB) NB)
  (closeP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)
  (tab : List KK) (i : ℕ) (x : I)

theorem cupPrefKeysP_run {J : Type} {eJ : BitEncoding J} (p : Program J (List Step) eJ stepsBits)
    (ks : Program J (List (List Step × OccKey)) eJ geomKeysBits) (z : J) :
    (prefKeysP p ks).run z = prefK (p.run z) (ks.run z) := by
  rw [prefKeysP_run]; rfl

theorem cupShiftWrapKeysP_run (u : ℕ) (ks : KeyList) : shiftWrapKeysP.run (u, ks) = shiftK u ks := by
  rw [shiftWrapKeysP_run]; rfl

theorem cupTag_length (l : KeyList) : (keyTag 0 l).length + (keyTag 1 l).length = l.length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
      simp only [keyTag, List.filter_cons] at ih ⊢
      rcases Nat.mod_two_eq_zero_or_one e.2.1 with h | h <;> simp [h] <;> omega

theorem length_p36WrapSteps (n : ℕ) : (p36WrapSteps n).length = 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [p36WrapSteps, List.length_append, ih, List.length_cons, List.length_nil]; omega

theorem kCost_shiftTag (u t : ℕ) (ks : KeyList) : kCost (shiftK u (keyTag t ks)) ≤ kCost ks + NB.size u + 2 :=
  (kCost_shift _ _).trans (by have := kCost_keyTag t ks; omega)

theorem cup_NB_two : NB.size 2 ≤ 3 := by decide

local macro "cup_run_simp" : tactic =>
  `(tactic| simp only [cupJuxtP, cupApplyP, cupMcompP, cupScalarP, cupCloseNP, cupRotateP, cupRotMapP, cupPlaceP,
    cupCupP, Program.fanout_run, appP_run, kPref_run, kShift_run, keyTagP_run, keyLoffP_run, keyLamP_run, keyTrP_run,
    keyPrefPortP_run, Program.comp_run, getDP_run, projectFirst_run, projectSecond_run, constant_run,
    enodeFieldsP_run, natProgram_run, ENode.fields, List.getD_cons_zero, List.getD_cons_succ, cupPrefKeysP_run,
    tensRsP_run, ifProgram_run, kOffP_run', kArgP, kChildP, kFst, kSnd, kTabP, kXP, kIP, optionGetD_run,
    optionIsSome_run, p36WrapStepsP_run, singleProgram_run, cupOwnKP_run, cupShiftWrapKeysP_run, ↓reduceIte,
    List.append_nil, List.getD_nil, Bool.false_eq_true, ite_false, ite_true])

theorem cupCupP_cost (y : KElem I) :
    kkCost ((cupCupP cupLenP).run (tab, y)) ≤ kkCost ((cupCupP cupLenP).run ([], y)) := by
  cup_run_simp
  exact le_rfl

theorem cupJuxtP_cost_false (a b : ℕ) :
    kkCost ((cupJuxtP offP bodyP portLeafP false).run (tab, ((true, (i, .juxt a b)), x))) ≤
      kkCost (tab.getD a ([], [])) + kkCost (tab.getD b ([], [])) +
      NB.size (offP.run (x, i, [Step.tens_l])) + NB.size (offP.run (x, i, [Step.tens_r])) +
      (bodyP.run (x, i, a)).length + 10 := by
  cup_run_simp
  generalize tab.getD a ([], []) = A
  generalize tab.getD b ([], []) = B
  have hA1 := kkCost_fst A
  have hA2 := kkCost_snd A
  have hB1 := kkCost_fst B
  have hB2 := kkCost_snd B
  have h1 := kCost_ps [Step.tens_l] (offP.run (x, i, [Step.tens_l])) A.1
  have h2 := kCost_ps [Step.tens_r, Step.tens_l] (offP.run (x, i, [Step.tens_r])) B.1
  have h3 := kCost_shiftTag (offP.run (x, i, [Step.tens_l])) 0 A.2
  have h4 := (kCost_pref (tensRs (bodyP.run (x, i, a)).length) _).trans
    (Nat.add_le_add_right (kCost_shiftTag (offP.run (x, i, [Step.tens_r])) 0 B.2) _)
  rw [length_tensRs] at h4
  simp only [List.length_cons, List.length_nil] at h1 h2
  apply max_le
  · refine (kCost_append _ _).trans ?_; omega
  · refine (kCost_append _ _).trans ?_; omega

theorem cupJuxtP_cost_true (a b : ℕ) :
    kkCost ((cupJuxtP offP bodyP portLeafP true).run (tab, ((true, (i, .mtensor a b)), x))) ≤
      kkCost (tab.getD a ([], [])) + kkCost (tab.getD b ([], [])) +
      NB.size (offP.run (x, i, [Step.tens_l])) + NB.size (offP.run (x, i, [Step.tens_r])) +
      (bodyP.run (x, i, a)).length + NB.size (portLeafP.run (x, i, a)) + 20 := by
  cup_run_simp
  generalize tab.getD a ([], []) = A
  generalize tab.getD b ([], []) = B
  generalize offP.run (x, i, [Step.tens_l]) = u
  generalize offP.run (x, i, [Step.tens_r]) = v
  generalize portLeafP.run (x, i, a) = w
  generalize (bodyP.run (x, i, a)).length = n
  have hA1 := kkCost_fst A
  have hA2 := kkCost_snd A
  have hB1 := kkCost_fst B
  have hB2 := kkCost_snd B
  have h1 := kCost_ps [Step.tens_l] u A.1
  have h2 := kCost_ps [Step.tens_r, Step.tens_l] v B.1
  have h3 := kCost_shiftTag u 0 A.2
  have h4 := (kCost_pref (tensRs n) _).trans (Nat.add_le_add_right (kCost_shiftTag v 0 B.2) _)
  have h5 := (kCost_keyPrefPort [Step.tens_l] _).trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (kCost_shiftTag u 1 A.2) _) _) 1)
  have h6 := (kCost_keyLoff w _).trans (Nat.add_le_add_right (Nat.add_le_add_right ((kCost_keyPrefPort
    [Step.tens_r] _).trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (kCost_shiftTag v 1 B.2) _) _) 1)) _) 2)
  have hn2 := cup_NB_two
  have hlA := cupTag_length A.2
  have hlB := cupTag_length B.2
  have hkA := kCost_length A.2
  have hkB := kCost_length B.2
  rw [length_tensRs] at h4
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.mul_one] at h1 h2 h5 h6
  apply max_le
  · refine (kCost_append _ _).trans ?_; omega
  · apply kCost_le.mpr
    constructor
    · simp only [List.length_append, shiftK, prefK, keyPrefPort, keyLoff, List.length_map]
      omega
    · intro c hc
      simp only [List.mem_append] at hc
      rcases hc with (h | h) | (h | h)
      · have := kCost_mem h; omega
      · have := kCost_mem h; omega
      · have := kCost_mem h; omega
      · have := kCost_mem h; omega

theorem cupPlaceP_cost (p a n : ℕ) :
    kkCost ((cupPlaceP offP tracesP placePortP cupLenP).run (tab, ((true, (i, .placeCup p a n)), x))) ≤
      kkCost ((cupPlaceP offP tracesP placePortP cupLenP).run ([], ((true, (i, .placeCup p a n)), x))) +
      kkCost (tab.getD a ([], [])) + NB.size (offP.run (x, i, [Step.compL])) +
      2 * ((tracesP.run (x, i)).getD []).length + 10 := by
  cup_run_simp
  generalize (if (placePortP.run (x, i)).isSome = true then _ else []) = Q
  generalize tab.getD a ([], []) = A
  generalize hD : (if (tracesP.run (x, i)).isSome = true then keyTr ((tracesP.run (x, i)).getD [])
      (shiftK (offP.run (x, i, [Step.compL])) A.1) else []) = D
  generalize (if (tracesP.run (x, i)).isSome = true then keyTr ((tracesP.run (x, i)).getD [])
      (shiftK (offP.run (x, i, [Step.compL])) ([] : KeyList)) else []) = D0
  have hQ : kCost Q ≤ kkCost (D0, prefK [Step.tens_l] D0 ++ Q) :=
    (kCost_append_right (prefK [Step.tens_l] D0) Q).trans (kkCost_snd (D0, prefK [Step.tens_l] D0 ++ Q))
  have hDc : kCost D ≤ kkCost A + NB.size (offP.run (x, i, [Step.compL])) + 2 +
      2 * ((tracesP.run (x, i)).getD []).length := by
    rw [← hD]
    split_ifs
    · have := (kCost_keyTr ((tracesP.run (x, i)).getD []) _).trans
        (Nat.add_le_add_right (kCost_shift (offP.run (x, i, [Step.compL])) A.1) _)
      have := kkCost_fst A
      omega
    · simp
  have hp := kCost_pref [Step.tens_l] D
  simp only [List.length_cons, List.length_nil] at hp
  apply max_le
  · simp only; omega
  · simp only; refine (kCost_append _ _).trans ?_; omega

theorem cupRotateP_cost (a k : ℕ) :
    kkCost ((cupRotateP offP rotItemsP).run (tab, ((true, (i, .rotate a k)), x))) ≤
      kkCost (tab.getD a ([], [])) + NB.size (offP.run (x, i, [Step.compR, Step.compL, Step.tens_r, Step.tens_l])) +
      4 * ((rotItemsP.run (x, i)).getD []).length + 10 := by
  cup_run_simp
  split_ifs
  · refine (kkCost_disc _).trans ?_
    have := kCost_ps ([Step.compL] ++ p36WrapSteps ((rotItemsP.run (x, i)).getD []).length)
      (offP.run (x, i, [Step.compR, Step.compL, Step.tens_r, Step.tens_l])) (tab.getD a ([], [])).1
    have := kkCost_fst (tab.getD a ([], []))
    simp only [List.length_append, length_p36WrapSteps, List.length_cons, List.length_nil] at *
    omega
  · simp

theorem cupCloseNP_cost (a n p : ℕ) :
    kkCost ((cupCloseNP offP closeP).run (tab, ((true, (i, .close a n p)), x))) ≤
      kkCost (tab.getD a ([], [])) + NB.size (offP.run (x, i, [Step.compL])) + 10 := by
  cup_run_simp
  split_ifs
  · refine (kkCost_disc _).trans ?_
    have := kCost_ps [Step.compL] (offP.run (x, i, [Step.compL])) (tab.getD a ([], [])).1
    have := kkCost_fst (tab.getD a ([], []))
    simp only [List.length_cons, List.length_nil] at *
    omega
  · simp

theorem cupApplyP_cost (m a : ℕ) :
    kkCost ((cupApplyP offP).run (tab, ((true, (i, .apply m a)), x))) ≤
      kkCost (tab.getD a ([], [])) + kkCost (tab.getD m ([], [])) + NB.size (offP.run (x, i, [Step.compL])) +
      NB.size (offP.run (x, i, [Step.compR])) + 10 := by
  cup_run_simp
  refine (kkCost_disc _).trans ?_
  have h1 := (kCost_keyLam _).trans (Nat.add_le_add_right (kCost_shiftTag (offP.run (x, i, [Step.compL])) 1
    (tab.getD a ([], [])).2) 1)
  have h2 := (kCost_pref [Step.compR] _).trans (Nat.add_le_add_right (kCost_shiftTag (offP.run (x, i, [Step.compR]))
    0 (tab.getD m ([], [])).2) _)
  have := kkCost_snd (tab.getD a ([], []))
  have := kkCost_snd (tab.getD m ([], []))
  have := kCost_append (keyLam (shiftK (offP.run (x, i, [Step.compL])) (keyTag 1 (tab.getD a ([], [])).2)))
    (prefK [Step.compR] (shiftK (offP.run (x, i, [Step.compR])) (keyTag 0 (tab.getD m ([], [])).2)))
  simp only [List.length_cons, List.length_nil] at *
  omega

theorem cupScalarP_cost (c a : ℕ) :
    kkCost ((cupScalarP offP).run (tab, ((true, (i, .scalar c a)), x))) ≤
      kkCost (tab.getD a ([], [])) + NB.size (offP.run (x, i, [])) + 10 := by
  cup_run_simp
  have := kkCost_fst (tab.getD a ([], []))
  have := kkCost_snd (tab.getD a ([], []))
  have := kCost_shift (offP.run (x, i, [])) (tab.getD a ([], [])).1
  have := kCost_shift (offP.run (x, i, [])) (tab.getD a ([], [])).2
  apply max_le <;> dsimp only <;> omega

theorem cupMcompP_cost (a b : ℕ) :
    kkCost ((cupMcompP offP mcompP).run (tab, ((true, (i, .mcomp a b)), x))) ≤
      kkCost (tab.getD a ([], [])) + kkCost (tab.getD b ([], [])) + NB.size (offP.run (x, i, [Step.compL])) +
      NB.size (offP.run (x, i, [Step.compR])) + 10 := by
  cup_run_simp
  refine (kkCost_disc _).trans ?_
  have h1 := (kCost_keyLam _).trans (Nat.add_le_add_right (kCost_shiftTag (offP.run (x, i, [Step.compL])) 1
    (tab.getD a ([], [])).2) 1)
  have h2 := (kCost_pref [Step.compR] _).trans (Nat.add_le_add_right (kCost_shiftTag (offP.run (x, i, [Step.compR]))
    0 (tab.getD b ([], [])).2) _)
  have := kkCost_snd (tab.getD a ([], []))
  have := kkCost_fst (tab.getD a ([], []))
  have := kkCost_snd (tab.getD b ([], []))
  have := kCost_append (keyLam (shiftK (offP.run (x, i, [Step.compL])) (keyTag 1 (tab.getD a ([], [])).2)))
    (prefK [Step.compR] (shiftK (offP.run (x, i, [Step.compR])) (keyTag 0 (tab.getD b ([], [])).2)))
  have := kCost_shift (offP.run (x, i, [Step.compL])) (tab.getD a ([], [])).1
  simp only [List.length_cons, List.length_nil] at *
  split_ifs <;> omega

theorem cupRotMapP_cost (tR tL j k : ℕ) :
    kkCost ((cupRotMapP offP rotPathP).run (tab, ((true, (i, .rotMap tR tL j k)), x))) ≤
      kkCost (tab.getD j ([], [])) +
      NB.size (offP.run (x, i, [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l])) +
      ((rotPathP.run (x, i)).getD []).length + 10 := by
  cup_run_simp
  split_ifs
  · refine (kkCost_disc _).trans ?_
    have := kCost_ps ((rotPathP.run (x, i)).getD [])
      (offP.run (x, i, [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l])) (tab.getD j ([], [])).1
    have := kkCost_fst (tab.getD j ([], []))
    omega
  · simp

set_option maxHeartbeats 1600000 in
/-- **One charge per reference**: the rows of a node cost at most its bill and the costs of the rows of its children. -/
theorem cupNodeP_cost (y : KElem I) :
    kkCost ((cupNodeP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP).run (tab, y)) ≤
      cupBill offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP y +
        ((discUsedRefs y.1).map fun j => kkCost (tab.getD j ([], []))).sum := by
  rcases y with ⟨⟨_ | _, i, E⟩, x⟩
  · rw [cupNodeP_false]; simp
  have hsel (l : List KK) : ∀ n : ℕ, (isNatProgram (kTagP (I := I) (eI := eI)) n).run (l, ((true, (i, E)), x)) =
      decide (E.fields.1 = n) := by
    intro n; simp [kTagP, isNatProgram_run, enodeFieldsP_run]; exact decide_eq_decide.mpr Iff.rfl
  simp only [cupBill, kOffset, discUsedRefs, cupNodeP, ifProgram_run, hsel, kMarkP, Program.comp_run,
    projectFirst_run, projectSecond_run, ite_true]
  rcases E with ⟨⟩ | ⟨p⟩ | ⟨a, b⟩ | ⟨p, a, n⟩ | ⟨a, k⟩ | ⟨a, n, p⟩ | ⟨m, a⟩ | ⟨c, a⟩ | ⟨⟩ | ⟨⟩ | ⟨t, w⟩ | ⟨a, b⟩ |
    ⟨a, b⟩ | ⟨a, k⟩ | ⟨⟩ | ⟨tR, tL, j, k⟩
  all_goals simp [ENode.fields, ENode.refs, constant_run]
  · have := cupCupP_cost cupLenP tab ((true, (i, .cup p)), x)
    omega
  · have := cupJuxtP_cost_false offP bodyP portLeafP tab i x a b
    simp at this
    omega
  · have := cupPlaceP_cost offP tracesP placePortP cupLenP tab i x p a n
    simp at this
    omega
  · have := cupRotateP_cost offP rotItemsP tab i x a k
    simp at this
    omega
  · have := cupCloseNP_cost offP closeP tab i x a n p
    simp at this
    omega
  · have := cupApplyP_cost offP tab i x m a
    simp at this
    omega
  · have := cupScalarP_cost offP tab i x c a
    simp at this
    omega
  · have := cupJuxtP_cost_true offP bodyP portLeafP tab i x a b
    simp at this
    omega
  · have := cupMcompP_cost offP mcompP tab i x a b
    simp at this
    omega
  · have := cupRotMapP_cost offP rotPathP tab i x tR tL j k
    simp at this
    omega

theorem cupPortLeaf_bound : kAllowance (kelemB eI) (fun y =>
    NB.size (portLeafP.run (y.2, y.1.2.1, y.1.2.2.fields.2.1.getD 0 0))) := by
  simpa only [kEmptyP, kXP, kIP, kArgP, kNodeEP, Program.comp_run, Program.fanout_run, getDP_run,
    enodeFieldsP_run, natProgram_run, projectFirst_run, projectSecond_run, constant_run, Program.identity_run] using
    kAllowance_size ((portLeafP.comp (kXP.fanout (kIP.fanout (kArgP 0)))).comp kEmptyP)

theorem cupRotItems_bound : kAllowance (kelemB eI) (fun y =>
    ((rotItemsP.run (y.2, y.1.2.1)).getD []).length) := by
  simpa only [kEmptyP, kXP, kIP, Program.comp_run, Program.fanout_run, optionGetD_run,
    projectFirst_run, projectSecond_run, constant_run, Program.identity_run] using
    kAllowance_length (((optionGetD _ []).comp (rotItemsP.comp (kXP.fanout kIP))).comp kEmptyP)

theorem cupRotPath_bound : kAllowance (kelemB eI) (fun y =>
    ((rotPathP.run (y.2, y.1.2.1)).getD []).length) := by
  simpa only [kEmptyP, kXP, kIP, Program.comp_run, Program.fanout_run, optionGetD_run,
    projectFirst_run, projectSecond_run, constant_run, Program.identity_run] using
    kAllowance_length (((optionGetD _ []).comp (rotPathP.comp (kXP.fanout kIP))).comp kEmptyP)

/-- **The bill of a node is polynomial** in the size of its entry. -/
theorem cupBill_bound :
    kAllowance (kelemB eI) (cupBill offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP) := by
  unfold cupBill
  repeat' first | apply kAllowance.add | apply kAllowance.mul | apply kAllowance_const |
    apply kEmpty_bound | apply kOffset_bound | apply kBody_bound | apply kTraces_bound |
    apply cupPortLeaf_bound | apply cupRotItems_bound | apply cupRotPath_bound

/-- **Every state of the fold of the rows fits one polynomial cap**, uniform over the runs. -/
theorem cupFold_fits (recP : Program I Record eI recordData) :
    ∃ C e : ℕ, ∀ (K : RecordKit) (x : I), RunInv K (recP.run x) →
      ((recP.run x).below ((recP.run x).exprs.length + 1) (recP.run x).rootNode).Nodup →
      ∀ k ≤ (recP.run x).exprs.length,
        (listBitEncoding kkB).size (cupState recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP
          placePortP cupLenP closeP x (keyMark (recP.run x)) k) ≤
          C * ((prodBitEncoding (listBitEncoding kkB) (listBitEncoding (kelemB eI))).size
            ([], (keyElems (recP.run x) (keyMark (recP.run x))).map fun y => (y, x)) + 1) ^ e := by
  obtain ⟨C, e, h⟩ := kkFold_fit (kelemB eI)
    (fun l a => (cupNodeP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP).run (l, a))
    (fun a => discUsedRefs a.1) (cupBill offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP)
    (cupBill_bound offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP)
    (fun l a => cupNodeP_cost offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP l a)
  refine ⟨C, e, ?_⟩
  intro K x hi hn k _
  have hd : (((keyElems (recP.run x) (keyMark (recP.run x))).map fun y => (y, x)).flatMap
      fun a => discUsedRefs a.1).Nodup := by
    rw [List.flatMap_map]
    exact discMarkedRows_nodup hi hn
  have hs := h _ hd k
  simp only [cupState, cupTabStepP, appP_run, singleProgram_run, kTabP, projectFirst_run]
  rw [List.map_take]
  exact hs

end SymPlGH.Paper.Section14Composite
