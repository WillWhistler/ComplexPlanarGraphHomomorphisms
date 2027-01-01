module

public import SymPlGH.Paper.Section14PlusC1BandFold
public import SymPlGH.Paper.Section14PlusC1CupFoldCost

/-!
# The fold of the rows of the cups of the bends and of the wraps by one band fits one polynomial cap (Lemma 14.36)

The keys a node prints cost at most its bill (`bandBill`: its own rows, at the empty table, and the data it reads) and
the costs of the keys of its children (`bandNodeP_cost`); the bill is polynomial in the size of the entry
(`bandBill_bound`); so every state of the fold fits one cap, uniform over the runs (`bandFold_fits`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram
  entProgram_run inProgram inProgram_run natPairP natPairP_run takeP takeP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run isNatProgram isNatProgram_run
  singleProgram singleProgram_run addP addP_run)

theorem length_bandMove_le (t : List Step × ℕ) (q : List Step) : (bandMove t q).length ≤ q.length + 2 := by
  unfold bandMove
  split_ifs
  · simp
  · exact length_traceApply_le t q

theorem length_applyB_le : ∀ (ts : List (List Step × ℕ)) (q : List Step),
    (applyB ts q).length ≤ q.length + 2 * ts.length
  | [], q => by simp [applyB]
  | t :: ts, q => by
      have h := length_applyB_le ts (bandMove t q)
      have h2 := length_bandMove_le t q
      simp only [applyB, List.foldl_cons, List.length_cons] at h ⊢
      exact h.trans (by omega)

/-- **The keys after the cups of the blocks cost** at most the new keys and the old keys, grown by the traces. -/
theorem kCost_bandKeysIns (ts : List (List Step × ℕ)) (kl : List OccKey) (ks : KeyList) :
    kCost (bandKeysIns ts kl ks) ≤ kCost (bandKeysIns ts kl []) + kCost ks + 2 * ts.length := by
  have hold : kCost (ks.map fun y => (applyB ts y.1, y.2)) ≤ kCost ks + 2 * ts.length := by
    apply kCost_le.mpr
    constructor
    · rw [List.length_map]; have := kCost_length ks; omega
    · intro c hc
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
      have h := kCost_mem hw
      have hl := length_applyB_le ts w.1
      simp only [kCell] at h ⊢
      omega
  unfold bandKeysIns at ⊢
  simp only [List.map_nil, List.append_nil]
  exact (kCost_append _ _).trans (by omega)

variable {I : Type} {eI : BitEncoding I}
  (offP : Program (I × (ℕ × List Step)) ℕ (prodBitEncoding eI (prodBitEncoding NB stepsBits)) NB)
  (bodyP : Program (I × (ℕ × ℕ)) (List Item) (prodBitEncoding eI (prodBitEncoding NB NB)) ItemsB)
  (tracesP : Program (I × ℕ) (Option (List (List Step × ℕ))) (prodBitEncoding eI NB)
    (optionBitEncoding (listBitEncoding traceBits)))
  (mcompP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)
  (rotItemsP : Program (I × ℕ) (Option (List Item)) (prodBitEncoding eI NB) (optionBitEncoding ItemsB))
  (rotPathP : Program (I × ℕ) (Option (List Step)) (prodBitEncoding eI NB) (optionBitEncoding stepsBits))
  (portLeafP : Program (I × (ℕ × ℕ)) ℕ (prodBitEncoding eI (prodBitEncoding NB NB)) NB)
  (closeP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)
  (startsP : Program (I × ℕ) (List ℕ) (prodBitEncoding eI NB) LNB)
  (tab : List KK) (i : ℕ) (x : I)

/-- **The bill of a node**: the cost of its own rows, and of the data it reads. -/
def bandBill (y : KElem I) : ℕ :=
  100 + 100 * kkCost ((bandNodeP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP).run ([], y)) +
    (bodyP.run (y.2, y.1.2.1, y.1.2.2.fields.2.1.getD 0 0)).length +
    10 * ((tracesP.run (y.2, y.1.2.1)).getD []).length +
    10 * ((rotItemsP.run (y.2, y.1.2.1)).getD []).length +
    ((rotPathP.run (y.2, y.1.2.1)).getD []).length +
    kOffset offP [] y + kOffset offP [Step.tens_l] y + kOffset offP [Step.tens_r] y +
    kOffset offP [Step.compL] y + kOffset offP [Step.compR] y +
    kOffset offP [Step.compR, Step.compL, Step.tens_r, Step.tens_l] y +
    kOffset offP [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] y

local macro "band_run_simp" : tactic =>
  `(tactic| simp only [cupJuxtP, bandApplyP, bandMcompP, cupScalarP, cupCloseNP, bandRotateP, cupRotMapP,
    bandPlaceP, bandCupP, Program.fanout_run, appP_run, kPref_run, kShift_run, keyTagP_run, Program.comp_run,
    getDP_run, projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run, natProgram_run, ENode.fields,
    List.getD_cons_zero, List.getD_cons_succ, cupPrefKeysP_run, tensRsP_run, ifProgram_run, kOffP_run', kArgP,
    kChildP, kFst, kSnd, kTabP, kXP, kIP, optionGetD_run, optionIsSome_run, p36WrapStepsP_run, singleProgram_run,
    cupShiftWrapKeysP_run, ↓reduceIte, List.append_nil, List.getD_nil, Bool.false_eq_true, ite_false, ite_true])

theorem cupJuxtP_cost_mtensor (a b : ℕ) :
    kkCost ((cupJuxtP offP bodyP portLeafP false).run (tab, ((true, (i, .mtensor a b)), x))) ≤
      kkCost (tab.getD a ([], [])) + kkCost (tab.getD b ([], [])) +
      NB.size (offP.run (x, i, [Step.tens_l])) + NB.size (offP.run (x, i, [Step.tens_r])) +
      (bodyP.run (x, i, a)).length + 10 := by
  band_run_simp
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

theorem bandPlaceP_cost (p a n : ℕ) :
    kkCost ((bandPlaceP offP tracesP startsP).run (tab, ((true, (i, .placeCup p a n)), x))) ≤
      kkCost ((bandPlaceP offP tracesP startsP).run ([], ((true, (i, .placeCup p a n)), x))) +
      kkCost (tab.getD a ([], [])) + NB.size (offP.run (x, i, [Step.compL])) +
      2 * ((tracesP.run (x, i)).getD []).length + 10 := by
  band_run_simp
  simp only [mapWithProgram_run, bandNewKeyP, Program.fanout_run, Program.comp_run, natProgram_run, entProgram_run,
    inProgram_run, natPairP_run, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, constant_run, kOffP_run',
    bandKeysInsP_run, kXP, kIP, projectFirst_run, projectSecond_run]
  have key : ∀ (ts : List (List Step × ℕ)) (kl : List OccKey) (A : KK) (u : ℕ),
      kkCost (bandKeysIns ts kl (shiftK u A.1), prefK [Step.tens_l] (bandKeysIns ts kl (shiftK u A.1))) ≤
        kkCost (bandKeysIns ts kl (shiftK u []), prefK [Step.tens_l] (bandKeysIns ts kl (shiftK u []))) +
          kkCost A + NB.size u + 2 * ts.length + 10 := by
    intro ts kl A u
    have h1 := kCost_bandKeysIns ts kl (shiftK u A.1)
    have h2 := kCost_shift u A.1
    have h3 := kkCost_fst A
    have hN := kkCost_fst (bandKeysIns ts kl (shiftK u []), prefK [Step.tens_l] (bandKeysIns ts kl (shiftK u [])))
    have hs : shiftK u ([] : KeyList) = [] := rfl
    rw [hs] at hN ⊢
    refine (kkCost_disc _).trans ?_
    simp only at hN
    omega
  rcases tracesP.run (x, i) with _ | ts
  · simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.getD_none]; omega
  · simp only [Option.isSome_some, ite_true, Option.getD_some]
    exact key _ _ _ _

theorem bandRotateP_cost (a k : ℕ) :
    kkCost ((bandRotateP offP rotItemsP).run (tab, ((true, (i, .rotate a k)), x))) ≤
      kkCost ((bandRotateP offP rotItemsP).run ([], ((true, (i, .rotate a k)), x))) +
      kkCost (tab.getD a ([], [])) + NB.size (offP.run (x, i, [Step.compR, Step.compL, Step.tens_r, Step.tens_l])) +
      4 * ((rotItemsP.run (x, i)).getD []).length + 11 := by
  band_run_simp
  simp only [mapWithProgram_run, bandRotKeyP, Program.fanout_run, Program.comp_run, natProgram_run, entProgram_run,
    inProgram_run, natPairP_run, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, constant_run, addP_run, takeP_run,
    appP_run, p36WrapStepsP_run, optionGetD_run, kXP, kIP, projectFirst_run, projectSecond_run]
  have key : ∀ (W : List Step) (R : KeyList) (A : KK) (u : ℕ),
      kkCost (prefK W (shiftK u A.1) ++ R, prefK [Step.tens_l] (prefK W (shiftK u A.1) ++ R)) ≤
        kkCost (prefK W (shiftK u []) ++ R, prefK [Step.tens_l] (prefK W (shiftK u []) ++ R)) +
          kkCost A + NB.size u + W.length + 10 := by
    intro W R A u
    have h1 := kCost_append (prefK W (shiftK u A.1)) R
    have h2 := kCost_ps W u A.1
    have h3 := kkCost_fst A
    have hN := kkCost_fst (prefK W (shiftK u []) ++ R, prefK [Step.tens_l] (prefK W (shiftK u []) ++ R))
    have hs : prefK W (shiftK u ([] : KeyList)) = [] := rfl
    rw [hs] at hN ⊢
    refine (kkCost_disc _).trans ?_
    simp only [List.nil_append] at hN ⊢
    omega
  rcases rotItemsP.run (x, i) with _ | its
  · simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.getD_none]; omega
  · simp only [Option.isSome_some, ite_true, Option.getD_some]
    refine (key _ _ _ _).trans ?_
    simp only [List.length_append, List.length_cons, List.length_nil, length_p36WrapSteps]
    omega

theorem bandApplyP_cost (m a : ℕ) :
    kkCost ((bandApplyP offP).run (tab, ((true, (i, .apply m a)), x))) ≤
      kkCost (tab.getD m ([], [])) + NB.size (offP.run (x, i, [Step.compR])) + 10 := by
  band_run_simp
  refine (kkCost_disc _).trans ?_
  have := kCost_ps [Step.compR] (offP.run (x, i, [Step.compR])) (tab.getD m ([], [])).2
  have := kkCost_snd (tab.getD m ([], []))
  simp only [List.length_cons, List.length_nil] at *
  omega

theorem bandMcompP_cost (a b : ℕ) :
    kkCost ((bandMcompP offP mcompP).run (tab, ((true, (i, .mcomp a b)), x))) ≤
      kkCost (tab.getD a ([], [])) + kkCost (tab.getD b ([], [])) + NB.size (offP.run (x, i, [Step.compL])) +
      NB.size (offP.run (x, i, [Step.compR])) + 10 := by
  band_run_simp
  refine (kkCost_disc _).trans ?_
  have := kCost_ps [Step.compR] (offP.run (x, i, [Step.compR])) (tab.getD b ([], [])).2
  have := kkCost_snd (tab.getD b ([], []))
  have := kkCost_fst (tab.getD a ([], []))
  have := kCost_shift (offP.run (x, i, [Step.compL])) (tab.getD a ([], [])).1
  simp only [List.length_cons, List.length_nil] at *
  split_ifs <;> omega

set_option maxHeartbeats 1600000 in
/-- **One charge per reference**: the rows of a node cost at most its bill and the costs of the rows of its children. -/
theorem bandNodeP_cost (y : KElem I) :
    kkCost ((bandNodeP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP).run (tab, y)) ≤
      bandBill offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP y +
        ((discUsedRefs y.1).map fun j => kkCost (tab.getD j ([], []))).sum := by
  rcases y with ⟨⟨_ | _, i, E⟩, x⟩
  · rw [bandNodeP_false]; simp
  have hsel (l : List KK) : ∀ n : ℕ, (isNatProgram (kTagP (I := I) (eI := eI)) n).run (l, ((true, (i, E)), x)) =
      decide (E.fields.1 = n) := by
    intro n; simp [kTagP, isNatProgram_run, enodeFieldsP_run]; exact decide_eq_decide.mpr Iff.rfl
  simp only [bandBill, kOffset, discUsedRefs, bandNodeP, ifProgram_run, hsel, kMarkP, Program.comp_run,
    projectFirst_run, projectSecond_run, ite_true]
  rcases E with ⟨⟩ | ⟨p⟩ | ⟨a, b⟩ | ⟨p, a, n⟩ | ⟨a, k⟩ | ⟨a, n, p⟩ | ⟨m, a⟩ | ⟨c, a⟩ | ⟨⟩ | ⟨⟩ | ⟨t, w⟩ | ⟨a, b⟩ |
    ⟨a, b⟩ | ⟨a, k⟩ | ⟨⟩ | ⟨tR, tL, j, k⟩
  all_goals simp [ENode.fields, ENode.refs, constant_run]
  · simp [bandCupP, constant_run]; omega
  · have := cupJuxtP_cost_false offP bodyP portLeafP tab i x a b
    simp at this
    omega
  · have := bandPlaceP_cost offP tracesP startsP tab i x p a n
    simp at this
    omega
  · have := bandRotateP_cost offP rotItemsP tab i x a k
    simp at this
    omega
  · have := cupCloseNP_cost offP closeP tab i x a n p
    simp at this
    omega
  · have := bandApplyP_cost offP tab i x m a
    simp at this
    omega
  · have := cupScalarP_cost offP tab i x c a
    simp at this
    omega
  · have := cupJuxtP_cost_mtensor offP bodyP portLeafP tab i x a b
    simp at this
    omega
  · have := bandMcompP_cost offP mcompP tab i x a b
    simp at this
    omega
  · have := cupRotMapP_cost offP rotPathP tab i x tR tL j k
    simp at this
    omega

/-- **The bill of a node is polynomial** in the size of its entry. -/
theorem bandBill_bound :
    kAllowance (kelemB eI) (bandBill offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP) := by
  unfold bandBill
  repeat' first | apply kAllowance.add | apply kAllowance.mul | apply kAllowance_const |
    apply kEmpty_bound | apply kOffset_bound | apply kBody_bound | apply kTraces_bound |
    apply cupRotItems_bound | apply cupRotPath_bound

/-- **Every state of the fold of the rows fits one polynomial cap**, uniform over the runs. -/
theorem bandFold_fits (recP : Program I Record eI recordData) :
    ∃ C e : ℕ, ∀ (K : RecordKit) (x : I), RunInv K (recP.run x) →
      ((recP.run x).below ((recP.run x).exprs.length + 1) (recP.run x).rootNode).Nodup →
      ∀ k ≤ (recP.run x).exprs.length,
        (listBitEncoding kkB).size (bandState recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP
          closeP startsP x (keyMark (recP.run x)) k) ≤
          C * ((prodBitEncoding (listBitEncoding kkB) (listBitEncoding (kelemB eI))).size
            ([], (keyElems (recP.run x) (keyMark (recP.run x))).map fun y => (y, x)) + 1) ^ e := by
  obtain ⟨C, e, h⟩ := kkFold_fit (kelemB eI)
    (fun l a => (bandNodeP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP).run (l, a))
    (fun a => discUsedRefs a.1) (bandBill offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP)
    (bandBill_bound offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP)
    (fun l a => bandNodeP_cost offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP l a)
  refine ⟨C, e, ?_⟩
  intro K x hi hn k _
  have hd : (((keyElems (recP.run x) (keyMark (recP.run x))).map fun y => (y, x)).flatMap
      fun a => discUsedRefs a.1).Nodup := by
    rw [List.flatMap_map]
    exact discMarkedRows_nodup hi hn
  have hs := h _ hd k
  simp only [bandState, bandTabStepP, appP_run, singleProgram_run, kTabP, projectFirst_run]
  rw [List.map_take]
  exact hs

end SymPlGH.Paper.Section14Composite
