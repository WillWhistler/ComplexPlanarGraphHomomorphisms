module

public import SymPlGH.Paper.Section14PlusC1CapFold
public import SymPlGH.Paper.Section14PlusC1CupFoldCost

/-!
# The fold of the rows of the parts of the pairings fits a polynomial cap (Lemma 14.36)

The rows printed at a node cost at most the bill of the node and, once each, the costs of the rows of its children
(`capNodeP_cost`): the own rows of a closing, of a rotation and of a map of a rotated form do not read the table, so
they cost at most the rows of the node printed from the empty table. The bill is polynomial in the size of the entry
(`capBill_bound`). Every state of the fold then fits one cap `C · (s + 1) ^ e`, uniform over the runs
(`capFold_fits`).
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

variable {P : PlusData} (Cat : PlusCatalogue P) {I : Type} {eI : BitEncoding I}
  (offP : Program (I × (ℕ × List Step)) ℕ (prodBitEncoding eI (prodBitEncoding NB stepsBits)) NB)
  (bodyP : Program (I × (ℕ × ℕ)) (List Item) (prodBitEncoding eI (prodBitEncoding NB NB)) ItemsB)
  (tracesP : Program (I × ℕ) (Option (List (List Step × ℕ))) (prodBitEncoding eI NB)
    (optionBitEncoding (listBitEncoding traceBits)))
  (mcompP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)
  (rotItemsP : Program (I × ℕ) (Option (List Item)) (prodBitEncoding eI NB) (optionBitEncoding ItemsB))
  (rotPathP : Program (I × ℕ) (Option (List Step)) (prodBitEncoding eI NB) (optionBitEncoding stepsBits))
  (closeP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)
  (rmItemsP : Program (I × ℕ) (Option (List Item)) (prodBitEncoding eI NB) (optionBitEncoding ItemsB))
  (CP : Cat.Programs)
  (tab : List KK) (i : ℕ) (x : I)

theorem capShiftK_nil (u : ℕ) : shiftK u ([] : KeyList) = [] := rfl

theorem capPrefK_nil (p : List Step) : prefK p ([] : KeyList) = [] := rfl

theorem capKKCost_nil : kkCost (([] : KeyList), ([] : KeyList)) = 0 := rfl

/-- A disc of keys with one own row appended costs at most the disc of the own row alone and the other keys. -/
theorem capDisc_own (Y : KeyList) (o : List Step × OccKey) :
    kkCost (Y ++ [o], prefK [Step.tens_l] (Y ++ [o])) ≤ kkCost ([o], prefK [Step.tens_l] [o]) + kCost Y + 1 := by
  refine (kkCost_disc _).trans ?_
  have h1 := kCost_append Y [o]
  have h2 := kkCost_fst ([o], prefK [Step.tens_l] [o])
  dsimp only at h2
  omega

local macro "cap_run_simp" : tactic =>
  `(tactic| simp only [capJuxtP, capApplyP, capMcompP, capCloseNP, capRotateP, capRotMapP, capPlaceP,
    Program.fanout_run, appP_run, kPref_run, kShift_run, keyTrP_run,
    Program.comp_run, getDP_run, projectFirst_run, projectSecond_run, constant_run,
    enodeFieldsP_run, natProgram_run, ENode.fields, List.getD_cons_zero, List.getD_cons_succ, cupPrefKeysP_run,
    tensRsP_run, ifProgram_run, kOffP_run', kArgP, kChildP, kFst, kSnd, kTabP, kXP, kIP, optionGetD_run,
    optionIsSome_run, p36WrapStepsP_run, singleProgram_run, capOwnKP_some, capOwnKP_none, portsProgram_run,
    programP_run, cupShiftWrapKeysP_run, capShiftK_nil, capPrefK_nil, ↓reduceIte,
    List.append_nil, List.nil_append, List.getD_nil, Bool.false_eq_true, ite_false, ite_true])

theorem capJuxtP_cost_juxt (a b : ℕ) :
    kkCost ((capJuxtP offP bodyP).run (tab, ((true, (i, .juxt a b)), x))) ≤
      kkCost (tab.getD a ([], [])) + kkCost (tab.getD b ([], [])) +
      NB.size (offP.run (x, i, [Step.tens_l])) + NB.size (offP.run (x, i, [Step.tens_r])) +
      (bodyP.run (x, i, a)).length + 10 := by
  cap_run_simp
  generalize tab.getD a ([], []) = A
  generalize tab.getD b ([], []) = B
  have hA1 := kkCost_fst A
  have hA2 := kkCost_snd A
  have hB1 := kkCost_fst B
  have hB2 := kkCost_snd B
  have h1 := kCost_ps [Step.tens_l] (offP.run (x, i, [Step.tens_l])) A.1
  have h2 := kCost_ps [Step.tens_r, Step.tens_l] (offP.run (x, i, [Step.tens_r])) B.1
  have h3 := kCost_shift (offP.run (x, i, [Step.tens_l])) A.2
  have h4 := (kCost_pref (tensRs (bodyP.run (x, i, a)).length) _).trans
    (Nat.add_le_add_right (kCost_shift (offP.run (x, i, [Step.tens_r])) B.2) _)
  rw [length_tensRs] at h4
  simp only [List.length_cons, List.length_nil] at h1 h2
  apply max_le
  · refine (kCost_append _ _).trans ?_; omega
  · refine (kCost_append _ _).trans ?_; omega

theorem capJuxtP_cost_mtensor (a b : ℕ) :
    kkCost ((capJuxtP offP bodyP).run (tab, ((true, (i, .mtensor a b)), x))) ≤
      kkCost (tab.getD a ([], [])) + kkCost (tab.getD b ([], [])) +
      NB.size (offP.run (x, i, [Step.tens_l])) + NB.size (offP.run (x, i, [Step.tens_r])) +
      (bodyP.run (x, i, a)).length + 10 := by
  cap_run_simp
  generalize tab.getD a ([], []) = A
  generalize tab.getD b ([], []) = B
  have hA1 := kkCost_fst A
  have hA2 := kkCost_snd A
  have hB1 := kkCost_fst B
  have hB2 := kkCost_snd B
  have h1 := kCost_ps [Step.tens_l] (offP.run (x, i, [Step.tens_l])) A.1
  have h2 := kCost_ps [Step.tens_r, Step.tens_l] (offP.run (x, i, [Step.tens_r])) B.1
  have h3 := kCost_shift (offP.run (x, i, [Step.tens_l])) A.2
  have h4 := (kCost_pref (tensRs (bodyP.run (x, i, a)).length) _).trans
    (Nat.add_le_add_right (kCost_shift (offP.run (x, i, [Step.tens_r])) B.2) _)
  rw [length_tensRs] at h4
  simp only [List.length_cons, List.length_nil] at h1 h2
  apply max_le
  · refine (kCost_append _ _).trans ?_; omega
  · refine (kCost_append _ _).trans ?_; omega

theorem capPlaceP_cost (p a n : ℕ) :
    kkCost ((capPlaceP offP tracesP).run (tab, ((true, (i, .placeCup p a n)), x))) ≤
      kkCost (tab.getD a ([], [])) + NB.size (offP.run (x, i, [Step.compL])) +
      2 * ((tracesP.run (x, i)).getD []).length + 10 := by
  cap_run_simp
  split_ifs
  · refine (kkCost_disc _).trans ?_
    have := (kCost_keyTr ((tracesP.run (x, i)).getD []) _).trans
      (Nat.add_le_add_right (kCost_shift (offP.run (x, i, [Step.compL])) (tab.getD a ([], [])).1) _)
    have := kkCost_fst (tab.getD a ([], []))
    omega
  · rw [capPrefK_nil, capKKCost_nil]; omega

theorem capRotateP_cost (recP : Program I Record eI recordData) (a k : ℕ) :
    kkCost ((capRotateP Cat recP offP rotItemsP CP).run (tab, ((true, (i, .rotate a k)), x))) ≤
      kkCost ((capRotateP Cat recP offP rotItemsP CP).run ([], ((true, (i, .rotate a k)), x))) +
      kkCost (tab.getD a ([], [])) + NB.size (offP.run (x, i, [Step.compR, Step.compL, Step.tens_r, Step.tens_l])) +
      4 * ((rotItemsP.run (x, i)).getD []).length + 10 := by
  cap_run_simp
  split_ifs
  · refine (capDisc_own _ _).trans ?_
    have := kCost_ps ([Step.compL] ++ p36WrapSteps ((rotItemsP.run (x, i)).getD []).length)
      (offP.run (x, i, [Step.compR, Step.compL, Step.tens_r, Step.tens_l])) (tab.getD a ([], [])).1
    have := kkCost_fst (tab.getD a ([], []))
    simp only [List.length_append, length_p36WrapSteps, List.length_cons, List.length_nil] at *
    omega
  · rw [capKKCost_nil]; omega

theorem capCloseNP_cost (a n p : ℕ) :
    kkCost ((capCloseNP offP closeP).run (tab, ((true, (i, .close a n p)), x))) ≤
      kkCost ((capCloseNP offP closeP).run ([], ((true, (i, .close a n p)), x))) +
      kkCost (tab.getD a ([], [])) + NB.size (offP.run (x, i, [Step.compL])) + 10 := by
  cap_run_simp
  split_ifs
  · refine (capDisc_own _ _).trans ?_
    have := kCost_ps [Step.compL] (offP.run (x, i, [Step.compL])) (tab.getD a ([], [])).1
    have := kkCost_fst (tab.getD a ([], []))
    simp only [List.length_cons, List.length_nil] at *
    omega
  · rw [capKKCost_nil]; omega

theorem capApplyP_cost (m a : ℕ) :
    kkCost ((capApplyP offP).run (tab, ((true, (i, .apply m a)), x))) ≤
      kkCost (tab.getD m ([], [])) + NB.size (offP.run (x, i, [Step.compR])) + 10 := by
  cap_run_simp
  refine (kkCost_disc _).trans ?_
  have := kCost_ps [Step.compR] (offP.run (x, i, [Step.compR])) (tab.getD m ([], [])).2
  have := kkCost_snd (tab.getD m ([], []))
  simp only [List.length_cons, List.length_nil] at *
  omega

theorem capMcompP_cost (a b : ℕ) :
    kkCost ((capMcompP offP mcompP).run (tab, ((true, (i, .mcomp a b)), x))) ≤
      kkCost (tab.getD a ([], [])) + kkCost (tab.getD b ([], [])) + NB.size (offP.run (x, i, [Step.compL])) +
      NB.size (offP.run (x, i, [Step.compR])) + 10 := by
  cap_run_simp
  have h1 := kCost_ps [Step.compR] (offP.run (x, i, [Step.compR])) (tab.getD b ([], [])).2
  have h2 := kkCost_snd (tab.getD b ([], []))
  have h3 := kCost_shift (offP.run (x, i, [Step.compL])) (tab.getD a ([], [])).1
  have h4 := kkCost_fst (tab.getD a ([], []))
  simp only [List.length_cons, List.length_nil] at *
  split_ifs <;> refine (kkCost_disc _).trans ?_ <;> omega

theorem capRotMapP_cost (recP : Program I Record eI recordData) (tR tL j k : ℕ) :
    kkCost ((capRotMapP Cat recP offP rotPathP rmItemsP CP).run (tab, ((true, (i, .rotMap tR tL j k)), x))) ≤
      kkCost ((capRotMapP Cat recP offP rotPathP rmItemsP CP).run ([], ((true, (i, .rotMap tR tL j k)), x))) +
      kkCost (tab.getD j ([], [])) +
      NB.size (offP.run (x, i, [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l])) +
      ((rotPathP.run (x, i)).getD []).length + 10 := by
  cap_run_simp
  split_ifs
  · refine (capDisc_own _ _).trans ?_
    have := kCost_ps ((rotPathP.run (x, i)).getD [])
      (offP.run (x, i, [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l])) (tab.getD j ([], [])).1
    have := kkCost_fst (tab.getD j ([], []))
    omega
  · rw [capKKCost_nil]; omega

/-- **The bill of a node**: the cost of its rows printed from the empty table (its own rows among them), and of the
data it reads. -/
def capBill (recP : Program I Record eI recordData) (y : KElem I) : ℕ :=
  100 + 100 * kkCost ((capNodeP Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP).run
      ([], y)) +
    (bodyP.run (y.2, y.1.2.1, y.1.2.2.fields.2.1.getD 0 0)).length +
    10 * ((tracesP.run (y.2, y.1.2.1)).getD []).length +
    10 * ((rotItemsP.run (y.2, y.1.2.1)).getD []).length +
    ((rotPathP.run (y.2, y.1.2.1)).getD []).length +
    kOffset offP [] y + kOffset offP [Step.tens_l] y + kOffset offP [Step.tens_r] y +
    kOffset offP [Step.compL] y + kOffset offP [Step.compR] y +
    kOffset offP [Step.compR, Step.compL, Step.tens_r, Step.tens_l] y +
    kOffset offP [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] y

set_option maxHeartbeats 1600000 in
/-- **One charge per reference**: the rows of a node cost at most its bill and the costs of the rows of its children. -/
theorem capNodeP_cost (recP : Program I Record eI recordData) (y : KElem I) :
    kkCost ((capNodeP Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP).run (tab, y)) ≤
      capBill Cat offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP recP y +
        ((discUsedRefs y.1).map fun j => kkCost (tab.getD j ([], []))).sum := by
  rcases y with ⟨⟨_ | _, i, E⟩, x⟩
  · rw [capNodeP_false]; simp
  have hsel (l : List KK) : ∀ n : ℕ, (isNatProgram (kTagP (I := I) (eI := eI)) n).run (l, ((true, (i, E)), x)) =
      decide (E.fields.1 = n) := by
    intro n; simp [kTagP, isNatProgram_run, enodeFieldsP_run]; exact decide_eq_decide.mpr Iff.rfl
  simp only [capBill, kOffset, discUsedRefs, capNodeP, ifProgram_run, hsel, kMarkP, Program.comp_run,
    projectFirst_run, projectSecond_run, ite_true]
  rcases E with ⟨⟩ | ⟨p⟩ | ⟨a, b⟩ | ⟨p, a, n⟩ | ⟨a, k⟩ | ⟨a, n, p⟩ | ⟨m, a⟩ | ⟨c, a⟩ | ⟨⟩ | ⟨⟩ | ⟨t, w⟩ | ⟨a, b⟩ |
    ⟨a, b⟩ | ⟨a, k⟩ | ⟨⟩ | ⟨tR, tL, j, k⟩
  all_goals simp [ENode.fields, ENode.refs, constant_run]
  · have := capJuxtP_cost_juxt offP bodyP tab i x a b
    simp at this
    omega
  · have := capPlaceP_cost offP tracesP tab i x p a n
    simp at this
    omega
  · have := capRotateP_cost Cat offP rotItemsP CP tab i x recP a k
    simp at this
    omega
  · have := capCloseNP_cost offP closeP tab i x a n p
    simp at this
    omega
  · have := capApplyP_cost offP tab i x m a
    simp at this
    omega
  · have := cupScalarP_cost offP tab i x c a
    simp at this
    omega
  · have := capJuxtP_cost_mtensor offP bodyP tab i x a b
    simp at this
    omega
  · have := capMcompP_cost offP mcompP tab i x a b
    simp at this
    omega
  · have := capRotMapP_cost Cat offP rotPathP rmItemsP CP tab i x recP tR tL j k
    simp at this
    omega

/-- **The bill of a node is polynomial** in the size of its entry. -/
theorem capBill_bound (recP : Program I Record eI recordData) :
    kAllowance (kelemB eI) (capBill Cat offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP recP) := by
  unfold capBill
  repeat' first | apply kAllowance.add | apply kAllowance.mul | apply kAllowance_const |
    apply kEmpty_bound | apply kOffset_bound | apply kBody_bound | apply kTraces_bound |
    apply cupRotItems_bound | apply cupRotPath_bound

/-- **Every state of the fold of the rows of the parts of the pairings fits one polynomial cap**, uniform over the
runs. -/
theorem capFold_fits (recP : Program I Record eI recordData) :
    ∃ C e : ℕ, ∀ (K : RecordKit) (x : I), RunInv K (recP.run x) →
      ((recP.run x).below ((recP.run x).exprs.length + 1) (recP.run x).rootNode).Nodup →
      ∀ k ≤ (recP.run x).exprs.length,
        (listBitEncoding kkB).size (capState Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP
          x (keyMark (recP.run x)) k) ≤
          C * ((prodBitEncoding (listBitEncoding kkB) (listBitEncoding (kelemB eI))).size
            ([], (keyElems (recP.run x) (keyMark (recP.run x))).map fun y => (y, x)) + 1) ^ e := by
  obtain ⟨C, e, h⟩ := kkFold_fit (kelemB eI)
    (fun l a => (capNodeP Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP).run (l, a))
    (fun a => discUsedRefs a.1) (capBill Cat offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP recP)
    (capBill_bound Cat offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP recP)
    (fun l a => capNodeP_cost Cat offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP l recP a)
  refine ⟨C, e, ?_⟩
  intro K x hi hn k _
  have hd : (((keyElems (recP.run x) (keyMark (recP.run x))).map fun y => (y, x)).flatMap
      fun a => discUsedRefs a.1).Nodup := by
    rw [List.flatMap_map]
    exact discMarkedRows_nodup hi hn
  have hs := h _ hd k
  simp only [capState, capTabStepP, appP_run, singleProgram_run, kTabP, projectFirst_run]
  rw [List.map_take]
  exact hs

end SymPlGH.Paper.Section14Composite
