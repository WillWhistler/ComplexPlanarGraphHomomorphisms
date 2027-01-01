module

public import SymPlGH.Paper.Section14PlusC1BandNodeRun

/-!
# The program of a node at a placed cup, and at every kept node (Lemma 14.36)

`bandPlaceP_run`: at a placed cup the program prints the rows of the node at the leaf zero, where the rows of the disc
of its child are rows of cups of bends and of wraps by one band of that disc. `bandNodeP_run`: at every kept node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run natProgram natProgram_run natPairP natPairP_run takeP takeP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run isNatProgram
  isNatProgram_run singleProgram singleProgram_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData)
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
  (startsP : Program (I × ℕ) (List ℕ) (prodBitEncoding eI NB) LNB)
  (tab : List KK) (bm : Bool) (i : ℕ) (x : I)

set_option maxHeartbeats 1600000 in
theorem bandPlaceP_run {p a n : ℕ} (hE : (recP.run x).exprs[i]? = some (.placeCup p a n))
    (htr : tracesP.run (x, i) = Record.placeData' Cat K (recP.run x) leg cands i p a n)
    (hst : startsP.run (x, i) = Record.placeStarts Cat K (recP.run x) p)
    (hl1 : KOffOK Cat K offP (recP.run x) x i [Step.compL])
    (hl2 : KOffOK Cat K offP (recP.run x) x i [Step.compR, Step.tens_r, Step.tens_l])
    (hA : BTabOK Cat K leg cands (recP.run x) tab i a)
    (hBC : ∀ da, (Record.envParts' Cat leg cands K (recP.run x) i a).disc = some da →
      ∀ c ∈ (if a < i then Record.bandRows Cat K (recP.run x) leg cands a 0 else ([], [])).1, ∃ S, BCup da c.1 S) :
    (bandPlaceP offP tracesP startsP).run (tab, ((bm, (i, .placeCup p a n)), x)) =
      bandKK (Record.bandRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  unfold KOffOK at hl1 hl2
  rw [Record.bandRows, dif_pos hi]
  simp only [he]
  unfold BTabOK at hA
  simp only [band_child_shift Cat K leg cands (recP.run x) i a]
  unfold Record.placeData' at htr
  generalize (if a < i then Record.bandRows Cat K (recP.run x) leg cands a 0 else ([], [])) = RA at hA hBC
  generalize ((recP.run x).exprLegs K a).bind (fun la => splitItems (recP.run x).program n la.2) = oc at htr ⊢
  generalize (Record.envParts' Cat leg cands K (recP.run x) i a).disc = oda at htr hBC ⊢
  simp only [bandPlaceP, bandNewKeyP]
  simp only [Program.fanout_run, appP_run, kPref_run, kShift_run, Program.comp_run,
    getDP_run, projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run, natProgram_run, ENode.fields,
    List.getD_cons_zero, List.getD_cons_succ, ifProgram_run, kOffP, kXP, kIP, kArgP, kChildP, kFst, kTabP,
    optionGetD_run, optionIsSome_run, mapWithProgram_run, entProgram_run, inProgram_run, natPairP_run,
    SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, hst, htr, hl1, hl2, hA]
  rcases oc with _ | c <;> rcases oda with _ | da <;> dsimp only
  any_goals simp [bandKK, prefK]
  set Xs := cupBlocks Cat (recP.run x).program p (Record.gapPlan Cat K (recP.run x)) with hXs
  set pos := (discLetters Cat (recP.run x).program c.1).length
  set oc0 := Record.childOff Cat K (recP.run x) i [Step.compR, Step.tens_r, Step.tens_l] 0
  set off := Record.childOff Cat K (recP.run x) i [Step.compL] 0
  have hB : ∀ c' ∈ cupShiftR off RA.1, ∃ S, BCup da c'.1 S := by
    intro c' hc'
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc'
    exact hBC da rfl c0 hc0
  have hrows := bandInsR_eq_K (plusKinds Cat (recP.run x).program) da pos Xs (placeKf oc0 Xs) _ hB
  have hkeys := bandInsK_keys (cupTraces (plusKinds Cat (recP.run x).program) da pos Xs)
    ((List.range Xs.length).map (placeKf oc0 Xs)) (cupShiftR off RA.1)
    (by rw [length_cupTraces]; simp)
  have hkl : (Record.placeStarts Cat K (recP.run x) p).map
      (fun st => ((0 : ℕ), [((0 : ℕ), st)], Nat.pair oc0 0)) = ((List.range Xs.length).map (placeKf oc0 Xs)).map
        bandKeyOf := by
    simp [Record.placeStarts, placeKf, bandKeyOf, hXs, Function.comp_def]
  have hsw : shiftWrapKeysP.run (off, RA.1.map (cupEncR 0)) = (cupShiftR off RA.1).map (cupEncR 0) := by
    rw [← shiftK_enc, shiftWrapKeysP_run]; rfl
  simp only [Option.isSome_some, ite_true, Option.getD_some, bandKeysInsP_run, bandKK, hsw]
  rw [hkl, ← hkeys, ← hrows]
  exact ⟨rfl, by simp [bandShift, cupPrefR, cupEncR, Function.comp_def]⟩

set_option maxHeartbeats 1600000 in
/-- **At a kept node the program writes the rows of the node at the leaf zero.** -/
theorem bandNodeP_run {E : ENode} (hE : (recP.run x).exprs[i]? = some E) (hnb : ∀ a k, E ≠ .bend a k)
    (hd : BandData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP startsP i x E)
    (htab : ∀ a p, WrapChild E a p → BTabOK Cat K leg cands (recP.run x) tab i a)
    (hBC : ∀ p a n, E = .placeCup p a n → ∀ da, (Record.envParts' Cat leg cands K (recP.run x) i a).disc = some da →
      ∀ c ∈ (if a < i then Record.bandRows Cat K (recP.run x) leg cands a 0 else ([], [])).1, ∃ S, BCup da c.1 S) :
    (bandNodeP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP).run
      (tab, ((true, (i, E)), x)) = bandKK (Record.bandRows Cat K (recP.run x) leg cands i 0) := by
  have hsel : ∀ n : ℕ, (isNatProgram (kTagP (I := I) (eI := eI)) n).run (tab, ((true, (i, E)), x)) =
      decide (E.fields.1 = n) := by
    intro n; simp [kTagP, isNatProgram_run, enodeFieldsP_run]; exact decide_eq_decide.mpr Iff.rfl
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  have hrows : ∀ (h : (match E with
      | .fixed _ _ _ => True | .fixedMap _ _ _ => True | .transport _ _ _ => True | .detached _ _ => True
      | .ident _ => True | _ => False)), bandKK (Record.bandRows Cat K (recP.run x) leg cands i 0) = ([], []) := by
    intro h
    rw [Record.bandRows, dif_pos hi]
    simp only [he]
    cases E <;> simp_all [bandKK]
  obtain ⟨hcd, hst⟩ := hd
  simp only [bandNodeP, ifProgram_run, hsel, kMarkP, Program.comp_run, projectFirst_run, projectSecond_run, ite_true]
  rcases E with ⟨⟩ | ⟨p⟩ | ⟨a, b⟩ | ⟨p, a, n⟩ | ⟨a, k⟩ | ⟨a, n, p⟩ | ⟨m, a⟩ | ⟨c, a⟩ | ⟨⟩ | ⟨⟩ | ⟨t, w⟩ | ⟨a, b⟩ |
    ⟨a, b⟩ | ⟨a, k⟩ | ⟨⟩ | ⟨tR, tL, j, k⟩
  all_goals simp only [ENode.fields, decide_eq_true_eq]
  · simp [constant_run]; exact (hrows trivial).symm
  · simp only [ite_true]; exact bandCupP_run Cat K leg cands recP tab true i x hE
  · simp
    obtain ⟨hbody, hl, hr⟩ := hcd
    exact bandJuxtP_run Cat K leg cands recP offP bodyP portLeafP tab true i x (Or.inl rfl) hE hbody hl hr
      (htab a _ .juxtL) (htab b _ .juxtR)
  · simp
    obtain ⟨htr, -, -, hl1, hl2⟩ := hcd
    exact bandPlaceP_run Cat K leg cands recP offP tracesP startsP tab true i x hE htr (hst p a n rfl) hl1 hl2
      (htab a _ .placeCup) (hBC p a n rfl)
  · simp
    obtain ⟨hit, hl⟩ := hcd
    exact bandRotateP_run Cat K leg cands recP offP rotItemsP tab true i x hE hit hl (htab a _ .rotate)
  · simp
    obtain ⟨hc, hl⟩ := hcd
    exact bandCloseP_run Cat K leg cands recP offP closeP tab true i x hE hc hl (htab a _ .close)
  · simp
    obtain ⟨-, hr⟩ := hcd
    exact bandApplyP_run Cat K leg cands recP offP tab true i x hE hr (htab m _ .applyR)
  · simp
    exact bandScalarP_run Cat K leg cands recP offP tab true i x hE hcd (htab a _ .scalar)
  · simp [constant_run]; exact (hrows trivial).symm
  · simp [constant_run]; exact (hrows trivial).symm
  · simp [constant_run]; exact (hrows trivial).symm
  · simp
    obtain ⟨hbody, -, hl, hr⟩ := hcd
    exact bandJuxtP_run Cat K leg cands recP offP bodyP portLeafP tab true i x (Or.inr rfl) hE hbody hl hr
      (htab a _ .mtensorL) (htab b _ .mtensorR)
  · simp
    obtain ⟨hm, hl, hr⟩ := hcd
    exact bandMcompP_run Cat K leg cands recP offP mcompP tab true i x hE hm hl hr (htab a _ .mcompL)
      (htab b _ .mcompR)
  · exact absurd rfl (hnb a k)
  · simp [constant_run]; exact (hrows trivial).symm
  · simp
    obtain ⟨hrp, hl⟩ := hcd
    exact bandRotMapP_run Cat K leg cands recP offP rotPathP tab true i x hE hrp hl (htab j _ .rotMap)

theorem bandNodeP_false (E : ENode) :
    (bandNodeP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP).run
      (tab, ((false, (i, E)), x)) = ([], []) := by
  simp [bandNodeP, ifProgram_run, constant_run, kMarkP]

end SymPlGH.Paper.Section14Composite
