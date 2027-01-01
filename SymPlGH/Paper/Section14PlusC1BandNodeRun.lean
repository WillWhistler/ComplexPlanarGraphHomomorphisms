module

public import SymPlGH.Paper.Section14PlusC1BandNode

/-!
# The program of a node prints its rows of the cups of the bends and of the wraps by one band (Lemma 14.36)

`bandNodeP_run`: at a kept node, where the data programs are right and the table holds the rows of its children at the
leaf zero, the program of the node prints the rows of the node at the leaf zero; at a placed cup the rows of the disc
of its child are rows of cups of bends and of wraps by one band of that disc, so that their moved paths are read off the
traces (`bandInsR_eq_K`).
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

theorem keyTag_band (cs : List CupRow) : keyTag 0 (cs.map (cupEncR 0)) = cs.map (cupEncR 0) := by
  rw [keyTag_enc 0 0 (by omega) (by omega)]; rfl

theorem length_cupTraces {W A : Type} (K : Kinds W A) : ∀ (d : Disc W A) (n : ℕ) (Xs : List (List W)),
    (cupTraces K d n Xs).length = Xs.length
  | _, _, [] => rfl
  | d, n, X :: Xs => by simp [cupTraces, length_cupTraces K _ _ Xs]

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

variable {Cat K leg cands} in
/-- **The rows of a map of a rotated form**, through the path to the disc of the map of the form. -/
theorem Record.bandRows_rotMap {r : Record} {i tR tL j k : ℕ} (hE : r.exprs[i]? = some (.rotMap tR tL j k)) (o : ℕ) :
    Record.bandRows Cat K r leg cands i o =
      match Record.rotPathData' Cat K r leg cands i tR tL j k with
      | some pre => (cupPrefR pre (if h : j < i then Record.bandRows Cat K r leg cands j
            (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)
            else ([], [])).1,
          cupPrefR [Step.tens_l] (cupPrefR pre (if h : j < i then Record.bandRows Cat K r leg cands j
            (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)
            else ([], [])).1))
      | none => ([], []) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  rw [Record.bandRows, dif_pos hi]
  simp only [he, Record.rotPathData']
  rcases r.exprLegs K tR with _ | lR <;> rcases r.exprLegs K tL with _ | lL <;>
    rcases r.exprLegs K j with _ | lJ <;> dsimp only
  rcases splitItems r.program k lJ.2 with _ | cJ <;>
    rcases splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 with _ | cR <;>
    rcases splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 with _ | cL <;>
    rcases splitItems r.program k lL.2 with _ | cLt <;> rcases splitItems r.program k lR.2 with _ | cRt <;>
    dsimp only
  rcases rotSidePieces Cat r.program leg K i 0 3 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
      (itemsWord r.program cR.1) (itemsWord r.program cRt.2) with _ | oR <;>
    rcases rotSidePieces Cat r.program leg K i 1 2 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
      (itemsWord r.program cL.1) (itemsWord r.program cLt.2) with _ | oL <;> dsimp only
  rcases seamsOf Cat r.program leg cands i oR oL (rotPorts Cat r.program cJ.1) 1
      ((rotPorts Cat r.program cJ.1).length - 1) with _ | ss <;> rfl

variable {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData)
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

local macro "band_simp" : tactic =>
  `(tactic| simp only [Program.fanout_run, appP_run, kPref_run, kShift_run, keyTagP_run, Program.comp_run,
    getDP_run, projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run, natProgram_run, ENode.fields,
    List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, prefKeysP_run, tensRsP_run, ifProgram_run, kOffP,
    kXP, kIP, kArgP, kChildP, kFst, kSnd, kTabP, optionGetD_run, optionIsSome_run, p36WrapStepsP_run,
    mapWithProgram_run, entProgram_run, inProgram_run, natPairP_run, addP_run, takeP_run,
    SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, singleProgram_run])

theorem bandCupP_run {p : ℕ} (hE : (recP.run x).exprs[i]? = some (.cup p)) :
    (bandCupP (I := I) (eI := eI)).run (tab, ((bm, (i, .cup p)), x)) =
      bandKK (Record.bandRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  rw [Record.bandRows, dif_pos hi]
  simp only [he]
  rfl

theorem bandJuxtP_run {a b : ℕ} {E : ENode} (hEq : E = .juxt a b ∨ E = .mtensor a b)
    (hE : (recP.run x).exprs[i]? = some E)
    (hbody : (bodyP.run (x, (i, a))).length =
        ((Record.envParts' Cat leg cands K (recP.run x) i a).body.map fun bd => bd.items.length).getD 0)
    (hl : KOffOK Cat K offP (recP.run x) x i [Step.tens_l]) (hr : KOffOK Cat K offP (recP.run x) x i [Step.tens_r])
    (hA : BTabOK Cat K leg cands (recP.run x) tab i a) (hB : BTabOK Cat K leg cands (recP.run x) tab i b) :
    (cupJuxtP offP bodyP portLeafP false).run (tab, ((bm, (i, E)), x)) =
      bandKK (Record.bandRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  unfold KOffOK at hl hr
  rw [Record.bandRows, dif_pos hi]
  unfold BTabOK at hA hB
  rcases hEq with rfl | rfl <;> simp only [he] <;>
  · simp only [band_child_shift Cat K leg cands (recP.run x) i a, band_child_shift Cat K leg cands (recP.run x) i b]
    generalize (if a < i then Record.bandRows Cat K (recP.run x) leg cands a 0 else ([], [])) = RA at hA
    generalize (if b < i then Record.bandRows Cat K (recP.run x) leg cands b 0 else ([], [])) = RB at hB
    simp only [cupJuxtP]
    band_simp
    simp only [hbody, hl, hr, hA, hB, bandKK, keyTag_band]
    simp [cupEncR, cupPrefR, cupShiftR, bandShift, shiftK, prefK, shiftWrapKey, Function.comp_def]

theorem bandScalarP_run {a c : ℕ} (hE : (recP.run x).exprs[i]? = some (.scalar c a))
    (hl : KOffOK Cat K offP (recP.run x) x i []) (hA : BTabOK Cat K leg cands (recP.run x) tab i a) :
    (cupScalarP offP).run (tab, ((bm, (i, .scalar c a)), x)) =
      bandKK (Record.bandRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  unfold KOffOK at hl
  rw [Record.bandRows, dif_pos hi]
  simp only [he]
  unfold BTabOK at hA
  simp only [band_child_shift Cat K leg cands (recP.run x) i a]
  generalize (if a < i then Record.bandRows Cat K (recP.run x) leg cands a 0 else ([], [])) = RA at hA
  simp only [cupScalarP]
  band_simp
  simp only [hl, hA, bandKK_shift]
  rfl

theorem bandApplyP_run {a m : ℕ} (hE : (recP.run x).exprs[i]? = some (.apply m a))
    (hr : KOffOK Cat K offP (recP.run x) x i [Step.compR]) (hM : BTabOK Cat K leg cands (recP.run x) tab i m) :
    (bandApplyP offP).run (tab, ((bm, (i, .apply m a)), x)) =
      bandKK (Record.bandRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  unfold KOffOK at hr
  rw [Record.bandRows, dif_pos hi]
  simp only [he]
  unfold BTabOK at hM
  simp only [band_child_shift Cat K leg cands (recP.run x) i m]
  generalize (if m < i then Record.bandRows Cat K (recP.run x) leg cands m 0 else ([], [])) = RM at hM
  simp only [bandApplyP]
  band_simp
  simp only [hr, hM, bandKK]
  simp [cupEncR, cupPrefR, cupShiftR, bandShift, shiftK, prefK, shiftWrapKey, Function.comp_def]

theorem bandMcompP_run {a b : ℕ} (hE : (recP.run x).exprs[i]? = some (.mcomp a b))
    (hm : mcompP.run (x, i) = Record.mcompData' Cat K (recP.run x) leg cands i a b)
    (hl : KOffOK Cat K offP (recP.run x) x i [Step.compL]) (hr : KOffOK Cat K offP (recP.run x) x i [Step.compR])
    (hA : BTabOK Cat K leg cands (recP.run x) tab i a) (hB : BTabOK Cat K leg cands (recP.run x) tab i b) :
    (bandMcompP offP mcompP).run (tab, ((bm, (i, .mcomp a b)), x)) =
      bandKK (Record.bandRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  unfold KOffOK at hl hr
  rw [Record.bandRows, dif_pos hi]
  simp only [he]
  unfold BTabOK at hA hB
  simp only [band_child_shift Cat K leg cands (recP.run x) i a, band_child_shift Cat K leg cands (recP.run x) i b]
  generalize (if a < i then Record.bandRows Cat K (recP.run x) leg cands a 0 else ([], [])) = RA at hA
  generalize (if b < i then Record.bandRows Cat K (recP.run x) leg cands b 0 else ([], [])) = RB at hB
  unfold Record.mcompData' at hm
  generalize (Record.envParts' Cat leg cands K (recP.run x) i a).disc = od at hm ⊢
  generalize (Record.envParts' Cat leg cands K (recP.run x) i b).port = op at hm ⊢
  generalize ((recP.run x).exprLegs K b).map Prod.snd = oT at hm ⊢
  simp only [bandMcompP]
  band_simp
  rcases od with _ | Δ <;> rcases op with _ | t <;> rcases oT with _ | T <;> dsimp only at hm ⊢
  all_goals try (by_cases hc : t.atoms = 0 ∧ GapsOK Cat (recP.run x).program Δ T <;>
    simp only [hc, decide_true, decide_false, and_self, if_true, if_false, ite_true, ite_false] at hm ⊢)
  all_goals simp only [hm, hl, hr, hA, hB, bandKK, Bool.false_eq_true, ite_true, ite_false]
  all_goals simp [cupEncR, cupPrefR, cupShiftR, bandShift, shiftK, prefK, shiftWrapKey, Function.comp_def]

theorem bandCloseP_run {a n p : ℕ} (hE : (recP.run x).exprs[i]? = some (.close a n p))
    (hc : closeP.run (x, i) = ((recP.run x).exprLegs K a |>.bind fun la =>
        (splitItems (recP.run x).program n la.2).bind fun c =>
          (splitItems (recP.run x).program (2 * ((recP.run x).program.word p).length) c.2).map fun d => (c, d)).isSome)
    (hl : KOffOK Cat K offP (recP.run x) x i [Step.compL]) (hA : BTabOK Cat K leg cands (recP.run x) tab i a) :
    (cupCloseNP offP closeP).run (tab, ((bm, (i, .close a n p)), x)) =
      bandKK (Record.bandRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  unfold KOffOK at hl
  rw [Record.bandRows, dif_pos hi]
  simp only [he]
  unfold BTabOK at hA
  simp only [band_child_shift Cat K leg cands (recP.run x) i a]
  generalize (if a < i then Record.bandRows Cat K (recP.run x) leg cands a 0 else ([], [])) = RA at hA
  generalize ((recP.run x).exprLegs K a).bind (fun la => (splitItems (recP.run x).program n la.2).bind fun c =>
    (splitItems (recP.run x).program (2 * ((recP.run x).program.word p).length) c.2).map fun d => (c, d)) = ocd at hc ⊢
  simp only [cupCloseNP]
  band_simp
  rcases ocd with _ | cd <;> dsimp only at hc ⊢
  · simp [hc, bandKK]
  · simp only [hc, hl, hA, bandKK, Option.isSome_some, ite_true]
    simp [cupEncR, cupPrefR, cupShiftR, bandShift, shiftK, prefK, shiftWrapKey, Function.comp_def]

theorem bandRotMapP_run {tR tL j k : ℕ} (hE : (recP.run x).exprs[i]? = some (.rotMap tR tL j k))
    (hrp : rotPathP.run (x, i) = Record.rotPathData' Cat K (recP.run x) leg cands i tR tL j k)
    (hl : KOffOK Cat K offP (recP.run x) x i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l])
    (hJ : BTabOK Cat K leg cands (recP.run x) tab i j) :
    (cupRotMapP offP rotPathP).run (tab, ((bm, (i, .rotMap tR tL j k)), x)) =
      bandKK (Record.bandRows Cat K (recP.run x) leg cands i 0) := by
  unfold KOffOK at hl
  rw [Record.bandRows_rotMap hE]
  unfold BTabOK at hJ
  simp only [band_child_shift Cat K leg cands (recP.run x) i j]
  generalize (if j < i then Record.bandRows Cat K (recP.run x) leg cands j 0 else ([], [])) = RJ at hJ
  simp only [cupRotMapP]
  band_simp
  rcases hpd : Record.rotPathData' Cat K (recP.run x) leg cands i tR tL j k with _ | pre <;> rw [hpd] at hrp <;>
    dsimp only
  · simp [hrp, bandKK]
  · simp only [hrp, hl, hJ, bandKK, Option.isSome_some, ite_true, Option.getD_some]
    simp [cupEncR, cupPrefR, cupShiftR, bandShift, shiftK, prefK, shiftWrapKey, Function.comp_def]

theorem bandRotateP_run {a k : ℕ} (hE : (recP.run x).exprs[i]? = some (.rotate a k))
    (hit : rotItemsP.run (x, i) = Record.rotData K (recP.run x) a k)
    (hl : KOffOK Cat K offP (recP.run x) x i [Step.compR, Step.compL, Step.tens_r, Step.tens_l])
    (hA : BTabOK Cat K leg cands (recP.run x) tab i a) :
    (bandRotateP offP rotItemsP).run (tab, ((bm, (i, .rotate a k)), x)) =
      bandKK (Record.bandRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  unfold KOffOK at hl
  rw [Record.bandRows, dif_pos hi]
  simp only [he]
  unfold BTabOK at hA
  simp only [band_child_shift Cat K leg cands (recP.run x) i a]
  generalize (if a < i then Record.bandRows Cat K (recP.run x) leg cands a 0 else ([], [])) = RA at hA
  unfold Record.rotData at hit
  generalize ((recP.run x).exprLegs K a).bind (fun la => splitItems (recP.run x).program k la.2) = oc at hit ⊢
  simp only [bandRotateP, bandRotKeyP]
  band_simp
  rcases oc with _ | c <;> dsimp only at hit ⊢
  · simp [hit, bandKK]
  · simp only [hit, hl, hA, bandKK, Option.isSome_some, ite_true, Option.map_some, Option.getD_some,
      SymPlGH.Record.Direct.CoreProg.idxsProgram_run]
    simp only [List.map_append, List.map_map]
    have hR : ∀ t ∈ List.range c.1.length, (Step.compL :: p36WrapSteps (List.take t c.1).length ++
        [Step.compL, Step.tens_r], ((0 : ℕ), [((0 : ℕ), (0 : ℕ))], Nat.pair (t + t) 0)) =
        cupEncR 0 (bandRow (rotatePath t ++ [Step.compL, Step.tens_r]) (0 + 2 * t) 0) := by
      intro t ht
      have ht' := List.mem_range.mp ht
      simp [cupEncR, bandRow, cupPartPair, rotatePath, Nat.min_eq_left ht'.le, two_mul]
    refine Prod.ext ?_ ?_
    · dsimp only
      congr 1
      · simp [cupEncR, cupPrefR, cupShiftR, bandShift, shiftWrapKey, rotatePath, Function.comp_def]
      · exact List.map_congr_left hR
    · dsimp only
      simp only [cupPrefR, List.map_append, List.map_map]
      congr 1
      · simp [cupEncR, cupShiftR, bandShift, shiftWrapKey, rotatePath, Function.comp_def]
      · apply List.map_congr_left
        intro t ht
        simp [cupEncR, bandRow, cupPartPair, rotatePath, Nat.min_eq_left (List.mem_range.mp ht).le, two_mul]

end SymPlGH.Paper.Section14Composite
