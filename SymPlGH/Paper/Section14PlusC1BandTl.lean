module

public import SymPlGH.Paper.Section14PlusC1BandCost
public import SymPlGH.Paper.Section14PlusC1CupTl
public import SymPlGH.Paper.Section14PlusDiscFamilyBlockCode
public import SymPlGH.Paper.Section14PlusDiscList

/-!
# The letter of `T` at a letter of the cup of a wrap by one band, as a program (Lemma 14.36)

The program `bandTlP` folds the rows of the cups of the bends and of the wraps by one band of the nodes at the leaf
zero (`bandFoldP`, capped), takes the keys of the disc of the root and reads the letter of `D⁺` at the path of the cup
and the letter (`bandLookP`); where the data programs are right and the states fit the cap, it computes the letter
`bandLook` of the rows of the root (`bandTlP_run`). The letters before the blocks of a placed cup are read by
`bandStartsP`. At the outcome of the run, for a wrap by one band `.wrap [] Xs (.ident Xs) da` of the pruned family of
the disc with the seams of the root at the position `p`, the letter printed at `(p, i)` is taken by the letter map of
`D⁺` to the letter `1 + 2 i` after the leaf of the wrap in the written-out disc (the letter `2 i` of its cup), and it is
a letter of a cup of `T` of a node of the program with the letter `i` of `Xs` there (`bandTl_exists`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram
  entProgram_run inProgram inProgram_run takeP takeP_run idxsProgram idxsProgram_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run)

/-! ## The lookup at the root -/

/-- **The letter of `D⁺` of the letter number `i` of the cup at the path `Q`**, read at the first key at `Q`. -/
def bandLookK (ks : KeyList) (Q : List Step) (i : ℕ) : ℕ × ℕ :=
  let k := (ks.filter fun e => e.1 == Q).getD 0 ([], (0, [], 0))
  ((Nat.unpair k.2.2.2).1, (k.2.2.1.getD 0 (0, 0)).2 + i)

theorem bandLookK_enc (rows : List CupRow) (Q : List Step) (i : ℕ) (h : ∃ c ∈ rows, c.1 = Q) :
    bandLookK (rows.map (cupEncR 0)) Q i = bandLook rows Q i := by
  have hf : (rows.find? fun c => decide (c.1 = Q)).isSome := by
    rw [List.find?_isSome]; obtain ⟨c, hc, hq⟩ := h; exact ⟨c, hc, by simp [hq]⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hf
  have hfl : (rows.filter fun c => decide (c.1 = Q)).head? = some c := by
    rw [List.head?_filter]; exact hc
  obtain ⟨l, hl⟩ : ∃ l, rows.filter (fun c => decide (c.1 = Q)) = c :: l := by
    rcases hfl' : rows.filter (fun c => decide (c.1 = Q)) with _ | ⟨c', l⟩
    · rw [hfl'] at hfl; cases hfl
    · rw [hfl'] at hfl
      simp only [List.head?_cons, Option.some.injEq] at hfl
      exact ⟨l, hfl'.trans (by rw [hfl])⟩
  have hmap : ((rows.map (cupEncR 0)).filter fun e => e.1 == Q) = (c :: l).map (cupEncR 0) := by
    rw [← hl, List.filter_map]
    congr 2
    funext c
    rw [Bool.eq_iff_iff]
    simp [cupEncR]
  simp only [bandLookK, hmap, bandLook, hc, List.map_cons, List.getD_cons_zero, Option.map_some, Option.getD_some]
  rcases hp : c.2.2.2.2 with _ | ⟨len, st⟩ | _ | _ | _ | _ | _ <;>
    simp [cupEncR, cupPartPair, bandSt, hp]

/-- The keys of the rows encoded, as a program input. -/
abbrev lookB : BitEncoding (KeyList × (List Step × ℕ)) := prodBitEncoding geomKeysBits (prodBitEncoding stepsBits NB)

/-- **The lookup at the root**, as a program. -/
def bandLookP : Program (KeyList × (List Step × ℕ)) (ℕ × ℕ) lookB (prodBitEncoding NB NB) :=
  let ks := projectFirst geomKeysBits (prodBitEncoding stepsBits NB)
  let Q := (projectFirst stepsBits NB).comp (projectSecond geomKeysBits (prodBitEncoding stepsBits NB))
  let i := (projectSecond stepsBits NB).comp (projectSecond geomKeysBits (prodBitEncoding stepsBits NB))
  let F := SymPlGH.Record.Direct.CoreProg.filterWithProgram ks ((equalFramedLists stepBits).comp
    (((projectFirst stepsBits wrapKeyBits).comp (entProgram keyB)).fanout (inProgram Q)))
  let k := getDP (natProgram 0) F ([], (0, [], 0))
  let kk := (projectSecond stepsBits wrapKeyBits).comp k
  let oT := (projectFirst NB NB).comp (unpairProgram.comp ((projectSecond _ NB).comp ((projectSecond NB _).comp kk)))
  let st := (projectSecond NB NB).comp (getDP (natProgram 0) ((projectFirst _ NB).comp ((projectSecond NB _).comp kk))
    (0, 0))
  oT.fanout (addP st i)

theorem bandLookP_run (ks : KeyList) (Q : List Step) (i : ℕ) : bandLookP.run (ks, (Q, i)) = bandLookK ks Q i := by
  simp only [bandLookP, bandLookK, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run,
    getDP_run, natProgram_run, SymPlGH.Record.Direct.CoreProg.filterWithProgram_run, entProgram_run, inProgram_run, equalFramedLists_run,
    unpairProgram_run, addP_run]

/-! ## The program -/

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

/-- **The letter of `D⁺` at a letter of the cup of a wrap by one band, as a program**: the keys of the root from the
capped fold of the rows, read at the path of the cup of the wrap at the position `p` and the letter `i`. -/
def bandTlP (C e : ℕ) : Program (I × (List Step × ℕ)) (ℕ × ℕ) (prodBitEncoding eI (prodBitEncoding stepsBits NB))
    (prodBitEncoding NB NB) :=
  bandLookP.comp (((projectFirst geomKeysBits geomKeysBits).comp
    (getDP (rRoot.comp (recP.comp (projectFirst _ _)))
      ((bandFoldP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP C e).comp
        ((keyElemsP recP).comp (projectFirst _ _))) ([], []))).fanout
    ((appP ((projectFirst stepsBits NB).comp (projectSecond _ _)) (constant _ stepsBits [Step.compL, Step.tens_r])).fanout
      ((projectSecond stepsBits NB).comp (projectSecond _ _))))

set_option maxHeartbeats 1600000 in
/-- **Where the data programs are right and the states fit the cap, the program computes the lookup of the rows of
the root.** -/
theorem bandTlP_run (x : I) (p : List Step) (i : ℕ) (C e : ℕ) (hinv : RunInv K (recP.run x))
    (hshape : ExprsTgtShape (recP.run x).exprs)
    (hcupW : ∀ (i p : ℕ), ((recP.run x).exprs[i]? = some (ENode.cup p) ∨
      ∃ a n, (recP.run x).exprs[i]? = some (ENode.placeCup p a n)) → p < (recP.run x).program.length)
    (hB : Backward (recP.run x).program) (hwt : (recP.run x).WellTyped K) (hlin : (recP.run x).ExprsLinear)
    (hdata : ∀ j, j < (recP.run x).exprs.length → keyMark (recP.run x) j = true →
      BandData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP
        startsP j x ((recP.run x).exprs.getD j (.cup 0)))
    (hroot : (recP.run x).rootNode < (recP.run x).exprs.length)
    (hw : WrapNodeAt Cat K (recP.run x) (recP.run x).rootNode 0)
    (hbound : ∀ k ≤ (recP.run x).exprs.length,
      (listBitEncoding kkB).size (bandState recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP
        x (keyMark (recP.run x)) k) ≤
        C * ((prodBitEncoding (listBitEncoding kkB) (listBitEncoding (kelemB eI))).size
          ([], (keyElems (recP.run x) (keyMark (recP.run x))).map fun y => (y, x)) + 1) ^ e) :
    (bandTlP recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP C e).run (x, (p, i)) =
      bandLookK ((Record.bandRows Cat K (recP.run x) leg cands (recP.run x).rootNode 0).1.map (cupEncR 0))
        (p ++ [Step.compL, Step.tens_r]) i := by
  simp only [bandTlP, Program.comp_run, Program.fanout_run, getDP_run, projectFirst_run, projectSecond_run, rRoot_run,
    keyElemsP_run, appP_run, constant_run]
  rw [bandFoldP_run recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP x _ C e hbound,
    bandState_get recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP x _ _ le_rfl _ hroot,
    bandState_used Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP startsP x hinv hshape hcupW hB hwt hlin hdata _ hroot (keyMark_root _) ⟨0, hw⟩, bandLookP_run]
  rfl

/-! ## The letters before the blocks of a placed cup -/

variable (CP : Cat.Programs) (lens G : Program I (List ℕ) eI LNB)

/-- **The letters before the blocks of the cup placed at the node `i`**, as a program on `(x, i)`. -/
def bandStartsP : Program (I × ℕ) (List ℕ) (prodBitEncoding eI NB) LNB :=
  let E := getDP (projectSecond eI NB) (exprsP (recP.comp (projectFirst eI NB))) (.cup 0)
  let p := getDP (natProgram 0) ((projectFirst LNB _).comp ((projectSecond NB _).comp (enodeFieldsP E))) 0
  let blocks := sCupBlocksP CP (programP (recP.comp (projectFirst eI NB))) (lens.comp (projectFirst eI NB)) p
    (G.comp (projectFirst eI NB))
  let lensL := mapWithProgram blocks (sWLenP (inProgram (lens.comp (projectFirst eI NB))) (entProgram swBits))
  mapWithProgram ((idxsProgram NB).comp lensL) (naturalListSum.comp (takeP (entProgram NB) (inProgram lensL)))

theorem bandStartsP_run (x : I) (hl : lens.run x = wordLens (Cat.plusProgram (recP.run x).program))
    (hg : G.run x = Record.gapPlan Cat K (recP.run x)) {i p a n : ℕ}
    (hE : (recP.run x).exprs[i]? = some (.placeCup p a n)) :
    (bandStartsP Cat recP CP lens G).run (x, i) = Record.placeStarts Cat K (recP.run x) p := by
  have hge : (recP.run x).exprs.getD i (.cup 0) = .placeCup p a n := by
    rw [List.getD_eq_getElem?_getD, hE, Option.getD_some]
  have hbl := sCupBlocksP_spell CP (programP (recP.comp (projectFirst eI NB))) (lens.comp (projectFirst eI NB))
    (getDP (natProgram 0) ((projectFirst LNB _).comp ((projectSecond NB _).comp (enodeFieldsP
      (getDP (projectSecond eI NB) (exprsP (recP.comp (projectFirst eI NB))) (.cup 0))))) 0)
    (G.comp (projectFirst eI NB)) (x, i) (by simpa using hl)
  simp only [getDP_run, Program.comp_run, projectFirst_run, projectSecond_run, enodeFieldsP_run, exprsP_run,
    programP_run, natProgram_run, hge, ENode.fields, List.getD_cons_zero, hg] at hbl
  simp only [bandStartsP, mapWithProgram_run, Program.comp_run, idxsProgram_run, naturalListSum_run, takeP_run,
    entProgram_run, inProgram_run]
  have hlen : ∀ w : List SItem, (sWLenP (inProgram (lens.comp (projectFirst eI NB))) (entProgram swBits)).run
      (w, (x, i)) = (spellW Cat (recP.run x).program w).length := by
    intro w
    rw [sWLenP_run (Cat := Cat) (recP.run x).program _ _ _ (by simpa using hl)]
    rfl
  simp only [hlen]
  have e : ∀ B : List (List SItem), B.map (spellW Cat (recP.run x).program) =
      cupBlocks Cat (recP.run x).program p (Record.gapPlan Cat K (recP.run x)) →
      B.map (fun a => (spellW Cat (recP.run x).program a).length) =
        (cupBlocks Cat (recP.run x).program p (Record.gapPlan Cat K (recP.run x))).map List.length :=
    fun B hB => by rw [← hB, List.map_map]; rfl
  rw [e _ hbl]
  simp [Record.placeStarts, List.map_take]

end SymPlGH.Paper.Section14Composite
