module

public import SymPlGH.Paper.Section14PlusDiscFamilySeamProg
public import SymPlGH.Paper.Section14PlusDiscFamilyRoot

/-!
# The tokens of the disc of the root with the seams, as a program (Lemma 14.36)

The program of a node `.rotMap tR tL j k` with the seams (`rotMapStepPS`) reads the tokens of the disc of the map of the
form, the symbolic data of the disc with the seams (`rotDataSP`), and prints the tokens of the disc and of its
construction (`rotMapStepPS_spec`). With it in the place of the program of the maps of rotated forms, the program of every
node (`discStepPS`) prints the tokens of the symbolic parts of the step with the seams (`sNodePartsS`) at the good
nodes, its measures are bounded by the common own part, and the capped fold over the marked nodes prints the tokens of
the symbolic disc of the root with the seams (`discRootPS_exists`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run WInfo wIsB windowsOf
  windowsProgram windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens wordLensProgram wordLensProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {P : PlusData} {Cat : PlusCatalogue P}

/-! ## The program of the map of a rotated form with the seams -/

section Step

variable (CP : Cat.Programs) (cands : Bool → List Letter) {K : RecordKit} (isWire : Program Letter Bool PB BB)
  (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)

/-- The symbolic data of the disc with the seams. -/
def rotDataSInP : Program (SIn P) (Option (Option (SRotSide P) × Option (SRotSide P) × List (SSeam P) × List Item ×
    List Item)) (sinBits P) (optionBitEncoding (RotDataSB P)) :=
  rotDataSP CP cands legP legOf hleg sxWs sxR sxI (rotDataInP CP isWire legP legOf hleg)

/-- The symbolic data of the disc with the seams, or none. -/
abbrev dataOrSS : Program (SIn P) (Option (SRotSide P) × Option (SRotSide P) × List (SSeam P) × List Item × List Item)
    (sinBits P) (RotDataSB P) :=
  (optionGetD (RotDataSB P) (none, none, [], [], [])).comp (rotDataSInP CP cands isWire legP legOf hleg)

/-- The tokens of the disc of the map of a rotated form with the seams. -/
def rotToksPS : Program (SIn P) (List (DTok P)) (sinBits P) (dtoksBits P) :=
  let d := dataOrSS CP cands isWire legP legOf hleg
  (projectFirst (dtoksBits P) NB).comp (rotDiscTSP CP sxWs sxPLens
    ((projectFirst _ _).comp d)
    ((projectFirst _ _).comp ((projectSecond _ _).comp d))
    ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp d)))
    (dJTdP (P := P))
    ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp d))))
    ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp d)))))

/-- **The program of the map of a rotated form with the seams.** -/
def rotMapStepPS : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P) :=
  ifProgram (andP ((optionIsSome _).comp (rotDataSInP CP cands isWire legP legOf hleg))
      ((optionIsSome _).comp (dJToksP (P := P))))
    (((optionSome _).comp (rotToksPS CP cands isWire legP legOf hleg)).fanout
      (((optionSome _).comp (bodyOneP (rotToksPS CP cands isWire legP legOf hleg))).fanout (constant _ _ none)))
    (constant _ (tokPartsBits P) (none, none, none))

open Classical in
/-- **The program of the map of a rotated form with the seams meets the specification of the program of a node.** -/
theorem rotMapStepPS_spec (hW : ∀ a, isWire.run a = decide (∃ w, a = K.wire w)) (c : SDiscCtx)
    (sl : List (SNodeParts P)) (i tR tL j k : ℕ) (hc : c.Sound Cat) :
    (rotMapStepPS CP cands isWire legP legOf hleg).run
        (((i, .rotMap tR tL j k), sl.map (SNodeParts.toks Cat c.1.program)), c) =
      (sRotMapPartsS Cat K c.1.program (legOf c.1) cands c.legs c.2.2.1 (fun j => sl.getD j sNone) i tR tL j k).toks
        Cat c.1.program := by
  set x : SIn P := (((i, .rotMap tR tL j k), sl.map (SNodeParts.toks Cat c.1.program)), c) with hx
  have hws : sxWs.run x = c.1.program := rfl
  have hdata : (rotDataInP CP isWire legP legOf hleg).run x =
      rotMapData Cat c.1.program (legOf c.1) K c.legs tR tL j k i := by
    rw [rotDataInP, rotDataP_run CP isWire legP legOf hleg _ _ _ _ _ _ _ _ _ _ hW x
      (by simp [hx, windowsProgram_run]) (by simp [hx, wordLensProgram_run])]
    exact rotMapDataE_eq (legOf c.1) CP K c.legs tR tL j k i
  have hdataS : (rotDataSInP CP cands isWire legP legOf hleg).run x =
      rotMapDataS Cat c.1.program (legOf c.1) cands K c.legs i tR tL j k := by
    rw [rotDataSInP, rotDataSP_run CP cands legP legOf hleg sxWs sxR sxI _ K c.legs tR tL j k x hdata,
      rotMapDataS_eq]
    rfl
  have hdJ : (dJToksP (P := P)).run x = ((sl.getD j sNone).disc).map (Disc.stoks Cat c.1.program) := by
    simp only [dJToksP, Program.comp_run, getDP_run, numP_run, hx, ENode.fields, List.getD_cons_succ,
      List.getD_cons_zero, projectFirst_run, projectSecond_run]
    rw [getD_map_toks]; rfl
  have hpl : sxPLens.run x = wordLens (Cat.plusProgram (sxWs.run x)) := hc
  unfold sRotMapPartsS
  rw [sRotMapDiscS_eq]
  rcases hd : (sl.getD j sNone).disc with _ | Δ
  · have hn : (dJToksP (P := P)).run x = none := by rw [hdJ, hd]; rfl
    simp [rotMapStepPS, ifProgram_run, hn, constant_run, SNodeParts.toks, sNone]
  · rcases hr : rotMapDataS Cat c.1.program (legOf c.1) cands K c.legs i tR tL j k with _ | d
    · simp [rotMapStepPS, ifProgram_run, hdataS, hr, constant_run, SNodeParts.toks, sNone]
    · have hs : (dJToksP (P := P)).run x = some (Disc.stoks Cat c.1.program Δ) := by rw [hdJ, hd]; rfl
      have htd : (dJTdP (P := P)).run x = tdOf Cat c.1.program Δ := by
        simp only [dJTdP, Program.fanout_run, Program.comp_run, hs, optionGetD_run, getDP_run, natProgram_run,
          projectSecond_run, tdOf]
        rw [← stoks_front c.1.program Δ]; rfl
      have htok : (rotToksPS CP cands isWire legP legOf hleg).run x =
          Disc.stoks Cat c.1.program (sRotDiscS Cat c.1.program d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 Δ) := by
        have e := congrArg Prod.fst (tdOf_sRotDiscS (Cat := Cat) (ws := c.1.program) d.1 d.2.1 d.2.2.1 d.2.2.2.1
          d.2.2.2.2 Δ)
        simp only [tdOf] at e
        rw [e]
        simp only [rotToksPS, Program.comp_run]
        rw [rotDiscTSP_run CP sxWs sxPLens _ _ _ _ _ _ x hpl]
        simp only [Program.comp_run, optionGetD_run, hdataS, hr, projectFirst_run, projectSecond_run, htd, hws]
        rfl
      simp only [rotMapStepPS, ifProgram_run, andP_run, Program.comp_run, optionIsSome_run, hdataS, hr, hs,
        Option.isSome_some, Bool.and_self, ite_true, Program.fanout_run, optionSome_run, constant_run, htok,
        Option.bind_some, Option.map_some, SNodeParts.toks, Option.map_none]
      rw [bodyOneP_run c.1.program (rotToksPS CP cands isWire legP legOf hleg) x _ htok]

end Step

/-! ## The step with the seams reads the nodes it refers to -/

variable (Cat) (K : RecordKit) (cands : Bool → List Letter)

/-- The symbolic step with the seams, as a step. -/
abbrev sStepS : SStep P := fun ws leg legs G => sNodePartsS Cat K ws leg cands legs G

theorem sNodePartsS_refs (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (senv senv' : ℕ → SNodeParts P) (i : ℕ) (e : ENode)
    (h : ∀ j ∈ e.refs, senv j = senv' j) :
    sNodePartsS Cat K ws leg cands legs G senv i e = sNodePartsS Cat K ws leg cands legs G senv' i e := by
  by_cases he : ∃ tR tL j k, e = .rotMap tR tL j k
  · obtain ⟨tR, tL, j, k, rfl⟩ := he
    have hj : senv j = senv' j := h j (by simp [ENode.refs])
    simp only [sNodePartsS, sRotMapPartsS, hj]
  · push Not at he
    rw [sNodePartsS_of_ne Cat K ws leg cands legs G senv i e he, sNodePartsS_of_ne Cat K ws leg cands legs G senv' i e he]
    exact sNodeParts_refs Cat K ws leg legs G senv senv' i e h

/-! ## The marked fold with the seams -/

/-- One step of the unmarked fold. -/
def unmarkedStepS (step : (ℕ → SNodeParts P) → ℕ → ENode → SNodeParts P)
    (acc : List (SNodeParts P)) (x : Bool × ℕ × ENode) : SNodeParts P :=
  step (fun j => acc.getD j sNone) acc.length x.2.2

theorem unmarkedStepS_run (step : (ℕ → SNodeParts P) → ℕ → ENode → SNodeParts P) :
    ∀ (es : List ENode) (acc : List (SNodeParts P)),
      snocFold (unmarkedStepS step) acc (es.map fun e => (false, 0, e)) = sPartsFrom step acc.length acc es
  | [], _ => rfl
  | e :: es, acc => by
    rw [List.map_cons, snocFold_cons, unmarkedStepS_run step es, List.length_append, sPartsFrom]
    rfl

variable (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

theorem sFoldM_markedS (c : SDiscCtx) (hinv : RunInv K c.1) (j : ℕ)
    (hj : j ∈ marks c.1.nodeRefs c.1.exprs.length c.1.rootNode) :
    (sFoldM legOf (sStepS Cat K cands) c (discMarkedRows c.1)).getD j sNone =
      (sPartsFrom (sNodePartsS Cat K c.1.program (legOf c.1) cands c.legs c.2.2.1) 0 [] c.1.exprs).getD j sNone := by
  let step := sNodePartsS Cat K c.1.program (legOf c.1) cands c.legs c.2.2.1
  have he := unmarkedStepS_run step c.1.exprs []
  rw [List.length_nil] at he
  change _ = (sPartsFrom step 0 [] c.1.exprs).getD j sNone
  rw [← he]
  unfold sFoldM
  by_cases hlt : j < c.1.exprs.length
  · let M (k : ℕ) := k < c.1.exprs.length ∧ k ∈ marks c.1.nodeRefs c.1.exprs.length c.1.rootNode
    have hb := discRefs_backward hinv
    have hD : ∀ k, M k → ∀ a ∈ c.1.nodeRefs k, a < k ∧ M a := by
      intro k hk a ha
      exact ⟨hb k a ha, (hb k a ha).trans hk.1,
        marks_closed c.1.nodeRefs hb _ [c.1.rootNode] k hk.1 hk.2 ha⟩
    refine snocFold_agree _ _ M c.1.nodeRefs sNone hD _ _ [] [] (by simp [discMarkedRows_length])
      rfl (by intros; rfl) ?_ j (by simpa [discMarkedRows_length]) ⟨hlt, hj⟩
    intro k hk hk' hm a a' ha ha' hget
    simp only [List.length_nil, Nat.zero_add] at hm ha ha' hget
    have hk0 := hm.1
    have hmk := hm.2
    simp only [discMarkedRows, List.getElem_map, List.getElem_range, hmk, decide_true,
      ite_true, unmarkedStepS, ha', List.getD_eq_getElem _ _ hk0, step]
    apply sNodePartsS_refs
    intro u hu
    apply hget u
    simpa only [Record.nodeRefs, List.getD_eq_getElem _ _ hk0] using hu
  · rw [List.getD_eq_default _ _ (by simp [length_snocFold, discMarkedRows_length, Nat.le_of_not_gt hlt]),
        List.getD_eq_default _ _ (by simp [length_snocFold, Nat.le_of_not_gt hlt])]

variable (stepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P)) (Good : SDiscCtx → ℕ → ENode → Prop)
  (expansion : Program Record WordProgram recordData programBits)

/-- Agreement with the full symbolic table with the seams at every marked address. -/
def discTableCorrectS (tp : Program SDiscCtx (List (TokParts P)) sctxBits (LTB P)) : Prop :=
  ∀ c : SDiscCtx, RunInv K c.1 →
    (c.1.below (c.1.exprs.length + 1) c.1.rootNode).Nodup → c.Sound Cat →
    (∀ i e, c.1.exprs[i]? = some e → Good c i e) →
    ∀ j ∈ marks c.1.nodeRefs c.1.exprs.length c.1.rootNode,
      (tp.run c).getD j tokNone =
        ((sPartsFrom (sNodePartsS Cat K c.1.program (legOf c.1) cands c.legs c.2.2.1)
          0 [] c.1.exprs).getD j sNone).toks Cat c.1.program

theorem discMarkedTableP_existsS
    (hstep : ∀ e, StepProgSpecOn Cat legOf (sStepS Cat K cands) Good stepP e)
    (hW : ∀ r, expansion.run r = Cat.plusProgram r.program)
    (hcount : ∀ e, StepCountSpec Cat legOf (sStepS Cat K cands) (discOwn Cat legOf (sStepS Cat K cands)) e) :
    ∃ C d, discTableCorrectS Cat K cands legOf Good (discMarkedTableP stepP C d) := by
  obtain ⟨C, d, h⟩ := discFoldP_exists_cap_on Cat legOf (sStepS Cat K cands) stepP Good expansion hstep hW hcount
  refine ⟨C, d, ?_⟩
  intro c hinv hn hc hg j hj
  have he := discMarkedRows_lookup c.1
  have hrun := h c hc (discMarkedRows c.1) (discMarkedRows_nodup hinv hn) he
    (fun x hx hm => hg _ _ (he x hx hm))
  rw [discMarkedTableP, Program.comp_run, discMarkedRowsP_run, hrun, ← sFoldM_markedS Cat K cands legOf c hinv j hj]
  exact List.getD_map _ sNone (SNodeParts.toks Cat c.1.program)

theorem discMarkedRootP_runS {tp : Program SDiscCtx (List (TokParts P)) sctxBits (LTB P)}
    (ht : discTableCorrectS Cat K cands legOf Good tp) (c : SDiscCtx) (hinv : RunInv K c.1)
    (hn : (c.1.below (c.1.exprs.length + 1) c.1.rootNode).Nodup) (hc : c.Sound Cat)
    (hg : ∀ i e, c.1.exprs[i]? = some e → Good c i e) :
    (discMarkedRootP tp).run c =
      (sDiscAt (sNodePartsS Cat K c.1.program (legOf c.1) cands c.legs c.2.2.1) c.1 c.1.rootNode).map
        (Disc.stoks Cat c.1.program) := by
  simp only [discMarkedRootP, Program.comp_run, projectFirst_run, getDP_run, rRoot_run]
  rw [ht c hinv hn hc hg _ (root_mem_marks _ _ _)]
  rfl

/-! ## The program of every node with the seams -/

section Root

variable {Cat} {K}
variable (CP : Cat.Programs) (KP : K.PlusPrograms)
  (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)
  (isWire : Program Letter Bool PB BB)
  (tree : Program (SIn P) (Option (TD P × ℕ)) (sinBits P) (detEvalB P)) (b : ℕ)

/-- **The program of the nodes of each kind with the seams**, by its tag. -/
def discBranchS : ℕ → Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P)
  | 15 => rotMapStepPS CP cands isWire legP legOf hleg
  | n => discBranch CP KP expansion legP legOf hleg isWire tree b n

/-- **The program of every node with the seams.** -/
def discStepPS : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P) :=
  dispatchP (discBranchS cands legOf expansion CP KP legP hleg isWire tree b)

theorem fields_ne_rotMap {e : ENode} (he : ∀ tR tL j k, e ≠ .rotMap tR tL j k) : (ENode.fields e).1 ≠ 15 := by
  cases e with
  | rotMap tR tL j k => exact absurd rfl (he tR tL j k)
  | _ => simp [ENode.fields]

theorem discBranchS_ne {n : ℕ} (hn : n ≠ 15) :
    discBranchS cands legOf expansion CP KP legP hleg isWire tree b n =
      discBranch CP KP expansion legP legOf hleg isWire tree b n := by
  unfold discBranchS
  split
  · exact absurd rfl hn
  · rfl

open Classical in
/-- **The program of every node with the seams prints the tokens of its symbolic parts** at the good nodes. -/
theorem discStepPS_spec (hW : ∀ r, expansion.run r = Cat.plusProgram r.program)
    (hwire : ∀ a, isWire.run a = decide (∃ w, a = K.wire w))
    (htree : ∀ (i : ℕ) (t : RTree) (w : ℕ) (ts : List (TokParts P)) (c : SDiscCtx) (m : Letter),
      c.Sound Cat → Backward c.1.program → (K.detached t c.1.program w).src = [m] →
      tree.run (((i, .detached t w), ts), c) =
        (sDetTree Cat c.1.program (legOf c.1) i (Cat.side m) t 2 c.2.2.1).map
          fun v => (tdOf Cat c.1.program v.1, v.2)) :
    ∀ e, StepProgSpecOn Cat legOf (sStepS Cat K cands) (discGood b)
      (discStepPS cands legOf expansion CP KP legP hleg isWire tree b) e := by
  intro e c sl i hc hg
  unfold discStepPS
  rw [dispatchP_run]
  by_cases he : ∃ tR tL j k, e = .rotMap tR tL j k
  · obtain ⟨tR, tL, j, k, rfl⟩ := he
    exact rotMapStepPS_spec CP cands isWire legP legOf hleg hwire c sl i tR tL j k hc
  · push Not at he
    rw [discBranchS_ne cands legOf expansion CP KP legP hleg isWire tree b (fields_ne_rotMap he)]
    have h0 := discStepP_spec CP KP expansion legP legOf hleg isWire tree b hW hwire htree e c sl i hc hg
    rw [discStepP, dispatchP_run] at h0
    rw [h0]
    simp only [sStepS, sNodePartsS_of_ne Cat K _ _ cands _ _ _ _ e he]

/-- **The measures of the parts of every node with the seams are bounded by the common own part.** -/
theorem discStepPS_count :
    ∀ e, StepCountSpec Cat legOf (sStepS Cat K cands) (discOwn Cat legOf (sStepS Cat K cands)) e := by
  intro e
  by_cases he : ∃ tR tL j k, e = .rotMap tR tL j k
  · obtain ⟨tR, tL, j, k, rfl⟩ := he
    exact (rotMapS_countSpec Cat cands K legOf (sStepS Cat K cands) (fun _ _ _ _ _ _ _ _ _ _ => rfl)
      tR tL j k).discOwn_of_base
  · push Not at he
    intro c senv i hc
    have h0 := discStepP_count (Cat := Cat) (K := K) legOf e c senv i hc
    simp only [discOwn, ownD, sStepS, sNodePartsS_of_ne Cat K _ _ cands _ _ _ _ e he] at h0 ⊢
    exact h0

open Classical in
include CP KP legP hleg in
/-- **The tokens of the symbolic disc of the root with the seams, as a program**: at every sound context of a record of
the run whose nodes below the root are distinct and whose fixed nodes are good. -/
theorem discRootPS_exists (hW : ∀ r, expansion.run r = Cat.plusProgram r.program)
    (hwire : ∀ a, isWire.run a = decide (∃ w, a = K.wire w))
    (htree : ∀ (i : ℕ) (t : RTree) (w : ℕ) (ts : List (TokParts P)) (c : SDiscCtx) (m : Letter),
      c.Sound Cat → Backward c.1.program → (K.detached t c.1.program w).src = [m] →
      tree.run (((i, .detached t w), ts), c) =
        (sDetTree Cat c.1.program (legOf c.1) i (Cat.side m) t 2 c.2.2.1).map
          fun v => (tdOf Cat c.1.program v.1, v.2)) :
    ∃ rootP : Program SDiscCtx (Option (List (DTok P))) sctxBits (optionBitEncoding (dtoksBits P)),
      ∀ c : SDiscCtx, RunInv K c.1 → (c.1.below (c.1.exprs.length + 1) c.1.rootNode).Nodup → c.Sound Cat →
        (∀ i e, c.1.exprs[i]? = some e → goodFixed b c i e) →
        rootP.run c = (sDiscAt (sNodePartsS Cat K c.1.program (legOf c.1) cands c.legs c.2.2.1) c.1 c.1.rootNode).map
          (Disc.stoks Cat c.1.program) := by
  obtain ⟨C, d, ht⟩ := discMarkedTableP_existsS Cat K cands legOf
    (discStepPS cands legOf expansion CP KP legP hleg isWire tree b) (discGood b) expansion
    (discStepPS_spec cands legOf expansion CP KP legP hleg isWire tree b hW hwire htree) hW
    (discStepPS_count cands legOf)
  exact ⟨discMarkedRootP _, fun c hinv hn hc hg =>
    discMarkedRootP_runS Cat K cands legOf (discGood b) ht c hinv hn hc (fun i e he => ⟨hg i e he, hinv.backward⟩)⟩

end Root

end SymPlGH.Paper.Section14Record
