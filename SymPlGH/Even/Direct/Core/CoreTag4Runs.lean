module

public import SymPlGH.Even.Direct.Core.CoreTag4Prog

/-!
# The stages of the program of tag 4 compute the stages of the move

Lemmas 14.11 and 14.23. On a state with a ledger, a table and the
darts of the white petal `d` (`t4Ctx`), the stages of the program of tag 4 are the stages of the move at the drawing
data of the table: the other hub legs and the clearing chain, the renaming of the contraction and the host interval,
the renaming of the passed old ribbons, the merged drawing, the swept front, the pass, the leg and the chain of the
loop, the bundled drawing, the interior and its internal ribbons, the other legs, the host ribbon after the loop
passage, the events of a petal that is not bare, and whether the petal is bare.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Record.Direct.LiveMap
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run MSB optCase optCase_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run consP consP_run addP addP_run
  subP subP_run getDP getDP_run notP notP_run)
open SymPlGH.Record.Direct.ReplayTable (tag4Leaves tag4Chain tag4LoopLeg tag4LoopLinks tag4Rename tag4Olds
  tag4OtherLegs tag4LoopIn)

section Runs

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (d : ℕ) (s : MacroState)
  (led : ScalarLedger G k) (t : DataTab)

/-- The dart `a` of the context of tag 4 is the pair of `d`. -/
@[simp] theorem t4Ctx_a : (dcI (t1D (G := G) (k := k))).run ((s, led), (t, t4Ctx M d)) = M.pair d := rfl
/-- The dart `v` of the context of tag 4 is the rotation of `d`. -/
@[simp] theorem t4Ctx_v : (dcI (t1E (G := G) (k := k))).run ((s, led), (t, t4Ctx M d)) = M.rot d := rfl
/-- The dart `b` of the context of tag 4 is the face of the rotation of `d`. -/
@[simp] theorem t4Ctx_b : (dcI (t1Bx (G := G) (k := k))).run ((s, led), (t, t4Ctx M d)) = M.face (M.rot d) := rfl
/-- The shore of `a` in the context of tag 4 is the shore of the pair of `d`. -/
@[simp] theorem t4Ctx_sa : (dcS (t1D (G := G) (k := k))).run ((s, led), (t, t4Ctx M d)) = M.shore (M.pair d) := rfl
/-- The name of `a` in the context of tag 4 is the name of the pair of `d`. -/
@[simp] theorem t4Ctx_na : (dcN (t1D (G := G) (k := k))).run ((s, led), (t, t4Ctx M d)) = M.name (M.pair d) := rfl
/-- The name of `v` in the context of tag 4 is the name of the rotation of `d`. -/
@[simp] theorem t4Ctx_nv : (dcN (t1E (G := G) (k := k))).run ((s, led), (t, t4Ctx M d)) = M.name (M.rot d) := rfl
/-- The name of `b` in the context of tag 4 is the name of the face of the rotation of `d`. -/
@[simp] theorem t4Ctx_nb : (dcN (t1Bx (G := G) (k := k))).run ((s, led), (t, t4Ctx M d)) =
    M.name (M.face (M.rot d)) := rfl
/-- The vertex of `b` in the context of tag 4 is the vertex of the face of the rotation of `d`. -/
@[simp] theorem t4Ctx_vb : (dcV (t1Bx (G := G) (k := k))).run ((s, led), (t, t4Ctx M d)) =
    M.vertex (M.face (M.rot d)) := rfl

/-- Running the program returns the legs at the vertex of `b` rotated to the root, without the root. -/
theorem t4ObProgram_run : (t4ObProgram (G := G) (k := k)).run ((s, led), (t, t4Ctx M d)) =
    (rotateAt (tabRoot t (M.face (M.rot d))) (tabLegs t (M.vertex (M.face (M.rot d))))).tail := by
  simp only [t4ObProgram, dropP_run, natProgram_run, rotateAtProgram_run, t1Root_run, t1Legs_run, t4Ctx_b, t4Ctx_vb, List.drop_one]

/-- Running the program `t4TbProgram` on `((s, led), (t, t4Ctx M d))` returns `tag4Chain M (tabLegs t)
(tabRoot t) d s.freshBase`. -/
theorem t4TbProgram_run : (t4TbProgram (G := G) (k := k)).run ((s, led), (t, t4Ctx M d)) =
    tag4Chain M (tabLegs t) (tabRoot t) d s.freshBase := by
  simp only [t4TbProgram, clearChainProgram_run, t1B_run, natProgram_run, t4ObProgram_run, tag4Chain]

/-- Running the program `t4RhoP` on `(e, ((s, led), (t, t4Ctx M d)))` returns the value of
`mergeRename` given in the statement. -/
theorem t4RhoP_run (e : ℕ) : (t4RhoP (G := G) (k := k)).run (e, ((s, led), (t, t4Ctx M d))) =
    mergeRename (stemPairs (tabHostIn t (M.rot d)) (hostName (M.name (M.rot d))) (tabStem t (M.rot d))) e := by
  simp only [t4RhoP, t4PairsProgram, Program.comp_run, Program.fanout_run, entProgram_run, inProgram_run, mergeRenameProgram_run,
    stemPairsProgram_run, t1HostIn_run, t1Stem_run, hostNameProgram_run, t4Ctx_v, t4Ctx_nv]

/-- Running the program `t4FsProgram` on `((s, led), (t, t4Ctx M d))` returns `tag4Leaves M (tabHostIn t)
(tabStem t) (tabFringe t) d`. -/
theorem t4FsProgram_run : (t4FsProgram (G := G) (k := k)).run ((s, led), (t, t4Ctx M d)) =
    tag4Leaves M (tabHostIn t) (tabStem t) (tabFringe t) d := by
  simp only [t4FsProgram, appP_run, mapWithProgram_run, renameAllProgram_run, liftRenP_run, entProgram_run, t4RhoP_run, t1Fringe_run,
    t4Ctx_a, t4Ctx_v, tag4Leaves]

/-- Running the program `t4SigmaP` on `(e, ((s, led), (t, t4Ctx M d)))` returns `tag4Rename M
(tabFringe t) d s.freshBase e`. -/
theorem t4SigmaP_run (e : ℕ) : (t4SigmaP (G := G) (k := k)).run (e, ((s, led), (t, t4Ctx M d))) =
    tag4Rename M (tabFringe t) d s.freshBase e := by
  simp only [t4SigmaP, sweepNameProgram_run, inProgram_run, natProgram_run, addP_run, oldIndexProgram_run, entProgram_run, pathOldProgram_run, appP_run,
    t1Fringe_run, t1B_run, t4Ctx_a, t4Ctx_v, tag4Rename, tag4Olds]

/-- Running the program `t4M₂P (ofTable T)` on `((s, led), (t, t4Ctx M d))` returns `T.tag4Merged M
(tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) d s.1`. -/
theorem t4M₂P_run : (t4M₂P (G := G) (k := k) (ofTable T)).run ((s, led), (t, t4Ctx M d)) =
    T.tag4Merged M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) d s.1 := by
  simp only [t4M₂P, mergeStemProgram_run, permCopyPC_run, Program.comp_run, extendEmptyProgram_run, t1M_run, t1Legs_run,
    consP_run, t1Root_run, t4ObProgram_run, notP_run, t1HostIn_run, hostNameProgram_run, t1Stem_run, t4Ctx_sa, t4Ctx_v, t4Ctx_b,
    t4Ctx_nv, t4Ctx_vb, ReplayTable.tag4Merged]

/-- Running the program `t4BxProgram` on `((s, led), (t, t4Ctx M d))` returns the value of `mergeRename`
given in the statement. -/
theorem t4BxProgram_run : (t4BxProgram (G := G) (k := k)).run ((s, led), (t, t4Ctx M d)) =
    mergeRename (stemPairs (tabHostIn t (M.rot d)) (hostName (M.name (M.rot d))) (tabStem t (M.rot d)))
      (tabHostIn t (M.face (M.rot d))) := by
  simp only [t4BxProgram, renAtProgram_run, t4RhoP_run, t1HostIn_run, t4Ctx_b]

/-- Running the program `t4MFP (ofTable T)` on `((s, led), (t, t4Ctx M d))` returns the value of
`T.tag4WriteSwept` given in the statement. -/
theorem t4MFP_run : (t4MFP (G := G) (k := k) (ofTable T)).run ((s, led), (t, t4Ctx M d)) =
    T.tag4WriteSwept M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1 := by
  simp only [t4MFP, petalConnectProgram_run, t4M₂P_run, t4FsProgram_run, t4BxProgram_run, t4ObProgram_run, t4TbProgram_run, t4SigmaP_run,
    chainOutProgram_run, t1Sw_run, t1E₀_run, t1Root_run, t1Stem_run, t1HostIn_run, hostNameProgram_run, t4Ctx_a, t4Ctx_sa,
    t4Ctx_na, t4Ctx_b, t4Ctx_nb]
  unfold ReplayTable.tag4WriteSwept ReplayTable.tag4WriteFront ReplayTable.petalFront ReplayTable.tag4Merged
    tag4Leaves tag4Chain
  rfl

/-- Running the program `t4PassedProgram (ofTable T)` on `((s, led), (t, t4Ctx M d))` returns the value of
`T.tag4Passed` given in the statement. -/
theorem t4PassedProgram_run : (t4PassedProgram (G := G) (k := k) (ofTable T)).run ((s, led), (t, t4Ctx M d)) =
    T.tag4Passed M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1 := by
  simp only [t4PassedProgram, passOptRP_run, passInPC_run, t4M₂P_run, t4FsProgram_run, t4BxProgram_run, t4SigmaP_run, linkEndProgram_run,
    t1Sw_run, t1E₀_run, t1Root_run, t1Stem_run, t1HostIn_run, hostNameProgram_run, t4Ctx_a, t4Ctx_sa, t4Ctx_na]
  rfl

/-- Running the program `t4LLP` on `((s, led), (t, t4Ctx M d))` returns `tag4LoopLeg M (tabLegs t)
(tabRoot t) (tabStem t) d s.freshBase`. -/
theorem t4LLP_run : (t4LLP (G := G) (k := k)).run ((s, led), (t, t4Ctx M d)) =
    tag4LoopLeg M (tabLegs t) (tabRoot t) (tabStem t) d s.freshBase := by
  simp only [t4LLP, petalLoopLegProgram_run, t1Root_run, t1Stem_run, t4TbProgram_run, t4Ctx_a, t4Ctx_b, tag4LoopLeg]

/-- Running the program `t4LinksProgram` on `((s, led), (t, t4Ctx M d))` returns the value of
`tag4LoopLinks` given in the statement. -/
theorem t4LinksProgram_run : (t4LinksProgram (G := G) (k := k)).run ((s, led), (t, t4Ctx M d)) =
    tag4LoopLinks M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase := by
  simp only [t4LinksProgram, petalLoopLinksProgram_run, t1Root_run, t1Stem_run, t4FsProgram_run, t4TbProgram_run, t1Sw_run, t4Ctx_a, t4Ctx_b,
    tag4LoopLinks]

/-- Running the program `t4MLP (ofTable T)` on `((s, led), (t, t4Ctx M d))` returns the value of
`T.tag4WriteLoop` given in the statement. -/
theorem t4MLP_run : (t4MLP (G := G) (k := k) (ofTable T)).run ((s, led), (t, t4Ctx M d)) =
    T.tag4WriteLoop M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1 := by
  simp only [t4MLP, Program.comp_run, Program.fanout_run, bundleChainStepProgram_run, t4MFP_run, t4LLP_run, t4LinksProgram_run,
    t1Sw_run, t1E₀_run, t4Ctx_sa, ReplayTable.tag4WriteLoop]

/-- Running the program `t4OP (ofTable T) (CompileProg.physList T)` on `((s, led), (t, t4Ctx M d))`
returns the value of `T.tag4Interior` given in the statement. -/
theorem t4OP_run : (t4OP (G := G) (k := k) (ofTable T) (CompileProg.physList T)).run ((s, led), (t, t4Ctx M d)) =
    T.tag4Interior M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1 := by
  simp only [t4OP, bigonInteriorProgram_run, nonPhysProgram_run, nodesP_run, t4MLP_run, t1Sw_run, ReplayTable.tag4Interior]

/-- Running the program `t4IOP (ofTable T) (CompileProg.physList T)` on `((s, led), (t, t4Ctx M d))`
returns the value of `T.tag4IO` given in the statement. -/
theorem t4IOP_run : (t4IOP (G := G) (k := k) (ofTable T) (CompileProg.physList T)).run ((s, led), (t, t4Ctx M d)) =
    T.tag4IO M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1 := by
  simp only [t4IOP, bigonIOP_run, t4OP_run, t1Sw_run, ReplayTable.tag4IO]

/-- Running the fusion input program returns the loop written by the move of tag 4. -/
theorem t4FuseInProgram_run : (t4FuseInProgram (G := G) (k := k) (ofTable T) (CompileProg.physList T)).run
    ((s, led), (t, t4Ctx M d)) =
    (T.tag4WriteLoop M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1,
      T.tag4Interior M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1,
      T.tag4IO M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1,
      [(sweepName s.freshBase 4 1, false)]) := by
  simp only [t4FuseInProgram, loopFuseInProgram_run, t4MLP_run, t4OP_run, t4IOP_run, t1Sw_run]

/-- Running the program `t4OthersProgram` on `((s, led), (t, t4Ctx M d))` returns `tag4OtherLegs M
(tabLegs t) (tabRoot t) (tabStem t) d s.freshBase`. -/
theorem t4OthersProgram_run : (t4OthersProgram (G := G) (k := k)).run ((s, led), (t, t4Ctx M d)) =
    tag4OtherLegs M (tabLegs t) (tabRoot t) (tabStem t) d s.freshBase := by
  simp only [t4OthersProgram, Program.comp_run, dropLastFramedList_run, clearOthersProgram_run, t1Stem_run, t4ObProgram_run, t4TbProgram_run,
    t4Ctx_b, tag4OtherLegs, tag4Chain]

/-- Running the program `t4LoopInProgram` on `((s, led), (t, t4Ctx M d))` returns `tag4LoopIn M (tabHostIn
t) (tabStem t) (tabFringe t) d`. -/
theorem t4LoopInProgram_run : (t4LoopInProgram (G := G) (k := k)).run ((s, led), (t, t4Ctx M d)) =
    tag4LoopIn M (tabHostIn t) (tabStem t) (tabFringe t) d := by
  simp only [t4LoopInProgram, passInProgram_run, t4FsProgram_run, t1HostIn_run, hostNameProgram_run, t4Ctx_a, t4Ctx_na, tag4LoopIn]

/-- Under `h`, running the program `t4EventsProgram (ofTable T)` on `((s, led), (t, t4Ctx M d))` returns
the value of `T.tag4Events` given in the statement. -/
theorem t4EventsProgram_run (h : ¬Tag4Bare M (tabStem t) (tabFringe t) d) :
    (t4EventsProgram (G := G) (k := k) (ofTable T)).run ((s, led), (t, t4Ctx M d)) =
      T.tag4Events M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1 := by
  unfold ReplayTable.tag4Events
  rw [ite_eq_right h]
  by_cases hf : tag4Leaves M (tabHostIn t) (tabStem t) (tabFringe t) d = []
  · simp only [t4EventsProgram, appP_run, ifProgram_run, isNilProgram_run, t4FsProgram_run, hf, decide_true, ↓reduceIte, constant_run,
      clearStepEventsProgram_run, t4PassedProgram_run, t1B_run, natProgram_run, t4ObProgram_run, t1Stem_run, t4Ctx_b, clearEventsProgram_run,
      evCtxProgram_run, evCtx_len, evCtx_tmp, t4MFP_run, t4LinksProgram_run, t1Sw_run, List.nil_append]
  · simp only [t4EventsProgram, appP_run, ifProgram_run, isNilProgram_run, t4FsProgram_run, hf, decide_false, Bool.false_eq_true,
      ↓reduceIte, passEventsProgram_run, evCtxProgram_run, evCtx_len, evCtx_tmp, t4M₂P_run, t4SigmaP_run, clearStepEventsProgram_run,
      t4PassedProgram_run, t1B_run, natProgram_run, t4ObProgram_run, t1Stem_run, t4Ctx_b, clearEventsProgram_run, t4MFP_run, t4LinksProgram_run,
      t1Sw_run, constant_run]

/-- Running the program `t4BareProgram` on `((s, led), (t, t4Ctx M d))` returns `decide (Tag4Bare M
(tabStem t) (tabFringe t) d)`. -/
theorem t4BareProgram_run : (t4BareProgram (G := G) (k := k)).run ((s, led), (t, t4Ctx M d)) =
    decide (Tag4Bare M (tabStem t) (tabFringe t) d) := by
  simp only [t4BareProgram, ifProgram_run, isNilProgram_run, constant_run, t1Fringe_run, t1Stem_run, t4Ctx_a, t4Ctx_v, t4Ctx_b, Tag4Bare]
  by_cases h₁ : tabFringe t (M.pair d) = [] <;> by_cases h₂ : tabFringe t (M.rot d) = [] <;>
    by_cases h₃ : tabStem t (M.pair d) = [] <;> simp [h₁, h₂, h₃]

/-- **The program of the move of a white petal whose hub has degree at least four computes it**: on a state with a
ledger, a table and the darts of the white petal `d`, when the fusion of the interior at the drawing data of the table
takes its disk, with tables and ledgers of the folded extraction, the state after the move with the drawing data of the
table, and a ledger whose value is the value of the ledger of the state times the scale of the move. -/
theorem tag4HP_run (tab : FuseTables) (lt : ScaleLedgers G k) (X : T.FoldedExtraction) (val : ScalarLedger G k →* K)
    (htab : tab.Correct T X) (hlt : lt.Correct X val)
    (hF : T.Tag4Fuses X M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1) :
    ((tag4HP tab lt (ofTable T) (CompileProg.physList T)).run ((s, led), (t, t4Ctx M d))).1 =
        T.tag4State X M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s ∧
      val ((tag4HP tab lt (ofTable T) (CompileProg.physList T)).run ((s, led), (t, t4Ctx M d))).2 =
        val led * T.tag4Scale X M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase
          s.1 := by
  unfold tag4HP
  rw [ifProgram_run, t4BareProgram_run]
  by_cases hb : Tag4Bare M (tabStem t) (tabFringe t) d
  · rw [decide_eq_true hb]
    simp only [↓reduceIte, t4BareStProgram, Program.fanout_run, afterBornProgram_run, t1S_run, t4MFP_run, constant_run, t1Led_run]
    unfold ReplayTable.tag4State
    rw [T.tag4Write_bare X M _ _ _ _ _ d _ _ hb, T.tag4Events_bare M _ _ _ _ _ d _ _ hb,
      T.tag4Born_bare X M _ _ _ _ _ d _ _ hb, T.tag4Scale_bare X M _ _ _ _ _ d _ _ hb, mul_one]
    exact ⟨rfl, rfl⟩
  · rw [decide_eq_false hb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have H := hF hb
    obtain ⟨Z, hn⟩ := H.nodes
    obtain ⟨-, -, hfb, hfa, hsc⟩ := fuseP_run tab lt val htab hlt _ _ _ _ H.wf hn H.kinds H.port_in H.in_names H.oldBased
    have hout : (t4OutProgram tab lt (ofTable T) (CompileProg.physList T)).run ((s, led), (t, t4Ctx M d)) =
        (fuseP tab lt).run (T.tag4WriteLoop M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d
          s.freshBase s.1, T.tag4Interior M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d
          s.freshBase s.1, T.tag4IO M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1,
          [(sweepName s.freshBase 4 1, false)]) := by
      simp only [t4OutProgram, Program.comp_run, t4FuseInProgram_run]
    have hfac : (t4FactorProgram tab lt (ofTable T) (CompileProg.physList T)).run ((s, led), (t, t4Ctx M d)) =
        T.tag4Factor X M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1 := by
      simp only [t4FactorProgram, ifProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, t4Ctx_sa, hout]
      unfold ReplayTable.tag4Factor
      cases M.shore (M.pair d)
      · exact hfa
      · exact hfb
    rw [optCase_run, hfac]
    unfold ReplayTable.tag4State
    cases hω : T.tag4Factor X M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1 with
    | none =>
      rw [T.tag4Write_clear X M _ _ _ _ _ d _ _ hb hω, T.tag4Born_clear X M _ _ _ _ _ d _ _ hb hω,
        T.tag4Scale_clear X M _ _ _ _ _ d _ _ hb hω, mul_one]
      simp only [t4ClearProgram, Program.fanout_run, afterBornProgram_run, t1S_run, t1Led_run, constant_run, petalClearProgram_run,
        t4MLP_run, t4LLP_run, t4LinksProgram_run, linkEndProgram_run, t1Root_run, t1Stem_run, t1Sw_run, t4OthersProgram_run, t4IOP_run,
        t4OP_run, t4EventsProgram_run T M d s led t hb, t4Ctx_sa, t4Ctx_b]
      exact ⟨rfl, trivial⟩
    | some ω =>
      obtain ⟨hgw, hgo, hωv⟩ := gatherL_spec tab lt X val htab hlt _ _ _ _ _ ω (sweepName s.freshBase 6 0) H hω
      rw [T.tag4Write_fold X M _ _ _ _ _ d _ _ hb hω, T.tag4Born_fold X M _ _ _ _ _ d _ _ hb hω,
        T.tag4Scale_fold X M _ _ _ _ _ d _ _ hb hω]
      have hx : (inProgram (eA := NB) (t4FuseInProgram (G := G) (k := k) (ofTable T) (CompileProg.physList T))).run
          (ω, ((s, led), (t, t4Ctx M d))) =
          (T.tag4WriteLoop M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1,
            T.tag4Interior M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1,
            T.tag4IO M (tabHostIn t) (tabLegs t) (tabRoot t) (tabStem t) (tabFringe t) d s.freshBase s.1,
            [(sweepName s.freshBase 4 1, false)]) := by
        rw [inProgram_run, t4FuseInProgram_run]
      simp only [t4FoldProgram, Program.fanout_run, afterBornProgram_run, petalFoldDP_run,
        gatherWriteLP_run tab lt _ _ _ _ _ hx,
        gatherOwnerLP_run tab lt _ (inProgram (eA := NB) (t1Sw (G := G) (k := k) 4 1)) _ _ _ _ hx
          (by simp only [inProgram_run, t1Sw_run]), inProgram_run, entProgram_run,
        lookupDP_run, constant_run, natProgram_run, linkEndProgram_run, t4LLP_run, t4LinksProgram_run, t1Root_run, t1Stem_run,
        t1Sw_run, t4LoopInProgram_run, hostNameProgram_run, t4OthersProgram_run, singleProgram_run, t1S_run, t4EventsProgram_run T M d s led t hb,
        vacLetterProgram_run, ledMulProgram_run, t1Led_run, t4Ctx_sa, t4Ctx_b, t4Ctx_nb, hgw, hgo]
      refine ⟨?_, ?_⟩
      · rw [show (tab.vacDecoder.lookup ω).getD 0 = X.vacDecoder ω from htab.decOf_eq hωv,
          show tab.letterOf ω = X.vacLetter ω from htab.letterOf_eq hωv]
        rfl
      · have hv : val ((lt.vac.lookup ω).getD 1) = (X.vacScale ω : K) := (hlt.vac _ ω hωv).symm
        simp only [t4FuseLedProgram, Program.comp_run, projectSecond_run, hout, map_mul, hv]
        rw [hsc, mul_assoc]

end Runs

end SymPlGH.Record.Direct.CoreProg
