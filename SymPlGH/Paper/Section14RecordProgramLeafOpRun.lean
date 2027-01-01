module

public import SymPlGH.Paper.Section14RecordProgramLeafOp
public import SymPlGH.Paper.Section14RecordMoveShadedLeafGrowth

/-!
# The machine of the shaded doubled leaf computes the move (Lemma 14.9(b), proof of Lemma 14.23)

Each part of the machine `shadedLeafOpP` computes the corresponding part of `shadedLeafOp` on a record of the shape of
the run, so the machine computes the move there (`shadedLeafOpP_run`), and guarded by the shape on every input
(`shapedLeafOpP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Decision.Even.Open
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run memP memP_run takeP takeP_run dropP dropP_run enumProgram enumProgram_run
  revProgram revProgram_run flattenProgram flattenProgram_run idxOfProgram idxOfProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run appP appP_run addP addP_run
  subP subP_run notP notP_run isNatProgram isNatProgram_run)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

namespace LeafOp

variable {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale) (Wb : ℕ)
  (T : Program (Bool × RTree × WordProgram) (Option ℕ) testInBits optNB)

section Run

variable (x : MoveIn) (hs : x.1.graph.count ≤ x.1.graph.left.length + 1)

@[simp] theorem slSP_run : slSP.run x = x.1.graph.slSide x.2 := by simp [slSP]

include hs

theorem nx_run : (slNxP slRP slDP).run x = (x.1.slParts x.2).nx := slNxP_run slRP slDP x hs
theorem ny_run : (slNyP slRP slDP).run x = (x.1.slParts x.2).ny := slNyP_run slRP slDP x hs

theorem tuP_run : tuP.run x = x.1.slLeafTree x.2 := by
  simp only [tuP, ifProgram_run, slSP_run, nfTree, Program.comp_run, Function.comp_apply, projectFirst_run, nx_run x hs,
    ny_run x hs, Record.slLeafTree]

theorem thP_run : thP.run x = x.1.slHubTree x.2 := by
  simp only [thP, ifProgram_run, slSP_run, nfTree, Program.comp_run, Function.comp_apply, projectFirst_run, nx_run x hs,
    ny_run x hs, Record.slHubTree]

theorem slWsP_run : slWsP.run x = x.1.slProgram x.2 := by
  simp only [slWsP, nfProg, Program.comp_run, Function.comp_apply, projectFirst_run, projectSecond_run, ny_run x hs,
    Record.slProgram]

theorem slStepsP_run : slStepsP.run x = (x.1.slParts x.2).steps := by
  simp only [slStepsP, appP_run, nfSteps, Program.comp_run, Function.comp_apply, projectSecond_run, nx_run x hs,
    ny_run x hs, SBParts.steps]

theorem vx_run : (sbVxP slRP slDP).run x = (x.1.slParts x.2).vx := sbVxP_run slRP slDP x hs
theorem vy_run : (sbVyP slRP slDP).run x = (x.1.slParts x.2).vy := sbVyP_run slRP slDP x hs

theorem vuP_run : vuP.run x = if x.1.graph.slSide x.2 then (x.1.slParts x.2).vy else (x.1.slParts x.2).vx := by
  simp only [vuP, ifProgram_run, slSP_run, vx_run x hs, vy_run x hs]

theorem vhP_run : vhP.run x = if x.1.graph.slSide x.2 then (x.1.slParts x.2).vx else (x.1.slParts x.2).vy := by
  simp only [vhP, ifProgram_run, slSP_run, vx_run x hs, vy_run x hs]

omit hs in
theorem guP_run : guP.run x = if x.1.graph.slSide x.2 then (x.1.slParts x.2).yg else (x.1.slParts x.2).xg := by
  simp only [guP, ifProgram_run, slSP_run, sbXgP_run, sbYgP_run]; rfl

omit hs in
theorem ghP_run : ghP.run x = if x.1.graph.slSide x.2 then (x.1.slParts x.2).xg else (x.1.slParts x.2).yg := by
  simp only [ghP, ifProgram_run, slSP_run, sbXgP_run, sbYgP_run]; rfl

theorem tu₀P_run : tu₀P.run x = closedWith (if x.1.graph.slSide x.2 then (x.1.slParts x.2).vy else
    (x.1.slParts x.2).vx).1.2 (if x.1.graph.slSide x.2 then (x.1.slParts x.2).yg else (x.1.slParts x.2).xg) := by
  simp only [tu₀P, closedWithP_run, rvTree, Program.comp_run, Function.comp_apply, projectSecond_run,
    projectFirst_run, vuP_run x hs, guP_run]

theorem th₀P_run : th₀P.run x = closedWith (if x.1.graph.slSide x.2 then (x.1.slParts x.2).vx else
    (x.1.slParts x.2).vy).1.2 (if x.1.graph.slSide x.2 then (x.1.slParts x.2).xg else (x.1.slParts x.2).yg) := by
  simp only [th₀P, closedWithP_run, rvTree, Program.comp_run, Function.comp_apply, projectSecond_run,
    projectFirst_run, vhP_run x hs, ghP_run]

omit hs

@[simp] theorem LdP_run : LdP.run x = x.1.graph.L x.2 := by simp [LdP]
@[simp] theorem iWP_run : iWP.run x = faceOf x.1 (x.1.graph.L x.2) := by simp [iWP, faceOfP_run]
@[simp] theorem fP_run : fP.run x = x.1.faces.getD (faceOf x.1 (x.1.graph.L x.2)) ([], [], 0) := by simp [fP]
@[simp] theorem slGP_run : slGP.run x = endAt x.1.program (x.1.faces.getD (faceOf x.1 (x.1.graph.L x.2)) ([], [], 0))
    (x.1.graph.L x.2) := by simp [slGP]
@[simp] theorem enP_run : enP.run x = (endAt x.1.program (x.1.faces.getD (faceOf x.1 (x.1.graph.L x.2)) ([], [], 0))
    (x.1.graph.L x.2)).2.1 := by simp [enP]
@[simp] theorem gDartsP_run : gDartsP.run x = (endAt x.1.program (x.1.faces.getD (faceOf x.1 (x.1.graph.L x.2))
    ([], [], 0)) (x.1.graph.L x.2)).1 := by simp [gDartsP]
@[simp] theorem AP_run : AP.run x = stretchItemsOf ((x.1.stretches.lookup (x.1.graph.R (x.1.graph.L x.2))).getD []) := by
  simp [AP]
@[simp] theorem BsP_run : BsP.run x = stretchItemsOf ((x.1.stretches.lookup x.2).getD []) := by simp [BsP]

@[simp] theorem segUP_run : segUP.run x = ((enP.run x).getLastD []).drop (AP.run x).length := by
  simp only [segUP, dropP_run, lengthProgram_run, getDP_run, subP_run, natProgram_run, getLastD_eq_getD]

@[simp] theorem segRP_run : segRP.run x = ((enP.run x).getD ((enP.run x).length - 2) []).drop (BsP.run x).length := by
  simp only [segRP, dropP_run, lengthProgram_run, getDP_run, subP_run, natProgram_run]

@[simp] theorem slRestItemsP_run : slRestItemsP.run x = (((enP.run x).take ((enP.run x).length - 2)).reverse).flatten := by
  simp [slRestItemsP]

@[simp] theorem flP_run (l : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits)) :
    (flP l).run x = (l.run x).map x.1.slItemFlag := by
  simp only [flP, mapWithProgram_run]
  apply List.map_congr_left
  intro it _
  exact itemFlagP_run (inProgram slRP) (entProgram ritemBits) (it, x)

@[simp] theorem Y₀P_run : Y₀P.run x = ((fP.run x).2.1.drop ((fP.run x).1.idxOf (x.1.graph.L x.2) + 1)).reverse.flatten := by
  simp only [Y₀P, flattenProgram_run, revProgram_run, dropP_run, addP_run, idxOfProgram_run, LdP_run, faceDartsP_run, natProgram_run,
    faceEntriesP_run]

theorem rf₀P_run (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) : rf₀P.run x =
    ({ x.1 with program := x.1.slProgram x.2 }, x.1.slFormOf (fP.run x).2.2) := by
  simp only [rf₀P, Program.fanout_run, withProgramP_run, slRP_run, slWsP_run x hs, slFormOfP_run, faceContentP_run]

theorem rf₂P_run (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb) (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb)
    (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    (rf₂P M Wb).run x = slRotItems ops ((AP.run x).map x.1.slItemFlag)
      (slRotItems ops ((Y₀P.run x).map x.1.slItemFlag) (rf₀P.run x)) := by
  simp only [rf₂P, slRotItemsP_run M Wb hW hR, flP_run, Program.comp_run, Function.comp_apply, projectFirst_run,
    projectSecond_run]

theorem cntUP_run (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) : cntUP.run x =
    (if x.1.graph.slSide x.2 then (x.1.slParts x.2).vy else (x.1.slParts x.2).vx).1.2.contour.length +
      (if x.1.graph.slSide x.2 then ygNearCount (x.1.slParts x.2).J (x.1.slParts x.2).sL.1
        else if (x.1.slParts x.2).sI.1.isSome then 1 else 0) := by
  have hJ := sbJP_run slRP slDP x
  have hSL := sbSL_run slRP slDP x
  have hSI := sbSI_run slRP slDP x
  simp only [Prod.ext_iff] at hSL hSI
  simp only [cntUP, addP_run, lengthProgram_run, Program.comp_run, Function.comp_apply, piecesP_run, rvTree,
    projectSecond_run, projectFirst_run, vuP_run x hs, ifProgram_run, slSP_run, ygNearCountP_run, hJ, hSL.1,
    optionIsSome_run, hSI.1, natProgram_run, ← contour_eq_pieces]
  rfl

@[simp] theorem forms₀P_run : forms₀P.run x = x.1.forms.filter fun h => decide (h.node ≠ (fP.run x).2.2) := by
  simp [forms₀P]

theorem NP_run (test : Bool × RTree × WordProgram → Option ℕ) (hT : ∀ y, T.run y = test y)
    (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    (NP T).run x = test (x.1.graph.slSide x.2, x.1.slLeafTree x.2, x.1.slProgram x.2) := by
  simp only [NP, Program.comp_run, Function.comp_apply, Program.fanout_run, hT, slSP_run, tuP_run x hs, slWsP_run x hs]

theorem N'P_run (test : Bool × RTree × WordProgram → Option ℕ) (hT : ∀ y, T.run y = test y)
    (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    (N'P T).run x = test (!x.1.graph.slSide x.2, x.1.slHubTree x.2, x.1.slProgram x.2) := by
  simp only [N'P, Program.comp_run, Function.comp_apply, Program.fanout_run, hT, notP_run, slSP_run, thP_run x hs,
    slWsP_run x hs]

theorem stubsLP_run (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    stubsLP.run x = NormStep.stubs (x.1.slParts x.2).steps := by
  simp only [stubsLP, stubsP_run, slStepsP_run x hs]

omit hs in
theorem cfineP_run : cfineP.run x = x.1.slCfine x.2 := by
  have hJ : (x.1.slParts x.2).J = (x.1.sbParts x.2).J := rfl
  have hI : (x.1.slParts x.2).I = (x.1.sbParts x.2).I := rfl
  simp only [cfineP, Record.slCfine, hJ, hI, ifProgram_run, slSP_run, appP_run, dualListP_run, stretchContourP_run,
    filterWithProgram_run, hgSideP_run, notP_run, entProgram_run, sbJIP, sbIP_run, sbJP_run, slRP_run, slDP_run]

theorem rf₃P_run (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb) (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb)
    (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    (rf₃P M Wb T).run x = slRetire ops scale (x.1.graph.slSide x.2) (x.1.slLeafTree x.2) (tu₀P.run x)
      (((NP T).run x).getD 0) (NormStep.stubs (x.1.slParts x.2).steps)
      ((tu₀P.run x).contour.take (cntUP.run x))
      (slLetters x.1.program (((segRP.run x) ++ slRestItemsP.run x ++ AP.run x).map x.1.slItemFlag))
      (some (x.1.slCfine x.2)) ((rf₂P M Wb).run x) := by
  simp only [rf₃P, slRetireP_run M Wb hW hR, slSP_run, tuP_run x hs, Program.comp_run, Function.comp_apply,
    optionGetD_run, stubsLP_run x hs, VP, flP_run, appP_run, nXP, slLettersP_run, programP_run, slRP_run,
    projectFirst_run, projectSecond_run, takeP_run, piecesP_run, ← contour_eq_pieces, optionSome_run, cfineP_run x]

theorem finalP_run (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb) (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb)
    (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    (finalP M Wb T).run x =
      let rf₄ := slRetire ops scale (!x.1.graph.slSide x.2) (x.1.slHubTree x.2) (th₀P.run x)
        (((N'P T).run x).getD 0) (NormStep.stubs (x.1.slParts x.2).steps)
        (th₀P.run x).contour 0 none ((rf₃P M Wb T).run x)
      { graph := ubCode x.1.graph x.2
        vertexTrees := []
        stretches := []
        faces := [([], [], rf₄.2.node)]
        program := rf₄.1.program
        exprs := rf₄.1.exprs
        forms := (x.1.forms.filter fun h => decide (h.node ≠ (fP.run x).2.2)) ++ [rf₄.2]
        q := x.1.q - 1 } := by
  simp only [finalP, recordP_run, ubCodeP_run slRP slDP x hs, slRP_run, slDP_run, constant_run, singleProgram_run,
    Program.fanout_run, fNodeP_run, Program.comp_run, Function.comp_apply, projectSecond_run, projectFirst_run,
    slRetireP_run M Wb hW hR, notP_run, slSP_run, thP_run x hs, optionGetD_run, stubsLP_run x hs, appP_run, flP_run,
    dualListP_run, dropP_run, piecesP_run, natProgram_run, programP_run, exprsP_run, forms₀P_run, qProgram_run, subP_run,
    ← contour_eq_pieces]

theorem dropLast_dropLast_eq {α : Type} (l : List α) : l.dropLast.dropLast = l.take (l.length - 2) := by
  rw [List.dropLast_eq_take, List.dropLast_eq_take, List.take_take, List.length_take]
  congr 1
  omega

theorem nonFinalP_run (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb) (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb)
    (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    (nonFinalP M Wb T).run x =
      let pt := x.1.slParts x.2
      let keep := ubKeep x.1.graph x.2
      let steps := pt.steps
      let rf₄ := slRotItems ops ((segRP.run x).map x.1.slItemFlag) ((rf₃P M Wb T).run x)
      let rr : RItem → RItem := fun it => (it.reroot x.1.sbKeyBound pt.vy.2).reroot x.1.sbKeyBound pt.vx.2
      let en := enP.run x
      let e₁' := en.headD [] ++ (ghP.run x).ritems ++ segRP.run x
      let ments := (e₁' :: (en.drop 1).dropLast.dropLast).map fun e => NormStep.applyAll steps (e.map rr)
      let darts := (gDartsP.run x).dropLast.dropLast
      let stubsH := (NormStep.stubs steps).filter fun y => decide (y.1 ∉ (tu₀P.run x).keys)
      let ments₀ := (e₁' :: (en.drop 1).dropLast.dropLast).map fun e => e.map rr
      let cl := slStubCloses stubsH (Record.faceReading (darts, ments₀, 0)) rf₄
      let ments' := ments.map fun e => e.filter fun it => decide (it.key ∉ stubsH.map Prod.fst)
      let merged := renumberFace keep (darts, ments', cl.2.1.node)
      let fi : List ℕ × List (List RItem) × ℕ → List ℕ × List (List RItem) × ℕ :=
        fun f => renumberFace keep (f.1, f.2.1.map fun e => NormStep.applyAll steps (e.map rr), f.2.2)
      let iu := if x.1.graph.slSide x.2 then pt.iy else pt.ix
      let ih := if x.1.graph.slSide x.2 then pt.ix else pt.iy
      { graph := ubCode x.1.graph x.2
        vertexTrees := ((x.1.vertexTrees.set ih ((vhP.run x).1.1, x.1.slHubTree x.2)).eraseIdx iu).map
          fun v => (rankBelow keep v.1, v.2)
        stretches := (x.1.stretches.filter fun s => keep s.1).map fun s => (rankBelow keep s.1, s.2)
        faces := x.1.faces.mapIdx fun i f => if i = faceOf x.1 (x.1.graph.L x.2) then merged else fi f
        program := cl.1.program
        exprs := cl.1.exprs
        forms := (x.1.forms.filter fun h => decide (h.node ≠ (fP.run x).2.2)) ++ [cl.2.1]
        q := x.1.q - 1 } := by
  simp only [nonFinalP, recordP_run, ubCodeP_run slRP slDP x hs, slRP_run, slDP_run, vertexTreesAfterP_run,
    stretchesAfterP_run, programP_run, exprsP_run, appP_run, forms₀P_run, singleProgram_run, qProgram_run, subP_run, natProgram_run,
    Program.comp_run, Function.comp_apply, projectFirst_run, projectSecond_run, stubClosesP_run, slRotItemsP_run M Wb hW hR,
    flP_run, ifProgram_run, slSP_run, vertexIdxP_run, sbE₁P_run, sbE₂P_run, Program.fanout_run, rvDart, thP_run x hs,
    mapWithProgram_run, enumProgram_run, eqP_run, inProgram_run, entProgram_run, iWP_run, renumberFaceP_run, faceDartsP_run,
    faceEntriesP_run, faceContentP_run, entryAfterP_run, keyBoundP_run, rvKeys, vy_run x hs, vx_run x hs,
    slStepsP_run x hs, stubsLP_run x hs, filterWithProgram_run, notP_run, memP_run, chFstP_run, keysProgram_run, flattenProgram_run,
    revProgram_run, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, getDP_run, ritemsP_run, takeP_run, lengthProgram_run,
    dropP_run, gDartsP_run, fNodeP_run, itKeyP_run, facesP_run, rerootItemP_run]
  rw [mapIdx_eq_map_enum' (fun i f => if i = faceOf x.1 (x.1.graph.L x.2) then _ else _)]
  simp only [dropLast_dropLast_eq, ← strHeadD_eq_getD, sbKeyBound_eq_keyBound, Record.faceReading, Prod.mk.eta,
    decide_not, decide_eq_true_eq]
  rfl

end Run

end LeafOp

open LeafOp in
/-- **The machine computes the shaded doubled leaf** on every record of the shape of the run. -/
theorem shadedLeafOpP_run {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
    (Wb : ℕ) (T : Program (Bool × RTree × WordProgram) (Option ℕ) testInBits optNB)
    (test : Bool × RTree × WordProgram → Option ℕ) (hT : ∀ y, T.run y = test y)
    (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb) (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb) (x : MoveIn)
    (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    (shadedLeafOpP M Wb T).run x = shadedLeafOpAt ops test scale x.1 x.2 := by
  unfold shadedLeafOpP shadedLeafOpAt
  simp only [ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run, NP_run T x test hT hs,
    slFinalP_run, slRP_run, slDP_run, N'P_run T x test hT hs, constant_run, optionSome_run]
  rcases htest : test (x.1.graph.slSide x.2, x.1.slLeafTree x.2, x.1.slProgram x.2) with _ | N
  · rfl
  · simp only [Option.isSome_some, if_true]
    by_cases hf : x.1.graph.slFinal x.2
    · simp only [hf, if_true]
      rcases htest' : test (!x.1.graph.slSide x.2, x.1.slHubTree x.2, x.1.slProgram x.2) with _ | N'
      · rfl
      · simp only [Option.isSome_some, if_true]
        rw [finalP_run M Wb T x hW hR hs, N'P_run T x test hT hs, htest', rf₃P_run M Wb T x hW hR hs,
          NP_run T x test hT hs, htest, rf₂P_run M Wb x hW hR hs, rf₀P_run x hs, th₀P_run x hs, tu₀P_run x hs,
          cntUP_run x hs]
        simp only [segUP_run, segRP_run, slRestItemsP_run, AP_run, BsP_run, enP_run, Y₀P_run, fP_run, Option.getD_some,
          Record.slCfine]
        done
    · simp only [hf, Bool.false_eq_true, if_false]
      rw [nonFinalP_run M Wb T x hW hR hs, rf₃P_run M Wb T x hW hR hs, NP_run T x test hT hs, htest,
        rf₂P_run M Wb x hW hR hs, rf₀P_run x hs, tu₀P_run x hs, vhP_run x hs, ghP_run, cntUP_run x hs]
      simp only [segUP_run, segRP_run, slRestItemsP_run, AP_run, BsP_run, enP_run, Y₀P_run, fP_run, gDartsP_run,
        Option.getD_some, Record.slCfine]
      done

/-- **The shape of a record for the machines of the moves**, by a machine (`opShape`). -/
def opShapeP {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) : Program I Bool eI BB :=
  SymPlGH.Evaluation.Odd.Record.EvenProg.leP (countP (graphP r)) (addP (lengthProgram (leftP (graphP r))) (natProgram 1))

@[simp] theorem opShapeP_run {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (i : I) :
    (opShapeP r).run i = opShape (r.run i) := by
  simp [opShapeP, opShape]

open LeafOp in
/-- **The dart at which the shaded doubled leaf is read** (`DartCode.slDart`), with the record. -/
def slDartInP : Program MoveIn MoveIn moveInBits moveInBits :=
  slRP.fanout (ifProgram (slFinalP slRP slDP) (ifProgram (slSideP slRP slDP) slDP (FP (graphP slRP) slDP)) slDP)

open LeafOp in
theorem slDartInP_run (r : Record) (d : ℕ) : slDartInP.run (r, d) = (r, r.graph.slDart d) := by
  simp only [slDartInP, Program.fanout_run, slRP_run, ifProgram_run, slFinalP_run, slSideP_run, slDP_run, FP_run,
    graphP_run, DartCode.slDart]
  cases r.graph.slFinal d <;> cases r.graph.slSide d <;> rfl

open LeafOp in
/-- **The machine of the shaded doubled leaf guarded by the shape.** -/
def shapedLeafOpP {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale) (Wb : ℕ)
    (T : Program (Bool × RTree × WordProgram) (Option ℕ) testInBits optNB) :
    Program MoveIn (Option Record) moveInBits (optionBitEncoding recordData) :=
  ifProgram (opShapeP slRP) ((shadedLeafOpP M Wb T).comp slDartInP) (constant _ _ none)

/-- **The machine computes the guarded shaded doubled leaf on every input.** -/
theorem shapedLeafOpP_run {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
    (Wb : ℕ) (T : Program (Bool × RTree × WordProgram) (Option ℕ) testInBits optNB)
    (test : Bool × RTree × WordProgram → Option ℕ) (hT : ∀ y, T.run y = test y)
    (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb) (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb) (r : Record) (d : ℕ) :
    (shapedLeafOpP M Wb T).run (r, d) = shapedOp (shadedLeafOp ops test scale) r d := by
  unfold shapedLeafOpP shapedOp
  simp only [ifProgram_run, opShapeP_run, LeafOp.slRP_run, constant_run]
  split_ifs with h
  · rw [Program.comp_run, slDartInP_run]
    exact shadedLeafOpP_run M Wb T test hT hW hR (r, r.graph.slDart d) (of_decide_eq_true h)
  · rfl

end SymPlGH.Paper.Section14Record
