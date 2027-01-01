module

public import SymPlGH.Paper.Section14RecordProgramDetached
public import SymPlGH.Paper.Section14RecordProgramLeafOp
public import SymPlGH.Paper.Section14RecordProgramVisitSteps

/-!
# The test of Lemma 14.22 at the route by a machine on trees and programs

The test of Lemma 14.22 with the lines of the readouts read at the listed readouts (`listedTest`) is computed on the
tokens of a tree, the program and one marker for each step of the depths of the readouts. When every readout depth is
at most the length of the program and every readout is listed, the markers are written by a machine from the readout
leaves of the tree (`padP_run`); so the test guarded by these conditions (`routeTest`) is computed by a machine on the
tree and the program themselves (`routeTestP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist SymPlGH.CopyPartition
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit
  SymPlGH.Decision.Even.Open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run memP memP_run
  flatMapWithProgram flatMapWithProgram_run takeP takeP_run lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (singleProgram singleProgram_run notP notP_run ltP ltP_run)
open TreeEval

/-! ## The readout leaves of a tree -/

abbrev rdBits4 : BitEncoding (ℕ × ℕ × ℕ × ℕ) := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))

/-- The rules of the readout leaves of a tree. -/
def rdLeavesRules : ListRules (ℕ × ℕ × ℕ × ℕ) rdBits4 where
  pre := constant _ _ []
  suf := constant _ _ []
  readout := singleProgram (Program.identity rdBits4)
  corner := constant _ _ []
  cX := 8
  pre_len := fun _ => by simp
  suf_len := fun _ => by simp
  readout_len := fun _ => by simp
  corner_len := fun _ => by simp
  pre_size := fun M f _ _ x hx => by simp at hx
  suf_size := fun M f _ _ x hx => by simp at hx
  readout_size := fun M f h1 h2 h3 h4 x hx => by
    simp only [singleProgram_run, Program.identity_run, List.mem_singleton] at hx
    subst hx
    have a1 := nb_le_size h1
    have a2 := nb_le_size h2
    have a3 := nb_le_size h3
    have a4 := nb_le_size h4
    simp only [rdBits4, prodBitEncoding_size]
    omega
  corner_size := fun M c _ x hx => by simp at hx

mutual
theorem rdLeavesRules_tree : ∀ t : RTree, rdLeavesRules.ltree t = t.readoutLeaves
  | .equality cs => by rw [ListRules.ltree, rdLeavesRules_forest cs]; rfl
  | .crossing key p inv c => by rw [ListRules.ltree, rdLeavesRules_tree c]; simp [RTree.readoutLeaves, rdLeavesRules]
  | .readout key k p d => by simp [ListRules.ltree, RTree.readoutLeaves, rdLeavesRules]
  | .corner c => by simp [ListRules.ltree, RTree.readoutLeaves, rdLeavesRules]

theorem rdLeavesRules_forest : ∀ cs : RForest, rdLeavesRules.lforest cs = cs.readoutLeaves
  | .nil => rfl
  | .cons t rest => by rw [ListRules.lforest, rdLeavesRules_tree t, rdLeavesRules_forest rest]; rfl
end

mutual
theorem depthSum_eq : ∀ t : RTree, depthSum t = (t.readoutLeaves.map fun y => y.2.2.2).sum
  | .equality cs => by rw [depthSum, depthSumF_eq cs]; rfl
  | .crossing _ _ _ c => by rw [depthSum, depthSum_eq c]; rfl
  | .readout _ _ _ _ => by simp [depthSum, RTree.readoutLeaves]
  | .corner _ => by simp [depthSum, RTree.readoutLeaves]

theorem depthSumF_eq : ∀ cs : RForest, depthSum.depthSumF cs = (cs.readoutLeaves.map fun y => y.2.2.2).sum
  | .nil => rfl
  | .cons t rest => by
    rw [depthSum.depthSumF, depthSum_eq t, depthSumF_eq rest]
    simp [RForest.readoutLeaves]
end

mutual
theorem decsR_iff (ds : List ℕ) : ∀ t : RTree, t.DecsR ds ↔ ∀ y ∈ t.readoutLeaves, y.2.1 ∈ ds
  | .equality cs => by rw [RTree.DecsR, decsRF_iff ds cs]; rfl
  | .crossing _ _ _ c => by rw [RTree.DecsR, decsR_iff ds c]; rfl
  | .readout _ _ _ _ => by simp [RTree.DecsR, RTree.readoutLeaves]
  | .corner _ => by simp [RTree.DecsR, RTree.readoutLeaves]

theorem decsRF_iff (ds : List ℕ) : ∀ cs : RForest, cs.DecsR ds ↔ ∀ y ∈ cs.readoutLeaves, y.2.1 ∈ ds
  | .nil => by simp [RForest.DecsR, RForest.readoutLeaves]
  | .cons t rest => by
    rw [RForest.DecsR, decsR_iff ds t, decsRF_iff ds rest]
    simp [RForest.readoutLeaves, or_imp, forall_and]
end

/-! ## The markers of the depths -/

section Pad

variable {J : Type} {eJ : BitEncoding J}

/-- **One marker for each step of the depths of the readouts**, at most the length of the program for each. -/
def padP (rd : Program J (List (ℕ × ℕ × ℕ × ℕ)) eJ (listBitEncoding rdBits4)) (ws : Program J WordProgram eJ programBits) :
    Program J (List Unit) eJ (listBitEncoding unitBitEncoding) :=
  flatMapWithProgram rd (takeP ((projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (entProgram rdBits4))))
    (mapWithProgram (inProgram ws) (constant _ unitBitEncoding ())))

theorem padP_run (rd : Program J (List (ℕ × ℕ × ℕ × ℕ)) eJ (listBitEncoding rdBits4))
    (ws : Program J WordProgram eJ programBits) (j : J) (h : ∀ y ∈ rd.run j, y.2.2.2 ≤ (ws.run j).length) :
    (padP rd ws).run j = List.replicate ((rd.run j).map fun y => y.2.2.2).sum () := by
  simp only [padP, flatMapWithProgram_run, takeP_run, Program.comp_run, projectSecond_run, entProgram_run, mapWithProgram_run,
    inProgram_run, constant_run]
  generalize rd.run j = l at h ⊢
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.flatMap_cons, ih (fun z hz => h z (List.mem_cons_of_mem _ hz)), List.map_cons, List.sum_cons,
      List.replicate_add]
    congr 1
    have hy := h y List.mem_cons_self
    rw [List.map_const', List.take_replicate, Nat.min_eq_left hy]

end Pad

/-! ## The guarded test -/

section RouteTest

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

attribute [local instance] Classical.propDecidable

/-- **The test of Lemma 14.22 at the route**: the test with the lines of the readouts read at the listed readouts,
on the trees whose readout depths are at most the length of the program and whose readouts are listed. -/
def routeTest (W : RouteWireSystem X) (x : Bool × RTree × WordProgram) : Option ℕ :=
  if (∀ y ∈ x.2.1.readoutLeaves, y.2.2.2 ≤ x.2.2.length) ∧ x.2.1.DecsR ((routeBlocks X).decs x.1) then listedTest W x
  else none

/-- The guard of the test at the route, by a machine. -/
def rtGuardP : Program (Bool × RTree × WordProgram) Bool testInBits BB :=
  let s : Program (Bool × RTree × WordProgram) Bool testInBits BB := projectFirst BB _
  let t : Program (Bool × RTree × WordProgram) RTree testInBits rtreeBits :=
    (projectFirst rtreeBits programBits).comp (projectSecond BB _)
  let ws : Program (Bool × RTree × WordProgram) WordProgram testInBits programBits :=
    (projectSecond rtreeBits programBits).comp (projectSecond BB _)
  let rd := rdLeavesRules.ltreeP.comp t
  let y := entProgram (eA := rdBits4) (eI := testInBits)
  let ds := ifProgram s (constant _ LNB ((routeBlocks X).decs true)) (constant _ LNB ((routeBlocks X).decs false))
  SymPlGH.Record.Direct.CompileProg.andP
    (notP (anyP rd (ltP (inProgram (lengthProgram ws))
      ((projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp y))))))
    (notP (anyP rd (notP (memP ((projectFirst NB _).comp ((projectSecond NB _).comp y)) (inProgram ds)))))

theorem rtGuardP_run (x : Bool × RTree × WordProgram) :
    (rtGuardP (X := X)).run x =
      decide ((∀ y ∈ x.2.1.readoutLeaves, y.2.2.2 ≤ x.2.2.length) ∧ x.2.1.DecsR ((routeBlocks X).decs x.1)) := by
  obtain ⟨s, t, ws⟩ := x
  have hds : ∀ s' : Bool, (if s' = true then (routeBlocks X).decs true else (routeBlocks X).decs false) =
      (routeBlocks X).decs s' := by intro s'; cases s' <;> rfl
  rw [decsR_iff]
  rw [Bool.eq_iff_iff]
  cases s <;> simp [rtGuardP, anyP_run, ListRules.ltreeP_run, rdLeavesRules_tree, List.any_eq_false]

/-- **The machine of the test of Lemma 14.22 at the route.** -/
def routeTestP (W : RouteWireSystem X) : Program (Bool × RTree × WordProgram) (Option ℕ) testInBits optNB :=
  let s : Program (Bool × RTree × WordProgram) Bool testInBits BB := projectFirst BB _
  let t : Program (Bool × RTree × WordProgram) RTree testInBits rtreeBits :=
    (projectFirst rtreeBits programBits).comp (projectSecond BB _)
  let ws : Program (Bool × RTree × WordProgram) WordProgram testInBits programBits :=
    (projectSecond rtreeBits programBits).comp (projectSecond BB _)
  let rd := rdLeavesRules.ltreeP.comp t
  let tin : Program (Bool × RTree × WordProgram) TIn testInBits tinBits := (rtreeCodeP t).fanout (ws.fanout (padP rd ws))
  ifProgram (rtGuardP (X := X))
    (ifProgram s ((treeTestP (routeSide (W.rayFamily true))).comp tin) ((treeTestP (routeSide (W.rayFamily false))).comp tin))
    (constant _ optNB none)

theorem routeTestP_run (W : RouteWireSystem X) (x : Bool × RTree × WordProgram) :
    (routeTestP W).run x = routeTest W x := by
  obtain ⟨s, t, ws⟩ := x
  have hrd : (rdLeavesRules.ltreeP.comp ((projectFirst rtreeBits programBits).comp
      (projectSecond BB (prodBitEncoding rtreeBits programBits)))).run
      ((s, t, ws) : Bool × RTree × WordProgram) = t.readoutLeaves := by
    simp only [Program.comp_run, projectFirst_run, projectSecond_run, ListRules.ltreeP_run, rdLeavesRules_tree]
  unfold routeTest
  simp only [routeTestP, ifProgram_run, rtGuardP_run]
  by_cases hg : (∀ y ∈ t.readoutLeaves, y.2.2.2 ≤ ws.length) ∧ t.DecsR ((routeBlocks X).decs s)
  · have hpad : (padP (rdLeavesRules.ltreeP.comp ((projectFirst rtreeBits programBits).comp
        (projectSecond BB (prodBitEncoding rtreeBits programBits))))
        ((projectSecond rtreeBits programBits).comp (projectSecond BB (prodBitEncoding rtreeBits programBits)))).run
        ((s, t, ws) : Bool × RTree × WordProgram) = List.replicate (depthSum t) () := by
      rw [padP_run _ _ _ (by rw [hrd]; simpa using hg.1), hrd, depthSum_eq]
    simp only [hg, decide_true, ite_true, Program.comp_run, Program.fanout_run, rtreeCodeP_run,
      projectFirst_run, projectSecond_run, hpad, listedTest]
    cases s <;> simp [treeTestP_run]
  · rw [if_neg hg]
    simp only [hg, decide_false, Bool.false_eq_true, ite_false, constant_run]

/-- **The test at the route is the test of Lemma 14.22** on every tree whose readout depths are at most the length of
the program, whose readouts are listed and whose reading on the wires is good. -/
theorem routeTest_eq_detachedTest (W : RouteWireSystem X) (s : Bool) (t : RTree) (ws : WordProgram)
    (hdep : ∀ y ∈ t.readoutLeaves, y.2.2.2 ≤ ws.length) (hdec : t.DecsR ((routeBlocks X).decs s))
    (good : (detachedG X s t ws).Good (routeTable X (routeTyping X)) s) :
    routeTest W (s, t, ws) = detachedTest X (s, t, ws) := by
  unfold routeTest
  rw [if_pos ⟨hdep, hdec⟩, listedTest_eq W s t ws hdec, DetachedTables.tableTest_eq W s t ws good]

end RouteTest

end SymPlGH.Paper.Section14Record
