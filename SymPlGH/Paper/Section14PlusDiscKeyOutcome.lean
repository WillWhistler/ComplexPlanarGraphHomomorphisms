module

public import SymPlGH.Paper.Section14PlusDiscKeyProgram
public import SymPlGH.Paper.Section14PlusDiscFamilySeamRoot
public import SymPlGH.Paper.Section14PlusDiscFamilyConcrete
public import SymPlGH.Paper.Section14PlusDiscFamilyDetTree

/-!
# The keys of the disc with the seams of the root of the outcome, as a program on the inputs (Lemma 14.36)

At the outcome of the run the legs of the discs have at most one variable, present at the outputs read forwards and at
the starts of the runs of the discs (`varLegs_discLegCOf`), and at a map of a rotated form exactly at the sources of
its inclusions (`rotLegsAt_discLeg`). With the table of the symbolic parts of the family with the seams printed by the
capped fold of its marked nodes, the program of the keys (`keysDP`) on the context of the outcome prints the tokens of
the keys of the disc of the root of the family with the seams (`discKeysTokP_fold`): the fold `discKeysFrom` of the keys
of the parts of the nodes, with the parts of the family with the seams, the maps of rotated forms keyed by
`rotDiscKeysS` with the counters `3, 0` and `2, 1` at the seams.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB orP orP_run)

/-! ## The legs of the discs -/

section Legs

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **The standard legs with a selection have at most one variable**, present at the selection or at a start. -/
theorem stdLegS_varCount (ws : WordProgram) (sel starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) :
    plusVarCount (Cat.stdLegS ws sel starts i j o a) = if (sel i j o || starts i j o) then 1 else 0 := by
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  cases sel i j o <;> cases starts i j o <;> rfl

/-- **At a map of a rotated form the legs of the discs carry a variable exactly at the sources of the inclusions.** -/
theorem rotLegsAt_discLeg (r : Record) {i tR tL j k : ℕ} (he : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) :
    RotLegsAt (Record.discLeg Cat K r) i := by
  intro j' o a
  rw [Record.discLeg, stdLegS_varCount]
  have hf : Record.fwdOut Cat K r i j' o = false := by
    unfold Record.fwdOut Record.fwdNode; rw [he]; rfl
  have hs : Record.discStarts Cat K r i j' o = decide (j' < 2 ∧ o = 0) := by
    unfold Record.discStarts; rw [he]
  rw [hf, hs]
  by_cases h : j' < 2 ∧ o = 0 <;> simp [h]

end Legs

/-! ## At the outcome -/

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐂𝐏" => concreteCataloguePrograms X
local notation "𝐊𝐏" => datumKitPrograms X Cp.tagPeriod

/-- **The test of the legs of the discs**: an output read forwards or a start of a run of the discs. -/
def discHasP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) Bool LegCtxB BB :=
  orP (lgFwdP 𝐂 𝐊 𝐂𝐏 𝐊𝐏 𝐊.arity) (discStartLP 𝐂 𝐊 𝐂𝐏 𝐊𝐏 𝐊.arity)

/-- **The legs printed by the program of the legs of the discs have at most one variable, present at the test.** -/
theorem varLegs_discLegCOf (r : Record) :
    VarLegs (discLegCOf (Cp := Cp) X r) (fun i j o a => (discHasP (Cp := Cp) X).run ((i, (j, (o, a))), r)) := by
  intro i j o a
  simp only [discLegCOf, discLegOfP, legOfWith, discHasP, orP_run]
  rw [stdLegS_varCount]

variable (S : Section14Concrete X Cp)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- **The tokens of the keys of the disc with the seams of the root of the outcome, as a program on the inputs**:
at every outcome `(r, root)` of the run it prints the tokens (`keyTok`) of the keys of the disc of the node `root`
(the fold `discKeysFrom` with the parts of the family with the seams), the maps of rotated forms keyed by
`rotDiscKeysS` with the counters `3, 0` and `2, 1` at the seams. -/
theorem discKeysTokP_fold (hmc : S.pieces.MapCosts) (cands : Bool → List Letter) :
    ∃ keysP : Program (Input D) (List CToken) (InputBits D) TB,
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        keysP.run x = ((discKeysFrom 𝐂 r.program (Record.discLeg 𝐂 𝐊 r) 𝐊 (r.exprLegs 𝐊)
          (rotDiscKeysS 𝐂 r.program (Record.discLeg 𝐂 𝐊 r) 𝐊 (r.exprLegs 𝐊) seamA seamI)
          (fun j => (partsFromWith 𝐂 r.program (Record.discLeg 𝐂 𝐊 r) 𝐊 (r.exprLegs 𝐊) (Record.gapPlan 𝐂 𝐊 r)
            (rotMapDisc' 𝐂 r.program (Record.discLeg 𝐂 𝐊 r) cands 𝐊 (r.exprLegs 𝐊)) 0 [] r.exprs).getD j
              ⟨none, none, none⟩) 0 [] r.exprs).getD root ⟨[], [], []⟩).disc.map keyTok := by
  set tree := detTreeP 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X)
  have htree : ∀ (i : ℕ) (t : RTree) (w : ℕ) (ts : List (TokParts (plusDataAt X 𝐑 𝐞𝐱))) (c : SDiscCtx) (m : Letter),
      c.Sound 𝐂 → Backward c.1.program → (𝐊.detached t c.1.program w).src = [m] →
      tree.run (((i, .detached t w), ts), c) =
        (sDetTree 𝐂 c.1.program (discLegCOf (Cp := Cp) X c.1) i (𝐂.side m) t 2 c.2.2.1).map
          fun v => (tdOf 𝐂 c.1.program v.1, v.2) :=
    fun i t w ts c m hc hb hm => detTreeP_run 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm
  set stepP := discStepPS cands (discLegCOf (Cp := Cp) X) (discExpansionP X) 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X)
      (discLegCP_run X) datumIsWireP tree 𝐊.arity with hstepP
  obtain ⟨Ct, dt, ht⟩ := discMarkedTableP_existsS 𝐂 𝐊 cands (discLegCOf (Cp := Cp) X) stepP (discGood 𝐊.arity)
    (discExpansionP X)
    (discStepPS_spec cands (discLegCOf (Cp := Cp) X) (discExpansionP X) 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X)
      (discLegCP_run X) datumIsWireP tree 𝐊.arity (discExpansionP_run X S)
      (fun a => datumIsWireP_run X Cp.tagPeriod a) htree)
    (discExpansionP_run X S) (discStepPS_count cands (discLegCOf (Cp := Cp) X))
  refine ⟨(keysDP 𝐂𝐏 𝐊𝐏 (discExpansionP X) datumIsWireP (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X)
    (discLegCP_run X) (discHasP (Cp := Cp) X) 𝐊.arity (discMarkedTableP stepP Ct dt)).comp (discCtxP X S), ?_⟩
  intro x r root h
  obtain ⟨hcl, -, -, -, hinv, -, -, hrootEq, -⟩ := S.pieces.outcome_spec h
  have hb : FixedWordsLE 𝐊.arity r := hinv.fixedArity
  have hleg : discLegCOf (Cp := Cp) X r = Record.discLeg 𝐂 𝐊 r := discLegOfP_eq 𝐂 𝐊 𝐂𝐏 𝐊𝐏 𝐊.arity r hb
  have hc := discCtxP_run X S hmc h
  have hn : (r.below (r.exprs.length + 1) r.rootNode).Nodup := below_nodup_outcome X Cp.tagPeriod hinv hcl
  have hg : ∀ i e, r.exprs[i]? = some e → discGood 𝐊.arity ((discCtxP X S).run x) i e := by
    intro i e he
    have hm := hinv.fixedArity e (List.mem_of_getElem? he)
    refine ⟨?_, by rw [hc]; exact hinv.backward⟩
    rw [hc]
    cases e with
    | fixed t s g => simp only at hm; exact ⟨(Nat.le_add_right _ _).trans hm, (Nat.le_add_left _ _).trans hm⟩
    | fixedMap t s g => simp only at hm; exact ⟨(Nat.le_add_right _ _).trans hm, (Nat.le_add_left _ _).trans hm⟩
    | _ => trivial
  have hfix : ∀ e ∈ r.exprs, FixedFits r.program 𝐊.arity e := by
    intro e he
    have hm := hinv.fixedArity e he
    cases e <;> simp only [FixedFits] at hm ⊢ <;> first | trivial | omega
  rw [Program.comp_run]
  have hrun := keysDP_run 𝐂𝐏 𝐊𝐏 (discExpansionP X) datumIsWireP (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X)
    (discLegCP_run X) (discHasP (Cp := Cp) X) 𝐊.arity (discMarkedTableP stepP Ct dt) cands (discExpansionP_run X S)
    (fun a => datumIsWireP_run X Cp.tagPeriod a) (fun r' i j o a => (discHasP (Cp := Cp) X).run ((i, (j, (o, a))), r'))
    (fun _ _ _ _ _ => rfl) (varLegs_discLegCOf X) ((discCtxP X S).run x)
    (by
      intro i tR tL j k he
      rw [hc] at he ⊢
      rw [hleg]
      exact rotLegsAt_discLeg 𝐂 𝐊 r he)
    (by rw [hc]; exact hinv) (by rw [hc]; exact hn) (discCtxP_sound X S hmc h) (by rw [hc]; exact hfix)
    (ht _ (by rw [hc]; exact hinv) (by rw [hc]; exact hn) (discCtxP_sound X S hmc h) (by rw [hc] at hg ⊢; exact hg))
  rw [hrun, hc]
  simp only [hleg]
  rw [← hrootEq]
  rfl

end SymPlGH.Paper.Section14Record
