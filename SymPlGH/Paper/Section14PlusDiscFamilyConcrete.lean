module

public import SymPlGH.Paper.Section14PlusDiscFamilyRoot
public import SymPlGH.Paper.Section14PlusDiscFamilyLamRun
public import SymPlGH.Paper.Section14PlusDiscFamilyEntriesP
public import SymPlGH.Paper.Section14PlusDiscFamilyWs
public import SymPlGH.Paper.Section14PlusDiscFamilyMapsConcrete
public import SymPlGH.Paper.Section14PlusDiscLegProgram
public import SymPlGH.Paper.Section14PlusWrapGapPlan
public import SymPlGH.Paper.Section14PlusWrapWire
public import SymPlGH.Paper.Section14RecordPlusDatumProgramsMain
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingRootFacts
public import SymPlGH.Paper.Section14PlusShapeCodeLamC

/-!
# The compressed local tensors of the discs of the root, as a program (Lemma 14.36)

At the outcome of the run the context of the symbolic discs (the record, the legs of its nodes, the gaps and the
lengths of the words of the expansion) is printed by a program on the inputs (`discCtxP`, `discCtxP_run`). With the
program of the detached trees, the tokens of the symbolic disc of the root are printed (`discRootToks_exists`), and
the compressed local tensor in the port of every disc (C1) of its family whose strings are short is printed by one
program (`discLamC_exists`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB windowsProgram windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens wordLensProgram wordLensProgram_run)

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

/-- The program of the legs of the discs of the concrete run. -/
def discLegCP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr (plusDataAt X 𝐑 𝐞𝐱).R.signature) LegCtxB
    compressBits :=
  discLegP 𝐂 𝐊 𝐂𝐏 𝐊𝐏 (𝐂𝐏).letterOf 𝐊.arity (𝐂𝐏).letterOf_run

/-- The legs printed by `discLegCP`. -/
abbrev discLegCOf : Record → ℕ → ℕ → ℕ → Letter → CExpr (plusDataAt X 𝐑 𝐞𝐱).R.signature :=
  discLegOfP 𝐂 𝐊 𝐂𝐏 𝐊𝐏 𝐊.arity

theorem discLegCP_run (r : Record) (i j o : ℕ) (a : Letter) :
    (discLegCP (Cp := Cp) X).run ((i, (j, (o, a))), r) = discLegCOf (Cp := Cp) X r i j o a :=
  discLegP_run 𝐂 𝐊 𝐂𝐏 𝐊𝐏 (𝐂𝐏).letterOf 𝐊.arity (𝐂𝐏).letterOf_run r i j o a

variable (S : Section14Concrete X Cp)

/-- The word program of the expansion of the record, as a program on the records. -/
abbrev discExpansionP : Program Record WordProgram recordData programBits := plusWsRP (concreteCat X) (datumWlP X)

include S in
theorem discExpansionP_run (r : Record) : (discExpansionP X).run r = 𝐂.plusProgram r.program :=
  plusWsRP_run (concreteCat X) (routeBlocks X).wl (datumWlP X) r
    (Section14Concrete.flatLetterP_run (X := X)) (S.flat_eq r.program)

/-- The legs of the nodes of the record of the outcome, as a program on the inputs. -/
abbrev discLegsP : Program (Input D) (List (Option (List Item × List Item))) (InputBits D) LAccB :=
  (fullLegsP 𝐊𝐏).comp (plusRecP X S)

/-- The lengths of the words of the expansion, as a program on the inputs. -/
abbrev discLensP : Program (Input D) (List ℕ) (InputBits D) LNB := wordLensProgram.comp (plusDiscWsP X S)

/-- **The context of the symbolic discs of the record of the outcome**, as a program on the inputs. -/
def discCtxP : Program (Input D) SDiscCtx (InputBits D) sctxBits :=
  (plusRecP X S).fanout ((discLegsP X S).fanout
    ((gapPlanP 𝐂𝐏 (plusRecP X S) (discLegsP X S) (discLensP X S)).fanout (discLensP X S)))

theorem discCtxP_run (hmc : S.pieces.MapCosts) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) :
    (discCtxP X S).run x =
      (r, (legsFrom 𝐊 r.program [] r.exprs, (Record.gapPlan 𝐂 𝐊 r, wordLens (𝐂.plusProgram r.program)))) := by
  have hr := plusRecP_run X S h
  have hl : (discLegsP X S).run x = legsFrom 𝐊 r.program [] r.exprs := by
    rw [Program.comp_run, hr]; exact S.fullLegsP_outcome hmc h
  have hn : (discLensP X S).run x = wordLens (𝐂.plusProgram r.program) := by
    rw [Program.comp_run, plusDiscWsP_run X S h, wordLensProgram_run]
  have hg := gapPlanP_run 𝐂𝐏 (plusRecP X S) (discLegsP X S) (discLensP X S) x 𝐊 (by rw [hl, hr]) (by rw [hn, hr])
  simp only [discCtxP, Program.fanout_run, hr, hl, hn, hg]

/-- The context printed at the outcome is sound. -/
theorem discCtxP_sound (hmc : S.pieces.MapCosts) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) : ((discCtxP X S).run x).Sound 𝐂 := by
  rw [discCtxP_run X S hmc h]; rfl

/-- **The tokens of the symbolic disc of the root of the outcome, as a program on the inputs**, with the program
`tree` of the detached trees. -/
theorem discRootToks_exists (hmc : S.pieces.MapCosts)
    (tree : Program (SIn (plusDataAt X 𝐑 𝐞𝐱)) (Option (TD (plusDataAt X 𝐑 𝐞𝐱) × ℕ)) (sinBits _) (detEvalB _))
    (htree : ∀ (i : ℕ) (t : RTree) (w : ℕ) (ts : List (TokParts (plusDataAt X 𝐑 𝐞𝐱))) (c : SDiscCtx) (m : Letter),
      c.Sound 𝐂 → Backward c.1.program → (𝐊.detached t c.1.program w).src = [m] →
      tree.run (((i, .detached t w), ts), c) =
        (sDetTree 𝐂 c.1.program (discLegCOf (Cp := Cp) X c.1) i (𝐂.side m) t 2 c.2.2.1).map
          fun v => (tdOf 𝐂 c.1.program v.1, v.2)) :
    ∃ toksP : Program (Input D) (List (DTok (plusDataAt X 𝐑 𝐞𝐱))) (InputBits D) (dtoksBits _),
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ Δs, sDiscAt (sNodeParts 𝐂 𝐊 r.program (Record.discLeg 𝐂 𝐊 r) (r.exprLegs 𝐊) (Record.gapPlan 𝐂 𝐊 r)) r
            r.rootNode = some Δs →
          toksP.run x = Disc.stoks 𝐂 r.program Δs := by
  obtain ⟨rootP, hroot⟩ := discRootP_exists 𝐂𝐏 𝐊𝐏 (discExpansionP X) (discLegCP (Cp := Cp) X)
    (discLegCOf (Cp := Cp) X) (discLegCP_run X) datumIsWireP tree 𝐊.arity (discExpansionP_run X S)
    (fun a => datumIsWireP_run X Cp.tagPeriod a) htree
  refine ⟨(optionGetD (dtoksBits _) []).comp (rootP.comp (discCtxP X S)), ?_⟩
  intro x r root h Δs hΔs
  obtain ⟨hcl, -, -, -, hinv, -⟩ := S.pieces.outcome_spec h
  have hb : FixedWordsLE 𝐊.arity r := hinv.fixedArity
  have hleg : discLegCOf (Cp := Cp) X r = Record.discLeg 𝐂 𝐊 r := discLegOfP_eq 𝐂 𝐊 𝐂𝐏 𝐊𝐏 𝐊.arity r hb
  have hc := discCtxP_run X S hmc h
  have hn : (r.below (r.exprs.length + 1) r.rootNode).Nodup := below_nodup_outcome X Cp.tagPeriod hinv hcl
  have hg : ∀ i e, r.exprs[i]? = some e → goodFixed 𝐊.arity ((discCtxP X S).run x) i e := by
    intro i e he
    have hm := hinv.fixedArity e (List.mem_of_getElem? he)
    rw [hc]
    cases e with
    | fixed t s g => simp only at hm; exact ⟨(Nat.le_add_right _ _).trans hm, (Nat.le_add_left _ _).trans hm⟩
    | fixedMap t s g => simp only at hm; exact ⟨(Nat.le_add_right _ _).trans hm, (Nat.le_add_left _ _).trans hm⟩
    | _ => trivial
  have hrun := hroot ((discCtxP X S).run x) (by rw [hc]; exact hinv) (by rw [hc]; exact hn)
    (discCtxP_sound X S hmc h) (by rw [hc] at hg ⊢; exact hg)
  rw [Program.comp_run, Program.comp_run, hrun, hc]
  rw [hleg]
  change (sDiscAt (sNodeParts 𝐂 𝐊 r.program (Record.discLeg 𝐂 𝐊 r) (r.exprLegs 𝐊) (Record.gapPlan 𝐂 𝐊 r)) r r.rootNode
    |>.map (Disc.stoks 𝐂 r.program) |>.getD []) = _
  rw [hΔs]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 480000 in
/-- **The compressed local tensor in the port of every disc (C1) of the family of the disc of the root, as one
program** at the discs whose expansions have strings of length at most `N` (Lemma 14.36). -/
theorem discLamC_exists (hmc : S.pieces.MapCosts)
    (tree : Program (SIn (plusDataAt X 𝐑 𝐞𝐱)) (Option (TD (plusDataAt X 𝐑 𝐞𝐱) × ℕ)) (sinBits _) (detEvalB _))
    (htree : ∀ (i : ℕ) (t : RTree) (w : ℕ) (ts : List (TokParts (plusDataAt X 𝐑 𝐞𝐱))) (c : SDiscCtx) (m : Letter),
      c.Sound 𝐂 → Backward c.1.program → (𝐊.detached t c.1.program w).src = [m] →
      tree.run (((i, .detached t w), ts), c) =
        (sDetTree 𝐂 c.1.program (discLegCOf (Cp := Cp) X c.1) i (𝐂.side m) t 2 c.2.2.1).map
          fun v => (tdOf 𝐂 c.1.program v.1, v.2))
    (N : ℕ) :
    ∃ lamC : Program (Input D × ℕ) (CExpr (plusDataAt X 𝐑 𝐞𝐱).R.signature) (prodBitEncoding (InputBits D) NB) compressBits,
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ Δ, Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ →
          ∀ (t : ℕ) (δ : Disc Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))) (pos : List Step),
            Δ.family[t]? = some (δ, pos) →
            ∀ (p : Word) (l : Term Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱)))
              (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))),
              δ = .local p (some l) b →
              ∀ {u w : List (Fin (plusDataAt X 𝐑 𝐞𝐱).R.letters)} (eΛ : OExpr (plusDataAt X 𝐑 𝐞𝐱).R.signature u w) (pΛ : List ℕ),
                CExpr.expandVars (plusDataAt X 𝐑 𝐞𝐱).X (𝐂.plusProgram r.program) (flatten 𝐂 r.program l) =
                  some (⟨u, w, eΛ⟩, pΛ) → u.length ≤ N → w.length ≤ N →
                  lamC.run (x, t) = flatten 𝐂 r.program l := by
  obtain ⟨toksP, htoks⟩ := discRootToks_exists X S hmc tree htree
  refine ⟨lamGP (toksP.comp (projectFirst _ _)) (projectSecond _ _)
    ((windowsProgram N).comp ((plusDiscWsP X S).comp (projectFirst _ _)))
    ((𝐂𝐏).flatLen.comp ((programP (plusRecP X S)).comp (projectFirst _ _))) N 𝐂.letters, ?_⟩
  intro x r root h Δ hΔ t δ pos hfam p l bb hδ u w eΛ pΛ hexp hu hw
  obtain ⟨hi, hp⟩ := plusEntry_shortStrings X S N x r root h Δ hΔ t δ pos hfam p l bb hδ eΛ pΛ hexp hu hw
  subst hδ
  obtain ⟨-, -, -, -, -, -, -, hrootEq, -⟩ := S.pieces.outcome_spec h
  have hrel := sDiscAt_nodeParts_rel (Cat := 𝐂) (K := 𝐊) (Record.discLeg 𝐂 𝐊 r) r r.rootNode
  rw [hrootEq, hΔ] at hrel
  rw [← hrootEq] at hrel
  obtain ⟨Δs, hΔs, hDR⟩ : ∃ Δs, sDiscAt (sNodeParts 𝐂 𝐊 r.program (Record.discLeg 𝐂 𝐊 r) (r.exprLegs 𝐊)
      (Record.gapPlan 𝐂 𝐊 r)) r r.rootNode = some Δs ∧ DRel 𝐂 r.program Δs Δ := by
    revert hrel
    cases sDiscAt (sNodeParts 𝐂 𝐊 r.program (Record.discLeg 𝐂 𝐊 r) (r.exprLegs 𝐊) (Record.gapPlan 𝐂 𝐊 r)) r
      r.rootNode with
    | none => intro hrel; exact hrel.elim
    | some Δs => intro hrel; exact ⟨Δs, rfl, hrel⟩
  have hr := plusRecP_run X S h
  exact lamGP_run 𝐂 r.program (toksP.comp (projectFirst _ _)) (projectSecond _ _)
    ((windowsProgram N).comp ((plusDiscWsP X S).comp (projectFirst _ _)))
    ((𝐂𝐏).flatLen.comp ((programP (plusRecP X S)).comp (projectFirst _ _))) N (x, t) hDR
    (by rw [Program.comp_run, projectFirst_run]; exact htoks x r root h Δs hΔs)
    (by rw [Program.comp_run, Program.comp_run, projectFirst_run, plusDiscWsP_run X S h, windowsProgram_run])
    (by rw [Program.comp_run, Program.comp_run, projectFirst_run, programP_run, hr, (𝐂𝐏).flatLen_run]; rfl)
    (by rw [projectSecond_run]) hfam hi hp


/-- **The entries of the pruned family of the disc of the root, as a program on the inputs** (Lemma 14.36): with the
readout test `Q` printed by `qP`, the keys printed by `keysP`, and ports of at most `b` items, it prints the entries of
the pruned family, the last first. -/
theorem discEntries_exists (hmc : S.pieces.MapCosts)
    (tree : Program (SIn (plusDataAt X 𝐑 𝐞𝐱)) (Option (TD (plusDataAt X 𝐑 𝐞𝐱) × ℕ)) (sinBits _) (detEvalB _))
    (htree : ∀ (i : ℕ) (t : RTree) (w : ℕ) (ts : List (TokParts (plusDataAt X 𝐑 𝐞𝐱))) (c : SDiscCtx) (m : Letter),
      c.Sound 𝐂 → Backward c.1.program → (𝐊.detached t c.1.program w).src = [m] →
      tree.run (((i, .detached t w), ts), c) =
        (sDetTree 𝐂 c.1.program (discLegCOf (Cp := Cp) X c.1) i (𝐂.side m) t 2 c.2.2.1).map
          fun v => (tdOf 𝐂 c.1.program v.1, v.2))
    (Q : Letter → Bool) (qP : Program Letter Bool PB BB) (hq : ∀ a, qP.run a = Q a)
    (keysP : Program (Input D) (List (List Step × WrapKey)) (InputBits D)
      (listBitEncoding (prodBitEncoding stepsBits wrapKeyBits))) (b : ℕ)
    (hport : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ∀ Δ, Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ →
        ∀ e ∈ discPrunedFamily (readCapLeaf (fun a => Q a = true)) Δ, e.1.port.length ≤ b) :
    ∃ entriesP : Program (Input D) (List (DiscEntry (plusDataAt X 𝐑 𝐞𝐱))) (InputBits D)
        (listBitEncoding (discEntryBits _)),
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ Δ, Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ →
          entriesP.run x =
            (discPrunedFamily (readCapLeaf (fun a => Q a = true)) Δ).reverse.map (discEntryOf (keysP.run x)) := by
  obtain ⟨toksP, htoks⟩ := discRootToks_exists X S hmc tree htree
  refine ⟨entriesGP toksP (plusDiscWsP X S) qP b keysP, ?_⟩
  intro x r root h Δ hΔ
  obtain ⟨-, -, -, -, -, -, -, hrootEq, -⟩ := S.pieces.outcome_spec h
  have hrel := sDiscAt_nodeParts_rel (Cat := 𝐂) (K := 𝐊) (Record.discLeg 𝐂 𝐊 r) r r.rootNode
  rw [hrootEq, hΔ] at hrel
  rw [← hrootEq] at hrel
  obtain ⟨Δs, hΔs, hDR⟩ : ∃ Δs, sDiscAt (sNodeParts 𝐂 𝐊 r.program (Record.discLeg 𝐂 𝐊 r) (r.exprLegs 𝐊)
      (Record.gapPlan 𝐂 𝐊 r)) r r.rootNode = some Δs ∧ DRel 𝐂 r.program Δs Δ := by
    revert hrel
    cases sDiscAt (sNodeParts 𝐂 𝐊 r.program (Record.discLeg 𝐂 𝐊 r) (r.exprLegs 𝐊) (Record.gapPlan 𝐂 𝐊 r)) r
      r.rootNode with
    | none => intro hrel; exact hrel.elim
    | some Δs => intro hrel; exact ⟨Δs, rfl, hrel⟩
  exact entriesGP_run 𝐂 r.program Q toksP (plusDiscWsP X S) qP b keysP hq x hDR (htoks x r root h Δs hΔs)
    (plusDiscWsP_run X S h) (hport x r root h Δ hΔ)

end SymPlGH.Paper.Section14Record
