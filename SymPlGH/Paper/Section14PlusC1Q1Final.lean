module

public import SymPlGH.Paper.Section14PlusC1TurnWit
public import SymPlGH.Paper.Section14PlusC1KeyNums
public import SymPlGH.Paper.Section14PlusLeafDescentKey
public import SymPlGH.Paper.Section14PlusDiscSeamFamily
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansLetters

/-!
# The turns of the written-out local tensor printed (proof of Lemma 14.36)

The program of the turns of the annotated tokens of the local tensor written out by `lamP` (`c1LocTurnsP` at
`c1AnnP`) prints the turn coordinates of the local tensor zipped with their carriers, when the words of its leaf tokens
have at most `N` letters (`c1LocTurnsP_eq`): the premise `hLT` of `c1fP_witOn` and the list of the turns of
`c1Q1Order_root`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Record.Direct.CoreProg (wordLens)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

variable {I : Type} {eI : BitEncoding I}
  (lamP : Program I (CExpr (plusRD X (routeTyping X) (concExtra X)).signature) eI compressBits)
  (lensP : Program I (List ℕ) eI (listBitEncoding NB)) (N : ℕ)

/-- **The program of the turns of the written-out local tensor prints its turn coordinates zipped with their
carriers**, when the local tensor printed has an expansion and the words of its leaf tokens have at most `N`
letters. -/
theorem c1LocTurnsP_eq (ws : WordProgram) (y : I) {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    {E : Σ u v, OExpr (plusRD X (routeTyping X) (concExtra X)).signature u v} {ps : List ℕ}
    (hlam : lamP.run y = c) (hlens : lensP.run y = wordLens ws)
    (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws c = some (E, ps))
    (hN : ∀ e ∈ c1LeafTs (ecAnn (coLW (wordLens ws)) c), (wordLens ws).getD e.2.1.2.2.1.1 0 ≤ N) :
    (c1LocTurnsP (c1AnnP X lamP lensP) lensP N).run y =
      (wordCoords ws (plusX X (routeTyping X) (concExtra X)) (plusWp X (routeTyping X) (concExtra X) ws) c).zip
        (hidCarriers X (routeTyping X) (concExtra X) ws c 0) := by
  rw [c1LocTurnsP_run, c1AnnP_run, hlam, hlens, c1LocTurnsB_eq N _ _ hN]
  exact c1LocTurns_eq X (routeTyping X) (concExtra X) ws c hE

/-! ## The letters of `T` at the hidden turns, in the order of the hidden readers -/

section Lj

variable (posP : Program (Input D × ℕ) (List Step) (prodBitEncoding (InputBits D) NB) stepsBits)
  (LTP : Program (Input D × ℕ) (List (ℕ × (ℕ × ℕ))) (prodBitEncoding (InputBits D) NB) (listBitEncoding c1TurnB))
  (colP : Program ((ℕ × ℕ) × (Input D × ℕ)) Bool (prodBitEncoding (prodBitEncoding NB NB)
    (prodBitEncoding (InputBits D) NB)) BB)
  (tlP : Program (Input D × (List Step × ℕ)) (ℕ × ℕ) (prodBitEncoding (InputBits D) (prodBitEncoding stepsBits NB))
    (prodBitEncoding NB NB))

/-- The letter of `T` at the carrier of a local turn of the entry number `t`. -/
def c1TLetP : Program ((ℕ × ℕ) × (Input D × ℕ)) (ℕ × ℕ)
    (prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding (InputBits D) NB)) (prodBitEncoding NB NB) :=
  tlP.comp (((projectFirst (InputBits D) NB).comp (projectSecond _ _)).fanout
    ((posP.comp (projectSecond _ _)).fanout ((projectFirst NB NB).comp (projectFirst _ _))))

theorem c1TLetP_run (z : ℕ × ℕ) (y : Input D × ℕ) :
    (c1TLetP posP tlP).run (z, y) = tlP.run (y.1, (posP.run y, z.1)) := by
  simp [c1TLetP]

/-- **The letters of `T` at the hidden turns of the entry number `t`**, in the order of the hidden readers kept (the
list of the letters read by the program of the keys of the hidden turns). -/
def c1LjP : Program (Input D × ℕ) (List (ℕ × ℕ)) (prodBitEncoding (InputBits D) NB)
    (listBitEncoding (prodBitEncoding NB NB)) :=
  c1Q1LP LTP colP (c1TLetP posP tlP)

theorem c1LjP_run (y : Input D × ℕ) :
    (c1LjP posP LTP colP tlP).run y =
      c1Q1L (fun z => colP.run (z, y)) (fun z => tlP.run (y.1, (posP.run y, z.1))) (LTP.run y) := by
  simp only [c1LjP, c1Q1LP_run, c1TLetP_run]

end Lj

/-! ## The letters of `T` at the cups of the hidden turns lie on labelled runs -/

section Run

variable {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X}
  (H : Section14ConcreteParts X Cp W)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐂" => concreteCat X
local notation "𝐊" => recordKit X Cp.tagPeriod

/-- **A letter off the colour of a cup of `T` at a node of the program lies on a labelled run** (the premise `hlabR`
of `c1fP_witOn`): it is the letter of an occurrence of a labelled leaf (`leafKeyP_spec`). -/
theorem c1TLet_labRun {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {ℓ : ℕ × ℕ} {w : ℕ} {bb : Bool} {a : Letter}
    (hcup : (ℓ.1, CExpr.cup (w, bb)) ∈ leavesFrom (runText X Cp r) 0) (hwn : w < (𝐂).n0 r.program)
    (ha : (portWordAt (runWs X Cp r) (w, bb))[ℓ.2]? = some a) (hcol : (𝐂).isColour a = false) :
    Record.labRun 𝐂 𝐊 r ℓ := by
  obtain ⟨-, -, hlab, hx, hld, hbl⟩ := leafKeyP_spec X H.concrete h hcup hwn ha hcol
  obtain ⟨c, o, hnode, -⟩ := hlab
  have hlen := length_word_of_letter ⟨c, o, hnode⟩
  have hr := labRun_block hx (p := 0) (by omega) hld
  have hbl' : blockLetter (Record.tws 𝐂 𝐊 r) ((leafKeyP X H.concrete).run (x, ℓ.1, ℓ.2)).1
      (Record.occOf 𝐂 𝐊 r ((leafKeyP X H.concrete).run (x, ℓ.1, ℓ.2)).2) 0 = (ℓ.1, ℓ.2) := hbl
  rw [hbl'] at hr
  exact hr

/-- **The position of an entry of the family of the disc with seams of the root, as a program on the input and its
index** (the premise `hpos` of `c1fP_witOn`). -/
theorem c1PosP_exists :
    ∃ posP : Program (Input D × ℕ) (List Step) (prodBitEncoding (InputBits D) NB) stepsBits,
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
          ∀ {t : ℕ} {e : Disc Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))) ×
            List Step}, tD.Δ.family[t]? = some e → posP.run (x, t) = e.2 := by
  obtain ⟨pp, hpp⟩ := plusFamilyPositionsS_exists X H
  refine ⟨SymPlGH.Evaluation.Odd.Record.EvenProg.getDP (projectSecond (InputBits D) NB)
    (pp.comp (projectFirst (InputBits D) NB)) [], ?_⟩
  intro x r root h tD hΔ t e he
  have hd : plusRunDisc' X H.concrete (plusSeamCands X) x = tD.Δ :=
    Option.some.inj ((plusRunDisc'_at_run X H h).symm.trans hΔ)
  simp only [SymPlGH.Evaluation.Odd.Record.EvenProg.getDP_run, Program.comp_run, projectFirst_run,
    projectSecond_run, hpp x r root h, hd]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, he]
  rfl

end Run

end SymPlGH.Paper.Section14Record
