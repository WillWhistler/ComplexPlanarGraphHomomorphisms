module

public import SymPlGH.Paper.Section14PlusC1Q1DescLeaf
public import SymPlGH.Paper.Section14PlusLeafDescentKey
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsNames

/-!
# The entries of the hidden turns of an entry of Rule 1 at the leaves of their letters, as programs (Lemma 14.47,
Lemma 14.36)

From the input and a letter `(oT, j)` of a cup of the text, the key of the labelled leaf of the letter and its
occurrence (`leafKeyP`: the descent `leafDescP` from the node of the cup at the position of `j`, with the own occurrence
of the cup) together with the variable at the start of the run of that leaf (`plusStartVarP`) is the entry `c1Q1Desc` of
the letter (`c1Q1DescP`, `c1Q1DescP_run`); over a list of letters, the list of the entries (`c1Q1DescLP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.MovingNames
  SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Section14Composite
  SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Record.Direct.CoreProg (wordLens mapWithProgram mapWithProgram_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

/-- The encoding of the input with a letter. -/
local notation "𝐈𝐋" => prodBitEncoding (InputBits D) (prodBitEncoding NB NB)

/-- **The entry of the leaf of a letter of a cup, as a program**: the key of the leaf and its occurrence
(`leafKeyP`) with the variable at the start of the run of the leaf (`plusStartVarP`). -/
def c1Q1DescP : Program (Input D × (ℕ × ℕ)) ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ) 𝐈𝐋 (prodBitEncoding OccB NB) :=
  (leafKeyP X S).fanout ((plusStartVarP X S).comp ((projectFirst (InputBits D) (prodBitEncoding NB NB)).fanout
    ((projectFirst NB _).comp (leafKeyP X S))))

set_option maxHeartbeats 2000000 in
/-- **The run of the entry program** (Lemma 14.47): at an outcome of the run, at a cup of the text at the leaf `oT` on
the node `w` read as `b`, the entry program at `(oT, j)` is the entry `c1Q1Desc` of the node `w` at the own occurrence
of the cup and the position of `j`. -/
theorem c1Q1DescP_run {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    {oT w j : ℕ} {b : Bool} (hcup : (oT, CExpr.cup (w, b)) ∈ leavesFrom (runText X Cp r) 0) :
    (c1Q1DescP X S).run (x, (oT, j)) =
      c1Q1Desc X Cp r ((w, c1OwnOcc oT b), cupPos ((runWs X Cp r).word w).length j b) := by
  have hk := leafKeyP_run X S h (j := j) hcup
  simp only [c1Q1DescP, Program.fanout_run, Program.comp_run, projectFirst_run, hk, plusStartVarP_run X S h]
  simp only [c1Q1Desc, c1Q1DescW, List.append_nil]
  rfl

/-- **The entries of a list of letters of cups, as a program.** -/
def c1Q1DescLP (ljP : Program (Input D) (List (ℕ × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding NB NB))) :
    Program (Input D) (List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding OccB NB)) :=
  mapWithProgram ljP ((c1Q1DescP X S).comp ((projectSecond (prodBitEncoding NB NB) (InputBits D)).fanout
    (projectFirst (prodBitEncoding NB NB) (InputBits D))))

theorem c1Q1DescLP_run (ljP : Program (Input D) (List (ℕ × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding NB NB)))
    (x : Input D) : (c1Q1DescLP X S ljP).run x = (ljP.run x).map fun e => (c1Q1DescP X S).run (x, e) := by
  simp only [c1Q1DescLP, mapWithProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run]

/-- **The entries of a list of letters of cups** (Lemma 14.47): at an outcome of the run, when every letter `(oT, j)`
listed is a letter of a cup of the text at the leaf `oT` on the node `cw oT` read as `cb oT`, the list printed is the
list of the entries `c1Q1Desc` of the letters. -/
theorem c1Q1DescLP_eq {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (ljP : Program (Input D) (List (ℕ × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding NB NB)))
    (cw : ℕ → ℕ) (cb : ℕ → Bool)
    (hcup : ∀ e ∈ ljP.run x, (e.1, CExpr.cup (cw e.1, cb e.1)) ∈ leavesFrom (runText X Cp r) 0) :
    (c1Q1DescLP X S ljP).run x = (ljP.run x).map fun e =>
      c1Q1Desc X Cp r ((cw e.1, c1OwnOcc e.1 (cb e.1)), cupPos ((runWs X Cp r).word (cw e.1)).length e.2 (cb e.1)) := by
  rw [c1Q1DescLP_run]
  refine List.map_congr_left ?_
  rintro ⟨oT, j⟩ he
  exact c1Q1DescP_run X S h (j := j) (hcup (oT, j) he)

end SymPlGH.Paper.Section14Record
