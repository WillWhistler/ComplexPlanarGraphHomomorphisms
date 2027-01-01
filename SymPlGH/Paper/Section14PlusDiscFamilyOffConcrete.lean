module

public import SymPlGH.Paper.Section14PlusDiscFamilyOffOps
public import SymPlGH.Paper.Section14PlusDiscCOffProg

/-! Position and arity programs directly on the symbolic tokens (Lemma 14.36). -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run
  entProgram entProgram_run inProgram inProgram_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {P : PlusData} {I : Type} {eI : BitEncoding I}
  (lensP : Program I (List ℕ) eI LNB)
  (toksP : Program I (List (DTok P)) eI (dtoksBits P))

def coSIdP : Program (List SItem × I) ℕ (prodBitEncoding swBits eI) NB :=
  coIdArP (wlenP (inProgram lensP) (entProgram swBits))

def coSCupP : Program (List SItem × I) ℕ (prodBitEncoding swBits eI) NB :=
  coCupArP (wlenP (inProgram lensP) (entProgram swBits))

def coSAtomP : Program ((Option (SPiece P) × Bool) × I) ℕ
    (prodBitEncoding (prodBitEncoding (optionBitEncoding (spieceBits P)) BB) eI) NB :=
  coAtomArP (inProgram lensP) ((projectFirst _ BB).comp (entProgram _))

/-- No annotation of the disc is needed. The second projections of the
input to the generic token program are all dummy Booleans. -/
def coSOpsP : Program I (List COffOp) eI (listBitEncoding coOpB) :=
  coOpsP (coSIdP lensP) (coSIdP lensP) (coSCupP lensP) (coSAtomP lensP)
    toksP (mapWithProgram toksP (constant _ BB false))

theorem coSOpsP_run (x : I) : (coSOpsP lensP toksP).run x = coSOps (lensP.run x) (toksP.run x) := by
  simp only [coSOpsP, coOpsP_run, coSIdP, coSCupP, coSAtomP, coIdArP_run, coCupArP_run,
    coAtomArP_run, wlenP_run, inProgram_run, entProgram_run, Program.comp_run, projectFirst_run,
    mapWithProgram_run, constant_run]
  exact (coSOps_bits _ _ _ (List.length_map _).symm).symm

def coSFrameP : Program I COffFrame eI coFrameB :=
  getDP (natProgram 0) (coFoldP.comp (coSOpsP lensP toksP)) coNil

theorem coSFrameP_run (x : I) :
    (coSFrameP lensP toksP).run x = ((coSOps (lensP.run x) (toksP.run x)).foldl coStep []).headD coNil := by
  rw [coSFrameP, getDP_run, natProgram_run, Program.comp_run, coFoldP_run, coSOpsP_run]
  cases (coSOps (lensP.run x) (toksP.run x)).foldl coStep [] <;> rfl

def coSPosP (pP : Program I (List Step) eI stepsBits) :
    Program I (Option (ℕ × ℕ)) eI (optionBitEncoding (prodBitEncoding NB NB)) :=
  coLookP pP (coSFrameP lensP toksP)

def coSArP : Program I ℕ eI NB := (projectFirst NB _).comp (coSFrameP lensP toksP)

variable {Cat : PlusCatalogue P} {ws : WordProgram} {X : CompressedExpansion P.R.signature}
  {d : SDisc P} {Δ : Disc Letter (Section14Composite.Piece P)}
  {E : Σ u v, Expr P.R.signature u v} {ps : List ℕ}
  (x : I) (hw : EcLeafW (coLW (wordLens (Cat.plusProgram ws))) X (Cat.plusProgram ws))
  (h : Cat.WordsListed ws) (hr : DRel Cat ws d Δ)
  (he : CExpr.expandVars X (Cat.plusProgram ws) (flatten Cat ws (Δ.term (plusKinds Cat ws))) = some (E, ps))
  (hl : lensP.run x = wordLens (Cat.plusProgram ws)) (ht : toksP.run x = Disc.stoks Cat ws d)
include hw h hr he hl ht

theorem coSPosP_run (pP : Program I (List Step) eI stepsBits) :
    (coSPosP lensP toksP pP).run x =
      ((Δ.term (plusKinds Cat ws)).sub (pP.run x)).map fun _ =>
        (offAt E.2.2 (pP.run x), subArity E.2.2 (pP.run x)) := by
  rw [coSPosP, coLookP_run, coSFrameP_run, ht, hl]
  exact coSOps_look hw h d Δ hr he _

theorem coSArP_run : (coSArP lensP toksP).run x = Expr.arity E.2.2 := by
  rw [coSArP, Program.comp_run, projectFirst_run, coSFrameP_run, ht, hl, coSOps_disc h d Δ hr,
    coDOps_run, List.headD_cons]
  exact coFr_arity_ecAr hw _ he

end SymPlGH.Paper.Section14Record
