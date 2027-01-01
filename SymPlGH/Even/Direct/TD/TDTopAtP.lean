module

public import SymPlGH.Even.Direct.TD.TDVisitFrames

/-!
# The top label of the subterm at a token of the text at a right lift, as a program

Lemma 14.36 (the top labels of the visits, read at a complete assignment), Lemma 14.37, at the lifts
of the letters (Lemmas 14.24 and 14.34).

On the environment of the walk at the lifts read off an input and a tuple (`envLP`), the record at the lifts at the
root token of a subterm gives its top label at every right lift (`liftRecAt_root`). So the program `tdTopAtP` returns,
at the root token of a subterm whose variables start at `v` and a right lift `ρ`, the top label of the subterm on its
part of the tuple at `ρ` (`tdTopAtProgram_run`); at the root of the expression and the lift `1` this is `tdRootTopP`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits SubAt)

section TopAt

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (act : H → RT.Perms → RT.Perms)
  {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d)))
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) {d₀ : ℕ}
  (code₀ : R₀.Perms ↪ Fin d₀)

/-- **The top label of the subterm at a token at a right lift, as a program** (Lemma 14.34): on the environment of
the walk at the lifts, the record at the lifts at the token, read at the lift. -/
def tdTopAtP : Program ((I × List (Fin d)) × (ℕ × H)) RT.Perms
    (prodBitEncoding (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (prodBitEncoding NB (liftBits H)))
    EvenProg.permsBits :=
  let e : Program _ (WEnvL Tb Gl R₀ H d)
      (prodBitEncoding (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (prodBitEncoding NB (liftBits H)))
      (wenvLBits Tb LB Gl R₀ H d) :=
    ((EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).comp envInP).comp (projectFirst _ _)
  (EvenProg.liftTopProgram (EvenProg.elLRecs Tb LB Gl R₀ H d)).comp (e.fanout (projectSecond _ _))

/-- **The program of the top label at a token returns the top label of the subterm there** on its part of the tuple
at the lift (`topCL`), on an input whose expression, decorated program and base are read off by `envInP`. -/
theorem tdTopAtProgram_run (x : I) (y : List (Fin d)) (c : CExpr R₀.signature) (P₀ : DecoProgram)
    (b : EvenProg.TDBase Tb Gl) (henv : envInP.run (x, y) = (((c, P₀), y), b)) {s : CExpr R₀.signature} {q v : ℕ}
    (hs : SubAt c 0 0 s q v) (ρ : H) :
    (tdTopAtP Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code code₀).run ((x, y), (EvenProg.rootAt q s, ρ)) =
      topCL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀)) s (y.drop v)
        ρ := by
  simp only [tdTopAtP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    EvenProg.liftTopProgram_run, EvenProg.elLRecs_run, henv, EvenProg.envLP_run]
  rw [EvenProg.liftRecAt_root T X (eraseDecorated P₀) code act y c hs]
  simp [EvenProg.liftRecOf]

end TopAt

end SymPlGH.Record.Direct
