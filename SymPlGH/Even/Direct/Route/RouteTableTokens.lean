module

public import SymPlGH.Even.Direct.Route.RouteTokenFields
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLeafOK

/-!
# The token of a table entry of the walk on the environment of an input

Lemma 14.36 (the case of a box of the fixed list at the transports: a transport is recognised at its root token by the
tag of a
table and the transport label), (Lemma 14.37).

On the environment of the walk at the lifts of an input (`routeWalkEnvP`), at the root token of a table entry of the
expression, the token is the token of the table entry: the tag `2`, its label and its ports
(`routeWalkEnv_tokAt_table`). The tokens of the environment are those of the expression (`EvenProg.envLP_run`), and
the root token of a subterm is its last token (`EvenProg.tokAt_root_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits SubAt)

section Tokens

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}
  {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms} {I : Type} {eI : BitEncoding I}
  {envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d))}
  {X : CompressedExpansion R₀.signature} {letterP : Program (ℕ × Bool) ℕ PB NB}
  {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d} {d₀ : ℕ}
  {code₀ : R₀.Perms ↪ Fin d₀}

/-- **The root token of a table entry on the environment of an input is the token of the entry** (Lemma 14.36): the tag
`2`, the label and the ports of the entry. -/
theorem routeWalkEnv_tokAt_table (x : I) {c : CExpr R₀.signature} {P₀ : DecoProgram} {b : EvenProg.TDBase Tb Gl}
    (henv : envInP.run (x, []) = (((c, P₀), []), b)) {l : ℕ} {p p' : ℕ × Bool} {q v : ℕ}
    (hs : SubAt c 0 0 (.table l p p') q v) :
    EvenProg.tokAt ((routeWalkEnvP Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code code₀).run x).1.1.1
        (EvenProg.rootAt q (CExpr.table (S := R₀.signature) l p p')) = (2, l, p, p') := by
  rw [routeWalkEnvProgram_run Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code code₀ x c P₀ b henv,
    EvenProg.envLP_run]
  exact EvenProg.tokAt_root_eq hs

end Tokens

end SymPlGH.Record.Direct
