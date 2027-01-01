module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreBlockAssembly
public import SymPlGH.Even.Direct.RouteCore.RouteCoreShapes
public import SymPlGH.Even.Direct.Route.RouteFoldInputsOf
public import SymPlGH.Even.Direct.Route.RouteTokenFields

/-!
# The programs of the data of the blocks of the island cores on the paired environment

Lemma 14.36 (at an island core: the nested fold of the island cores), Lemmas 14.36 and 14.37 (the
word nodes read the oracle in the order of
their tokens), at the lifts of the letters (Section 14).

The programs of the data of the blocks of the nested folds (`coreBlockProgsOf`) are read on the environment of the walk
at the lifts paired with the context, the kind of the node at a token read on the environment (`routeKindP`). On the
environment of an expression:

* the offsets of the word nodes grow strictly after every word token (`routeEnvOff_lt`), and an outer identity and a
  word subdivision start with a word token (`routeWord_first`): the premises of the word tables at the token of their
  offset;
* the programs read the data of the blocks at every subterm of the enlarged root of every island core
  (`routeCoreBlockProgs_spec`), when the programs of the tensor products read the pairs of directions there.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits SubAt)

/-! ## The word tokens and the offsets -/

section Words

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Fintype H] [DecidableEq H] (d : ℕ)

variable [Group H] {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion R₀.signature} {letterP : Program (ℕ × Bool) ℕ PB NB}
  {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d} {d₀ : ℕ}
  {code₀ : R₀.Perms ↪ Fin d₀} {c : CExpr R₀.signature} {P₀ : DecoProgram} {y : List (Fin d)}
  {b : EvenProg.TDBase Tb Gl} {e : WEnvL Tb Gl R₀ H d}

end Words

/-! ## The programs on the paired environment -/

section Spec

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀) (locLP stripLP leafLP : Program ℕ Bool NB BB) {I : Type} (eI : BitEncoding I)
  {A : Type} (eA : BitEncoding A)
  (toksP : Program (I × WEnvL Tb Gl R₀ H d) (List A) (prodBitEncoding eI (wenvLBits Tb LB Gl R₀ H d))
    (listBitEncoding eA))
  (tagP startP offP : Program ((I × WEnvL Tb Gl R₀ H d) × ℕ) ℕ
    (prodBitEncoding (prodBitEncoding eI (wenvLBits Tb LB Gl R₀ H d)) NB) NB)
  (islP : Program ((I × WEnvL Tb Gl R₀ H d) × ℕ) Bool
    (prodBitEncoding (prodBitEncoding eI (wenvLBits Tb LB Gl R₀ H d)) NB) BB)
  (inPtP outPtP : Program ((I × WEnvL Tb Gl R₀ H d) × ℕ) H
    (prodBitEncoding (prodBitEncoding eI (wenvLBits Tb LB Gl R₀ H d)) NB) (liftBits H))
  (coreP : Program ((I × WEnvL Tb Gl R₀ H d) × ℕ) Bool
    (prodBitEncoding (prodBitEncoding eI (wenvLBits Tb LB Gl R₀ H d)) NB) BB) (ρ₀ σ₀ : H)
  (islCP : Program ((I × WEnvL Tb Gl R₀ H d) × ℕ) Bool
    (prodBitEncoding (prodBitEncoding eI (wenvLBits Tb LB Gl R₀ H d)) NB) BB) (nb nP nC : ℕ)
  (Kp : CoreKeyedProgs (prodBitEncoding eI (wenvLBits Tb LB Gl R₀ H d)) H nb nP nC)
  (β₀P : Program (I × WEnvL Tb Gl R₀ H d) ℕ (prodBitEncoding eI (wenvLBits Tb LB Gl R₀ H d)) NB)
  (wordTP : Program ((I × WEnvL Tb Gl R₀ H d) × ℕ) Bool
    (prodBitEncoding (prodBitEncoding eI (wenvLBits Tb LB Gl R₀ H d)) NB) BB)

/-- **The programs of the data of the blocks of the island cores on the paired environment** (Lemma 14.36):
`coreBlockProgsOf` with the kinds of the nodes read on the environment (`routeKindP`). -/
abbrev routeCoreBlockProgs : CoreBlockProgs (I × WEnvL Tb Gl R₀ H d) (prodBitEncoding eI (wenvLBits Tb LB Gl R₀ H d)) H
    nb nP nC :=
  coreBlockProgsOf (prodBitEncoding eI (wenvLBits Tb LB Gl R₀ H d)) eA toksP tagP startP offP islP inPtP outPtP coreP
    ρ₀ σ₀ islCP nb nP nC Kp
    (pairProgProgram eI (wenvLBits Tb LB Gl R₀ H d) (EvenProg.routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP)) β₀P
    wordTP

/-- **On the environment of an expression the programs read the data of the blocks at every subterm of the enlarged
root of an island core** (Lemma 14.36; the hypothesis `hspec` of the segments of the cores): the kinds by
`routeKindP_kind`, the data at the core of the tokens (`coreBlockProgsOf_spec`), and the pairs of directions of the
tensor products by the programs of the tensor products (`htP`, `htD`). -/
theorem routeCoreBlockProgs_spec {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms}
    {X : CompressedExpansion R₀.signature} {letterP : Program (ℕ × Bool) ℕ PB NB}
    {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d} {c : CExpr R₀.signature}
    {P₀ : DecoProgram} {y : List (Fin d)} {b : EvenProg.TDBase Tb Gl} {e : WEnvL Tb Gl R₀ H d}
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e) (x : I)
    {localL stripL leafL : ℕ → Bool} (hlocL : ∀ l, locLP.run l = localL l) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hleafL : ∀ l, leafLP.run l = leafL l)
    (tensPairs : CExpr R₀.signature → ℕ → H → H → List (Fin nP × Fin nP))
    (tensDir : CExpr R₀.signature → ℕ → H → H → Fin nP → List (Fin nP × Fin nP))
    (cl U : CExpr R₀.signature) (q v : ℕ) (hU : SubAt c 0 0 (.comp cl U) q v)
    (htP : ∀ s q' v', SubAt U (q + cl.tokens.length) (v + nVars cl) s q' v' →
      coreKind localL stripL leafL s = .tensor → ∀ (ρ σ : H),
      Kp.tensPairsK.run ((x, e), (EvenProg.rootAt q' s, offP.run ((x, e), q'), ρ, σ)) =
        tensPairs s (offP.run ((x, e), q')) ρ σ)
    (htD : ∀ s q' v', SubAt U (q + cl.tokens.length) (v + nVars cl) s q' v' →
      coreKind localL stripL leafL s = .tensor → ∀ (ρ σ : H) r,
      Kp.tensDirK.run ((x, e), ((EvenProg.rootAt q' s, offP.run ((x, e), q'), ρ, σ), r)) =
        tensDir s (offP.run ((x, e), q')) ρ σ r) :
    (routeCoreBlockProgs Tb LB Gl R₀ H d code₀ locLP stripLP leafLP eI eA toksP tagP startP offP islP inPtP outPtP
      coreP ρ₀ σ₀ islCP nb nP nC Kp β₀P wordTP).Spec offP localL stripL leafL
      (Kp.lSupG (coreTokProgram _ eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
        (coreLiftProgram _ eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀) (x, e))
      (Kp.lDirG (coreTokProgram _ eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
        (coreLiftProgram _ eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀) (x, e))
      (Kp.lOutG (coreTokProgram _ eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
        (coreLiftProgram _ eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀) (x, e))
      (Kp.idIdxG (coreTokProgram _ eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
        (coreLiftProgram _ eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀) (tokOfOffProgram _ eA toksP offP wordTP) (x, e))
      (Kp.locSupG (coreTokProgram _ eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
        (coreLiftProgram _ eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
        (tokOfBlockGP _ eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC β₀P) (x, e))
      (Kp.locDirG (coreTokProgram _ eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
        (coreLiftProgram _ eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
        (tokOfBlockGP _ eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC β₀P) (x, e))
      (Kp.wtIdxG (coreTokProgram _ eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
        (coreLiftProgram _ eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀) (tokOfOffProgram _ eA toksP offP wordTP) (x, e))
      (Kp.sLabG (coreTokProgram _ eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
        (coreLiftProgram _ eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
        (tokOfBlockGP _ eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC β₀P) (x, e))
      tensPairs tensDir (x, e) U (q + cl.tokens.length) (v + nVars cl) := by
  refine coreBlockProgsOf_spec _ eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC Kp _ β₀P wordTP
    (x, e) localL stripL leafL tensPairs tensDir U _ _ (fun s q' v' hs => ?_) htP htD
  rw [pairProgProgram_run]
  exact EvenProg.routeKindP_kind he hlocL hstripL hleafL (SubAt.compR hU) s q' v' hs

end Spec

end SymPlGH.Record.Direct
