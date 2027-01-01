module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripOffsets
public import SymPlGH.Even.Direct.Route.RouteFIPrograms
public import SymPlGH.Even.Direct.Route.RouteFoldInputsOf

/-!
# The programs of the environment read by the parts of the further definitions of the fold

Lemmas 14.36 and 14.37, at the lifts of the
letters (Lemma 14.24).

The parts of the further definitions of the fold are programs of the environment of the walk at the lifts paired with
the context. The data they read at the tokens are read on the environment alone (`pairProgProgram`, `pairSndProgram`, the second
projection): the offsets of the word nodes before the subterms (`routeFIOffAtProgram`), the place offsets, the far and the
dual places of the readings of the word subdivisions (`routeFIYoffProgram`, `routeFIFarProgram`, `routeFIDualProgram`), the frames of
the tokens (`routeFIFrameProgram`), the island cores visited by the walk (`routeFICoresProgram`), the word subdivisions of a core
with the first port of their tables (`routeFISitesP`, `routeFIJbP`) and their readings (`routeFIDescsProgram`). On the
environment of a context paired with it the readings of the word subdivisions are those read off the context
(`routeFIDescsP_pair`, `fiStripOffProgram`): the readings of the strips among the read descriptors of the island cores.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits)

section Parts

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (act : H → RT.Perms → RT.Perms) {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d)))
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) {d₀ : ℕ}
  (code₀ : R₀.Perms ↪ Fin d₀)
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool) (locLP stripLP leafLP : Program ℕ Bool NB BB) (ρ₀ σ₀ : H)
  (islCP : Program (WEnvL Tb Gl R₀ H d × ℕ) Bool (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) BB)
  {Ξ : Type} (eΞ : BitEncoding Ξ) (ξS : Ξ) (B : ℕ)
  (turnLP : Program (WEnvL Tb Gl R₀ H d × ℕ) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) NB)

set_option hygiene false in
/-- The environments of the walk at the lifts. -/
local notation "EL" => WEnvL Tb Gl R₀ H d

set_option hygiene false in
/-- The encoding of the environments of the walk at the lifts. -/
local notation "ELB" => wenvLBits Tb LB Gl R₀ H d

set_option hygiene false in
/-- The environment of the walk at the lifts of a context, as a program. -/
local notation "𝔼" => routeWalkEnvP Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code code₀

/-- **The offset of the word nodes before the subterm at a token**, on the paired environment. -/
abbrev routeFIOffAtProgram : Program ((I × EL) × ℕ) ℕ (prodBitEncoding (prodBitEncoding eI ELB) NB) NB :=
  pairProgProgram eI ELB (fiOffAtProgram Tb LB Gl R₀ H d)

/-- **The place offset of the readings of a word subdivision at a token** (`yoffSP`), on the paired environment. -/
abbrev routeFIYoffProgram : Program ((I × EL) × ℕ) ℕ (prodBitEncoding (prodBitEncoding eI ELB) NB) NB :=
  pairProgProgram eI ELB (yoffSP Tb LB Gl R₀ H d B)

/-- **The place of a far letter** (`stripFarProgram`), on the paired environment. -/
abbrev routeFIFarProgram : Program ((I × EL) × (ℕ × ℕ)) ℕ (prodBitEncoding (prodBitEncoding eI ELB) (prodBitEncoding NB NB))
    NB :=
  pairProgProgram eI ELB (stripFarProgram Tb LB Gl R₀ H d)

/-- **The place of the dual letter of a far letter** (`stripDualProgram`), on the paired environment. -/
abbrev routeFIDualProgram : Program ((I × EL) × (ℕ × ℕ)) ℕ (prodBitEncoding (prodBitEncoding eI ELB) (prodBitEncoding NB NB))
    NB :=
  pairProgProgram eI ELB (stripDualProgram Tb LB Gl R₀ H d turnLP)

/-- **The frame of a token** (`fiFrameP`), on the paired environment. -/
abbrev routeFIFrameProgram : Program ((I × EL) × ℕ) (ℕ × ℕ × H × H) (prodBitEncoding (prodBitEncoding eI ELB) NB)
    (tokFrameBits (liftBits H)) :=
  pairProgProgram eI ELB (fiFrameP Tb LB Gl R₀ H d islandTokProgram carriesC ρ₀ σ₀)

/-- **The island cores visited by the walk** (`fiCoresProgram`), on the paired environment. -/
abbrev routeFICoresProgram : Program (I × EL) (List (ℕ × ℕ × ℕ × H)) (prodBitEncoding eI ELB)
    (listBitEncoding (coreDataBits H)) :=
  (fiCoresProgram Tb LB Gl R₀ H d islandTokProgram carriesC ρ₀ σ₀).comp (projectSecond eI ELB)

/-- **The readings of the word subdivisions of the visited cores** (`fiDescsProgram` at the place offsets `yoffSP`, the far
letters `stripKsProgram` and the places `stripFarProgram`, `stripDualProgram`), on the paired environment. -/
abbrev routeFIDescsProgram : Program (I × EL) (List (ℕ × ℕ × (Ξ × Option ℕ))) (prodBitEncoding eI ELB)
    (listBitEncoding (stripDescBits eΞ)) :=
  (fiDescsProgram Tb LB Gl R₀ H d islandTokProgram carriesC code₀ locLP stripLP leafLP ρ₀ σ₀ islCP
    (stripKsProgram Tb LB Gl R₀ H d B turnLP) eΞ ξS (yoffSP Tb LB Gl R₀ H d B) (stripFarProgram Tb LB Gl R₀ H d)
    (stripDualProgram Tb LB Gl R₀ H d turnLP)).comp (projectSecond eI ELB)

end Parts

end SymPlGH.Record.Direct
