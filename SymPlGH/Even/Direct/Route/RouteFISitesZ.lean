module

public import SymPlGH.Even.Direct.Route.RouteFIPrograms

/-!
# The word subdivisions of the island cores without letters, on the paired environment

See Lemma 14.36 (at a word subdivision the strip coupons enter the fold through the diagonal of their
turns, not through letters of their keys).

The word subdivisions of the visited cores are listed by `coreStripSitesProgram` on the environment of the walk paired with
the context (`routeFISitesZP`), with no letter at any subdivision and the first node as the word of every subdivision.
So the listing is `coreStripSitesProgram` at its own programs (`routeFISitesZP_run`), no subdivision has letters
(`routeFISitesZP_mAt`), and the word of every subdivision is a node of every program with a node
(`routeFISitesZP_jb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits)

section Sites

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  {I : Type} (eI : BitEncoding I) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀) (locLP stripLP leafLP : Program ℕ Bool NB BB)
  (islCP : Program (WEnvL Tb Gl R₀ H d × ℕ) Bool (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) BB)

set_option hygiene false in
/-- The encoding of the paired environments. -/
local notation "PB2" => prodBitEncoding eI (wenvLBits Tb LB Gl R₀ H d)

end Sites

end SymPlGH.Record.Direct
