module

public import SymPlGH.Even.Direct.Route.RouteBaseOracle

/-!
# The cap of the environment of an entry bounds the cut of a typed term

Lemma 14.37. An environment equal to one whose base context carries a typed program
`P` has the cap `20 · (size + K1) + 6` at least `6 |P| + 3` (`cutCap_le_envL_of_eq`, from `cutCap_le_envL`): the bound
`hKn` of the open facts of a context, at the environment of an entry and the context of its visit frames.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr DecoProgram)

namespace EvenProg

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (Tb : EvenTables M hsize Λ val) (Gl : List ℕ) {LB : LedgerOps Λ} {R₀ : RecordDatum L} {H : Type} [Group H]
  [Fintype H] [DecidableEq H] {d : ℕ}

/-- **The cut of a typed term fits the cap of an environment equal to one carrying the typed program** (the bound
`hKn` of the visit frames, Lemma 14.37): `cutCap_le_envL` transported along the equation. -/
theorem cutCap_le_envL_of_eq {e₀ e : WEnvL Tb Gl R₀ H d} (he : e₀ = e) {P : DecoProgram} {lens : List ℕ}
    {vals : List RT.Perms} (hctx : e.2.2.1.1.1 = (P, lens, vals)) (K1 : ℕ) :
    6 * P.length + 3 ≤ 20 * ((wenvLBits Tb LB Gl R₀ H d).size e₀ + K1) + 6 := by
  rw [he]
  exact cutCap_le_envL Tb Gl e hctx K1

end EvenProg

end SymPlGH.Evaluation.Odd.Record
