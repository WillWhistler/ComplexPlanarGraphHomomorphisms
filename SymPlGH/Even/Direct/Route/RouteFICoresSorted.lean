module

public import SymPlGH.Even.Direct.Route.RouteFIPartProgs
public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtBaseP

/-!
# The island cores visited by the walk are listed in the order of their root tokens

Theorem 14.1 and Lemma 14.36 (the programs of the record).

The cores read by the program of the visited island cores on the paired environment are those of `coreDataProgram` on the
environment of the walk, listed in the order of their root tokens (`coreDataProgram_pairwise`); so the start of the part of
a core in the segment of the word tables and its sites are read at its root token (`routeFICoresProgram_pairwise`, the
hypothesis of `coreWtBaseProgram_run_getElem` and `coreWtSitesAtProgram_run_getElem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits)

section Sorted

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  {I : Type} (eI : BitEncoding I)
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool) (ρ₀ σ₀ : H)

/-- **The visited island cores are listed in the order of their root tokens** on the paired environment. -/
theorem routeFICoresProgram_pairwise (e : I × WEnvL Tb Gl R₀ H d) :
    ((routeFICoresProgram Tb LB Gl R₀ H d eI islandTokProgram carriesC ρ₀ σ₀).run e).Pairwise fun x y => x.1 < y.1 := by
  unfold routeFICoresProgram fiCoresProgram
  rw [Program.comp_run, projectSecond_run]
  apply coreDataProgram_pairwise

end Sorted

end SymPlGH.Record.Direct
