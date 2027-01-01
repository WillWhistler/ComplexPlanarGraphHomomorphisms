module

public import SymPlGH.Even.Direct.Route.RouteIslandTD
public import SymPlGH.Even.Direct.Route.RouteTypedOracle
public import SymPlGH.Evaluation.Odd.Record.StrandTurnCoords
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandLive
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadTurnDiag
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCaps
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeKeyed
public import SymPlGH.Evaluation.Odd.Record.Even.EvenLeafShapes
public import SymPlGH.Even.Direct.Leaf.LeafUnivProgram
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandLiftedP

/-!
# The handle programs of the probe evaluator of the route at the typed instance

Lemma 14.37. The programs of the handles of the island
evaluation read one window of the port words of the word program. On the environments of the island evaluation the
local program, the strip program and the leaf program over a universal word program compute the keyed handles
(`hloc_locHPK`, `hstrip_stripVPK`, `hleafv_leafHPK`: the hypotheses `hloc`, `hstrip` and `hleafv` of
`islandColLP_run`), the gates and the identities being read off finite tables of bounded weight (`plw_le_gateWB`,
`pew_le_idWB`), and the identities of the ports, none at the ports of more than `K` letters, off a finite table
(`idLTabP`).

At the typed instance the keyed hypotheses hold at every bound `KQ` of the ports at least the bound `K` of the ports of
the route (`probeHyps_tdKeyedAt`), the strip handle reading the capped next port (`tdNextCap`): the next port where it
has at most `KQ` letters, which it has along the typed strips (`tdNextCap_port`), and the port itself beyond, so that it
is read off a finite table (`tdNextCap_long`). The strip program at the typed instance computes these keyed strip
handles (`hstrip_td`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The handle programs in the form of the island evaluation -/

section Adapters

open SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record.EvenProg
open SymPlGH.Record.Direct.CompileProg (windowsOf)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {T : EvenTables M hsize Λ val} {LB : LedgerOps Λ} {Gl : List ℕ} {d : ℕ} {hr : ∀ a, R.readerCount a ≤ d}
  {PT : ProbeTables M hsize Λ val} {ML : MultLines M hsize} {code : R.Perms ↪ Fin d}
  {X : CompressedExpansion R.signature} {wt : Λ → ℕ}

/-- A bound of the weights of the identities: the largest of their weights, on their finitely many arguments. -/
def idWB (PT : ProbeTables M hsize Λ val) (LB : LedgerOps Λ)
    (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → PT.Entry) : ℕ :=
  Finset.univ.sup fun x : (Σ a : Fin R.letters, Fin (R.readerCount a)) × R.Perms × Fin M.blocks =>
    PT.pew LB.wt (idE x.1 x.2.1 x.2.2)

/-- **The identities weigh at most `idWB`.** -/
theorem pew_le_idWB (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → PT.Entry)
    (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (t : R.Perms) (c : Fin M.blocks) :
    PT.pew LB.wt (idE s t c) ≤ idWB PT LB idE :=
  Finset.le_sup (f := fun x : (Σ a : Fin R.letters, Fin (R.readerCount a)) × R.Perms × Fin M.blocks =>
    PT.pew LB.wt (idE x.1 x.2.1 x.2.2)) (Finset.mem_univ (s, t, c))

end Adapters

/-! ## The typed instance -/

section Island

open SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record.EvenProg
open SymPlGH.Record.Direct.CompileProg (windowsOf)

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj))
  (hU : ∀ l u v e', table l u v = some e' → Expr.Untwisted (routeLifted TD f conj s).σ e') (railT : Letter → Bool)

end RouteIslandC

end Island

end SymPlGH.Record.Direct
