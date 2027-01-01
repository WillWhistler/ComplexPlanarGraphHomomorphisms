module

public import SymPlGH.Even.Direct.Route.RouteProbePrograms

/-!
# The local matrices of the gates of the transports among the tables of the route

For Lemma 14.37: a transport with its current arguments read at two bounded ends is a bent strip, the dual of its
travelling word bent out; the transition tables of the letter updates; at the typed datum of the route the cup and
strip
updates, cached by key, are bounded by fixed finite tables.

The gates of the transports of the states (`routeGate`, at a typed letter and a state) depend with their words on the
letter and the state only through their key (`routeGateSigOfKey_key`). Listed over the finitely many keys they form a
family `routeGateFam` of further local maps of the tables of the route (`RouteIslandC.RouteLedgerTablesG`). When the
local representatives of the tables contain the local matrices of its members at every labelling and twist, one entry
represents the local matrix of the gate at every consistent labelling, at every typed letter whose untyped letter is
the canonical letter of a letter with natural transports (`routeGateE_cover`): the gate is then forced
(`forced_trGate`), so it has one consistent labelling (`forced_unique`), at which its local matrix is a representative.
This is the hypothesis of the entry of the gate (`routeGateE_rep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Cover

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1) (hct : ∀ x m, cur m → cur (routeTr κ x m))
  (hm₀ : cur m₀)

/-- **The gates of the transports of the states with their words, listed over the keys** of the typed letters and
the states (Lemma 14.37). -/
def routeGateFam (i : Fin (routeLetterKeys V κ.names).length) : Σ u v, OExpr (TD.datum f conj).signature u v :=
  routeGateSigOfKey TD H s hTC f conj mate hcs hct hm₀ ((routeLetterKeys V κ.names).get i)

/-- **The gate of the transport at a typed letter and a state is a member of the family.** -/
theorem routeGate_mem_fam (y : Letter) (M : ℕ) :
    ∃ i, routeGateFam TD H s hTC f conj mate hcs hct hm₀ i =
      ⟨_, _, routeGate TD H s hTC f conj mate hcs hct hm₀ y M⟩ := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (routeLetterKey_mem (V := V) κ.names cur m₀ y M)
  exact ⟨i, by rw [routeGateFam, hi, routeGateSigOfKey_key]⟩

/-- **One entry of the tables represents the local matrix of the gate of a transport at every consistent labelling**
(Lemma 14.37; the hypothesis of `routeGateE_rep`): when the local representatives contain the local
matrices of the gates of the transports at every labelling and twist, at every typed letter whose untyped letter is the
canonical letter of a letter of `Q`, the transports of the states being natural at the letters of `Q` and the letter
cups forced. -/
theorem routeGateE_cover {laws : (TD.datum f conj).Laws} {Mo : MoritaLines (TD.datum f conj) laws}
    {hsize : ∀ b, 0 < Mo.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (ML : MultLines Mo hsize)
    (Pt : ProbeTables Mo hsize Λ val)
    (hcovG : ∀ E, (∃ i, routeGateFam TD H s hTC f conj mate hcs hct hm₀ i = E) →
      ∀ (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount E.2.2) (h : (TD.datum f conj).Perms),
        ∃ a, Pt.lrep a = ML.lmat E.2.2 ℓ h ∧ Pt.lout a = E.2.1)
    (hFcup : ∀ a, Forced (TD.datum f conj) laws
      (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a))
    {Q : Letter → Prop}
    (natural : ∀ x, Q x → ∀ M, (TD.datum f conj).NaturalCoupon laws (stateTp TD H s hTC f conj cur m₀ x M)) :
    ∀ y : Letter, (∃ x, Q x ∧ untypeL y = canonLetter κ.names x) → ∀ (M : ℕ) (h : (TD.datum f conj).Perms),
      ∃ x : Pt.LEntry, ∀ ℓg : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount
          (routeGate TD H s hTC f conj mate hcs hct hm₀ y M),
        (TD.datum f conj).ConsistentNode laws (routeGate TD H s hTC f conj mate hcs hct hm₀ y M) ℓg →
        Pt.LRepresents x ([stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y)] ++
          ([stateCl TD s cur m₀ (stateTrT κ s cur m₀ y M)] ++ [stateLoT TD s M y]))
          (ML.lmat (routeGate TD H s hTC f conj mate hcs hct hm₀ y M) ℓg h) := by
  intro y hy M h
  -- the gate is forced
  have hF : Forced (TD.datum f conj) laws (routeGate TD H s hTC f conj mate hcs hct hm₀ y M) :=
    forced_trGate (forced_cupAtCur (stateLoT_eq TD s) (stateLoT_far TD s mate) hFcup)
      (natural_stateTpT TD H s hTC f conj natural y hy M)
  obtain ⟨ℓ₀, hc₀⟩ := exists_consistent_forced (laws := laws) _ hF
  obtain ⟨a, ha, hla⟩ := hcovG _ (routeGate_mem_fam TD H s hTC f conj mate hcs hct hm₀ y M) ℓ₀ h
  refine ⟨some (some (1, a)), fun ℓg hcg => Or.inr ⟨1, a, rfl, hla, ?_⟩⟩
  rw [map_one, Units.val_one, one_smul, ha, forced_unique (laws := laws) _ hF ℓ₀ ℓg hc₀ hcg]

end Cover

end SymPlGH.Record.Direct
