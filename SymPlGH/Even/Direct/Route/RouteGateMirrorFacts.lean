module

public import SymPlGH.Even.Direct.Route.RouteIslandTablesL

/-!
# The labels of the gates of the strips in the datum with mirrors

Lemma 14.37 (the gate of a word subdivision, unitary on the selected lines), Lemma 14.37,
read in the labelled frame of Lemma 14.24 over the signature with mirrors Lemma 17.24.

The gates of the strips are forced at every lift, so in the datum with mirrors they have one labelling consistent at
every right lift (`RouteIslandC.mGateLabels`, `RouteIslandC.mGate_hgl`), every consistent labelling is that one
(`RouteIslandC.mGate_eq_of_cons`), and its top label is `1` (`RouteIslandC.mGate_htop`). So the unit read at a
consistent labelling of a gate is the unit read at its labelling (`RouteIslandC.mGate_unitL_eq`), and the gates have
the labels, the consistency, the units and the top labels of the strips of the island cores
(`RouteIslandC.mGate_labelFacts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)
  {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
  (readers : Fin (C.datum f conj).letters → ℕ) (hact1 : ∀ t, act t 1 = 1)
  {hreaders : ∀ l (a : Fin (C.datum f conj).letters), (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) =
    readers a}

/-- **The unit at a consistent labelling of a gate in the datum with mirrors is the unit at its labelling** (`hgateU`):
the consistent labelling is the labelling of the gate. -/
theorem mGate_unitL_eq (ρ : Equiv.Perm V) (a : Fin (C.datum f conj).letters) (Q : List (Fin (C.datum f conj).letters))
    (ℓg : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers
      ((C.datum f conj).toMirrors (D.gate a Q)))
    (h : (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
      ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers ρ
      ((C.datum f conj).toMirrors (D.gate a Q)) ℓg) :
    (routeLifted TD f conj s).unitL laws (routeMatM C f conj) B readers hreaders ρ
        ((C.datum f conj).toMirrors (D.gate a Q)) ℓg =
      (routeLifted TD f conj s).unitL laws (routeMatM C f conj) B readers hreaders ρ
        ((C.datum f conj).toMirrors (D.gate a Q)) (D.mGateLabels readers hact1 a Q) := by
  have hℓ := D.mGate_eq_of_cons readers hact1 ρ a Q ℓg h
  subst hℓ
  rfl

include hact1 in
/-- **The labels of the gates of the strips in the datum with mirrors** (the premises `gl`, `hgl`, `hgateU`, `htop` of
the native facts of the island cores): the labelling of every gate is consistent at every lift, the unit at every
consistent labelling is the unit at the labelling, and every consistent labelling has the top label `1`. -/
theorem mGate_labelFacts :
    (∀ ρ a Q, (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
      ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers ρ
      ((C.datum f conj).toMirrors (D.gate a Q)) (D.mGateLabels readers hact1 a Q)) ∧
    (∀ ρ a Q ℓg, (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim
      (routeLifted TD f conj s).σ ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers ρ
        ((C.datum f conj).toMirrors (D.gate a Q)) ℓg →
      (routeLifted TD f conj s).unitL laws (routeMatM C f conj) B readers hreaders ρ
          ((C.datum f conj).toMirrors (D.gate a Q)) ℓg =
        (routeLifted TD f conj s).unitL laws (routeMatM C f conj) B readers hreaders ρ
          ((C.datum f conj).toMirrors (D.gate a Q)) (D.mGateLabels readers hact1 a Q)) ∧
    (∀ ρ a Q ℓg, (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim
      (routeLifted TD f conj s).σ ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers ρ
        ((C.datum f conj).toMirrors (D.gate a Q)) ℓg →
      SymPlGH.Evaluation.Odd.Record.Expr.top ((C.datum f conj).toMirrors (D.gate a Q)) ℓg = 1) :=
  ⟨D.mGate_hgl readers hact1, fun ρ a Q ℓg h => D.mGate_unitL_eq readers hact1 ρ a Q ℓg h,
    fun ρ a Q ℓg h => D.mGate_htop readers hact1 ρ a Q ℓg h⟩

end RouteIslandC

end Route

end SymPlGH.Record.Direct
