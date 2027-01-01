module

public import SymPlGH.Even.Direct.LabelledRoute
public import SymPlGH.Even.Direct.Route.RouteTextFields
public import SymPlGH.Problem.ProbeCoordinateProgram

/-!
# The record of the labelled route at a closed expansion

Lemmas 14.34 and 14.37, read in the labelled frame of Section 14. The record of the route is
the lifted record of its compiled expression read on the variables of the text (`liftedTextRecord`). Where the
compressed expression of the state has a closed expansion, its compiled expression is that expansion and the variables
of the text are its listed coordinates, so the record is the marginal of the lifted record of the expansion at the
listed coordinates (`marginal_textSelect`, `liftedTextRecord_routeTerminalC`). An entry whose value at every tuple of
the listed coordinates is that marginal therefore has the record of the route as its value at every tuple of the
variables of the text, read through a ledger embedding (`probeCoordinateValue_routeEntry`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation (marginal)
open SymPlGH.UnitEquation (ScalarLedger)
open SymPlGH.TwoSorted (probeCoordinateValue)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The variables of the text at a closed expansion -/

section TextSelect

variable {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) (ws : WordProgram)
  {α K : Type} [Fintype α] [DecidableEq α] [AddCommMonoid K]

/-- **At a closed expansion the marginal at the variables of the text is the marginal at the listed coordinates**: the
compiled expression is the expansion and the variables of the text are its listed coordinates. -/
theorem marginal_textSelect (c : CExpr S) {e : OExpr S [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))
    (F : ∀ E : OExpr S [] [], (Fin (SymPlGH.Evaluation.Odd.Record.Expr.arity E) → α) → K)
    (z : Fin (CExpr.textVars X ws c).length → α) :
    marginal (CExpr.textSelect X ws c) (F (closedOf (CExpr.expandVars X ws c))) z =
      marginal (CExpr.selectOf X ws hE) (F e) (fun j => z (Fin.cast (by rw [CExpr.textVars_eq X ws hE]) j)) := by
  have key : ∀ (o : Option ((Σ u v, OExpr S u v) × List ℕ)) (ho : o = some (⟨[], [], e⟩, ps))
      (hv : (closedVars o).Pairwise (· < ·) ∧
        ∀ p ∈ closedVars o, p < SymPlGH.Evaluation.Odd.Record.Expr.arity (closedOf o))
      (z : Fin (closedVars o).length → α),
      marginal (increasingEmbedding (closedVars o) hv) (F (closedOf o)) z =
        marginal (CExpr.selectOf X ws hE) (F e) (fun j => z (Fin.cast (by subst ho; rfl) j)) := by
    intro o ho hv z
    subst ho
    rfl
  exact key _ hE _ z

end TextSelect

/-! ## The record of the route at a closed expansion -/

section Record

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  [StarRing L.K] {f : ℂ → L.K} {conj : L.K →+* L.K} (s : Letter → Equiv.Perm V)
  (laws : (TD.datum f conj).Laws) (C : EvenDatumCore K' e names dimOf) {G : Type} [Fintype G]
  (Pi : Equiv.Perm V → G → Matrix ((TD.datum f conj).Reg × (TD.datum f conj).Reg)
    ((TD.datum f conj).Reg × (TD.datum f conj).Reg) L.K)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
  {labels : ℕ} (code : G ↪ Fin labels) (T : ReplayTable L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (NT : NodeTables (C.datum f conj).signature) (cutsOf : MacroState → List (ℕ × ℕ))

/-- **The record of the route at a state with a closed expansion is the marginal of the lifted record of the
expansion at its listed coordinates** (Lemma 14.34). -/
theorem liftedTextRecord_routeTerminalC (p : MacroState) {E : OExpr (C.datum f conj).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (C.routeExpansion f conj rail table) (EvenDatumCore.routeWordsC cutsOf p)
      (C.routeCC f conj T rail table NT cutsOf p) = some (⟨[], [], E⟩, ps))
    (z : Fin (C.routeTextArityC f conj T rail table NT cutsOf p) → Fin labels) :
    liftedTextRecord TD s laws C Pi readers hreaders code (C.routeTerminalC f conj T rail table NT cutsOf p)
        (C.routeSelectC f conj T rail table NT cutsOf p) z =
      marginal (CExpr.selectOf _ _ hE)
        (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord code
          fun ℓ => routeLiftRecord TD s laws C Pi readers hreaders 1 E ℓ)
        (fun j => z (Fin.cast (by
          change ps.length = (CExpr.textVars _ _ _).length
          rw [CExpr.textVars_eq _ _ hE]) j)) :=
  marginal_textSelect _ _ _ hE
    (fun E' => SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord code
      fun ℓ => routeLiftRecord TD s laws C Pi readers hreaders 1 E' ℓ) z

/-- **An entry with the marginal of the lifted record of the expansion at every tuple of its listed coordinates has the
record of the route at every tuple of the variables of the text** (Section 14), read through a ledger embedding. -/
theorem probeCoordinateValue_routeEntry {I : Type} {Γ : Type} [CommGroup Γ] {k : ℕ}
    (val : ScalarLedger Γ k →* L.Kˣ) (run : I × List (Fin labels) → Option (ScalarLedger Γ k))
    (x : I) (p : MacroState) {E : OExpr (C.datum f conj).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (C.routeExpansion f conj rail table) (EvenDatumCore.routeWordsC cutsOf p)
      (C.routeCC f conj T rail table NT cutsOf p) = some (⟨[], [], E⟩, ps))
    (hm : ∀ z' : Fin ps.length → Fin labels, (run (x, List.ofFn z')).elim 0 (fun g => ((val g : L.Kˣ) : L.K)) =
      marginal (CExpr.selectOf _ _ hE)
        (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord code
          fun ℓ => routeLiftRecord TD s laws C Pi readers hreaders 1 E ℓ) z')
    (z : Fin (C.routeTextArityC f conj T rail table NT cutsOf p) → Fin labels) :
    probeCoordinateValue val (run (x, List.ofFn z)) =
      liftedTextRecord TD s laws C Pi readers hreaders code (C.routeTerminalC f conj T rail table NT cutsOf p)
        (C.routeSelectC f conj T rail table NT cutsOf p) z := by
  have hlen : (C.routeTextArityC f conj T rail table NT cutsOf p) = ps.length := by
    change (CExpr.textVars _ _ _).length = ps.length
    rw [CExpr.textVars_eq _ _ hE]
  rw [liftedTextRecord_routeTerminalC TD s laws C Pi readers hreaders code T rail table NT cutsOf p hE z, ← hm,
    List.ofFn_congr hlen z]
  rfl

end Record

end SymPlGH.Record.Direct
