module

public import SymPlGH.Problem.Balanced.BalancedIndexedGadgetQuery
public import SymPlGH.Problem.Mixed.MixedCofacialTemplates

/-!
# Charge promises on plane binary graphs

The interpolation and insertion queries of the frame (Lemma 21.4) only
replicate, relabel and substitute neutral material. They therefore work on
any promise on plane binary graphs over charged labels that is closed under
these operations. A `ChargePromise` records the promise together with these
closure properties:

* `planar`: graphs in the promise are plane and valid;
* `relabel`: relabelling through a map of labels that keeps charges;
* `parallel_neutral`: replicating the occurrences of a neutral label in
  parallel (including removing them);
* `Carries`, `substitute`: the two-terminal templates that may replace an
  edge of a given charge, and substitution of such templates;
* `carries_single`, `carries_neutral`: one edge carries its own charge, and a
  plane two-terminal graph over neutral labels carries charge zero;
* `SidesOK`, `placedTemplate`: the charges of the cycle words allowed in
  mixed frames, and a
  template carrying charge zero for every placed cofacial value of the
  neutral labels and allowed cycle words.

`PromiseGraphQuery` is the costed reduction between two graph problems on
the promise. The directed balance (`BalancedPlaneValid`) and the undirected
balance of the ordinary sheet are instances.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.EdgeSubstitution PlanarHom.FixedGadgetNetwork PlanarHom.FiniteLabelLookupMachines
open SymPlGH.Reduction.Exact
open scoped Classical

/-- **A charge promise** on plane binary graphs, with its closure properties. -/
structure ChargePromise where
  valid : ∀ {b : ℕ}, (Fin b → ℤ) → MixedCode → Prop
  planar : ∀ {b : ℕ} {charge : Fin b → ℤ} {g : MixedCode}, valid charge g → g.PlanarValid b 0
  relabel : ∀ {a b : ℕ} (ρ : Fin a → Fin b) (charge : Fin b → ℤ) {g : MixedCode},
    valid (charge ∘ ρ) g → valid charge (g.relabelBinary (finTable ρ))
  parallel_neutral : ∀ {b : ℕ} {charge : Fin b → ℤ} {g : MixedCode}, valid charge g →
    ∀ selected : Fin b, charge selected = 0 → ∀ copies : ℕ,
      valid charge (g.parallelLabel selected.val copies)
  Carries : ∀ {bt : ℕ} (t : Template), t.boundary = 2 → t.code.Valid bt 0 → (Fin bt → ℤ) → ℤ → Prop
  substitute : ∀ {bt : ℕ} (ts : List Template) (ht : ∀ t ∈ ts, t.code.Valid bt 0)
    (hb : ∀ t ∈ ts, t.boundary = 2) (sourceCharge : Fin ts.length → ℤ) (charge : Fin bt → ℤ),
    (∀ t (mem : t ∈ ts), TwoTerminal.PlanarEdgeGadget (t.edgeGadget (hb t mem) (ht t mem))) →
    (∀ l : Fin ts.length, Carries (ts.get l) (hb _ (List.get_mem _ l)) (ht _ (List.get_mem _ l))
      charge (sourceCharge l)) →
    ∀ g, valid sourceCharge g → valid charge (EdgeSubstitution.substitute ts g)
  carries_single : ∀ {b : ℕ} (charge : Fin b → ℤ) (j : Fin b),
    Carries (ofColoredTwoTerminal singleFinEdge (fun _ => j)) rfl
      (ofColoredTwoTerminal_valid singleFinEdge (fun _ => j)) charge (charge j)
  carries_neutral : ∀ {p e b : ℕ} (G : TwoTerminal (Fin p) (Fin e)) (label : Fin e → Fin b)
    (charge : Fin b → ℤ), (∀ i, charge (label i) = 0) →
    Carries (ofColoredTwoTerminal G label) rfl (ofColoredTwoTerminal_valid G label) charge 0
  SidesOK : ∀ {t : ℕ}, (Fin t → Fin 3 → ℤ) → Prop
  placedTemplate : ∀ {C K : Type} [Fintype C] [Field K] {b t : ℕ} (M : Fin b → Matrix C C K)
    (charge : Fin b → ℤ) (sides : Fin t → Fin 3 → Fin b), SidesOK (fun l i => charge (sides l i)) →
    ∀ A : Matrix C C K, SymPlGH.MixedTriangles.PlacedBinaryValue {X | ∃ l, charge l = 0 ∧ M l = X}
      (Set.range (SymPlGH.MixedTriangles.Code.cycleTable M sides)) A →
    ∃ (T : Template) (ht : T.code.Valid b 0) (hb : T.boundary = 2) (c : Kˣ),
      TwoTerminal.PlanarEdgeGadget (T.edgeGadget hb ht) ∧
      Carries T hb ht charge 0 ∧ A = (c : K) • templateInteraction T M Fin.elim0

/-- A costed reduction between two graph problems on a promise. -/
abbrev PromiseGraphQuery (Pr : ChargePromise) {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
    {dimension a b : ℕ} (basis : Module.Basis (Fin dimension) ℚ K)
    (source : Fin a → Matrix C C K) (sourceCharge : Fin a → ℤ)
    (target : Fin b → Matrix C C K) (targetCharge : Fin b → ℤ) :=
  StructuredFiniteQuery
    (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (Pr.valid sourceCharge))
    (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (Pr.valid targetCharge))
    (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
    (fun g : {g // Pr.valid sourceCharge g} => totalEvaluation source Fin.elim0 (fun _ => 1) g.val)
    (fun g : {g // Pr.valid targetCharge g} => totalEvaluation target Fin.elim0 (fun _ => 1) g.val)

end PlanarHom.Complexity.MixedCode
