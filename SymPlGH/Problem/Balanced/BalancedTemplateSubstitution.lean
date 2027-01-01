module

public import SymPlGH.Core.GraphInsertionCharge
public import SymPlGH.Problem.Balanced.BalancedClassFiniteQuery
public import PlanarHom.EdgeSubstitutionReduction

/-!
# Costed substitution on the balanced plane-graph promise

The fixed edge-template compiler preserves charge at each numbered
original vertex and gives zero divergence at every private vertex.
The compiled graph, including its loops and isolated vertices, is
the single exact query to the old balanced oracle.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.MultiGraph
open scoped Classical BigOperators

/-- A mixed code is charge balanced exactly when its divergence vanishes. -/
theorem binaryChargeBalanced_iff_divergence {b : ℕ} (g : MixedCode) (valid : g.Valid b 0)
    (charge : Fin b → ℤ) :
    BinaryChargeBalanced g valid charge ↔
      ∀ v, chargeDivergence (g.toMultiGraph valid)
        (fun e => encodedEdgeCharge charge (g.edges.get e)) v = 0 := by
  unfold BinaryChargeBalanced
  simp only [chargeDivergence_eq_sub, sub_eq_zero, encodedEdgeCharge,
    dite_eq_left (valid.1 _ (List.get_mem _ _)).2.2]
  apply forall_congr'
  intro v
  apply Iff.of_eq
  apply congrArg₂ Eq
  all_goals
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> first | rfl | contradiction

end PlanarHom.Complexity.MixedCode

namespace PlanarHom.EdgeSubstitution

open PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity.PairProjectionMachines PlanarHom.FixedGadgetNetwork
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators

variable {bt : ℕ}

/-- The prescribed charge is read at terminal zero, its opposite at
terminal one, and zero at all private vertices. -/
def CarriesCharge (t : Template) (hb : t.boundary = 2) (ht : t.code.Valid bt 0)
    (charge : Fin bt → ℤ) (boundaryCharge : ℤ) : Prop :=
  ∀ v, chargeDivergence (t.edgeGadget hb ht)
    (fun e => encodedEdgeCharge charge (t.edges.get e)) v =
      terminalCharge boundaryCharge v

variable (ts : List Template)
    (ht : ∀ t ∈ ts, t.code.Valid bt 0) (hb : ∀ t ∈ ts, t.boundary = 2)
    (sourceCharge : Fin ts.length → ℤ) (charge : Fin bt → ℤ)

/-- Substituting balanced templates into a graph keeps the binary charge balanced. -/
theorem substitute_binaryChargeBalanced
    (boundary : ∀ l : Fin ts.length,
      CarriesCharge (ts.get l) (hb _ (List.get_mem _ l)) (ht _ (List.get_mem _ l))
        charge (sourceCharge l))
    (g : MixedCode) (valid : g.Valid ts.length 0)
    (balance : BinaryChargeBalanced g valid sourceCharge) :
    BinaryChargeBalanced (substitute ts g) (substitute_valid ts ht hb g valid) charge := by
  let incidence := substitutionIncidence ts ht hb g valid
  let original := g.toMultiGraph valid
  let gadgets := selectedGadget ts ht hb g valid
  let inside (e : Fin g.edges.length) (f : Fin (selected ts g e).edges.length) :=
    encodedEdgeCharge charge ((selected ts g e).edges.get f)
  let old_charge (e : Fin g.edges.length) := encodedEdgeCharge sourceCharge (g.edges.get e)
  have carries (e : Fin g.edges.length) :
      CarriesCharge (selected ts g e) (hb _ (selected_mem ts g valid e))
        (ht _ (selected_mem ts g valid e)) charge (old_charge e) := by
    let l : Fin ts.length := ⟨(g.edges.get e).2.2, (valid.1 _ (List.get_mem _ _)).2.2⟩
    have selection : selected ts g e = ts.get l := by
      unfold selected gateTemplate gate
      exact List.getD_eq_getElem _ _ l.isLt
    have portCharge : old_charge e = sourceCharge l := by
      exact dite_eq_left l.isLt
    have transport (t : Template) (mem : t ∈ ts) (eq : t = ts.get l) :
        CarriesCharge t (hb t mem) (ht t mem) charge (sourceCharge l) := by
      subst t
      exact boundary l
    rw [portCharge]
    exact transport _ (selected_mem ts g valid e) selection
  have edgeRead (a : Σ e : Fin g.edges.length, Fin (selected ts g e).edges.length) :
      encodedEdgeCharge charge ((substitute ts g).edges.get (incidence.edge a)) =
        inside a.1 a.2 := by
    change encodedEdgeCharge charge ((substitute ts g).edges.get (substitutionEdges ts g a)) = _
    rw [get_substitutionEdges]
    rfl
  rw [binaryChargeBalanced_iff_divergence]
  intro v
  obtain ⟨w, rfl⟩ := incidence.vertex.surjective v
  rw [chargeDivergence_incidenceEquiv incidence _ _ edgeRead]
  change chargeDivergence (original.insertFamily gadgets) (fun a => inside a.1 a.2) w = 0
  rw [chargeDivergence_insertFamily original gadgets old_charge inside (fun e v => (carries e) v)]
  cases w with
  | inl v => exact (binaryChargeBalanced_iff_divergence g valid sourceCharge).mp balance v
  | inr _ => rfl

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K] {dimension : ℕ}

/-- The balanced query reduction substituting a template family. -/
def balancedFamilyStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix C C K)
    (plane : ∀ t (mem : t ∈ ts), TwoTerminal.PlanarEdgeGadget (t.edgeGadget (hb t mem) (ht t mem)))
    (boundary : ∀ l : Fin ts.length,
      CarriesCharge (ts.get l) (hb _ (List.get_mem _ l)) (ht _ (List.get_mem _ l))
        charge (sourceCharge l)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (BalancedPlaneValid sourceCharge))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (BalancedPlaneValid charge))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g // BalancedPlaneValid sourceCharge g} =>
        totalEvaluation (interactions ts M Fin.elim0) Fin.elim0 (fun _ => 1) g.val)
      (fun g : {g // BalancedPlaneValid charge g} => totalEvaluation M Fin.elim0 (fun _ => 1) g.val) := by
  let field := numberFieldEncoding basis
  apply sourceCertifiedBatchFiniteQuery encoding encoding field field
    (BalancedPlaneValid sourceCharge) (BalancedPlaneValid charge)
    (totalEvaluation (interactions ts M Fin.elim0) Fin.elim0 (fun _ => 1))
    (totalEvaluation M Fin.elim0 (fun _ => 1))
    (fun g => [substitute ts g]) (fun _ answers => answers.sum)
    ((fp_substitute ts).comp (PlanarHom.FisherCodeMachines.fp_singleton encoding))
    ((fp_snd encoding field.list).comp (PlanarHom.MaterializedFieldListMachines.fp_sum basis))
  · intro g hg q hq
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨valid, balance⟩ := hg
    exact ⟨substitute_planarValid ts ht hb plane g valid,
      substitute_binaryChargeBalanced ts ht hb sourceCharge charge boundary g valid.1 balance⟩
  · intro g hg
    obtain ⟨valid, _⟩ := hg
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    rw [totalEvaluation_valid _ _ _ _ (substitute_valid ts ht hb g valid.1),
      totalEvaluation_valid _ _ _ _ valid.1]
    exact evaluate_substitute ts ht hb g valid.1 M Fin.elim0

end PlanarHom.EdgeSubstitution
