module

public import SymPlGH.Problem.Balanced.BalancedBinaryScaleQuery
public import SymPlGH.Problem.Mixed.MixedCofacialTemplates
public import PlanarHom.FiniteLanguageJointReductions

/-!
# Joint queries for actual cofacial labels

The finite source language keeps every old label and appends the
given mixed gadget tables as neutral labels. One template substitution
and one scalar recovery pay the full language in the old exact field.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.EdgeSubstitution

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FixedGadgetNetwork
open PlanarHom.MultiGraph PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact
open scoped Classical Matrix BigOperators

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K] {dimension b : ℕ}

/-- Balanced graph queries over a source family with charges. -/
abbrev BalancedGraphQuery {a : ℕ} (basis : Module.Basis (Fin dimension) ℚ K)
    (source : Fin a → Matrix C C K) (sourceCharge : Fin a → ℤ)
    (target : Fin b → Matrix C C K) (targetCharge : Fin b → ℤ) :=
  StructuredFiniteQuery
    (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (BalancedPlaneValid sourceCharge))
    (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (BalancedPlaneValid targetCharge))
    (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
    (fun g : {g // BalancedPlaneValid sourceCharge g} =>
      totalEvaluation source Fin.elim0 (fun _ => 1) g.val)
    (fun g : {g // BalancedPlaneValid targetCharge g} =>
      totalEvaluation target Fin.elim0 (fun _ => 1) g.val)

private theorem balancedGraphQuery_cast {a n : ℕ} (length : n = a)
    (basis : Module.Basis (Fin dimension) ℚ K)
    (source : Fin a → Matrix C C K) (sourceCharge : Fin a → ℤ)
    (target : Fin b → Matrix C C K) (targetCharge : Fin b → ℤ)
    (query : BalancedGraphQuery basis (source ∘ finCongr length) (sourceCharge ∘ finCongr length)
      target targetCharge) :
    Nonempty (BalancedGraphQuery basis source sourceCharge target targetCharge) := by
  subst n
  exact ⟨query⟩

/-- There is a balanced graph query for the scaled indexed template interactions. -/
theorem exists_scaledBalancedIndexedTemplateQuery {a : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (charge : Fin b → ℤ) (sourceCharge : Fin a → ℤ)
    (templates : Fin a → Template) (scale : Fin a → K)
    (valid : ∀ i, (templates i).code.Valid b 0) (width : ∀ i, (templates i).boundary = 2)
    (plane : ∀ i, TwoTerminal.PlanarEdgeGadget ((templates i).edgeGadget (width i) (valid i)))
    (balance : ∀ i, CarriesCharge (templates i) (width i) (valid i) charge (sourceCharge i)) :
    Nonempty (BalancedGraphQuery basis
      (fun i => scale i • templateInteraction (templates i) M Fin.elim0) sourceCharge M charge) := by
  let ts := List.ofFn templates
  let length : ts.length = a := List.length_ofFn
  let cast := finCongr length
  have read (i : Fin ts.length) : ts.get i = templates (cast i) := by
    simp only [ts, List.get_eq_getElem, List.getElem_ofFn]
    rfl
  have vt (t : Template) (m : t ∈ ts) : t.code.Valid b 0 := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp m
    exact valid i
  have bt (t : Template) (m : t ∈ ts) : t.boundary = 2 := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp m
    exact width i
  have pt (t : Template) (m : t ∈ ts) : TwoTerminal.PlanarEdgeGadget (t.edgeGadget (bt t m) (vt t m)) := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp m
    exact plane i
  have ct (i : Fin ts.length) : CarriesCharge (ts.get i) (bt _ (List.get_mem _ i))
      (vt _ (List.get_mem _ i)) charge ((sourceCharge ∘ cast) i) := by
    have transport (s : Template) (m : s ∈ ts) (eq : s = templates (cast i)) :
        CarriesCharge s (bt s m) (vt s m) charge (sourceCharge (cast i)) := by
      subst s
      exact balance (cast i)
    exact transport _ (List.get_mem _ i) (read i)
  let values (i : Fin a) := templateInteraction (templates i) M Fin.elim0
  have interactionsRead : interactions ts M Fin.elim0 = values ∘ cast := by
    funext i
    change templateInteraction (ts.get i) M Fin.elim0 =
      templateInteraction (templates (cast i)) M Fin.elim0
    rw [read]
  have raw := balancedFamilyStructuredFiniteQuery ts vt bt (sourceCharge ∘ cast) charge basis M pt ct
  rw [interactionsRead] at raw
  let scales := balancedScaledBinaryStructuredFiniteQuery basis (values ∘ cast) (scale ∘ cast)
    (sourceCharge ∘ cast)
  exact balancedGraphQuery_cast length basis (fun i => scale i • values i) sourceCharge M charge
    (raw.comp scales)

/-- Append paid templates with their declared output charges while retaining the old language. -/
theorem exists_paidIndexedTemplateFamily {a : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin b → Matrix C C K) (charge : Fin b → ℤ)
    (new : Fin a → Template) (newCharge : Fin a → ℤ) (alive : ∀ j, (new j).code.Valid b 0)
    (width : ∀ j, (new j).boundary = 2) (scalar : Fin a → K)
    (plane : ∀ j, TwoTerminal.PlanarEdgeGadget ((new j).edgeGadget (width j) (alive j)))
    (balance : ∀ j, CarriesCharge (new j) (width j) (alive j) charge (newCharge j)) :
    Nonempty (BalancedGraphQuery basis
      (appendFamily M (fun i => scalar i • templateInteraction (new i) M Fin.elim0))
      (appendFamily charge newCharge) M charge) := by
  let old (i : Fin b) := ofColoredTwoTerminal singleFinEdge (fun _ => i)
  let T := appendFamily old new
  let scale := appendFamily (fun _ : Fin b => (1 : K)) scalar
  let charge' := appendFamily charge newCharge
  have valid (i : Fin (b+a)) : (T i).code.Valid b 0 := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [T, appendFamily_old] using ofColoredTwoTerminal_valid singleFinEdge (fun _ => j)
    · simpa only [T, appendFamily_new] using alive j
  have ports (i : Fin (b+a)) : (T i).boundary = 2 := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [T, appendFamily_old, old, ofColoredTwoTerminal_boundary]
    · simpa only [T, appendFamily_new] using width j
  have planar (i : Fin (b+a)) : TwoTerminal.PlanarEdgeGadget ((T i).edgeGadget (ports i) (valid i)) := by
    have transfer (i : Fin (b+a)) (s : Template) (same : s = T i)
        (hs : s.boundary = 2) (vs : s.code.Valid b 0)
        (drawing : TwoTerminal.PlanarEdgeGadget (s.edgeGadget hs vs)) :
        TwoTerminal.PlanarEdgeGadget ((T i).edgeGadget (ports i) (valid i)) := by
      subst s
      exact drawing
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact transfer _ (old j) (by simp only [T, appendFamily_old]) rfl
        (ofColoredTwoTerminal_valid singleFinEdge (fun _ => j))
        (ofColoredTwoTerminal_planar singleFinEdge (fun _ => j) singleFinEdge_planar)
    · exact transfer _ (new j) (by simp only [T, appendFamily_new]) (width j) (alive j) (plane j)
  have balanced (i : Fin (b+a)) : CarriesCharge (T i) (ports i) (valid i) charge (charge' i) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have entry (v : Bool ⊕ Fin 0) :
          chargeDivergence singleFinEdge (fun _ : Fin 1 => charge j) v = terminalCharge (charge j) v := by
        rcases v with p | absurd
        · cases p <;> simp [chargeDivergence_eq_sub, singleFinEdge, terminalCharge]
        · exact absurd.elim0
      simpa only [T, charge', appendFamily_old] using
        ofColoredTwoTerminal_carriesCharge singleFinEdge (fun _ => j) charge (charge j) entry
    · simpa only [T, charge', appendFamily_new] using balance j
  obtain ⟨query⟩ := exists_scaledBalancedIndexedTemplateQuery basis M charge charge' T scale valid ports planar balanced
  have reads : (fun i => scale i • templateInteraction (T i) M Fin.elim0) = appendFamily M (fun i => scalar i • templateInteraction (new i) M Fin.elim0) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [T, scale, appendFamily_old, old, one_smul, templateInteraction_colored]
      exact singleFinEdge_signature _ _
    · simp only [T, scale, appendFamily_new]
  rw [reads] at query
  exact ⟨query⟩

/-- A neutral template family is reachable. -/
theorem exists_paidNeutralTemplateFamily {a : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin b → Matrix C C K) (charge : Fin b → ℤ)
    (new : Fin a → Template) (alive : ∀ j, (new j).code.Valid b 0)
    (width : ∀ j, (new j).boundary = 2) (scalar : Fin a → K)
    (plane : ∀ j, TwoTerminal.PlanarEdgeGadget ((new j).edgeGadget (width j) (alive j)))
    (balance : ∀ j, CarriesCharge (new j) (width j) (alive j) charge 0) :
    Nonempty (BalancedGraphQuery basis
      (appendFamily M (fun i => scalar i • templateInteraction (new i) M Fin.elim0))
      (appendFamily charge (fun _ => 0)) M charge) :=
  exists_paidIndexedTemplateFamily basis M charge new (fun _ => 0) alive width scalar plane balance

end PlanarHom.EdgeSubstitution

namespace SymPlGH.MixedTriangles

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedGadgetNetwork PlanarHom.EdgeSubstitution SymPlGH.Reduction.Exact
open PlanarHom.FiniteLanguageAliases PlanarHom.MultiGraph
open scoped Classical Matrix

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K] {dimension b a t : ℕ}

/-- Any fixed finite family of original cofacial mixed-gadget
tables is jointly adjoinable to the balanced source language. -/
theorem exists_paidMixedCofacialFamily
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (charge : Fin b → ℤ)
    (sides : Fin t → Fin 3 → Fin b) (constant : ∀ l i, charge (sides l i) = charge (sides l 0))
    (A : Fin a → Matrix C C K)
    (placed : ∀ j, PlacedBinaryValue {X | ∃ l, charge l = 0 ∧ M l = X}
      (Set.range (Code.cycleTable M sides)) (A j)) :
    Nonempty (BalancedGraphQuery basis (appendFamily M A)
      (appendFamily charge (fun _ => 0)) M charge) := by
  choose new alive width scalar plane balance read using fun j =>
    exists_balancedTemplate_of_placedBinaryValue M charge sides constant (A j) (placed j)
  have query := exists_paidNeutralTemplateFamily basis M charge new alive width
    (fun j => (scalar j : K)) plane balance
  rw [← funext read] at query
  exact query

end SymPlGH.MixedTriangles
