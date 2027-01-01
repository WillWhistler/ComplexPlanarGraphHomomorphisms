module

public import SymPlGH.Problem.Qrim.QrimDegenerateComponents
public import SymPlGH.Problem.Qrim.QrimTypedSourceCut
public import SymPlGH.Problem.Qrim.QrimTaggedLanguageRead
public import SymPlGH.Problem.Qrim.QrimPlacedCoverage

/-!
# The direct original query on degenerate connected Q-rim inputs

The ordinary mixed oracle evaluates every original occurrence.
The tagged language differs only by a free tag on a row-only
component. A connected edge-free input with a Q column has
one vertex, so its original colour fixes the tag.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.GraphComponentCode
open scoped Classical BigOperators

variable {b u : ℕ} {X Q K : Type} [Fintype X] [Fintype Q] [Field K]

private theorem originalFactors_value (g : MixedCode) (valid : g.Valid b u)
    (M : Fin b → Matrix X X K) (U : Fin u → X → K) :
    let H := g.toMultiGraph valid
    let label (e : Fin g.edges.length) : Fin b :=
      ⟨g.edges[e.val].2.2,(valid.1 _ (List.getElem_mem e.isLt)).2.2⟩
    totalEvaluation M U (fun _ => 1) g =
      ∑ a : Fin g.vertices → X, (∏ e, M (label e) (a (H.src e)) (a (H.dst e))) *
        ∏ v, qrimOriginalUnaryWeight g valid U v (a v) := by
  intro H label
  rw [totalEvaluation_valid _ _ _ _ valid]
  unfold evaluate
  simp only [Finset.prod_const_one,one_mul]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun a _ => ?_
  rw [qrim_original_unary_product g valid U a]
  apply congrArg (· * (∏ v, qrimOriginalUnaryWeight g valid U v (a v)))
  let f := binaryValue g.vertices b M a
  calc
    _ = ((List.ofFn (fun e : Fin g.edges.length => g.edges[e.val])).map f).prod :=
      congrArg (fun rows => (rows.map f).prod) (List.ofFn_getElem (xs := g.edges)).symm
    _ = _ := by
      rw [List.map_ofFn,List.prod_ofFn]
      refine Finset.prod_congr rfl fun e _ => ?_
      have fit := valid.1 _ (List.getElem_mem e.isLt)
      simp only [f,Function.comp_apply,binaryValue,dite_eq_left fit]
      rfl

/-- The original counted source is already a legal paid query on
the fallback branches. -/
theorem qrimTypedSource_forget {B : Fin b → Fin 2 → Fin 2 → Prop} {T : Fin u → Fin 2 → Prop}
    (ret : Fin b) (tag : Fin 2) (g : MixedCode) (typed : EncodedGraph (QrimSourcePolicy B ret tag) T g) :
    EncodedGraph B T g := by
  obtain ⟨raw,valid,δ,reads,plane,written⟩ := typed
  exact ⟨raw,valid,δ,⟨fun e he => (reads.1 e he).1,reads.2⟩,plane,written⟩

theorem qrimTypedSource_fallbackValue {B : Fin b → Fin 2 → Fin 2 → Prop} {T : Fin u → Fin 2 → Prop}
    (g : MixedCode) (ret : Fin b) (tag : Fin 2)
    (typed : EncodedGraph (QrimSourcePolicy B ret tag) T g)
    (connected : (support g).Connected) (positive : 0 < g.vertices)
    (M : Fin b → Matrix X X K) (U : Fin u → X → K) (D : Fin 2 → Set X) (qTag : X → Q)
    (fallback : ¬ true ∈ qrimSourceShoreRows (u+(1-tag).val) g ∨ g.edges = []) :
    let flags := qrimSourceShoreRows (u+(1-tag).val) g
    let old := totalEvaluation M (extendedUnaries U D) (fun _ => 1) g
    totalEvaluation (taggedComponentMatrices (Q := Q) M)
      (extendedUnaries (fun j (x : Q × X) => U j x.2) (taggedComponentDomains D (1-tag) qTag))
      (fun _ => 1) g =
      if true ∈ flags then old else (Fintype.card Q : K) * old := by
  obtain ⟨raw,valid,δ,_,_,written⟩ := typed
  have same : g = withDomains (unaryTypes := u) raw δ :=
    Option.some.inj ((MixedCode.encoding.decode_encode g).symm.trans written)
  subst g
  intro flags old
  let g := withDomains (unaryTypes := u) raw δ
  let legal := withDomains_valid raw valid δ
  let H := g.toMultiGraph legal
  let label (e : Fin raw.edges.length) : Fin b :=
    ⟨raw.edges[e.val].2.2,(valid.1 _ (List.getElem_mem e.isLt)).2.2⟩
  change totalEvaluation (taggedComponentMatrices M)
    (extendedUnaries (fun j (x : Q × X) => U j x.2) (taggedComponentDomains D (1-tag) qTag))
    (fun _ => 1) g = _
  rw [← qrimTaggedMixedValue_eq_taggedComponent raw valid δ M U D (1-tag) qTag]
  have joined : ∀ i j, H.componentSetoid Finset.univ i j := connectedMixedCode_componentSetoid g legal connected
  have flagsEq : flags = List.ofFn (fun v => decide (δ v = 1-tag)) :=
    qrimSourceShoreRows_withDomains raw δ tag
  let _ : DecidableEq (Fin g.vertices) := fun a b => Classical.propDecidable (a = b)
  have old_read :
      old = ∑ a : Fin g.vertices → X, (∏ e, M (label e) (a (H.src e)) (a (H.dst e))) *
        ∏ v, qrimOriginalUnaryWeight g legal (extendedUnaries U D) v (a v) := by
    refine (originalFactors_value g legal M (extendedUnaries U D)).trans ?_
    exact Finset.sum_congr (Finset.ext fun _ => by simp) (fun _ _ => rfl)
  by_cases column : true ∈ flags
  · have empty : g.edges = [] := fallback.resolve_left (fun absent => absent column)
    have none : support g = ⊥ := by
      ext i j
      simp [support,Adjacent,empty]
    have one (i j : Fin g.vertices) : i = j := SimpleGraph.reachable_bot.mp (none ▸ connected i j)
    obtain ⟨root,seen⟩ := List.mem_ofFn.mp (flagsEq ▸ column)
    rw [ite_eq_left column,old_read]
    exact qTaggedMixedValue_oneColumn H (fun v => decide (δ v = 1-tag)) qTag
      (fun e x y => M (label e) x y) (qrimOriginalUnaryWeight g legal (extendedUnaries U D))
      joined root seen (fun v _ => one v root)
  · have allRows (v : Fin g.vertices) : decide (δ v = 1-tag) = false := by
      apply Bool.eq_false_of_not_eq_true
      intro yes
      exact column (flagsEq.symm ▸ List.mem_ofFn.mpr ⟨v,yes⟩)
    rw [ite_eq_right column,old_read]
    exact qTaggedMixedValue_noColumn H (fun v => decide (δ v = 1-tag)) qTag
      (fun e x y => M (label e) x y) (qrimOriginalUnaryWeight g legal (extendedUnaries U D))
      joined ⟨0,positive⟩ allRows

end SymPlGH.TwoSorted
