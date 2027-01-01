module

public import SymPlGH.Problem.Qrim.QrimOriginalUnaryWeights
public import SymPlGH.Problem.TaggedQrimMixedValue
public import SymPlGH.Problem.Paid.PaidTaggedComponentQuery

/-!
# Identify the recovered value with the actual tagged mixed language

The original reserved domain occurrences and unchanged ordinary
unaries implement the same tagged assignment guards used by the
selected-component query.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open scoped Classical BigOperators

variable {X Q K : Type} [Fintype X] [Fintype Q] [Field K] {b u : ℕ}

/-- The recovered Q-rim value is the tagged language consumed by
the actual paid component extractor, on the same domain-marked code. -/
theorem qrimTaggedMixedValue_eq_taggedComponent
    (g : MixedCode) (valid : g.Valid b u) (δ : Fin g.vertices → Fin 2)
    (M : Fin b → Matrix X X K) (U : Fin u → X → K)
    (D : Fin 2 → Set X) (restricted : Fin 2) (tag : X → Q) :
    let w := withDomains (unaryTypes := u) g δ
    let legal := withDomains_valid g valid δ
    let label (e : Fin g.edges.length) : Fin b :=
      ⟨g.edges[e.val].2.2,(valid.1 _ (List.getElem_mem e.isLt)).2.2⟩
    qTaggedMixedValue (w.toMultiGraph legal) (fun v => decide (δ v = restricted)) tag
      (fun e x y => M (label e) x y) (qrimOriginalUnaryWeight w legal (extendedUnaries U D)) =
      totalEvaluation (taggedComponentMatrices (Q := Q) M)
        (extendedUnaries (fun j (x : Q × X) => U j x.2) (taggedComponentDomains D restricted tag))
        (fun _ => 1) w := by
  intro w legal label
  rw [totalEvaluation_valid _ _ _ _ legal]
  unfold qTaggedMixedValue evaluate
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun σ _ => ?_
  change Fin g.vertices → Q × X at σ
  let a (v : Fin g.vertices) := (σ v).2
  let typed := taggedComponentDomains D restricted tag
  let marked (i : Fin u) (x : Q × X) := U i x.2
  let field : Fin g.vertices → X → K := qrimOriginalUnaryWeight w legal (extendedUnaries U D)
  let keep (v : Fin g.vertices) := (δ v = restricted → tag ((σ v).2) = (σ v).1)
  let edgeTerm (e : Fin g.edges.length) :=
    let H := g.toMultiGraph valid
    if (σ (H.src e)).1 = (σ (H.dst e)).1
    then M (label e) (a (H.src e)) (a (H.dst e))
    else 0
  have bin :
      (w.edges.map (binaryValue w.vertices b (taggedComponentMatrices M) σ)).prod =
        ∏ e, edgeTerm e := by
    change (g.edges.map (binaryValue g.vertices b (taggedComponentMatrices M) σ)).prod = _
    let f := binaryValue g.vertices b (taggedComponentMatrices M) σ
    calc
      _ = ((List.ofFn (fun e : Fin g.edges.length => g.edges[e.val])).map f).prod :=
        congrArg (fun rows => (rows.map f).prod) (List.ofFn_getElem (xs := g.edges)).symm
      _ = _ := by
        rw [List.map_ofFn,List.prod_ofFn]
        refine Finset.prod_congr rfl fun e _ => ?_
        have fit := valid.1 _ (List.getElem_mem e.isLt)
        simp only [f,Function.comp_apply,binaryValue,dite_eq_left fit]
        rfl
  have marks (j : ℕ × ℕ) (seen : j ∈ g.unaries) :
      unaryValue g.vertices u marked σ j = unaryValue g.vertices u U a j := by
    have fit := valid.2 j seen
    simp only [unaryValue,dite_eq_left fit]
    rfl
  have guard (v : Fin g.vertices) :
      (if keep v then (1 : K) else 0) * indicator (R := K) (D (δ v)) (a v) =
        indicator (R := K) (typed (δ v)) (σ v) := by
    by_cases old : a v ∈ D (δ v) <;> by_cases same : keep v <;>
      simp [indicator,typed,taggedComponentDomains,keep,a] at old same ⊢ <;>
      simp [old,same]
  have totalMarks (X' : Type) [Fintype X'] (U' : Fin u → X' → K) (D' : Fin 2 → Set X') (a' : Fin g.vertices → X') :
      (w.unaries.map (unaryValue w.vertices (u+2) (extendedUnaries U' D') a')).prod =
        (g.unaries.map (unaryValue g.vertices u U' a')).prod *
          ∏ v, indicator (R := K) (D' (δ v)) (a' v) := by
    change ((g.unaries ++ domainOccurrences (unaryTypes := u) g δ).map
      (unaryValue g.vertices (u+2) (extendedUnaries U' D') a')).prod = _
    rw [List.map_append,List.prod_append,originalUnaries_product g valid U' D' a',
      domainOccurrences_product g U' D' δ a']
  have original : (w.unaries.map (unaryValue w.vertices (u+2) (extendedUnaries U D) a)).prod =
      ∏ v : Fin g.vertices, field v (a v) :=
    qrim_original_unary_product w legal (extendedUnaries U D) a
  have retained :
      (∏ v, if keep v then field v (a v) else 0) =
        (g.unaries.map (unaryValue g.vertices u U a)).prod *
          ∏ v, indicator (R := K) (typed (δ v)) (σ v) := by
    calc
      _ = (∏ v, (if keep v then (1 : K) else 0)) * ∏ v, field v (a v) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ => ?_
        by_cases yes : keep v <;> simp [yes]
      _ = _ := by
        rw [← original,totalMarks X U D a,mul_left_comm]
        apply congrArg ((g.unaries.map (unaryValue g.vertices u U a)).prod * ·)
        exact (Finset.prod_mul_distrib.symm.trans
          (Finset.prod_congr rfl (fun v _ => guard v)))
  have sameKeep (v : Fin g.vertices) :
      (decide (δ v = restricted) = true → tag (σ v).2 = (σ v).1) ↔ keep v := by
    simp [keep]
  have keptProduct :
      (∏ v : Fin g.vertices,
        if decide (δ v = restricted) = true → tag (σ v).2 = (σ v).1 then field v (a v) else 0) =
      ∏ v : Fin g.vertices, if keep v then field v (a v) else 0 :=
    Finset.prod_congr rfl fun v _ => if_congr (sameKeep v) rfl rfl
  simp only [Finset.prod_const_one,one_mul]
  change (∏ e, edgeTerm e) *
      (∏ v : Fin g.vertices, if decide (δ v = restricted) = true → tag (σ v).2 = (σ v).1 then field v (a v) else 0) =
    ((w.edges.map (binaryValue w.vertices b (taggedComponentMatrices M) σ)).prod *
      (w.unaries.map (unaryValue w.vertices (u+2) (extendedUnaries marked typed) σ)).prod)
  rw [keptProduct,retained,bin,totalMarks (Q × X) marked typed σ,
    List.map_congr_left (fun j seen => marks j seen)]

end SymPlGH.TwoSorted
