module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueWalk
public import SymPlGH.Problem.Degree.DegreeWeighted

/-!
# The graph of a walk

Lemma 17.26 (the tree), Theorem 17.23. The positions of a valid walk with paired legs come
in pairs `{j, τ j}` (a down step and the up step out of its child, or the two legs of an off-tree
edge), exactly one of them outgoing. The graph of the walk (`walkGraph`) has the vertices of the
walk and one edge per outgoing position `j`, from the vertex of `τ j` to the vertex of `j`. Its
degrees are the degrees of the walk (`degree_walkGraph`), and for a symmetric `U` the edge factors
of the class sum of the walk are its edge factors (`walkEdges_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Geometry PlanarCounting.Statement

variable {steps : List WalkStep} (hv : ValidWalk steps) (hl : LegsPaired steps)

/-- The outgoing positions of a walk. -/
abbrev OutPos (steps : List WalkStep) := {j : Fin steps.length // outN steps j = true}

include hv in
/-- The vertex of each step is a valid vertex. -/
alias vertexAt_fin := SymPlGH.Evaluation.Ordinary.TypedRecord.vertexAt_lt

include hv hl

/-- **The graph of a walk**: an edge for each outgoing position `j`, from the vertex of `τ j` to
the vertex of `j`. -/
def walkGraph : MultiGraph (Fin (vertexCountN steps)) (OutPos steps) where
  src j := ⟨vertexAt steps (tauN steps j), vertexAt_fin hv (tauN_spec hv hl j.1.isLt).1⟩
  dst j := ⟨vertexAt steps j, vertexAt_fin hv j.1.isLt⟩

omit hv hl in
/-- Counting `j < m` satisfying `P` as a sum of indicators. -/
theorem filter_range_length_sum (P : ℕ → Prop) [DecidablePred P] : ∀ m : ℕ,
    ((List.range m).filter fun j => P j).length = ∑ i : Fin m, if P i then 1 else 0
  | 0 => rfl
  | m + 1 => by
    rw [filter_range_succ_length, filter_range_length_sum P m, Fin.sum_univ_castSucc]
    simp

omit hv hl in
/-- The positions at a vertex, counted over the positions. -/
theorem degreeAt_eq_sum (v : ℕ) :
    degreeAt steps v = ∑ i : Fin steps.length, if vertexAt steps i = v then 1 else 0 :=
  filter_range_length_sum _ _

/-- **The degrees of the graph of a walk are the degrees of the walk.** -/
theorem degree_walkGraph (v : Fin (vertexCountN steps)) :
    (walkGraph hv hl).degree v = degreeAt steps v := by
  classical
  have hsum : ∀ g : Fin steps.length → ℕ, ∑ e : OutPos steps, g e.1 =
      ∑ i : Fin steps.length, if outN steps i = true then g i else 0 := by
    intro g
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun x => by simp) g).symm
  have h1 : ∑ e : OutPos steps, (if vertexAt steps (tauN steps e.1) = v.val then 1 else 0) =
      ∑ i : Fin steps.length,
        if outN steps i = true then (if vertexAt steps (tauN steps i) = v.val then 1 else 0) else 0 :=
    hsum fun i => if vertexAt steps (tauN steps i) = v.val then 1 else 0
  have h2 : ∑ e : OutPos steps, (if vertexAt steps e.1 = v.val then 1 else 0) =
      ∑ i : Fin steps.length, if outN steps i = true then (if vertexAt steps i = v.val then 1 else 0) else 0 :=
    hsum fun i => if vertexAt steps i = v.val then 1 else 0
  have hdeg : (walkGraph hv hl).degree v =
      ∑ e : OutPos steps, (if vertexAt steps (tauN steps e.1) = v.val then 1 else 0) +
        ∑ e : OutPos steps, (if vertexAt steps e.1 = v.val then 1 else 0) := by
    unfold MultiGraph.degree
    rw [Finset.card_filter, Finset.card_filter]
    congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_ <;> simp [walkGraph, Fin.ext_iff]
  rw [hdeg, h1, h2, degreeAt_eq_sum,
    ← Equiv.sum_comp (tauPerm hv hl) (fun i : Fin steps.length =>
      if outN steps i = true then (if vertexAt steps (tauN steps i) = v.val then 1 else 0) else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hτ : ((tauPerm hv hl) i).val = tauN steps i := rfl
  simp only [hτ, (tauN_spec hv hl i.isLt).2.2, outN_tauN hv hl i.isLt]
  cases outN steps i <;> simp

omit hl in
/-- The matching `τ` pairs down steps with up steps. -/
theorem tag_tauN {i : ℕ} (hi : i < steps.length) :
    (tagAt steps i = 0 → tagAt steps (tauN steps i) = 1) ∧
    (tagAt steps i = 1 → tagAt steps (tauN steps i) = 0) := by
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · obtain ⟨p, hup, -, -, htag, -⟩ := upOf_childAt hv hi h0
    have : tauN steps i = upOf steps (childAt steps i) := by simp [tauN, h0]
    rw [this, hup]; exact htag
  · have : tauN steps i = downInto steps (vertexAt steps i) := by simp [tauN, h1]
    rw [this]; exact (upOf_eq_of_up hv hi h1).2.1

variable {n : ℕ} {𝕜 : Type} [CommRing 𝕜] (c₀ : Fin n)

/-- **The edge factors of the class sum of a walk** are the edge factors of its graph, for a
symmetric `U`. -/
theorem walkEdges_eq (U : Fin n → Fin n → 𝕜) (hsym : ∀ C D, U C D = U D C)
    (σ : Fin (vertexCountN steps) → Fin n) :
    (∏ k ∈ Finset.range steps.length, if tagAt steps k = 0 then
      U (vcol c₀ σ (childAt steps k)) (vcol c₀ σ (vertexAt steps k)) else 1) *
    (∏ k ∈ Finset.range steps.length, if OutLeg steps k then
      U (vcol c₀ σ (vertexAt steps (tauN steps k))) (vcol c₀ σ (vertexAt steps k)) else 1) =
      ∏ e : OutPos steps, U (σ ((walkGraph hv hl).src e)) (σ ((walkGraph hv hl).dst e)) := by
  classical
  set F : ℕ → 𝕜 := fun i => U (vcol c₀ σ (vertexAt steps (tauN steps i))) (vcol c₀ σ (vertexAt steps i))
    with hF
  have hvc : ∀ {x : ℕ} (h : x < vertexCountN steps), σ ⟨x, h⟩ = vcol c₀ σ x := fun h => by
    simp [vcol, h]
  have hrhs : ∏ e : OutPos steps, U (σ ((walkGraph hv hl).src e)) (σ ((walkGraph hv hl).dst e)) =
      ∏ i : Fin steps.length, if outN steps i = true then F i else 1 := by
    rw [← Finset.prod_filter, Finset.prod_subtype (p := fun i : Fin steps.length => outN steps i = true)
      (Finset.univ.filter fun i : Fin steps.length => outN steps i = true) (fun x => by simp)
      (fun i : Fin steps.length => F i)]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp only [walkGraph, hvc, hF]
  rw [hrhs, Finset.prod_range, Finset.prod_range]
  have htree : ∀ i : Fin steps.length, (if tagAt steps i = 0 then
      U (vcol c₀ σ (childAt steps i)) (vcol c₀ σ (vertexAt steps i)) else 1) =
      (if tagAt steps i = 0 ∧ outN steps i = true then F i else 1) *
      (if tagAt steps i = 0 ∧ outN steps i = false then F (tauN steps i) else 1) := by
    intro i
    by_cases h0 : tagAt steps i = 0
    · obtain ⟨p, hup, -, -, -, hvert⟩ := upOf_childAt hv i.isLt h0
      have hτ : tauN steps i = upOf steps (childAt steps i) := by simp [tauN, h0]
      have hττ := (tauN_spec hv hl i.isLt).2.2
      cases ho : outN steps i
      · simp only [h0, true_and, Bool.false_eq_true, and_false, ↓reduceIte, one_mul, hF, hττ]
        rw [hτ, hup, hvert, hsym]
      · simp only [h0, true_and, and_true, ↓reduceIte, Bool.true_eq_false, mul_one, hF]
        rw [hτ, hup, hvert]
    · simp [h0]
  have hsecond : ∏ i : Fin steps.length,
      (if tagAt steps i = 0 ∧ outN steps i = false then F (tauN steps i) else 1) =
      ∏ i : Fin steps.length, (if tagAt steps i = 1 ∧ outN steps i = true then F i else 1) := by
    rw [← Equiv.prod_comp (tauPerm hv hl) (fun i : Fin steps.length =>
      if tagAt steps i = 1 ∧ outN steps i = true then F i else 1)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hτ : ((tauPerm hv hl) i).val = tauN steps i := rfl
    simp only [hτ, outN_tauN hv hl i.isLt]
    have ht := tag_tauN hv i.isLt
    rcases tag_cases hv i.isLt with h | h | h
    · simp [h, ht.1 h]
    · simp [h, ht.2 h]
    · have := (tauN_leg2 hl i.isLt h).2
      simp [h, this]
  simp_rw [htree]
  rw [Finset.prod_mul_distrib, hsecond, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases tag_cases hv i.isLt with h | h | h <;> cases ho : outN steps i <;> simp [h, ho, OutLeg, hF]

end SymPlGH.Evaluation.Ordinary.TypedRecord
