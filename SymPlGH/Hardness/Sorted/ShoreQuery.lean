module

public import SymPlGH.Hardness.Sorted.ShorePlanar
public import SymPlGH.Hardness.Sorted.ShorePropagation
public import PlanarHom.PrescribedDomainQueryPromises
public import PlanarHom.MixedTotalEvaluation

/-!
# The typed queries of a connected graph

For a connected graph over the piecewise labels `M`, at most two shore
assignments contribute: the propagated assignments of root shore `0` and `1`
(`shoreOf`), each when it is consistent, has the prescribed root shore and is
live. Each contributing assignment gives one typed query: the piece rewrite
with the identity edges contracted, the classes carrying their shores as
prescribed domains (`queryOf`, `queries`). The value of the graph is the sum
of the values of its queries (`evaluate_eq_sum_queries`). The degenerate cases
are part of the statement: an assignment that is not consistent, or not live
(a zero piece, or an identity piece across the shores), gives no query, and a
single isolated vertex gives the two queries of one vertex, of total value
`|D₀| + |D₁|`. The queries are typed for the policies of the language and plane
(`queries_encoded`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.ShoreRewrite

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open PlanarHom.GraphComponentCode
open scoped BigOperators Classical

variable {a b : ℕ} (kind : Fin b → Fin 2 → Fin 2 → PieceKind a) (π : Fin b → Equiv.Perm (Fin 2))

/-- The query of root shore `s`, when that assignment contributes. -/
def queryOf (g : MixedCode) (s : Fin 2) : Option MixedCode :=
  if Consistent π (shoreOf π g s) g ∧ shoreOf π g s 0 = s ∧ Live kind (shoreOf π g s) g then
    some (withDomains (unaryTypes := 0) (contract a (relabel kind (shoreOf π g s) g))
      (fun c => shoreOf π g s (classRep a (relabel kind (shoreOf π g s) g) c.val)))
  else none

/-- **The typed queries of a connected graph.** -/
def queries (g : MixedCode) : List MixedCode := ([0, 1] : List (Fin 2)).filterMap (queryOf kind π g)

section Value

variable {C R : Type} [Fintype C] [DecidableEq C] [CommSemiring R]
  (tag : C → Fin 2) (M : Fin b → Matrix C C R) (N : Fin a → Matrix C C R)
  (spec : KindSpec tag M N kind) (shores : ∀ j x y, M j x y ≠ 0 → tag y = π j (tag x))

include shores in
/-- A shore assignment with a nonzero restricted value is consistent. -/
theorem consistent_of_restricted_ne_zero (g : MixedCode) (hg : g.Valid b 0) (τ : ℕ → Fin 2)
    (h : evaluateRestricted g hg M (fun i : Fin 0 => i.elim0) (fun _ => (1 : R)) (shoreDomains tag)
      (fun v => τ v.val) ≠ 0) : Consistent π τ g := by
  intro e he
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hA : Allowed (shoreDomains tag) (fun v : Fin g.vertices => τ v.val) σ
  · rw [ite_eq_left hA] at hσ
    have hv := hg.1 e he
    have hedge : binaryValue g.vertices b M σ e ≠ 0 := fun h0 => hσ (by
      rw [List.prod_eq_zero (List.mem_map.mpr ⟨e, he, h0⟩), mul_zero, zero_mul])
    simp only [binaryValue, hv.1, hv.2.1, hv.2.2, and_self, ↓reduceDIte] at hedge
    have := shores _ _ _ hedge
    have h1 : tag (σ ⟨e.1, hv.1⟩) = τ e.1 := hA ⟨e.1, hv.1⟩
    have h2 : tag (σ ⟨e.2.1, hv.2.1⟩) = τ e.2.1 := hA ⟨e.2.1, hv.2.1⟩
    rw [h1, h2] at this
    rw [this]
    simp only [piN, hv.2.2, ↓reduceDIte]
  · exact absurd (ite_eq_right hA) hσ

include shores in
/-- The contribution of the propagated assignment of root shore `s`. -/
theorem restricted_fibre (g : MixedCode) (hg : g.Valid b 0) (hn : 0 < g.vertices)
    (conn : ∀ v < g.vertices, Reach g.edges 0 v) (s : Fin 2) :
    ∑ τ ∈ Finset.univ.filter (fun τ : Fin g.vertices → Fin 2 => τ ⟨0, hn⟩ = s),
        evaluateRestricted g hg M (fun i : Fin 0 => i.elim0) (fun _ => (1 : R)) (shoreDomains tag) τ =
      if Consistent π (shoreOf π g s) g ∧ shoreOf π g s 0 = s then
        evaluateRestricted g hg M (fun i : Fin 0 => i.elim0) (fun _ => (1 : R)) (shoreDomains tag)
          (fun v => shoreOf π g s v.val)
      else 0 := by
  let ext : (Fin g.vertices → Fin 2) → ℕ → Fin 2 := fun τ v => if h : v < g.vertices then τ ⟨v, h⟩ else 0
  have hext : ∀ τ : Fin g.vertices → Fin 2, (fun v : Fin g.vertices => ext τ v.val) = τ := fun τ => by
    funext v; simp [ext, v.isLt]
  -- a nonzero fibre member is the propagated assignment
  have key : ∀ τ : Fin g.vertices → Fin 2, τ ⟨0, hn⟩ = s →
      evaluateRestricted g hg M (fun i : Fin 0 => i.elim0) (fun _ => (1 : R)) (shoreDomains tag) τ ≠ 0 →
      (∀ v (hv : v < g.vertices), shoreOf π g s v = τ ⟨v, hv⟩) := by
    intro τ h0 hne v hv
    have hc : Consistent π (ext τ) g := by
      apply consistent_of_restricted_ne_zero π tag M shores g hg (ext τ)
      rwa [hext]
    have hs : ext τ 0 = s := by simp [ext, hn, h0]
    have := shoreOf_eq π hg hn conn hc hv
    rw [hs] at this
    rw [this]
    simp [ext, hv]
  have propagated : ∀ τ : Fin g.vertices → Fin 2, τ ⟨0, hn⟩ = s →
      evaluateRestricted g hg M (fun i : Fin 0 => i.elim0) (fun _ => (1 : R)) (shoreDomains tag) τ ≠ 0 →
      Consistent π (shoreOf π g s) g ∧ shoreOf π g s 0 = s ∧ τ = fun v => shoreOf π g s v.val := by
    intro τ h0 hne
    have hk := key τ h0 hne
    have hc : Consistent π (ext τ) g := by
      apply consistent_of_restricted_ne_zero π tag M shores g hg (ext τ)
      rwa [hext]
    refine ⟨fun e he => ?_, by rw [hk 0 hn, h0], funext fun v => (hk v v.isLt).symm⟩
    have hv := hg.1 e he
    rw [hk _ hv.1, hk _ hv.2.1]
    have := hc e he
    simp only [ext, hv.1, hv.2.1, dite_true] at this
    exact this
  split_ifs with hcond
  · rw [Finset.sum_eq_single_of_mem (fun v => shoreOf π g s v.val)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.2⟩)]
    intro τ hτ hne
    by_contra hz
    exact hne (propagated τ (Finset.mem_filter.mp hτ).2 hz).2.2
  · refine Finset.sum_eq_zero fun τ hτ => ?_
    by_contra hz
    obtain ⟨h1, h2, -⟩ := propagated τ (Finset.mem_filter.mp hτ).2 hz
    exact hcond ⟨h1, h2⟩

include spec in
/-- The value of one query. -/
theorem query_value (g : MixedCode) (hg : g.Valid b 0) (s : Fin 2)
    (live : Live kind (shoreOf π g s) g) :
    evaluateRestricted g hg M (fun i : Fin 0 => i.elim0) (fun _ => (1 : R)) (shoreDomains tag)
        (fun v => shoreOf π g s v.val) =
      totalEvaluation N (extendedUnaries (fun i : Fin 0 => i.elim0) (shoreDomains tag)) (fun _ => (1 : R))
        (withDomains (unaryTypes := 0) (contract a (relabel kind (shoreOf π g s) g))
          (fun c => shoreOf π g s (classRep a (relabel kind (shoreOf π g s) g) c.val))) := by
  set τ := shoreOf π g s
  have hg1 := relabel_valid kind τ hg
  have hτ : ∀ e ∈ (relabel kind τ g).edges, e.2.2 = a → τ e.1 = τ e.2.1 := by
    intro e he hl
    obtain ⟨e₀, he₀, hmem⟩ := List.mem_flatMap.mp he
    have h3 := (hg.1 e₀ he₀).2.2
    obtain ⟨-, hid⟩ := live e₀ he₀ h3
    simp only [rewriteEdge, h3, ↓reduceDIte] at hmem
    split at hmem
    · simp at hmem
    · rename_i hk
      simp only [List.mem_singleton] at hmem
      subst hmem
      exact hid hk
    · rename_i i _
      simp only [List.mem_singleton] at hmem
      subst hmem
      simp only at hl
      exact absurd hl (by have := i.isLt; omega)
    · rename_i i p _
      obtain ⟨-, rfl⟩ := List.mem_replicate.mp hmem
      simp only at hl
      exact absurd hl (by have := i.isLt; omega)
  rw [restricted_relabel tag M N kind spec τ _ _ g hg live,
    restricted_contract tag N (relabel kind τ g) hg1 τ hτ,
    totalEvaluation_valid _ _ _ _ (withDomains_valid _ (contract_valid hg1) _),
    evaluate_withDomains]

include spec shores in
/-- **The value of a connected graph is the sum of the values of its queries.** -/
theorem evaluate_eq_sum_queries (g : MixedCode) (hg : g.Valid b 0) (hn : 0 < g.vertices)
    (conn : ∀ v < g.vertices, Reach g.edges 0 v) :
    g.evaluate hg M (fun i : Fin 0 => i.elim0) (fun _ => (1 : R)) =
      ((queries kind π g).map (totalEvaluation N
        (extendedUnaries (fun i : Fin 0 => i.elim0) (shoreDomains tag)) (fun _ => (1 : R)))).sum := by
  rw [evaluate_eq_sum_restricted tag M _ _ g hg,
    ← Finset.sum_fiberwise Finset.univ (fun τ : Fin g.vertices → Fin 2 => τ ⟨0, hn⟩)]
  simp only [restricted_fibre π tag M shores g hg hn conn, Fin.sum_univ_two]
  have term : ∀ t : Fin 2,
      (if Consistent π (shoreOf π g t) g ∧ shoreOf π g t 0 = t then
        evaluateRestricted g hg M (fun i : Fin 0 => i.elim0) (fun _ => (1 : R)) (shoreDomains tag)
          (fun v => shoreOf π g t v.val) else 0) =
      ((queryOf kind π g t).map (totalEvaluation N
        (extendedUnaries (fun i : Fin 0 => i.elim0) (shoreDomains tag)) (fun _ => (1 : R)))).getD 0 := by
    intro t
    unfold queryOf
    by_cases hc : Consistent π (shoreOf π g t) g ∧ shoreOf π g t 0 = t
    · rw [ite_eq_left hc]
      by_cases hl : Live kind (shoreOf π g t) g
      · rw [ite_eq_left ⟨hc.1, hc.2, hl⟩]
        exact query_value kind π tag M N spec g hg t hl
      · rw [ite_eq_right (fun h => hl h.2.2)]
        exact restricted_eq_zero tag M N kind spec _ _ _ g hg hl
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩)]
      rfl
  rw [term 0, term 1]
  unfold queries
  simp only [List.filterMap_cons, List.filterMap_nil]
  cases queryOf kind π g 0 <;> cases queryOf kind π g 1 <;> simp

end Value

/-- The shores of the classes: every vertex has the shore of its class
representative, when identity edges stay on one shore. -/
theorem classRep_shore {g : MixedCode} (hg : g.Valid (a + 1) 0) (τ : ℕ → Fin 2)
    (hτ : ∀ e ∈ g.edges, e.2.2 = a → τ e.1 = τ e.2.1) {x : ℕ} (hx : x < g.vertices) :
    τ (classRep a g (classOf a g x)) = τ x := by
  obtain ⟨hr, hc⟩ := classRep_spec (a := a) (g := g) (classOf_lt hx)
  exact reach_const τ hτ ((classOf_eq_iff hg hr hx).mp hc)

/-- Identity edges of a live rewrite stay on one shore. -/
theorem relabel_identity_shore {g : MixedCode} (hg : g.Valid b 0) {τ : ℕ → Fin 2}
    (live : Live kind τ g) : ∀ e ∈ (relabel kind τ g).edges, e.2.2 = a → τ e.1 = τ e.2.1 := by
  intro e he hl
  obtain ⟨e₀, he₀, hmem⟩ := List.mem_flatMap.mp he
  have h3 := (hg.1 e₀ he₀).2.2
  obtain ⟨-, hid⟩ := live e₀ he₀ h3
  simp only [rewriteEdge, h3, ↓reduceDIte] at hmem
  split at hmem
  · simp at hmem
  · rename_i hk
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact hid hk
  · rename_i i _
    simp only [List.mem_singleton] at hmem
    subst hmem
    simp only at hl
    exact absurd hl (by have := i.isLt; omega)
  · rename_i i p _
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp hmem
    simp only at hl
    exact absurd hl (by have := i.isLt; omega)

/-- **The queries are typed for the policies and plane.** -/
theorem queries_encoded (B : Fin a → Fin 2 → Fin 2 → Prop)
    (policy : ∀ j s t i, (kind j s t = .placed i ∨ ∃ p, kind j s t = .power i p) → B i s t)
    (T : Fin 0 → Fin 2 → Prop) {g : MixedCode} (hg : g.PlanarValid b 0) :
    ∀ c ∈ queries kind π g, PrescribedDomains.EncodedGraph B T c := by
  intro c hc
  obtain ⟨t, -, hq⟩ := List.mem_filterMap.mp hc
  unfold queryOf at hq
  split_ifs at hq with hcond
  obtain ⟨-, -, live⟩ := hcond
  simp only [Option.some.injEq] at hq
  subst hq
  set τ := shoreOf π g t
  have hg1 := relabel_valid kind τ hg.1
  have hτ := relabel_identity_shore kind hg.1 live
  have hp2 := contract_planarValid (relabel_planarValid kind τ hg)
  refine PrescribedDomains.encodedInput_encode_withDomains (hg := contract_valid hg1) ?_ hp2.2
  refine ⟨fun e he => ?_, fun u hu => by simp [contract] at hu⟩
  obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp he
  obtain ⟨he₁, hne⟩ := List.mem_filter.mp he₁
  have hne' : e₁.2.2 ≠ a := by simpa using hne
  have hv1 := hg1.1 e₁ he₁
  simp only
  rw [classRep_shore hg1 τ hτ hv1.1, classRep_shore hg1 τ hτ hv1.2.1]
  obtain ⟨e₀, he₀, hmem⟩ := List.mem_flatMap.mp he₁
  have h3 := (hg.1.1 e₀ he₀).2.2
  simp only [rewriteEdge, h3, ↓reduceDIte] at hmem
  split at hmem
  · simp at hmem
  · simp only [List.mem_singleton] at hmem
    subst hmem
    exact absurd rfl hne'
  · rename_i i hk
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact policy _ _ _ i (Or.inl hk)
  · rename_i i p hk
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp hmem
    exact policy _ _ _ i (Or.inr ⟨p, hk⟩)

end SymPlGH.Hardness.Sorted.ShoreRewrite
