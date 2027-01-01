module

public import SymPlGH.Paper.OrderEight.PlanarStrandsPlane
public import Mathlib.Data.Sym.Card

/-!
# Counting the common edges (the count after Lemma 50.9)

Each edge of a multigraph carries two branches, a first and a second strand. For a set `𝒫` of
strands let `X_𝒫` be the set of the edges at which exactly one of the two branches lies in `𝒫`,
and for distinct strands `P`, `P'` let `cr(P, P')` be the number of edges at which one branch is
`P` and the other is `P'`. For sets `𝒫₁, …, 𝒫_k` of strands, `k ≥ 1`,

  `|X_{𝒫₁} ∩ ⋯ ∩ X_{𝒫_k}| = ∑_{{P,P'}} cr(P,P') ∏_j [exactly one of P, P' is in 𝒫_j]`,

the sum being over the unordered pairs of distinct strands. An edge lies in every `X_{𝒫_j}`
exactly when its branches are distinct strands `P`, `P'` and for every `j` exactly one of them is
in `𝒫_j`. The count holds for any assignment of branches; we state it also for the left-right
paths of a plane multigraph (`strandDescriptionOfPlane`).
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEight

open PlanarCounting.Statement Finset

variable {E S : Type} [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S]

/-- Exactly one of the strands `P`, `P'` lies in the set `Ps`. -/
abbrev ExactlyOneIn (Ps : Finset S) (P P' : S) : Prop :=
  (P ∈ Ps ∧ P' ∉ Ps) ∨ (P' ∈ Ps ∧ P ∉ Ps)

omit [Fintype S] [DecidableEq S] in
theorem exactlyOneIn_comm (Ps : Finset S) (P P' : S) :
    ExactlyOneIn Ps P P' ↔ ExactlyOneIn Ps P' P :=
  Or.comm

omit [Fintype S] [DecidableEq S] in
theorem not_exactlyOneIn_self (Ps : Finset S) (P : S) : ¬ ExactlyOneIn Ps P P := by
  simp [ExactlyOneIn]

/-- The edges at which exactly one of the two branches lies in the set `Ps` of strands. -/
def branchCut (b₁ b₂ : E → S) (Ps : Finset S) : Finset E :=
  univ.filter fun e => ExactlyOneIn Ps (b₁ e) (b₂ e)

/-- The number of edges at which one branch is `P` and the other is `P'`. -/
noncomputable def crossingNumber (b₁ b₂ : E → S) (P P' : S) : ℕ :=
  pairNumber b₁ b₂ (P, P') + pairNumber b₁ b₂ (P', P)

/-- The summand of the count at the pair `{P, P'}`:
`cr(P,P') ∏_j [exactly one of P, P' is in Ps_j]`. -/
noncomputable def commonEdgeTerm {ι : Type} [Fintype ι] (b₁ b₂ : E → S) (Ps : ι → Finset S)
    (P P' : S) : ℕ :=
  crossingNumber b₁ b₂ P P' * ∏ j, if ExactlyOneIn (Ps j) P P' then 1 else 0

omit [DecidableEq E] [Fintype S] in
theorem commonEdgeTerm_symm {ι : Type} [Fintype ι] (b₁ b₂ : E → S) (Ps : ι → Finset S)
    (P P' : S) : commonEdgeTerm b₁ b₂ Ps P P' = commonEdgeTerm b₁ b₂ Ps P' P := by
  unfold commonEdgeTerm crossingNumber
  rw [Nat.add_comm]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by simp only [exactlyOneIn_comm]

/-- The summand as a function of the unordered pair `{P, P'}`. -/
noncomputable def commonEdgeTermSym2 {ι : Type} [Fintype ι] (b₁ b₂ : E → S)
    (Ps : ι → Finset S) : Sym2 S → ℕ :=
  Sym2.lift ⟨commonEdgeTerm b₁ b₂ Ps, commonEdgeTerm_symm b₁ b₂ Ps⟩

/-- **Counting the common edges.** For a nonempty finite family of sets `Ps_j` of strands,
the number of edges lying in every `X_{Ps_j}` is the sum over unordered pairs `{P, P'}` of
distinct strands of `cr(P,P') ∏_j [exactly one of P, P' is in Ps_j]`. -/
theorem card_branchCut_all {ι : Type} [Fintype ι] [Nonempty ι] (b₁ b₂ : E → S)
    (Ps : ι → Finset S) :
    (univ.filter fun e => ∀ j, e ∈ branchCut b₁ b₂ (Ps j)).card =
      ∑ z ∈ (univ : Finset (Sym2 S)).filter (fun z => ¬ z.IsDiag),
        commonEdgeTermSym2 b₁ b₂ Ps z := by
  classical
  set A := univ.filter fun e => ∀ j, e ∈ branchCut b₁ b₂ (Ps j) with hA
  have hmaps : ∀ e ∈ A, s(b₁ e, b₂ e) ∈ (univ : Finset (Sym2 S)).filter (fun z => ¬ z.IsDiag) := by
    intro e he
    simp only [hA, branchCut, mem_filter, mem_univ, true_and] at he
    simp only [mem_filter, mem_univ, true_and, Sym2.mk_isDiag_iff]
    intro h
    obtain ⟨j⟩ := ‹Nonempty ι›
    have := he j
    rw [h] at this
    exact not_exactlyOneIn_self _ _ this
  rw [card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun z hz => ?_
  induction z using Sym2.ind with
  | _ P P' =>
  simp only [mem_filter, mem_univ, true_and, Sym2.mk_isDiag_iff] at hz
  simp only [commonEdgeTermSym2, Sym2.lift_mk, commonEdgeTerm, crossingNumber,
    Finset.prod_boole, mem_univ, true_implies]
  have hfib : A.filter (fun e => s(b₁ e, b₂ e) = s(P, P')) =
      if ∀ j, ExactlyOneIn (Ps j) P P' then
        (univ.filter fun e => (b₁ e, b₂ e) = (P, P')) ∪
          univ.filter fun e => (b₁ e, b₂ e) = (P', P)
      else ∅ := by
    ext e
    simp only [hA, branchCut, mem_filter, mem_univ, true_and, Sym2.eq_iff, Prod.mk.injEq]
    split_ifs with hx
    · simp only [mem_union, mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨fun j => ?_, h⟩
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hx j
        · rw [h1, h2]; exact (exactlyOneIn_comm _ _ _).1 (hx j)
    · simp only [Finset.notMem_empty, iff_false, not_and]
      intro hall h
      apply hx
      intro j
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact hall j
      · rw [← h1, ← h2]; exact (exactlyOneIn_comm _ _ _).1 (hall j)
  rw [hfib]
  split_ifs with hx
  · rw [card_union_of_disjoint, mul_one]
    · unfold pairNumber
      congr
    · rw [Finset.disjoint_filter]
      intro e _ h1 h2
      rw [h1, Prod.mk.injEq] at h2
      exact hz h2.1
  · simp

/-- **Counting the common edges, for `k ≥ 1` sets** `Ps₁, …, Ps_k` of strands. -/
theorem card_branchCut_all_fin {k : ℕ} (hk : 0 < k) (b₁ b₂ : E → S) (Ps : Fin k → Finset S) :
    (univ.filter fun e => ∀ j, e ∈ branchCut b₁ b₂ (Ps j)).card =
      ∑ z ∈ (univ : Finset (Sym2 S)).filter (fun z => ¬ z.IsDiag),
        commonEdgeTermSym2 b₁ b₂ Ps z :=
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  by convert card_branchCut_all b₁ b₂ Ps

open Classical in
/-- **Counting the common edges of left-right paths.** For a plane multigraph `G` with its
left-right paths, and sets `Ps₁, …, Ps_k` of them with `k ≥ 1`, the number of edges at which,
for every `j`, exactly one branch lies on a path of `Ps_j` is the sum over unordered pairs
`{P, P'}` of distinct paths of `cr(P,P') ∏_j [exactly one of P, P' is in Ps_j]`. -/
theorem card_common_edges_of_isPlane {V : Type} [Fintype V] [DecidableEq V]
    (G : MultiGraph V E) (hplane : G.IsPlane) {k : ℕ} (hk : 0 < k)
    (Ps : Fin k → Finset (strandDescriptionOfPlane G hplane).Strand) :
    (univ.filter fun e => ∀ j, e ∈ branchCut (strandDescriptionOfPlane G hplane).first
        (strandDescriptionOfPlane G hplane).second (Ps j)).card =
      ∑ z ∈ (univ : Finset (Sym2 (strandDescriptionOfPlane G hplane).Strand)).filter
          (fun z => ¬ z.IsDiag),
        commonEdgeTermSym2 (strandDescriptionOfPlane G hplane).first
          (strandDescriptionOfPlane G hplane).second Ps z :=
  card_branchCut_all_fin hk (strandDescriptionOfPlane G hplane).first
    (strandDescriptionOfPlane G hplane).second Ps

end SymPlGH.Paper.OrderEight
