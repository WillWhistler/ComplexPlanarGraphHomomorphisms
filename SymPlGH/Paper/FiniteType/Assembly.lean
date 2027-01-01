module

public import SymPlGH.Paper.FiniteType.Evaluators
public import SymPlGH.Paper.FiniteType.FlatGadgets
public import SymPlGH.Paper.FiniteType.BlockFRTStatement

/-!
# Finite type of the matrix gives a polynomial-time algorithm

The assembly over support components of Theorem E. A matrix is in FP when
each of its support blocks is (`supportBlocks_publicFP_iff`). A block of one
colour is in FP. A block with at least two colours inherits finite raw type
from the matrix, so its binary gadget values are flat and the Normal form
lemma makes it a periodic lift in its mode: a complete looped block is an
ordinary sheet, a complete bipartite block is the symmetric double of a
sorted sheet. Each sheet inherits finite raw type, and the terminal
evaluation theorems give FP.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.FiniteType

open SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.FiniteType
open PlanarCounting.Statement (ExactFieldPresentation)

section Component

variable {q : ℕ} (P : Presentation q) (c : SupportComponent P)

theorem mem_range_subsetColourEmbedding_iff (x : Fin q) :
    x ∈ Set.range (subsetColourEmbedding (supportBlockFinset P c)) ↔ x ∈ c.supp := by
  constructor
  · rintro ⟨i, rfl⟩
    exact (mem_supportBlockFinset P c _).mp (subsetIndexEquiv (supportBlockFinset P c) i).property
  · intro hx
    refine ⟨(subsetIndexEquiv (supportBlockFinset P c)).symm
      ⟨x, (mem_supportBlockFinset P c x).mpr hx⟩, ?_⟩
    change ((subsetIndexEquiv _) ((subsetIndexEquiv _).symm _)).val = x
    rw [Equiv.apply_symm_apply]

/-- A support component is closed under the support of the matrix. -/
theorem supportComponent_closed (x y : Fin q) (hxy : P.interaction.table x y ≠ 0) :
    x ∈ Set.range (subsetColourEmbedding (supportBlockFinset P c)) ↔
      y ∈ Set.range (subsetColourEmbedding (supportBlockFinset P c)) := by
  rw [mem_range_subsetColourEmbedding_iff, mem_range_subsetColourEmbedding_iff]
  by_cases h : x = y
  · rw [h]
  · exact c.mem_supp_congr_adj (G := PlanarHom.RootedRestriction.colorSupport
      P.interaction.table P.interaction.symmetric) ⟨h, hxy⟩

/-- Finite raw type passes to a support block. -/
theorem supportBlock_ordinaryFRT (hS : SubmatrixFRT)
    (h : OrdinaryFRT (Matrix.of P.interaction.table)) :
    OrdinaryFRT (Matrix.of (P.restrictToFinset (supportBlockFinset P c)).interaction.table) :=
  hS (Matrix.of P.interaction.table) (subsetColourEmbedding (supportBlockFinset P c))
    (subsetColourEmbedding (supportBlockFinset P c)).injective
    (fun x y hxy => supportComponent_closed P c x y hxy) h

/-- The complex matrix of a support block has connected support. -/
theorem supportBlock_connected :
    (supportGraph fun i j : Fin (Fintype.card (SubsetColour q (supportBlockFinset P c))) =>
      P.field.complexEmbedding
        ((P.restrictToFinset (supportBlockFinset P c)).interaction.table i j)).Connected := by
  let S := supportBlockFinset P c
  let toIdx : c.supp → Fin (Fintype.card (SubsetColour q S)) := (supportBlockIndexEquiv P c).symm
  have emb_toIdx : ∀ u : c.supp, subsetColourEmbedding S (toIdx u) = u.val := by
    intro u
    rw [← supportBlockIndexEquiv_val]
    exact congrArg Subtype.val ((supportBlockIndexEquiv P c).apply_symm_apply u)
  let f : c.toSimpleGraph →g supportGraph fun i j : Fin (Fintype.card (SubsetColour q S)) =>
      P.field.complexEmbedding ((P.restrictToFinset S).interaction.table i j) :=
    { toFun := fun u => toIdx ⟨u.1, u.2⟩
      map_rel' := by
        rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
        have huv' : u ≠ v ∧ P.interaction.table u v ≠ 0 := huv
        refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun heq => huv'.1 ?_, Or.inl ?_⟩
        · have := congrArg (subsetColourEmbedding S) heq
          rwa [emb_toIdx, emb_toIdx] at this
        · have e1 := emb_toIdx ⟨u, hu⟩
          have e2 := emb_toIdx ⟨v, hv⟩
          show P.field.complexEmbedding (P.interaction.table
            (subsetColourEmbedding S (toIdx ⟨u, hu⟩))
            (subsetColourEmbedding S (toIdx ⟨v, hv⟩))) ≠ 0
          rw [e1, e2, map_ne_zero]
          exact huv'.2 }
  refine c.connected_toSimpleGraph.map f ?_
  intro i
  refine ⟨⟨(supportBlockIndexEquiv P c i).val, (supportBlockIndexEquiv P c i).property⟩, ?_⟩
  exact (supportBlockIndexEquiv P c).symm_apply_apply i

end Component

/-- A block whose rectangular part is a sorted sheet of finite raw type is in
FP, through the symmetric double of the block. -/
theorem fp_of_bipartite {q : ℕ} (Q : Presentation q) (side : Fin q → Bool)
    (support : ∀ i j, Q.interaction.table i j = 0 ↔ side i = side j)
    (sheet : (EdgeProblem.sorted Q.field (bipartiteBlockPresentation Q side).block).IsSheet)
    (finite : (EdgeProblem.sorted Q.field (bipartiteBlockPresentation Q side).block).FRT) :
    HasPolynomialTimeAlgorithm Q := by
  have fp : HasPolynomialTimeAlgorithm (bipartiteBlockPresentation Q
    side).symmetricBlockPresentation :=
    fp_of_sheet_frt sheet finite
  have sameValue : value Q = value (bipartiteBlockPresentation Q side).symmetricBlockPresentation :=
    funext (value_eq_of_matrix_relabel Q
      (bipartiteBlockPresentation Q side).symmetricBlockPresentation.interaction
      (bipartiteBlockColourEquiv side) (bipartiteBlock_matrix_relabel Q side support))
  unfold HasPolynomialTimeAlgorithm at fp ⊢
  rw [sameValue]
  exact fp

/-- **Theorem E from its three lemmas.** Given the Normal form lemma and the
inheritance of finite raw type by support blocks and by bipartite blocks,
every symmetric algebraic matrix of finite type has a polynomial-time
algorithm. -/
theorem hasPolynomialTimeAlgorithm_of_frt_of (hN : NormalFormLemma) (hS : SubmatrixFRT)
    (hB : BipartiteBlockFRT) {q : ℕ} (P : Presentation q)
    (h : OrdinaryFRT (Matrix.of P.interaction.table)) : HasPolynomialTimeAlgorithm P := by
  classical
  rw [supportBlocks_publicFP_iff]
  intro c
  set Q := P.restrictToFinset (supportBlockFinset P c) with hQdef
  have hQ : OrdinaryFRT (Matrix.of Q.interaction.table) := supportBlock_ordinaryFRT P c hS h
  by_cases small : Fintype.card (SubsetColour q (supportBlockFinset P c)) ≤ 1
  · exact hasPolynomialTimeAlgorithm_of_domain_le_one Q small
  let ι := Q.field.complexEmbedding
  let N : Matrix (Fin (Fintype.card (SubsetColour q (supportBlockFinset P c))))
      (Fin (Fintype.card (SubsetColour q (supportBlockFinset P c)))) ℂ :=
    fun i j => ι (Q.interaction.table i j)
  have flat := flat_of_ordinaryFRT (Matrix.of Q.interaction.table) ι hQ
  have hsymm : N.IsSymm := by
    ext i j
    exact congrArg ι (Q.interaction.symmetric j i)
  rcases hN N hsymm (by omega) (supportBlock_connected P c) flat.1 flat.2 with
    ⟨_, ⟨L⟩⟩ | ⟨side, hside, lifts⟩
  · exact fp_of_sheet_frt (S := .ordinary Q) ⟨L⟩ hQ
  · have support : ∀ i j, Q.interaction.table i j = 0 ↔ side i = side j := by
      intro i j
      rw [← hside i j]
      exact (map_eq_zero ι).symm
    refine fp_of_bipartite Q side support ?_ ?_
    · exact lifts (Fintype.equivFin {i // side i = false}).symm
        (Fintype.equivFin {i // side i = true}).symm
    · exact hB (Matrix.of Q.interaction.table) side (Fintype.equivFin {i // side i = false}).symm
        (Fintype.equivFin {i // side i = true}).symm
        (fun x y hxy hs => hxy ((support x y).mpr hs)) hQ

/-- **Theorem E from its three lemmas, for the algebraic matrix.** If the
symmetric algebraic matrix `M` has finite type, every exact presentation of
`M` has a polynomial-time algorithm. -/
theorem hasPolynomialTimeAlgorithm_of_denotation_frt_of (hN : NormalFormLemma) (hS : SubmatrixFRT)
    (hB : BipartiteBlockFRT) {q : ℕ} (M : SymmetricInteraction PlanarCounting.Statement.Qbar q)
    (hM : OrdinaryFRT (Matrix.of M.table)) (P : Presentation q) (hP : P.denotation = M) :
    HasPolynomialTimeAlgorithm P := by
  apply hasPolynomialTimeAlgorithm_of_frt_of hN hS hB P
  rw [← ordinaryFRT_map_iff _ P.field.intoQbar]
  subst hP
  exact hM

end SymPlGH.Paper.FiniteType
