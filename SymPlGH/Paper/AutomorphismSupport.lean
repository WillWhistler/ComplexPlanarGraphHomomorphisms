module

public import SymPlGH.Paper.AutomorphismNormalForm

@[expose] public section

attribute [local simp] Function.swap

/-!
# Normal forms: nonzero entries, renumbering and the two orientations of a bipartite block

Renumbering the colours keeps normal forms and their Hadamard parts (`NormalForm.reindex`,
`BipartiteNormalForm.reindex`), so it keeps a normal form whose Hadamard part has finite type.
Exchanging the two sides of a bipartite block exchanges the two sides of a normal form and
transposes its Hadamard part (`BipartiteNormalForm.transpose`), and finite type of a bipartite block
does not depend on which side is read first (`finiteTypeBlock_transpose_iff`).
-/

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Grid
open SymPlGH.Paper (NormalForm BipartiteNormalForm IsRootHadamard HasFiniteTypeNormalForm
  HasFiniteTypeBipartiteNormalForm)

variable {K : Type} [Field K]

/-- Renumbering the colours keeps a normal form whose Hadamard part has finite type. -/
theorem hasFiniteTypeNormalForm_reindex_iff {X Y : Type} (A : X → X → K) (e : Y ≃ X) :
    HasFiniteTypeNormalForm (fun y y' => A (e y) (e y')) ↔ HasFiniteTypeNormalForm A := by
  constructor
  · rintro ⟨F, n, hn, hft⟩
    have h : (fun x x' => A (e (e.symm x)) (e (e.symm x'))) = A := by
      funext x x'
      simp
    exact h ▸ ⟨F.reindex e.symm, n, hn, hft⟩
  · rintro ⟨F, n, hn, hft⟩
    exact ⟨F.reindex e, n, hn, hft⟩

/-- Renumbering the two sides keeps a bipartite normal form whose Hadamard part has finite type. -/
theorem hasFiniteTypeBipartiteNormalForm_reindex_iff {L R L' R' : Type} (B : L → R → K)
    (eL : L' ≃ L) (eR : R' ≃ R) :
    HasFiniteTypeBipartiteNormalForm (fun x y => B (eL x) (eR y)) ↔
      HasFiniteTypeBipartiteNormalForm B := by
  constructor
  · rintro ⟨F, n, n', hn, hn', hft⟩
    have h : (fun x y => B (eL (eL.symm x)) (eR (eR.symm y))) = B := by
      funext x y
      simp
    exact h ▸ ⟨F.reindex eL.symm eR.symm, n, n', hn, hn', hft⟩
  · rintro ⟨F, n, n', hn, hn', hft⟩
    exact ⟨F.reindex eL eR, n, n', hn, hn', hft⟩

/-! ### Finite type of the transposed block -/

/-- The colour with its shore exchanged. -/
theorem shore_sumComm {L R : Type} (c : R ⊕ L) : shore (Equiv.sumComm R L c) = (shore c).rev := by
  rcases c with c | c <;> rfl

theorem blockTable_transpose {L R : Type} (B : Matrix L R K) (a b : R ⊕ L) :
    blockTable B.transpose a b = blockTable B (Equiv.sumComm R L a) (Equiv.sumComm R L b) := by
  rcases a with a | a <;> rcases b with b | b <;> rfl

open scoped Classical in
/-- A gadget's value for the transposed block is its value for the block, with every declared shore
exchanged, at the exchanged colouring. -/
theorem blockGadgetValue_transpose {L R : Type} [Fintype L] [Fintype R] (B : Matrix L R K) {n : ℕ}
    {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2) :
    blockGadgetValue B.transpose G sort =
      renumberLin (Equiv.sumComm R L) n (blockGadgetValue B G fun v => (sort v).rev) := by
  funext x
  simp only [blockGadgetValue, renumberLin_apply]
  refine Fintype.sum_equiv (Equiv.subtypeEquiv ((Equiv.refl _).arrowCongr (Equiv.sumComm R L))
    fun f => forall_congr' fun v => by
      simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq,
        Equiv.refl_symm, shore_sumComm, Fin.rev_inj]) _ _ fun f => ?_
  simp only [Equiv.subtypeEquiv_apply, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply,
    id_eq, Equiv.refl_symm, blockTable_transpose]
  congr 1
  exact Finset.prod_congr rfl fun i _ =>
    if_congr (Equiv.sumComm R L).apply_eq_iff_eq.symm rfl rfl

/-- **Finite type of a bipartite block does not depend on the order of its two sides.** -/
theorem finiteTypeBlock_transpose_iff {L R : Type} [Fintype L] [Fintype R] (B : Matrix L R K) :
    FiniteTypeBlock B.transpose ↔ FiniteTypeBlock B := by
  have hS : ∀ (m : ℕ) (word : Fin m → Fin 2), blockGadgetValues B.transpose word =
      renumberLin (Equiv.sumComm R L) m '' blockGadgetValues B fun i => (word i).rev := by
    intro m word
    ext f
    simp only [blockGadgetValues, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨V, E, hV, hE, G, hG, sort, rfl⟩
      refine ⟨blockGadgetValue B G (Sum.elim (fun i => (word i).rev) fun v => (sort v).rev),
        ⟨V, E, hV, hE, G, hG, fun v => (sort v).rev, rfl⟩, ?_⟩
      rw [blockGadgetValue_transpose]
      congr 2
      funext v
      rcases v with v | v <;> rfl
    · rintro ⟨_, ⟨V, E, hV, hE, G, hG, sort, rfl⟩, rfl⟩
      refine ⟨V, E, hV, hE, G, hG, fun v => (sort v).rev, ?_⟩
      rw [blockGadgetValue_transpose]
      congr 2
      funext v
      rcases v with v | v <;> simp
  unfold FiniteTypeBlock
  simp only [hS, lines_finite_renumber]
  refine forall₃_congr fun n m occ => forall_congr' fun _ => ?_
  constructor
  · intro h word
    have := h fun i => (word i).rev
    simpa using this
  · intro h word
    exact h _

/-- **A bipartite block has a normal form whose Hadamard part has finite type exactly when its
transpose has one.** -/
theorem hasFiniteTypeBipartiteNormalForm_transpose_iff [CharZero K] {L R : Type} (B : L → R → K) :
    HasFiniteTypeBipartiteNormalForm (fun y x => B x y) ↔ HasFiniteTypeBipartiteNormalForm B := by
  have one : ∀ {L R : Type} (B : L → R → K), HasFiniteTypeBipartiteNormalForm B →
      HasFiniteTypeBipartiteNormalForm fun y x => B x y := by
    intro L R B ⟨F, n, n', hn, hn', hft⟩
    refine ⟨F.transpose, n', n, hn', hn, ?_⟩
    rw [F.hadamardPart_transpose n n']
    exact (finiteTypeBlock_transpose_iff _).2 hft
  exact ⟨one _, one B⟩

end SymPlGH.Paper
