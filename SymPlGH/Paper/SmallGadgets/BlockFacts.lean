module

public import SymPlGH.Paper.SmallGadgets.OneTerminal

/-!
# Facts on blocks for the criterion at two terminals

* Renumbering the colours keeps twinned Hadamard matrices and finite type, in
  both kinds (`IsTwinnedHadamard.of_equiv`, `IsTwinnedHadamardBlock.of_equiv`,
  `finiteType_of_equiv`, `finiteTypeBlock_of_equiv`).
* The edge and the paths of two bundles are connected gadgets with two terminals
  (`isConnectedGadgetValue_edge`, `gadgetValue_path`, `isConnectedGraph_path`).
* A gadget with sides of a connected graph has the value of the symmetric
  matrix of the block, or zero (`sidedGadgetValue_eq_ite`).
* The gadgets with sides of the library's sorted tables are gadgets with sides
  here (`typed_eq_blockGadgetValue`, `blockGadgetValue_map`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement
open scoped Classical

/-! ### Renumbering the colours -/

section Renumber

theorem IsTwinnedHadamard.of_equiv {C D : Type} (N : D → D → Qbar) (e : C ≃ D)
    (h : IsTwinnedHadamard N) : IsTwinnedHadamard fun a b => N (e a) (e b) := by
  obtain ⟨m, H, hm, hH, hs, ⟨T⟩⟩ := h
  refine ⟨m, H, hm, hH, hs, ⟨⟨T.twins, T.twins_pos, e.trans T.colour, T.scale, T.scale_ne_zero,
    T.phase, T.phase_root, fun a k a' k' => ?_⟩⟩⟩
  simp only [Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  exact T.entry a k a' k'

theorem IsTwinnedHadamardBlock.of_equiv {L R L' R' : Type} (B : L → R → Qbar) (eL : L' ≃ L)
    (eR : R' ≃ R) (h : IsTwinnedHadamardBlock B) :
    IsTwinnedHadamardBlock fun a b => B (eL a) (eR b) := by
  obtain ⟨m, H, hm, hH, ⟨T⟩⟩ := h
  refine ⟨m, H, hm, hH, ⟨⟨T.rowTwins, T.colTwins, T.rowTwins_pos, T.colTwins_pos,
    eL.trans T.rowColour, eR.trans T.colColour, T.scale, T.scale_ne_zero, T.rowPhase, T.colPhase,
    T.rowPhase_root, T.colPhase_root, fun a k a' k' => ?_⟩⟩⟩
  simp only [Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  exact T.entry a k a' k'

theorem finiteType_of_equiv {C D : Type} [Fintype C] [Fintype D] (N : D → D → Qbar) (e : C ≃ D)
    (h : FiniteType N) : FiniteType fun a b => N (e a) (e b) := by
  intro n
  obtain ⟨S, hS⟩ := h n
  refine ⟨S.image fun g x => g (e ∘ x), ?_⟩
  rintro f ⟨V, E, _, _, G, hd, rfl⟩
  obtain ⟨g, hg, c, hc⟩ := hS _ ⟨V, E, inferInstance, inferInstance, G, hd, rfl⟩
  refine ⟨_, Finset.mem_image_of_mem _ hg, c, ?_⟩
  funext x
  rw [gadgetValue_equiv G N e x, hc]
  rfl

theorem sumTable_map {L R L' R' : Type} (B : L → R → Qbar) (eL : L' ≃ L) (eR : R' ≃ R)
    (a b : L' ⊕ R') :
    sumTable (fun x y => B (eL x) (eR y)) a b = sumTable B (Sum.map eL eR a) (Sum.map eL eR b) := by
  rcases a with a | a <;> rcases b with b | b <;> rfl

theorem sidedGadgetValue_equiv {L R L' R' : Type} [Fintype L] [Fintype R] [Fintype L']
    [Fintype R'] {n : ℕ} {V E : Type} [Fintype V] [Fintype E] (B : L → R → Qbar) (eL : L' ≃ L)
    (eR : R' ≃ R) (G : MultiGraph (Fin n ⊕ V) E) (side : Fin n ⊕ V → Bool) (z : Fin n → L' ⊕ R') :
    sidedGadgetValue (fun x y => B (eL x) (eR y)) G side z =
      sidedGadgetValue B G side (Sum.map eL eR ∘ z) := by
  unfold sidedGadgetValue
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) (Equiv.sumCongr eL eR)) _ _
    fun σ => ?_
  have h : ∀ u, Sum.map eL eR (Sum.elim z σ u) =
      Sum.elim (Sum.map eL eR ∘ z) (Equiv.arrowCongr (Equiv.refl V) (Equiv.sumCongr eL eR) σ) u := by
    rintro (i | v) <;> rfl
  have hc : (∀ v, (Sum.elim z σ v).isRight = side v) ↔
      ∀ v, (Sum.elim (Sum.map eL eR ∘ z)
        (Equiv.arrowCongr (Equiv.refl V) (Equiv.sumCongr eL eR) σ) v).isRight = side v := by
    refine forall_congr' fun v => ?_
    rw [← h, Sum.isRight_map]
  rw [if_congr hc rfl rfl]
  split_ifs
  · refine Finset.prod_congr rfl fun e _ => ?_
    rw [sumTable_map, h, h]
  · rfl

theorem finiteTypeBlock_of_equiv {L R L' R' : Type} [Fintype L] [Fintype R] [Fintype L']
    [Fintype R'] (B : L → R → Qbar) (eL : L' ≃ L) (eR : R' ≃ R) (h : FiniteTypeBlock B) :
    FiniteTypeBlock fun a b => B (eL a) (eR b) := by
  intro n sides
  obtain ⟨S, hS⟩ := h n sides
  refine ⟨S.image fun g z => g (Sum.map eL eR ∘ z), ?_⟩
  rintro f ⟨V, E, _, _, G, hd, inner, rfl⟩
  obtain ⟨g, hg, c, hc⟩ := hS _ ⟨V, E, inferInstance, inferInstance, G, hd, inner, rfl⟩
  refine ⟨_, Finset.mem_image_of_mem _ hg, c, ?_⟩
  funext z
  rw [sidedGadgetValue_equiv B eL eR G _ z, hc]
  rfl

end Renumber

/-! ### The edge and the paths of two bundles -/

section Paths

variable {C : Type} [Fintype C] (N : C → C → Qbar)

theorem isConnectedGadgetValue_edge : IsConnectedGadgetValue N 2 fun z => N (z 0) (z 1) :=
  ⟨_, _, inferInstance, inferInstance, SymPlGH.Paper.bundle 1,
    (nonempty_terminalDrawing_iff _).2 (SymPlGH.Paper.bundle_drawing 1),
    isConnectedGraph_bundle 1 one_pos, by
      funext z
      rw [gadgetValue_eq_paper, SymPlGH.Paper.gadgetValue_bundle, pow_one]
      rfl⟩

/-- The path of two bundles of `a` and `b` edges. -/
def pathGraph (a b : ℕ) :=
  SymPlGH.Paper.ofLibGraph ((SymPlGH.FiniteType.Gad.edges a).series
    (SymPlGH.FiniteType.Gad.edges b)).toGraph

theorem pathGraph_drawing (a b : ℕ) : Nonempty (TerminalDrawing (pathGraph a b)) :=
  (nonempty_terminalDrawing_iff _).2
    ((SymPlGH.FiniteType.Gad.toGraph_drawing _).map SymPlGH.Paper.TerminalDrawing.ofOrdered)

theorem isConnectedGraph_path {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IsConnectedGraph (pathGraph a b) :=
  SymPlGH.FiniteType.Gad.toGraph_connected _
    (SymPlGH.FiniteType.Gad.conn_series (SymPlGH.FiniteType.Gad.conn_edges ha)
      (SymPlGH.FiniteType.Gad.conn_edges hb))

theorem gadgetValue_path (a b : ℕ) (z : Fin 2 → C) :
    gadgetValue N (pathGraph a b) z = ∑ v, N (z 0) v ^ a * N v (z 1) ^ b := by
  rw [gadgetValue_eq_paper, pathGraph, SymPlGH.Paper.gadgetValue_ofLibGraph,
    SymPlGH.FiniteType.Gad.toGraph_value, SymPlGH.FiniteType.Gad.sig_series]
  simp only [SymPlGH.FiniteType.Gad.sig_edges, Matrix.of_apply]

end Paths

/-! ### Gadgets with sides of a connected graph -/

section Sided

variable {L R : Type} [Fintype L] [Fintype R] (B : L → R → Qbar)
  {n : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)

/-- **A gadget with sides of a connected graph** has the value of the symmetric
matrix of the block when its sides are a proper two-colouring matching the sides
of the terminal colours, and the value zero otherwise. -/
theorem sidedGadgetValue_eq_ite (hG : IsConnectedGraph G) (i0 : Fin n) (c : Fin n ⊕ V → Bool)
    (z : Fin n → L ⊕ R) :
    sidedGadgetValue B G c z =
      if IsProper G c ∧ ∀ i, (z i).isRight = c (.inl i) then gadgetValue (sumTable B) G z
      else 0 := by
  split_ifs with h
  · rw [gadgetValue_sumTable, Finset.sum_eq_single (fun v => c (.inr v))]
    · congr 1
      funext u
      rcases u with i | v
      · exact (h.2 i).symm
      · rfl
    · intro d _ hd
      rw [sidedGadgetValue_eq_zero_of_not_proper]
      intro hp
      have := isProper_unique G hG hp h.1 (.inl i0) (h.2 i0)
      exact hd (funext fun v => congrFun this (.inr v))
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · by_cases hp : IsProper G c
    · have hm : ¬ ∀ i, (z i).isRight = c (.inl i) := fun hm => h ⟨hp, hm⟩
      push Not at hm
      obtain ⟨i, hi⟩ := hm
      unfold sidedGadgetValue
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [ite_eq_right fun hσ => hi (hσ (.inl i))]
    · exact sidedGadgetValue_eq_zero_of_not_proper G B c hp z

end Sided

/-! ### The library's sorted values -/

section Typed

variable {K : Type} [Field K] {L R : Type} [Fintype L] [Fintype R]

/-- A sorted value of the library is a gadget value of the bipartite block with
the same shores. -/
theorem typed_eq_blockGadgetValue (B : Matrix L R K) {m : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : PlanarHom.MultiGraph (Fin m ⊕ V) E) (sort : Fin m ⊕ V → Fin 2) :
    SymPlGH.typedBoundaryGraphValue G (fun _ => SymPlGH.FiniteType.doubleTable B)
        SymPlGH.FiniteType.shoreOf sort =
      SymPlGH.Paper.blockGadgetValue B (SymPlGH.Paper.ofLibGraph G) sort := by
  funext x
  rw [SymPlGH.typedBoundaryGraphValue_eq_taggedSum]
  unfold SymPlGH.Paper.blockGadgetValue
  refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun f _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases same : f.val (.inl i) = x i <;> simp [same]

omit [Fintype L] [Fintype R] in
theorem blockTable_map {K' : Type} [Field K'] (B : Matrix L R K) (φ : K →+* K') (a b : L ⊕ R) :
    SymPlGH.Paper.blockTable (B.map φ) a b = φ (SymPlGH.Paper.blockTable B a b) := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp [SymPlGH.Paper.blockTable, Matrix.fromBlocks]

/-- Gadget values of a bipartite block commute with ring homomorphisms. -/
theorem blockGadgetValue_map {K' : Type} [Field K'] (B : Matrix L R K) (φ : K →+* K') {m : ℕ}
    {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin m ⊕ V) E) (sort : Fin m ⊕ V → Fin 2)
    (x : Fin m → L ⊕ R) :
    SymPlGH.Paper.blockGadgetValue (B.map φ) G sort x =
      φ (SymPlGH.Paper.blockGadgetValue B G sort x) := by
  unfold SymPlGH.Paper.blockGadgetValue
  rw [map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_mul, map_prod, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  · exact Finset.prod_congr rfl fun e _ => blockTable_map B φ _ _

end Typed

end SymPlGH.Classification
