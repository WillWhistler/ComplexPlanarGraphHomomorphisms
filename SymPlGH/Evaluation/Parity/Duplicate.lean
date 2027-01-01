module

public import SymPlGH.FiniteType.Basic

/-!
# Duplication of physical colours

For Theorem 17.1, if `t = 1`, every physical colour is duplicated, both copies keeping
exactly its old interactions.
Here the new colours are any type `C'` with a map `π : C' → C` all of
whose fibres have `d` elements (`d = 2` in the text), and the new edge is
`M (π x) (π y)`. On a boundary graph the value at new colours is the old
value at their images, times `d` to the number of inner vertices. Hence:

* `pullMatrix_boundaryGraphValue`: the boundary value identity, closed
  graphs included (no marks, factor `d^{|V|}`);
* `ordinaryFRT_pullMatrix_iff`: FRT holds for the duplicate exactly when
  it holds for the original. Repeated marks are covered since
  `OrdinaryFRT` quantifies over every equality pattern, and it
  reduces to distinct marks (`ordinaryFRT_iff_distinct`), where the
  duplicate tensors are the pullbacks along `π`, an injective linear map,
  up to nonzero scalars.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarHom SymPlGH SymPlGH.FiniteType
open scoped BigOperators

/-- All fibres of `π` have exactly `d` elements. -/
def UniformCover {C' C : Type} [Fintype C'] [DecidableEq C] (π : C' → C) (d : ℕ) : Prop :=
  ∀ c, Fintype.card {x // π x = c} = d

/-- A uniform cover is the first projection of a product, up to an
equivalence. -/
theorem UniformCover.exists_equiv {C' C : Type} [Fintype C'] [DecidableEq C] {π : C' → C} {d : ℕ}
    (h : UniformCover π d) : ∃ e : C' ≃ C × Fin d, ∀ x, (e x).1 = π x :=
  ⟨(Equiv.sigmaFiberEquiv π).symm.trans
      ((Equiv.sigmaCongrRight fun c => Fintype.equivFinOfCardEq (h c)).trans
        (Equiv.sigmaEquivProd C (Fin d))), fun _ => rfl⟩

/-- A uniform cover with positive multiplicity is surjective. -/
theorem UniformCover.surjective {C' C : Type} [Fintype C'] [DecidableEq C] {π : C' → C} {d : ℕ}
    (h : UniformCover π d) (hd : 0 < d) : Function.Surjective π := by
  intro c
  have : 0 < Fintype.card {x // π x = c} := h c ▸ hd
  obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp this
  exact ⟨x, hx⟩

variable {C C' K : Type} [Fintype C] [Fintype C'] [DecidableEq C] [Field K]

/-- Each colour `c` replaced by the fibre of `π` over it, with the old
interactions. -/
def pullMatrix (M : Matrix C C K) (π : C' → C) : Matrix C' C' K :=
  fun x y => M (π x) (π y)

/-- Summing a function of the images over all colourings by a uniform
cover. -/
theorem sum_comp_cover {V : Type} [Fintype V] [DecidableEq V] {π : C' → C} {d : ℕ} (h : UniformCover π d)
    (f : (V → C) → K) :
    (∑ col : V → C', f fun v => π (col v)) = (d : K) ^ Fintype.card V * ∑ c : V → C, f c := by
  obtain ⟨e, he⟩ := h.exists_equiv
  have hπ : π = fun x => (e x).1 := funext fun x => (he x).symm
  subst hπ
  rw [← (Equiv.arrowCongr (Equiv.refl V) e).symm.sum_comp]
  simp only [Equiv.arrowCongr_symm, Equiv.refl_symm, Equiv.arrowCongr_apply, Equiv.coe_refl,
    Function.comp_apply, id_eq, Equiv.apply_symm_apply]
  rw [← (Equiv.arrowProdEquivProdArrow V (fun _ => C) (fun _ => Fin d)).symm.sum_comp,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Equiv.arrowProdEquivProdArrow, Finset.card_univ, Fintype.card_fin]

/-- **Value at duplicated colours** (for Theorem 17.1): the old value at the
underlying colours times `d` to the number of inner vertices. -/
theorem pullMatrix_boundaryGraphValue (M : Matrix C C K) {π : C' → C} {d : ℕ}
    (h : UniformCover π d) {I V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (I ⊕ V) E) (x : I → C') :
    boundaryGraphValue G (fun _ => pullMatrix M π) (fun _ => 1) x =
      (d : K) ^ Fintype.card V *
        boundaryGraphValue G (fun _ => M) (fun _ => 1) (fun i => π (x i)) := by
  classical
  unfold boundaryGraphValue
  simp only [Finset.prod_const_one, one_mul]
  have key : ∀ col : V → C',
      (∏ e, pullMatrix M π (Sum.elim x col (G.src e)) (Sum.elim x col (G.dst e))) =
        ∏ e, M (Sum.elim (fun i => π (x i)) (fun v => π (col v)) (G.src e))
          (Sum.elim (fun i => π (x i)) (fun v => π (col v)) (G.dst e)) := by
    intro col
    refine Finset.prod_congr rfl fun e _ => ?_
    unfold pullMatrix
    congr 1
    · cases G.src e <;> rfl
    · cases G.dst e <;> rfl
  simp only [key]
  exact sum_comp_cover h (fun c : V → C => ∏ e, M (Sum.elim (fun i => π (x i)) c (G.src e))
    (Sum.elim (fun i => π (x i)) c (G.dst e)))

/-- Pullback of a tensor along the cover. -/
def coverPullback (n : ℕ) (π : C' → C) : ((Fin n → C) → K) →ₗ[K] ((Fin n → C') → K) where
  toFun f x := f fun i => π (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype C] [Fintype C'] [DecidableEq C] in
/-- Pulling back along a surjective cover is injective. -/
theorem coverPullback_injective (n : ℕ) {π : C' → C} (hπ : Function.Surjective π) :
    Function.Injective (coverPullback (K := K) n π) := by
  intro f g hfg
  funext y
  have := congrFun hfg (fun i => (hπ (y i)).choose)
  simpa only [coverPullback, LinearMap.coe_mk, AddHom.coe_mk,
    fun i => (hπ (y i)).choose_spec] using this

/-- Pulling a matrix back along a uniform cover of multiplicity `d` scales the value of a graph by
    a power of `d`. -/
theorem pullMatrix_value_eq_smul (M : Matrix C C K) {π : C' → C} {d : ℕ}
    (h : UniformCover π d) {m : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin m ⊕ V) E) :
    boundaryGraphValue G (fun _ => pullMatrix M π) (fun _ => 1) =
      ((d : K) ^ Fintype.card V) • coverPullback m π (boundaryGraphValue G (fun _ => M) (fun _ => 1)) := by
  funext x
  rw [pullMatrix_boundaryGraphValue M h]
  rfl

/-- The rays of the duplicate tensors at `m` distinct marks are the
images of the rays of the original tensors under the pullback. -/
theorem projectiveRay_pullMatrix_tensors (M : Matrix C C K) {π : C' → C} {d : ℕ}
    (h : UniformCover π d) (hd : (d : K) ≠ 0) (m : ℕ) :
    SymPlGH.projectiveRay K '' ordinaryMarkedTensors (pullMatrix M π) m =
      SymPlGH.projectiveRay K '' (coverPullback m π '' ordinaryMarkedTensors M m) := by
  ext r
  constructor
  · rintro ⟨f, ⟨V, E, _, _, G, hD, A, hA, rfl⟩, rfl⟩
    have hA' : A = fun _ => pullMatrix M π := funext fun e => Set.mem_singleton_iff.mp (hA e)
    subst hA'
    refine ⟨coverPullback m π (boundaryGraphValue G (fun _ => M) (fun _ => 1)),
      ⟨_, ⟨V, E, inferInstance, inferInstance, G, hD, fun _ => M, fun _ => rfl, rfl⟩, rfl⟩, ?_⟩
    rw [pullMatrix_value_eq_smul M h, SymPlGH.projectiveRay_smul_nonzero K _ (pow_ne_zero _ hd)]
  · rintro ⟨g, ⟨f, ⟨V, E, _, _, G, hD, A, hA, rfl⟩, rfl⟩, rfl⟩
    have hA' : A = fun _ => M := funext fun e => Set.mem_singleton_iff.mp (hA e)
    subst hA'
    refine ⟨boundaryGraphValue G (fun _ => pullMatrix M π) (fun _ => 1),
      ⟨V, E, inferInstance, inferInstance, G, hD, fun _ => pullMatrix M π, fun _ => rfl, rfl⟩, ?_⟩
    rw [pullMatrix_value_eq_smul M h, SymPlGH.projectiveRay_smul_nonzero K _ (pow_ne_zero _ hd)]

/-- **FRT is preserved by duplication in both directions** (for Theorem 17.1): nonhardness and FRT are each preserved
in both directions. -/
theorem ordinaryFRT_pullMatrix_iff (M : Matrix C C K) {π : C' → C} {d : ℕ}
    (h : UniformCover π d) (hd : (d : K) ≠ 0) :
    OrdinaryFRT (pullMatrix M π) ↔ OrdinaryFRT M := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => hd (by simp [h])
  rw [ordinaryFRT_iff_distinct, ordinaryFRT_iff_distinct]
  refine forall_congr' fun m => ?_
  rw [projectiveRay_pullMatrix_tensors M h hd m]
  exact ⟨fun hf => SymPlGH.finite_projectiveRay_of_injective_linear_image K _
      (coverPullback_injective m (h.surjective hd0)) _ hf,
    fun hf => SymPlGH.finite_projectiveRay_image K _ _ hf⟩

end SymPlGH.Evaluation.Parity
