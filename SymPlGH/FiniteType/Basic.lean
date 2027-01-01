module

public import SymPlGH.FiniteType.Rays
public import SymPlGH.Problem.ClosedBoundaryPairValue
public import SymPlGH.Problem.TypedBoundaryPadding

/-!
# Physical finite raw type

The boundary tensors of a physical matrix (Section 2). A
boundary is an ordered list of
slots on one face. Distinct marked vertices are the first summand of
the vertex type of a plane multigraph with an `OrderedBoundaryDrawing`:
all marks lie on the horizontal axis in the given order, every other
vertex and edge interior lies in the open upper half-plane, so the
marks are cofacial on the outer face. Internal vertices are summed once
with weight one.

* Ordinary mode uses `SymPlGH.orderedBoundaryGraphValues`
  with the single label `M`; its join, cap, rotation and reflection
  closure lemmas are in `SymPlGHOrderedBoundaryOperations`.
* Sorted mode uses `SymPlGH.typedBoundaryGraphValue` on
  the colour type `L ⊕ R` with shore tag `shoreOf` (`0` the row shore,
  `1` the column shore), the double table and a sort at every vertex.
  An edge between equal sorts contributes zero.
* Repeated slots impose equality: a surjective occurrence map from the
  slots to the distinct marks and the linear `equalityPullback`.

`FRT` asks for finitely many rays, zero included, at every boundary.
It depends only on the mode and the matrix, it reduces to distinct
marks, and it is unchanged by any field homomorphism of the entries.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH
open scoped Classical Matrix

section Defs

variable {C L R K : Type} [Fintype C] [Fintype L] [Fintype R] [Field K]

/-- Ordinary-mode tensors at `m` distinct ordered cofacial marks. -/
abbrev ordinaryMarkedTensors (M : Matrix C C K) (m : ℕ) : Set ((Fin m → C) → K) :=
  orderedBoundaryGraphValues ({M} : Set (Matrix C C K)) m

/-- The shore of a colour of the two-sorted colour set. -/
def shoreOf : L ⊕ R → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)

/-- The rectangular edge read in either orientation; zero between equal shores. -/
def doubleTable (B : Matrix L R K) : Matrix (L ⊕ R) (L ⊕ R) K := Matrix.fromBlocks 0 B Bᵀ 0

/-- Sorted-mode tensors at `m` distinct ordered cofacial marks with
shores `word`; every internal vertex has a declared shore and is summed
over its colours. -/
def sortedMarkedTensors (B : Matrix L R K) {m : ℕ} (word : Fin m → Fin 2) :
    Set ((Fin m → L ⊕ R) → K) :=
  {f | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin m ⊕ V) E),
    Nonempty (OrderedBoundaryDrawing G) ∧ ∃ sort : V → Fin 2,
      f = typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf (Sum.elim word sort)}

/-- Equality on repeated slots: slot `i` reads mark `occ i`. -/
def equalityPullback {D : Type} [Fintype D] {n m : ℕ} (occ : Fin n → Fin m) :
    ((Fin m → D) → K) →ₗ[K] ((Fin n → D) → K) where
  toFun T x := ∑ y, T y * ∏ i, if x i = y (occ i) then (1 : K) else 0
  map_add' T T' := by
    funext x
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c T := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- Pulling back along the identity leaves a table unchanged. -/
theorem equalityPullback_id {D : Type} [Fintype D] {m : ℕ} (T : (Fin m → D) → K) :
    equalityPullback (K := K) (D := D) (id : Fin m → Fin m) T = T := by
  funext x
  change ∑ y, T y * ∏ i, (if x i = y i then (1 : K) else 0) = T x
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right (Ne.symm hi)]),
      mul_zero]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- Finite raw type in ordinary mode: at every boundary, distinct or
with repeated slots, finitely many rays including zero. -/
def OrdinaryFRT (M : Matrix C C K) : Prop :=
  ∀ (n m : ℕ) (occ : Fin n → Fin m), Function.Surjective occ →
    (projectiveRay K '' (equalityPullback occ '' ordinaryMarkedTensors M m)).Finite

/-- Finite raw type in sorted mode, at every boundary word of shores. -/
def SortedFRT (B : Matrix L R K) : Prop :=
  ∀ (n m : ℕ) (occ : Fin n → Fin m), Function.Surjective occ → ∀ word : Fin m → Fin 2,
    (projectiveRay K '' (equalityPullback occ '' sortedMarkedTensors B word)).Finite

end Defs

/-- A physical matrix of either mode. Ordinary mode is used for
symmetric `M`; sorted mode has the row index on shore `0`. -/
inductive PhysicalMatrix (K : Type) where
  | ordinary (q : ℕ) (M : Matrix (Fin q) (Fin q) K)
  | sorted (l r : ℕ) (B : Matrix (Fin l) (Fin r) K)

/-- **Physical finite raw type** of a physical matrix (Section 2). -/
def FRT {K : Type} [Field K] : PhysicalMatrix K → Prop
  | .ordinary _ M => OrdinaryFRT M
  | .sorted _ _ B => SortedFRT B

section Distinct

variable {C L R K : Type} [Fintype C] [Fintype L] [Fintype R] [Field K]

/-- Repeated slots add nothing: FRT is finiteness at distinct marks
Sections 7 and 6. -/
theorem ordinaryFRT_iff_distinct (M : Matrix C C K) :
    OrdinaryFRT M ↔ ∀ m, (projectiveRay K '' ordinaryMarkedTensors M m).Finite := by
  constructor
  · intro h m
    have := h m m id Function.surjective_id
    rwa [show (equalityPullback (K := K) (D := C) (id : Fin m → Fin m) :
        ((Fin m → C) → K) → _) = id from funext equalityPullback_id, Set.image_id] at this
  · intro h n m occ _
    exact finite_projectiveRay_image K _ _ (h m)

/-- A physical matrix has sorted finite raw type exactly when, for every colour word, its sorted
    marked boundary tensors span finitely many projective rays. -/
theorem sortedFRT_iff_distinct (B : Matrix L R K) :
    SortedFRT B ↔ ∀ m (word : Fin m → Fin 2),
      (projectiveRay K '' sortedMarkedTensors B word).Finite := by
  constructor
  · intro h m word
    have := h m m id Function.surjective_id word
    rwa [show (equalityPullback (K := K) (D := L ⊕ R) (id : Fin m → Fin m) :
        ((Fin m → L ⊕ R) → K) → _) = id from funext equalityPullback_id, Set.image_id] at this
  · intro h n m occ _ word
    exact finite_projectiveRay_image K _ _ (h m word)

end Distinct

section FieldChange

variable {C L R K K' : Type} [Fintype C] [Fintype L] [Fintype R] [Field K] [Field K']

/-- The boundary value of a graph is compatible with a ring homomorphism applied to the matrix. -/
theorem boundaryGraphValue_map {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (M : Matrix C C K) (φ : K →+* K') (x : Fin n → C) :
    boundaryGraphValue G (fun _ => M.map φ) (fun _ => 1) x =
      φ (boundaryGraphValue G (fun _ => M) (fun _ => 1) x) := by
  simp only [boundaryGraphValue, Finset.prod_const_one, one_mul, map_sum, map_prod,
    Matrix.map_apply]

/-- The ordinary marked tensors of a mapped matrix are the mapped tensors. -/
theorem ordinaryMarkedTensors_map (M : Matrix C C K) (φ : K →+* K') (m : ℕ) :
    ordinaryMarkedTensors (M.map φ) m =
      (fun f x => φ (f x)) '' ordinaryMarkedTensors M m := by
  ext f
  constructor
  · rintro ⟨V, E, _, _, G, hD, A, hA, rfl⟩
    have hA' : A = fun _ => M.map φ := funext fun e => hA e
    subst hA'
    exact ⟨_, ⟨V, E, inferInstance, inferInstance, G, hD, fun _ => M, fun _ => rfl, rfl⟩,
      funext fun x => (boundaryGraphValue_map G M φ x).symm⟩
  · rintro ⟨g, ⟨V, E, _, _, G, hD, A, hA, rfl⟩, rfl⟩
    have hA' : A = fun _ => M := funext fun e => hA e
    subst hA'
    exact ⟨V, E, inferInstance, inferInstance, G, hD, fun _ => M.map φ, fun _ => rfl,
      funext fun x => (boundaryGraphValue_map G M φ x).symm⟩

omit [Fintype L] [Fintype R] in
/-- Doubling commutes with mapping the values. -/
theorem doubleTable_map (B : Matrix L R K) (φ : K →+* K') :
    doubleTable (B.map φ) = (doubleTable B).map φ := by
  ext (a | a) (b | b) <;> simp [doubleTable]

/-- The typed boundary graph value commutes with mapping the values. -/
theorem typedBoundaryGraphValue_map {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (B : Matrix L R K) (φ : K →+* K')
    (sort : Fin n ⊕ V → Fin 2) (x : Fin n → L ⊕ R) :
    typedBoundaryGraphValue G (fun _ => doubleTable (B.map φ)) shoreOf sort x =
      φ (typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf sort x) := by
  rw [typedBoundaryGraphValue_eq_taggedSum, typedBoundaryGraphValue_eq_taggedSum, map_sum]
  apply Finset.sum_congr rfl
  intro f _
  simp only [map_mul, map_prod, doubleTable_map, Matrix.map_apply]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  apply Finset.prod_congr rfl
  intro i _
  split <;> simp

/-- The sorted marked tensors of a mapped basis are the mapped tensors. -/
theorem sortedMarkedTensors_map (B : Matrix L R K) (φ : K →+* K') {m : ℕ}
    (word : Fin m → Fin 2) :
    sortedMarkedTensors (B.map φ) word =
      (fun f x => φ (f x)) '' sortedMarkedTensors B word := by
  ext f
  constructor
  · rintro ⟨V, E, _, _, G, hD, sort, rfl⟩
    exact ⟨_, ⟨V, E, inferInstance, inferInstance, G, hD, sort, rfl⟩,
      funext fun x => (typedBoundaryGraphValue_map G B φ _ x).symm⟩
  · rintro ⟨g, ⟨V, E, _, _, G, hD, sort, rfl⟩, rfl⟩
    exact ⟨V, E, inferInstance, inferInstance, G, hD, sort,
      funext fun x => (typedBoundaryGraphValue_map G B φ _ x).symm⟩

/-- FRT is unchanged by a field homomorphism of the entries, by
two-coordinate minors. -/
theorem ordinaryFRT_map_iff (M : Matrix C C K) (φ : K →+* K') :
    OrdinaryFRT (M.map φ) ↔ OrdinaryFRT M := by
  rw [ordinaryFRT_iff_distinct, ordinaryFRT_iff_distinct]
  refine forall_congr' fun m => ?_
  rw [ordinaryMarkedTensors_map]
  exact finite_projectiveRay_map_iff φ _

/-- The sorted finite-rank condition is preserved and reflected by ring maps. -/
theorem sortedFRT_map_iff (B : Matrix L R K) (φ : K →+* K') :
    SortedFRT (B.map φ) ↔ SortedFRT B := by
  rw [sortedFRT_iff_distinct, sortedFRT_iff_distinct]
  refine forall_congr' fun m => forall_congr' fun word => ?_
  rw [sortedMarkedTensors_map]
  exact finite_projectiveRay_map_iff φ _

end FieldChange

end SymPlGH.FiniteType
