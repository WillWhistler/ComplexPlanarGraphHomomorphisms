module

public import PlanarHom.MainDichotomiesClosed
public import PlanarHom.ActualTwinReduction
public import PlanarHom.AlgebraicLanguagePresentation
public import PlanarHom.WeightedStructureTransport
public import PlanarHom.RootedColorRestriction

/-!
# The weighted planar dichotomy with an equal positive diagonal and nonnegative weights

Let `Y` be a symmetric matrix with nonnegative real algebraic entries whose
diagonal entries all equal one positive number `c`, and let `w` be a vector of
nonnegative real algebraic vertex weights. Delete the colours of weight zero,
merge the remaining colours with equal rows and add their weights. If the
planar problem of `(Y, w)` is not #P-hard, then on every connected component of
the support of the merged matrix, the merged matrix is `c` times a tensor
product of two-state Ising matrices with parameters positive and different from
one (possibly of no factor), and the merged weight is constant there.

The proof deletes the colours of weight zero by an identity of partition
functions, applies the weighted dichotomy with positive weights (`theorem13`)
to the remaining colours, and reads off the form of each block: a positive
diagonal excludes the isolated colour and the bipartite form, equal diagonal
entries make the rank-one amplitude constant, and distinct rows leave it a
single entry.
-/

@[expose] public section

noncomputable section

open Classical

namespace SymPlGH.GHStatement

open PlanarHom
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.Structures
open PlanarHom.Boolean

section Deletion

variable {V E C D R : Type*} [Fintype V] [Fintype E] [Fintype C] [Fintype D]
variable [CommSemiring R]

/-- Colours outside the image of an injective relabelling may be deleted from
a partition function when their vertex weights vanish. -/
theorem partition_restrict_of_weight_zero (G : MultiGraph V E) (f : D → C)
    (hf : Function.Injective f) (M : Matrix C C R) (w : C → R)
    (hw : ∀ c, (∀ d, f d ≠ c) → w c = 0) :
    G.partition (fun i j => M (f i) (f j)) (fun i => w (f i)) = G.partition M w := by
  rw [G.partition_pullback f M (fun i => w (f i))]
  congr 1
  funext c
  by_cases h : ∃ d, f d = c
  · obtain ⟨d, rfl⟩ := h
    have : Unique {x // f x = f d} :=
      ⟨⟨⟨d, rfl⟩⟩, fun x => Subtype.ext (hf x.2)⟩
    rw [Fintype.sum_unique]
    exact congrArg w (default : {x // f x = f d}).2
  · have h' : ∀ d, f d ≠ c := fun d hd => h ⟨d, hd⟩
    have : IsEmpty {x // f x = c} := ⟨fun x => h' x.1 x.2⟩
    rw [Fintype.sum_empty, hw c h']

end Deletion

section Merging

variable {C D : Type}

/-- Classes of equal rows do not depend on how the colours are numbered. -/
def reindexRowQuotientEquiv (A : Matrix D D ℝ) (e : C ≃ D) :
    Quotient (Twins.rowSetoid (fun i j => A (e i) (e j))) ≃ Quotient (Twins.rowSetoid A) where
  toFun := Quotient.map e (by
    intro i j h k
    have hk := h (e.symm k)
    simp only [Equiv.apply_symm_apply] at hk
    exact hk)
  invFun := Quotient.map e.symm (by
    intro i j h k
    change A (e (e.symm i)) (e k) = A (e (e.symm j)) (e k)
    simp only [Equiv.apply_symm_apply]
    exact h (e k))
  left_inv x := Quotient.inductionOn x (fun i => by
    change Quotient.mk _ (e.symm (e i)) = Quotient.mk _ i
    rw [Equiv.symm_apply_apply])
  right_inv x := Quotient.inductionOn x (fun i => by
    change Quotient.mk _ (e (e.symm i)) = Quotient.mk _ i
    rw [Equiv.apply_symm_apply])

theorem reindexRowQuotientEquiv_mk (A : Matrix D D ℝ) (e : C ≃ D) (i : C) :
    reindexRowQuotientEquiv A e (Quotient.mk _ i) = Quotient.mk _ (e i) := rfl

theorem quotientMatrix_reindex (A : Matrix D D ℝ) (hA : ∀ i j, A i j = A j i) (e : C ≃ D)
    (hA' : ∀ i j, A (e i) (e j) = A (e j) (e i))
    (x y : Quotient (Twins.rowSetoid (fun i j => A (e i) (e j)))) :
    Twins.quotientMatrix (fun i j => A (e i) (e j)) hA' x y =
      Twins.quotientMatrix A hA (reindexRowQuotientEquiv A e x) (reindexRowQuotientEquiv A e y) := by
  induction x using Quotient.inductionOn with
  | h i =>
    induction y using Quotient.inductionOn with
    | h j => rfl

theorem quotientWeight_reindex [Fintype C] [Fintype D] (A : Matrix D D ℝ) (e : C ≃ D) (w : D → ℝ)
    (x : Quotient (Twins.rowSetoid (fun i j => A (e i) (e j)))) :
    Twins.quotientWeight (fun i j => A (e i) (e j)) (fun i => w (e i)) x =
      Twins.quotientWeight A w (reindexRowQuotientEquiv A e x) := by
  let E := reindexRowQuotientEquiv A e
  have hp : ∀ i, Quotient.mk (Twins.rowSetoid (fun i j => A (e i) (e j))) i = x ↔
      Quotient.mk (Twins.rowSetoid A) (e i) = E x := by
    intro i
    constructor
    · intro h
      rw [← h]
      rfl
    · intro h
      apply E.injective
      exact h
  unfold Twins.quotientWeight
  exact Fintype.sum_equiv (Equiv.subtypeEquiv e hp) _ _ (fun _ => rfl)

end Merging

section Form

variable {C : Type}

private theorem block_eq_of_ne_zero {N : Matrix C C ℝ} {t : ℕ} {block : C → Fin t}
    (hzero : ∀ i j, block i ≠ block j → N i j = 0) {i j : C} (h : N i j ≠ 0) :
    block i = block j := by
  by_contra hne
  exact h (hzero i j hne)

/-- In a block decomposition of a matrix with distinct rows and diagonal
entries all equal to `c > 0`, each allowed weighted block is `c` times a
nondegenerate Ising product, with constant weight. -/
theorem allowedWeightedBlock_equalDiagonal {N : Matrix C C ℝ} {v : C → ℝ}
    (hrows : Function.Injective N) {c : ℝ} (hc : 0 < c) (hdiag : ∀ i, N i i = c)
    {t : ℕ} {block : C → Fin t} (hzero : ∀ i j, block i ≠ block j → N i j = 0) (r : Fin t)
    (h : AllowedWeightedBlock (fun i j : {x // block x = r} => N i.1 j.1)
      (fun i => v i.1)) :
    ∃ (d : ℕ) (ρ : Fin d → ℝ) (e : {x // block x = r} ≃ Cube d) (m : ℝ),
      (∀ s, 0 < ρ s ∧ ρ s ≠ 1) ∧ 0 < m ∧
      (∀ x y : {x // block x = r}, N x.1 y.1 = c * tensor ρ (e x) (e y)) ∧
      ∀ x : {x // block x = r}, v x.1 = m := by
  cases h with
  | zero e hM hw =>
    have h0 := hM (e.symm ()) (e.symm ())
    rw [hdiag] at h0
    exact absurd h0 hc.ne'
  | bipartite k l d hk hl a massX b massY ρ ha hb hmassX hmassY hρ e hM hw =>
    let x := e.symm (Sum.inl ⟨0, hk⟩, fun _ => false)
    have h0 := hM x x
    simp only [x, Equiv.apply_symm_apply, bipartiteAmplitude, zero_mul] at h0
    rw [hdiag] at h0
    exact absurd h0 hc.ne'
  | positive k d hk a mass ρ ha hmass hρ e hM hw =>
    let z : Cube d := fun _ => false
    have hsq : ∀ i : Fin k, a i * a i = c := by
      intro i
      have h1 := hM (e.symm (i, z)) (e.symm (i, z))
      simp only [Equiv.apply_symm_apply, tensor_diag, mul_one] at h1
      rw [hdiag] at h1
      exact h1.symm
    have haeq : ∀ i j : Fin k, a i = a j := by
      intro i j
      have hi := hsq i
      have hj := hsq j
      have hij : (a i - a j) * (a i + a j) = 0 := by nlinarith
      rcases mul_eq_zero.mp hij with h | h
      · linarith
      · nlinarith [ha i, ha j]
    have hprod : ∀ i j : Fin k, a i * a j = c := by
      intro i j
      rw [haeq j i]
      exact hsq i
    have hsub : ∀ i j : Fin k, i = j := by
      intro i j
      let x := e.symm (i, z)
      let y := e.symm (j, z)
      have hxy : N x.1 = N y.1 := by
        funext u
        by_cases hu : block u = r
        · have hx := hM x ⟨u, hu⟩
          have hy := hM y ⟨u, hu⟩
          simp only [x, y, Equiv.apply_symm_apply] at hx hy
          rw [hx, hy, haeq i j]
        · rw [hzero x.1 u (by rw [x.2]; exact Ne.symm hu),
            hzero y.1 u (by rw [y.2]; exact Ne.symm hu)]
      have := congrArg (fun p => (e p).1) (Subtype.ext (hrows hxy) : x = y)
      simpa only [x, y, Equiv.apply_symm_apply] using this
    let i0 : Fin k := ⟨0, hk⟩
    have hfst : ∀ x : {x // block x = r}, (e x).1 = i0 := fun x => hsub _ _
    let e' : {x // block x = r} ≃ Cube d :=
      Equiv.ofBijective (fun x => (e x).2) (by
        constructor
        · intro x y hxy
          apply e.injective
          exact Prod.ext ((hfst x).trans (hfst y).symm) hxy
        · intro s
          exact ⟨e.symm (i0, s), by simp only [Equiv.apply_symm_apply]⟩)
    refine ⟨d, ρ, e', mass i0, hρ, hmass i0, ?_, ?_⟩
    · intro x y
      rw [hM x y, hprod]
      rfl
    · intro x
      rw [hw x, hfst x]

/-- The classes of a block decomposition with positive blocks are exactly the
connected components of the support graph. -/
private theorem mem_supp_iff_block [Fintype C] {N : Matrix C C ℝ} (hs : ∀ i j, N i j = N j i)
    {t : ℕ} {block : C → Fin t} (hzero : ∀ i j, block i ≠ block j → N i j = 0)
    (hpos : ∀ i j, block i = block j → N i j ≠ 0) (x₀ y : C) :
    y ∈ ((RootedRestriction.colorSupport N hs).connectedComponentMk x₀).supp ↔
      block y = block x₀ := by
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
    SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hab ih => exact ih.trans (block_eq_of_ne_zero hzero hab.2)
  · intro h
    by_cases hy : y = x₀
    · rw [hy]
    · exact Relation.ReflTransGen.single ⟨hy, hpos y x₀ h⟩

/-- A matrix with distinct rows, diagonal entries all equal to `c > 0` and the
weighted structure of the positive-weight dichotomy is, on every connected
component of its support, `c` times a nondegenerate Ising product, and the
weight is constant there. -/
theorem weightedClass_equalDiagonal_components [Fintype C] {N : Matrix C C ℝ} {v : C → ℝ}
    (hs : ∀ i j, N i j = N j i) (hrows : Function.Injective N)
    {c : ℝ} (hc : 0 < c) (hdiag : ∀ i, N i i = c) (h : WeightedClass N v) :
    ∀ K : (RootedRestriction.colorSupport N hs).ConnectedComponent,
      ∃ (d : ℕ) (ρ : Fin d → ℝ) (e : K.supp ≃ Cube d) (m : ℝ),
        (∀ s, 0 < ρ s ∧ ρ s ≠ 1) ∧ 0 < m ∧
        (∀ x y : K.supp, N x y = c * tensor ρ (e x) (e y)) ∧
        ∀ x : K.supp, v x = m := by
  obtain ⟨t, block, -, hzero, hblocks⟩ := h
  have hform := fun r => allowedWeightedBlock_equalDiagonal hrows hc hdiag hzero r (hblocks r)
  have hpos : ∀ i j, block i = block j → N i j ≠ 0 := by
    intro i j hij
    obtain ⟨d, ρ, e, m, hρ, -, hN, -⟩ := hform (block j)
    rw [hN ⟨i, hij⟩ ⟨j, rfl⟩]
    exact (mul_pos hc (tensor_pos (fun s => (hρ s).1) _ _)).ne'
  intro K
  induction K using SimpleGraph.ConnectedComponent.ind with
  | h x₀ =>
    obtain ⟨d, ρ, e, m, hρ, hm, hN, hv⟩ := hform (block x₀)
    let f : ((RootedRestriction.colorSupport N hs).connectedComponentMk x₀).supp ≃
        {x // block x = block x₀} :=
      Equiv.subtypeEquivRight (mem_supp_iff_block hs hzero hpos x₀)
    refine ⟨d, ρ, f.trans e, m, hρ, hm, ?_, ?_⟩
    · intro x y
      exact hN (f x) (f y)
    · intro x
      exact hv (f x)

end Form

section Statement

variable {q : ℕ} (L : RealLanguage q 1 0)

/-- The colours of positive vertex weight. -/
abbrev PositiveColour := {i : Fin q // 0 < L.weights i}

/-- The matrix after the colours of weight zero are deleted. -/
def deletedMatrix : Matrix (PositiveColour L) (PositiveColour L) ℝ :=
  fun i j => L.matrices 0 i.1 j.1

/-- The vertex weights of the remaining colours. -/
def deletedWeight : PositiveColour L → ℝ := fun i => L.weights i.1

theorem deletedMatrix_symm (hs : ∀ i j, L.matrices 0 i j = L.matrices 0 j i) :
    ∀ i j, deletedMatrix L i j = deletedMatrix L j i :=
  fun i j => hs i.1 j.1

/-- The merged matrix: the remaining colours with equal rows are identified. -/
def mergedMatrix (hs : ∀ i j, L.matrices 0 i j = L.matrices 0 j i) :=
  Twins.quotientMatrix (deletedMatrix L) (deletedMatrix_symm L hs)

theorem mergedMatrix_symm (hs : ∀ i j, L.matrices 0 i j = L.matrices 0 j i) :
    ∀ x y, mergedMatrix L hs x y = mergedMatrix L hs y x :=
  Twins.quotientMatrix_symmetric _ _

/-- The merged weight: the weights of identified colours are added. -/
def mergedWeight := Twins.quotientWeight (deletedMatrix L) (deletedWeight L)

/-- A numbering of the colours of positive weight. -/
def deletedIndex : Fin (Fintype.card (PositiveColour L)) ≃ PositiveColour L :=
  (Fintype.equivFin _).symm

/-- The source language on the colours of positive weight. -/
def deletedLanguage : RealLanguage (Fintype.card (PositiveColour L)) 1 0 where
  matrices := fun _ i j => deletedMatrix L (deletedIndex L i) (deletedIndex L j)
  unaries := fun l => l.elim0
  weights := fun i => deletedWeight L (deletedIndex L i)
  matrices_algebraic := fun _ _ _ => L.matrices_algebraic 0 _ _
  unaries_algebraic := fun l => l.elim0
  weights_algebraic := fun _ => L.weights_algebraic _

theorem homogeneous_matricesK : (fun _ : Fin 1 => L.matricesK 0) = L.matricesK := by
  funext l
  congr 1
  exact (Fin.eq_zero l).symm

theorem homogeneous_unariesK :
    (fun u : Fin 0 => (Fin.elim0 u : Fin q → L.field)) = L.unariesK := by
  funext l
  exact l.elim0

/-- With nonnegative weights, deleting the colours of weight zero changes no
value: the problem on the remaining colours reduces to the original one. -/
def deletedReduction (hw : ∀ i, 0 ≤ L.weights i) :
    PromisePolyTimeTuringReduction (deletedLanguage L).problem L.problem := by
  let f : Fin (Fintype.card (PositiveColour L)) → Fin q := fun i => (deletedIndex L i).1
  have hf : Function.Injective f := fun i j h =>
    (deletedIndex L).injective (Subtype.ext h)
  have hzero : ∀ c, (∀ d, f d ≠ c) → L.weightsK c = 0 := by
    intro c hc
    apply Subtype.ext
    change L.weights c = 0
    by_contra hne
    have hp : 0 < L.weights c := lt_of_le_of_ne (hw c) (Ne.symm hne)
    apply hc ((deletedIndex L).symm ⟨c, hp⟩)
    simp only [f, Equiv.apply_symm_apply]
  have r1 := (deletedLanguage L).presentationDescentReduction L.field L.basis
    (fun _ i j => L.matricesK 0 (f i) (f j)) (fun l => l.elim0) (fun i => L.weightsK (f i))
    (fun _ _ _ => rfl) (fun l => l.elim0) (fun _ => rfl)
  have r2 := ActualTwins.homogeneousIdentityReduction L.basis
    (fun i j => L.matricesK 0 (f i) (f j)) (fun i => L.weightsK (f i))
    (L.matricesK 0) L.weightsK
    (fun g hg => partition_restrict_of_weight_zero (g.toMultiGraph hg) f hf _ _ hzero)
  rw [homogeneous_matricesK, homogeneous_unariesK] at r2
  exact r1.trans r2

/-- **Theorem 2.4 (N2)**, for nonnegative weights. Let `Y = L.matrices 0` be a
symmetric matrix with nonnegative real algebraic entries whose diagonal
entries all equal `c > 0`, and let the vertex weights `L.weights` be
nonnegative. Delete the colours of weight zero, merge the remaining colours
with equal rows, and add their weights. If the planar problem of `(Y, w)` is
not #P-hard, then on every connected component of the support of the merged
matrix, the merged matrix is `c` times a tensor product of Ising matrices with
parameters positive and different from one (for `d = 0`, of none), and the
merged weight is constant there. -/
theorem theorem13_equalDiagonal_nonnegativeWeights
    (hs : ∀ i j, L.matrices 0 i j = L.matrices 0 j i)
    (hnn : ∀ i j, 0 ≤ L.matrices 0 i j)
    {c : ℝ} (hc : 0 < c) (hdiag : ∀ i, L.matrices 0 i i = c)
    (hw : ∀ i, 0 ≤ L.weights i)
    (hnot : ¬ PromisedSharpPHard L.problem) :
    ∀ K : (RootedRestriction.colorSupport (mergedMatrix L hs) (mergedMatrix_symm L hs)).ConnectedComponent,
      ∃ (d : ℕ) (ρ : Fin d → ℝ) (e : K.supp ≃ Cube d) (m : ℝ),
        (∀ s, 0 < ρ s ∧ ρ s ≠ 1) ∧ 0 < m ∧
        (∀ x y : K.supp, mergedMatrix L hs x y = c * tensor ρ (e x) (e y)) ∧
        ∀ x : K.supp, mergedWeight L x = m := by
  let L' := deletedLanguage L
  have hs' : ∀ i j, L'.matrices 0 i j = L'.matrices 0 j i := fun i j => hs _ _
  have hnn' : ∀ i j, 0 ≤ L'.matrices 0 i j := fun i j => hnn _ _
  have hw' : ∀ i, 0 < L'.weights i := fun i => (deletedIndex L i).2
  have hclass : PositiveVertexWeightClass (L'.matrices 0) L'.weights hs' := by
    by_contra failure
    exact hnot (((MainDichotomyScope.theorem13 L' hs' hnn' hw').2 failure).trans
      (deletedReduction L hw))
  let E := reindexRowQuotientEquiv (deletedMatrix L) (deletedIndex L)
  have hmerged : WeightedClass (mergedMatrix L hs) (mergedWeight L) := by
    apply WeightedClass.of_equiv E
    have hM : (fun x y => mergedMatrix L hs (E x) (E y)) =
        Twins.quotientMatrix (L'.matrices 0) hs' := by
      funext x y
      exact (quotientMatrix_reindex (deletedMatrix L) (deletedMatrix_symm L hs)
        (deletedIndex L) hs' x y).symm
    have hW : (fun x => mergedWeight L (E x)) = Twins.quotientWeight (L'.matrices 0) L'.weights := by
      funext x
      exact (quotientWeight_reindex (deletedMatrix L) (deletedIndex L) (deletedWeight L) x).symm
    rw [hM, hW]
    exact hclass
  have hdiag' : ∀ x, mergedMatrix L hs x x = c := by
    intro x
    induction x using Quotient.inductionOn with
    | h i => exact hdiag i.1
  exact weightedClass_equalDiagonal_components (mergedMatrix_symm L hs)
    (Twins.quotientMatrix_rows_injective _ _) hc hdiag' hmerged

end Statement

end SymPlGH.GHStatement
