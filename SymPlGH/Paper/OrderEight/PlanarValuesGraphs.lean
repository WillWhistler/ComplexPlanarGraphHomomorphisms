module

public import SymPlGH.Paper.TypesInterpolation
public import SymPlGH.Statement.PlaneGraphSubdivision

/-!
# Small plane multigraphs and their values

The plane multigraphs used to read entries and Gram matrices off the values of a matrix on plane
multigraphs: one vertex; one edge, drawn as a segment; `m` parallel edges between two vertices;
and the cycle of length four obtained by subdividing two parallel edges. With some edges carrying
the conjugate entries, `m` parallel edges give the sums `∑ M(x,y)^p conj(M(x,y))^q` of the entries,
and the cycle of length four, with its edges alternately conjugate, gives the squared norm
`∑ |P(a,b)|²` of `P = M Mᴴ` for a symmetric matrix `M`. A matrix with the values of another on
plane multigraphs has them also with conjugate edges, and its entrywise powers have the values
of the entrywise powers of the other.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEight

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.Paper.Example

/-- **Equal values on plane multigraphs**: `Z_N(G) = Z_M(G)` for every plane multigraph `G`,
loops and parallel edges allowed. -/
def HasPlanarValuesOf {C C' : Type} [Fintype C] [Fintype C'] (N : Matrix C C ℂ)
    (M : Matrix C' C' ℂ) : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
    partitionFunction G N = partitionFunction G M

/-! ### The graphs -/

/-- One vertex and no edge. -/
def pointGraph : MultiGraph Unit Empty where
  src := Empty.elim
  dst := Empty.elim

/-- One edge between two vertices. -/
def edgeGraph : MultiGraph (Fin 2) Unit where
  src _ := 0
  dst _ := 1

/-- `m` parallel edges between two vertices. -/
def bundleGraph (m : ℕ) : MultiGraph (Fin 2) (Σ _ : Unit, Fin m) :=
  replicateEdges edgeGraph fun _ => m

/-- The cycle of length four: two parallel edges, each subdivided once. -/
def squareGraph : MultiGraph (Fin 2 ⊕ Σ _ : Unit, Fin 2) ((Σ _ : Unit, Fin 2) × Bool) :=
  (bundleGraph 2).subdivide

/-! ### Planarity -/

theorem pointGraph_isPlane : pointGraph.IsPlane :=
  ⟨{ point := fun _ => 0
     point_injective := fun _ _ _ => rfl
     curve := fun e => e.elim
     curve_zero := fun e => e.elim
     curve_one := fun e => e.elim
     interior_injective := fun e => e.elim
     interior_avoids := fun e => e.elim }⟩

/-- The segment from `(0, 0)` to `(1, 0)`. -/
def unitSegment : C(unitInterval, Plane) :=
  ⟨fun t => ((t : ℝ), 0), by fun_prop⟩

theorem edgeGraph_isPlane : edgeGraph.IsPlane := by
  refine ⟨{ point := fun v => ((v : ℕ), 0)
            point_injective := ?_
            curve := fun _ => unitSegment
            curve_zero := ?_
            curve_one := ?_
            interior_injective := ?_
            interior_avoids := ?_ }⟩
  · intro u v h
    have h1 : ((u : ℕ) : ℝ) = ((v : ℕ) : ℝ) := congrArg Prod.fst h
    exact Fin.ext (by exact_mod_cast h1)
  · intro e
    simp [unitSegment, edgeGraph]
  · intro e
    simp [unitSegment, edgeGraph]
  · intro e f s t _ _ h
    refine ⟨Subsingleton.elim _ _, Subtype.ext ?_⟩
    exact congrArg Prod.fst h
  · intro e t ht v h
    have h1 : (t : ℝ) = ((v : ℕ) : ℝ) := congrArg Prod.fst h
    obtain ⟨h0, h1'⟩ := ht
    fin_cases v
    · simp at h1; subst h1; simp at h0
    · simp at h1; subst h1; simp at h1'

theorem bundleGraph_isPlane (m : ℕ) : (bundleGraph m).IsPlane :=
  replicateEdges_isPlane edgeGraph_isPlane _

theorem squareGraph_isPlane : squareGraph.IsPlane :=
  (bundleGraph_isPlane 2).subdivide

/-! ### Values -/

section Values

variable {C : Type} [Fintype C]

/-- One vertex counts the colours. -/
theorem partitionFunction_pointGraph {K : Type} [CommRing K] (M : Matrix C C K) :
    partitionFunction pointGraph M = Fintype.card C := by
  simp [partitionFunction]

/-- The sum over the colourings of two vertices. -/
theorem sum_finTwo_colourings {K : Type} [AddCommMonoid K] (f : (Fin 2 → C) → K) :
    ∑ σ : Fin 2 → C, f σ = ∑ a, ∑ b, f ((piFinTwoEquiv fun _ => C).symm (a, b)) := by
  rw [← (piFinTwoEquiv fun _ => C).symm.sum_comp, Fintype.sum_prod_type]

/-- The marking of the last `q` of `p + q` parallel edges. -/
def lastEdges (p q : ℕ) : (Σ _ : Unit, Fin (p + q)) → Bool := fun e => decide (p ≤ (e.2 : ℕ))

/-- `p + q` parallel edges, the last `q` conjugate: `∑ M(x,y)^p conj(M(x,y))^q`. -/
theorem conjEdgeValue_bundleGraph {K : Type} [CommRing K] (conj : K →+* K) (M : Matrix C C K)
    (p q : ℕ) :
    conjEdgeValue conj M (bundleGraph (p + q)) (lastEdges p q) =
      ∑ x, ∑ y, M x y ^ p * conj (M x y) ^ q := by
  unfold conjEdgeValue
  rw [sum_finTwo_colourings]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hlow : ∀ i : Fin p, ¬ p ≤ (i : ℕ) := fun i => not_le.mpr i.isLt
  rw [Fintype.prod_sigma, Fintype.prod_unique, Fin.prod_univ_add]
  simp [lastEdges, bundleGraph, replicateEdges, edgeGraph, hlow]

/-- The marking of the square with its edges alternately conjugate. -/
def alternateEdges : (Σ _ : Unit, Fin 2) × Bool → Bool := fun e =>
  if e.1.2 = 0 then e.2 else !e.2

/-- **The square with alternate conjugate edges**: for a complex matrix `M`, the value is
`∑_{a,b} P(a,b) conj(P(a,b))` with `P(a,b) = ∑_c M(a,c) conj(M(c,b))`. -/
theorem conjEdgeValue_squareGraph (M : Matrix C C ℂ) :
    conjEdgeValue (starRingEnd ℂ) M squareGraph alternateEdges =
      ∑ a, ∑ b, (∑ c, M a c * starRingEnd ℂ (M c b)) *
        starRingEnd ℂ (∑ c, M a c * starRingEnd ℂ (M c b)) := by
  classical
  unfold conjEdgeValue
  rw [sum_colourings_sumElim, sum_finTwo_colourings]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← (Equiv.arrowCongr (Equiv.uniqueSigma fun _ : Unit => Fin 2) (Equiv.refl C)).symm.sum_comp,
    sum_finTwo_colourings]
  simp only [map_sum, map_mul, Complex.conj_conj, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.prod_prod_type, Fintype.prod_sigma, Fintype.prod_unique, Fin.prod_univ_two]
  simp [alternateEdges, squareGraph, MultiGraph.subdivide, bundleGraph, replicateEdges, edgeGraph,
    Equiv.uniqueSigma]
  ring

end Values

/-! ### Transfer -/

section Transfer

variable {C C' : Type} [Fintype C] [Fintype C']

/-- Equal values on plane multigraphs give equal values with conjugate edges. -/
theorem HasPlanarValuesOf.conjEdgeValue_eq {N : Matrix C C ℂ} {M : Matrix C' C' ℂ}
    (h : HasPlanarValuesOf N M) {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : MultiGraph V E) (hG : G.IsPlane) (ε : E → Bool) :
    conjEdgeValue (starRingEnd ℂ) N G ε = conjEdgeValue (starRingEnd ℂ) M G ε :=
  conjEdgeValue_eq_of_partitionFunction_eq (starRingEnd ℂ) h G hG ε

/-- The value of `M` on `G` with each edge repeated `k` times is the value of the entrywise
`k`-th power of `M` on `G`. -/
theorem partitionFunction_replicateEdges_const {K : Type} [CommRing K] {V E : Type} [Fintype V]
    [DecidableEq V] [Fintype E] (G : MultiGraph V E) (k : ℕ) (M : Matrix C C K) :
    partitionFunction (replicateEdges G fun _ => k) M =
      partitionFunction G (fun x y => M x y ^ k) := by
  unfold partitionFunction
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.prod_sigma]
  simp [replicateEdges]

/-- Equal values on plane multigraphs pass to the entrywise powers. -/
theorem HasPlanarValuesOf.pow {N : Matrix C C ℂ} {M : Matrix C' C' ℂ}
    (h : HasPlanarValuesOf N M) (k : ℕ) :
    HasPlanarValuesOf (fun x y => N x y ^ k) (fun x y => M x y ^ k) := by
  intro V E _ _ _ G hG
  rw [← partitionFunction_replicateEdges_const, ← partitionFunction_replicateEdges_const]
  exact h _ _ _ (replicateEdges_isPlane hG _)

end Transfer

end SymPlGH.Paper.OrderEight
