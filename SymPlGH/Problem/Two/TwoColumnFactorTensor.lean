module

public import SymPlGH.Problem.Binary.BinaryPowerSignature
public import SymPlGH.Statement.FiniteGraphCode
public import SymPlGH.Problem.Degree.DegreeWeighted
/-!
# A two-column GH factorization as a vertex tensor network

For a supplied factorization `M(x,y) = Σ_b A(x,b) A(y,b)` with two
columns, expanding each edge factor and regrouping by vertex gives a
two-state vertex tensor network. Ports are the two ends of each edge
occurrence. A loop therefore contributes two ports at one vertex;
isolated vertices contribute their arity-zero tensor. The identity
holds on every finite multigraph and transfers to the public GH value
of its numbered graph code. This is the exact-value part. The tensor value here is a finite sum, without a claim
about a fixed finite Holant palette or a costed query compiler.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open PlanarCounting.Statement
open scoped BigOperators

variable {K : Type} [CommSemiring K]
variable {V E : Type} [Fintype V] [Fintype E] {q : ℕ}

/-- Vertex incident to one end of an edge occurrence. -/
def graphPortEndpoint (G : MultiGraph V E) : E ⊕ E → V
  | .inl e => G.src e
  | .inr e => G.dst e

/-- Edge occurrence underlying a port. -/
def graphPortEdge : E ⊕ E → E
  | .inl e => e
  | .inr e => e

/-- Ports incident to a vertex, retaining both ends of a loop. -/
def GraphVertexPort (G : MultiGraph V E) (v : V) :=
  {p : E ⊕ E // graphPortEndpoint G p = v}

instance (G : MultiGraph V E) (v : V) :
    Finite (GraphVertexPort G v) := by
  unfold GraphVertexPort
  infer_instance

noncomputable instance (G : MultiGraph V E) (v : V) :
    Fintype (GraphVertexPort G v) := Fintype.ofFinite _

/-- The incident-port fibers partition all edge ends. -/
def graphPortSigmaEquiv (G : MultiGraph V E) :
    (Σ v : V, GraphVertexPort G v) ≃ E ⊕ E where
  toFun := fun x => x.2.val
  invFun := fun p => ⟨graphPortEndpoint G p, ⟨p, rfl⟩⟩
  left_inv := by
    intro ⟨v, p, hp⟩
    cases hp
    rfl
  right_inv := by intro p; rfl

/-- Local tensor after summing the GH colour at one vertex. -/
def graphVertexTensorWeight (G : MultiGraph V E)
    (A : Fin q → Fin 2 → K) (τ : E → Fin 2) (v : V) : K := by
  classical
  letI : Fintype (GraphVertexPort G v) := Fintype.ofFinite _
  exact ∑ x : Fin q,
    ∏ p : GraphVertexPort G v, A x (τ (graphPortEdge p.val))

/-- Two-state vertex tensor contraction over all edge assignments. -/
def graphFactorTensorValue (G : MultiGraph V E)
    (A : Fin q → Fin 2 → K) : K := by
  classical
  exact ∑ τ : E → Fin 2,
    ∏ v : V, graphVertexTensorWeight G A τ v

/-- Symmetric matrix determined by a two-column factor. -/
def graphFactorInteraction (A : Fin q → Fin 2 → K)
    (x y : Fin q) : K :=
  ∑ b : Fin 2, A x b * A y b

/-- GH assignment sum for the factorized interaction. -/
def graphFactorGHValue (G : MultiGraph V E)
    (A : Fin q → Fin 2 → K) : K := by
  classical
  exact ∑ σ : V → Fin q,
    ∏ e : E,
      graphFactorInteraction A (σ (G.src e)) (σ (G.dst e))

/-- Regroup the two endpoint factors of each edge by vertex. -/
theorem graphPortProduct_eq_edgeProduct
    (G : MultiGraph V E) (A : Fin q → Fin 2 → K)
    (σ : V → Fin q) (τ : E → Fin 2) :
    (∏ v : V,
      ∏ p : GraphVertexPort G v,
        A (σ v) (τ (graphPortEdge p.val))) =
      ∏ e : E,
        A (σ (G.src e)) (τ e) *
          A (σ (G.dst e)) (τ e) := by
  classical
  letI : (v : V) → Fintype (GraphVertexPort G v) :=
    fun _ => Fintype.ofFinite _
  calc
    (∏ v : V, ∏ p : GraphVertexPort G v,
        A (σ v) (τ (graphPortEdge p.val))) =
      ∏ x : Σ v : V, GraphVertexPort G v,
        A (σ x.1) (τ (graphPortEdge x.2.val)) := by
          rw [Fintype.prod_sigma]
    _ = ∏ p : E ⊕ E,
          A (σ (graphPortEndpoint G p))
            (τ (graphPortEdge p)) := by
          apply Fintype.prod_equiv (graphPortSigmaEquiv G)
          intro x
          have hx := x.2.property
          simp [graphPortSigmaEquiv, hx]
    _ = ∏ e : E,
          A (σ (G.src e)) (τ e) *
            A (σ (G.dst e)) (τ e) := by
          rw [Fintype.prod_sum_type]
          rw [Finset.prod_mul_distrib]
          rfl

/-- The factorized GH sum equals its two-state tensor contraction. -/
theorem graphFactorGHValue_eq_tensorValue
    (G : MultiGraph V E) (A : Fin q → Fin 2 → K) :
    graphFactorGHValue G A = graphFactorTensorValue G A := by
  classical
  calc
    graphFactorGHValue G A =
      ∑ σ : V → Fin q,
        ∑ τ : E → Fin 2,
          ∏ e : E,
            A (σ (G.src e)) (τ e) *
              A (σ (G.dst e)) (τ e) := by
        unfold graphFactorGHValue graphFactorInteraction
        apply Finset.sum_congr rfl
        intro σ _
        exact Fintype.prod_sum
          (fun e : E => fun b : Fin 2 =>
            A (σ (G.src e)) b * A (σ (G.dst e)) b)
    _ = ∑ τ : E → Fin 2,
          ∑ σ : V → Fin q,
            ∏ e : E,
              A (σ (G.src e)) (τ e) *
                A (σ (G.dst e)) (τ e) := by
        exact Finset.sum_comm
    _ = ∑ τ : E → Fin 2,
          ∑ σ : V → Fin q,
            ∏ v : V,
              ∏ p : GraphVertexPort G v,
                A (σ v) (τ (graphPortEdge p.val)) := by
        apply Finset.sum_congr rfl
        intro τ _
        apply Finset.sum_congr rfl
        intro σ _
        exact (graphPortProduct_eq_edgeProduct G A σ τ).symm
    _ = ∑ τ : E → Fin 2,
          ∏ v : V, graphVertexTensorWeight G A τ v := by
        apply Finset.sum_congr rfl
        intro τ _
        exact (Fintype.prod_sum
          (fun v : V => fun x : Fin q =>
            ∏ p : GraphVertexPort G v,
              A x (τ (graphPortEdge p.val)))).symm
    _ = graphFactorTensorValue G A := rfl

end SymPlGH.GHStatement
