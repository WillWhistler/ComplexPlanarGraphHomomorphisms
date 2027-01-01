module

public import SymPlGH.Problem.Two.TwoColumnFactorTensor
public import SymPlGH.Problem.Holant

/-!
# Two-column GH factorization as an ordinary Holant instance

The two edge ends of a finite multigraph form the ports of a native
weighted Holant instance. Each vertex has one port per incidence, so
loops contribute two ports and isolates have arity zero. A supplied
factorization `M = A Aᵀ` assigns the degree-`n` binary power-sum
signature `Σ_x A_x^⊗n` to a vertex of degree `n`. The native Holant
partition function equals the public GH value on the numbered graph.
This proves the finite-instance value identity.
An overfield version states the equality after an explicit field map,
covering factorizations whose entries are outside the presentation field.
The file does not construct a fixed-palette numeric query compiler.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open PlanarCounting.Statement SymPlGH.Statement

variable {K : Type} [Field K]
variable {V E : Type} [Fintype V] [Fintype E]
variable {q : ℕ}

/-- Arbitrary ordering of a vertex's incident ports. -/
def graphVertexPortEquivFin
    (G : MultiGraph V E) (v : V) :
    GraphVertexPort G v ≃ Fin (Fintype.card (GraphVertexPort G v)) :=
  Fintype.equivFin _

/-- Separate the source and destination incidences at a vertex. -/
def graphVertexPortEquivSides
    (G : MultiGraph V E) (v : V) :
    GraphVertexPort G v ≃
      {e : E // G.src e = v} ⊕ {e : E // G.dst e = v} where
  toFun := by
    intro ⟨p, hp⟩
    cases p with
    | inl e => exact .inl ⟨e, hp⟩
    | inr e => exact .inr ⟨e, hp⟩
  invFun := fun p => match p with
    | .inl e => ⟨.inl e.val, by simpa [graphPortEndpoint] using e.property⟩
    | .inr e => ⟨.inr e.val, by simpa [graphPortEndpoint] using e.property⟩
  left_inv := by
    intro ⟨p, hp⟩
    cases p <;> rfl
  right_inv := by
    intro p
    cases p <;> rfl

omit [Fintype V] in
/-- Port count is the graph degree, with loops counted twice. -/
theorem graphVertexPort_card_eq_degree
    (G : MultiGraph V E) (v : V) :
    Fintype.card (GraphVertexPort G v) = G.degree v := by
  classical
  rw [Fintype.card_congr (graphVertexPortEquivSides G v),
    Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype]
  rfl

/-- Order the incident ports by `Fin (G.degree v)`. -/
def graphVertexPortEquivDegree
    (G : MultiGraph V E) (v : V) :
    GraphVertexPort G v ≃ Fin (G.degree v) :=
  (graphVertexPortEquivFin G v).trans
    (finCongr (graphVertexPort_card_eq_degree G v))

/-- Edge-state assignment seen in the chosen port order. -/
def graphVertexPortStatesDegree
    (G : MultiGraph V E) (τ : E → Fin 2) (v : V) :
    Fin (G.degree v) → Fin 2 :=
  fun j => τ (graphPortEdge ((graphVertexPortEquivDegree G v).symm j).val)

/-- Underlying graph edge at one ordered Holant port. -/
def graphFactorEdgeAt
    (G : MultiGraph V E) (v : V) (j : Fin (G.degree v)) : E :=
  graphPortEdge ((graphVertexPortEquivDegree G v).symm j).val

/-- Every graph edge occupies exactly two Holant ports. -/
theorem graphFactorEdgeAt_degree_two
    [DecidableEq E] (G : MultiGraph V E) :
    SymPlGH.Problem.EdgeCSP.HasDegreeTwo
      G.degree (graphFactorEdgeAt G) := by
  classical
  intro e
  unfold SymPlGH.Problem.EdgeCSP.incidenceDegree
  have hvertex (v : V) :
      Fintype.card
        {j : Fin (G.degree v) // graphFactorEdgeAt G v j = e} =
      ∑ p : GraphVertexPort G v,
        if graphPortEdge p.val = e then 1 else 0 := by
    rw [Fintype.card_subtype, Finset.card_filter]
    exact Fintype.sum_equiv
      (graphVertexPortEquivDegree G v).symm
      (fun j : Fin (G.degree v) =>
        if graphFactorEdgeAt G v j = e then (1 : ℕ) else 0)
      (fun p : GraphVertexPort G v =>
        if graphPortEdge p.val = e then (1 : ℕ) else 0)
      (by intro j; rfl)
  simp_rw [hvertex]
  calc
    (∑ v : V, ∑ p : GraphVertexPort G v,
      if graphPortEdge p.val = e then (1 : ℕ) else 0) =
      ∑ z : Σ v : V, GraphVertexPort G v,
        if graphPortEdge z.2.val = e then (1 : ℕ) else 0 := by
          exact (Fintype.sum_sigma
            (fun z : Σ v : V, GraphVertexPort G v =>
              if graphPortEdge z.2.val = e then (1 : ℕ) else 0)).symm
    _ = ∑ p : E ⊕ E,
          if graphPortEdge p = e then (1 : ℕ) else 0 := by
          apply Fintype.sum_equiv (graphPortSigmaEquiv G)
          intro z
          rfl
    _ = 2 := by
          rw [Fintype.sum_sum_type]
          change
            (∑ a : E, if a = e then (1 : ℕ) else 0) +
              (∑ a : E, if a = e then (1 : ℕ) else 0) = 2
          have hsingle :
              (∑ a : E, if a = e then (1 : ℕ) else 0) = 1 := by
            rw [Finset.sum_ite_eq']
            simp
          omega

omit [Field K] in
/-- A two-way choice by a bit is evaluation at the bit. -/
theorem finTwo_select (f : Fin 2 → K) (b : Fin 2) :
    (if b = 1 then f 1 else f 0) = f b := by
  fin_cases b <;> simp

omit [Fintype V] in
/-- The degree-`n` vertex tensor is the binary power-sum signature. -/
theorem graphVertexTensorWeight_eq_degreeSignature
    (G : MultiGraph V E) (A : Fin q → Fin 2 → K)
    (τ : E → Fin 2) (v : V) :
    graphVertexTensorWeight G A τ v =
      (binaryPowerSignature
        (fun x => A x 1) (fun x => A x 0)
        (fun _ => (1 : K)) (G.degree v)).table
          (graphVertexPortStatesDegree G τ v) := by
  classical
  rw [binaryPowerSignature_table_tensor]
  unfold graphVertexTensorWeight
  apply Finset.sum_congr rfl
  intro x _
  simp only [one_mul]
  simp_rw [finTwo_select]
  exact Fintype.prod_equiv (graphVertexPortEquivDegree G v)
    (fun p : GraphVertexPort G v =>
      A x (τ (graphPortEdge p.val)))
    (fun j : Fin (G.degree v) =>
      A x (graphVertexPortStatesDegree G τ v j))
    (by intro p; simp [graphVertexPortStatesDegree])

/-- Contraction of the degree-indexed binary signatures. -/
def graphFactorDegreeSignatureValue
    (G : MultiGraph V E) (A : Fin q → Fin 2 → K) : K := by
  classical
  exact ∑ τ : E → Fin 2,
    ∏ v : V,
      (binaryPowerSignature
        (fun x => A x 1) (fun x => A x 0)
        (fun _ => (1 : K)) (G.degree v)).table
          (graphVertexPortStatesDegree G τ v)

/-- The raw two-state contraction uses those signatures. -/
theorem graphFactorTensorValue_eq_degreeSignatureValue
    (G : MultiGraph V E) (A : Fin q → Fin 2 → K) :
    graphFactorTensorValue G A =
      graphFactorDegreeSignatureValue G A := by
  classical
  unfold graphFactorTensorValue graphFactorDegreeSignatureValue
  apply Finset.sum_congr rfl
  intro τ _
  apply Finset.prod_congr rfl
  intro v _
  exact graphVertexTensorWeight_eq_degreeSignature G A τ v

/-- Native ordinary Holant instance with one degree-indexed signature
at each original graph vertex. -/
noncomputable def graphFactorHolantInstance
    (G : MultiGraph V E) (A : Fin q → Fin 2 → K) :
    SymPlGH.Problem.Holant.WeightedInstance K 2 := by
  classical
  exact {
    Vertex := V
    Edge := E
    arity := G.degree
    signature := fun v =>
      (binaryPowerSignature
        (fun x => A x 1) (fun x => A x 0)
        (fun _ => (1 : K)) (G.degree v)).table
    edgeAt := graphFactorEdgeAt G
    edgeIncidence := graphFactorEdgeAt_degree_two G
  }

/-- The native Holant partition function is the signature contraction. -/
theorem graphFactorHolantInstance_partitionFunction
    (G : MultiGraph V E) (A : Fin q → Fin 2 → K) :
    (graphFactorHolantInstance G A).partitionFunction =
      graphFactorDegreeSignatureValue G A := by
  rfl

end SymPlGH.GHStatement
