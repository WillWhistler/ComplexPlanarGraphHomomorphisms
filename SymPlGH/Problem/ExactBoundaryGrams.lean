module

public import SymPlGH.Problem.BoundaryGramFiniteness
public import SymPlGH.Problem.Binary.BinaryFrameCoefficientEmbedding
public import SymPlGH.Core.OrdinaryReducedGramContraction

/-!
# Exact trace-normalized graph Grams

The complex channel proof bounds the Gram frames. Injectivity of the
coefficient embedding gives finite frames of exact matrices in the
original field, including the zero Gram.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom SymPlGH
open scoped Classical Matrix

variable {a b : ℕ} {C K : Type} [Fintype C] [Field K]

/-- The reduced Gram in the convention used for the one-wire
contraction factors. -/
def orderedBoundaryReducedGram {V E : Type} [Fintype V] [Fintype E]
    (conjugate : K →+* K) (G : MultiGraph (Fin a ⊕ (Fin b ⊕ V)) E)
    (W : E → Matrix C C K) : Matrix (Fin a → C) (Fin a → C) K :=
  ordinaryReducedGram conjugate (splitBoundaryArray G W).transpose

/-- The normalized reduced Grams from actual graphs with the retained
ports as one initial interval. -/
def normalizedOrderedBoundaryGrams (conjugate : K →+* K)
    (tables : Set (Matrix C C K)) (a : ℕ) :
    Set (Matrix (Fin a → C) (Fin a → C) K) :=
  {R | ∃ (b : ℕ) (V E : Type) (_ : Fintype V) (_ : Fintype E)
    (G : MultiGraph (Fin a ⊕ (Fin b ⊕ V)) E), Nonempty (SplitBoundaryDrawing G) ∧
    ∃ W : E → Matrix C C K, (∀ e, W e ∈ tables) ∧
      R = ordinaryTraceNormalize (orderedBoundaryReducedGram conjugate G W)}

private def embeddedTables (embed : K →+* ℂ) (tables : Set (Matrix C C K)) :
    Set (Matrix C C ℂ) :=
  (fun A : Matrix C C K => A.map embed) '' tables

omit [Fintype C] in
private theorem embeddedTables_conjugate (embed : K →+* ℂ) (conjugate : K →+* K)
    (compatible : ∀ x, embed (conjugate x) = star (embed x))
    (tables : Set (Matrix C C K)) (closed : ∀ A ∈ tables, A.map conjugate ∈ tables) :
    ∀ A ∈ embeddedTables embed tables,
      ∃ B ∈ embeddedTables embed tables, ∃ c : ℂˣ, B = (c : ℂ) • A.map star := by
  rintro _ ⟨A,hA,rfl⟩
  refine ⟨(A.map conjugate).map embed,⟨_,closed A hA,rfl⟩,1,?_⟩
  ext i j
  simp only [Matrix.map_apply,Units.val_one,one_smul,compatible]

private def complexGramPresentations {J : Type} [Fintype J]
    (tables : Set (Matrix C C ℂ)) (index : J ≃ (Fin a → C)) : Set (Matrix J J ℂ) :=
  {R | R.trace = 1 ∧ ∃ (b : ℕ) (V E : Type) (_ : Fintype V) (_ : Fintype E)
    (G : MultiGraph (Fin a ⊕ (Fin b ⊕ V)) E), Nonempty (SplitBoundaryDrawing G) ∧
    ∃ W : E → Matrix C C ℂ, (∀ e, W e ∈ tables) ∧ ∃ c : ℂ,
      R = c • Matrix.of fun i j => ∑ z, splitBoundaryArray G W (index i) z *
        star (splitBoundaryArray G W (index j) z)}

private theorem finite_normalizedOrderedBoundaryGrams_of_complex
    {J : Type} [Fintype J] (index : J ≃ (Fin a → C))
    (embed : K →+* ℂ) (conjugate : K →+* K)
    (compatible : ∀ x, embed (conjugate x) = star (embed x))
    (tables : Set (Matrix C C K))
    (finite : (complexGramPresentations (embeddedTables embed tables) index).Finite) :
    (normalizedOrderedBoundaryGrams conjugate tables a).Finite := by
  let changeBasis (R : Matrix (Fin a → C) (Fin a → C) K) : Matrix J J ℂ :=
    Matrix.of fun i j => embed (R (index j) (index i))
  have injective : Function.Injective changeBasis := by
    intro R S eq
    ext i j
    apply embed.injective
    have h := congrArg (fun M : Matrix J J ℂ => M (index.symm j) (index.symm i)) eq
    simpa only [changeBasis,Matrix.of_apply,index.apply_symm_apply] using h
  have trace (R : Matrix (Fin a → C) (Fin a → C) K) :
      (changeBasis R).trace = embed R.trace := by
    simp only [Matrix.trace,Matrix.diag,map_sum,changeBasis,Matrix.of_apply]
    exact Fintype.sum_equiv index (fun i => embed (R (index i) (index i)))
      (fun j => embed (R j j)) (fun _ => rfl)
  apply ((finite.insert (0 : Matrix J J ℂ)).preimage injective.injOn).subset
  rintro R ⟨b,V,E,_,_,G,plane,W,labels,rfl⟩
  let S := orderedBoundaryReducedGram conjugate G W
  rw [Set.mem_preimage, Set.mem_insert_iff]
  by_cases zero : S.trace = 0
  · left
    change changeBasis (ordinaryTraceNormalize S) = 0
    rw [ordinaryTraceNormalize,zero,inv_zero,zero_smul]
    ext i j
    exact map_zero embed
  · right
    have normalized : (ordinaryTraceNormalize S).trace = 1 := by
      rw [ordinaryTraceNormalize,Matrix.trace_smul,smul_eq_mul,inv_mul_cancel₀ zero]
    change changeBasis (ordinaryTraceNormalize S) ∈
      complexGramPresentations (embeddedTables embed tables) index
    refine ⟨by rw [trace,normalized,map_one],b,V,E,inferInstance,inferInstance,G,plane,
      (fun e => (W e).map embed),fun e => ⟨W e,labels e,rfl⟩,embed S.trace⁻¹,?_⟩
    ext i j
    simp only [changeBasis,Matrix.of_apply,ordinaryTraceNormalize,Matrix.smul_apply,
      smul_eq_mul,map_mul]
    congr 1
    simp only [S,orderedBoundaryReducedGram,ordinaryReducedGram,Matrix.mul_apply,
      Matrix.transpose_apply,Matrix.map_apply,map_sum,map_mul,compatible]
    apply Finset.sum_congr rfl
    intro z _
    have mapped (x : Fin a → C) :
        splitBoundaryArray G (fun e => (W e).map embed) x z =
          embed (splitBoundaryArray G W x z) := by
      simp only [splitBoundaryArray,boundaryGraphValue,map_sum,map_mul,map_prod,map_one,
        Matrix.map_apply]
    rw [mapped, mapped, mul_comm]

/-- One-port Grams are finite over the exact coefficient field. -/
theorem finite_normalizedOrderedOnePortGrams
    (embed : K →+* ℂ) (conjugate : K →+* K)
    (compatible : ∀ x, embed (conjugate x) = star (embed x))
    (tables : Set (Matrix C C K)) (closed : ∀ A ∈ tables, A.map conjugate ∈ tables)
    (finite : (projectiveRay K '' {A | PlanarBinaryGraphValue tables A}).Finite) :
    (normalizedOrderedBoundaryGrams conjugate tables 1).Finite := by
  let index := (Equiv.funUnique (Fin 1) C).symm
  apply finite_normalizedOrderedBoundaryGrams_of_complex index embed conjugate compatible tables
  exact finite_normalizedOnePortBoundaryGrams (embeddedTables embed tables)
    (embeddedTables_conjugate embed conjugate compatible tables closed)
    (finite_complexPlanarBinaryGraphRays_of_source embed tables finite)
    _ (fun _ h => by exact h.1) (fun _ h => by exact h.2)

/-- Grams on two adjacent retained ports are finite over the exact
coefficient field. -/
theorem finite_normalizedOrderedTwoPortGrams [DecidableEq C]
    (embed : K →+* ℂ) (conjugate : K →+* K)
    (compatible : ∀ x, embed (conjugate x) = star (embed x))
    (tables : Set (Matrix C C K)) (closed : ∀ A ∈ tables, A.map conjugate ∈ tables)
    (finite : (projectiveRay K '' {A | PlanarBinaryGraphValue tables A}).Finite) :
    (normalizedOrderedBoundaryGrams conjugate tables 2).Finite := by
  let index := (finTwoArrowEquiv C).symm
  apply finite_normalizedOrderedBoundaryGrams_of_complex index embed conjugate compatible tables
  apply finite_normalizedTwoPortBoundaryGrams (embeddedTables embed tables)
    (embeddedTables_conjugate embed conjugate compatible tables closed)
    (finite_complexPlanarBinaryGraphRays_of_source embed tables finite)
    _ (fun _ h => by exact h.1)
  rintro R ⟨_,b,V,E,_,_,G,plane,W,labels,c,h⟩
  refine ⟨b,V,E,inferInstance,inferInstance,G,plane,W,labels,c,?_⟩
  rw [h]
  congr 1

end SymPlGH
