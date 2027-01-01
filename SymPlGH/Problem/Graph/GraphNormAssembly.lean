module

public import SymPlGH.Problem.BoundaryArrayWitness
public import SymPlGH.Problem.ClosedGraphSUnits

/-!
# Norm bounds for contractions of actual graph tensors

The Gram bound is used only at physical ordered boundaries. A
certificate may change coordinates in a tensor identity, but must
supply an actual graph witness for each Gram readout.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH
open scoped Classical Matrix

variable {C K : Type} [Fintype C] [Field K]

/-- The tensor product of two boundary tensors. -/
def juxtaposeBoundaryTensors {a b : ℕ}
    (f : (Fin a → C) → K) (g : (Fin b → C) → K) (pins : Fin (a+b) → C) : K :=
  f (pins ∘ Fin.castAdd b) * g (pins ∘ Fin.natAdd a)

/-- The squared norm of a juxtaposition is the product of the squared norms. -/
theorem tensorSquaredNorm_juxtaposeBoundaryTensors (conjugate : K →+* K) {a b : ℕ}
    (f : (Fin a → C) → K) (g : (Fin b → C) → K) :
    tensorSquaredNorm conjugate (juxtaposeBoundaryTensors f g) =
      tensorSquaredNorm conjugate f * tensorSquaredNorm conjugate g := by
  rw [← tensorSquaredNorm_reindex (Fin.appendEquiv a b)]
  simp only [tensorSquaredNorm,juxtaposeBoundaryTensors,Function.comp_apply,
    Finset.sum_mul_sum,Fintype.sum_prod_type,map_mul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have left : ((Fin.appendEquiv a b) (x,y)) ∘ Fin.castAdd b = x :=
    funext (fun i => Fin.append_left x y i)
  have right : ((Fin.appendEquiv a b) (x,y)) ∘ Fin.natAdd a = y :=
    funext (fun i => Fin.append_right x y i)
  rw [left,right]
  ac_rfl

/-- A contraction certificate with its precise physical Gram
resources. At a primitive, the squared norm is part of the data. -/
inductive OrderedGraphNormAssembly (conjugate : K →+* K) (tables : Set (Matrix C C K))
    (primitives : Set K) : ∀ n : ℕ, ((Fin n → C) → K) → Prop
  | primitive {n : ℕ} {f : (Fin n → C) → K} (norm : tensorSquaredNorm conjugate f ∈ primitives) :
      OrderedGraphNormAssembly conjugate tables primitives n f
  | reindex {a b : ℕ} {f : (Fin a → C) → K} (index : (Fin b → C) ≃ (Fin a → C))
      (source : OrderedGraphNormAssembly conjugate tables primitives a f) :
      OrderedGraphNormAssembly conjugate tables primitives b (f ∘ index)
  | juxtapose {a b : ℕ} {f : (Fin a → C) → K} {g : (Fin b → C) → K}
      (first : OrderedGraphNormAssembly conjugate tables primitives a f)
      (second : OrderedGraphNormAssembly conjugate tables primitives b g) :
      OrderedGraphNormAssembly conjugate tables primitives (a+b) (juxtaposeBoundaryTensors f g)
  | join {a b : ℕ} {f : (Fin (a+1) → C) → K} {g : (Fin (b+1) → C) → K}
      (actualFirst : f ∈ orderedBoundaryGraphValues tables (a+1))
      (actualSecond : g ∈ orderedBoundaryGraphValues tables (b+1))
      (first : OrderedGraphNormAssembly conjugate tables primitives (a+1) f)
      (second : OrderedGraphNormAssembly conjugate tables primitives (b+1) g) :
      OrderedGraphNormAssembly conjugate tables primitives (a+b) (joinFinalTensor f g)
  | cap {b : ℕ} {f : (Fin (2+b) → C) → K}
      (actual : f ∈ orderedBoundaryGraphValues tables (2+b))
      (source : OrderedGraphNormAssembly conjugate tables primitives (2+b) f) :
      OrderedGraphNormAssembly conjugate tables primitives b (capInitialTensor f)

private theorem unitValuesWithZero_mul (group : Subgroup Kˣ)
    {x y : K} (hx : x ∈ unitValuesWithZero group) (hy : y ∈ unitValuesWithZero group) :
    x * y ∈ unitValuesWithZero group := by
  rcases hx with rfl | ⟨u,hu,rfl⟩
  · exact Or.inl (zero_mul _)
  rcases hy with rfl | ⟨v,hv,rfl⟩
  · exact Or.inl (mul_zero _)
  exact Or.inr ⟨u*v,group.mul_mem hu hv,rfl⟩

private abbrev PortGram (C K : Type) (n : ℕ) := Matrix (Fin n → C) (Fin n → C) K

private def joinNormFactor (p : PortGram C K 1 × PortGram C K 1) : K :=
  (p.1 * p.2ᵀ).trace

private def capNormFactor (g : PortGram C K 2) : K :=
  let covector : Matrix Unit (Fin 2 → C) K := initialPairCovector
  let compressed : Matrix Unit Unit K := covector * g * covectorᵀ
  compressed () ()

/-- The finite physical Gram frames generate only finitely many
local scalar factors, independent of the number of graph vertices. -/
theorem exists_orderedGraphNormGroup
    (embed : K →+* ℂ) (conjugate : K →+* K)
    (compatible : ∀ x, embed (conjugate x) = star (embed x))
    (tables : Set (Matrix C C K)) (primitives : Set K) (finitePrimitives : primitives.Finite)
    (finiteOne : (normalizedOrderedBoundaryGrams conjugate tables 1).Finite)
    (finiteTwo : (normalizedOrderedBoundaryGrams conjugate tables 2).Finite) :
    ∃ group : Subgroup Kˣ, group.FG ∧
      ∀ n f, OrderedGraphNormAssembly conjugate tables primitives n f →
        tensorSquaredNorm conjugate f ∈ unitValuesWithZero group := by
  let one := normalizedOrderedBoundaryGrams conjugate tables 1
  let two := normalizedOrderedBoundaryGrams conjugate tables 2
  let factors := primitives ∪ joinNormFactor '' (one ×ˢ one) ∪ capNormFactor '' two
  have finite : factors.Finite :=
    (finitePrimitives.union ((finiteOne.prod finiteOne).image joinNormFactor)).union
      (finiteTwo.image capNormFactor)
  let generating := (Units.val : Kˣ → K) ⁻¹' factors
  let group := Subgroup.closure generating
  have fg : group.FG :=
    (Subgroup.fg_iff group).mpr ⟨generating,rfl,finite.preimage Units.val_injective.injOn⟩
  have generator (x : K) (hx : x ∈ factors) : x ∈ unitValuesWithZero group := by
    by_cases zero : x = 0
    · exact Or.inl zero
    · exact Or.inr ⟨Units.mk0 x zero,Subgroup.subset_closure hx,rfl⟩
  refine ⟨group,fg,?_⟩
  intro n f tree
  induction tree with
  | primitive h => exact generator _ (Or.inl (Or.inl h))
  | reindex index _ ih =>
    rw [tensorSquaredNorm_reindex index]
    exact ih
  | juxtapose _ _ ihFirst ihSecond =>
    rw [tensorSquaredNorm_juxtaposeBoundaryTensors]
    exact unitValuesWithZero_mul group ihFirst ihSecond
  | @join a b f g actualFirst actualSecond _ _ ihFirst ihSecond =>
    let S := normalizedOrdinaryReducedGram conjugate (finalBoundaryArray f)
    let T := normalizedOrdinaryReducedGram conjugate (finalBoundaryArray g)
    have oneFirst : S ∈ one := by
      obtain ⟨V,E,_,_,G,⟨D⟩,W,labels,rfl⟩ := actualFirst
      exact normalized_finalOnePortArray_mem conjugate tables G D W labels
    have oneSecond : T ∈ one := by
      obtain ⟨V,E,_,_,G,⟨D⟩,W,labels,rfl⟩ := actualSecond
      exact normalized_finalOnePortArray_mem conjugate tables G D W labels
    have scalar : joinNormFactor (S,T) ∈ factors :=
      Or.inl (Or.inr ⟨(S,T),⟨oneFirst,oneSecond⟩,rfl⟩)
    rw [tensorSquaredNorm_joinFinal embed conjugate compatible]
    exact unitValuesWithZero_mul group (unitValuesWithZero_mul group ihFirst ihSecond)
      (generator _ scalar)
  | @cap b f actual _ ih =>
    let S := normalizedOrdinaryReducedGram conjugate (initialBoundaryArray f)
    have gram : S ∈ two := by
      obtain ⟨V,E,_,_,G,⟨D⟩,W,labels,rfl⟩ := actual
      exact normalized_initialBoundaryArray_mem conjugate tables G D W labels
    have scalar : capNormFactor S ∈ factors := Or.inr ⟨S,gram,rfl⟩
    rw [tensorSquaredNorm_capInitial embed conjugate compatible]
    exact unitValuesWithZero_mul group ih (generator _ scalar)

variable [NumberField K] [DecidableEq C]

/-- Closing certified contractions gives a single ray bound for all
ordered boundaries of the conjugation-closed palette. -/
theorem finite_orderedBoundaryGraphRays_of_closedAssemblies
    (tables : Set (Matrix C C K)) (finite : tables.Finite)
    (embed : K →+* ℂ) (conjugate : K →+* K)
    (compatible : ∀ x, embed (conjugate x) = star (embed x))
    (closed : ∀ A ∈ tables, A.map conjugate ∈ tables)
    (binary : (projectiveRay K '' {A | PlanarBinaryGraphValue tables A}).Finite)
    (primitives : Set K) (finitePrimitives : primitives.Finite)
    (assembled : ∀ z ∈ closedPlaneGraphValues tables,
      OrderedGraphNormAssembly conjugate tables primitives 0 (fun _ => z))
    (n : ℕ) : (projectiveRay K '' orderedBoundaryGraphValues tables n).Finite := by
  obtain ⟨G,fg,norm⟩ := exists_orderedGraphNormGroup embed conjugate compatible tables
    primitives finitePrimitives
    (finite_normalizedOrderedOnePortGrams embed conjugate compatible tables closed binary)
    (finite_normalizedOrderedTwoPortGrams embed conjugate compatible tables closed binary)
  apply finite_orderedBoundaryGraphRays_of_closedNormProducts tables finite embed conjugate
    compatible closed G fg _ n
  intro u value
  let expected := u * Units.map conjugate.toMonoidHom u
  have mem : (expected : K) ∈ unitValuesWithZero G := by
    have bound := norm 0 _ (assembled (u : K) value)
    simpa [tensorSquaredNorm,Fintype.sum_unique,mul_comm,expected] using bound
  rcases mem with zero | ⟨v,hv,eq⟩
  · exact (Units.ne_zero expected zero).elim
  · change expected ∈ G
    rw [← Units.ext eq]
    exact hv

end SymPlGH
