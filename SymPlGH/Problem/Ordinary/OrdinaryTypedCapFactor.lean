module

public import SymPlGH.Problem.Marked.MarkedReflectedCapGram
public import SymPlGH.Problem.Ordinary.OrdinaryRosterPrefixIteration

/-!
# Exact typed coefficients at a reflected cap

An open tensor is zero outside its declared product of codes.
The shared-prefix sum thus restricts to that prefix code. The
remaining exact array stays supported on the two site legs and
the two typed tails.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.OrderedRosterAssembly
open scoped Classical BigOperators

variable {a b : ℕ} {C H I Z K : Type}

/-- Zero extension of an ordinary tensor from its typed prefix,
next site and remaining tail. -/
def ordinarySplitSupport (head : H ↪ (Fin a → C)) (site : I ↪ C) (tail : Z ↪ (Fin b → C))
    [Zero K] (f : (Fin (a+(b+1)) → C) → K) : Prop :=
  ∀ z c y, z ∉ Set.range head ∨ c ∉ Set.range site ∨ y ∉ Set.range tail →
    f (Fin.append z (Fin.cons c y)) = 0

/-- The two site colours in the exact retained indexing. -/
abbrev pairedSiteCoordinates (site : I ↪ C) : I × I ↪ (Fin 2 → C) :=
  FramedProductData.ordinaryCutPairCoordinates (Code := fun _ : Unit => I) (fun _ => site) () ()

/-- The two tails in the remaining cap order. -/
def pairedTailCoordinates (tail : Z ↪ (Fin b → C)) : Z × Z ↪ (Fin (pairedPortCount b) → C) :=
  (tail.prodMap tail).trans (pairedAssignments b).symm.toEmbedding

private theorem mem_pairedSiteCoordinates_range (site : I ↪ C) (p : Fin 2 → C) :
    p ∈ Set.range (pairedSiteCoordinates site) ↔
      p 0 ∈ Set.range site ∧ p 1 ∈ Set.range site := by
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    exact ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    refine ⟨(x,y),?_⟩
    funext i
    fin_cases i
    · exact hx
    · exact hy

private theorem pairedTailCoordinates_eval (tail : Z ↪ (Fin b → C)) (x y : Z) :
    pairedAssignments b (pairedTailCoordinates tail (x,y)) = (tail x,tail y) :=
  (pairedAssignments b).apply_symm_apply _

private theorem mem_pairedTailCoordinates_range (tail : Z ↪ (Fin b → C))
    (p : Fin (pairedPortCount b) → C) :
    p ∈ Set.range (pairedTailCoordinates tail) ↔
      (pairedAssignments b p).1 ∈ Set.range tail ∧ (pairedAssignments b p).2 ∈ Set.range tail := by
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    rw [pairedTailCoordinates_eval]
    exact ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    refine ⟨(x,y),(pairedAssignments b).injective ?_⟩
    rw [pairedTailCoordinates_eval]
    exact Prod.ext hx hy

variable [Field K]

/-- A single open state read through the exact product coordinates
of its split. Rows are the next site and tail, columns the prefix. -/
def splitOpenCoefficientMatrix (embed : K →+* ℂ)
    (head : H ↪ (Fin a → C)) (site : I ↪ C) (tail : Z ↪ (Fin b → C))
    (f : (Fin (a+(b+1)) → C) → K) : Matrix (I × Z) H ℂ :=
  Matrix.of fun p z => embed (f (Fin.append (head z) (Fin.cons (site p.1) (tail p.2))))

variable [Fintype C] [Fintype H]

/-- A reflected residual has the exact typed row and column
support. Restricting to that support gives its common-chart
partial pairing at the next cap. -/
theorem reflectedPrefixArray_support_and_factor
    (embed : K →+* ℂ) (conjugate : K →+* K)
    (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (head : H ↪ (Fin a → C)) (site : I ↪ C) (tail : Z ↪ (Fin b → C))
    (f g : (Fin (a+(b+1)) → C) → K)
    (left : ordinarySplitSupport head site tail f) (right : ordinarySplitSupport head site tail g) :
    let U := initialBoundaryArray (reflectedPrefixTensor conjugate a (b+1) f g)
    (∀ a p, p ∉ Set.range (pairedSiteCoordinates site) → U a p = 0) ∧
    (∀ a ∉ Set.range (pairedTailCoordinates tail), ∀ p, U a p = 0) ∧
    ((U.submatrix (pairedTailCoordinates tail) (pairedSiteCoordinates site)).map embed)ᵀ =
      reflectedPairCutFactor (splitOpenCoefficientMatrix embed head site tail g *
        (splitOpenCoefficientMatrix embed head site tail f)ᴴ) := by
  let U := initialBoundaryArray (reflectedPrefixTensor conjugate a (b+1) f g)
  have read (z : Fin (pairedPortCount b) → C) (p : Fin 2 → C) :
      U z p = ∑ c : Fin a → C,
        conjugate (f (Fin.append c (Fin.cons (p 0) (pairedAssignments b z).1))) *
          g (Fin.append c (Fin.cons (p 1) (pairedAssignments b z).2)) := by
    simp only [U,initialBoundaryArray,Matrix.of_apply,reflectedPrefixTensor,pairedAssignments_append]
  refine ⟨?_,?_,?_⟩
  · intro z p outside
    refine (read z p).trans ?_
    apply Finset.sum_eq_zero
    intro c _
    by_cases first : p 0 ∈ Set.range site
    · have second : p 1 ∉ Set.range site := fun hit =>
        outside ((mem_pairedSiteCoordinates_range site p).mpr ⟨first,hit⟩)
      rw [right _ _ _ (Or.inr (Or.inl second)),mul_zero]
    · rw [left _ _ _ (Or.inr (Or.inl first)),map_zero,zero_mul]
  · intro z outside p
    refine (read z p).trans ?_
    apply Finset.sum_eq_zero
    intro c _
    by_cases first : (pairedAssignments b z).1 ∈ Set.range tail
    · have second : (pairedAssignments b z).2 ∉ Set.range tail := fun hit =>
        outside ((mem_pairedTailCoordinates_range tail z).mpr ⟨first,hit⟩)
      rw [right _ _ _ (Or.inr (Or.inr second)),mul_zero]
    · rw [left _ _ _ (Or.inr (Or.inr first)),map_zero,zero_mul]
  · ext ⟨i,j⟩ ⟨x,y⟩
    change embed (U (pairedTailCoordinates tail (x,y)) (pairedSiteCoordinates site (i,j))) =
      (splitOpenCoefficientMatrix embed head site tail g *
        (splitOpenCoefficientMatrix embed head site tail f)ᴴ) (j,y) (i,x)
    rw [read,pairedTailCoordinates_eval,Matrix.mul_apply]
    let F := fun c => f (Fin.append c (Fin.cons (site i) (tail x)))
    let G := fun c => g (Fin.append c (Fin.cons (site j) (tail y)))
    let term : (Fin a → C) → K := fun c => conjugate (F c) * G c
    let image := (Finset.univ : Finset H).map head
    have restricted : (∑ c ∈ image, term c) = ∑ c, term c := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro c _ missing
      have outside : c ∉ Set.range head := by simpa [image] using missing
      simp only [term,F,left _ _ _ (Or.inl outside),map_zero,zero_mul]
    change embed (∑ c, term c) = _
    rw [← restricted,Finset.sum_map,map_sum]
    apply Finset.sum_congr rfl
    intro z _
    simp only [term,F,G,map_mul,compatible,splitOpenCoefficientMatrix,Matrix.of_apply,
      Matrix.conjTranspose_apply]
    exact mul_comm _ _

end SymPlGH.TwoSorted
