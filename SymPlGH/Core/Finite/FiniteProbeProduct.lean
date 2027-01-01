module

public import SymPlGH.Core.Finite.FiniteTableProbes

/-!
# Tensor products of separating tests

The product of two separating and detecting families again
separates independent pairs and detects nonzero functions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped BigOperators

variable {K I J B C A D : Type*} [Field K] [Fintype I] [Fintype J]

/-- Products of the matrix entries of two tests. -/
def productProbe (P : B → I → K) (Q : C → J → K)
    (row : B × C) (column : I × J) : K :=
  P row.1 column.1 * Q row.2 column.2

/-- A product probe is the iterated probe. -/
theorem weightedProbe_product (P : B → I → K) (Q : C → J → K)
    (U : I × J → K) (b : B) (c : C) :
    weightedProbe (productProbe P Q) U (b,c) =
      weightedProbe Q (fun j => weightedProbe P (fun i => U (i,j)) b) c := by
  simp only [weightedProbe,productProbe,Fintype.sum_prod_type,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

variable {P : A → B → I → K} {Q : D → C → J → K}

/-- Products of two nonzero-detecting probe families detect nonzero tensors on the product. -/
theorem ProbesDetectNonzero.product
    (first : ProbesDetectNonzero P) (second : ProbesDetectNonzero Q) :
    ProbesDetectNonzero (fun p : A × D => productProbe (P p.1) (Q p.2)) := by
  intro U live
  obtain ⟨⟨i,j⟩,entry⟩ : ∃ p, U p ≠ 0 := by
    contrapose! live
    exact funext live
  have column : (fun i => U (i,j)) ≠ 0 := fun h => entry (congrFun h i)
  obtain ⟨a,read⟩ := first _ column
  obtain ⟨b,nonzero⟩ : ∃ b, weightedProbe (P a) (fun i => U (i,j)) b ≠ 0 := by
    contrapose! read
    exact funext read
  have row : (fun j => weightedProbe (P a) (fun i => U (i,j)) b) ≠ 0 :=
    fun h => nonzero (congrFun h j)
  obtain ⟨d,detected⟩ := second _ row
  refine ⟨(a,d),fun h => detected ?_⟩
  funext c
  exact (weightedProbe_product (P a) (Q d) U b c).symm.trans (congrFun h (b,c))

/-- Separating tests on two factors combine even for an independent
pair without any independent pair of common column slices. -/
theorem ProbesSeparatePairs.product [Fintype B]
    (first : ProbesSeparatePairs P) (second : ProbesSeparatePairs Q)
    (liveFirst : ProbesDetectNonzero P) (liveSecond : ProbesDetectNonzero Q) :
    ProbesSeparatePairs (fun p : A × D => productProbe (P p.1) (Q p.2)) := by
  intro U V independent
  obtain ⟨a,firstRead⟩ := first.exists_independent_probeRows liveFirst
    (fun i j => U (i,j)) (fun i j => V (i,j)) independent
  let F (w : I × J → K) (j : J) (b : B) :=
    weightedProbe (P a) (fun i => w (i,j)) b
  have swapped : LinearIndependent K ![(fun p : J × B => F U p.1 p.2),(fun p => F V p.1 p.2)] := by
    rw [function_pair_independent_iff_nonzero_minor] at firstRead ⊢
    obtain ⟨x,y,minor⟩ := firstRead
    exact ⟨x.swap,y.swap,minor⟩
  obtain ⟨d,secondRead⟩ := second.exists_independent_probeRows liveSecond (F U) (F V) swapped
  rw [function_pair_independent_iff_nonzero_minor] at secondRead
  obtain ⟨x,y,minor⟩ := secondRead
  have exactRead (w : I × J → K) (p : C × B) :
      weightedProbe (productProbe (P a) (Q d)) w p.swap = probeRows (Q d) (F w) p :=
    weightedProbe_product (P a) (Q d) w p.2 p.1
  refine ⟨(a,d),(function_pair_independent_iff_nonzero_minor _ _).mpr ⟨x.swap,y.swap,?_⟩⟩
  simpa only [exactRead] using minor

end SymPlGH
