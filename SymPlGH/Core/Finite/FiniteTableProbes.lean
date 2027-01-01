module

public import SymPlGH.Core.Finite.FiniteTableContraction

/-!
# Product tests on finite tables

A family that distinguishes every independent pair and detects
every nonzero vector on one factor can preserve independence after
testing that factor in a product.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped BigOperators

variable {K I J B A : Type*} [Field K] [Fintype I]

/-- Apply the rows of a test matrix to a function. -/
def weightedProbe (weight : B → I → K) (u : I → K) : B → K :=
  fun b => ∑ i, weight b i * u i

/-- A separating family preserves independence for any given pair. -/
def ProbesSeparatePairs (weight : A → B → I → K) : Prop :=
  ∀ (u v : I → K), LinearIndependent K ![u,v] →
    ∃ probe, LinearIndependent K ![weightedProbe (weight probe) u,weightedProbe (weight probe) v]

/-- A detecting family maps each nonzero function to a nonzero test result. -/
def ProbesDetectNonzero (weight : A → B → I → K) : Prop :=
  ∀ (u : I → K), u ≠ 0 → ∃ probe, weightedProbe (weight probe) u ≠ 0

/-- Test the first coordinate of a table, preserving the second. -/
def probeRows (weight : B → I → K) (U : I → J → K) : B × J → K :=
  fun p => weightedProbe weight (fun i => U i p.2) p.1

private theorem probeRows_contractColumns [Fintype J] (weight : B → I → K)
    (U : I → J → K) (w : J → K) (b : B) :
    (∑ j, w j * probeRows weight U (b,j)) =
      weightedProbe weight (contractColumns U w) b := by
  simp only [probeRows,weightedProbe,contractColumns,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm ..

/-- Testing one factor can preserve independence of a pair of
tables even when no common contraction on the other factor does. -/
theorem ProbesSeparatePairs.exists_independent_probeRows [Fintype J]
    {weight : A → B → I → K} (separates : ProbesSeparatePairs weight)
    (detects : ProbesDetectNonzero weight)
    (U V : I → J → K)
    (independent : LinearIndependent K ![(fun p : I × J => U p.1 p.2),
      (fun p : I × J => V p.1 p.2)]) :
    ∃ probe, LinearIndependent K ![probeRows (weight probe) U,probeRows (weight probe) V] := by
  by_cases possible : ∃ w : J → K, LinearIndependent K ![contractColumns U w,contractColumns V w]
  · obtain ⟨w,h⟩ := possible
    obtain ⟨probe,independentRead⟩ := separates _ _ h
    refine ⟨probe,LinearIndependent.pair_iff.mpr fun a b relation => ?_⟩
    apply (LinearIndependent.pair_iff.mp independentRead) a b
    funext t
    change a * weightedProbe (weight probe) (contractColumns U w) t +
      b * weightedProbe (weight probe) (contractColumns V w) t = 0
    rw [← probeRows_contractColumns,← probeRows_contractColumns,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    have equation : a * probeRows (weight probe) U (t,j) + b * probeRows (weight probe) V (t,j) = 0 :=
      congrFun relation (t,j)
    linear_combination w j * equation
  · push Not at possible
    obtain ⟨factor,u,v,live,coefficientIndep,Uread,Vread⟩ :=
      common_column_factor_of_dependent_contractions U V independent possible
    obtain ⟨probe,result⟩ := detects factor live
    obtain ⟨b,anchor⟩ : ∃ b, weightedProbe (weight probe) factor b ≠ 0 := by
      contrapose! result
      exact funext result
    obtain ⟨j,k,minor⟩ := (function_pair_independent_iff_nonzero_minor u v).mp coefficientIndep
    have read (T : I → J → K) (coeff : J → K) (fact : ∀ i j, T i j = factor i * coeff j) (j : J) :
        probeRows (weight probe) T (b,j) = weightedProbe (weight probe) factor b * coeff j := by
      simp only [probeRows,weightedProbe,fact,Finset.sum_mul,mul_assoc]
    refine ⟨probe,(function_pair_independent_iff_nonzero_minor _ _).mpr ⟨(b,j),(b,k),?_⟩⟩
    rw [read U u Uread j,read U u Uread k,read V v Vread j,read V v Vread k]
    intro equal
    apply minor
    apply mul_left_cancel₀ (mul_ne_zero anchor anchor)
    linear_combination equal

end SymPlGH
