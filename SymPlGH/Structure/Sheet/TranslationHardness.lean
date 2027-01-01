module

public import SymPlGH.Structure.Sheet.DegreeFactor
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicForwardAll
public import SymPlGH.Problem.Bipartite.BipartitePublicReverseAll
public import SymPlGH.Problem.CommonMomentProfileProgram
public import SymPlGH.Problem.CoefficientFieldBranches
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer

/-!
# Hardness passes from the zero sheet to a translated sheet

Corollary 4.6 and Theorem 25.5, sorted mode. In an exact field `L`
containing the data of a presentation, the value of the block of `B` on
the rows of word `0` and the columns of word `b` is the value of the zero
sheet times `κ̂^{|E|} ∏_{w right} (-1)^{b · b_R(deg w)}` with
`κ̂ = ∏_{j : b_j} κ_j` (`sortedSum_translate`, from the right moment law).
The factor is a product of one local scalar over the left degrees and one
over the right degrees, both polynomial-time computable from the unary
degree (the characters `b_R` are periodic), and it is nonzero. One query of
the translated block with exact multiplication by the inverse factor gives
the zero sheet in `L`; the field `L` is removed by the field-embedding
transfers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical BigOperators

variable {l r : ℕ} {A : Fin l → Fin r → ℂ}

/-- A sum over an enumeration of the colours of one word is a moment. -/
theorem sum_enumeration_eq_exactMoment {K C E : Type} [Field K] [Fintype E] [DecidableEq C]
    {n m : ℕ} (core : Fin n → C) (word : Fin n → E → Bool) (θ : Fin n → K) (u : E → Bool)
    (cols : Fin m ≃ {y // word y = u}) (c : C) (d : ℕ) :
    (∑ j ∈ Finset.univ.filter (fun j => core (cols j).val = c), θ (cols j).val ^ d) =
      exactMoment core word θ c u d := by
  unfold exactMoment
  rw [Finset.sum_filter, Fintype.sum_equiv cols _
    (fun y : {y // word y = u} => if core y.val = c then θ y.val ^ d else 0) (fun j => rfl),
    ← Finset.sum_subtype (Finset.univ.filter fun y => word y = u) (by simp)
      (fun y => if core y = c then θ y ^ d else 0), Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h1 : core y = c <;> by_cases h2 : word y = u <;> simp [h1, h2]

/-- The sign character squares to one. -/
theorem exactSign_mul_self {K E : Type} [Field K] [Fintype E] (b s : E → Bool) :
    (exactSign b s : K) * exactSign b s = 1 := by
  unfold exactSign
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => by split_ifs <;> norm_num

set_option backward.isDefEq.respectTransparency false in
/-- **(for Theorem 25.5), the translation formula, sorted mode.** For a presentation
of the complex table of `B`, hardness of the block on the rows of word `0`
and the columns of word `0` gives hardness of the block on the rows of
word `0` and the columns of word `b`. -/
theorem isTuringHard_translatedBlock (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (G : GridPresentation A) (readA : ∀ x y, A x y = F.complexEmbedding (B x y)) (x0 : Fin l)
    (b : G.Axis → Bool) {m n0 nb : ℕ} (rows : Fin m ≃ {x // G.leftWord x = fun _ => false})
    (cols0 : Fin n0 ≃ {y // G.rightWord y = fun _ => false})
    (colsb : Fin nb ≃ {y // G.rightWord y = b})
    (hard : IsTuringHard
      (unmarkedPresentation F fun i j => B (rows i).val (cols0 j).val).symmetricBlockPresentation) :
    IsTuringHard
      (unmarkedPresentation F fun i j => B (rows i).val (colsb j).val).symmetricBlockPresentation := by
  obtain ⟨E⟩ := G.exists_exact F B readA x0
  obtain ⟨N, Npos, -, right, -, rp, -, rl⟩ := E.exists_periodic_laws
  let ι := E.ι
  let κ : E.L.K := ∏ j, if b j then E.axis j else 1
  have axisne (j : G.Axis) : E.axis j ≠ 0 := by
    intro h
    apply G.axis_ne_zero j
    rw [← E.axis_read j, h, map_zero]
  have κne : κ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => by
    split_ifs
    · exact axisne j
    · exact one_ne_zero
  let ε (d : ℕ) : E.L.K := exactSign (right d) b
  let eq := Fintype.equivFin G.Core
  let core' (a c : Fin (Fintype.card G.Core)) : E.L.K := E.core (eq.symm a) (eq.symm c)
  let P00 := unmarkedPresentation E.L fun i j => ι (B (rows i).val (cols0 j).val)
  let P0b := unmarkedPresentation E.L fun i j => ι (B (rows i).val (colsb j).val)
  have entry0b : (fun i j => ι (B (rows i).val (colsb j).val)) = fun i j =>
      E.scale * κ * E.leftPhase (rows i).val * E.rightPhase (colsb j).val *
        core' (eq (G.leftCore (rows i).val)) (eq (G.rightCore (colsb j).val)) := by
    funext i j
    rw [E.entry B readA, (rows i).property, (colsb j).property]
    simp only [core', Equiv.symm_apply_apply, κ]
    have word : (∏ k, if false = b k then (1 : E.L.K) else E.axis k) =
        ∏ k, if b k then E.axis k else 1 :=
      Finset.prod_congr rfl fun k _ => by cases b k <;> simp
    rw [word]
    ring
  have entry00 : (fun i j => ι (B (rows i).val (cols0 j).val)) = fun i j =>
      E.scale * E.leftPhase (rows i).val * E.rightPhase (cols0 j).val *
        core' (eq (G.leftCore (rows i).val)) (eq (G.rightCore (cols0 j).val)) := by
    funext i j
    rw [E.entry B readA, (rows i).property, (cols0 j).property]
    simp only [core', Equiv.symm_apply_apply, ↓reduceIte, Finset.prod_const_one, mul_one]
  have identity (input : PlaneInput) : (show E.L.K from bareValue P0b input) =
      leftDegreeProduct (fun d => κ ^ d) input * rightDegreeProduct ε input *
        (show E.L.K from bareValue P00 input) := by
    change Grid.sortedSum input (fun i j => ι (B (rows i).val (colsb j).val)) = _ *
      Grid.sortedSum input (fun i j => ι (B (rows i).val (cols0 j).val))
    rw [entry0b, entry00]
    refine sortedSum_translate input (fun i => eq (G.leftCore (rows i).val))
      (fun j => eq (G.rightCore (cols0 j).val)) (fun j => eq (G.rightCore (colsb j).val))
      (fun i => E.leftPhase (rows i).val) (fun j => E.rightPhase (cols0 j).val)
      (fun j => E.rightPhase (colsb j).val) E.scale κ core' ε fun a d => ?_
    have label (y : Fin r) : eq (G.rightCore y) = a ↔ G.rightCore y = eq.symm a :=
      ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
    simp only [label]
    rw [sum_enumeration_eq_exactMoment G.rightCore G.rightWord E.rightPhase b colsb,
      sum_enumeration_eq_exactMoment G.rightCore G.rightWord E.rightPhase _ cols0, rl d, mul_comm]
  have hvalue (input : PlaneInput) : (show E.L.K from bareValue P00 input) =
      leftDegreeProduct (fun d => κ⁻¹ ^ d) input * rightDegreeProduct ε input *
        (show E.L.K from bareValue P0b input) := by
    rw [identity]
    have left : leftDegreeProduct (fun d => κ⁻¹ ^ d) input *
        leftDegreeProduct (fun d => κ ^ d) input = 1 := by
      unfold leftDegreeProduct
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun v _ => by
        show κ⁻¹ ^ _ * κ ^ _ = 1
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ κne)]
    have rightSq : rightDegreeProduct ε input * rightDegreeProduct ε input = 1 := by
      unfold rightDegreeProduct
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun w _ => exactSign_mul_self _ _
    linear_combination (-((show E.L.K from bareValue P00 input) * rightDegreeProduct ε input *
      rightDegreeProduct ε input)) * left - (show E.L.K from bareValue P00 input) * rightSq
  have hs : FP BitEncoding.unaryNat (numberFieldEncoding E.L.planarHomBasis) (fun d => κ⁻¹ ^ d) :=
    (residueProfileScalar_polytime E.L.planarHomBasis 1 Nat.one_pos (fun _ : Fin 1 => κ⁻¹)
      (fun _ _ => 1)).congr fun d => by
        simp [residueProfileScalar, PlanarHom.RankOneEvaluationMachine.factor]
  have hu : FP BitEncoding.unaryNat (numberFieldEncoding E.L.planarHomBasis) ε :=
    (residueProfileScalar_polytime E.L.planarHomBasis N Npos (fun _ : Fin 1 => (1 : E.L.K))
      (fun r _ => exactSign (right r.val) b)).congr fun d => by
        simp only [residueProfileScalar, PlanarHom.RankOneEvaluationMachine.factor,
          Finset.univ_unique, Finset.sum_singleton, one_pow, mul_one, ε]
        rw [← rp d]
  let query := twoShoreDegreeFactorFiniteQuery E.L _ _ hs hu (bareValue P00) (bareValue P0b) hvalue
  let pub : PublicFiniteQuery P00.symmetricBlockPresentation P0b.symmetricBlockPresentation :=
    ((publicBlockForwardFiniteQuery P0b).comp (query.comp (publicBlockReverseFiniteQuery P00))).recodeValues
      (ghPublicAnswerReader E.L) (ghFieldAnswerToPublic E.L)
      (ghPublicAnswerReader_run E.L) (ghFieldAnswerToPublic_run E.L)
  have hardL := Presentation.mapField_isTuringHard _ E.L ι hard
  rw [symmetricBlockPresentation_mapField] at hardL
  have hardL' := isTuringHard_of_publicFiniteQuery _ _ pub hardL
  apply Presentation.isTuringHard_of_mapField _ E.L ι
  rw [symmetricBlockPresentation_mapField]
  exact hardL'

end SymPlGH.Structure
