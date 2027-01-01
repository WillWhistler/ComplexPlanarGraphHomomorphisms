module

public import SymPlGH.Problem.Masked.MaskedClassDoubleStar
public import SymPlGH.Problem.Balanced.BalancedClassCensus
public import SymPlGH.Problem.CycleKernelAlgebra

/-!
# Read the class projector on an actual neutral boundary

The two literal stars each carry the unnormalized row sum.
Their product introduces two factors of the order of the block.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MaskedClassDoubleStar

open Matrix
open scoped Classical BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- The two opposite signed stars read a balanced correlation and
its conjugate, each with the original row-sum factor. -/
theorem embed_rowSums (embed : P.field.K →+* ℂ)
    (torsion : ∀ x y, embed (P.block x y) ^ R.leftOrder = 1) (i j s t : Fin q) :
    let H := Matrix.of fun a b => embed (P.block a b)
    (∑ a, embed (firstStar R.leftOrder a i j s t)) = (q : ℂ) * balancedCorrelation H i s j t ∧
    (∑ a, embed (secondStar R.leftOrder a i j s t)) = (q : ℂ) * star (balancedCorrelation H i s j t) := by
  let H := Matrix.of fun a b => embed (P.block a b)
  have live : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  have phase (x y : Fin q) := SymPlGH.GHStatement.finiteOrderPhase_conjugate_eq_power
    (H x y) R.leftOrder R.leftPositive (torsion x y)
  have first (a : Fin q) :
      embed (firstStar R.leftOrder a i j s t) = H a i * H a s * star (H a j) * star (H a t) := by
    simp only [firstStar,map_mul,map_pow]
    change H a i * H a s * (H a j ^ (R.leftOrder - 1) * H a t ^ (R.leftOrder - 1)) = _
    rw [← phase a j,← phase a t]
    ring
  have second (a : Fin q) :
      embed (secondStar R.leftOrder a i j s t) = star (embed (firstStar R.leftOrder a i j s t)) := by
    rw [first,star_mul,star_mul,star_mul,star_star,star_star]
    simp only [secondStar,map_mul,map_pow]
    change H a j * H a t * (H a i ^ (R.leftOrder - 1) * H a s ^ (R.leftOrder - 1)) = _
    rw [← phase a i,← phase a s]
    ring
  have sum_first : (∑ a, embed (firstStar R.leftOrder a i j s t)) =
      (q : ℂ) * balancedCorrelation H i s j t := by
    simp only [first,balancedCorrelation,Fintype.card_fin,← mul_assoc,mul_inv_cancel₀ live,one_mul]
  refine ⟨sum_first,?_⟩
  simp only [second,← star_sum,sum_first,star_mul,star_natCast]
  exact mul_comm _ _

/-- The unnormalized tensor equals `q^2` times the class Gram. -/
theorem tensor_eq_scaledClassCorrelation (embed : P.field.K →+* ℂ)
    (torsion : ∀ x y, embed (P.block x y) ^ R.leftOrder = 1)
    (mask : Fin P.rightFields.length) (common : R.rightOrder = R.leftOrder)
    (neutralMask : R.right_grade mask = 0)
    (S : Finset (Fin q)) (maskRead : ∀ j, embed (P.rightFields.get mask j) = if j ∈ S then 1 else 0)
    (i j : Fin q) :
    let H := Matrix.of fun a b => embed (P.block a b)
    embed ((gadget R mask common neutralMask).tensor (fun v => .inr ((![i,j] : Fin 2 → Fin q) v))) =
      (q : ℂ)^2 * balancedClassCorrelation H S i j := by
  let H := Matrix.of fun a b => embed (P.block a b)
  rw [tensor_eq_twoStars]
  simp only [map_sum,map_mul,maskRead,balancedClassCorrelation,Matrix.of_apply]
  let mass (s t : Fin q) := (q : ℂ)^2 *
    (balancedCorrelation H i s j t * star (balancedCorrelation H i s j t))
  let m (s : Fin q) : ℂ := if s ∈ S then 1 else 0
  let term (s t : Fin q) := m s * m t *
    (∑ a, embed (firstStar R.leftOrder a i j s t)) *
    (∑ b, embed (secondStar R.leftOrder b i j s t))
  have restrict (f : Fin q → ℂ) :
      (∑ x ∈ S, f x) = ∑ x, if x ∈ S then f x else 0 := by
    conv_lhs => rw [← Finset.univ_inter S,← Finset.filter_mem_eq_inter,Finset.sum_filter]
  calc
    (∑ s, ∑ t, term s t) = ∑ s ∈ S, ∑ t ∈ S, mass s t := by
      rw [restrict (fun s => ∑ t ∈ S, mass s t)]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      by_cases active : s ∈ S
      · rw [ite_eq_left active,restrict (mass s)]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        by_cases inside : t ∈ S
        · simp only [term,m,active,inside,ite_true,one_mul,mass,
            (embed_rowSums embed torsion i j s t).1,(embed_rowSums embed torsion i j s t).2]
          ring
        · simp [term,m,inside]
      · simp [term,m,active]
    _ = _ := by
      simp only [mass,← Finset.mul_sum]
      apply congrArg ((q : ℂ)^2 * ·)
      let read (s t : Fin q) := balancedCorrelation H i s j t * star (balancedCorrelation H i s j t)
      calc
        (∑ s ∈ S, ∑ t ∈ S, read s t) = ∑ s : S, ∑ t ∈ S, read s.val t :=
          (Finset.sum_attach S (fun s => ∑ t ∈ S, read s t)).symm
        _ = _ := Finset.sum_congr rfl (fun s _ => (Finset.sum_attach S (read s.val)).symm)

/-- Removing both row-sum factors and the mask normalization
gives the class averaging projector. -/
theorem normalized_tensor_eq_classMean (embed : P.field.K →+* ℂ)
    (torsion : ∀ x y, embed (P.block x y) ^ R.leftOrder = 1)
    (mask : Fin P.rightFields.length) (common : R.rightOrder = R.leftOrder)
    (neutralMask : R.right_grade mask = 0)
    (S : Finset (Fin q)) (live : S.Nonempty)
    (maskRead : ∀ j, embed (P.rightFields.get mask j) = if j ∈ S then 1 else 0)
    (i j : Fin q) :
    ((q : ℂ)^2 * (S.card : ℂ)^2)⁻¹ *
      embed ((gadget R mask common neutralMask).tensor (fun v => .inr ((![i,j] : Fin 2 → Fin q) v))) =
      balancedClassMean (Matrix.of fun a b => embed (P.block a b)) S i j := by
  rw [tensor_eq_scaledClassCorrelation embed torsion mask common neutralMask S maskRead]
  unfold balancedClassMean
  simp only [Matrix.smul_apply,smul_eq_mul]
  have qLive : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  have bLive : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr live).ne'
  field_simp

end SymPlGH.TwoSorted.MaskedClassDoubleStar
