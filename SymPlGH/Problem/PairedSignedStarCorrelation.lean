module

public import SymPlGH.Problem.PairedSignedStarValue
public import SymPlGH.Problem.Masked.MaskedClassDoubleStarRead

/-!
# The charged balanced correlation on four original ports

The two centres share a masked column. They retain distinct
charged terminal columns on the two sides of the boundary.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.PairedSignedStars

open Matrix
open scoped Classical BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

private theorem embed_positiveStarSum (embed : P.field.K →+* ℂ)
    (torsion : ∀ x y, embed (P.block x y) ^ R.leftOrder = 1) (i k j a : Fin q) :
    (∑ x, embed (positiveStarWeight P.block R.leftOrder i k j a x)) =
      (q : ℂ) * balancedCorrelation (Matrix.of fun x y => embed (P.block x y)) i k j a := by
  have raw := (MaskedClassDoubleStar.embed_rowSums embed torsion i j k a).1
  simpa only [positiveStarWeight,MaskedClassDoubleStar.firstStar,mul_assoc] using raw

private theorem embed_negativeStarSum (embed : P.field.K →+* ℂ)
    (torsion : ∀ x y, embed (P.block x y) ^ R.leftOrder = 1) (i k j b : Fin q) :
    (∑ y, embed (negativeStarWeight P.block R.leftOrder i k j b y)) =
      (q : ℂ) * star (balancedCorrelation (Matrix.of fun x y => embed (P.block x y)) i k j b) := by
  rw [← (MaskedClassDoubleStar.embed_rowSums embed torsion i j k b).2]
  refine Finset.sum_congr rfl (fun y _ => congrArg embed ?_)
  unfold negativeStarWeight MaskedClassDoubleStar.secondStar
  ring

/-- Typed boundary order is `i, b, j, a`. The two unnormalized
row sums contribute precisely `q^2` to the kernel. -/
theorem taggedGadget_tensor_eq_scaledCorrelation
    (embed : P.field.K →+* ℂ) (torsion : ∀ x y, embed (P.block x y) ^ R.leftOrder = 1)
    (divides : R.rightOrder ∣ R.leftOrder)
    (marks : List (Fin P.rightFields.length × Fin R.leftOrder))
    (lifts : ∀ mark ∈ marks, mark.2.val ≡ R.right_grade mark.1 [MOD R.rightOrder])
    (grade : (marks.map fun mark => mark.2.val).sum ≡ 0 [MOD R.leftOrder])
    (S : Finset (Fin q))
    (mask : ∀ k, embed ((marks.map fun mark => P.rightFields.get mark.1 k).prod) =
      if k ∈ S then 1 else 0)
    (i j a b : Fin q) :
    let H := Matrix.of fun x y => embed (P.block x y)
    let G := (taggedGadget R R.leftOrder R.leftPositive marks lifts grade).toLocal (dvd_refl _) divides
    embed (G.tensor ![.inr i,.inr b,.inr j,.inr a]) =
      (q : ℂ)^2 * maskedCorrelation H S a b i j := by
  dsimp only
  rw [taggedGadget_tensor]
  simp only [map_sum,map_mul,mask,embed_positiveStarSum embed torsion,embed_negativeStarSum embed torsion,
    maskedCorrelation,Matrix.of_apply]
  let H := Matrix.of fun x y => embed (P.block x y)
  let f (k : Fin q) := balancedCorrelation H i k j a * star (balancedCorrelation H i k j b)
  have point (k : Fin q) :
      (if k ∈ S then 1 else 0) * ((q : ℂ) * balancedCorrelation H i k j a) *
        ((q : ℂ) * star (balancedCorrelation H i k j b)) =
      (q : ℂ)^2 * ((if k ∈ S then 1 else 0) * f k) := by
    dsimp only [f]
    ring
  change (∑ k, _ * ((q : ℂ) * balancedCorrelation H i k j a) *
    ((q : ℂ) * star (balancedCorrelation H i k j b))) = (q : ℂ)^2 * ∑ k : S, f k.val
  simp only [point,← Finset.mul_sum]
  apply congrArg ((q : ℂ)^2 * ·)
  rw [show (∑ k : S, f k.val) = ∑ k ∈ S, f k from Finset.sum_attach S f]
  simp

end SymPlGH.TwoSorted.PairedSignedStars
