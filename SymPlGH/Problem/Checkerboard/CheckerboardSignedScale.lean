module

public import SymPlGH.Problem.BlackFace.BlackFaceSquareGaugeScalar

/-!
# Recover the fixed-field value with a scale per signed edge
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} (source : FieldedInput P)
  (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap source.graph))).1 = true)

local notation "K" => P.field.K
local notation "Neg" => PublicNegativeEdge source.graph success
local notation "Edge" => Fin source.graph.val.edges.length
local notation "Assignment" => PublicBlockAssignment source.graph l r
local notation "negative" => computedPublicNegativeEdge source.graph success

private theorem scaled_signed_square_product (siteL : Fin l → P.field.K) (siteR : Fin r → P.field.K)
    (squareScale : P.field.K) (sigma : PublicBlockAssignment source.graph l r) :
    (∏ e : Neg, checkerboardNegativeEdgeValue source (negative)
        (fun a b => squareScale * (P.block a b ^ 2 * (siteL a * siteR b))) sigma e) =
      squareScale ^ Fintype.card Neg * ∏ e : Neg, checkerboardNegativeEdgeValue source (negative)
          (fun a b => P.block a b ^ 2 * (siteL a * siteR b)) sigma e := by
  simp only [checkerboardNegativeEdgeValue, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

private theorem scaled_signed_overlap_product (dualScale : P.field.K) (sigma : PublicBlockAssignment source.graph l r) :
    (∏ e : Edge, checkerboardEdgeOverlap source success P.block (fun a b => dualScale * (P.block a b)⁻¹) sigma e) =
      dualScale ^ Fintype.card Neg * ∏ e : Edge, checkerboardEdgeOverlap source success P.block
          (fun a b => (P.block a b)⁻¹) sigma e := by
  let multiplier (e : Edge) := if (negative) e then dualScale else 1
  have count : (∏ e : Edge, multiplier e) = dualScale ^ Fintype.card Neg := by
    change (∏ e : Edge, if (negative) e = true then dualScale else 1) = _
    rw [← Finset.prod_filter (s := Finset.univ) (fun e : Edge => (negative) e = true) (fun _ => dualScale)]
    rw [Finset.prod_const]
    congr 1
    exact (Fintype.card_subtype (fun e : Edge => (negative) e = true)).symm
  rw [← count,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  unfold checkerboardEdgeOverlap multiplier
  cases (negative) e <;> simp

/-- The square width factors and the dual host normalizations
occur only at negative edges. After removing their common product
the sum is the original marked graph value. -/
theorem checkerboardScaledSignedSum_eq_fieldedValue
    (siteL : Fin l → P.field.K) (siteR : Fin r → P.field.K) (squareScale dualScale : P.field.K)
    (seed : PublicBlackDart source.graph) (zeroFree : ∀ a b, P.block a b ≠ 0)
    (LeftLive : ∀ a, siteL a ≠ 0) (RightLive : ∀ b, siteR b ≠ 0) :
    (∑ sigma : Assignment, (∏ v, checkerboardPublicMoment source (fun a => (siteL a)⁻¹)
        (fun b => (siteR b)⁻¹) sigma v) *
      (∏ e : Neg, checkerboardNegativeEdgeValue source (negative)
          (fun a b => squareScale * (P.block a b ^ 2 * (siteL a * siteR b))) sigma e) *
      ∏ e : Edge, checkerboardEdgeOverlap source success P.block (fun a b => dualScale * (P.block a b)⁻¹) sigma e) =
      (squareScale * dualScale) ^ Fintype.card Neg * fieldedValue P source := by
  let basis : Domain (l*l) ≃ Fin l × Fin l := finProdFinEquiv.symm
  have kernel (a : Fin l) (b : Fin r) :
      (siteL a)⁻¹ * (siteR b)⁻¹ * (P.block a b ^ 2 * (siteL a * siteR b)) = P.block a b ^ 2 := by
    field_simp [LeftLive a,RightLive b]
  have correct := checkerboardPlacedClosedScalar_normalize (d := l*l) source success
    (fun a => (siteL a)⁻¹) (fun b => (siteR b)⁻¹) (fun a b => P.block a b ^ 2 * (siteL a * siteR b)) P.block
        (fun a b => (P.block a b)⁻¹) 1
    (fun _ _ => one_mul _) (fun a b => by rw [one_mul,inv_mul_cancel₀ (zeroFree a b)]) kernel seed basis
  rw [one_pow,one_mul,checkerboardPlacedClosedScalar_eq_edgeOverlaps] at correct
  rw [← correct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro sigma _
  rw [scaled_signed_square_product source success siteL siteR squareScale sigma,
    scaled_signed_overlap_product source success dualScale sigma,mul_pow]
  ac_rfl

end SymPlGH.Record
