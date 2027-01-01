module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWDiagonalFinisherFigure

/-!
# Lemma 38's zero-product and negative-one chains

The source Figure 4.2 first creates a new actual symmetric generator
when `ab=0` or `ab=-1`, and then applies the regular six-generator
path. Every diagonal below remains a literal named left resource of
the original palette; no derived diagonal is silently admitted.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable (P : Presentation 2)

/-- The three fixed diagonal labels used by Figure 4.2(c) for one
particular ordered generator `[a,1,b]`. -/
structure GuoWilliamsRegularDiagonalResources (a b : P.K) where
  theta : caiFuBinaryCoreSignature
    (fun p : Fin 2 → Fin 2 =>
      guoWilliamsDiagonal
        ((a * b + 1) / (1 - a * b))
        (-(a ^ 2 * ((a * b + 1) / (1 - a * b))))
        (p 0) (p 1)) ∈ P.palette.left
  gamma : caiFuBinaryCoreSignature
    (fun p : Fin 2 → Fin 2 =>
      guoWilliamsDiagonal (-(a⁻¹ ^ 2))
        ((b * (1 + a * b))⁻¹) (p 0) (p 1)) ∈ P.palette.left
  rho : caiFuBinaryCoreSignature
    (fun p : Fin 2 → Fin 2 =>
      guoWilliamsDiagonal (-(b / (a * b - 1)))
        (a / (a * b - 1)) (p 0) (p 1)) ∈ P.palette.left

/-- A derived actual symmetric binary may serve as Figure 4.2(c)'s
generator without adding it as a palette label. -/
theorem guoWilliamsRegular_cover_of_actualGenerator
    (a b : P.K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hone : a * b ≠ 1) (hneg : a * b ≠ -1)
    (hgenerator :
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsGenerator a b (p 0) (p 1)) ∈
        actualBoundaryValues P.palette 2 (fun _ => false))
    (resources : GuoWilliamsRegularDiagonalResources P a b) :
    (fun p : Fin 2 → Fin 2 =>
      guoWilliamsGenerator 0 1 (p 0) (p 1)) ∈
      actualBoundaryValues P.palette 2 (fun _ => false) := by
  haveI : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  have h := guoWilliamsFinisherThree_actualBoundary_of_actual P a b
    ((a * b + 1) / (1 - a * b))
    (-(a ^ 2 * ((a * b + 1) / (1 - a * b))))
    (-(a⁻¹ ^ 2)) ((b * (1 + a * b))⁻¹)
    (-(b / (a * b - 1))) (a / (a * b - 1))
    hgenerator resources.theta resources.gamma resources.rho
  rw [guoWilliamsFinisherThree_vertexCover a b ha hb hone hneg] at h
  exact h

/-- The `a=0`, `b≠0` branch first realizes `[b⁻¹,1,2b]` via
Figure 4.2(a), then uses its own three named regular recognizers. -/
theorem guoWilliamsFinisherZeroLeft_cover_actualBoundary
    (b : P.K) (hb : b ≠ 0)
    (hgenerator : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsGenerator 0 b (p 0) (p 1)) ∈ P.palette.right)
    (hfirst : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsDiagonal b b⁻¹ (p 0) (p 1)) ∈ P.palette.left)
    (regular : GuoWilliamsRegularDiagonalResources P b⁻¹ (2 * b)) :
    (fun p : Fin 2 → Fin 2 =>
      guoWilliamsGenerator 0 1 (p 0) (p 1)) ∈
      actualBoundaryValues P.palette 2 (fun _ => false) := by
  haveI : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  have hmid := guoWilliamsFinisherOne_actualBoundary P 0 b b b⁻¹
    hgenerator hfirst
  rw [guoWilliamsFinisherOne_zero_left b hb] at hmid
  have hc : b⁻¹ ≠ 0 := inv_ne_zero hb
  have hd : 2 * b ≠ 0 := mul_ne_zero (by norm_num) hb
  have hproduct : b⁻¹ * (2 * b) = (2 : P.K) := by
    field_simp [hb]
  have hone : b⁻¹ * (2 * b) ≠ (1 : P.K) := by
    rw [hproduct]
    norm_num
  have hneg : b⁻¹ * (2 * b) ≠ (-1 : P.K) := by
    rw [hproduct]
    norm_num
  exact guoWilliamsRegular_cover_of_actualGenerator P
    b⁻¹ (2 * b) hc hd hone hneg hmid regular

/-- The symmetric `b=0`, `a≠0` branch first realizes
`[2a,1,a⁻¹]`, then applies Figure 4.2(c). -/
theorem guoWilliamsFinisherZeroRight_cover_actualBoundary
    (a : P.K) (ha : a ≠ 0)
    (hgenerator : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsGenerator a 0 (p 0) (p 1)) ∈ P.palette.right)
    (hfirst : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsDiagonal a⁻¹ a (p 0) (p 1)) ∈ P.palette.left)
    (regular : GuoWilliamsRegularDiagonalResources P (2 * a) a⁻¹) :
    (fun p : Fin 2 → Fin 2 =>
      guoWilliamsGenerator 0 1 (p 0) (p 1)) ∈
      actualBoundaryValues P.palette 2 (fun _ => false) := by
  haveI : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  have hmid := guoWilliamsFinisherOne_actualBoundary P a 0 a⁻¹ a
    hgenerator hfirst
  rw [guoWilliamsFinisherOne_zero_right a ha] at hmid
  have hc : 2 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  have hd : a⁻¹ ≠ 0 := inv_ne_zero ha
  have hproduct : (2 * a) * a⁻¹ = (2 : P.K) := by
    field_simp [ha]
  have hone : (2 * a) * a⁻¹ ≠ (1 : P.K) := by
    rw [hproduct]
    norm_num
  have hneg : (2 * a) * a⁻¹ ≠ (-1 : P.K) := by
    rw [hproduct]
    norm_num
  exact guoWilliamsRegular_cover_of_actualGenerator P
    (2 * a) a⁻¹ hc hd hone hneg hmid regular

/-- For `ab=-1`, Figure 4.2(b) yields `[0,1,c]` with
`c=5/(2a)`. Figure 4.2(a) then yields `[c⁻¹,1,2c]`, whose product
is two, so the regular path applies. Only the printed finite list of
left recognizers is assumed. -/
theorem guoWilliamsFinisherNegativeOne_cover_actualBoundary
    (a b c : P.K) (hab : a * b = -1)
    (hc : c = 5 / (2 * a))
    (hgenerator : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsGenerator a b (p 0) (p 1)) ∈ P.palette.right)
    (htheta : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsDiagonal ((6 * a)⁻¹) (-(a / 24))
          (p 0) (p 1)) ∈ P.palette.left)
    (hgamma : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsDiagonal (-(3 / a)) a
          (p 0) (p 1)) ∈ P.palette.left)
    (hfirst : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsDiagonal c c⁻¹ (p 0) (p 1)) ∈ P.palette.left)
    (regular : GuoWilliamsRegularDiagonalResources P c⁻¹ (2 * c)) :
    (fun p : Fin 2 → Fin 2 =>
      guoWilliamsGenerator 0 1 (p 0) (p 1)) ∈
      actualBoundaryValues P.palette 2 (fun _ => false) := by
  haveI : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  have ha : a ≠ 0 := by
    intro hzero
    simp [hzero] at hab
  have hcNonzero : c ≠ 0 := by
    rw [hc]
    exact div_ne_zero (by norm_num)
      (mul_ne_zero (by norm_num) ha)
  have hsecond := guoWilliamsFinisherTwo_actualBoundary P a b
    ((6 * a)⁻¹) (-(a / 24)) (-(3 / a)) a
    hgenerator htheta hgamma
  rw [guoWilliamsFinisherTwo_product_neg_one a b hab, ← hc] at hsecond
  have hfirstActual := guoWilliamsFinisherOne_actualBoundary_of_actual
    P 0 c c c⁻¹ hsecond hfirst
  rw [guoWilliamsFinisherOne_zero_left c hcNonzero] at hfirstActual
  have hd : c⁻¹ ≠ 0 := inv_ne_zero hcNonzero
  have he : 2 * c ≠ 0 := mul_ne_zero (by norm_num) hcNonzero
  have hproduct : c⁻¹ * (2 * c) = (2 : P.K) := by
    field_simp [hcNonzero]
  have hone : c⁻¹ * (2 * c) ≠ (1 : P.K) := by
    rw [hproduct]
    norm_num
  have hneg : c⁻¹ * (2 * c) ≠ (-1 : P.K) := by
    rw [hproduct]
    norm_num
  exact guoWilliamsRegular_cover_of_actualGenerator P
    c⁻¹ (2 * c) hd he hone hneg hfirstActual regular

end SymPlGH.Bridge
