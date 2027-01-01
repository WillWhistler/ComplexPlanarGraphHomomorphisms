module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWDiagonalFinisherPhysicalChain

/-!
# Kowalczyk Figure 4.2 as actual planar fixed-palette gadgets

Each diagonal recognizer below is one named left signature. Their
finite sequence is inserted into an outer-plane path, producing the
exact two-port generator table from Lemma 38. Interpolation of those
recognizers is a separate resource, as in the source proof.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Matrix

variable (P : Presentation 2)

/-- The first Figure 4.2 gadget also accepts a generator already
realized by an earlier actual planar path. -/
theorem guoWilliamsFinisherOne_actualBoundary_of_actual
    (a b x y : P.K)
    (hgenerator :
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsGenerator a b (p 0) (p 1)) ∈
        actualBoundaryValues P.palette 2 (fun _ => false))
    (hdiagonal : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsDiagonal x y (p 0) (p 1)) ∈ P.palette.left) :
    (fun p : Fin 2 → Fin 2 =>
      guoWilliamsFinisherOne a b x y (p 0) (p 1)) ∈
      actualBoundaryValues P.palette 2 (fun _ => false) := by
  obtain ⟨generator, hG⟩ :=
    exists_caiFuBinaryCoreActualBoundary P
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsGenerator a b (p 0) (p 1))
      1 (by simpa only [one_mul] using hgenerator)
  let diagonal : GuoWilliamsNamedDiagonal P := ⟨x, y, hdiagonal⟩
  have h := guoWilliamsMatrixChain_actualBoundary_of_actual P
    generator (guoWilliamsGenerator a b)
    (by intro p; simpa only [one_mul] using hG p)
    (guoWilliamsGenerator_symmetric P a b) [diagonal]
  have heq : guoWilliamsMatrixChain P (guoWilliamsGenerator a b)
      [diagonal] = guoWilliamsFinisherOne a b x y := by
    simp [guoWilliamsMatrixChain, guoWilliamsFinisherOne,
      diagonal, Matrix.mul_assoc]
  simpa only [heq] using h

/-- Four right generators and three named left recognizers realize
the middle Figure 4.2 chain. -/
theorem guoWilliamsFinisherTwo_actualBoundary
    (a b tx ty gx gy : P.K)
    (hgenerator : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsGenerator a b (p 0) (p 1)) ∈ P.palette.right)
    (htheta : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsDiagonal tx ty (p 0) (p 1)) ∈ P.palette.left)
    (hgamma : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsDiagonal gx gy (p 0) (p 1)) ∈ P.palette.left) :
    (fun p : Fin 2 → Fin 2 =>
      guoWilliamsFinisherTwo a b tx ty gx gy (p 0) (p 1)) ∈
      actualBoundaryValues P.palette 2 (fun _ => false) := by
  let theta : GuoWilliamsNamedDiagonal P := ⟨tx, ty, htheta⟩
  let gamma : GuoWilliamsNamedDiagonal P := ⟨gx, gy, hgamma⟩
  have h := guoWilliamsMatrixChain_actualBoundary P a b hgenerator
    [gamma, theta, gamma]
  have heq : guoWilliamsMatrixChain P (guoWilliamsGenerator a b)
      [gamma, theta, gamma] =
      guoWilliamsFinisherTwo a b tx ty gx gy := by
    simp [guoWilliamsMatrixChain, guoWilliamsFinisherTwo,
      gamma, theta, Matrix.mul_assoc]
  simpa only [heq] using h

/-- Six right generators and five named left recognizers realize
the final Figure 4.2 chain, with literal order `ρ,γ,θ,γ,ρ`. -/
theorem guoWilliamsFinisherThree_actualBoundary
    (a b tx ty gx gy px py : P.K)
    (hgenerator : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsGenerator a b (p 0) (p 1)) ∈ P.palette.right)
    (htheta : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsDiagonal tx ty (p 0) (p 1)) ∈ P.palette.left)
    (hgamma : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsDiagonal gx gy (p 0) (p 1)) ∈ P.palette.left)
    (hrho : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsDiagonal px py (p 0) (p 1)) ∈ P.palette.left) :
    (fun p : Fin 2 → Fin 2 =>
      guoWilliamsFinisherThree a b tx ty gx gy px py
        (p 0) (p 1)) ∈
      actualBoundaryValues P.palette 2 (fun _ => false) := by
  let theta : GuoWilliamsNamedDiagonal P := ⟨tx, ty, htheta⟩
  let gamma : GuoWilliamsNamedDiagonal P := ⟨gx, gy, hgamma⟩
  let rho : GuoWilliamsNamedDiagonal P := ⟨px, py, hrho⟩
  have h := guoWilliamsMatrixChain_actualBoundary P a b hgenerator
    [rho, gamma, theta, gamma, rho]
  have heq : guoWilliamsMatrixChain P (guoWilliamsGenerator a b)
      [rho, gamma, theta, gamma, rho] =
      guoWilliamsFinisherThree a b tx ty gx gy px py := by
    simp [guoWilliamsMatrixChain, guoWilliamsFinisherThree,
      rho, gamma, theta, Matrix.mul_assoc]
  simpa only [heq] using h

/-- The same six-generator chain works after an earlier finisher has
produced its symmetric generator as an actual right boundary. -/
theorem guoWilliamsFinisherThree_actualBoundary_of_actual
    (a b tx ty gx gy px py : P.K)
    (hgenerator :
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsGenerator a b (p 0) (p 1)) ∈
        actualBoundaryValues P.palette 2 (fun _ => false))
    (htheta : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsDiagonal tx ty (p 0) (p 1)) ∈ P.palette.left)
    (hgamma : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsDiagonal gx gy (p 0) (p 1)) ∈ P.palette.left)
    (hrho : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsDiagonal px py (p 0) (p 1)) ∈ P.palette.left) :
    (fun p : Fin 2 → Fin 2 =>
      guoWilliamsFinisherThree a b tx ty gx gy px py
        (p 0) (p 1)) ∈
      actualBoundaryValues P.palette 2 (fun _ => false) := by
  obtain ⟨generator, hG⟩ :=
    exists_caiFuBinaryCoreActualBoundary P
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsGenerator a b (p 0) (p 1))
      1 (by simpa only [one_mul] using hgenerator)
  let theta : GuoWilliamsNamedDiagonal P := ⟨tx, ty, htheta⟩
  let gamma : GuoWilliamsNamedDiagonal P := ⟨gx, gy, hgamma⟩
  let rho : GuoWilliamsNamedDiagonal P := ⟨px, py, hrho⟩
  have h := guoWilliamsMatrixChain_actualBoundary_of_actual P
    generator (guoWilliamsGenerator a b)
    (by intro p; simpa only [one_mul] using hG p)
    (guoWilliamsGenerator_symmetric P a b)
    [rho, gamma, theta, gamma, rho]
  have heq : guoWilliamsMatrixChain P (guoWilliamsGenerator a b)
      [rho, gamma, theta, gamma, rho] =
      guoWilliamsFinisherThree a b tx ty gx gy px py := by
    simp [guoWilliamsMatrixChain, guoWilliamsFinisherThree,
      rho, gamma, theta, Matrix.mul_assoc]
  simpa only [heq] using h

/-- The regular Lemma 38 branch realizes the exact cover generator
`[0,1,1]` in the original palette. The three named recognizers have
the weights printed below Figure 4.2. -/
theorem guoWilliamsFinisherRegular_cover_actualBoundary
    (a b : P.K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hone : a * b ≠ 1) (hneg : a * b ≠ -1)
    (hgenerator : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsGenerator a b (p 0) (p 1)) ∈ P.palette.right)
    (htheta : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsDiagonal
          ((a * b + 1) / (1 - a * b))
          (-(a ^ 2 * ((a * b + 1) / (1 - a * b))))
          (p 0) (p 1)) ∈ P.palette.left)
    (hgamma : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsDiagonal (-(a⁻¹ ^ 2))
          ((b * (1 + a * b))⁻¹) (p 0) (p 1)) ∈ P.palette.left)
    (hrho : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsDiagonal (-(b / (a * b - 1)))
          (a / (a * b - 1)) (p 0) (p 1)) ∈ P.palette.left) :
    (fun p : Fin 2 → Fin 2 =>
      guoWilliamsGenerator 0 1 (p 0) (p 1)) ∈
      actualBoundaryValues P.palette 2 (fun _ => false) := by
  haveI : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  have h := guoWilliamsFinisherThree_actualBoundary P a b
    ((a * b + 1) / (1 - a * b))
    (-(a ^ 2 * ((a * b + 1) / (1 - a * b))))
    (-(a⁻¹ ^ 2)) ((b * (1 + a * b))⁻¹)
    (-(b / (a * b - 1))) (a / (a * b - 1))
    hgenerator htheta hgamma hrho
  rw [guoWilliamsFinisherThree_vertexCover a b ha hb hone hneg] at h
  exact h

end SymPlGH.Bridge
