module

public import SymPlGH.Core.GaussianBorderedChart
public import SymPlGH.Algorithm.Pfaffian.DependentRows
public import SymPlGH.Core.Finite.FiniteFamilyDependence

/-!
# Dependent auxiliary columns of a bordered Gaussian chart

An explicit linear dependence among the auxiliary columns gives the
same dependence among the corresponding rows of every occupied
bordered matrix. Its even-size Pfaffian therefore vanishes.
-/

@[expose] public section

namespace SymPlGH.Core.Gaussian

open SymPlGH.Algorithm.Pfaffian

noncomputable section

/-- The auxiliary rows of the bordered quadratic are combinations of the others. -/
theorem borderedQuadratic_auxiliaryRow_combination
    {K : Type} [Field K] {n r : ℕ}
    (Q : Matrix (Fin n) (Fin n) K)
    (L : Fin n → Fin r → K)
    (aux : Fin r) (coeff : Fin r → K)
    (hdep : ∀ i, L i aux = ∑ b, coeff b * L i b)
    (j : Fin (n + r)) :
    let B := borderedQuadratic Q L
    let coeffFull : Fin (n + r) → K :=
      Fin.addCases (fun _ => 0) coeff
    B (Fin.natAdd n aux) j =
      ∑ i, coeffFull i * B i j := by
  change borderedQuadratic Q L (Fin.natAdd n aux) j =
    ∑ i : Fin (n + r),
      Fin.addCases (fun _ : Fin n => (0 : K)) coeff i *
        borderedQuadratic Q L i j
  cases j using Fin.addCases with
  | left j =>
      rw [Fin.sum_univ_add]
      simp [borderedQuadratic, Fin.addCases, hdep j,
        Finset.sum_neg_distrib]
  | right j =>
      rw [Fin.sum_univ_add]
      simp [borderedQuadratic, Fin.addCases]

/-- Every coefficient of a bordered chart vanishes when one auxiliary
column is a combination of the other auxiliary columns. -/
theorem borderedGaussianCoefficient_zero_of_auxiliaryCombinationOnSupport
    {K : Type} [Field K] [CharZero K] {n r : ℕ}
    (scalar : K) (Q : Matrix (Fin n) (Fin n) K)
    (hQ : ∀ i j, Q j i = -Q i j)
    (L : Fin n → Fin r → K)
    (aux : Fin r) (coeff : Fin r → K)
    (hcoeff : coeff aux = 0)
    (occupied : Finset (Fin n))
    (hdep : ∀ i : Fin occupied.card,
      L (occupied.orderEmbOfFin rfl i) aux =
        ∑ b, coeff b * L (occupied.orderEmbOfFin rfl i) b) :
    borderedGaussianCoefficient scalar Q L occupied = 0 := by
  by_cases hodd : (occupied.card + r) % 2 = 1
  · simp [borderedGaussianCoefficient, hodd]
  · have heven : (occupied.card + r) % 2 = 0 := by omega
    let B := borderedOccupiedQuadratic Q L occupied
    let source : Fin (occupied.card + r) :=
      Fin.natAdd occupied.card aux
    let coeffFull : Fin (occupied.card + r) → K :=
      Fin.addCases (fun _ => 0) coeff
    have hB : ∀ i j, B j i = -B i j :=
      borderedOccupiedQuadratic_skew Q L hQ occupied
    have hcoeffFull : coeffFull source = 0 := by
      simp [coeffFull, source, hcoeff]
    have hrow (j : Fin (occupied.card + r)) :
        B source j = ∑ i, coeffFull i * B i j := by
      exact borderedQuadratic_auxiliaryRow_combination
        (occupiedQuadratic Q occupied)
        (fun i a => L (occupied.orderEmbOfFin rfl i) a)
        aux coeff hdep j
    have hpf : pfaffian B = 0 :=
      pfaffian_zero_of_row_combination_even B hB heven
        source coeffFull hcoeffFull hrow
    simp [borderedGaussianCoefficient, B, hpf]

/-- Linear dependence of the auxiliary columns restricted to the
occupied physical support makes that coefficient zero. -/
theorem borderedGaussianCoefficient_zero_of_supportLinearDependence
    {K : Type} [Field K] [CharZero K] {n r : ℕ}
    (scalar : K) (Q : Matrix (Fin n) (Fin n) K)
    (hQ : ∀ i j, Q j i = -Q i j)
    (L : Fin n → Fin r → K)
    (occupied : Finset (Fin n))
    (hlin : ¬LinearIndependent K
      (fun a : Fin r =>
        (fun i : Fin occupied.card =>
          L (occupied.orderEmbOfFin rfl i) a))) :
    borderedGaussianCoefficient scalar Q L occupied = 0 := by
  obtain ⟨aux, coeff, hcoeff, hdep⟩ :=
    SymPlGH.Core.finiteFamily_relation_of_not_linearIndependent
      (fun a : Fin r =>
        (fun i : Fin occupied.card =>
          L (occupied.orderEmbOfFin rfl i) a)) hlin
  exact borderedGaussianCoefficient_zero_of_auxiliaryCombinationOnSupport
    scalar Q hQ L aux coeff hcoeff occupied hdep

/-- Fewer occupied physical modes than auxiliary modes leave no
nonzero bordered coefficient. -/
theorem borderedGaussianCoefficient_zero_of_card_lt_auxiliaryCount
    {K : Type} [Field K] [CharZero K] {n r : ℕ}
    (scalar : K) (Q : Matrix (Fin n) (Fin n) K)
    (hQ : ∀ i j, Q j i = -Q i j)
    (L : Fin n → Fin r → K)
    (occupied : Finset (Fin n))
    (hcard : occupied.card < r) :
    borderedGaussianCoefficient scalar Q L occupied = 0 := by
  have hlin : ¬LinearIndependent K
      (fun a : Fin r =>
        (fun i : Fin occupied.card =>
          L (occupied.orderEmbOfFin rfl i) a)) := by
    intro h
    have hbound := h.fintype_card_le_finrank
    have hle : r ≤ occupied.card := by
      simpa [Module.finrank_fin_fun] using hbound
    omega
  exact borderedGaussianCoefficient_zero_of_supportLinearDependence
    scalar Q hQ L occupied hlin

end

end SymPlGH.Core.Gaussian
