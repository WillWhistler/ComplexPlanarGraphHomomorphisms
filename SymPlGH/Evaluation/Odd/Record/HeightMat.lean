module

public import SymPlGH.Statement.CoordinateVariableProductSize
public import SymPlGH.Statement.CoordinateBoundArithmetic
public import SymPlGH.Statement.CoordinateBoundScalar
public import Mathlib.Algebra.Module.Rat

@[expose] public section

attribute [local simp] Function.swap

/-!
# Coordinate bounds of matrices over a presented field

See Section 15.

A matrix over a presented field has the coordinate bound `(D, B)` (`MatBound`) when every rational coordinate of
every entry is `num / D` with `|num| ≤ B`, for one positive `D`. The bound is carried through the operations that
build the tables of the phase program, with explicit growth:

* `MatBound.mul`: a product over an inner index of size `k` multiplies the denominators and the structure-constant
  denominator, and the numerators by `k · dim² · (structure numerator)`;
* `MatBound.sum`, `MatBound.natInv_smul`, `MatBound.scale`, `MatBound.submatrix`;
* `MatBound.listProd_mul`: a product of `r` matrices of one bound applied to a matrix;
* `CoordinateBound.map`, `MatBound.transpose_map`: a ring endomorphism of the field (the conjugation) acts on
  coordinates by a fixed rational matrix;
* `exists_coordinateBound_fintype`: a finite family of field elements has one bound.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.Height

open SymPlGH.Statement
open scoped BigOperators

variable {d : ℕ} (P : Presentation d)

/-- **The coordinate bound `(D, B)` of a matrix**: one positive denominator `D` of all rational coordinates of all
entries, the numerators of absolute value at most `B`. -/
def MatBound {m n : Type} (D B : ℕ) (M : Matrix m n P.K) : Prop :=
  0 < D ∧ ∀ i j, P.CoordinateBound D B (M i j)

/-- The common denominator of the structure constants of the presentation. -/
abbrev sDen : ℕ := commonDenominator P.structureValues

/-- The common numerator bound of the structure constants of the presentation. -/
abbrev sNum : ℕ := commonNumeratorBound P.structureValues

/-- The structure denominator is positive. -/
theorem sDen_pos : 0 < sDen P := commonDenominator_pos _

variable {P}

/-- A coordinate bound of a matrix has a positive denominator. -/
theorem MatBound.pos {m n : Type} {D B : ℕ} {M : Matrix m n P.K} (h : MatBound P D B M) : 0 < D := h.1

/-- A coordinate bound holds at every larger numerator bound. -/
theorem MatBound.of_le {m n : Type} {D B B' : ℕ} {M : Matrix m n P.K} (h : MatBound P D B M) (hB : B ≤ B') :
    MatBound P D B' M :=
  ⟨h.1, fun i j => (h.2 i j).mono_numerator P hB⟩

/-- A coordinate bound holds at an equal denominator and a larger numerator bound. -/
theorem MatBound.of_eq_le {m n : Type} {D D' B B' : ℕ} {M : Matrix m n P.K} (h : MatBound P D B M) (hD : D = D')
    (hB : B ≤ B') : MatBound P D' B' M :=
  hD ▸ h.of_le hB

/-- Enlarging the denominator by a positive factor multiplies the numerator bound by it. -/
theorem MatBound.scale {m n : Type} {D B : ℕ} {M : Matrix m n P.K} (h : MatBound P D B M) (f : ℕ) (hf : 0 < f) :
    MatBound P (D * f) (B * f) M :=
  ⟨Nat.mul_pos h.1 hf, fun i j => (h.2 i j).scale_denominator P f hf⟩

/-- A coordinate bound of a matrix holds for its submatrices. -/
theorem MatBound.submatrix {m n m' n' : Type} {D B : ℕ} {M : Matrix m n P.K} (h : MatBound P D B M)
    (e₁ : m' → m) (e₂ : n' → n) : MatBound P D B (M.submatrix e₁ e₂) :=
  ⟨h.1, fun i j => h.2 (e₁ i) (e₂ j)⟩

/-- **A product of two bounded matrices.** -/
theorem MatBound.mul {m k n : Type} [Fintype k] {D₁ B₁ D₂ B₂ : ℕ} {M : Matrix m k P.K} {N : Matrix k n P.K}
    (h₁ : MatBound P D₁ B₁ M) (h₂ : MatBound P D₂ B₂ N) :
    MatBound P (D₁ * D₂ * sDen P) (Fintype.card k * (P.dimension * P.dimension * B₁ * B₂ * sNum P)) (M * N) := by
  refine ⟨Nat.mul_pos (Nat.mul_pos h₁.1 h₂.1) (sDen_pos P), fun i j => ?_⟩
  rw [Matrix.mul_apply]
  have hs := Presentation.CoordinateBound.finset_sum P (Finset.univ : Finset k) (fun l => M i l * N l j)
    (D₁ * D₂ * sDen P) (P.dimension * P.dimension * B₁ * B₂ * sNum P)
    (Nat.mul_pos (Nat.mul_pos h₁.1 h₂.1) (sDen_pos P))
    (fun l _ => (h₁.2 i l).mul P (h₂.2 l j))
  simpa only [Finset.card_univ] using hs

/-- **A finite sum of matrices with one bound.** -/
theorem MatBound.sum {ι m n : Type} {D B : ℕ} (s : Finset ι) (M : ι → Matrix m n P.K) (hD : 0 < D)
    (h : ∀ a ∈ s, MatBound P D B (M a)) : MatBound P D (s.card * B) (∑ a ∈ s, M a) := by
  refine ⟨hD, fun i j => ?_⟩
  rw [Matrix.sum_apply]
  exact Presentation.CoordinateBound.finset_sum P s (fun a => M a i j) D B hD fun a ha => (h a ha).2 i j

/-- **Multiplication by `1 / n`** multiplies the denominator by `n`. -/
theorem MatBound.natInv_smul {m n : Type} {D B : ℕ} {M : Matrix m n P.K} (h : MatBound P D B M) (k : ℕ)
    (hk : 0 < k) : MatBound P (D * k) B (((k : P.K))⁻¹ • M) := by
  refine ⟨Nat.mul_pos h.1 hk, fun i j => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul]
  exact (h.2 i j).nat_inv_mul P k hk

/-- **A product of `r` matrices of one bound applied to a matrix.** -/
theorem MatBound.listProd_mul {m n : Type} [Fintype m] [DecidableEq m] {kD kB vD vB : ℕ}
    (l : List (Matrix m m P.K)) (v : Matrix m n P.K) (hl : ∀ W ∈ l, MatBound P kD kB W)
    (hv : MatBound P vD vB v) :
    MatBound P (kD ^ l.length * sDen P ^ l.length * vD)
      ((Fintype.card m * (P.dimension * P.dimension * kB * sNum P)) ^ l.length * vB) (l.prod * v) := by
  induction l with
  | nil => simpa using hv
  | cons W l ih =>
    have hW := hl W (by simp)
    have hrest := ih (fun W' hW' => hl W' (by simp [hW']))
    rw [List.prod_cons, Matrix.mul_assoc]
    refine (hW.mul hrest).of_eq_le (by rw [List.length_cons]; ring) (le_of_eq ?_)
    rw [List.length_cons]
    ring

/-! ## A ring endomorphism of the field -/

/-- The rational coordinates of the images of the basis vectors under a ring endomorphism. -/
def homValues (φ : P.K →+* P.K) : Finset ℚ := by
  classical
  exact Finset.univ.image fun ij : Fin P.dimension × Fin P.dimension =>
    P.coordinates (φ (P.basisVector ij.2)) ij.1

/-- Every coordinate of the image of a basis vector under `φ` is among the values of `φ`. -/
theorem homValues_mem (φ : P.K →+* P.K) (i j : Fin P.dimension) :
    P.coordinates (φ (P.basisVector j)) i ∈ homValues φ := by
  classical
  unfold homValues
  exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩

/-- **A ring endomorphism acts on rational coordinates by a fixed rational matrix.** -/
theorem coordinates_map_apply (φ : P.K →+* P.K) (x : P.K) (i : Fin P.dimension) :
    P.coordinates (φ x) i = ∑ j : Fin P.dimension, P.coordinates x j * P.coordinates (φ (P.basisVector j)) i := by
  let b := Module.Basis.ofEquivFun P.coordinates
  have hdecomp : x = ∑ j : Fin P.dimension, P.coordinates x j • P.basisVector j := by
    simpa [b, Presentation.basisVector] using (b.sum_repr x).symm
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  simp only [map_rat_smul, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- **The coordinate bound of the image under a ring endomorphism.** -/
theorem CoordinateBound.map (φ : P.K →+* P.K) {D B : ℕ} {x : P.K} (h : P.CoordinateBound D B x) :
    P.CoordinateBound (D * commonDenominator (homValues φ))
      (P.dimension * B * commonNumeratorBound (homValues φ)) (φ x) := by
  classical
  let E := commonDenominator (homValues φ)
  let BE := commonNumeratorBound (homValues φ)
  refine ⟨Nat.mul_pos h.denominator_pos (commonDenominator_pos _), fun i => ?_⟩
  let left (j : Fin P.dimension) : ℤ := Classical.choose (h.coordinates j)
  let right (j : Fin P.dimension) : ℤ := commonNumerator (homValues φ) (P.coordinates (φ (P.basisVector j)) i)
  have hleft (j : Fin P.dimension) :
      P.coordinates x j = Rat.divInt (left j) (D : ℤ) ∧ (left j).natAbs ≤ B :=
    Classical.choose_spec (h.coordinates j)
  have hright (j : Fin P.dimension) :
      Rat.divInt (right j) (E : ℤ) = P.coordinates (φ (P.basisVector j)) i ∧ (right j).natAbs ≤ BE :=
    ⟨commonNumerator_eq _ (homValues_mem φ i j), commonNumerator_natAbs_le _ (homValues_mem φ i j)⟩
  have hdot := sum_mul_divInt_eq_and_bound (Finset.univ : Finset (Fin P.dimension)) left right D E B BE
    (fun j _ => (hleft j).2) (fun j _ => (hright j).2)
  refine ⟨∑ j : Fin P.dimension, left j * right j, ?_, ?_⟩
  · rw [coordinates_map_apply φ x i]
    calc ∑ j : Fin P.dimension, P.coordinates x j * P.coordinates (φ (P.basisVector j)) i
        = ∑ j : Fin P.dimension, Rat.divInt (left j) (D : ℤ) * Rat.divInt (right j) (E : ℤ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(hleft j).1, (hright j).1]
      _ = _ := hdot.1
  · simpa only [Finset.card_univ, Fintype.card_fin] using hdot.2

/-- **The conjugate transpose by a ring endomorphism.** -/
theorem MatBound.transpose_map {m n : Type} (φ : P.K →+* P.K) {D B : ℕ} {M : Matrix m n P.K}
    (h : MatBound P D B M) :
    MatBound P (D * commonDenominator (homValues φ)) (P.dimension * B * commonNumeratorBound (homValues φ))
      (M.transpose.map φ) :=
  ⟨Nat.mul_pos h.1 (commonDenominator_pos _), fun i j => CoordinateBound.map φ (h.2 j i)⟩

/-! ## Finite families -/

/-- **A finite family of field elements has one coordinate bound.** -/
theorem exists_coordinateBound_fintype {ι : Type} [Fintype ι] (x : ι → P.K) :
    ∃ D B : ℕ, 0 < D ∧ ∀ a, P.CoordinateBound D B (x a) := by
  classical
  let vals : Finset ℚ := Finset.univ.image fun ai : ι × Fin P.dimension => P.coordinates (x ai.1) ai.2
  have hmem : ∀ a i, P.coordinates (x a) i ∈ vals := fun a i =>
    Finset.mem_image.mpr ⟨(a, i), Finset.mem_univ _, rfl⟩
  refine ⟨commonDenominator vals, commonNumeratorBound vals, commonDenominator_pos _, fun a =>
    ⟨commonDenominator_pos _, fun i => ⟨commonNumerator vals (P.coordinates (x a) i), ?_, ?_⟩⟩⟩
  · exact (commonNumerator_eq vals (hmem a i)).symm
  · exact commonNumerator_natAbs_le vals (hmem a i)

end SymPlGH.Evaluation.Odd.Record.Height
