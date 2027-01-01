module

public import SymPlGH.Core.SplitExpectationAtomChannel
public import SymPlGH.Core.Native.NativeReaderGramFactor
public import SymPlGH.Core.LeftKrausHostTransport
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCodeSpatial

/-!
# Kraus coefficients of a spatial code return

The occupied atoms are orthogonal without changing their
normalization as a Kraus family. Equal Choi operators therefore
give a coisometry of coefficients in the original atom order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SplitExpectationModel

open CopyPartition
open scoped Matrix

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
  {E : Matrix (I × I) (I × I) ℂ} (D : SplitExpectationModel I E)

local notation "Atom" => Fin D.blockCount

omit [Fintype X] in
/-- A spatial atom basis has orthogonal Kraus columns with
the common original atom size as squared norm. -/
theorem carriedAtomFactor_gram
    (W : Matrix I I ℂ) (iso : Wᴴ * W = 1) (root : Atom)
    (one : ∀ a, D.multiplicity a = 1) (uniform : ∀ a, D.size a = D.size root) :
    let B := krausColumnFactor (leftKrausFactor W (checkerboardCodeAtomFactor D.codeAtom))
    Bᴴ * B = (D.size root : ℂ) • (1 : Matrix Atom Atom ℂ) := by
  intro B
  ext a b
  have factor (i j : I) (g : Atom) : B (i,j) g = (W * D.codeAtom g) i j := rfl
  have overlap :
      (Bᴴ * B) a b = ((W * D.codeAtom a)ᴴ * (W * D.codeAtom b)).trace := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.trace,Matrix.diag,
      Fintype.sum_prod_type,factor]
    exact Finset.sum_comm
  rw [overlap,Matrix.conjTranspose_mul,(D.codeAtom_hermitian a).eq]
  have cancel :
      (D.codeAtom a * Wᴴ) * (W * D.codeAtom b) = D.codeAtom a * D.codeAtom b := by
    calc
      _ = D.codeAtom a * (Wᴴ * W) * D.codeAtom b := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [iso,Matrix.mul_one]
  rw [cancel,D.codeAtom_mul]
  by_cases same : a = b
  · subst b
    rw [ite_eq_left rfl,D.codeAtom_trace,one,mul_one,uniform,Matrix.smul_apply,Matrix.one_apply_eq,
      smul_eq_mul,mul_one]
  · rw [ite_eq_right same,Matrix.trace_zero,Matrix.smul_apply,Matrix.one_apply_ne same,smul_zero]

omit [Fintype I] [DecidableEq I] in
private theorem gram_eq_of_normalizedGramChannel_eq {Y : Type} [Fintype Y]
    (U : Matrix (I × I) X ℂ) (V : Matrix (I × I) Y ℂ)
    (same : normalizedGramChannel U 1 = normalizedGramChannel V 1) :
    krausColumnFactor U * (krausColumnFactor U)ᴴ = krausColumnFactor V * (krausColumnFactor V)ᴴ := by
  have turned := congrArg (fun T => (adjacentChoiOperator T).map (starRingEnd ℂ)) same
  have factor {Z : Type} (A : Matrix (I × I) Z ℂ) :
      (adjointAdjacentFactor A).map (starRingEnd ℂ) = krausColumnFactor A := by
    ext i a
    exact star_star _
  simpa only [adjacentChoiOperator_normalizedGramChannel,Nat.cast_one,inv_one,one_smul,
    Matrix.map_mul,Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl),factor] using turned

/-- The normalized Kraus family is a coisometric combination of
the original spatial atom matrices. The atom size enters their
Hilbert–Schmidt norms and does not rescale the channel. -/
theorem exists_spatialKrausCoefficients
    (U : Matrix (I × I) X ℂ) (W : Matrix I I ℂ) (iso : Wᴴ * W = 1) (root : Atom)
    (one : ∀ a, D.multiplicity a = 1) (uniform : ∀ a, D.size a = D.size root)
    (spatial : normalizedGramChannel U 1 =
      normalizedGramChannel (leftKrausFactor W (checkerboardCodeAtomFactor D.codeAtom)) 1) :
    ∃ C : Matrix Atom X ℂ, C * Cᴴ = 1 ∧
      ∀ z, adjacentKraus U z = ∑ a, C a z • (W * D.codeAtom a) := by
  let B := leftKrausFactor W (checkerboardCodeAtomFactor D.codeAtom)
  have basis : (krausColumnFactor B)ᴴ * krausColumnFactor B = (D.size root : ℂ) • 1 :=
    D.carriedAtomFactor_gram W iso root one uniform
  have same := gram_eq_of_normalizedGramChannel_eq U B spatial
  have live : (D.size root : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (D.size_pos root).ne'
  obtain ⟨C,expanded,coiso⟩ := gramFactor_orthogonalCoefficients
    (krausColumnFactor B) (krausColumnFactor U) (D.size root : ℝ) live (by rwa [Complex.ofReal_natCast]) same
  refine ⟨C,coiso,fun z => ?_⟩
  ext i j
  have entry := congrArg (fun V : Matrix (I × I) X ℂ => V (i,j) z) expanded
  change (adjacentKraus U z) i j = _ at entry
  rw [Matrix.mul_apply] at entry
  rw [entry]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq I] in
/-- Changing the implementing unitary by an ordinary unit phase
preserves its exact normalized channel. -/
theorem normalizedGramChannel_leftKraus_phase
    (W : Matrix I I ℂ) (U : Matrix (I × I) X ℂ) (s : ℂ) (unit : star s * s = 1)
    (mass : ℕ) :
    normalizedGramChannel (leftKrausFactor (s • W) U) mass =
      normalizedGramChannel (leftKrausFactor W U) mass := by
  have factor : leftKrausFactor (s • W) U = s • leftKrausFactor W U := by
    ext ⟨i,j⟩ u
    change ((s • W) * adjacentKraus U u) j i = _
    rw [Matrix.smul_mul]
    rfl
  have cancel : s * star s = 1 := by rwa [mul_comm]
  unfold normalizedGramChannel
  rw [factor,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,cancel,one_smul]

end SymPlGH.SplitExpectationModel
