module

public import SymPlGH.Paper.OrderEightFamily.Defs
public import SymPlGH.Paper.OrderEightFamily.Gadgets
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Infinite type from two entries of one gadget value

Finite type forces the value of every gadget with two terminals to be torsion (Lemma 2.1 of the
paper, `ordinary_twoTerminal_torsion`). For a matrix with entries in `{±1, ±i}` the values of a
gadget are Gaussian integers; two nonzero entries of one value with different squared absolute
values have a quotient that is not a root of unity, so the matrix has infinite type.

A matrix of exponents is given as a word: the exponents of `i`, row by row. The gadget values are
computed in the Gaussian integers, where the computation is a finite evaluation.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH SymPlGH.Paper SymPlGH.FiniteType SymPlGH.Paper.OpeningTorsion
open scoped ComplexConjugate

/-! ### Matrices from words -/

/-- `i ^ k` in the Gaussian integers. -/
def gpow (k : ZMod 4) : GaussianInt := ![(1 : GaussianInt), ⟨0, 1⟩, -1, ⟨0, -1⟩] k

theorem cpow_eq_gpow (k : ZMod 4) : cpow k = (gpow k : ℂ) := by
  fin_cases k <;> simp [cpow, gpow, GaussianInt.toComplex_def', ZMod.val, pow_succ]

/-- The exponent matrix of order `n` read from a word, row by row. -/
def wordExponent (n : ℕ) (w : List (ZMod 4)) (a b : Fin n) : ZMod 4 := w.getD (n * a.val + b.val) 0

/-- The complex matrix of a word. -/
noncomputable def wordMatrix (n : ℕ) (w : List (ZMod 4)) : Matrix (Fin n) (Fin n) ℂ :=
  ofExponents (wordExponent n w)

/-- The same matrix over the Gaussian integers. -/
def wordMatrixG (n : ℕ) (w : List (ZMod 4)) : Matrix (Fin n) (Fin n) GaussianInt :=
  fun a b => gpow (wordExponent n w a b)

theorem wordMatrix_eq_map (n : ℕ) (w : List (ZMod 4)) :
    wordMatrix n w = (wordMatrixG n w).map GaussianInt.toComplex := by
  ext a b
  simp only [wordMatrix, ofExponents, wordMatrixG, Matrix.map_apply]
  exact cpow_eq_gpow _

/-! ### Gadget values commute with ring homomorphisms -/

section Map

variable {C K L : Type} [Fintype C] [CommRing K] [CommRing L] (φ : K →+* L) (M : Matrix C C K)

theorem bridgeValue_map (a b c d e l l' : ℕ) (x : Fin 2 → C) :
    bridgeValue (M.map φ) a b c d e l l' x = φ (bridgeValue M a b c d e l l' x) := by
  simp [bridgeValue, map_sum, map_mul, map_pow]

theorem wheelValue_map (m01 m03 m04 m12 m14 m23 m24 m34 : ℕ) (x : Fin 2 → C) :
    wheelValue (M.map φ) m01 m03 m04 m12 m14 m23 m24 m34 x =
      φ (wheelValue M m01 m03 m04 m12 m14 m23 m24 m34 x) := by
  simp [wheelValue, map_sum, map_mul, map_pow]

omit [Fintype C] in
theorem startValue_map (a e b l : ℕ) (p : Fin 4 → C) :
    startValue (M.map φ) a e b l p = φ (startValue M a e b l p) := by
  simp [startValue, map_mul, map_pow]

theorem ladderValue_map (f : (Fin 4 → C) → K) (a b e l₀ l₁ : ℕ) (p : Fin 4 → C) :
    ladderValue (M.map φ) (fun q => φ (f q)) a b e l₀ l₁ p = φ (ladderValue M f a b e l₀ l₁ p) := by
  simp [ladderValue, map_sum, map_mul, map_pow]

theorem cubeAdjacentValue_map (l : ℕ) (x : Fin 2 → C) :
    cubeAdjacentValue (M.map φ) l x = φ (cubeAdjacentValue M l x) := by
  have h1 : startValue (M.map φ) 1 1 1 l = fun q => φ (startValue M 1 1 1 l q) :=
    funext (startValue_map φ M 1 1 1 l)
  have h2 := funext (ladderValue_map φ M (startValue M 1 1 1 l) 1 1 1 0 0)
  have h3 := funext (ladderValue_map φ M (ladderValue M (startValue M 1 1 1 l) 1 1 1 0 0) 1 1 1 0 0)
  simp only [cubeAdjacentValue, h1, h2, h3, ladderValue_map, map_mul, Matrix.map_apply]

theorem cubeFaceValue_map (x : Fin 2 → C) : cubeFaceValue (M.map φ) x = φ (cubeFaceValue M x) := by
  have h1 : (fun p : Fin 4 → C => startValue (M.map φ) 1 1 1 0 ![p 0, p 1, p 2, p 3] *
      (M.map φ) (p 0) (p 1) ^ 1) =
      fun p => φ (startValue M 1 1 1 0 ![p 0, p 1, p 2, p 3] * M (p 0) (p 1) ^ 1) := by
    funext p; simp [startValue_map, map_mul]
  have h2 := funext (ladderValue_map φ M
    (fun p => startValue M 1 1 1 0 ![p 0, p 1, p 2, p 3] * M (p 0) (p 1) ^ 1) 1 1 1 0 1)
  simp only [cubeFaceValue]
  rw [h1, h2]
  simp only [ladderValue_map, map_sum, map_mul, map_pow, Matrix.map_apply]

end Map

/-! ### Infinite type from two entries -/

theorem norm_eq_of_isOfFinOrder {z w : ℂ} (hw : w ≠ 0) (h : IsOfFinOrder (z / w)) : ‖z‖ = ‖w‖ := by
  obtain ⟨n, hn, hpow⟩ := h.exists_pow_eq_one
  have := Complex.norm_eq_one_of_pow_eq_one hpow hn.ne'
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hw)] at this
  exact this

/-- A gadget with two terminals whose value has two nonzero entries of different absolute values
shows that the matrix has infinite type. -/
theorem not_finiteType_of_values {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {f : (Fin 2 → Fin n) → ℂ}
    (hf : f ∈ ordinaryMarkedTensors M 2) (x y : Fin 2 → Fin n) (hx : f x ≠ 0) (hy : f y ≠ 0)
    (hne : Complex.normSq (f x) ≠ Complex.normSq (f y)) : ¬ FiniteType M := by
  intro hM
  have ht := ordinary_twoTerminal_torsion M ((finiteType_iff_ordinaryFRT M).1 hM) f hf x y hx hy
  have h := norm_eq_of_isOfFinOrder hy ht
  apply hne
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h]

/-- The same, with the value computed in the Gaussian integers. -/
theorem not_finiteType_of_gaussValues {n : ℕ} (w : List (ZMod 4))
    {F : Matrix (Fin n) (Fin n) ℂ → (Fin 2 → Fin n) → ℂ}
    {G : Matrix (Fin n) (Fin n) GaussianInt → (Fin 2 → Fin n) → GaussianInt}
    (hmem : F (wordMatrix n w) ∈ ordinaryMarkedTensors (wordMatrix n w) 2)
    (hmap : ∀ x, F ((wordMatrixG n w).map GaussianInt.toComplex) x = (G (wordMatrixG n w) x : ℂ))
    (x y : Fin 2 → Fin n) (u v : GaussianInt) (hu : G (wordMatrixG n w) x = u)
    (hv : G (wordMatrixG n w) y = v) (h : u.norm ≠ 0 ∧ v.norm ≠ 0 ∧ u.norm ≠ v.norm) :
    ¬ FiniteType (wordMatrix n w) := by
  have hF : ∀ x, F (wordMatrix n w) x = (G (wordMatrixG n w) x : ℂ) := by
    rw [wordMatrix_eq_map]; exact hmap
  refine not_finiteType_of_values _ hmem x y ?_ ?_ ?_
  · rw [hF, hu, Ne, GaussianInt.toComplex_eq_zero, ← GaussianInt.norm_eq_zero]; exact h.1
  · rw [hF, hv, Ne, GaussianInt.toComplex_eq_zero, ← GaussianInt.norm_eq_zero]; exact h.2.1
  · rw [hF, hF, hu, hv, ← GaussianInt.intCast_real_norm, ← GaussianInt.intCast_real_norm]
    exact_mod_cast h.2.2

theorem not_finiteType_bridge {n : ℕ} (w : List (ZMod 4)) (a b c d e l l' : ℕ)
    (x y : Fin 2 → Fin n) (u v : GaussianInt)
    (hu : bridgeValue (wordMatrixG n w) a b c d e l l' x = u)
    (hv : bridgeValue (wordMatrixG n w) a b c d e l l' y = v)
    (h : u.norm ≠ 0 ∧ v.norm ≠ 0 ∧ u.norm ≠ v.norm) : ¬ FiniteType (wordMatrix n w) :=
  not_finiteType_of_gaussValues w (F := fun M => bridgeValue M a b c d e l l')
    (G := fun M => bridgeValue M a b c d e l l') (bridgeValue_mem _ a b c d e l l')
    (fun x => bridgeValue_map _ _ a b c d e l l' x) x y u v hu hv h

theorem not_finiteType_wheel {n : ℕ} (w : List (ZMod 4)) (m01 m03 m04 m12 m14 m23 m24 m34 : ℕ)
    (x y : Fin 2 → Fin n) (u v : GaussianInt)
    (hu : wheelValue (wordMatrixG n w) m01 m03 m04 m12 m14 m23 m24 m34 x = u)
    (hv : wheelValue (wordMatrixG n w) m01 m03 m04 m12 m14 m23 m24 m34 y = v)
    (h : u.norm ≠ 0 ∧ v.norm ≠ 0 ∧ u.norm ≠ v.norm) : ¬ FiniteType (wordMatrix n w) :=
  not_finiteType_of_gaussValues w (F := fun M => wheelValue M m01 m03 m04 m12 m14 m23 m24 m34)
    (G := fun M => wheelValue M m01 m03 m04 m12 m14 m23 m24 m34)
    (wheelValue_mem _ m01 m03 m04 m12 m14 m23 m24 m34)
    (fun x => wheelValue_map _ _ m01 m03 m04 m12 m14 m23 m24 m34 x) x y u v hu hv h

theorem not_finiteType_cubeAdjacent {n : ℕ} (w : List (ZMod 4)) (l : ℕ)
    (x y : Fin 2 → Fin n) (u v : GaussianInt)
    (hu : cubeAdjacentValue (wordMatrixG n w) l x = u)
    (hv : cubeAdjacentValue (wordMatrixG n w) l y = v)
    (h : u.norm ≠ 0 ∧ v.norm ≠ 0 ∧ u.norm ≠ v.norm) : ¬ FiniteType (wordMatrix n w) :=
  not_finiteType_of_gaussValues w (F := fun M => cubeAdjacentValue M l)
    (G := fun M => cubeAdjacentValue M l) (cubeAdjacentValue_mem _ l)
    (fun x => cubeAdjacentValue_map _ _ l x) x y u v hu hv h

theorem not_finiteType_cubeFace {n : ℕ} (w : List (ZMod 4))
    (x y : Fin 2 → Fin n) (u v : GaussianInt)
    (hu : cubeFaceValue (wordMatrixG n w) x = u)
    (hv : cubeFaceValue (wordMatrixG n w) y = v)
    (h : u.norm ≠ 0 ∧ v.norm ≠ 0 ∧ u.norm ≠ v.norm) : ¬ FiniteType (wordMatrix n w) :=
  not_finiteType_of_gaussValues w (F := fun M => cubeFaceValue M)
    (G := fun M => cubeFaceValue M) (cubeFaceValue_mem _)
    (fun x => cubeFaceValue_map _ _ x) x y u v hu hv h

end SymPlGH.Paper.OrderEightFamily
