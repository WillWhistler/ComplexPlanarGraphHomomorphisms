module

public import SymPlGH.Paper.Section15LoopsConjPairs
public import SymPlGH.Paper.Section15ConjLoops
public import SymPlGH.Paper.Section15ConjWays
public import SymPlGH.Paper.Section15PairsOfLoopsSelfPassage
public import SymPlGH.Paper.Section15PairsOfLoopsOverSummands
public import SymPlGH.Paper.Section15FrobeniusOfSpecial

/-!
# Lemma 15.66: the laws of the conjugate `J′`

The second structure of piece labels is the conjugate of `J` with the conjugate product,
`J′ = J̄`, `v′ = v̄`, `m_{J′} = conj(m_J)`, `u_{J′} = u_J` (Lemma 15.66). Conjugation fixes the projection of the pairs
of loops (`pairLoopsProj_true_entryConj`: the projections of grade zero and the projection `Λ` of the loops are
real), so `J′ = J` as an object; the product of `J′` read through an isometry `ι` onto `J` is the conjugate of the
product of `J` read through `ῑ` (`conjPairsMul₀_eq`). Conjugation respects the special dagger Frobenius equations
(`specialDaggerFrobenius_entryConj`), and by (15.conjpass) the passage of `J` through itself is fixed by
conjugation on `J ⊗ J` (`pairCross_entryConj_on_pairs`). Hence `J′`, with `m_{J′}`, `u_{J′}` and its passage through
itself, satisfies the relations of `J` (`conjPairs_laws`): special dagger Frobenius with `m_{J′} m_{J′}^* = 1`, and
commutative.

Paper: Lemma 15.66.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem entryConj_insertLeftUnit (η : Matrix Y Unit ℂ) :
    entryConj (insertLeftUnit η) = insertLeftUnit (entryConj η) := by
  unfold insertLeftUnit
  rw [entryConj_submatrix, entryConj_kronecker, entryConj_one]

theorem entryConj_insertRightUnit (η : Matrix Y Unit ℂ) :
    entryConj (insertRightUnit η) = insertRightUnit (entryConj η) := by
  unfold insertRightUnit
  rw [entryConj_submatrix, entryConj_kronecker, entryConj_one]

theorem entryConj_multiplyFirstPair (m : Matrix Y (Y × Y) ℂ) :
    entryConj (multiplyFirstPair m) = multiplyFirstPair (entryConj m) := by
  unfold multiplyFirstPair
  rw [entryConj_submatrix, entryConj_kronecker, entryConj_one]

/-- **Conjugation respects the special dagger Frobenius equations.** -/
theorem specialDaggerFrobenius_entryConj {m : Matrix Y (Y × Y) ℂ} {η : Matrix Y Unit ℂ} {P : Matrix Y Y ℂ}
    (h : SpecialDaggerFrobeniusMatrix m η P) :
    SpecialDaggerFrobeniusMatrix (entryConj m) (entryConj η) (entryConj P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← entryConj_insertLeftUnit, ← entryConj_mul, h.leftUnit]
  · rw [← entryConj_insertRightUnit, ← entryConj_mul, h.rightUnit]
  · rw [← entryConj_multiplyFirstPair, ← entryConj_mul, ← entryConj_one, ← entryConj_kronecker, ← entryConj_mul,
      h.assoc]
  · rw [← entryConj_conjTranspose, ← entryConj_mul, h.special]
  · rw [← entryConj_conjTranspose, ← entryConj_mul, h.frobenius, entryConj_mul, entryConj_multiplyFirstPair,
      entryConj_conjTranspose, entryConj_kronecker, entryConj_one]

end Generic

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **`J′ = J` as an object**: the projection of the pairs of loops is real. -/
theorem pairLoopsProj_true_entryConj : entryConj (pairLoopsProj d true) = pairLoopsProj d true :=
  pairLoopsProj_entryConj_of true (fun L => gradeZeroProj_map_conj d L) (loopProj_entryConj (d := d) (b := true))

/-- The vector `𝟙` of the string of the pairs is real. -/
theorem pairOnes_entryConj (b : Bool) : entryConj (pairOnes d b) = pairOnes d b := by
  ext i j
  simp [pairOnes]

/-- **The product `v′ = v̄` of the conjugate `J′`** on the string `𝖢 𝖢`. -/
def conjPairsMul : Matrix (stringWire d (pairWord true)) (stringWire d (pairWord true) × stringWire d (pairWord true)) ℂ :=
  entryConj (pairsMul d true)

variable {Xo : Type} [Fintype Xo] [DecidableEq Xo]

/-- **The product of `J′`** read through an isometry `ι` onto `J′ = J`: `ι^* v̄ (ι ⊗ ι)`. -/
def conjPairsMul₀ (ι : Matrix (stringWire d (pairWord true)) Xo ℂ) : Matrix Xo (Xo × Xo) ℂ :=
  ιᴴ * conjPairsMul d * (ι ⊗ₖ ι)

variable {d}

/-- The product of `J′` read through `ι` is the conjugate of the product of `J` read through `ῑ`. -/
theorem conjPairsMul₀_eq (ι : Matrix (stringWire d (pairWord true)) Xo ℂ) :
    conjPairsMul₀ d ι = entryConj (pairsMul₀ d true (entryConj ι)) := by
  rw [conjPairsMul₀, conjPairsMul, pairsMul₀, entryConj_mul, entryConj_mul, entryConj_conjTranspose,
    entryConj_kronecker, entryConj_entryConj]

/-- The unit of `J′ = J` read through `ι` is the conjugate of the unit read through `ῑ`. -/
theorem pairsUnit₀_conj_eq (ι : Matrix (stringWire d (pairWord true)) Xo ℂ) :
    pairsUnit₀ d true ι = entryConj (pairsUnit₀ d true (entryConj ι)) := by
  rw [pairsUnit₀, pairsUnit₀, entryConj_mul, entryConj_conjTranspose, entryConj_entryConj, pairOnes_entryConj]

theorem entryConj_iso_of {ι : Matrix (stringWire d (pairWord true)) Xo ℂ} (hι : ιᴴ * ι = 1) :
    (entryConj ι)ᴴ * entryConj ι = 1 := by
  rw [← entryConj_conjTranspose, ← entryConj_mul, hι, entryConj_one]

theorem entryConj_proj_of {ι : Matrix (stringWire d (pairWord true)) Xo ℂ}
    (hp : ι * ιᴴ = pairLoopsProj d true) : entryConj ι * (entryConj ι)ᴴ = pairLoopsProj d true := by
  rw [← entryConj_conjTranspose, ← entryConj_mul, hp, pairLoopsProj_true_entryConj]

/-- **(15.conjpass) for `J` through itself**: on `J ⊗ J` the passage of the string of the pairs through itself is
fixed by conjugation. -/
theorem pairCross_entryConj_on_pairs {ι : Matrix (stringWire d (pairWord true)) Xo ℂ}
    (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d true) :
    entryConj (stringCross d (pairWord true) (pairWord true)) * (ι ⊗ₖ ι) =
      stringCross d (pairWord true) (pairWord true) * (ι ⊗ₖ ι) := by
  have hEι : pairLoopsProj d true * ι = ι := by rw [← hp, Matrix.mul_assoc, hι, Matrix.mul_one]
  have hPι : gradeZeroProj d (pairWord true) * ι = ι := by
    rw [← hEι, ← Matrix.mul_assoc, (pairLoopsProj_spec d true).2.2.1]
  have hk : (gradeZeroProj d (pairWord true) ⊗ₖ (1 : Matrix (stringWire d (pairWord true))
      (stringWire d (pairWord true)) ℂ)) * (ι ⊗ₖ ι) = ι ⊗ₖ ι := by
    rw [← Matrix.mul_kronecker_mul, hPι, Matrix.one_mul]
  have hc := stringCrossOf_conj_gradeZero d (pairWord true) (pairWord true)
  rw [stringCross_eq_stringCrossOf, entryConj_stringCrossOf, ← hk, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (· * (ι ⊗ₖ ι)) hc

/-- **Lemma 15.66 for the conjugate `J′`** (the relations of `J′`): for an isometry `ι` onto `J′ = J` and the scale
`ρ` of the Gram `ρ E_J` of the cut product of pairs, the normalised product `m_{J′} = ρ^{-1/2} ι^* v̄ (ι ⊗ ι)` with
the unit `u_{J′} = ρ^{1/2} ι^* 𝟙` is special dagger Frobenius, `m_{J′} m_{J′}^* = 1`, and `m_{J′}` is unchanged when
it is preceded by the passage `(ι^* ⊗ ι^*) c (ι ⊗ ι)` of `J′` through itself (commutative). -/
theorem conjPairs_laws {r : ℕ} {ι : Matrix (stringWire d (pairWord true)) (Fin r) ℂ} (hι : ιᴴ * ι = 1)
    (hp : ι * ιᴴ = pairLoopsProj d true) {ρ : ℝ} (hρ : 0 < ρ)
    (hG : pairsMulCut d true * (pairsMulCut d true)ᴴ = (ρ : ℂ) • pairLoopsProj d true) :
    SpecialDaggerFrobeniusMatrix ((((Real.sqrt ρ : ℝ) : ℂ))⁻¹ • conjPairsMul₀ d ι)
        (((Real.sqrt ρ : ℝ) : ℂ) • pairsUnit₀ d true ι) 1 ∧
      ((((Real.sqrt ρ : ℝ) : ℂ))⁻¹ • conjPairsMul₀ d ι) * ((((Real.sqrt ρ : ℝ) : ℂ))⁻¹ • conjPairsMul₀ d ι)ᴴ = 1 ∧
      ((((Real.sqrt ρ : ℝ) : ℂ))⁻¹ • conjPairsMul₀ d ι) *
          ((ιᴴ ⊗ₖ ιᴴ) * stringCross d (pairWord true) (pairWord true) * (ι ⊗ₖ ι)) =
        (((Real.sqrt ρ : ℝ) : ℂ))⁻¹ • conjPairsMul₀ d ι := by
  have hι' := entryConj_iso_of hι
  have hp' := entryConj_proj_of hp
  have hg : pairsMul₀ d true (entryConj ι) * (pairsMul₀ d true (entryConj ι))ᴴ = (ρ : ℂ) • 1 := by
    rw [pairsMul₀_gram_eq hι' hp', hG, Matrix.mul_smul, Matrix.smul_mul,
      show (entryConj ι)ᴴ * pairLoopsProj d true = (entryConj ι)ᴴ by
        rw [← hp', ← Matrix.mul_assoc, hι', Matrix.one_mul], hι']
  have hL := pairs_laws (hι := hι') (hp := hp') (hc := hρ) (hg := hg)
  have hLc := specialDaggerFrobenius_entryConj hL
  rw [entryConj_one, entryConj_ofReal_smul, entryConj_smul, ← conjPairsMul₀_eq, ← pairsUnit₀_conj_eq] at hLc
  have hs : star ((((Real.sqrt ρ : ℝ) : ℂ))⁻¹) = (((Real.sqrt ρ : ℝ) : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [hs] at hLc
  refine ⟨hLc, hLc.special, ?_⟩
  have hx := pairsMul₀_cross_smul d true hι' hp' (((Real.sqrt ρ : ℝ) : ℂ))⁻¹
  have hx' := congrArg entryConj hx
  rw [entryConj_mul, entryConj_smul, hs, ← conjPairsMul₀_eq, entryConj_mul, entryConj_mul, entryConj_kronecker,
    entryConj_conjTranspose, entryConj_entryConj, Matrix.mul_assoc (ιᴴ ⊗ₖ ιᴴ), entryConj_kronecker,
    entryConj_entryConj, pairCross_entryConj_on_pairs hι hp] at hx'
  rw [← Matrix.mul_assoc (ιᴴ ⊗ₖ ιᴴ)] at hx'
  exact hx'

end SymPlGH.Paper.Section15Steps
