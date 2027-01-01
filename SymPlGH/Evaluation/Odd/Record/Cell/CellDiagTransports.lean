module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagLiteral
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The sub-code on the transported copies of a code over the pins (Lemma 15.17)

Lemma 15.17 (the opening is the sum over the position pairs of its transported lifts: one copy),
Lemma 15.17 (the pin passages cancel), Lemma 15.17.

On pins `Tp` times fibres `W`, the transports `τ t : Fin k → W` place a copy of a code `(m₀, η₀)` on `Fin k` in the
fibre of every pin (`pinTransportAt τ t`); their sum is `pinTransportSum τ`, and the pin-summed copy is
`r^(-1/2) pinTransportSum τ`.

* If the product of the code on `Tp × W` carries a copy at `t` times the summed copies to the copy at `t` of the
  product `m₀` (`m (pinTransportAt τ t ⊗ pinTransportSum τ) = pinTransportAt τ t m₀`) and its unit is the summed
  copies of `η₀`, the product
  and the unit read through the pin-summed copy are `r^(-1/2) m₀` and `r^(1/2) η₀` (`pinSumCopy_compress_mul`,
  `pinSumCopy_compress_unit`): rescaled by `κ = r^(1/2)` they are the code on `Fin k`, so special dagger Frobenius
  with identity `1` (`pinSumCopy_frob`); and the copies lie in the range of the code (`pinSumCopy_range_of_mul`).
* A half-passage `letterMat c R` through a letter passes an isometry `Dm` literally when the reading `R` carries `Dm`
  to the copy at the source pin on the support of each block of the magic passage `c` (`LiteralOnBlocks`,
  `letterMat_literal`).
* The data of the sub-code on the pin-summed copy follow (`CellDiagData.ofTransports`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
  Word
open scoped Kronecker

section Transports

variable {Tp W : Type} [Fintype Tp] [DecidableEq Tp] [Fintype W] [DecidableEq W] {k : ℕ}

/-- **The copy at a pin**: the transport `τ t` in the fibre of the pin `t`. -/
def pinTransportAt (τ : Tp → Matrix W (Fin k) ℂ) (t : Tp) : Matrix (Tp × W) (Fin k) ℂ :=
  Matrix.of fun p a => if p.1 = t then τ t p.2 a else 0

/-- **The summed copies** `Σ_t e_t ⊗ τ_t`. -/
def pinTransportSum (τ : Tp → Matrix W (Fin k) ℂ) : Matrix (Tp × W) (Fin k) ℂ :=
  Matrix.of fun p a => τ p.1 p.2 a

/-- The pin transport sum is the sum of the transports at the pins. -/
theorem pinTransportSum_eq_sum (τ : Tp → Matrix W (Fin k) ℂ) : pinTransportSum τ = ∑ t, pinTransportAt τ t := by
  ext ⟨t, w⟩ a
  simp [pinTransportSum, pinTransportAt, Matrix.sum_apply]

/-- The pin-summed copy is the pin sum scale times the pin transport sum. -/
theorem pinSumCopy_eq (τ : Tp → Matrix W (Fin k) ℂ) : pinSumCopy τ = pinSumScale Tp • pinTransportSum τ := by
  ext p a
  simp [pinSumCopy, pinTransportSum]

/-- The pin sum scale is nonzero. -/
theorem pinSumScale_ne_zero [Nonempty Tp] : pinSumScale Tp ≠ 0 := by
  have hr : (0 : ℝ) < Fintype.card Tp := Nat.cast_pos.mpr Fintype.card_pos
  have hs : Real.sqrt (Fintype.card Tp) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  simp only [pinSumScale, ne_eq, inv_eq_zero, Complex.ofReal_eq_zero]
  exact hs

/-- The pin transport sum is the inverse scale times the pin-summed copy. -/
theorem pinTransportSum_eq_smul [Nonempty Tp] (τ : Tp → Matrix W (Fin k) ℂ) :
    pinTransportSum τ = (pinSumScale Tp)⁻¹ • pinSumCopy τ := by
  rw [pinSumCopy_eq, smul_smul, inv_mul_cancel₀ pinSumScale_ne_zero, one_smul]

/-- The summed copies times themselves: the sum over the pins of the copy at the pin times the summed copies. -/
theorem pinTransportSum_kronecker (τ : Tp → Matrix W (Fin k) ℂ) :
    pinTransportSum τ ⊗ₖ pinTransportSum τ = ∑ t, pinTransportAt τ t ⊗ₖ pinTransportSum τ := by
  ext ⟨⟨t₁, w₁⟩, ⟨t₂, w₂⟩⟩ ⟨a, b⟩
  simp [pinTransportSum, pinTransportAt, Matrix.sum_apply]

/-- **The product read through the pin-summed copy** is `r^(-1/2) m₀` when the product carries a copy at a pin times
the summed copies to the copy at the pin of `m₀`. -/
theorem pinSumCopy_compress_mul [Nonempty Tp] (τ : Tp → Matrix W (Fin k) ℂ) (hτ : ∀ t, (τ t)ᴴ * τ t = 1)
    (m : Matrix (Tp × W) ((Tp × W) × (Tp × W)) ℂ) (m₀ : Matrix (Fin k) (Fin k × Fin k) ℂ)
    (hmul : ∀ t, m * (pinTransportAt τ t ⊗ₖ pinTransportSum τ) = pinTransportAt τ t * m₀) :
    (pinSumCopy τ)ᴴ * m * (pinSumCopy τ ⊗ₖ pinSumCopy τ) = pinSumScale Tp • m₀ := by
  have hiso := pinSumCopy_iso τ hτ
  have hs : pinSumScale Tp ≠ 0 := pinSumScale_ne_zero
  have e1 : m * (pinTransportSum τ ⊗ₖ pinTransportSum τ) = pinTransportSum τ * m₀ := by
    rw [pinTransportSum_kronecker, Matrix.mul_sum, Finset.sum_congr rfl fun t _ => hmul t, ← Matrix.sum_mul,
      ← pinTransportSum_eq_sum]
  have e2 : pinSumCopy τ ⊗ₖ pinSumCopy τ =
      (pinSumScale Tp * pinSumScale Tp) • (pinTransportSum τ ⊗ₖ pinTransportSum τ) := by
    rw [pinSumCopy_eq, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  rw [Matrix.mul_assoc, e2, Matrix.mul_smul, e1, pinTransportSum_eq_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, ← Matrix.mul_assoc, hiso, Matrix.one_mul, smul_smul]
  first | refine congrArg (fun t => t • _) ?_ | congr 1
  field_simp

/-- **The unit read through the pin-summed copy** is `r^(1/2) η₀` when the unit is the summed copies of `η₀`. -/
theorem pinSumCopy_compress_unit [Nonempty Tp] (τ : Tp → Matrix W (Fin k) ℂ) (hτ : ∀ t, (τ t)ᴴ * τ t = 1)
    (η : Matrix (Tp × W) Unit ℂ) (η₀ : Matrix (Fin k) Unit ℂ) (hη : η = pinTransportSum τ * η₀) :
    (pinSumCopy τ)ᴴ * η = (pinSumScale Tp)⁻¹ • η₀ := by
  rw [hη, pinTransportSum_eq_smul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, pinSumCopy_iso τ hτ,
    Matrix.one_mul]

/-- **The code read through the pin-summed copy and rescaled by `κ = r^(1/2)` is the code on `Fin k`**: special
dagger Frobenius with identity `1`. -/
theorem pinSumCopy_frob [Nonempty Tp] (τ : Tp → Matrix W (Fin k) ℂ) (hτ : ∀ t, (τ t)ᴴ * τ t = 1)
    (m : Matrix (Tp × W) ((Tp × W) × (Tp × W)) ℂ) (η : Matrix (Tp × W) Unit ℂ)
    (m₀ : Matrix (Fin k) (Fin k × Fin k) ℂ) (η₀ : Matrix (Fin k) Unit ℂ)
    (hmul : ∀ t, m * (pinTransportAt τ t ⊗ₖ pinTransportSum τ) = pinTransportAt τ t * m₀)
    (hη : η = pinTransportSum τ * η₀)
    (h₀ : SpecialDaggerFrobeniusMatrix m₀ η₀ 1) :
    SpecialDaggerFrobeniusMatrix ((pinSumScale Tp)⁻¹ • ((pinSumCopy τ)ᴴ * m * (pinSumCopy τ ⊗ₖ pinSumCopy τ)))
      ((pinSumScale Tp)⁻¹⁻¹ • ((pinSumCopy τ)ᴴ * η)) 1 := by
  have hs : pinSumScale Tp ≠ 0 := pinSumScale_ne_zero
  rw [pinSumCopy_compress_mul τ hτ m m₀ hmul, pinSumCopy_compress_unit τ hτ η η₀ hη, smul_smul, smul_smul,
    inv_mul_cancel₀ hs, inv_inv, mul_inv_cancel₀ hs, one_smul, one_smul]
  exact h₀

/-- **The copies lie in the range of the code**: a product with `P m = m` carrying the copy at each pin times the
summed copies to the copy of `m₀`, with `m₀` right unital, keeps the pin-summed copy in the range of `P`. -/
theorem pinSumCopy_range_of_mul (τ : Tp → Matrix W (Fin k) ℂ) (P : Matrix (Tp × W) (Tp × W) ℂ)
    (m : Matrix (Tp × W) ((Tp × W) × (Tp × W)) ℂ) (m₀ : Matrix (Fin k) (Fin k × Fin k) ℂ)
    (η₀ : Matrix (Fin k) Unit ℂ) (hPm : P * m = m)
    (hmul : ∀ t, m * (pinTransportAt τ t ⊗ₖ pinTransportSum τ) = pinTransportAt τ t * m₀)
    (hunit : m₀ * insertRightUnit η₀ = 1) : P * pinSumCopy τ = pinSumCopy τ := by
  have ht : ∀ t, P * pinTransportAt τ t = pinTransportAt τ t := fun t => by
    have e : pinTransportAt τ t = m * (pinTransportAt τ t ⊗ₖ pinTransportSum τ) * insertRightUnit η₀ := by
      rw [hmul, Matrix.mul_assoc, hunit, Matrix.mul_one]
    rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPm]
  rw [pinSumCopy_eq, Matrix.mul_smul, pinTransportSum_eq_sum, Matrix.mul_sum, Finset.sum_congr rfl fun t _ => ht t]

/-- The pin sum scale is algebraic. -/
theorem pinSumScale_algebraic : IsAlgebraic ℚ (pinSumScale Tp) := by
  have h : IsAlgebraic ℚ (((Real.sqrt (Fintype.card Tp : ℝ)) : ℝ) : ℂ) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ((Fintype.card Tp : ℕ) : ℚ), ?_, ?_⟩
    · intro h
      have := congrArg Polynomial.natDegree h
      rw [Polynomial.natDegree_X_pow_sub_C] at this
      simp at this
    · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, Rat.cast_natCast]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      simp
  exact h.inv

/-- The pin-summed copy of algebraic transports has algebraic entries. -/
theorem pinSumCopy_algebraic (τ : Tp → Matrix W (Fin k) ℂ) (hτ : ∀ t w a, IsAlgebraic ℚ (τ t w a)) :
    ∀ p a, IsAlgebraic ℚ (pinSumCopy τ p a) := fun p a => by
  simp only [pinSumCopy, Matrix.of_apply]
  exact pinSumScale_algebraic.mul (hτ p.1 p.2 a)

end Transports

/-! ### Literal passage of a half-passage on the support of the blocks -/

section Blocks

variable {A X Y : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {k : ℕ}

end Blocks

/-! ### The data of the sub-code on the transported copies of a code of the cell -/

namespace RNatCell

open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.Lp Notation.LObjY Notation.AlphY Notation.CBaseY Notation.YB Notation.ExtCY_2 Notation.RngY
  Notation.BWY Notation.PBY Notation.FRY Notation.CPmagic

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U} (Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom) (k : ℕ)

variable {Y K Pw k}

variable (K) in
/-- The pin-summed copy of transports into the fibres of the code, in the coordinates of the code. -/
def diagCopy (τ : S.outer.Tup (Fine.lastTwo Y.O.sort) → Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fin k) ℂ) :
    Matrix K.code.H (Fin k) ℂ :=
  pinSumCopy τ

variable (K) in
/-- The copy at a pin of transports into the fibres of the code, in the coordinates of the code. -/
def diagCopyAt (τ : S.outer.Tup (Fine.lastTwo Y.O.sort) → Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fin k) ℂ)
    (t : S.outer.Tup (Fine.lastTwo Y.O.sort)) : Matrix K.code.H (Fin k) ℂ :=
  pinTransportAt τ t

variable (K) in
/-- The summed copies of transports into the fibres of the code, in the coordinates of the code. -/
def diagCopySum (τ : S.outer.Tup (Fine.lastTwo Y.O.sort) → Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fin k) ℂ) :
    Matrix K.code.H (Fin k) ℂ :=
  pinTransportSum τ

/-- **The data of the sub-code on the transported copies of a code of the cell** (Lemma 15.17): transports `τ t`
(isometries with algebraic entries) of a code `(m₀, η₀)` on `Fin k` (special dagger
Frobenius with identity `1`) into the fibres of the pins, with the product of the code carrying a copy times the summed
copies to the copy of `m₀` and the unit of the code the summed copies of `η₀`; the scale `r^(1/2)` in the field; the
half-passages through the letters passing the pin-summed copy literally; the adjoint passages of the outer codes
keeping its range, its opened range a member natural for the outer codes. The isometry is the
pin-summed copy, `κ = r^(1/2)`. -/
def CellDiagData.ofTransports [Nonempty (S.outer.Tup (Fine.lastTwo Y.O.sort))]
    (τ : S.outer.Tup (Fine.lastTwo Y.O.sort) → Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fin k) ℂ)
    (hτ : ∀ t, (τ t)ᴴ * τ t = 1) (hτa : ∀ t w a, IsAlgebraic ℚ (τ t w a))
    (m₀ : Matrix (Fin k) (Fin k × Fin k) ℂ) (η₀ : Matrix (Fin k) Unit ℂ) (h₀ : SpecialDaggerFrobeniusMatrix m₀ η₀ 1)
    (hmul : ∀ t, K.code.m * (diagCopyAt K τ t ⊗ₖ diagCopySum K τ) = diagCopyAt K τ t * m₀)
    (hη : K.code.η = diagCopySum K τ * η₀)
    (hκ : ∃ t : D.presentation.field.K, t ≠ 0 ∧
      D.presentation.field.complexEmbedding t = (pinSumScale (S.outer.Tup (Fine.lastTwo Y.O.sort)))⁻¹)
    (hlit : ∀ b, letterTc Y K Pw b * (diagCopy K τ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ diagCopy K τ) * swapPass (Fin q) k)
    (mixKeep : ∀ o, (oldMix S K.code (keptWord Y U) K.emb o)ᴴ *
        ((diagCopy K τ * (diagCopy K τ)ᴴ) ⊗ₖ (1 : Matrix (S.outer.X o) (S.outer.X o) ℂ)) =
      ((1 : Matrix (S.outer.X o) (S.outer.X o) ℂ) ⊗ₖ (diagCopy K τ * (diagCopy K τ)ᴴ)) *
        (oldMix S K.code (keptWord Y U) K.emb o)ᴴ)
    (full : K.emb * (diagCopy K τ * (diagCopy K τ)ᴴ) * K.embᴴ ∈ (Lp).currentCodeMapBank
      (shores (openedKeptWord D period (keptWord Y U))) (shores (openedKeptWord D period (keptWord Y U)))
      (currents (openedKeptWord D period (keptWord Y U))) (currents (openedKeptWord D period (keptWord Y U)))
      (openedKeptChart S (keptWord Y U)) (openedKeptChart S (keptWord Y U)))
    (oldQ : Carrier.Hom (oldCarrier S (keptWord Y U)) (oldCarrier S (keptWord Y U))
      (K.emb * (diagCopy K τ * (diagCopy K τ)ᴴ) * K.embᴴ)) :
    CellDiagData Y K Pw k :=
  CellDiagData.ofLiteral (diagCopy K τ) (pinSumCopy_iso τ hτ) (pinSumCopy_algebraic τ hτa)
    (pinSumCopy_range_of_mul τ K.code.P K.code.m m₀ η₀ K.code.supp.output hmul h₀.rightUnit)
    (pinSumScale (S.outer.Tup (Fine.lastTwo Y.O.sort)))⁻¹ hκ
    (pinSumCopy_frob τ hτ K.code.m K.code.η m₀ η₀ hmul hη h₀) hlit mixKeep full oldQ

end RNatCell

end SymPlGH.Evaluation.Odd.Record
