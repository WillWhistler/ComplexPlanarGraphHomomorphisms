module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The pin-summed copy of a code passing literally (Lemma 15.17)

Lemma 15.17 (the opening is the sum over the position pairs of its transported lifts),
Lemma 15.17 (the pin passages cancel), Lemma 15.17.

For a code on pins `Tp` times fibres `W` and transports `τ t : Fin k → W` (isometries into the fibre at `t`):

* the pin-summed copy `pinSumCopy τ = r^(-1/2) Σ_t e_t ⊗ τ_t` is an isometry (`pinSumCopy_iso`) and lies in the range of
  a projection that is block diagonal over the pins and fixes each `τ t` (`pinSumCopy_range`);
* a passage whose blocks are `P_(t′ t) ⊗ τ_(t′←t)` with `τ_(t′←t) τ_t = τ_t′` (transport consistency) and
  `Σ_t P_(t′ t) = 1` passes the pin-summed copy literally (`pinSumCopy_literal`);
* a passage keeping a projection `P`, isometric on it, passing an isometry `Dm` into its range literally keeps
  `Dm Dmᴴ` (`keep_of_literal`);
so the data of the sub-code on the pin-summed copy are given with the literal passage in place of the kept range
(`CellDiagData.ofLiteral`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
  Word
open scoped Kronecker

section Literal

variable {Y H : Type} [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H] {k : ℕ}

/-- The literal passage of `Fin k` past `Y`: the swap of the two factors. -/
def swapPass (Y : Type) [DecidableEq Y] (k : ℕ) : Matrix (Y × Fin k) (Fin k × Y) ℂ :=
  Matrix.of fun p p' => if p.1 = p'.2 ∧ p.2 = p'.1 then 1 else 0

/-- The swap passage is a coisometry. -/
theorem swapPass_mul_adj : swapPass Y k * (swapPass Y k)ᴴ = 1 := by
  ext ⟨y, a⟩ ⟨y', a'⟩
  simp only [swapPass, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  by_cases h1 : y = y'
  · by_cases h2 : a = a'
    · subst h1 h2; simp
    · subst h1
      have h2' : ¬a' = a := fun h => h2 h.symm
      simp [h2, h2']
  · have h1' : ¬y' = y := fun h => h1 h.symm
    simp [h1, h1']

/-- **A passage passing an isometry into the range it keeps literally keeps its range**: for `T (P ⊗ 1) =
(1 ⊗ P) T`, `Tᴴ T (P ⊗ 1) = P ⊗ 1`, `P Dm = Dm`, `Pᴴ = P` and `T (Dm ⊗ 1) = (1 ⊗ Dm) S` with `S` the swap,
`T (Dm Dmᴴ ⊗ 1) = (1 ⊗ Dm Dmᴴ) T`. -/
theorem keep_of_literal (T : Matrix (Y × H) (H × Y) ℂ) (P : Matrix H H ℂ) (Dm : Matrix H (Fin k) ℂ)
    (hP : Pᴴ = P) (hPD : P * Dm = Dm)
    (support : T * (P ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ P) * T)
    (isoOn : Tᴴ * T * (P ⊗ₖ (1 : Matrix Y Y ℂ)) = P ⊗ₖ (1 : Matrix Y Y ℂ))
    (hlit : T * (Dm ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ Dm) * swapPass Y k) :
    T * ((Dm * Dmᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ (Dm * Dmᴴ)) * T := by
  have hDP : Dmᴴ * P = Dmᴴ := by
    have e := congrArg conjTranspose hPD
    rwa [conjTranspose_mul, hP] at e
  have adj : (Dmᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * Tᴴ = (swapPass Y k)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Dmᴴ) := by
    have e := congrArg conjTranspose hlit
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] using e
  have r : (Dmᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) = (Dmᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (Tᴴ * T * (P ⊗ₖ (1 : Matrix Y Y ℂ))) := by
    rw [isoOn, ← Matrix.mul_kronecker_mul, hDP, Matrix.mul_one]
  calc T * ((Dm * Dmᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))
      = T * (Dm ⊗ₖ (1 : Matrix Y Y ℂ)) * (Dmᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ Dm) * (swapPass Y k * (swapPass Y k)ᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ Dmᴴ) * T *
          (P ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [hlit]
        conv_lhs => rw [r]
        simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_assoc (((1 : Matrix Y Y ℂ) ⊗ₖ Dm) * swapPass Y k) (Dmᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) Tᴴ, adj]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ (Dm * Dmᴴ)) * T := by
        rw [swapPass_mul_adj, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc _ T,
          support, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc Dm, hDP]

end Literal

/-! ### The pin-summed copy -/

section PinDiag

variable {Tp W Y : Type} [Fintype Tp] [DecidableEq Tp] [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]
  {k : ℕ}

/-- The scale `r^(-1/2)` of the pin-summed copy, `r` the number of pins. -/
def pinSumScale (Tp : Type) [Fintype Tp] : ℂ := (((Real.sqrt (Fintype.card Tp) : ℝ) : ℂ))⁻¹

/-- The pin sum scale satisfies `|s|² · |Tp| = 1`. -/
theorem pinSumScale_sq [Nonempty Tp] : starRingEnd ℂ (pinSumScale Tp) * pinSumScale Tp * (Fintype.card Tp : ℂ) = 1 := by
  have hr : (0 : ℝ) < Fintype.card Tp := Nat.cast_pos.mpr Fintype.card_pos
  have hs : Real.sqrt (Fintype.card Tp) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hsq : Real.sqrt (Fintype.card Tp) * Real.sqrt (Fintype.card Tp) = Fintype.card Tp :=
    Real.mul_self_sqrt hr.le
  have hsC : ((Real.sqrt (Fintype.card Tp) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hsqC : ((Real.sqrt (Fintype.card Tp) : ℝ) : ℂ) * ((Real.sqrt (Fintype.card Tp) : ℝ) : ℂ) =
      (Fintype.card Tp : ℂ) := by
    rw [← Complex.ofReal_mul, hsq, Complex.ofReal_natCast]
  simp only [pinSumScale, map_inv₀, Complex.conj_ofReal]
  rw [← hsqC]
  field_simp

/-- **The pin-summed copy** `r^(-1/2) Σ_t e_t ⊗ τ_t` of transports `τ t : Fin k → W`. -/
def pinSumCopy (τ : Tp → Matrix W (Fin k) ℂ) : Matrix (Tp × W) (Fin k) ℂ :=
  Matrix.of fun p a => pinSumScale Tp * τ p.1 p.2 a

/-- **The pin-summed copy of isometries is an isometry.** -/
theorem pinSumCopy_iso [Nonempty Tp] (τ : Tp → Matrix W (Fin k) ℂ) (hτ : ∀ t, (τ t)ᴴ * τ t = 1) :
    (pinSumCopy τ)ᴴ * pinSumCopy τ = 1 := by
  ext a b
  have e : ∀ t, ∑ w, starRingEnd ℂ (τ t w a) * τ t w b = (1 : Matrix (Fin k) (Fin k) ℂ) a b := fun t => by
    rw [← hτ t, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, RCLike.star_def]
  simp only [pinSumCopy, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    RCLike.star_def, map_mul]
  calc ∑ t, ∑ w, starRingEnd ℂ (pinSumScale Tp) * starRingEnd ℂ (τ t w a) * (pinSumScale Tp * τ t w b)
      = ∑ t, starRingEnd ℂ (pinSumScale Tp) * pinSumScale Tp * ∑ w, starRingEnd ℂ (τ t w a) * τ t w b := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        ring
    _ = (1 : Matrix (Fin k) (Fin k) ℂ) a b := by
        simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        linear_combination (1 : Matrix (Fin k) (Fin k) ℂ) a b * pinSumScale_sq (Tp := Tp)

end PinDiag

/-! ### The data of the sub-code on a literally passing isometry -/

namespace RNatCell

open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.Lp Notation.LObjY Notation.AlphY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U} (Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom) (k : ℕ)

variable {Y K Pw k}

/-- **The data of a sub-code from a literal passage** (Lemma 15.17): the half-passages of the word through
the letters pass the isometry `Dm` literally (`T (Dm ⊗ 1) = (1 ⊗ Dm) S`, `S` the swap), so they keep `Dm Dmᴴ`
(`keep_of_literal`). -/
def CellDiagData.ofLiteral (Dm : Matrix K.code.H (Fin k) ℂ) (Dm_iso : Dmᴴ * Dm = 1)
    (Dm_algebraic : ∀ i a, IsAlgebraic ℚ (Dm i a)) (hPD : K.code.P * Dm = Dm) (κ : ℂ)
    (κ_field : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = κ)
    (frob : SpecialDaggerFrobeniusMatrix (κ • (Dmᴴ * K.code.m * (Dm ⊗ₖ Dm))) (κ⁻¹ • (Dmᴴ * K.code.η)) 1)
    (hlit : ∀ b, letterTc Y K Pw b * (Dm ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Dm) * swapPass (Fin q) k)
    (mixKeep : ∀ o, (oldMix S K.code (keptWord Y U) K.emb o)ᴴ *
        ((Dm * Dmᴴ) ⊗ₖ (1 : Matrix (S.outer.X o) (S.outer.X o) ℂ)) =
      ((1 : Matrix (S.outer.X o) (S.outer.X o) ℂ) ⊗ₖ (Dm * Dmᴴ)) * (oldMix S K.code (keptWord Y U) K.emb o)ᴴ)
    (full : K.emb * (Dm * Dmᴴ) * K.embᴴ ∈ (Lp).currentCodeMapBank
      (shores (openedKeptWord D period (keptWord Y U))) (shores (openedKeptWord D period (keptWord Y U)))
      (currents (openedKeptWord D period (keptWord Y U))) (currents (openedKeptWord D period (keptWord Y U)))
      (openedKeptChart S (keptWord Y U)) (openedKeptChart S (keptWord Y U)))
    (oldQ : Carrier.Hom (oldCarrier S (keptWord Y U)) (oldCarrier S (keptWord Y U)) (K.emb * (Dm * Dmᴴ) * K.embᴴ)) :
    CellDiagData Y K Pw k where
  Dm := Dm
  Dm_iso := Dm_iso
  Dm_algebraic := Dm_algebraic
  hPD := hPD
  κ := κ
  κ_field := κ_field
  frob := frob
  passKeep b := keep_of_literal (letterTc Y K Pw b) K.code.P Dm K.code.adj hPD (letterTq_support Y Pw K.he b)
    (letterTq_isoOn Y Pw K.he b) (hlit b)
  mixKeep := mixKeep
  full := full
  oldQ := oldQ

end RNatCell

end SymPlGH.Evaluation.Odd.Record
