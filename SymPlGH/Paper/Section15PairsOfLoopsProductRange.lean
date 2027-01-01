module

public import SymPlGH.Paper.Section15PairsOfLoopsShoreComm
public import SymPlGH.Paper.Section15PairsOfLoopsLaws
public import SymPlGH.Paper.Section15LoopsSwapPairs
public import SymPlGH.Paper.Section15GradeZeroKeeps

/-!
# Lemma 15.65: the product of pairs maps `J ⊗ J` into `J`, and the passage through `𝖢` keeps `J`

The product `v` of pairs maps `J ⊗ J` into `J` (Lemma 15.65: products of loops are loops and grades are added),
for `J` (`b = true`) and for `J′` (`b = false`). Read through an isometry `ι` onto `J`, the product of two vectors of
`J` is the image under `ι` of their compressed product: `v (ι ⊗ ι) = ι m₀`, `m₀ = ι^* v (ι ⊗ ι)`
(`pairsMul_iota`). The passage of the string `𝖢 𝖢` through `𝖢` keeps `J` (`stringCross_loop_keeps_pairLoops`), by
(15.keeps): the vector `𝟙` of `𝖢` is transparent for the passages of the fine classes.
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

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]

theorem pairsMul_iota_true {ι : Matrix (stringWire d (pairWord true)) Xo ℂ} (hι : ιᴴ * ι = 1)
    (hp : ι * ιᴴ = pairLoopsProj d true) :
    pairsMul d true * (ι ⊗ₖ ι) = ι * pairsMul₀ d true ι := by
  have hPi : pairLoopsProj d true * ι = ι := by rw [← hp, Matrix.mul_assoc, hι, Matrix.mul_one]
  have h := congrArg (· * (ι ⊗ₖ ι)) (pairsMul_keeps_pairLoops (d := d))
  simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPi] at h
  rw [pairsMul₀, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, Matrix.mul_assoc, h]

/-- **The product of pairs maps `J ⊗ J` into `J`** (Lemma 15.65), for `J` and for `J′`, read through an isometry
`ι` onto `J`: `v (ι ⊗ ι) = ι (ι^* v (ι ⊗ ι))`. -/
theorem pairsMul_iota (b : Bool) {ι : Matrix (stringWire d (pairWord b)) Xo ℂ} (hι : ιᴴ * ι = 1)
    (hp : ι * ιᴴ = pairLoopsProj d b) :
    pairsMul d b * (ι ⊗ₖ ι) = ι * pairsMul₀ d b ι := by
  cases b with
  | true => exact pairsMul_iota_true hι hp
  | false =>
      have h := pairsMul_iota_true (swap_iso_false hι) (swap_proj_false hp)
      rw [pairsMul₀_false_eq, loopPairSwap_pairsMul, Matrix.conjTranspose_kronecker, Matrix.mul_assoc,
        ← Matrix.mul_kronecker_mul, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, loopPairSwap_coiso, Matrix.one_mul]

/-- **The passage of `𝖢 𝖢` through `𝖢` keeps `J`** (15.keeps), for `J` and `J′`, on the whole doubled wire:
`c (E_J ⊗ 1) = (1 ⊗ E_J) c`. -/
theorem stringCross_loop_keeps_pairLoops (b : Bool) :
    stringCross d (pairWord b) (loopWord b) *
        (pairLoopsProj d b ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) =
      ((1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ) ⊗ₖ pairLoopsProj d b) *
        stringCross d (pairWord b) (loopWord b) := by
  have s := pairLoopsProj_spec d b
  exact keeps_of_transparent (stringWireA d (loopWord b)) (pairWord b) s.1 s.2.1 s.2.2.2.1 s.2.2.2.2
    (stringOnes_ne d (loopWord b)) (fun l _ => stringWireA_ones d (loopWord b) l.1)

/-- The passage of `𝖢 𝖢` through `𝖢`, read on `J`, lands in `𝖢 ⊗ J`: `(1 ⊗ ι ι^*) c (ι ⊗ 1) = c (ι ⊗ 1)`. -/
theorem stringCross_loop_iota (b : Bool) {ι : Matrix (stringWire d (pairWord b)) Xo ℂ} (hι : ιᴴ * ι = 1)
    (hp : ι * ιᴴ = pairLoopsProj d b) :
    ((1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ) ⊗ₖ (ι * ιᴴ)) *
        stringCross d (pairWord b) (loopWord b) *
        (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) =
      stringCross d (pairWord b) (loopWord b) *
        (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) := by
  have hPi : pairLoopsProj d b * ι = ι := by rw [← hp, Matrix.mul_assoc, hι, Matrix.mul_one]
  rw [hp, ← stringCross_loop_keeps_pairLoops b, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPi,
    Matrix.mul_one]

end SymPlGH.Paper.Section15Steps
