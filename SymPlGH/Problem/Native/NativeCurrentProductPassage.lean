module

public import SymPlGH.Problem.Native.NativeCarriedProduct

/-!
# The opposite square of the current product

The intermediate physical source is the same in the two mixed
cables. Its resolution identity gives the ambient product square,
which restricts to the three actual current charts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "H" => I × I
local notation "μ" => (matrixHostProductMatrix : Matrix H (H × H) ℂ)

/-- The exact opposite-passage product equation in the three
occupied native charts, with the intermediate path kept fixed. -/
theorem carriedCurrentProduct_opposite
    (a₀ : Atom) (V W : Matrix I I ℂ) (p : Equiv.Perm Atom)
    (vi : Vᴴ * V = 1) (vc : V * Vᴴ = 1) (wi : Wᴴ * W = 1) (wc : W * Wᴴ = 1)
    (permutes : ∀ a, W * C.split.codeAtom a * Wᴴ = C.split.codeAtom (p a))
    (A B E : Matrix (I × D) (D × I) ℂ)
    (middle : ∀ k m, (∑ j, passageBlock B k j * passageBlock B m j) = if k = m then 1 else 0)
    (first second target : Matrix (Atom × D) (D × Atom) ℂ)
    (firstChart : ∀ a b, passageBlock (mixedProbePassage A B) a b * C.carriedAtomProbeChart V a₀ =
      C.carriedAtomProbeChart V a₀ * passageBlock first a b)
    (secondChart : ∀ a b, passageBlock (mixedProbePassage B E) a b * C.carriedAtomProbeChart W a₀ =
      C.carriedAtomProbeChart W a₀ * passageBlock second a b)
    (output_chart : ∀ a b, passageBlock (mixedProbePassage A E) a b * C.carriedAtomProbeChart (V * W) a₀ =
      C.carriedAtomProbeChart (V * W) a₀ * passageBlock target a b) :
    target * ((1 : Matrix D D ℂ) ⊗ₖ permutedAtomProduct p) =
      (permutedAtomProduct p ⊗ₖ (1 : Matrix D D ℂ)) * successiveCarrierPassage first second := by
  let L := C.carriedAtomProbeChart (V * W) a₀
  let q := C.codeAtomLength a₀
  have outputIso : Lᴴ * L = 1 := by
    apply C.carriedAtomProbeChart_isometry
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Wᴴ, ← Matrix.mul_assoc Vᴴ V, vi, Matrix.one_mul, wi]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc V, ← Matrix.mul_assoc W Wᴴ, wc, Matrix.one_mul, vc]
  have natural := matrixHostProduct_naturalOf_mixedProbe A B E middle
  have scaled :
      mixedProbePassage A E * ((1 : Matrix D D ℂ) ⊗ₖ (q • μ)) =
        ((q • μ) ⊗ₖ (1 : Matrix D D ℂ)) *
          successiveCarrierPassage (mixedProbePassage A B) (mixedProbePassage B E) := by
    simpa only [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
      using congrArg (q • ·) natural
  exact matrixCarrierNaturality_of_chart _ _ _ _ (q • μ) (permutedAtomProduct p)
    (C.carriedAtomProbeChart V a₀ ⊗ₖ C.carriedAtomProbeChart W a₀) L outputIso scaled
    (C.carriedCurrentProduct_coordinates a₀ V W p wi permutes)
    (successiveCarrierPassage_hostChart_slide _ _ _ _ _ _ firstChart secondChart) output_chart

end SymPlGH.TwoSorted.NativeUniformCodeModel
