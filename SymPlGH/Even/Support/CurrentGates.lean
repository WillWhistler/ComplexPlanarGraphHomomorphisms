module

public import SymPlGH.Even.Support.CodeCube

/-!
# The gate square of a current on its own strand between two sources

See Section 14.

* `charts_mixedBlocks_two`: the two charts of a current carry the cable of the code at the sources `(a, b)` to the
  successive passages of `c^a` and the restricted cable, and of the restricted cable and `c^b`.
* `current_codeCube_two`: the own passage of the current satisfies the gate square `c^a → c^b`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.CopyPartition SymPlGH.TwoSorted Matrix
open scoped Matrix Kronecker BigOperators

variable {I X O : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X]
  [Fintype O] [DecidableEq O]

/-- **The two charts of a current pass the cable of a code between two sources** (Section 14): for passages
`Sa`, `Sb` of the code through a site whose blocks resolve the identity on paired rails and whose cables pass the
diagonal of the site, the left chart carries the cable `mixedProbePassage Sa Sb` to `Sa` followed by the restricted
cable, and the right chart to the restricted cable followed by `Sb`. -/
theorem charts_mixedBlocks_two (Sa Sb : Matrix (I × O) (O × I) ℂ)
    (resolveA : ∀ k m : O, (∑ j, passageBlock Sa k j * passageBlock Sa m j) = if k = m then 1 else 0)
    (resolveB : ∀ k m : O, (∑ j, passageBlock Sb k j * passageBlock Sb m j) = if k = m then 1 else 0)
    (diag_a : mixedProbePassage Sa Sa * ((1 : Matrix O O ℂ) ⊗ₖ coordinateCopy) =
      (coordinateCopy ⊗ₖ (1 : Matrix O O ℂ)) * Sa)
    (diagB : mixedProbePassage Sb Sb * ((1 : Matrix O O ℂ) ⊗ₖ coordinateCopy) =
      (coordinateCopy ⊗ₖ (1 : Matrix O O ℂ)) * Sb)
    (scale : ℂ) (J : Matrix (I × I) X ℂ) (pass : Matrix (X × O) (O × X) ℂ)
    (slide : ∀ z y, passageBlock (mixedProbePassage Sa Sb) z y * J = J * passageBlock pass z y) :
    (∀ z y, passageBlock (mixedProbePassage Sa Sb) z y * checkerboardCurrentLeftChart scale J =
      checkerboardCurrentLeftChart scale J * passageBlock (successiveCarrierPassage Sa pass) z y) ∧
    (∀ z y, passageBlock (mixedProbePassage Sa Sb) z y * checkerboardCurrentRightChart scale J =
      checkerboardCurrentRightChart scale J * passageBlock (successiveCarrierPassage pass Sb) z y) := by
  let cross := mixedProbePassage Sa Sb
  let δ : Matrix (I × I) I ℂ := coordinateCopy
  let μ : Matrix (I × I) ((I × I) × (I × I)) ℂ := matrixHostProductMatrix
  have diagBlocksA := (matrixCarrierNaturality_iff_block Sa (mixedProbePassage Sa Sa) δ).mp diag_a
  have diagBlocksB := (matrixCarrierNaturality_iff_block Sb (mixedProbePassage Sb Sb) δ).mp diagB
  have mulL := (matrixCarrierNaturality_iff_block (successiveCarrierPassage (mixedProbePassage Sa Sa) cross) cross μ).mp
    (matrixHostProduct_naturalOf_mixedProbe Sa Sa Sb resolveA)
  have mulR := (matrixCarrierNaturality_iff_block (successiveCarrierPassage cross (mixedProbePassage Sb Sb)) cross μ).mp
    (matrixHostProduct_naturalOf_mixedProbe Sa Sb Sb resolveB)
  have leftChart : checkerboardCurrentLeftChart scale J = scale • (μ * (δ ⊗ₖ J)) := by
    calc
      _ = scale • checkerboardCurrentLeftChart 1 J := by simp [checkerboardCurrentLeftChart]
      _ = _ := congrArg (scale • ·) (matrixHostProduct_coordinateCopy_left J).symm
  have rightChart : checkerboardCurrentRightChart scale J = scale • (μ * (J ⊗ₖ δ)) := by
    calc
      _ = scale • checkerboardCurrentRightChart 1 J := by simp [checkerboardCurrentRightChart]
      _ = _ := congrArg (scale • ·) (matrixHostProduct_coordinateCopy_right J).symm
  constructor
  · intro z y
    have move := successiveCarrierPassage_hostChart_slide (mixedProbePassage Sa Sa) cross Sa pass δ J diagBlocksA
      slide z y
    rw [leftChart, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, mulL,
      Matrix.mul_assoc, move, ← Matrix.mul_assoc]
  · intro z y
    have move := successiveCarrierPassage_hostChart_slide cross (mixedProbePassage Sb Sb) pass Sb J δ slide diagBlocksB
      z y
    rw [rightChart, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, mulR,
      Matrix.mul_assoc, move, ← Matrix.mul_assoc]

/-- **The own passage of a current passes the code between two sources** (Section 14, the current on its own strand):
the gate square of the own passage `F_rᴴ F_l` of a current on the path `a → b`, the passage `pass` of the code through
the current (the restriction of the cable at `(a, b)`) and the passages `Sa`, `Sb` of the code through the site. -/
theorem current_codeCube_two (Sa Sb : Matrix (I × O) (O × I) ℂ)
    (resolveA : ∀ k m : O, (∑ j, passageBlock Sa k j * passageBlock Sa m j) = if k = m then 1 else 0)
    (resolveB : ∀ k m : O, (∑ j, passageBlock Sb k j * passageBlock Sb m j) = if k = m then 1 else 0)
    (diag_a : mixedProbePassage Sa Sa * ((1 : Matrix O O ℂ) ⊗ₖ coordinateCopy) =
      (coordinateCopy ⊗ₖ (1 : Matrix O O ℂ)) * Sa)
    (diagB : mixedProbePassage Sb Sb * ((1 : Matrix O O ℂ) ⊗ₖ coordinateCopy) =
      (coordinateCopy ⊗ₖ (1 : Matrix O O ℂ)) * Sb)
    (scale : ℂ) (J : Matrix (I × I) X ℂ) (opposite : Matrix (X × I) (I × X) ℂ)
    (pass : Matrix (X × O) (O × X) ℂ)
    (slide : ∀ z y, passageBlock (mixedProbePassage Sa Sb) z y * J = J * passageBlock pass z y)
    (rightIso : (checkerboardCurrentRightChart scale J)ᴴ * checkerboardCurrentRightChart scale J = 1)
    (chart : checkerboardCurrentRightChart scale J * opposite = checkerboardCurrentLeftChart scale J) :
    successiveCablePassage opposite pass * (Sa ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ Sb) * successiveCablePassage pass opposite := by
  apply cube_of_carrierBlocks
  obtain ⟨left, right⟩ := charts_mixedBlocks_two Sa Sb resolveA resolveB diag_a diagB scale J pass slide
  intro z y
  let F := checkerboardCurrentRightChart scale J
  let A := passageBlock (successiveCarrierPassage Sa pass) z y
  let B := passageBlock (successiveCarrierPassage pass Sb) z y
  let K := passageBlock (mixedProbePassage Sa Sb) z y
  have braid : F * (B * opposite) = F * (opposite * A) := by
    have leftRead : K * checkerboardCurrentLeftChart scale J = checkerboardCurrentLeftChart scale J * A := left z y
    have rightRead : K * F = F * B := right z y
    first | rw [← Matrix.mul_assoc F, ← rightRead, Matrix.mul_assoc, chart, leftRead, ← chart, Matrix.mul_assoc] | (rw [← Matrix.mul_assoc F, ← rightRead, Matrix.mul_assoc, chart]; dsimp only; rw [leftRead, ← chart, Matrix.mul_assoc])
  have cancel := congrArg (fun M : Matrix (I × I) (I × X) ℂ => Fᴴ * M) braid
  change Fᴴ * F = 1 at rightIso
  simpa only [← Matrix.mul_assoc Fᴴ F, rightIso, Matrix.one_mul] using cancel

end SymPlGH.Even.Support
