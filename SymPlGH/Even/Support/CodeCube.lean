module

public import SymPlGH.Problem.Checkerboard.CheckerboardCurrentSourceCube
public import SymPlGH.Core.OldCarrierOppositeTransport
public import SymPlGH.Core.TwoCurrentOppositeNaturality

/-!
# The cube of a code, the strand and a current

Theorem 42.2 (the matrix product in the two charts of Section 14 cancels the passage on its
contracted rails by unitarity. Hence both charts, their comparison and its inverse intertwine the code passage),
Section 14.

For a passage `S` of a code through a site of the strand whose matrix cable cancels on paired rails and passes the
diagonal of the site, the two charts `F_l = √q μ(δ ⊗ j)` and `F_r = √q μ(j ⊗ δ)` of a current carry the cable of `S`
through the current to the successive passages of `S` and of the restricted cable (`charts_mixedBlocks`), and the own
passage `F_rᴴ F_l` of the current satisfies the cube with `S` and the restricted cable (`current_codeCube`). This
is the computation of `checkerboard_current_source_cube` with the source crossings replaced by any such passage of a
code; `cube_iff_blocks` and `cube_of_carrierBlocks` are its two block steps for a code with its own colours.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.CopyPartition SymPlGH.TwoSorted Matrix
open scoped Matrix Kronecker BigOperators

section Cube

variable {X C O : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C] [Fintype O] [DecidableEq O]

/-- The cube of a carrier through a site and a code holds exactly when its two contractions agree at each pair of
input and output labels. -/
theorem cube_iff_blocks (L : Matrix (X × C) (C × X) ℂ) (R : Matrix (X × O) (O × X) ℂ)
    (S T : Matrix (C × O) (O × C) ℂ) :
    successiveCablePassage L R * (S ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ T) * successiveCablePassage R L ↔
    ∀ (b : C) (z y : O) (x : C), (∑ p : C × O, S p (y, x) • (passageBlock L b p.1 * passageBlock R z p.2)) =
      ∑ p : O × C, T (b, z) p • (passageBlock R p.1 y * passageBlock L p.2 x) := by
  have before (i k : X) (b : C) (z y : O) (x : C) :
      (successiveCablePassage L R * (S ⊗ₖ (1 : Matrix X X ℂ))) (i, (b, z)) ((y, x), k) =
        (∑ p : C × O, S p (y, x) • (passageBlock L b p.1 * passageBlock R z p.2)) i k := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    change (∑ p : C × O, ∑ u : X, (passageBlock L b p.1 * passageBlock R z p.2) i u *
      (S p (y, x) * (1 : Matrix X X ℂ) u k)) = _
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  have after (i k : X) (b : C) (z y : O) (x : C) :
      (((1 : Matrix X X ℂ) ⊗ₖ T) * successiveCablePassage R L) (i, (b, z)) ((y, x), k) =
        (∑ p : O × C, T (b, z) p • (passageBlock R p.1 y * passageBlock L p.2 x)) i k := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    change (∑ p : O × C, ∑ u : X, ((1 : Matrix X X ℂ) i u * T (b, z) p) *
      (passageBlock R p.1 y * passageBlock L p.2 x) u k) = _
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  constructor
  · intro cube b z y x
    ext i k
    rw [← before, ← after, cube]
  · intro blocks
    ext ⟨i, b, z⟩ ⟨⟨y, x⟩, k⟩
    rw [before, after, blocks]

/-- The cube from the block identities of the successive passages of the code through the current and the site. -/
theorem cube_of_carrierBlocks (S T : Matrix (C × O) (O × C) ℂ) (own : Matrix (X × O) (O × X) ℂ)
    (opposite : Matrix (X × C) (C × X) ℂ)
    (blocks : ∀ z y : O, passageBlock (successiveCarrierPassage own T) z y * opposite =
      opposite * passageBlock (successiveCarrierPassage S own) z y) :
    successiveCablePassage opposite own * (S ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ T) * successiveCablePassage own opposite := by
  apply (cube_iff_blocks opposite own S T).mpr
  intro b z y x
  ext i k
  have left :
      (opposite * passageBlock (successiveCarrierPassage S own) z y) (i, b) (x, k) =
        (∑ p : C × O, S p (y, x) • (passageBlock opposite b p.1 * passageBlock own z p.2)) i k := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [passageBlock, successiveCarrierPassage_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Fintype.sum_prod_type, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun j _ => by ring
  have right :
      (passageBlock (successiveCarrierPassage own T) z y * opposite) (i, b) (x, k) =
        (∑ p : O × C, T (b, z) p • (passageBlock own p.1 y * passageBlock opposite p.2 x)) i k := by
    let term (h : O) (a : C) (j : X) := T (b, z) (h, a) * (own (i, h) (y, j) * opposite (j, a) (x, k))
    calc
      _ = ∑ j : X, ∑ a : C, ∑ h : O, term h a j := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp only [passageBlock, successiveCarrierPassage_apply, Finset.sum_mul, term]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun h _ => by ring
      _ = ∑ j : X, ∑ p : O × C, term p.1 p.2 j := by
        simp only [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ p : O × C, ∑ j : X, term p.1 p.2 j := Finset.sum_comm
      _ = _ := by
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
          Finset.mul_sum, term, passageBlock]
  rw [← left, ← right, blocks]

end Cube

section Charts

variable {I X O : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X]
  [Fintype O] [DecidableEq O]

/-- **The two charts of a current pass the cable of a code** (Section 14 with the code in place of the source): for a
passage `S` of the code through a site whose blocks resolve the identity on paired rails and whose cable passes the
diagonal of the site, the left chart carries the cable to `S` followed by the restricted cable, and the right chart
to the restricted cable followed by `S`. -/
theorem charts_mixedBlocks (S : Matrix (I × O) (O × I) ℂ)
    (resolve : ∀ k m : O, (∑ j, passageBlock S k j * passageBlock S m j) = if k = m then 1 else 0)
    (diag : mixedProbePassage S S * ((1 : Matrix O O ℂ) ⊗ₖ coordinateCopy) =
      (coordinateCopy ⊗ₖ (1 : Matrix O O ℂ)) * S)
    (scale : ℂ) (J : Matrix (I × I) X ℂ) (own : Matrix (X × O) (O × X) ℂ)
    (slide : ∀ z y, passageBlock (mixedProbePassage S S) z y * J = J * passageBlock own z y) :
    (∀ z y, passageBlock (mixedProbePassage S S) z y * checkerboardCurrentLeftChart scale J =
      checkerboardCurrentLeftChart scale J * passageBlock (successiveCarrierPassage S own) z y) ∧
    (∀ z y, passageBlock (mixedProbePassage S S) z y * checkerboardCurrentRightChart scale J =
      checkerboardCurrentRightChart scale J * passageBlock (successiveCarrierPassage own S) z y) := by
  let cross := mixedProbePassage S S
  let δ : Matrix (I × I) I ℂ := coordinateCopy
  let μ : Matrix (I × I) ((I × I) × (I × I)) ℂ := matrixHostProductMatrix
  have diagBlocks := (matrixCarrierNaturality_iff_block S cross δ).mp diag
  have mulBlocks := (matrixCarrierNaturality_iff_block (successiveCarrierPassage cross cross) cross μ).mp
    (matrixHostProduct_naturalOf_mixedProbe S S S resolve)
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
    have move := successiveCarrierPassage_hostChart_slide cross cross S own δ J diagBlocks slide z y
    rw [leftChart, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, mulBlocks,
      Matrix.mul_assoc, move, ← Matrix.mul_assoc]
  · intro z y
    have move := successiveCarrierPassage_hostChart_slide cross cross own S J δ slide diagBlocks z y
    rw [rightChart, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, mulBlocks,
      Matrix.mul_assoc, move, ← Matrix.mul_assoc]

/-- **The own passage of a current passes the code** (Theorem 42.2 and Section 14): the cube of the own passage
`F_rᴴ F_l`, the passage `S` of the code through a site, and the restricted cable of `S` through the current. -/
theorem current_codeCube (S : Matrix (I × O) (O × I) ℂ)
    (resolve : ∀ k m : O, (∑ j, passageBlock S k j * passageBlock S m j) = if k = m then 1 else 0)
    (diag : mixedProbePassage S S * ((1 : Matrix O O ℂ) ⊗ₖ coordinateCopy) =
      (coordinateCopy ⊗ₖ (1 : Matrix O O ℂ)) * S)
    (scale : ℂ) (J : Matrix (I × I) X ℂ) (opposite : Matrix (X × I) (I × X) ℂ)
    (pass : Matrix (X × O) (O × X) ℂ)
    (slide : ∀ z y, passageBlock (mixedProbePassage S S) z y * J = J * passageBlock pass z y)
    (rightIso : (checkerboardCurrentRightChart scale J)ᴴ * checkerboardCurrentRightChart scale J = 1)
    (chart : checkerboardCurrentRightChart scale J * opposite = checkerboardCurrentLeftChart scale J) :
    successiveCablePassage opposite pass * (S ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ S) * successiveCablePassage pass opposite := by
  apply cube_of_carrierBlocks
  obtain ⟨left, right⟩ := charts_mixedBlocks S resolve diag scale J pass slide
  intro z y
  let F := checkerboardCurrentRightChart scale J
  let A := passageBlock (successiveCarrierPassage S pass) z y
  let B := passageBlock (successiveCarrierPassage pass S) z y
  let K := passageBlock (mixedProbePassage S S) z y
  have braid : F * (B * opposite) = F * (opposite * A) := by
    have leftRead : K * checkerboardCurrentLeftChart scale J = checkerboardCurrentLeftChart scale J * A := left z y
    have rightRead : K * F = F * B := right z y
    first | rw [← Matrix.mul_assoc F, ← rightRead, Matrix.mul_assoc, chart, leftRead, ← chart, Matrix.mul_assoc] | (rw [← Matrix.mul_assoc F, ← rightRead, Matrix.mul_assoc, chart]; dsimp only; rw [leftRead, ← chart, Matrix.mul_assoc])
  have cancel := congrArg (fun M : Matrix (I × I) (I × X) ℂ => Fᴴ * M) braid
  change Fᴴ * F = 1 at rightIso
  simpa only [← Matrix.mul_assoc Fᴴ F, rightIso, Matrix.one_mul] using cancel

end Charts

end SymPlGH.Even.Support
