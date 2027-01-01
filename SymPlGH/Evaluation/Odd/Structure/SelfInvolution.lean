module

public import SymPlGH.Evaluation.Odd.Structure.SelfBraids
public import SymPlGH.Problem.Masked.MaskedClassRegularSite

/-!
# The self-passage of each outer code is an involution (Lemma 13.12, Theorem 15.11)

Lemma 13.12 (involutivity: an actual unitary with both unit flips and
`Y Δ = Δ` satisfies `Y² = I`) applied to the self-passage of an outer code (Theorem 15.11: its unit flips, `R Δ = Δ`,
and `R` applied again).

At the fine palette of a support pair, the self-passage `R` of each outer code satisfies `R R = 1` and
`Rᴴ = R`: the native regular site of the class chart (`PlacedMaskedHadamardForm.nonempty_paidClassRegularSite` of
the library, read in an exact extension with the square roots of `|S|`, `|T|`)
carries exactly these laws for the code seed whose exchange is `R` read on two-letter words. This is
the symmetry assumed for the codes of the frame algebra (Section 13, opposite passages inverse, at
equal codes).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {q : ℕ}

/-- **(Theorem 15.11) for the outer codes** at the fine palette of a support pair: the self-passage of each
outer code is involutive and self-adjoint. -/
theorem SupportFinePalette.selfPassage_involutive {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) :
    (let V := restrictBetweenCurrentCharts CR.classInclusion CR.classInclusion CR.neutralPassage
     V * V = 1 ∧ Vᴴ = V) ∧
    (let V := restrictBetweenCurrentCharts CL.classInclusion CL.classInclusion CL.neutralPassage
     V * V = 1 ∧ Vᴴ = V) := by
  obtain ⟨Q, R, core, hadamard, common, periodic, M, power, edge, left, right, conj, keep, finite, sLive,
    tLive, _, _, _, _, maskR, placedMaskR, readMaskR, _, _, _, _, maskL, placedMaskL, readMaskL, _, _, _,
    _⟩ := X
  subst core
  have periodicT : ∀ a b, Q.transpose.block a b ^ R.transpose.leftOrder = 1 := by
    intro a b
    change Q.block b a ^ R.rightOrder = 1
    rw [common]
    exact periodic b a
  have embedTorsion (a b : Fin q) : Q.field.complexEmbedding (Q.block a b) ^ R.leftOrder = 1 := by
    rw [← map_pow, periodic, map_one]
  have finiteT {n : ℕ} (word : Fin n → Bool) : (ResidueBoundaryGadget.rays R.transpose word).Finite :=
    ResidueBoundaryGadget.finite_rays_transpose R (fun i => !word i) word
      (fun i => (Bool.not_not (word i)).symm) (finite _)
  have commonT : R.transpose.rightOrder = R.transpose.leftOrder := common.symm
  have embedTorsionT (a b : Fin q) :
      Q.transpose.field.complexEmbedding (Q.transpose.block a b) ^ R.transpose.leftOrder = 1 := by
    rw [← map_pow, periodicT, map_one]
  let maskT := placedMaskL.swapShores
  obtain ⟨A₀⟩ := nonempty_placedMaskedHadamardForm (R := R) Q.field.complexEmbedding embedTorsion
    hadamard common maskR placedMaskR S sLive readMaskR (finite _) (finite _)
  obtain ⟨B₀⟩ := nonempty_placedMaskedHadamardForm (R := R.transpose) Q.transpose.field.complexEmbedding
    embedTorsionT hadamard.transpose commonT maskL maskT T tLive readMaskL (finiteT _) (finiteT _)
  let A : PlacedMaskedHadamardForm R Q.field.complexEmbedding S :=
    ⟨CR, FR, A₀.classMean, A₀.classSupport, A₀.charged⟩
  let B : PlacedMaskedHadamardForm R.transpose Q.transpose.field.complexEmbedding T :=
    ⟨CL, FL, B₀.classMean, B₀.classSupport, B₀.charged⟩
  obtain ⟨GA⟩ := A.nonempty_placedNeutralClassRectangle common periodic hadamard
  obtain ⟨SA⟩ := GA.nonempty_classSelfPassage_of_frt A hadamard M edge left right (finite _)
  obtain ⟨GB⟩ := B.nonempty_placedNeutralClassRectangle commonT periodicT hadamard.transpose
  obtain ⟨SB⟩ := GB.nonempty_classSelfPassage_of_frt B hadamard.transpose M.swapShores
    (fun a b => edge b a) right left (finiteT _)
  obtain ⟨GA⟩ := A.nonempty_placedNeutralClassRectangle common periodic hadamard
  obtain ⟨SA⟩ := GA.nonempty_classSelfPassage_of_frt A hadamard M edge left right (finite _)
  obtain ⟨GB⟩ := B.nonempty_placedNeutralClassRectangle commonT periodicT hadamard.transpose
  obtain ⟨SB⟩ := GB.nonempty_classSelfPassage_of_frt B hadamard.transpose M.swapShores
    (fun a b => edge b a) right left (finiteT _)
  obtain ⟨E, ext, exactQbar, ⟨conjE, conjRead⟩, roots⟩ := Q.field.exists_conjugateExtension_sqrtThrough q
  let lift := ext.toRingHom
  have keep_e (z : Q.field.K) : E.complexEmbedding (lift z) = Q.field.complexEmbedding z :=
    congrArg SymPlGH.Bridge.qbarComplexEmbedding (exactQbar z)
  obtain ⟨r, rRead⟩ := roots S.card (by simpa only [Fintype.card_fin] using Finset.card_le_univ S)
  obtain ⟨l, lRead⟩ := roots T.card (by simpa only [Fintype.card_fin] using Finset.card_le_univ T)
  obtain ⟨siteR⟩ := A.nonempty_paidClassRegularSite SA common periodic hadamard M edge left right
    (finite _) (finite _) placedMaskR readMaskR lift keep_e conjE conjRead r rRead
  obtain ⟨siteL⟩ := B.nonempty_paidClassRegularSite SB commonT periodicT hadamard.transpose M.swapShores
    (fun a b => edge b a) right left (finiteT _) (finiteT _) maskT readMaskL lift keep_e conjE conjRead l lRead
  have laws {I : Type} [Fintype I] [DecidableEq I] (p : I) (V : Matrix (I × I) (I × I) ℂ)
      (square : (ordinaryCodeSeed p V).exchange * (ordinaryCodeSeed p V).exchange = 1)
      (self : (ordinaryCodeSeed p V).exchangeᴴ = (ordinaryCodeSeed p V).exchange) :
      V * V = 1 ∧ Vᴴ = V := by
    let e := finTwoArrowEquiv I
    have hs : (V * V).submatrix e e = 1 := by
      rw [← Matrix.submatrix_mul_equiv V V e e e]
      exact square
    have ha : Vᴴ.submatrix e e = V.submatrix e e := by
      rw [← Matrix.conjTranspose_submatrix V e e]
      exact self
    constructor
    · have := congrArg (fun M => M.submatrix e.symm e.symm) hs
      simpa [Matrix.submatrix_submatrix, Matrix.submatrix_one_equiv] using this
    · have := congrArg (fun M => M.submatrix e.symm e.symm) ha
      simpa [Matrix.submatrix_submatrix] using this
  exact ⟨laws _ _ siteR.square siteR.self, laws _ _ siteL.square siteL.self⟩

end SymPlGH.TwoSorted

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

end SymPlGH.Evaluation.Odd
