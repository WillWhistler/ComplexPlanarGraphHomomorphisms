module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionTagRank
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZTagsB
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The ranks of the tags of `A` over a pair from the corners of the diagonal units

The rank argument on `A` and the blocks of types M and Q (Lemmas 17.16 and 17.27). A refined tag
`P_g L_i R_j` of the strand is the sum over the diagonal units `e` of block `i` and `f` of block
`j` of the corners `P_g L_e R_f` (`tagA_eq_sum_corners`). When each corner is spanned at the two labels of a pair by
families of arrows of total size at most `μ`, the two fibres of the tag read in the range of `A` add up to rank at
most `μ * (B * B)` (`cutFermion_htArank_of_corners`), from the rank of a sum spanned piece by piece
(`strandConj_rank_le_sum`). The multiplicity `μ` is one when every corner is a line at no more than one label of the
pair, two when it is a line at each.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart recordZPalette recordZReading cutReadProj statePalette
  readANorm recordZPointsA PointsOrth MulCoords UnitCoords GradeFactorsA GradedMulR statePinA unitReadA RoleParity
  gradeOf)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open PlanarCounting.Statement SymPlGH.GHStatement
open scoped Matrix

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool))

open scoped Notation.Tu SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA

/-- **Arrows spanning the images under an endomorphism of the strand** at a source and a target label: `n` arrows
such that every arrow followed by the endomorphism beside the target is a combination of them. -/
def StrandSpan {Lab : Type} (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab) (T : R.w αA ⟶ R.w αA)
    (a b : Lab) (n : ℕ) : Prop :=
  ∃ x₀ : Fin n → (Pl.obj a ⟶ R.w αA ⊗ Pl.obj b), ∀ x : Pl.obj a ⟶ R.w αA ⊗ Pl.obj b,
    ∃ c : Fin n → ℂ, x ≫ (T ▷ Pl.obj b) = ∑ k, c k • x₀ k

/-- **The rank of the strand read in the range of `A` of a sum spanned piece by piece** is at most the sum of the
sizes of the spanning families. -/
theorem strandConj_rank_le_sum {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab) {ι : Type} [Fintype ι]
    (T : ι → (R.w αA ⟶ R.w αA)) {a b : Lab} (n : ι → ℕ) (h : ∀ i, StrandSpan R Pl (T i) a b (n i)) :
    ((cutReadingB pd R).fibreMor Pl (strandConj pd R (∑ i, T i)) a b).rank ≤ ∑ i, n i := by
  choose x₀ hx₀ using h
  refine (strandConj_rank_le pd R Pl (ι := Σ i, Fin (n i)) (fun ik => x₀ ik.1 ik.2) fun x => ?_).trans
    (by rw [Fintype.card_sigma]; simp)
  choose c hc using fun i => hx₀ i x
  refine ⟨fun ik => c ik.1 ik.2, ?_⟩
  rw [CategoryTheory.sum_whiskerRight, Preadditive.comp_sum, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => hc i

/-- **The ranks of a sum over the two labels of a pair** are at most `μ` times the number of pieces when each piece is
spanned at the two labels by families of total size at most `μ`. -/
theorem strandConj_pairRank_le {ι : Type} [Fintype ι] (T : ι → (R.w αA ⟶ R.w αA)) (μ : ℕ) (a c : J₀)
    (h : ∀ i, ∃ n₀ n₁ : ℕ, n₀ + n₁ ≤ μ ∧ StrandSpan R Pl (T i) (a, false) (c, false) n₀ ∧
      StrandSpan R Pl (T i) (a, false) (c, true) n₁) :
    ((cutReadingB pd R).fibreMor Pl (strandConj pd R (∑ i, T i)) (a, false) (c, false)).rank +
      ((cutReadingB pd R).fibreMor Pl (strandConj pd R (∑ i, T i)) (a, false) (c, true)).rank ≤
        μ * Fintype.card ι := by
  choose n₀ n₁ hn h₀ h₁ using h
  have e1 := strandConj_rank_le_sum pd R Pl T n₀ h₀
  have e2 := strandConj_rank_le_sum pd R Pl T n₁ h₁
  have e3 : ∑ i, n₀ i + ∑ i, n₁ i ≤ μ * Fintype.card ι := by
    rw [← Finset.sum_add_distrib, Finset.card_univ.symm, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ => hn i
  omega

variable {Pl} {D : ℕ} (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d)
    (R.w (Word.letter (none : PLetter Lf.period))) D)
  {k : ℕ} {u : Fin k → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
  {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} {ev : Fin k → ℂ}
  {r : ℕ} (bs : Fin r → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))) {cg : ℂ}
  (horth : PointsOrth R u)
  (HF : GradeFactorsA _ _ R (fun t => cg • statePinA _ _ R O₀ t))
  {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR _ _ R (fun t => cg • statePinA _ _ R O₀ t) mulIdx)
  {t₀ : Fin D} (hl : ∀ w, mulIdx t₀ w = w) (hr : ∀ w, mulIdx w t₀ = w)
  (hP0 : NeutralPin (DaggerKaroubi.monoidalDagger d) u (cg • statePinA _ _ R O₀ t₀) (Palette.mulReadA _ _ R))
  (hNunit : unitReadA _ _ R ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u = unitReadA _ _ R)

/-- **A refined tag of the strand is the sum of the corners of the diagonal units of its blocks**: `P_g L_i R_j` is
the sum over the diagonal units `e` of block `i` and `f` of block `j` of `P_g L_e R_f`. -/
theorem tagA_eq_sum_corners {B : ℕ} {f : Fin r → Fin B → Fin B → (𝟙_ _ ⟶ R.w αA)}
    (hblk : ∀ l, ∑ p, f l p p = bs l) (w : Fin (D * (r * r))) :
    Palette.tagB R O₀ bs cg w = ∑ pq : Fin B × Fin B,
      (cg • statePinA _ _ R O₀ (finProdFinEquiv.symm w).1) ≫
        Palette.lmulA _ _ R (f (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1 pq.1 pq.1) ≫
          Palette.rmulA _ _ R (f (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2 pq.2 pq.2) := by
  unfold Palette.tagB
  rw [← hblk, ← hblk, Palette.lmulA_sum, Palette.rmulA_sum, Fintype.sum_prod_type]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp]
  exact Finset.sum_comm

/-- **The tags of `A` over a pair have rank at most `μ * (B * B)`** (Lemmas 17.27 and 17.16) when every
corner `P_g L_e R_f` of diagonal units of the blocks of the tag is spanned at the two labels of the pair by families of
total size at most `μ`: the field `htArank` at `mT = B * B * μ`. -/
theorem cutFermion_htArank_of_corners {B : ℕ} {f : Fin r → Fin B → Fin B → (𝟙_ _ ⟶ R.w αA)}
    (hblk : ∀ l, ∑ p, f l p p = bs l) (μ : ℕ)
    (hcorner : ∀ (w : Fin (D * (r * r))) (a c : J₀) (pq : Fin B × Fin B), ∃ n₀ n₁ : ℕ, n₀ + n₁ ≤ μ ∧
      StrandSpan R Pl ((cg • statePinA _ _ R O₀ (finProdFinEquiv.symm w).1) ≫
        Palette.lmulA _ _ R (f (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1 pq.1 pq.1) ≫
          Palette.rmulA _ _ R (f (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2 pq.2 pq.2))
        (a, false) (c, false) n₀ ∧
      StrandSpan R Pl ((cg • statePinA _ _ R O₀ (finProdFinEquiv.symm w).1) ≫
        Palette.lmulA _ _ R (f (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1 pq.1 pq.1) ≫
          Palette.rmulA _ _ R (f (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2 pq.2 pq.2))
        (a, false) (c, true) n₁)
    (w : Fin (D * (r * r))) (a c : J₀) :
    ((cutReadingB pd R).fibreMor Pl (strandConj pd R (Palette.tagB R O₀ bs cg w)) (a, false)
        (c, false)).rank +
      ((cutReadingB pd R).fibreMor Pl (strandConj pd R (Palette.tagB R O₀ bs cg w)) (a, false)
        (c, true)).rank ≤ B * B * μ := by
  rw [tagA_eq_sum_corners R O₀ bs hblk w]
  have h := strandConj_pairRank_le pd R Pl _ μ a c (hcorner w a c)
  rw [Fintype.card_prod, Fintype.card_fin] at h
  rw [mul_comm (B * B)]
  exact h

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
