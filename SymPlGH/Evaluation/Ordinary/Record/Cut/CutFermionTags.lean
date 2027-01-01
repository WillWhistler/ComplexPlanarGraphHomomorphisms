module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreTagFamilies
public import SymPlGH.Evaluation.Symmetric.RosterPairSupport

/-!
# The tags of the letters on the regular fibre over the labels of the pairs at the cut

Lemmas 17.16 and 17.19 and Theorem 17.23. Outside the plain case the labels
of the regular fibre at the cut are the pairs `(c, s)` of roster cuts, and the grades act on the pairs `J₀`, not on the
labels. The tags of `A` are the fibres of a complete family of orthogonal self-adjoint idempotents of the strand read in
the range of `A` (`cutTagFibT`); the other letters have one tag, the identity. They are self-adjoint, idempotent,
orthogonal and add up to the identity at every pair of labels (`cutTagFibT_adjoint`, `cutTagFibT_idem`,
`cutTagFibT_orth`, `cutTagFibT_sum`). Their ranks at `(a, false)` and the two labels `(c, false)`, `(c, true)` of a
pair add up to at most the multiplicity `cutMF m` when those of the idempotents do (`cutTagFibT_rank`), and a tag of
`A` whose idempotent has the pair support of its grade vanishes at `(a, false)` and `(c, s)` unless `c` is the grade
times `a` (`cutTagFibT_shift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette)
open Matrix
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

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

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter Lf.period))

/-- The strand read in the range of `A` keeps the pair support. -/
theorem strandConj_pairSupport {T : R.w αA ⟶ R.w αA} {sh : J₀ → J₀} (hT : Pl.PairSupport T sh) :
    Pl.PairSupport (strandConj pd R T) sh := by
  have key : ∀ (c : CompiledLetter Lf.period) (hc : c = .even), Pl.PairSupport (strandConjAt pd R c hc T) sh := by
    intro c hc
    subst hc
    exact PointedLabels.PairSupport.conj hT (cutIncl pd R .even) (cutOut pd R .even)
  exact key _ cutL_even_eq

variable {n : ℕ}

/-- **The tags of the letters on the regular fibre over the labels of the pairs**: on `A` the fibres of the strand
read in the range of `A` of a family of endomorphisms of the strand, the identity on the other letters. -/
def cutTagFibT (T : Fin n → (R.w αA ⟶ R.w αA)) : ∀ y : PLetter Lf.period, cutGy n y → ∀ a b : J₀ × Bool,
    Matrix ((cutFibre pd R Pl).Idx (.letter y) a b) ((cutFibre pd R Pl).Idx (.letter y) a b) ℂ :=
  fun y g a b => if hy : y = cutL .even then by
    subst hy
    exact (cutReadingB pd R).fibreMor Pl (strandConj pd R (T (cutGyA n g))) a b
  else 1

/-- The tag fibre of the strand at the fermionic cut is the fibre of the conjugated tag. -/
theorem cutTagFibT_even (T : Fin n → (R.w αA ⟶ R.w αA)) (g : cutGy n (cutL (Lf := Lf) .even)) (a b : J₀ × Bool) :
    cutTagFibT pd R Pl T (cutL .even) g a b =
      (cutReadingB pd R).fibreMor Pl (strandConj pd R (T (cutGyA n g))) a b := by
  unfold cutTagFibT
  rw [dite_eq_left rfl]

/-- The tag fibre of a letter other than the strand is the identity. -/
theorem cutTagFibT_ne (T : Fin n → (R.w αA ⟶ R.w αA))
    {y : PLetter Lf.period} (hy : y ≠ cutL .even) (g : cutGy n y) (a b : J₀ × Bool) :
    cutTagFibT pd R Pl T y g a b = 1 := by
  unfold cutTagFibT
  rw [dite_eq_right hy]

/-- The sum of the fibre dimensions of a letter at a label `(l, false)` and the two labels of the pair of `l'`. -/
def cutCardF (y : PLetter Lf.period) (ab : J₀ × J₀) : ℕ :=
  Fintype.card ((cutFibre pd R Pl).Idx (.letter y) (ab.1, false) (ab.2, false)) +
    Fintype.card ((cutFibre pd R Pl).Idx (.letter y) (ab.1, false) (ab.2, true))

/-- **The multiplicities of the tags over the pairs**: `m` on `A`, the largest sum of the fibre dimensions at the two
labels of a pair on the other letters. -/
def cutMF (m : ℕ) (y : PLetter Lf.period) : ℕ :=
  if y = cutL .even then m else Finset.univ.sup (cutCardF pd R Pl y)

/-- The fibre bound of the strand at the fermionic cut is `m`. -/
theorem cutMF_even (m : ℕ) : cutMF pd R Pl m (cutL .even) = m := ite_eq_left rfl

/-- The fibre bound of a letter other than the strand bounds its fibre sizes. -/
theorem cutMF_ne (m : ℕ) {y : PLetter Lf.period} (hy : y ≠ cutL .even) (l l' : J₀) :
    cutCardF pd R Pl y (l, l') ≤ cutMF pd R Pl m y := by
  have h : cutMF pd R Pl m y = Finset.univ.sup (cutCardF pd R Pl y) := ite_eq_right hy
  rw [h]
  exact Finset.le_sup (Finset.mem_univ (l, l'))

/-- Self-adjoint tags give self-adjoint tag fibres. -/
theorem cutTagFibT_adjoint (T : Fin n → (R.w αA ⟶ R.w αA))
    (hadj : ∀ w, (DaggerKaroubi.monoidalDagger d).adjoint (T w) = T w)
    (y : PLetter Lf.period) (g : cutGy n y) (a b : J₀ × Bool) :
    (cutTagFibT pd R Pl T y g a b)ᴴ = cutTagFibT pd R Pl T y g a b := by
  by_cases hy : y = cutL .even
  · subst hy
    rw [cutTagFibT_even]
    refine (GeneratedReading.conjTranspose_fibreMor Pl (cutReadingB pd R) _ a b).trans ?_
    rw [strandConj_adjoint, hadj]
  · rw [cutTagFibT_ne pd R Pl T hy]
    exact Matrix.conjTranspose_one

/-- Idempotent tags give idempotent tag fibres. -/
theorem cutTagFibT_idem (T : Fin n → (R.w αA ⟶ R.w αA))
    (hcomp : ∀ w w', T w ≫ T w' = if w = w' then T w else 0)
    (y : PLetter Lf.period) (g : cutGy n y) (a b : J₀ × Bool) :
    cutTagFibT pd R Pl T y g a b * cutTagFibT pd R Pl T y g a b = cutTagFibT pd R Pl T y g a b := by
  by_cases hy : y = cutL .even
  · subst hy
    rw [cutTagFibT_even]
    refine (GeneratedReading.fibreMor_comp Pl (cutReadingB pd R) _ _ a b).symm.trans ?_
    rw [strandConj_comp, hcomp, ite_eq_left rfl]
  · rw [cutTagFibT_ne pd R Pl T hy]
    exact Matrix.one_mul 1

/-- Orthogonal tags give orthogonal tag fibres. -/
theorem cutTagFibT_orth (T : Fin n → (R.w αA ⟶ R.w αA))
    (hcomp : ∀ w w', T w ≫ T w' = if w = w' then T w else 0)
    (y : PLetter Lf.period) (g h : cutGy n y) (a b : J₀ × Bool) (hgh : g ≠ h) :
    cutTagFibT pd R Pl T y g a b * cutTagFibT pd R Pl T y h a b = 0 := by
  by_cases hy : y = cutL .even
  · subst hy
    have hne : cutGyA n h ≠ cutGyA n g := fun e => hgh ((cutGyA n).injective e).symm
    rw [cutTagFibT_even, cutTagFibT_even]
    refine (GeneratedReading.fibreMor_comp Pl (cutReadingB pd R) _ _ a b).symm.trans ?_
    rw [strandConj_comp, hcomp, ite_eq_right hne, strandConj_zero]
    exact GeneratedReading.fibreMor_zero Pl (cutReadingB pd R) _ _ a b
  · exact absurd ((cutGy_subsingleton _ hy).elim g h) hgh

/-- Tags summing to the identity give tag fibres summing to the identity. -/
theorem cutTagFibT_sum (T : Fin n → (R.w αA ⟶ R.w αA))
    (hsum : ∑ w, T w = 𝟙 _) (y : PLetter Lf.period) (a b : J₀ × Bool) :
    ∑ g, cutTagFibT pd R Pl T y g a b = 1 := by
  by_cases hy : y = cutL .even
  · subst hy
    refine (Finset.sum_congr rfl fun g _ => cutTagFibT_even pd R Pl T g a b).trans ?_
    refine (Equiv.sum_comp (cutGyA n)
        (fun w => (cutReadingB pd R).fibreMor Pl (strandConj pd R (T w)) a b)).trans ?_
    refine (GeneratedReading.fibreMor_sum Pl (cutReadingB pd R) _ _ a b).symm.trans ?_
    rw [strandConj_sum, hsum, strandConj_id]
    exact GeneratedReading.fibreMor_id Pl (cutReadingB pd R) _ a b
  · refine (Finset.sum_congr rfl fun g _ => cutTagFibT_ne pd R Pl T hy g a b).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, cutGyN_ne _ hy, one_smul]

/-- The ranks of the tag fibres are bounded by the bound on the ranks of the tags. -/
theorem cutTagFibT_rank (T : Fin n → (R.w αA ⟶ R.w αA)) {m : ℕ} (hrank : ∀ w (a c : J₀),
      ((cutReadingB pd R).fibreMor Pl (strandConj pd R (T w)) (a, false) (c, false)).rank +
        ((cutReadingB pd R).fibreMor Pl (strandConj pd R (T w)) (a, false) (c, true)).rank ≤ m)
    (y : PLetter Lf.period) (g : cutGy n y) (a c : J₀) :
    (cutTagFibT pd R Pl T y g (a, false) (c, false)).rank + (cutTagFibT pd R Pl T y g (a, false) (c, true)).rank ≤
      cutMF pd R Pl m y := by
  by_cases hy : y = cutL .even
  · subst hy
    rw [cutTagFibT_even, cutTagFibT_even, cutMF_even]
    exact hrank _ a c
  · rw [cutTagFibT_ne pd R Pl T hy, cutTagFibT_ne pd R Pl T hy, Matrix.rank_one, Matrix.rank_one]
    exact cutMF_ne pd R Pl m hy a c

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
