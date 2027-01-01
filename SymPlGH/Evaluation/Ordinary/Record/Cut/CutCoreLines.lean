module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreFibre
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZLineCups

/-!
# The lines of the records assembly at the cut

Lemma 17.8 (`R_w` is an actual unitary from the unit onto `L_wbar ⊗ L_w`), Theorem 17.23 (the restricted cups
are unitary, so `tau` is a permutation of `J_0` with inverse given by `L_wbar`; the line permutation on a field
line; the dual uses the inverse permutation).

The cup of a line in the letter bends of the record palette at refined tags is unitary (`recordZLineCup_unitary`), and
it is the cup of the line in the palette of the assembly, so the label counts of a line and of its dual line are
mutually inverse (`cutLine_counts`): over every left label a line has a one-dimensional fibre at exactly one right label
(`cutLine_dim_left`). The right label is a permutation of the labels (`cutLineR`) whose inverse is the permutation of
the dual line: the fields `lineR`, `hlines` (`cutLineR_card`) and `hLdual` (`cutLineR_dual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)} [NeZero L.period]
  {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecord.TypedRecordTables Lp}
  (ρ : TypedRecord.CompiledRoles T L.period W) (σ' : Fin T.letters → CompiledLetter L.period)
  (hσ : ∀ x, σ' (ρ.letter x) = x)

/-- **The cup of a line in the letter bends of the record palette at refined tags is unitary** (Lemma 17.9). -/
theorem recordZLineCup_unitary (Z : ZChart P words) (r : Fin L.period) (d : Bool) :
    ((recordZLetterBends ρ σ' hσ Z).cupF (.line r d))ᴴ * (recordZLetterBends ρ σ' hσ Z).cupF (.line r d) = 1 ∧
      (recordZLetterBends ρ σ' hσ Z).cupF (.line r d) * ((recordZLetterBends ρ σ' hσ Z).cupF (.line r d))ᴴ = 1 := by
  rw [recordZLetterBends_cupF ρ σ' hσ Z (.line r d) fun o h => by cases h]
  exact recordLineCup_unitary P words ρ σ' hσ r d

end SymPlGH.Evaluation.Ordinary.Palette

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart recordZPalette recordZReading cutReadProj statePalette
  recordZReadA recordZReadA_real recordZReadVac recordZReadVac_real readANorm recordZPointsA recordZPointsOf
  PointsOrth MulCoords UnitCoords GradeTagsA GradedMulR statePinA unitReadA productPoints
  stateCodeVacuum)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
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
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)

/-- **The label counts of a line and of its dual line are mutually inverse** at the cut: the cup of the line in the
palette of the assembly is the cup of the line of the record palette, which is unitary Lemma 17.9. -/
theorem cutLine_counts (r : Fin Lf.period) (d : Bool) (a c : Lab) :
    ∑ m, Fintype.card ((cutFibre pd R Pl).Idx (.letter (cutL (.line (-r) (!d)))) a m) *
        Fintype.card ((cutFibre pd R Pl).Idx (.letter (cutL (.line r d))) m c) = if a = c then 1 else 0 := by
  have hu := Palette.recordZLineCup_unitary (cutRoles₀ Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (compiledLetterIdx Lf.period).symm (fun x => (compiledLetterIdx Lf.period).symm_apply_apply x) pd.Z r d
  have hmem := (cutPalB pd).read_mem (.gen ⟨.cup (.line r d), rfl, rfl⟩)
  have h : Fintype.card ((cutFibre pd R Pl).Idx .empty a c) = Fintype.card ((cutFibre pd R Pl).Idx
      (.tensor (.letter (cutL (.line (-r) (!d)))) (.tensor (.letter (cutL (.line r d))) .empty)) a c) :=
    (cutFibre pd R Pl).card_eq_of_unitaryMap ⟨_, hmem⟩ hu.1 hu.2 a c
  rw [(cutFibre pd R Pl).unit_dim, (cutFibre pd R Pl).card_tensor_word] at h
  simp only [card_tensor_empty (cutFibre pd R Pl)] at h
  exact h.symm

/-- **A line has a one-dimensional fibre over every left label at exactly one right label** at the cut Lemma 17.19. -/
theorem cutLine_dim_left (r : Fin Lf.period) (d : Bool) (a : Lab) :
    ∃! b, Fintype.card ((cutFibre pd R Pl).Idx (.letter (cutL (.line r d))) a b) = 1 ∧
      ∀ b', b' ≠ b → Fintype.card ((cutFibre pd R Pl).Idx (.letter (cutL (.line r d))) a b') = 0 := by
  have hM := cutLine_counts pd R Pl r d
  have hM' := cutLine_counts pd R Pl (-r) (!d)
  rw [neg_neg, Bool.not_not] at hM'
  exact exists_unique_column_of_mul_eq_one
    (fun m b => Fintype.card ((cutFibre pd R Pl).Idx (.letter (cutL (.line r d))) b m))
    (fun c m => Fintype.card ((cutFibre pd R Pl).Idx (.letter (cutL (.line (-r) (!d)))) m c))
    (fun x z => (Finset.sum_congr rfl fun m _ => Nat.mul_comm _ _).trans ((hM z x).trans (ite_eq_symm_nat x z)))
    (fun x z => (Finset.sum_congr rfl fun m _ => Nat.mul_comm _ _).trans ((hM' z x).trans (ite_eq_symm_nat x z))) a

/-- The right label of a line over a left label at the cut. -/
def cutLineFun (r : Fin Lf.period) (d : Bool) (a : Lab) : Lab :=
  (cutLine_dim_left pd R Pl r d a).exists.choose

/-- The fibre of a line letter at the cut has one index or none at each pair of labels. -/
theorem cutLineFun_card (r : Fin Lf.period) (d : Bool) (a c : Lab) :
    Fintype.card ((cutFibre pd R Pl).Idx (.letter (cutL (.line r d))) a c) =
      if c = cutLineFun pd R Pl r d a then 1 else 0 := by
  have h := (cutLine_dim_left pd R Pl r d a).exists.choose_spec
  split_ifs with hc
  · rw [hc]
    exact h.1
  · exact h.2 c hc

/-- The right label of the dual line undoes the right label of the line. -/
theorem cutLineFun_dual (r : Fin Lf.period) (d : Bool) (a : Lab) :
    cutLineFun pd R Pl r d (cutLineFun pd R Pl (-r) (!d) a) = a := by
  have h := cutLine_counts pd R Pl r d a a
  simp only [cutLineFun_card, ite_mul, one_mul, MulZeroClass.zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  split_ifs at h with h1
  exact h1.symm

/-- **The permutation of a line at the cut** (Lemma 17.19): the right label over a left label, with inverse the
permutation of the dual line: the field `lineR`. -/
def cutLineR (ℓ : LineLetter Lf.period) : Equiv.Perm Lab where
  toFun := cutLineFun pd R Pl ℓ.1 ℓ.2
  invFun := cutLineFun pd R Pl (-ℓ.1) (!ℓ.2)
  left_inv a := by
    have h := cutLineFun_dual pd R Pl (-ℓ.1) (!ℓ.2) a
    rwa [neg_neg, Bool.not_not] at h
  right_inv a := cutLineFun_dual pd R Pl ℓ.1 ℓ.2 a

/-- **A line has one coordinate at the labels it joins** at the cut: the field `hlines`. -/
theorem cutLineR_card (ℓ : LineLetter Lf.period) (b c : Lab) :
    Fintype.card ((cutFibre pd R Pl).Idx (.letter (cutL (CompiledLetter.ofLine ℓ))) b c) =
      if c = cutLineR pd R Pl ℓ b then 1 else 0 :=
  cutLineFun_card pd R Pl ℓ.1 ℓ.2 b c

/-- **The dual line undoes the permutation of the line** (Theorem 17.23: the dual uses the inverse permutation): the
field `hLdual`. -/
theorem cutLineR_dual (r : Fin Lf.period) (b : Bool) (m : Lab) :
    cutLineR pd R Pl (-r, !b) (cutLineR pd R Pl (r, b) m) = m :=
  (cutLineR pd R Pl (r, b)).left_inv m

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
