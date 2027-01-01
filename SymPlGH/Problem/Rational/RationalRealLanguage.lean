module

public import SymPlGH.Problem.ZeroOneBasicBlock
public import SymPlGH.Problem.Rational.RationalFieldMap
public import PlanarHom.UnitBackgroundLanguage

/-!
# Rational interactions in the real-language source field

A rational interaction and unit vertex weights generate only the rational
subfield of the reals. This supplies the exact field embedding required by
the public Liu–Meng transport in every fixed exact presentation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicMixedLanguage
open PlanarHom.FixedAlgebraicField

/-- The source real-algebraic language for a rational GH matrix. -/
def rationalRealLanguage {q : ℕ} (B : SymmetricInteraction ℚ q) :
    RealLanguage q 1 0 :=
  RealLanguage.unitLanguage
    (fun _ i j => (B.table i j : ℝ))
    (by
      intro l i j
      simpa using
        (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (B.table i j)))

private theorem rationalRealLanguage_sourceAlphabet_isRat
    {q : ℕ} (B : SymmetricInteraction ℚ q)
    (i : ((Fin 1 × Fin q × Fin q) ⊕
      ((Fin 0 × Fin q) ⊕ (Fin q ⊕ Fin 0)))) :
    ∃ r : ℚ, (rationalRealLanguage B).sourceAlphabet i = (r : ℝ) := by
  rcases i with p | p
  · exact ⟨B.table p.2.1 p.2.2, rfl⟩
  · rcases p with p | p
    · exact p.1.elim0
    · rcases p with i | i
      · refine ⟨1, ?_⟩
        simp [RealLanguage.sourceAlphabet, rationalRealLanguage,
          RealLanguage.unitLanguage, alphabet]
      · exact i.elim0

/-- The generated real source field is exactly the rational subfield. -/
theorem rationalRealLanguage_field_eq_bot
    {q : ℕ} (B : SymmetricInteraction ℚ q) :
    (rationalRealLanguage B).field =
      (⊥ : IntermediateField ℚ ℝ) := by
  apply IntermediateField.adjoin_eq_bot_iff.mpr
  rintro x ⟨i, rfl⟩
  obtain ⟨r, hr⟩ := rationalRealLanguage_sourceAlphabet_isRat B i
  rw [hr]
  exact IntermediateField.mem_bot.mpr ⟨r, rfl⟩

/-- The canonical rational source field maps to any fixed exact field. -/
def rationalRealLanguageIntoField
    (F : ExactFieldPresentation) {q : ℕ}
    (B : SymmetricInteraction ℚ q) :
    (rationalRealLanguage B).field →ₐ[ℚ] F.K :=
  (Algebra.ofId ℚ F.K).comp
    (((IntermediateField.equivOfEq
      (rationalRealLanguage_field_eq_bot B)).trans
        (IntermediateField.botEquiv ℚ ℝ)).toAlgHom)

/-- The real language matrix entries are the rational table entries. -/
theorem rationalRealLanguage_matricesK_eq_ratCast
    {q : ℕ} (B : SymmetricInteraction ℚ q) (i j : Fin q) :
    (rationalRealLanguage B).matricesK 0 i j =
      algebraMap ℚ (rationalRealLanguage B).field (B.table i j) := by
  apply Subtype.ext
  rfl

/-- The canonical source-field map sends the source matrix exactly to
the rational interaction in the selected public field. -/
theorem rationalRealLanguage_intoField_matrix
    (F : ExactFieldPresentation) {q : ℕ}
    (B : SymmetricInteraction ℚ q) (i j : Fin q) :
    rationalRealLanguageIntoField F B
      ((rationalRealLanguage B).matricesK 0 i j) =
        (rationalPresentationInField F B).interaction.table i j := by
  rw [rationalRealLanguage_matricesK_eq_ratCast]
  exact (rationalRealLanguageIntoField F B).commutes (B.table i j)

end SymPlGH.GHStatement
