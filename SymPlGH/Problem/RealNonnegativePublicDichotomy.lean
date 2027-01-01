module

public import SymPlGH.Problem.Graph.GraphCodeGrammar
public import SymPlGH.Problem.RealLanguagePromisedHardness
public import SymPlGH.Problem.CostedBiasedTensorHardness
public import SymPlGH.Problem.Source.SourceOrdinaryCostedFamily
public import PlanarHom.OrdinaryFamilyGramSeed
public import PlanarHom.AvailableConnectedBooleanTensor
public import PlanarHom.AvailablePositiveUnitCore
public import SymPlGH.Problem.Planar.PlanarHomFPFinal
public import PlanarHom.RealLanguageCore
public import PlanarHom.MixedEvaluationFieldMap
public import PlanarHom.FixedFieldEncodingTransport
public import PlanarHom.MainDichotomyFinalAssembly
public import PlanarHom.PositiveIsingFoundationClosed
public import PlanarHom.BooleanTensorEasyAssembly
public import PlanarHom.UnitBackgroundLanguage
public import SymPlGH.Problem.RealTableFieldMap
public import SymPlGH.Statement.QbarNormSq

/-!
# Public nonnegative GH matrices over an arbitrary exact field

The real parts of algebraic numbers remain algebraic. For a public
interaction whose chosen complex values are real, this gives a fixed
real-algebraic language. Its generated field embeds back into the
original public coefficient field, so the nonnegative Liu–Meng branch
applies without a separately supplied real presentation.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open SymPlGH.Statement
open SymPlGH.Bridge
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage

private theorem qbar_re_isAlgebraic (x : Qbar) :
    IsAlgebraic ℚ (qbarComplexEmbedding x).re := by
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  let f : Qbar →ₐ[ℚ] ℂ :=
    IsAlgClosed.lift (R := ℚ) (S := Qbar) (M := ℂ)
  have halg : IsAlgebraic ℚ
      (qbarComplexEmbedding ((x + qbarConj x) / 2)) := by
    change IsAlgebraic ℚ (f ((x + qbarConj x) / 2))
    exact (Algebra.IsAlgebraic.isAlgebraic _).algHom f
  have hreal : ((qbarComplexEmbedding x).re : ℂ) =
      qbarComplexEmbedding ((x + qbarConj x) / 2) := by
    rw [Complex.re_eq_add_conj]
    simp only [map_div₀, map_add, map_ofNat, qbarConj_embed,
      Complex.star_def]
  apply (isAlgebraic_algebraMap_iff
    (A := ℂ) RCLike.ofReal_injective).mp
  change IsAlgebraic ℚ ((qbarComplexEmbedding x).re : ℂ)
  rw [hreal]
  exact halg

/-- Public nonhardness forces the full Liu–Meng structural class on
the real matrix of chosen complex interaction values. The statement
retains the class certificate rather than only the FP conclusion. -/
theorem realNonnegative_publicClass_of_notHard
    {q : ℕ} (P : Presentation q)
    (hreal : ∀ i j, ∃ r : ℝ,
      P.field.complexEmbedding (P.interaction.table i j) = (r : ℂ))
    (hnn : ∀ i j, 0 ≤
      (P.field.complexEmbedding (P.interaction.table i j)).re)
    (hnot : ¬ IsTuringHard P) :
    PlanarHom.Structures.NonnegativeClass
      (fun i j =>
        (P.field.complexEmbedding (P.interaction.table i j)).re) := by
  let L : RealLanguage q 1 0 :=
    RealLanguage.unitLanguage
      (fun _ i j =>
        (P.field.complexEmbedding (P.interaction.table i j)).re)
      (fun _ i j => by
        change IsAlgebraic ℚ
          (qbarComplexEmbedding (P.field.intoQbar
            (P.interaction.table i j))).re
        exact qbar_re_isAlgebraic _)
  have hL (i j : Fin q) :
      L.matrices 0 i j =
      (P.field.complexEmbedding (P.interaction.table i j)).re := rfl
  have hw (i : Fin q) : L.weights i = 1 := rfl
  let φ : L.field →ₐ[ℚ] P.field.K :=
    realTableLanguageIntoField P.field P.interaction.table hreal L hL hw
  have hM (i j : Fin q) :
      φ (L.matricesK 0 i j) = P.interaction.table i j :=
    realTableLanguage_intoField_matrix P.field
      P.interaction.table hreal L hL hw i j
  by_contra hbad
  have hbadL : ¬ PlanarHom.Structures.NonnegativeClass
      (L.matrices 0) := by
    change ¬ PlanarHom.Structures.NonnegativeClass
      (fun i j =>
        (P.field.complexEmbedding (P.interaction.table i j)).re)
    exact hbad
  apply hnot
  apply isTuringHard_of_promisedSharpPHard P
  apply nonnegativeClass_publicBit_promisedSharpPHard_of_realLanguage
    P L φ hM hw
  · intro i j
    rw [hL, hL]
    exact congrArg (fun z : P.field.K => (P.field.complexEmbedding z).re)
      (P.interaction.symmetric i j)
  · intro i j
    rw [hL]
    exact hnn i j
  · exact hbadL

end SymPlGH.GHStatement
