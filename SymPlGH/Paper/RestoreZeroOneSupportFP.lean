module

public import SymPlGH.Problem.ZeroOneBasicBlock
public import SymPlGH.Problem.Planar.PlanarHomFPFinal
public import PlanarHom.RealLanguageCore
public import PlanarHom.MixedEvaluationFieldMap
public import PlanarHom.FixedFieldEncodingTransport
public import PlanarHom.MainDichotomyFinalAssembly

/-!
# The FP half of the zero-one support criterion in the public GH encoding

A fixed real-algebraic source language supplies an evaluator for the public planar graph-homomorphism problem
when its coefficient field embeds in the public exact field and its binary table is the public interaction. The
field embedding is compiled to a rational-coordinate TM2 conversion. Applied to the nonnegative class and to the
basic zero-one support components, this gives the FP half of Theorem 2.4 (N3) in the public encoding.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.ZeroOneBasicStructure

private theorem mixedEvaluation_realLanguage_map
    {q : ℕ} (P : Presentation q) (L : RealLanguage q 1 0)
    (φ : L.field →ₐ[ℚ] P.field.K)
    (hM : ∀ i j, φ (L.matricesK 0 i j) = P.interaction.table i j)
    (hw : ∀ i, φ (L.weightsK i) = 1)
    (g : {g : MixedCode // g.PlanarValid 1 0}) :
    φ (g.val.evaluate g.property.1 L.matricesK L.unariesK L.weightsK) =
      g.val.evaluate g.property.1
        (fun _ : Fin 1 => P.interaction.table)
        (fun u : Fin 0 => Fin.elim0 u)
        (fun _ => 1) := by
  have h := map_evaluate φ.toRingHom g.val g.property.1
    L.matricesK L.unariesK L.weightsK
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using
    h.trans (by
      congr 1
      · funext l i j
        simpa only [Fin.eq_zero l, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe] using hM i j
      · funext u
        exact u.elim0
      · funext i
        exact hw i)

/-- A fixed-language evaluator transfers to the public GH algorithm under an exact field embedding; the table and
vertex-weight equations are stated in the source number field. -/
theorem hasPolynomialTimeAlgorithm_of_realLanguage
    {q : ℕ} (P : Presentation q) (L : RealLanguage q 1 0)
    (φ : L.field →ₐ[ℚ] P.field.K)
    (hM : ∀ i j, φ (L.matricesK 0 i j) = P.interaction.table i j)
    (hw : ∀ i, φ (L.weightsK i) = 1)
    (hFP : L.problem.InFP) :
    HasPolynomialTimeAlgorithm P := by
  have hsource :=
    (evaluation_inFP_iff L.basis L.matricesK L.unariesK L.weightsK).mp hFP
  have hfield := PlanarHom.FixedFieldEncodingTransport.fp_fieldEmbedding
    L.basis P.field.planarHomBasis φ
  have htarget :
      (evaluationProblem P.field.planarHomBasis
        (fun _ : Fin 1 => P.interaction.table)
        (fun u : Fin 0 => Fin.elim0 u)
        (fun _ => 1)).InFP := by
    apply (evaluation_inFP_iff P.field.planarHomBasis _ _ _).mpr
    exact (hsource.comp hfield).congr
      (fun g => by
        simpa only [Function.comp_apply] using
          mixedEvaluation_realLanguage_map P L φ hM hw g)
  exact hasPolynomialTimeAlgorithm_of_planarHomMixed_source P htarget

/-- The tractable half of the nonnegative planar dichotomy has the public GH algorithm strength for every
compatible fixed presentation. -/
theorem nonnegativeClass_hasPolynomialTimeAlgorithm_of_realLanguage
    {q : ℕ} (P : Presentation q) (L : RealLanguage q 1 0)
    (φ : L.field →ₐ[ℚ] P.field.K)
    (hM : ∀ i j, φ (L.matricesK 0 i j) = P.interaction.table i j)
    (hunit : ∀ i, L.weights i = 1)
    (hclass : PlanarHom.Structures.NonnegativeClass (L.matrices 0)) :
    HasPolynomialTimeAlgorithm P := by
  have hw : ∀ i, φ (L.weightsK i) = 1 := by
    intro i
    have hi : L.weightsK i = 1 := Subtype.ext (hunit i)
    simp only [hi, map_one]
  exact hasPolynomialTimeAlgorithm_of_realLanguage P L φ hM hw
    (L.nonnegative_class_inFP hunit hclass)

/-- **Theorem 2.4 (N3), FP half, in the public GH encoding**: if every connected component of the support graph of
the source table is a basic zero-one component, the public planar GH problem has a polynomial-time algorithm, under
an exact field embedding of the source carrying its table to the public interaction. -/
theorem basicZeroOneSupport_hasPolynomialTimeAlgorithm_of_realLanguage
    {q : ℕ} (P : Presentation q)
    (L : RealLanguage q 1 0)
    (φ : L.field →ₐ[ℚ] P.field.K)
    (hM : ∀ i j, φ (L.matricesK 0 i j) = P.interaction.table i j)
    (hunit : ∀ i, L.weights i = 1)
    (hs : ∀ i j, L.matrices 0 i j = L.matrices 0 j i)
    (hbasic : ∀ c :
      (PlanarHom.RootedRestriction.colorSupport (L.matrices 0) hs).ConnectedComponent,
      BasicZeroOneComponent
        (fun i j : c.supp => L.matrices 0 i.val j.val)) :
    HasPolynomialTimeAlgorithm P :=
  nonnegativeClass_hasPolynomialTimeAlgorithm_of_realLanguage
    P L φ hM hunit
    (nonnegativeClass_of_basicZeroOne_support (L.matrices 0) hs hbasic)

end SymPlGH.GHStatement
