module

public import SymPlGH.Problem.Planar.PlanarHomFPFinal
public import PlanarHom.RealLanguageCore
public import PlanarHom.MixedEvaluationFieldMap
public import PlanarHom.FixedFieldEncodingTransport
public import PlanarHom.MainDichotomyFinalAssembly
public import SymPlGH.Problem.Public.PublicBitHardness
public import PlanarHom.FieldPresentationReductions
public import PlanarHom.MainDichotomiesClosed
public import PlanarHom.NonbasicSupportHardness
public import PlanarHom.ZeroOneSourceStructure

/-!
# Real-language hardness at the public bit promise

The source field may be smaller than the public exact field. A source-paid
one-query reduction retracts answers from the public field to the source
field. The PlanarHom mixed oracle then reaches the public bitized graph
oracle by the checked graph and answer writers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.AlgebraicProductInterpolation

/-- A promised-hard fixed real language remains promised-hard at the
bitized public GH oracle when its field and matrix embed into the public
presentation. This theorem makes no conversion to the challenge's
adaptive reduction format. -/
theorem publicBit_promisedSharpPHard_of_realLanguage
    {q : ℕ} (P : Presentation q) (L : RealLanguage q 1 0)
    (φ : L.field →ₐ[ℚ] P.field.K)
    (hM : ∀ i j, φ (L.matricesK 0 i j) = P.interaction.table i j)
    (hw : ∀ i, φ (L.weightsK i) = 1)
    (hard : PromisedSharpPHard L.problem) :
    PromisedSharpPHard (publicBitProblem P) := by
  have hmat :
      (fun l i j => φ (L.matricesK l i j)) =
        (fun _ : Fin 1 => P.interaction.table) := by
    funext l i j
    simpa only [Fin.eq_zero l] using hM i j
  have hunary :
      (fun l i => φ (L.unariesK l i)) =
        (fun u : Fin 0 => Fin.elim0 u) := by
    funext u
    exact u.elim0
  have hweight :
      (fun i => φ (L.weightsK i)) = (fun _ => 1) := by
    funext i
    exact hw i
  have reduction : PromisePolyTimeTuringReduction L.problem
      (evaluationProblem P.field.planarHomBasis
        (fun _ : Fin 1 => P.interaction.table)
        (fun u : Fin 0 => Fin.elim0 u)
        (fun _ => 1)) := by
    simpa only [RealLanguage.problem, evaluationProblem, hmat, hunary, hweight] using
      (fieldDescentReduction L.basis P.field.planarHomBasis φ
        L.matricesK L.unariesK L.weightsK)
  exact publicBitProblem_promisedSharpPHard_of_mixed P
    (hard.trans reduction)

/-- The hard half of Liu–Meng's nonnegative theorem reaches literal
public GH query and answer bits at PlanarHom's charged promised-Turing
strength. The source structural failure is retained as a hypothesis. -/
theorem nonnegativeClass_publicBit_promisedSharpPHard_of_realLanguage
    {q : ℕ} (P : Presentation q) (L : RealLanguage q 1 0)
    (φ : L.field →ₐ[ℚ] P.field.K)
    (hM : ∀ i j, φ (L.matricesK 0 i j) = P.interaction.table i j)
    (hunit : ∀ i, L.weights i = 1)
    (hs : ∀ i j, L.matrices 0 i j = L.matrices 0 j i)
    (hnn : ∀ i j, 0 ≤ L.matrices 0 i j)
    (hbad : ¬PlanarHom.Structures.NonnegativeClass (L.matrices 0)) :
    PromisedSharpPHard (publicBitProblem P) := by
  have hw : ∀ i, φ (L.weightsK i) = 1 := by
    intro i
    have hi : L.weightsK i = 1 := Subtype.ext (hunit i)
    simp only [hi, map_one]
  exact publicBit_promisedSharpPHard_of_realLanguage P L φ hM hw
    ((PlanarHom.MainDichotomyScope.theorem11 L hunit hs hnn).2 hbad)

/-- The hard direction of the zero-one support criterion at literal
public GH bits. A bad connected component is measured in the original
zero-one matrix, without replacing its entries by a numerical mask. -/
theorem zeroOne_nonbasic_publicBit_promisedSharpPHard_of_realLanguage
    {q : ℕ} (P : Presentation q) (L : RealLanguage q 1 0)
    (φ : L.field →ₐ[ℚ] P.field.K)
    (hM : ∀ i j, φ (L.matricesK 0 i j) = P.interaction.table i j)
    (hunit : ∀ i, L.weights i = 1)
    (hs : ∀ i j, L.matrices 0 i j = L.matrices 0 j i)
    (h01 : ∀ i j, L.matrices 0 i j = 0 ∨ L.matrices 0 i j = 1)
    (hbad : ∃ c :
      (PlanarHom.RootedRestriction.colorSupport (L.matrices 0) hs).ConnectedComponent,
      ¬PlanarHom.ZeroOneBasicStructure.BasicZeroOneComponent
        (fun i j : c.supp => L.matrices 0 i.val j.val)) :
    PromisedSharpPHard (publicBitProblem P) := by
  have hw : ∀ i, φ (L.weightsK i) = 1 := by
    intro i
    have hi : L.weightsK i = 1 := Subtype.ext (hunit i)
    simp only [hi, map_one]
  have hpositive : ∀ i, 0 < L.weights i := by
    intro i
    rw [hunit i]
    exact zero_lt_one
  apply publicBit_promisedSharpPHard_of_realLanguage P L φ hM hw
  by_contra hnot
  obtain ⟨c, hc⟩ := hbad
  exact hc (L.zeroOne_basic_of_not_hard
    PlanarHom.AlgebraicProductInterpolation.RealLanguage.positivePottsFoundation
    hs hpositive h01 hnot c)

end SymPlGH.GHStatement
