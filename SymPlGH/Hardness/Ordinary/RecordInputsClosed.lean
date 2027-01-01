module

public import SymPlGH.Hardness.Ordinary.TaggedCouponInputs
public import SymPlGH.Hardness.Ordinary.MomentBandAssembly
public import SymPlGH.Hardness.Ordinary.ResidualOCodeTest
public import SymPlGH.Paper.Section32CrossingTestPrintedExact
public import SymPlGH.Hardness.Ordinary.ResidualTorsionProof
public import SymPlGH.Hardness.Ordinary.Chart.AssembleClosed

/-!
# The inputs of the record bank

See Section 38. The four inputs of
`compilerRecordTheorem_of_parts`:
* the tagged coupon (`hasTaggedCoupon`);
* the band, approximable in its plane order (`bandApproxCyclic`, equal to `bandKernel4` by
  definition);
* the mixed crossing, the outer projection and the outer crossing as members of the residual
  calculus with natural constants (`hasResidualCrossings`, from `oFCross_mem`, `oProj_mem`,
  `oCross_mem`);
* the absence of residual pumps and the torsion of residual unaries (`residualNoPump_of_exact`
  with the planar nonnegative theorem for actual class binaries, and `residualTorsion`).

The absence of residual pumps uses the exact crossed test of the `O`-code, the crossing test
of Lemma 32.5 (`exactOCrossedTest_printed`); with it the compiler record theorem holds
(`compilerRecordTheorem_of_codeTest`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- **The three crossing members of the residual calculus** (for Lemma 38.5). -/
theorem hasResidualCrossings (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (C : SeparatedChart P L X) {K : Type} [Field K] (ι : K →+* ℂ) : HasResidualCrossings C ι := by
  have hh : 0 < C.h := by have := C.two_le_h; omega
  have hs : 0 < C.s := C.s_pos
  have he : 0 < 2 ^ C.e := Nat.two_pow_pos _
  obtain ⟨hχ, eχ⟩ := oFCross_mem nh hX C ι
  obtain ⟨hp, ep⟩ := oProj_mem hX C ι
  obtain ⟨hc, ec⟩ := oCross_mem hX C ι
  refine ⟨⟨_, ?_, _, hχ, eχ⟩, ⟨_, ?_, _, hp, ep⟩, ⟨_, ?_, _, hc, ec⟩⟩ <;> positivity

/-- **The band is approximable** in the plane order `(u, w, z, v)` of the record block. -/
theorem band_input (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (C : SeparatedChart P L X) :
    ∃ B ∈ ApproxEven P L 4, ∀ u w z v, B ![u, w, z, v] = bandKernel4 C u w z v :=
  ⟨_, Moments.bandApproxCyclic C nh hX hdiag, fun _ _ _ _ => rfl⟩

/-- **No residual pumps and torsion of residual unaries**; the `O`-code test is the
crossing test (Lemma 32.5). -/
theorem residual_inputs_printed (hdiag : ∀ a, L.core a a = 1)
    (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X) (C : SeparatedChart P L X)
    {K : Type} [Field K] (ι : K →+* ℂ) : ResidualNoPump C ι ∧ ResidualTorsion C ι :=
  ⟨residualNoPump_of_exact Chart.actual_nonnegative_class_theorem hdiag nh hX C ι
      (exactOCrossedTest_printed nh hX C),
    residualTorsion nh hX C ι⟩

/-- **No residual pumps and torsion of residual unaries**, given the `O`-code test. -/
theorem residual_inputs (_stmt : OCodeTestStatement) (hdiag : ∀ a, L.core a a = 1)
    (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X) (C : SeparatedChart P L X)
    {K : Type} [Field K] (ι : K →+* ℂ) : ResidualNoPump C ι ∧ ResidualTorsion C ι :=
  residual_inputs_printed hdiag nh hX C ι

/-- **The compiler record theorem** (for Lemma 38.5). -/
theorem compilerRecordTheorem_printed : CompilerRecordTheorem :=
  compilerRecordTheorem_of_parts
    (fun _ _ hdiag _ _ _ hX _ _ _ _ _ _ D => hasTaggedCoupon hdiag hX D)
    (fun _ _ hdiag _ nh _ hX C _ _ _ _ _ D => residual_inputs_printed hdiag nh hX C D.F.φ)
    (fun _ _ hdiag nh _ hX C => band_input hdiag nh hX C)
    (fun _ _ nh _ hX C _ _ ι => hasResidualCrossings nh hX C ι)

/-- **The compiler record theorem** (for Lemma 38.5), from the `O`-code test. -/
theorem compilerRecordTheorem_of_codeTest (_stmt : OCodeTestStatement) : CompilerRecordTheorem :=
  compilerRecordTheorem_printed

end SymPlGH.Hardness.Ordinary
