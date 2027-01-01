module

public import SymPlGH.Paper.Section15StepsLiftsStringLiftBlocksPad
public import SymPlGH.Paper.Section15StepsLiftsExistShore

/-!
# Section 15.11, Lemma 15.43(iv): the lift at a place with its passages through the strings

* `placeLift_of_laws`: from the hypotheses of Lemma 15.43(iv) on the passage through the host and the passages
  through the padded strings, the lift `X^♮ = liftAtOfIso` on the range of an isometry `i` onto `Π` with the passages
  `R_{X,T} = (U ⊗ i^*) R̃_{X,T} (i ⊗ U)`;
* `placeLift_exists_shore`: **the construction of the lift at a place** of the distinguished classes, given the module
  identities of the insertions and contractions through every padded string.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ}

/-- **The lift at the place with its passages** (Lemma 15.43(iv)): `X^♮` on the range of an isometry onto `Π`,
and `R_{X,T} = (U ⊗ i^*) R̃_{X,T} (i ⊗ U)` for every string `T`. -/
theorem placeLift_of_laws {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    (cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ)
    (H : HostHyps pc c (cX [])) (hL : ∀ T, StrLiftLaws M sort pc c T)
    (hX : ∀ T, StrPassHyps M sort pc (cX []) (cX T)) :
    Nonempty (PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) := by
  obtain ⟨r, i, hi, hii⟩ := SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection (hostPiFull pc c (cX []))
    (hostPiFull_herm H) (hostPiFull_idem H)
  exact ⟨⟨liftAtOfIso H i hi hii cX rfl, fun T => strLiftPass M sort pc c (cX T) i, fun T =>
    ⟨strLiftPass_adj_mul i H (hL T) (hX T) hi hii, strLiftPass_mul_adj i H (hL T) (hX T) hi hii,
      fun η => strLiftPass_left i H hi hii η, fun η => strLiftPass_right i H (hL T) (hX T) hi hii η,
      strLiftPass_pad H (hL T) (hX T) i hi hii⟩⟩⟩

/-- **The construction of the lift at a place** (Lemma 15.43(iv)), at a place of the distinguished classes with
`c = |S| |T| / q`: every object whose passages through the padded strings are unitary on the strings returning to the
place and pass the product of the host and its two actions on every padded string has a lift with its passages
through every string of legs, given the module identities of the insertions and contractions through `T⁺`. -/
theorem placeLift_exists_shore (hpc : IsPlace M sort pc)
    (hL : ∀ T, StrLiftLaws M sort pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) T) :
    PlaceLiftExists M sort pc := by
  intro Xo _ _ cX hU hP hl hr
  exact placeLift_of_laws cX (hostHyps_of_isPlace hpc (hU []) hP) hL
    (fun T => ⟨(hU T).1, (hU T).2, hl T, hr T, returning_herm_of hpc (padded T)⟩)

end Shores

end SymPlGH.Paper.Section15Steps
