module

public import SymPlGH.Paper.Section15StepsLiftsMoritaClause
public import SymPlGH.Paper.Section15StepsLiftsLetterString
public import SymPlGH.Paper.Section15StepsLiftsSecondWaySeed
public import SymPlGH.Decision.Spaces.Pair.RangeIsometry

/-!
# Section 15.11, Lemma 15.43(iv): the lift at the place

* `liftAtOfIso`: **the lift `X^♮`** on the range of an isometry `i` with `i i^* = Π`, with all its fields;
* `liftAt_exists`: the lift exists, from the hypotheses of Lemma 15.43(iv) on the passage through the host;
* `hostHyps_of_isPlace`, `liftAt_exists_shore`: at a place of the distinguished classes, an object whose
  passage through the host is unitary on the host and passes its product has a lift.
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
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {s : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded []))) ℂ}

local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- **The lift `X^♮` at the place** (Lemma 15.43(iv)) on the range of an isometry `i` onto the range of `Π`:
`φ = (M ⊗ i^*) W`, `ψ = V (i ⊗ H)`. -/
def liftAtOfIso (H : HostHyps pc c s) {L : Type} [Fintype L] [DecidableEq L]
    (i : Matrix (Xo × (Gh × Gm)) L ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c s)
    (cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ) (hcX : cX [] = s) :
    LiftAt (shoreKindCharts M) sort pc Xo cX where
  L := L
  bim := liftBimod pc c s i hi hii
  φ := liftPhi pc c s i
  φ_source := liftPhi_source H i hii
  φ_range := liftPhi_range H i hi hii
  φ_right := liftPhi_right H i hi hii
  ψ := liftPsi pc c s i
  ψ_source := liftPsi_source H i hi hii
  ψ_range := liftPsi_range H i hii
  ψ_left := liftPsi_left H i hi hii
  host := by rw [hcX]; exact liftHost H i hii
  morita := liftMorita H i hi hii

/-- **The lift exists** (Lemma 15.43(iv)): split `Π = i i^*`. -/
theorem liftAt_exists (H : HostHyps pc c s)
    (cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ) (hcX : cX [] = s) :
    Nonempty (LiftAt (shoreKindCharts M) sort pc Xo cX) := by
  obtain ⟨r, i, hi, hii⟩ := SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection (hostPiFull pc c s)
    (hostPiFull_herm H) (hostPiFull_idem H)
  exact ⟨liftAtOfIso H i hi hii cX hcX⟩

/-- `ev ev^* = |S| |T| / q` at a place of the distinguished classes. -/
theorem legCap_gram_of_isPlace (hpc : IsPlace M sort pc) :
    legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ =
      (((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ) : ℂ) • 1 ∧
      0 < (pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ := by
  obtain ⟨lnum, rnum, hl, hr, a, b, ha, hb, rfl⟩ := hpc
  exact legCap_gram_shore M sort lnum rnum hl hr a b ha hb

/-- **The hypotheses of Lemma 15.43(iv) at a place** of the distinguished classes, with `c = |S| |T| / q`. -/
theorem hostHyps_of_isPlace (hpc : IsPlace M sort pc) (hU : HostUnitary M sort pc s)
    (hP : HostProduct M sort pc s) :
    HostHyps pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) s := by
  obtain ⟨hp, -, hQh, hQi, hPh, hPi⟩ := isPlace_letterFacts M sort pc hpc
  obtain ⟨hg, hc⟩ := legCap_gram_of_isPlace hpc
  have hEh := returning_herm_of hpc (padded [])
  exact ⟨hU, hP, hp, hc, hg, hQi, hPi, hQh, hPh, hEh⟩

/-- **Lemma 15.43(iv), the lift at a place** of the distinguished classes: an object whose passage through the
host is unitary on the host and passes its product has a lift `X^♮`. -/
theorem liftAt_exists_shore (hpc : IsPlace M sort pc)
    (cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ)
    (hU : HostUnitary M sort pc (cX [])) (hP : HostProduct M sort pc (cX [])) :
    Nonempty (LiftAt (shoreKindCharts M) sort pc Xo cX) :=
  liftAt_exists (hostHyps_of_isPlace hpc hU hP) cX rfl

end Shores

end SymPlGH.Paper.Section15Steps
