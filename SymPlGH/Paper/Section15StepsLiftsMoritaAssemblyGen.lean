module

public import SymPlGH.Paper.Section15StepsLiftsMoritaAssembly
public import SymPlGH.Paper.Section15StepsLiftsMoritaClauseGen

/-!
# Section 15.11, Lemma 15.43(iv): the lift at the place, for charts with either leg

The statements below hold for charts `K` of the shore with the laws of the legs at the place
(`LegPlaceLaws K sort pc`).

* `liftAtOfIsoGen`: **the lift `X^♮`** on the range of an isometry `i` with `i i^* = Π`, with all its fields;
* `liftAt_existsGen`: the lift exists, from the hypotheses of Lemma 15.43(iv) on the passage through the host;
* `hostHyps_of_isPlaceGen`, `liftAt_exists_shoreGen`: at a place of the distinguished classes, an object whose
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
  {M : pair.ShoreMatrices C finite charts}
  {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {s : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded []))) ℂ}

variable (L : LegPlaceLaws K sort pc)

local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

include L in
/-- **The lift `X^♮` at the place** (Lemma 15.43(iv)) on the range of an isometry `i` onto the range of `Π`:
`φ = (M ⊗ i^*) W`, `ψ = V (i ⊗ H)`. -/
def liftAtOfIsoGen (H : HostHypsGen K pc c s) {Lw : Type} [Fintype Lw] [DecidableEq Lw]
    (i : Matrix (Xo × (Gh × Gm)) Lw ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFullGen K pc c s)
    (cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ) (hcX : cX [] = s) :
    LiftAt K sort pc Xo cX where
  L := Lw
  bim := liftBimodGen (L := L) K pc c s i hi hii
  φ := liftPhiGen K pc c s i
  φ_source := liftPhi_sourceGen (L := L) H i hii
  φ_range := liftPhi_rangeGen (L := L) H i hi hii
  φ_right := liftPhi_rightGen (L := L) H i hi hii
  ψ := liftPsiGen K pc c s i
  ψ_source := liftPsi_sourceGen (L := L) H i hi hii
  ψ_range := liftPsi_rangeGen (L := L) H i hii
  ψ_left := liftPsi_leftGen (L := L) H i hi hii
  host := by rw [hcX]; exact liftHostGen (L := L) H i hii
  morita := liftMoritaGen (L := L) H i hi hii

include L in
/-- **The lift exists** (Lemma 15.43(iv)): split `Π = i i^*`. -/
theorem liftAt_existsGen (H : HostHypsGen K pc c s)
    (cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ) (hcX : cX [] = s) :
    Nonempty (LiftAt K sort pc Xo cX) := by
  obtain ⟨r, i, hi, hii⟩ := SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection (hostPiFullGen K pc c s)
    (hostPiFull_hermGen (L := L) H) (hostPiFull_idemGen (L := L) H)
  exact ⟨liftAtOfIsoGen (L := L) H i hi hii cX hcX⟩

include L in
/-- `ev ev^* = |S| |T| / q` at a place of the distinguished classes. -/
theorem legCap_gram_of_isPlaceGen (hpc : IsPlace M sort pc) :
    legCap K sort pc * (legCap K sort pc)ᴴ =
      (((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ) : ℂ) • 1 ∧
      0 < (pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ := by
  refine ⟨?_, (legCap_gram_of_isPlace hpc).2⟩
  rw [L.legCap_gram]
  push_cast
  rfl

include L in
/-- **The hypotheses of Lemma 15.43(iv) at a place** of the distinguished classes, with `c = |S| |T| / q`. -/
theorem hostHyps_of_isPlaceGen (hpc : IsPlace M sort pc) (hU : HostUnitaryGen M K sort pc s)
    (hP : HostProductGen M K sort pc s) :
    HostHypsGen K pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) s := by
  obtain ⟨hp, -, -, -, hPh, hPi⟩ := isPlace_letterFacts M sort pc hpc
  obtain ⟨hg, hc⟩ := legCap_gram_of_isPlaceGen (L := L) hpc
  have hEh : (returning K sort pc (padded []))ᴴ = returning K sort pc (padded []) := by
    obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
    unfold returning returnProj
    rw [conjTranspose_mul, (hl _).2, (hr _ _).2, adjLeft_adjRight_comm]
  have hQh := L.legHs_herm
  have hQi := L.legHs_idem
  exact ⟨hU, hP, hp, hc, hg, hQi, hPi, hQh, hPh, hEh⟩

include L in
/-- **Lemma 15.43(iv), the lift at a place** of the distinguished classes: an object whose passage through the
host is unitary on the host and passes its product has a lift `X^♮`. -/
theorem liftAt_exists_shoreGen (hpc : IsPlace M sort pc)
    (cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ)
    (hU : HostUnitaryGen M K sort pc (cX [])) (hP : HostProductGen M K sort pc (cX [])) :
    Nonempty (LiftAt K sort pc Xo cX) :=
  liftAt_existsGen (L := L) (hostHyps_of_isPlaceGen (L := L) hpc hU hP) cX rfl

end Shores

end SymPlGH.Paper.Section15Steps
