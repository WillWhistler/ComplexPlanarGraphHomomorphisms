module

public import SymPlGH.Paper.Section15Lemma1575PrintedT2eDefs
public import SymPlGH.Paper.Section15KoszulReadIsometry
public import SymPlGH.Paper.Section15PiecesChartDualMetric
public import SymPlGH.Paper.Section15PiecesChartDomainAppendRead
public import SymPlGH.Paper.Section15Lemma1575SignedGlue
public import SymPlGH.Paper.Section15PiecesChartStringDomainCalc

/-!
# Lemma 15.75 (T2e): an isometric reading reads the adjoint element as the adjoint matrix

* `eq_conjTranspose_of_traces`: two matrices `A`, `B` with `tr(A^* A) = tr(B^* B) = tr(A B)` satisfy `A = B^*`;
* `readingKeepsAdjoints_of_iso`: **a reading of the algebra of a string that is isometric** (`ReadIso`, a positive
  multiple of the trace form on the coordinate space) **keeps adjoints**: with the physical metric of the chart
  (`ChartDualMetric`), the charts of the vectors at `e`, the identity `(L_e ⊗ 1) T` of `eT` self-adjoint, and the
  product of two vectors at `e` a vector at `e` read as the product, the reading of the adjoint element is the adjoint
  matrix.

Paper: Lemma 15.75 (T2e); clause (AL4).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- The trace form `tr(B^* B)` is fixed by the star. -/
theorem star_trace_form {S : Type} [Fintype S] (B : Matrix S S ℂ) : star (Bᴴ * B).trace = (Bᴴ * B).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- **Two matrices with `tr(A^* A) = tr(B^* B) = tr(A B)` satisfy `A = B^*`**: the trace form of `A - B^*` vanishes. -/
theorem eq_conjTranspose_of_traces {S : Type} [Fintype S] [DecidableEq S] {A B : Matrix S S ℂ}
    (hA : (Aᴴ * A).trace = (Bᴴ * B).trace) (hAB : (A * B).trace = (Bᴴ * B).trace) : A = Bᴴ := by
  have hBB : (B * Bᴴ).trace = (Bᴴ * B).trace := Matrix.trace_mul_comm _ _
  have hBA : (B * A).trace = (Bᴴ * B).trace := by rw [Matrix.trace_mul_comm, hAB]
  have hAhBh : (Aᴴ * Bᴴ).trace = (Bᴴ * B).trace := by
    rw [← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose, hBA, star_trace_form]
  have h0 : ((A - Bᴴ)ᴴ * (A - Bᴴ)).trace = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, hA, hAhBh, hBA, hBB]
    ring
  have := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0
  exact sub_eq_zero.mp this

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bc" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "sL" => chartSingleLift M xfer roots conj keep positive d hpc k

set_option quotPrecheck false in
set_option hygiene false in
local notation "DWn" => fun (n : ℕ) => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc



set_option quotPrecheck false in
set_option hygiene false in
local notation "W" => zw ys.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "Im" => LinearMap.range (Matrix.toLin' (ω.ω W W (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs)))

/-- **An isometric reading keeps adjoints** (Lemma 15.75 (T2e), clause (AL4)). For a reading `Ξ` of the algebra of
the string `ys` at `e` (`ReadingLaws`) which is a multiple `ν` of the trace form on the coordinate space, the physical
metric `tr(ch(z)^* ch(w)) = tr L_e · δ ⟨ω z, ω w⟩` of the charts of the vectors at `e` with `tr L_e · δ ≠ 0`, the
unit column fixed by the domain projection, the identity `(L_e ⊗ 1) T` of `eT` self-adjoint, and for two vectors `z′`, `z`
at `e` a vector at `e` whose chart is the product of the charts and whose reading is the product of the readings:
the reading of a vector `z′` whose chart is the adjoint of that of `z` is the adjoint of the reading of `z`. -/
theorem readingKeepsAdjoints_of_iso (e : Fin k → ℂ)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (ys : List (Cs.X pieceSort)) (pairs : Fin ys.length → Cs.X centreSortJ × Cs.X centreSortJ)
    (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw : Matrix (wordL M xfer roots conj keep positive d hpc W) (wordL M xfer roots conj keep positive d hpc W) ℂ)
    (one : LL k W → ℂ) (m : Matrix (LL k W) (LL k (W ++ W)) ℂ)
    (S : Type) [Fintype S] [DecidableEq S] (par : S → ZMod 2)
    (Ξ : (ω.S W → ℂ) →ₗ[ℂ] Matrix S S ℂ)
    (RL : ReadingLaws M xfer roots conj keep positive d lxfer hpc hper R e ω ys pairs μ Sw one m S par Ξ)
    {ν δ : ℂ} (hiso : ReadIso Im Ξ ν)
    (hmet : ChartDualMetric M xfer roots conj keep positive d lxfer hpc hper R e ω ys pairs δ)
    (hδ : (leftMulR (frobRegAlg R) e).trace * δ ≠ 0)
    (hPone : stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs *
      vecCol M xfer roots conj keep positive d lxfer hpc R W one = vecCol M xfer roots conj keep positive d lxfer hpc R W one)
    (hE : ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) ys.length) ((DWn) ys.length) ℂ)) *
      pieceString M xfer roots conj keep positive d lxfer hpc R ys)ᴴ =
      (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) ys.length) ((DWn) ys.length) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R ys)
    (hprod : ∀ z ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] W,
      stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs * z = z →
      ∀ z' ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] W,
      stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs * z' = z' →
      ∃ y ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] W,
        stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs * y = y ∧
        pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys (mapUnitVec M xfer roots conj keep positive d lxfer hpc R y) =
          pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys (mapUnitVec M xfer roots conj keep positive d lxfer hpc R z') *
            pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys (mapUnitVec M xfer roots conj keep positive d lxfer hpc R z) ∧
        Ξ (stringColOf (ω.ω [] W y)) = Ξ (stringColOf (ω.ω [] W z')) * Ξ (stringColOf (ω.ω [] W z))) :
    ReadingKeepsAdjoints M xfer roots conj keep positive d lxfer hpc hper R e ω ys pairs S Ξ := by
  intro z hz hPz z' hz' hPz' hch
  obtain ⟨-, -, hunitRL, -, -, -, himg, -, -, -, -, -, -, ⟨hone1, hone2⟩, hlast⟩ := RL
  have hcol : ∀ y ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] W,
      stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs * y = y →
      stringColOf (ω.ω [] W y) ∈ Im := fun y hy hPy => hlast y hy hPy
  have hu := hcol _ hone1 hPone
  set E := (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) ys.length) ((DWn) ys.length) ℂ)) *
    pieceString M xfer roots conj keep positive d lxfer hpc R ys with hEdef
  -- the chart of a vector at `e` is fixed by the identity of `eT`
  have hfix : ∀ y ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] W,
      stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs * y = y → E * pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys (mapUnitVec M xfer roots conj keep positive d lxfer hpc R y) = pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys (mapUnitVec M xfer roots conj keep positive d lxfer hpc R y) := by
    intro y hy hPy
    have hmem : mapUnitVec M xfer roots conj keep positive d lxfer hpc R y ∈
        stringDomain M xfer roots conj keep positive d lxfer hpc R e ys.length pairs :=
      chart_close_mapUnit_mem M xfer roots conj keep positive d lxfer hpc R hPy
    exact ((himg _).mp ⟨_, hmem, rfl⟩).1
  set A := Ξ (stringColOf (ω.ω [] W z'))
  set B := Ξ (stringColOf (ω.ω [] W z))
  set c := stringColOf (ω.ω [] W z)
  set c' := stringColOf (ω.ω [] W z')
  -- the norms of `c` and `c'` agree
  have hnorm : star c' ⬝ᵥ c' = star c ⬝ᵥ c := by
    have h1 := hmet hz' hz' hPz' hPz'
    have h2 := hmet hz hz hPz hPz
    rw [hch, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm, h2] at h1
    have h1' : (leftMulR (frobRegAlg R) e).trace * δ * (star c' ⬝ᵥ c') =
        (leftMulR (frobRegAlg R) e).trace * δ * (star c ⬝ᵥ c) := h1.symm
    exact mul_left_cancel₀ hδ h1'
  have hA : (Aᴴ * A).trace = (Bᴴ * B).trace := by
    rw [hiso _ (hcol z' hz' hPz') _ (hcol z' hz' hPz'), hiso _ (hcol z hz hPz) _ (hcol z hz hPz), hnorm]
  -- the product
  obtain ⟨y, hy, hPy, hchy, hΞy⟩ := hprod z hz hPz z' hz' hPz'
  have hu1 : Ξ (stringColOf (ω.ω [] W (vecCol M xfer roots conj keep positive d lxfer hpc R W one))) = 1 := hone2
  have htrAB : (A * B).trace = ν * (star (stringColOf (ω.ω [] W (vecCol M xfer roots conj keep positive d lxfer hpc R W one))) ⬝ᵥ stringColOf (ω.ω [] W y)) := by
    rw [← hiso _ hu _ (hcol y hy hPy), hu1, Matrix.conjTranspose_one, Matrix.one_mul, hΞy]
  -- the unit pairing of the product through the physical metric
  have hmy := hmet hone1 hy hPone hPy
  have hchone : pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys (mapUnitVec M xfer roots conj keep positive d lxfer hpc R (vecCol M xfer roots conj keep positive d lxfer hpc R W one)) = E := by
    have hu' : mapUnitVec M xfer roots conj keep positive d lxfer hpc R (vecCol M xfer roots conj keep positive d lxfer hpc R W one) = one :=
      vecCol_mulVec_unitVecNil M xfer roots conj keep positive d lxfer hpc R W one
    rw [hu']
    exact hunitRL.2
  rw [hchone, hE, hchy, ← Matrix.mul_assoc, hfix z' hz' hPz', hch] at hmy
  have h2 := hmet hz hz hPz hPz
  rw [h2] at hmy
  have hdot : star (stringColOf (ω.ω [] W (vecCol M xfer roots conj keep positive d lxfer hpc R W one))) ⬝ᵥ
      stringColOf (ω.ω [] W y) = star c ⬝ᵥ c := (mul_left_cancel₀ hδ hmy).symm
  have hB : (Bᴴ * B).trace = ν * (star c ⬝ᵥ c) := hiso _ (hcol z hz hPz) _ (hcol z hz hPz)
  have hAB : (A * B).trace = (Bᴴ * B).trace := by rw [htrAB, hdot, hB]
  exact eq_conjTranspose_of_traces hA hAB

/-- **The product of two vectors at `e` is a vector at `e`, read as the product** (Lemma 15.75 (T2e)): at a numbered
central cut `e` in `𝒞`, with the domain projection idempotent, for a reading of the algebra of the string, the
product `m (z′ ⊗ z)` of two vectors at `e` fixed by the domain projection is a vector at `e` fixed by it, its chart is
the product of the charts and its reading the product of the readings. -/
theorem readingLaws_product (O : OuterOpening (shoreFamily M)) (e : Fin k → ℂ)
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (ys : List (Cs.X pieceSort)) (pairs : Fin ys.length → Cs.X centreSortJ × Cs.X centreSortJ)
    (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw : Matrix (wordL M xfer roots conj keep positive d hpc W) (wordL M xfer roots conj keep positive d hpc W) ℂ)
    (one : LL k W → ℂ) (m : Matrix (LL k W) (LL k (W ++ W)) ℂ)
    (S : Type) [Fintype S] [DecidableEq S] (par : S → ZMod 2)
    (Ξ : (ω.S W → ℂ) →ₗ[ℂ] Matrix S S ℂ)
    (RL : ReadingLaws M xfer roots conj keep positive d lxfer hpc hper R e ω ys pairs μ Sw one m S par Ξ)
    (hP : stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs *
      stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs =
      stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs) :
    ∀ z ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] W,
      stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs * z = z →
      ∀ z' ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] W,
      stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs * z' = z' →
      ∃ y ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] W,
        stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs * y = y ∧
        pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys (mapUnitVec M xfer roots conj keep positive d lxfer hpc R y) =
          pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys (mapUnitVec M xfer roots conj keep positive d lxfer hpc R z') *
            pieceStringChart M xfer roots conj keep positive d lxfer hpc R e ys (mapUnitVec M xfer roots conj keep positive d lxfer hpc R z) ∧
        Ξ (stringColOf (ω.ω [] W y)) = Ξ (stringColOf (ω.ω [] W z')) * Ξ (stringColOf (ω.ω [] W z)) := by
  intro z hz hPz z' hz' hPz'
  obtain ⟨-, hprodRL, -, -, -, -, -, -, hm, hvec, -, hmul, -, -, hlast⟩ := RL
  have hact := chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC
  set v := mapUnitVec M xfer roots conj keep positive d lxfer hpc R z
  set v' := mapUnitVec M xfer roots conj keep positive d lxfer hpc R z'
  have hzv : vecCol M xfer roots conj keep positive d lxfer hpc R W v = z :=
    vecCol_mapUnitVec_of_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R hc.1 hz
  have hzv' : vecCol M xfer roots conj keep positive d lxfer hpc R W v' = z' :=
    vecCol_mapUnitVec_of_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R hc.1 hz'
  have hvD : v ∈ stringDomain M xfer roots conj keep positive d lxfer hpc R e ys.length pairs :=
    chart_close_mapUnit_mem M xfer roots conj keep positive d lxfer hpc R hPz
  have hvD' : v' ∈ stringDomain M xfer roots conj keep positive d lxfer hpc R e ys.length pairs :=
    chart_close_mapUnit_mem M xfer roots conj keep positive d lxfer hpc R hPz'
  obtain ⟨hpD, hpch⟩ := hprodRL v' hvD' v hvD
  set p := liftChartProduct (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R ys.length)
    (stringMul M xfer roots conj keep positive d hpc μ ys.length) v' v
  have hy : m * liftWordProd M xfer roots conj keep positive d lxfer hpc R z' z =
      vecCol M xfer roots conj keep positive d lxfer hpc R W p := by
    have := hvec v' hvD' v hvD (by rw [hzv']; exact hz') (by rw [hzv]; exact hz)
    rw [hzv', hzv] at this
    exact this
  have hymem : m * liftWordProd M xfer roots conj keep positive d lxfer hpc R z' z ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] W :=
    cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1
      (cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.1 hact hz' hz) hm
  refine ⟨m * liftWordProd M xfer roots conj keep positive d lxfer hpc R z' z, hymem, ?_, ?_, ?_⟩
  · rw [hy]
    exact chart_domain_fix_vecCol M xfer roots conj keep positive d lxfer hpc hper R O hc hC ys.length pairs hP hpD
  · have hu' : mapUnitVec M xfer roots conj keep positive d lxfer hpc R (vecCol M xfer roots conj keep positive d lxfer hpc R W p) = p :=
      vecCol_mulVec_unitVecNil M xfer roots conj keep positive d lxfer hpc R W p
    rw [hy, hu']
    exact hpch
  · rw [← omega_mul_cols M xfer roots conj keep positive d lxfer hpc hper R e ω hc.2.1 hc.1 hact hm hz' hz]
    exact hmul _ (hlast z' hz' hPz') _ (hlast z hz hPz)

/-- **An isometric reading keeps adjoints**, at a numbered central cut in `𝒞` with the domain projection idempotent
(Lemma 15.75 (T2e), clause (AL4)): `readingKeepsAdjoints_of_iso` with the product and the unit supplied by the
reading, and the vectors of the operators of the kind of (T2e). -/
theorem readingKeepsAdjoints_of_iso_at (O : OuterOpening (shoreFamily M)) (e : Fin k → ℂ)
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (ys : List (Cs.X pieceSort)) (pairs : Fin ys.length → Cs.X centreSortJ × Cs.X centreSortJ)
    (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw : Matrix (wordL M xfer roots conj keep positive d hpc W) (wordL M xfer roots conj keep positive d hpc W) ℂ)
    (one : LL k W → ℂ) (m : Matrix (LL k W) (LL k (W ++ W)) ℂ)
    (S : Type) [Fintype S] [DecidableEq S] (par : S → ZMod 2)
    (Ξ : (ω.S W → ℂ) →ₗ[ℂ] Matrix S S ℂ)
    (RL : ReadingLaws M xfer roots conj keep positive d lxfer hpc hper R e ω ys pairs μ Sw one m S par Ξ)
    (hP : stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs *
      stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs =
      stringDomainProj M xfer roots conj keep positive d lxfer hpc R e ys.length pairs)
    {ν δ : ℂ} (hiso : ReadIso Im Ξ ν)
    (hmet : ChartDualMetric M xfer roots conj keep positive d lxfer hpc hper R e ω ys pairs δ)
    (hδ : (leftMulR (frobRegAlg R) e).trace * δ ≠ 0)
    (hE : ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) ys.length) ((DWn) ys.length) ℂ)) *
      pieceString M xfer roots conj keep positive d lxfer hpc R ys)ᴴ =
      (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) ys.length) ((DWn) ys.length) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R ys)
    (hkind : KindHasVector M xfer roots conj keep positive d lxfer hpc hper R e ys pairs) :
    ReadingLawsStar M xfer roots conj keep positive d lxfer hpc hper R e ω ys pairs μ Sw one m S par Ξ :=
  ⟨RL, readingKeepsAdjoints_of_iso M xfer roots conj keep positive d lxfer hpc hper R e ω ys pairs μ Sw one m S par Ξ
    RL hiso hmet hδ
    (chart_domain_fix_vecCol M xfer roots conj keep positive d lxfer hpc hper R O hc hC ys.length pairs hP RL.2.2.1.1)
    hE (readingLaws_product M xfer roots conj keep positive d lxfer hpc hper R O e hc hC ω ys pairs μ Sw one m S par Ξ RL hP), hkind⟩

end SymPlGH.Paper.Section15Steps
