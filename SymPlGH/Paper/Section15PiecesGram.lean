module

public import SymPlGH.Paper.Section15CentreMarginalSlices
public import SymPlGH.Paper.Section15CentreInsertionGram
public import SymPlGH.Paper.Section15GramTraceCount
public import SymPlGH.Paper.Section15BundlesLabelsActActual
public import SymPlGH.Paper.Section15PiecesCounts
public import SymPlGH.Paper.Section15StepsPairsProduct
public import SymPlGH.Paper.Section15CentreScaleAtFineCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndMomentHcut

/-!
# The Gram of the slices of the action of `J` is `d` times a projection (Lemma 15.17(b), Step 6)

The Gram matrix of the slices `ρ_λ` of the action `υ_J` of the bundle of `J` on the doubled wire has finitely many
power rays, so it is `ξ` times the orthogonal projection onto the support of the flattened slices (the powers rule),
with `ξ` real since the Gram is self-adjoint (`famGram_eq_ofReal_smul`). The unit of `J` acts as the identity, the
vector of the conjugate traces lies in the range of the lift `f` of the insertion of the centre, `f^* f = ct` with
`ct = |Γ₀| |S| |T| / (d |Γ|)` (`centreGramScale_eq_count`, (15.k)), and the first count for the centre acting through
`J` gives `n² d ct`; so `ξ = d` (`pieceAction_gram`).

Paper: Lemma 15.17(b), Step 6 ("The Gram of the slices"); (15.k); (15.marginal); Lemma 15.69.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes

variable {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]

/-- **A Gram that is a multiple of an orthogonal projection is a real multiple of it**: the Gram is self-adjoint. -/
theorem famGram_eq_ofReal_smul {F : H → Matrix Y Y ℂ} {c : ℂ} {Pm : Matrix H H ℂ} (hP : IsOrthProjection Pm)
    (hg : famGram F = c • Pm) : famGram F = ((c.re : ℝ) : ℂ) • Pm := by
  have hH : (famGram F).IsHermitian := by
    rw [famGram_eq]
    exact Matrix.isHermitian_conjTranspose_mul_self _
  rw [hg] at hH ⊢
  have hPh : Pm.IsHermitian := hP.hermitian
  ext i j
  have e := hH.apply i j
  have hp := hPh.apply i j
  simp only [Matrix.smul_apply, smul_eq_mul, star_mul'] at e ⊢
  rw [hp] at e
  by_cases h0 : Pm i j = 0
  · simp [h0]
  · have hs : star c = c := mul_right_cancel₀ h0 e
    have him : c.im = 0 := by
      have := congrArg Complex.im hs
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    congr 1
    apply Complex.ext <;> simp [him]

end SymPlGH.Paper.Section15Steps

namespace SymPlGH.Paper.Section15

namespace RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record.RNatCell SymPlGH.Paper.Section15Steps

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)

set_option quotPrecheck false

set_option hygiene false in
local notation "ZB" => centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)

variable (hper : 2 < period) (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

set_option hygiene false in
local notation "DtS" => cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)

set_option hygiene false in
local notation "GZ" => ((FineCut.centreCornerAt Yc.jFineCut).centreRefinedCut
  ((FineCut.centreCornerAt Yc.jFineCut).realizable (FineCut.readersRealizable _))
  (FineCut.summandBalanced Yc.jFineCut)).cutAlg.G

set_option hygiene false in
local notation "fJ" => centreJLift Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror

set_option hygiene false in
local notation "υJ" => bundlePairAct Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror


open Classical in
/-- **The scalar of the Gram of the lift of the insertion of the centre is `ct`** ((15.k)): `f^* f = ct` with
`(c_J / c_Z) |S| |T| = |Γ₀| |S| |T| / (d |Γ|)`, from `c_J / c_Z² = |Γ₀|`, `c_Z = (d k²)⁻¹`, `k² = |Γ|`. -/
theorem centreGramScale_eq_count (a : Fin (ZB).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc) :
    centreGramScale Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc =
      ((Finset.univ.filter fun g => g ∈ summandStabilizer (ZB) a).card : ℂ) *
          ((pair.rightSupport.card : ℂ) * pair.leftSupport.card) /
          ((Yc.hostDB : ℂ) * (Fintype.card (GZ) : ℂ)) := by
  have hJZ := pairLoopsScale_div_centreScale_sq Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    hpc true Yc.jFineCut a
  have hZ := centreScale_eq Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc Yc.jFineCut
  have hdB := Yc.hostDB_eq_fineCut Yc.jFineCut Yc.cellPadUnit_nonempty
  have hk := Yc.jFineCut_k_sq
  have hG := card_grades_centreCut Yc
  have hst := centreCut_gradesWithLoop_eq_stabilizer Yc a
  have hN : (Nat.card (gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt Yc.jFineCut))
      (centreCut_fullLoops (FineCut.centreCutCopiesAt Yc.jFineCut)) a) : ℂ) =
      ((Finset.univ.filter fun g => g ∈ summandStabilizer (ZB) a).card : ℂ) := by
    rw [hst, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hN] at hJZ
  have hW : (Fintype.card (stringWire Yc.d.conjMirror (loopWord true)) : ℂ) =
      (pair.rightSupport.card : ℂ) * pair.leftSupport.card := by
    simp [stringWire, loopWord, fineWire, FineProbeLabel, Fintype.card_prod, Fintype.card_coe, mul_comm]
  set cJ : ℂ := ((pairLoopsScale Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc true : ℝ) : ℂ)
  set cZ : ℂ := ((centreScale Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc : ℝ) : ℂ)
  have hcZ : cZ ≠ 0 := by
    have := (centreScale_pos Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).ne'
    simp only [cZ]
    exact_mod_cast this
  have hdB' : (Yc.jFineCut.vacuum.V.dB : ℂ) = (Yc.hostDB : ℂ) := by
    rw [← hdB]; push_cast; rfl
  have hJ : cJ / cZ = ((Finset.univ.filter fun g => g ∈ summandStabilizer (ZB) a).card : ℂ) * cZ := by
    rw [← hJZ]; field_simp
  unfold centreGramScale
  rw [hJ, hW, hZ, hdB', hk, hG]
  push_cast
  field_simp

open Classical in
/-- **Lemma 15.17(b), the Gram of the slices** (Step 6): the Gram matrix of the slices `ρ_λ` of the action `υ_J` of
the bundle of `J` on the doubled wire is `d` times the orthogonal projection onto the support of the slices
(`kerProj_isOrthProjection`), `d` the block dimension of the host of the cell. -/
theorem pieceAction_gram (L : CrossLaws (DtS)) (a : Fin (ZB).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc) :
    famGram (placeSlice (υJ hpc true)) = (Yc.hostDB : ℂ) • kerProj (famGramCols (placeSlice (υJ hpc true))) := by
  obtain ⟨c, hc⟩ := famGram_eq_smul_cols (placeSlice (υJ hpc true))
    (bundlePairAct_finitePowerRays Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc true)
  have hP := kerProj_isOrthProjection (famGramCols (placeSlice (υJ hpc true)))
  have hr := famGram_eq_ofReal_smul hP hc
  obtain ⟨w, hw⟩ := trace_slices_mem_range_centreJLift (M := Yc.M) (xfer := Yc.xfer) (roots := Yc.roots)
    (conj := Yc.conj) (keep := Yc.keep) (positive := Yc.positive) (d := Yc.d.conjMirror) (hpc := hpc)
  have hcount := sum_normSq_trace_centre Yc hper Hg Hz comp kc Dd L a hpc
  rw [← centreGramScale_eq_count Yc a hpc] at hcount
  have hY : (Fintype.card (Fin q₀ × Fin q₀) : ℂ) ≠ 0 := by
    have : 0 < q₀ := Yc.positive
    rw [Fintype.card_prod, Fintype.card_fin]
    exact_mod_cast (Nat.mul_pos this this).ne'
  have hξ := gramScalar_eq_of_insertion (placeSlice (υJ hpc true)) hP hr _
    (bundlePairAct_unit Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc true) (fJ hpc)
    (centreGramScale_ne Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)
    (centreJLift_gram (M := Yc.M) (xfer := Yc.xfer) (roots := Yc.roots) (conj := Yc.conj) (keep := Yc.keep)
      (positive := Yc.positive) (d := Yc.d.conjMirror) (hpc := hpc)) w hw hcount hY
  rw [hr, hξ]

/-- **Lemma 15.17(b), the Gram of the slices, as printed**: the Gram matrix of the slices of `υ_J` is `d` times a
projection. -/
theorem pieceAction_gram_projection (L : CrossLaws (DtS)) (a : Fin (ZB).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc) :
    ∃ Pm : Matrix _ _ ℂ, IsOrthProjection Pm ∧ famGram (placeSlice (υJ hpc true)) = (Yc.hostDB : ℂ) • Pm :=
  ⟨_, kerProj_isOrthProjection _, pieceAction_gram Yc hper Hg Hz comp kc Dd L a hpc⟩

end RNatCell

end SymPlGH.Paper.Section15
