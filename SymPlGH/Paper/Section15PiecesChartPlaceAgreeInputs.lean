module

public import SymPlGH.Paper.Section15PiecesChartPlaceReadings
public import SymPlGH.Paper.Section15PiecesChartPlaceAgreePlaces
public import SymPlGH.Paper.Section15PiecesChartSummandDimFinal
public import SymPlGH.Paper.Section15PiecesChartSignedFibreAlgSep
public import SymPlGH.Paper.Section15PiecesChartSignedFibreTrace
public import SymPlGH.Paper.Section15CentreScaleAtFineCut

/-!
# Every active pair lies at one common place, read in the fibre algebra at the cut (Lemma 15.72, Step 8)

At a central projection `e` of `𝒩` whose two actions agree on the lifts, with signed coordinates `ω` of the calculus of
the lifts at `e`, the fibre algebra `F = signedFibreAlg` of `𝔄̲` at `e` is special, and all
its graded-simple summands have the dimension `d` of the vacuum of a fine cut (`signedFibreAlg_blocks_k`). The lifts
cut by `e`, `L_e Θ′_c` on the word `[𝔄]`, are maps of the calculus (`Θ′_c` is a map of the lifts) and ideals for the
product `μ = L_e (1 ⊗ m̲)`: they are read as orthogonal even central idempotents of `F` with the sum `1`. A numbered
summand cut by `e`, `L_e 𝔭_i`, is read as the multiplication by an even central element `p_i` (`summandElt`); of trace
`d` it is the unit of one graded-simple summand, so it lies under exactly one `Θ′_c`. With the product of two lifts at different places killed by the balance, every
active pair lies at one common place.

* `zeroAlgThetaCut`: the cut `L_e Θ′_c` of the part at the place `c`, on the word `[𝔄]`;
* `zeroAlgThetaCut_mem`, `_herm`, `_idem`, `_orth`, `_sum`: the parts cut by `e` are orthogonal projections of the
  calculus with the sum `1`;
* `ZeroAlgThetaCutIdeal`: **the lifts cut by `e` are ideals for the bundled product** (the two identities);
* `zeroAlgInclScale_eq`, `summandCut_unit_closure`, `summandElt_τ_vacuum`: **the element `p_i` of a numbered summand at the
  cut has the trace `d`**;
* `exists_cutSummandAtPlace_of_readings`: **(c) under `e` every nonzero numbered summand lies at one place**;
* `cutSummand_common_place_of_readings`: **every active pair lies at one common place** (`hpt′`).

Paper: Lemma 15.72 (Step 8: the decomposition at the wire numbered `i` is the multiplication by a central even
idempotent, of dimension `d` in the coordinates; the lifts are ideals for the bundled product; under `e` each of the
two numbered summands lies in the lift at one place; the two places are one place); Lemma 15.67; (15.bundlesum).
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
local notation "HA" => (zeroAlgCode M xfer roots conj keep positive d hpc).H

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "cs" => chartSingleLift M xfer roots conj keep positive d hpc k (BA)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ΘA" => zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "μA" => cutOneKron M xfer roots conj keep positive d lxfer hpc R e
  (zeroMulWord M xfer roots conj keep positive d hpc)

/-! ### The trace of a numbered summand -/

/-- **The Gram scale of the inclusion of the centre is the dimension `d`** (Lemma 15.72, Step 8: `‖𝔭_i‖² / |G| = d`):
`((s c_Z)^{1/2})^{-2} = d_B`, with `s = |F_R| |F_L|`, `c_Z = (d_B k²)⁻¹` and `k² = s_R s_L = s` at a fine cut. -/
theorem zeroAlgInclScale_eq (cF : FineCut d) :
    zeroAlgInclScale M xfer roots conj keep positive d hpc = (cF.vacuum.V.dB : ℂ) := by
  have hZ := centreScale_eq M xfer roots conj keep positive d hpc cF
  have hk := cF.vacuum_k_sq
  have hs : ((cF.strands.KR.s : ℕ) : ℂ) * ((cF.strands.KL.s : ℕ) : ℂ) =
      (((fineCount d true * fineCount d (!true) : ℕ) : ℝ) : ℂ) := by
    push_cast
    rfl
  have hpos : (0 : ℝ) < ((fineCount d true * fineCount d (!true) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (d.root true).pos (d.root (!true)).pos
  have hZpos := centreScale_pos M xfer roots conj keep positive d hpc
  have hreal : zeroAlgScale M d * centreRoot M xfer roots conj keep positive d hpc =
      (((Real.sqrt ((fineCount d true * fineCount d (!true) : ℕ) : ℝ) *
        Real.sqrt (centreScale M xfer roots conj keep positive d hpc) : ℝ)) : ℂ) :=
    (Complex.ofReal_mul _ _).symm
  unfold zeroAlgInclScale
  rw [hreal, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    show (Real.sqrt ((fineCount d true * fineCount d (!true) : ℕ) : ℝ) *
        Real.sqrt (centreScale M xfer roots conj keep positive d hpc)) *
      (Real.sqrt ((fineCount d true * fineCount d (!true) : ℕ) : ℝ) *
        Real.sqrt (centreScale M xfer roots conj keep positive d hpc)) =
      ((fineCount d true * fineCount d (!true) : ℕ) : ℝ) * centreScale M xfer roots conj keep positive d hpc by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt hpos.le, Real.mul_self_sqrt hZpos.le],
    Complex.ofReal_mul, hZ, hk, hs]
  have hs0 : (((fineCount d true * fineCount d (!true) : ℕ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  rw [mul_inv, inv_inv, mul_comm (cF.vacuum.V.dB : ℂ), ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]

/-! ### The parts and the summands on the word `[𝔄]` -/

theorem wordLeft_single_eq (z : Fin k → ℂ) :
    Lf [BA] z = (zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R z).submatrix cs cs := by
  ext ⟨a, w⟩ ⟨b, w'⟩
  simp only [wordLeft, zeroAlgLeft, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, chartSingleLift,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Matrix.one_apply,
    (chartSingleWord M xfer roots conj keep positive d hpc (BA)).injective.eq_iff]

/-- **The cut `L_e Θ′_c` of the part at the place `c = (l, r)`**, on the word `[𝔄]`. -/
def zeroAlgThetaCut (O : OuterOpening (shoreFamily M)) (e : Fin k → ℂ) (l r : Fin (O.n + 2)) :
    Matrix (LL k [BA]) (LL k [BA]) ℂ :=
  cutWord M xfer roots conj keep positive d lxfer hpc R (BA) e (ΘA O l r)

theorem zeroAlgThetaCut_eq (O : OuterOpening (shoreFamily M)) (e : Fin k → ℂ) (l r : Fin (O.n + 2)) :
    zeroAlgThetaCut M xfer roots conj keep positive d lxfer hpc R O e l r =
      (zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e * ΘA O l r).submatrix cs cs := by
  unfold zeroAlgThetaCut cutWord
  rw [wordLeft_single_eq, Matrix.submatrix_mul_equiv]

theorem summandCut_eq (e : Fin k → ℂ) (i : Cs.X centreSortJ) :
    summandCut M xfer roots conj keep positive d lxfer hpc R e i =
      (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i).submatrix cs cs := by
  unfold summandCut zeroAlgSummandWord zeroAlgFirstCut
  rw [wordLeft_single_eq, Matrix.submatrix_mul_equiv]

theorem submatrix_cs_injective {A B : Matrix (Fin k × HA) (Fin k × HA) ℂ}
    (h : A.submatrix cs cs = B.submatrix cs cs) : A = B := by
  have := congrArg (fun T => T.submatrix (cs).symm (cs).symm) h
  simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using this

theorem zeroAlgThetaCut_mem (O : OuterOpening (shoreFamily M)) (e : Fin k → ℂ) {l r : Fin (O.n + 2)}
    (hΘ : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := BA) (B' := BA) (ΘA O l r)) :
    zeroAlgThetaCut M xfer roots conj keep positive d lxfer hpc R O e l r ∈ (CL e).maps [BA] [BA] :=
  cutWord_mem M xfer roots conj keep positive d lxfer hpc hper R (BA) e hΘ

section Parts

variable (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
  (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)

include hc in
theorem zeroAlgLeft_idem :
    zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e * zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e =
      zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e := by
  rw [← zeroAlgLeft_mul, hc.2.1]

include hc in
theorem zeroAlgThetaCut_herm (l r : Fin (O.n + 2)) :
    (zeroAlgThetaCut M xfer roots conj keep positive d lxfer hpc R O e l r)ᴴ =
      zeroAlgThetaCut M xfer roots conj keep positive d lxfer hpc R O e l r := by
  obtain ⟨h1, -, -⟩ := zeroAlgTheta_facts M xfer roots conj keep positive d lxfer hpc R O
  rw [zeroAlgThetaCut_eq, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_mul, (h1 l r).2.1,
    zeroAlgLeft_conjTranspose, hc.2.2, (h1 l r).2.2 e]

include hc in
theorem zeroAlgThetaCut_mul (l r l' r' : Fin (O.n + 2)) :
    zeroAlgThetaCut M xfer roots conj keep positive d lxfer hpc R O e l r *
        zeroAlgThetaCut M xfer roots conj keep positive d lxfer hpc R O e l' r' =
      (zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e * (ΘA O l r * ΘA O l' r')).submatrix cs cs := by
  obtain ⟨h1, -, -⟩ := zeroAlgTheta_facts M xfer roots conj keep positive d lxfer hpc R O
  rw [zeroAlgThetaCut_eq, zeroAlgThetaCut_eq, Matrix.submatrix_mul_equiv]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ΘA O l r), (h1 l r).2.2 e, Matrix.mul_assoc, ← Matrix.mul_assoc,
    zeroAlgLeft_idem M xfer roots conj keep positive d lxfer hpc R hc]

include hc in
theorem zeroAlgThetaCut_idem (l r : Fin (O.n + 2)) :
    zeroAlgThetaCut M xfer roots conj keep positive d lxfer hpc R O e l r *
        zeroAlgThetaCut M xfer roots conj keep positive d lxfer hpc R O e l r =
      zeroAlgThetaCut M xfer roots conj keep positive d lxfer hpc R O e l r := by
  obtain ⟨h1, -, -⟩ := zeroAlgTheta_facts M xfer roots conj keep positive d lxfer hpc R O
  rw [zeroAlgThetaCut_mul M xfer roots conj keep positive d lxfer hpc R O hc, (h1 l r).1, ← zeroAlgThetaCut_eq]

include hc in
theorem zeroAlgThetaCut_orth {l r l' r' : Fin (O.n + 2)} (hne : (l, r) ≠ (l', r')) :
    zeroAlgThetaCut M xfer roots conj keep positive d lxfer hpc R O e l r *
        zeroAlgThetaCut M xfer roots conj keep positive d lxfer hpc R O e l' r' = 0 := by
  obtain ⟨-, h2, -⟩ := zeroAlgTheta_facts M xfer roots conj keep positive d lxfer hpc R O
  rw [zeroAlgThetaCut_mul M xfer roots conj keep positive d lxfer hpc R O hc, h2 l r l' r' hne, Matrix.mul_zero]
  rfl

theorem zeroAlgThetaCut_sum :
    ∑ c ∈ Finset.univ.filter (fun l => O.sort l = false) ×ˢ Finset.univ.filter (fun r => O.sort r = true),
      zeroAlgThetaCut M xfer roots conj keep positive d lxfer hpc R O e c.1 c.2 = Lf [BA] e := by
  obtain ⟨-, -, h3⟩ := zeroAlgTheta_facts M xfer roots conj keep positive d lxfer hpc R O
  have hsum : ∀ (s : Finset (Fin (O.n + 2) × Fin (O.n + 2))),
      ∑ c ∈ s, zeroAlgThetaCut M xfer roots conj keep positive d lxfer hpc R O e c.1 c.2 =
        (zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e * ∑ c ∈ s, ΘA O c.1 c.2).submatrix cs cs := by
    intro s
    rw [Matrix.mul_sum]
    simp only [zeroAlgThetaCut_eq]
    ext a b
    simp only [Matrix.sum_apply, Matrix.submatrix_apply]
  rw [hsum, show (∑ c ∈ Finset.univ.filter (fun l => O.sort l = false) ×ˢ Finset.univ.filter (fun r => O.sort r = true),
      ΘA O c.1 c.2) = 1 from by rw [Finset.sum_product]; exact h3, Matrix.mul_one, ← wordLeft_single_eq]

end Parts

/-! ### The inputs at the cut -/

/-- **The lifts cut by `e` are ideals for the bundled product** (the print, Step 8: the lifts are ideals for the
bundled product; the lifts cut by `e` are objects of the calculus): for every place `c`,
`μ ((L_e Θ′_c) ⊗_𝒩 1) = (L_e Θ′_c) μ = μ (1 ⊗_𝒩 (L_e Θ′_c))`, `μ = L_e (1 ⊗ m̲)`. -/
def ZeroAlgThetaCutIdeal (O : OuterOpening (shoreFamily M)) (e : Fin k → ℂ) : Prop :=
  ∀ l r, O.sort l = false → O.sort r = true →
    μA * (show Matrix (LL k [BA, BA]) (LL k [BA, BA]) ℂ from
        LWP (zeroAlgThetaCut M xfer roots conj keep positive d lxfer hpc R O e l r) (Lf [BA] e)) =
        zeroAlgThetaCut M xfer roots conj keep positive d lxfer hpc R O e l r * μA ∧
      μA * (show Matrix (LL k [BA, BA]) (LL k [BA, BA]) ℂ from
        LWP (Lf [BA] e) (zeroAlgThetaCut M xfer roots conj keep positive d lxfer hpc R O e l r)) =
        zeroAlgThetaCut M xfer roots conj keep positive d lxfer hpc R O e l r * μA

section Fibre

variable {e : Fin k → ℂ} (he : regAlgProd (frobRegAlg R) e e = e) (hs : regAlgStar (frobRegAlg R) e = e)
  (hc : RegAlgCentral (frobRegAlg R) e)
  (hC : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc),
    wordRight M xfer roots conj keep positive d lxfer hpc R W e = wordLeft M xfer roots conj keep positive d lxfer hpc R W e)
  (ω : CutSignedCoords (CL e))

set_option quotPrecheck false in
set_option hygiene false in
local notation "DF" => signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω

theorem signedFibreData_μ : (DF).μ = μA := rfl

theorem signedFibreData_idm : (CL e).idm [BA] = Lf [BA] e := rfl

set_option maxHeartbeats 1600000 in
/-- **The closure of a numbered summand cut by `e` against the unit** (Lemma 15.72, Step 8):
`η^* (L_e 𝔭_i) η = c L_e` on the empty word, `c` the Gram scale of the inclusion of the centre. -/
theorem summandCut_unit_closure (i : Cs.X centreSortJ) :
    ((DF).η)ᴴ * (summandCut M xfer roots conj keep positive d lxfer hpc R e i * (DF).η) =
      zeroAlgInclScale M xfer roots conj keep positive d hpc • Lf [] e := by
  have hsub : Subsingleton (wordL M xfer roots conj keep positive d hpc []) := inferInstanceAs (Subsingleton Unit)
  set W := zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i with hWdef
  set uc := zeroUnitCol M xfer roots conj keep positive d hpc with hucdef
  have hW : W * Lf [BA] e = Lf [BA] e * W :=
    (zeroAlgSummandWord_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R i).2.1 e
  have hL := wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he [BA]
  have hL0 := wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he []
  have hLu := wordLeft_one_kron_comm M xfer roots conj keep positive d lxfer hpc R e uc
  let ψ : LL k [] → Fin k × Unit := fun p => (p.1, ())
  have hu : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uc) =
      (zeroAlgUnitBeside M xfer roots conj keep positive d hpc (k := k)).submatrix cs ψ := by
    ext ⟨a, x, t⟩ ⟨b, t'⟩
    rfl
  have hY : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uc)ᴴ * W * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uc) =
      zeroAlgInclScale M xfer roots conj keep positive d hpc • 1 := by
    rw [hu, Matrix.conjTranspose_submatrix, hWdef, zeroAlgSummandWord, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, zeroAlgSummand_unit_closure]
    ext ⟨a, t⟩ ⟨b, t'⟩
    have htt : t = t' := Subsingleton.elim _ _
    subst htt
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, ψ, Prod.mk.injEq, and_true]
  have hη : (DF).η = Lf [BA] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uc) := rfl
  have hηH : ((DF).η)ᴴ = ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uc)ᴴ * Lf [BA] e := by
    rw [hη, Matrix.conjTranspose_mul, wordLeft_conjTranspose M xfer roots conj keep positive d lxfer hpc R, hs]
  rw [hηH, hη]
  show ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uc)ᴴ * Lf [BA] e * (Lf [BA] e * W * (Lf [BA] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uc))) = _
  rw [hLu]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Lf [BA] e) (Lf [BA] e), hL, ← Matrix.mul_assoc (Lf [BA] e) W, ← hW, Matrix.mul_assoc W,
    ← Matrix.mul_assoc (Lf [BA] e) ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uc), hLu, Matrix.mul_assoc, hL0,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hY, Matrix.smul_mul, Matrix.one_mul]

set_option maxHeartbeats 1600000 in
/-- **The trace of the element of a numbered summand is the dimension `d`** (Lemma 15.72, Step 8: the dimension in
the coordinates of the part at the wire numbered `i` is `‖𝔭_i‖² / |G| = d`). -/
theorem summandElt_τ_vacuum (cF : FineCut d) (i : Cs.X centreSortJ) :
    (signedFibreAlg M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).τ
      (summandElt M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω i) = (cF.vacuum.V.dB : ℂ) := by
  have hm := summandCut_mem M xfer roots conj keep positive d lxfer hpc hper R e i
  have hPη := cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he (DF).mη hm
  have h := (DF).τ_fibreReading_unit rfl hm hPη
  rw [summandCut_unit_closure M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω i, map_smul,
    show Lf [] e = (CL e).idm [] from rfl, ω.id, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    zeroAlgInclScale_eq M xfer roots conj keep positive d hpc cF] at h
  exact h

set_option maxHeartbeats 1600000 in
/-- **The parts cut by `e` are ideal maps of the algebra of `𝔄̲` at `e`.** -/
theorem zeroAlgThetaCut_isIdealMap (O : OuterOpening (shoreFamily M))
    (hΘ : ∀ l r, O.sort l = false → O.sort r = true →
      IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := BA) (B' := BA) (ΘA O l r))
    (hI : ZeroAlgThetaCutIdeal M xfer roots conj keep positive d lxfer hpc R O e)
    {l r : Fin (O.n + 2)} (hl : O.sort l = false) (hr : O.sort r = true) :
    (DF).IsIdealMap (zeroAlgThetaCut M xfer roots conj keep positive d lxfer hpc R O e l r) := by
  have hm := zeroAlgThetaCut_mem M xfer roots conj keep positive d lxfer hpc hper R O e (hΘ l r hl hr)
  have hI1 := cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [BA]
  exact ⟨hm, cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R he hc hC hm hI1,
    cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R he hc hC hI1 hm,
    (hI l r hl hr).1, (hI l r hl hr).2⟩

include he hs hc hC ω in
set_option maxHeartbeats 1600000 in
/-- **(c): under `e` every nonzero numbered summand lies at one place, read in the fibre algebra at `e`** (Lemma
15.72, Step 8). -/
theorem exists_cutSummandAtPlace_of_readings (O : OuterOpening (shoreFamily M))
    (hcp : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hΘ : ∀ l r, O.sort l = false → O.sort r = true →
      IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := BA) (B' := BA) (ΘA O l r))
    (hI : ZeroAlgThetaCutIdeal M xfer roots conj keep positive d lxfer hpc R O e)
    (cF : FineCut d) {g : ℕ} (hg0 : 0 < g) (hg : (cF.vacuum.V.dB : ℂ) = g)
    (i : Cs.X centreSortJ) (h0 : zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ≠ 0) :
    ∃ l r, O.sort l = false ∧ O.sort r = true ∧ CutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O e i l r := by
  set s := Finset.univ.filter (fun l => O.sort l = false) ×ˢ Finset.univ.filter (fun r => O.sort r = true) with hsdef
  have mem : ∀ c ∈ s, O.sort c.1 = false ∧ O.sort c.2 = true := fun c hc' => by
    rw [hsdef, Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hc'
    exact ⟨hc'.1.2, hc'.2.2⟩
  have hd := signedFibreAlg_blocks_k M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω cF hg0 hg
  have hL : (DF).fibreReading (summandCut M xfer roots conj keep positive d lxfer hpc R e i) =
      (DF).fibreAlgebra.leftMat (summandElt M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω i) :=
    signedFibreAlg_summand_leftMat M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω i
  have hp := summandElt_evenCentral M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω i
  have hGm := summandCut_mem M xfer roots conj keep positive d lxfer hpc hper R e i
  have hGh : (summandCut M xfer roots conj keep positive d lxfer hpc R e i)ᴴ =
      summandCut M xfer roots conj keep positive d lxfer hpc R e i := by
    rw [summandCut_eq, Matrix.conjTranspose_submatrix, zeroAlgFirstCut_herm M xfer roots conj keep positive d lxfer hpc R hcp]
  have hGG : summandCut M xfer roots conj keep positive d lxfer hpc R e i *
      summandCut M xfer roots conj keep positive d lxfer hpc R e i =
        summandCut M xfer roots conj keep positive d lxfer hpc R e i := by
    rw [summandCut_eq, Matrix.submatrix_mul_equiv, zeroAlgFirstCut_idem M xfer roots conj keep positive d lxfer hpc R hcp]
  have hG0 : summandCut M xfer roots conj keep positive d lxfer hpc R e i ≠ 0 := by
    intro h
    apply h0
    apply submatrix_cs_injective M xfer roots conj keep positive d hpc
    rw [← summandCut_eq, h]
    rfl
  obtain ⟨c, hcs, hcG⟩ := (DF).exists_part_of_ideals_tau
    (fun P Q hP hQ => cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he hQ hP)
    hg0 (by exact hd) s (fun c => zeroAlgThetaCut M xfer roots conj keep positive d lxfer hpc R O e c.1 c.2)
    (fun c hc' => zeroAlgThetaCut_isIdealMap M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω O hΘ hI
      (mem c hc').1 (mem c hc').2)
    (fun c _ => zeroAlgThetaCut_herm M xfer roots conj keep positive d lxfer hpc R O hcp c.1 c.2)
    (fun c _ => zeroAlgThetaCut_idem M xfer roots conj keep positive d lxfer hpc R O hcp c.1 c.2)
    (fun c _ c' _ hne => zeroAlgThetaCut_orth M xfer roots conj keep positive d lxfer hpc R O hcp (by simpa using hne))
    (zeroAlgThetaCut_sum M xfer roots conj keep positive d lxfer hpc R O)
    hGm hGh hGG hL hp ((summandElt_τ_vacuum M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω cF i).trans hg) hG0
  refine ⟨c.1, c.2, (mem c hcs).1, (mem c hcs).2, ?_⟩
  obtain ⟨h1, -, -⟩ := zeroAlgTheta_facts M xfer roots conj keep positive d lxfer hpc R O
  have hcut := zeroAlgLeft_idem M xfer roots conj keep positive d lxfer hpc R hcp
  rw [zeroAlgThetaCut_eq, summandCut_eq, Matrix.submatrix_mul_equiv] at hcG
  have hcG' := submatrix_cs_injective M xfer roots conj keep positive d hpc hcG
  unfold CutSummandAtPlace
  have hF' : zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i =
      zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e * zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i := by
    unfold zeroAlgFirstCut
    rw [← Matrix.mul_assoc, hcut]
  conv_lhs => rw [hF', ← Matrix.mul_assoc, (h1 c.1 c.2).2.2 e]
  exact hcG'

include he hs hc hC ω in
set_option maxHeartbeats 1600000 in
/-- **Every active pair lies at one common place** (Lemma 15.72, Step 8; `hpt′`), read in the fibre algebra of `𝔄̲`
at `e`: the lifts cut by `e` are maps of the calculus and ideals for the bundled product, and the bundled product
vanishes on the product of two lifts at different places. Then for every pair `i, j` on which the chart of `G` cut by
`e` is not zero, both summands lie in the lift at one place `(l, r)`. -/
theorem cutSummand_common_place_of_readings (O : OuterOpening (shoreFamily M))
    (hcp : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hpass : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (hπ : ThetaPairBalanceVanishes M xfer roots conj keep positive d lxfer hpc R O)
    (hΘ : ∀ l r, O.sort l = false → O.sort r = true →
      IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := BA) (B' := BA) (ΘA O l r))
    (hI : ZeroAlgThetaCutIdeal M xfer roots conj keep positive d lxfer hpc R O e)
    (cF : FineCut d) {g : ℕ} (hg0 : 0 < g) (hg : (cF.vacuum.V.dB : ℂ) = g)
    {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ} :
    ∀ i j : Cs.X centreSortJ, (∃ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a ≠ 0) →
    ∃ l r, O.sort l = false ∧ O.sort r = true ∧
      CutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O e i l r ∧
        CutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O e j l r := by
  intro i j hact
  obtain ⟨h0i, h0j⟩ := zeroAlgFirstCut_ne_zero_of_active M xfer roots conj keep positive d lxfer hpc R hcp hpass i j hact
  obtain ⟨l, r, hl, hr, hi⟩ := exists_cutSummandAtPlace_of_readings M xfer roots conj keep positive d lxfer hpc hper R
    he hs hc hC ω O hcp hΘ hI cF hg0 hg i h0i
  obtain ⟨l', r', hl', hr', hj⟩ := exists_cutSummandAtPlace_of_readings M xfer roots conj keep positive d lxfer hpc hper R
    he hs hc hC ω O hcp hΘ hI cF hg0 hg j h0j
  have heq := cutSummand_places_eq_of_active M xfer roots conj keep positive d lxfer hpc R O hcp hpass hπ i j hl hr hl'
    hr' hi hj hact
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ heq
  exact ⟨l, r, hl, hr, hi, hj⟩

end Fibre

end SymPlGH.Paper.Section15Steps
