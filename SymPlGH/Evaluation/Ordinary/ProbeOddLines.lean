module

public import SymPlGH.Evaluation.Ordinary.ProbeOddLift
public import SymPlGH.Evaluation.Ordinary.OddChartPlace
public import SymPlGH.Evaluation.Ordinary.ProbePinchNatural

@[expose] public section

attribute [local simp] Function.swap

/-!
# The two-control test of the odd lines on an ordinary sheet

Lemmas 17.7 and 17.8.

* **The setting.** The blocks of the passage of the probe over a strand are a `StrandFamily`
  (`probeStrands`). The odd strand is presented on the pair by the chart of the reference field
  `W(r₀)` (`probeRefChart`). The passage of the pair commutes with its range projection on the probe
  (`probeRefChart_rangeInvariant`).
* **The reference line.** It is the state `j ĝ` with `ĝ` a multiple of `W(r₀)` (`fieldT_chart`), and
  it is transparent. So every row of the support of `W(r₀)` is a row where the odd passage has final
  projection `M` (`odd_range_of_fixed`).
* **Lemma 17.7 on the probe** (`probe_odd_range`). Given the finite type of the closed operator
  `(Σ M_y(x) N_(yx) N_(yx)* M_y(x)) P` (`OddRangeRays`), the final projection of every odd block is
  the strand block.
* **The odd line of residue `r`** is `j ĝ` with `ĝ` a multiple of `W(r)` (`lineT_chart`). On a row
  of the support of `W(r)` the two-control test of the line has a good row (`lineT_good_of_rays`),
  which gives the commutation of the transport with the passage for the line (`lineT_transport_commutes_of_rays`).
* **The dual line** is the conjugate with the strands exchanged. Its transport is the adjoint
  (`transportMatrix_pairDual`), so it commutes with the blocks as well
  (`dualLineT_transport_commutes_of_rays`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix ChannelProjection
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The passage of the pair over a strand is unitary, in its blocks. -/
theorem probeBlock_col_unit {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (x x' : Fin n) :
    ∑ y, probeBlock D PK y x' * probeBlock D PK y x = if x = x' then 1 else 0 := by
  have hiso : (pairCross D PK)ᴴ * pairCross D PK = 1 :=
    crossing_isometry (codeAlphabet D PK) (codeCross D PK)
      (fun ℓ ℓ' => structuralCross_unitary D ℓ ℓ') pair strand
  ext a b
  have h := congrFun (congrFun hiso (a, x')) (b, x)
  have hM : ∀ y c, probeBlock D PK y x' a c = star (pairCross D PK (y, c) (a, x')) := fun y c => by
    have := congrFun (congrFun (probeBlock_conjTranspose D PK y x') a) c
    rw [← this]
    rfl
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, hM]
  have h' : ∑ yc : Fin n × (Fin n × Fin n), star (pairCross D PK yc (a, x')) * pairCross D PK yc (b, x) =
      if a = b ∧ x' = x then 1 else 0 := by
    simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] using h
  change ∑ y : Fin n, ∑ c : Fin n × Fin n, star (pairCross D PK (y, c) (a, x')) *
    pairCross D PK (y, c) (b, x) = _
  rw [← Fintype.sum_prod_type (f := fun yc : Fin n × (Fin n × Fin n) =>
    star (pairCross D PK yc (a, x')) * pairCross D PK yc (b, x))]
  rw [h']
  by_cases hx : x = x'
  · subst hx; simp [Matrix.one_apply]
  · simp [hx, Ne.symm hx]

/-- **The blocks of the passage of the probe over a strand** on the range of the pinching. -/
def probeStrands (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M) :
    StrandFamily (Fin L.order × Fin L.order) L.order where
  P := pinchChannel (liftAtoms L frt)
  M := probeBlock (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
  P_idem := (pinch_orth (liftAtoms L frt)).idempotent
  P_herm := (pinch_orth (liftAtoms L frt)).hermitian
  M_idem := lift_probeBlock_idem L hdiag scale frt
  M_herm := probeBlock_conjTranspose (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
  M_P := probeBlock_comm_of_natural (lift_pairCross_pinch L hdiag scale frt)
  row_orth := lift_probeBlock_orth L hdiag scale frt
  row_sum := probeBlock_row_sum
  col_unit := probeBlock_col_unit _ _

/-- The norm of the reference field. -/
abbrev probeRefNorm (r₀ : ℕ) : ℂ := chartNorm (fun a => liftMoment L a r₀)

/-- The vector `φ = U conj W(r₀) / ‖W(r₀)‖`. -/
abbrev probeRefPhi (r₀ : ℕ) : Fin L.order → ℂ := liftPhi L r₀ (probeRefNorm L r₀)

/-- The norm of the probe reference state is nonzero for a nonzero lift moment. -/
theorem probeRefNorm_ne_zero {r₀ : ℕ} (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) : probeRefNorm L r₀ ≠ 0 := by
  intro h
  have h1 := chartNorm_mul_star (fun a => liftMoment L a r₀)
  rw [show chartNorm (fun a => liftMoment L a r₀) = probeRefNorm L r₀ from rfl, h, zero_mul] at h1
  exact momentNorm_ne_zero L hW₀ (h1.symm.trans rfl)

/-- The probe reference vector is a unit vector. -/
theorem probeRefPhi_norm {r₀ : ℕ} (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) :
    ∑ b, star (probeRefPhi L r₀ b) * probeRefPhi L r₀ b = 1 := by
  have h := phiNorm_liftPhi L r₀ (probeRefNorm_ne_zero L hW₀)
  have h1 := chartNorm_mul_star (fun a => liftMoment L a r₀)
  change probeRefNorm L r₀ * star (probeRefNorm L r₀) = momentNorm L r₀ at h1
  change phiNorm (probeRefPhi L r₀) = 1
  rw [h, ← h1, mul_comm (probeRefNorm L r₀)]
  exact inv_mul_cancel₀ (mul_ne_zero (star_ne_zero.mpr (probeRefNorm_ne_zero L hW₀)) (probeRefNorm_ne_zero L hW₀))

/-- **The chart of the odd strand** presented by the reference field. -/
abbrev probeRefChart (hdiag : ∀ a, L.core a a = 1) (r₀ : ℕ) :
    Matrix (Fin L.order × Fin L.order) (Fin L.order) ℂ :=
  oddIso (triangleDataOfLift L hdiag) (probeRefPhi L r₀)

/-- The probe reference chart is an odd chart. -/
theorem probeRefChart_oddChart (hdiag : ∀ a, L.core a a = 1) {r₀ : ℕ} (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) :
    OddChart (probeRefChart L hdiag r₀) where
  supp q x hq := by simp [oddIso, hq]
  iso := oddIso_isometry (triangleDataOfLift L hdiag) (probeRefPhi_norm L hW₀)

/-- **The field state of the reference residue is passed by the pinching.** -/
theorem fieldState_pinchPasses (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < L.period)
    (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) :
    ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (pinchChannel (liftAtoms L frt))
      (X := .empty) (Y := pair)
      (Matrix.of fun x (_ : Unit) => fieldState (triangleDataOfLift L hdiag) (probeRefPhi L r₀) x) := by
  have ht := fieldT_norm L hW₀
  have hT := fieldT_placed L hdiag hr₀ hrh₀ hW₀
  have hK := pairState_probeLaws L hdiag scale frt ht hT
  have hm := probeMoves_of_laws (D := triangleDataOfLift L hdiag) (PK := codePK (liftAtoms L frt))
    (liftAtoms_transpose L frt) pair ht hK
  have hpass := projPasses_of_moves_id (pinchColumn_mem (liftAtoms L frt)) hm
    (fun X hX => pairState_transparent L hdiag scale frt ht (fieldT_sum_ne_zero L hW₀) hT hX)
  have e : (Matrix.of fun x (_ : Unit) => fieldState (triangleDataOfLift L hdiag) (probeRefPhi L r₀) x) =
      (((Real.sqrt L.order : ℂ) * probeRefNorm L r₀ * star (probeRefNorm L r₀))⁻¹ *
        ((Real.sqrt L.order : ℂ) * momentNorm L r₀)) •
          Matrix.of fun z (_ : Unit) => fieldT L r₀ z := by
    ext z u
    have := congrFun (congrFun (fieldG_eq_smul L hW₀) z) u
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at this ⊢
    rw [fieldState_liftPhi L hdiag r₀ (probeRefNorm_ne_zero L hW₀), this]
    ring
  convert hpass.smul' (((Real.sqrt L.order : ℂ) * probeRefNorm L r₀ * star (probeRefNorm L r₀))⁻¹ *
        ((Real.sqrt L.order : ℂ) * momentNorm L r₀)) using 1
  exact e

/-- **The pinching passes the range projection of the reference chart** (Lemma 17.7: the range
of `j` is right multiplication by the transparent field state `Q_f`). -/
theorem range_pinchPasses (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < L.period)
    (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) :
    ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (pinchChannel (liftAtoms L frt))
      (X := pair) (Y := pair) (probeRefChart L hdiag r₀ * (probeRefChart L hdiag r₀)ᴴ) := by
  have h1 : ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
      (pinchChannel (liftAtoms L frt)) (X := pair) (Y := .tensor pair .empty)
      ((ofEquiv (Equiv.prodUnique (Fin L.order × Fin L.order) Unit))ᴴ) :=
    projPasses_of_natural _ (lift_natR L hdiag scale frt
      ((liftAlph L hdiag frt).read_mem (.adjoint (.unitR pair))))
  have h2 := (fieldState_pinchPasses L hdiag scale frt hr₀ hrh₀ hW₀).tensor_left pair
    (pinch_idem L frt) (pinch_natE L hdiag scale frt pair)
  have h3 : ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
      (pinchChannel (liftAtoms L frt)) (X := .tensor pair pair) (Y := pair)
      (hostMul (triangleDataOfLift L hdiag)) :=
    projPasses_of_natural _ (lift_natR L hdiag scale frt
      (structural_mem _ _ (hostMul_mem (triangleDataOfLift L hdiag))))
  have total := ((h1.comp h2).comp h3).smul' (triangleDataOfLift L hdiag).scale
  rw [oddRange_eq (triangleDataOfLift L hdiag) (probeRefPhi_norm L hW₀)]
  exact total

/-- **The passage of the pair commutes with the range of the reference chart on the probe.** -/
theorem probeRefChart_rangeInvariant (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < L.period)
    (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) :
    (probeStrands L hdiag scale frt).RangeInvariant (probeRefChart L hdiag r₀) :=
  fun p q' => pwb_comm_of_projPasses (range_pinchPasses L hdiag scale frt hr₀ hrh₀ hW₀) p q'

/-- **The finite type of the closed operator of Lemma 17.7** on the aggregate probe:
`(Σ_(y,x) M_y(x) N_(yx) N_(yx)* M_y(x)) P`, with `N` the odd passage presented by the reference
chart and `P` the probe. -/
def OddRangeRays (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    (r₀ : ℕ) : Prop :=
  FinitePowerRays ((∑ y, ∑ x, (probeStrands L hdiag scale frt).M y x *
    ((probeStrands L hdiag scale frt).odd (probeRefChart L hdiag r₀) y x *
      ((probeStrands L hdiag scale frt).odd (probeRefChart L hdiag r₀) y x)ᴴ) *
    (probeStrands L hdiag scale frt).M y x) * (probeStrands L hdiag scale frt).P)

/-- **A state `s S̄(p₁, p₂) W_(p₁)(r) V_(p₂)(r₀)` of the pair is presented by the reference
chart**: it is `j ĝ` with `ĝ = s ‖W(r₀)‖ √n W(r)`. -/
theorem chart_state (hdiag : ∀ a, L.core a a = 1) {r₀ : ℕ} (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0)
    (s : ℂ) (r : ℕ) (p : Fin L.order × Fin L.order) :
    s * (star (L.core p.1 p.2) * liftMoment L p.1 r * fieldV L r₀ p.2) =
      ∑ x, probeRefChart L hdiag r₀ p x * ((s * probeRefNorm L r₀ * (Real.sqrt L.order : ℂ)) *
        liftMoment L x r) := by
  rw [Finset.sum_eq_single p.1]
  · simp only [oddIso, ite_true, probeRefPhi]
    rw [liftPhi_eq]
    have hc := probeRefNorm_ne_zero L hW₀
    have hs := sqrt_order_ne_zero L
    change s * (star (L.core p.1 p.2) * liftMoment L p.1 r * fieldV L r₀ p.2) =
      star (L.core p.1 p.2) * ((probeRefNorm L r₀)⁻¹ * ((Real.sqrt L.order : ℂ))⁻¹ * fieldV L r₀ p.2) *
        (s * probeRefNorm L r₀ * (Real.sqrt L.order : ℂ) * liftMoment L p.1 r)
    field_simp
  · intro x _ hx
    simp [oddIso, Ne.symm hx]
  · simp

/-- The odd field state is the probe reference chart applied to a vector. -/
theorem fieldT_chart (hdiag : ∀ a, L.core a a = 1) {r₀ : ℕ} (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0)
    (p : Fin L.order × Fin L.order) :
    fieldT L r₀ p = ∑ x, probeRefChart L hdiag r₀ p x *
      ((((Real.sqrt L.order : ℂ) * momentNorm L r₀)⁻¹ * probeRefNorm L r₀ *
        (Real.sqrt L.order : ℂ)) * liftMoment L x r₀) := by
  rw [← chart_state L hdiag hW₀]
  rfl

/-- The odd line state is the probe reference chart applied to a vector. -/
theorem lineT_chart (hdiag : ∀ a, L.core a a = 1) {r₀ : ℕ} (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0)
    (r : ℕ) (p : Fin L.order × Fin L.order) :
    lineT L r₀ r p = ∑ x, probeRefChart L hdiag r₀ p x *
      ((((Real.sqrt (lineNorm L r₀ r) : ℝ) : ℂ)⁻¹ * probeRefNorm L r₀ * (Real.sqrt L.order : ℂ)) *
        liftMoment L x r) := by
  rw [← chart_state L hdiag hW₀]
  rfl

/-- **Lemma 17.7 on the aggregate probe**: given the finite type of its closed operator, every odd
block has the strand block as final projection on the probe. -/
theorem probe_odd_range (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < L.period)
    (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) (rays : OddRangeRays L hdiag scale frt r₀) (y x : Fin L.order) :
    (probeStrands L hdiag scale frt).odd (probeRefChart L hdiag r₀) y x *
        ((probeStrands L hdiag scale frt).odd (probeRefChart L hdiag r₀) y x)ᴴ *
        (probeStrands L hdiag scale frt).P =
      (probeStrands L hdiag scale frt).M y x * (probeStrands L hdiag scale frt).P := by
  have : NeZero L.order := ⟨L.order_pos.ne'⟩
  set S := probeStrands L hdiag scale frt
  have hJ := probeRefChart_oddChart L hdiag hW₀
  have hinv := probeRefChart_rangeInvariant L hdiag scale frt hr₀ hrh₀ hW₀
  obtain ⟨y₀, hy₀⟩ := hW₀
  set κ : ℂ := (((Real.sqrt L.order : ℂ) * momentNorm L r₀)⁻¹ * probeRefNorm L r₀ *
    (Real.sqrt L.order : ℂ)) with hκ
  have hκ0 : κ ≠ 0 := by
    have h1 := fieldScale_ne_zero L ⟨y₀, hy₀⟩
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero h1) (probeRefNorm_ne_zero L ⟨y₀, hy₀⟩))
      (sqrt_order_ne_zero L)
  have hrow := S.odd_row hJ (t := fieldT L r₀) (g := fun x => κ * liftMoment L x r₀)
    (fun p => fieldT_chart L hdiag ⟨y₀, hy₀⟩ p) (A := 1)
    (pair_transparent_row L hdiag scale frt (fieldT_norm L ⟨y₀, hy₀⟩)
      (fieldT_sum_ne_zero L ⟨y₀, hy₀⟩) (fieldT_placed L hdiag hr₀ hrh₀ ⟨y₀, hy₀⟩)) y₀
  simp only [Matrix.one_mul] at hrow
  have good := S.odd_range_of_fixed hJ hinv (f := fun x => κ * liftMoment L x r₀)
    (mul_ne_zero hκ0 hy₀) hrow
  exact S.odd_range hJ hinv (pinch_cupVec _) cupVec_ne_zero (fun y x => probeBlock_cupVec _ y x)
    rays good y x

/-- **A good row of the odd line** on a row of the support of `W(r)` (Lemma 17.7), given the finite
type of the closed operator of Lemma 17.7. -/
theorem lineT_good_of_rays (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {r₀ r : ℕ} (hr₀ : Odd r₀) (hr : Odd r) (hrh₀ : r₀ < L.period)
    (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) (hW : ∃ a, liftMoment L a r ≠ 0)
    (rays : OddRangeRays L hdiag scale frt r₀) {a : Fin L.order} (ha : liftMoment L a r ≠ 0)
    (x : Fin L.order) :
    (pairTwoControl L hdiag scale frt (lineT_norm L hW₀ hW) (lineT_placed L hdiag hr₀ hr hrh₀ hW₀ hW)).M a x *
      (pairTwoControl L hdiag scale frt (lineT_norm L hW₀ hW) (lineT_placed L hdiag hr₀ hr hrh₀ hW₀ hW)).T *
      (pairTwoControl L hdiag scale frt (lineT_norm L hW₀ hW) (lineT_placed L hdiag hr₀ hr hrh₀ hW₀ hW)).M a x *
      (pairTwoControl L hdiag scale frt (lineT_norm L hW₀ hW) (lineT_placed L hdiag hr₀ hr hrh₀ hW₀ hW)).Tᴴ *
      (pairTwoControl L hdiag scale frt (lineT_norm L hW₀ hW) (lineT_placed L hdiag hr₀ hr hrh₀ hW₀ hW)).M a x *
      (pairTwoControl L hdiag scale frt (lineT_norm L hW₀ hW) (lineT_placed L hdiag hr₀ hr hrh₀ hW₀ hW)).P =
    (pairTwoControl L hdiag scale frt (lineT_norm L hW₀ hW) (lineT_placed L hdiag hr₀ hr hrh₀ hW₀ hW)).M a x *
      (pairTwoControl L hdiag scale frt (lineT_norm L hW₀ hW) (lineT_placed L hdiag hr₀ hr hrh₀ hW₀ hW)).P := by
  set C := pairTwoControl L hdiag scale frt (lineT_norm L hW₀ hW) (lineT_placed L hdiag hr₀ hr hrh₀ hW₀ hW)
  set S := probeStrands L hdiag scale frt
  have hJ := probeRefChart_oddChart L hdiag hW₀
  have hinv := probeRefChart_rangeInvariant L hdiag scale frt hr₀ hrh₀ hW₀
  set κ : ℂ := ((Real.sqrt (lineNorm L r₀ r) : ℝ) : ℂ)⁻¹ * probeRefNorm L r₀ *
    (Real.sqrt L.order : ℂ) with hκ
  have hl : ((Real.sqrt (lineNorm L r₀ r) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (lineNorm_pos L hW₀ hW)).ne'
  have hκ0 : κ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero hl) (probeRefNorm_ne_zero L hW₀))
      (sqrt_order_ne_zero L)
  have hrow := S.odd_row hJ (t := lineT L r₀ r) (g := fun x => κ * liftMoment L x r)
    (fun p => lineT_chart L hdiag hW₀ r p) (A := C.T)
    (pair_row L hdiag scale frt (lineT_norm L hW₀ hW) (lineT_placed L hdiag hr₀ hr hrh₀ hW₀ hW)) a
  exact S.good_of_odd_range hJ hinv (T := C.T) C.Tstar_P C.iso (g := fun x => κ * liftMoment L x r)
    (mul_ne_zero hκ0 ha) hrow (fun x => probe_odd_range L hdiag scale frt hr₀ hrh₀ hW₀ rays a x) x

/-- **Lemma 17.8 for the odd line**, given the finite type of the closed operator of Lemma 17.7. -/
theorem lineT_transport_commutes_of_rays (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {r₀ r : ℕ} (hr₀ : Odd r₀) (hr : Odd r) (hrh₀ : r₀ < L.period)
    (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) (hW : ∃ a, liftMoment L a r ≠ 0)
    (rays : OddRangeRays L hdiag scale frt r₀) (y x : Fin L.order) :
    transportMatrix (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) pair) (lineT L r₀ r) *
        (probeBlock (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) y x * pinchChannel (liftAtoms L frt)) =
      probeBlock (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) y x *
        (transportMatrix (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) pair) (lineT L r₀ r) *
          pinchChannel (liftAtoms L frt)) := by
  obtain ⟨a, ha⟩ := hW
  exact pair_transport_commutes_of_good L hdiag scale frt (lineT_norm L hW₀ ⟨a, ha⟩)
    (lineT_placed L hdiag hr₀ hr hrh₀ hW₀ ⟨a, ha⟩) a
    (lineT_good_of_rays L hdiag scale frt hr₀ hr hrh₀ hW₀ ⟨a, ha⟩ rays ha) y x

/-- **The commutation of the transport with the passage for the dual odd line**: its transport is the adjoint of the
transport of the line. -/
theorem dualLineT_transport_commutes_of_rays (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {r₀ r : ℕ} (hr₀ : Odd r₀) (hr : Odd r) (hrh₀ : r₀ < L.period)
    (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) (hW : ∃ a, liftMoment L a r ≠ 0)
    (rays : OddRangeRays L hdiag scale frt r₀) (y x : Fin L.order) :
    transportMatrix (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) pair) (dualLineT L r₀ r) *
        (probeBlock (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) y x * pinchChannel (liftAtoms L frt)) =
      probeBlock (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) y x *
        (transportMatrix (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) pair) (dualLineT L r₀ r) *
          pinchChannel (liftAtoms L frt)) := by
  set C := pairTwoControl L hdiag scale frt (lineT_norm L hW₀ hW) (lineT_placed L hdiag hr₀ hr hrh₀ hW₀ hW)
  have hD : transportMatrix (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) pair)
      (dualLineT L r₀ r) = C.Tᴴ :=
    transportMatrix_pairDual (fun y₁ y₂ i j x₁ x₂ => wordCable_pair_star y₁ y₂ i j x₁ x₂) (lineT L r₀ r)
  have hT : C.T * (C.M y x * C.P) = C.M y x * (C.T * C.P) :=
    lineT_transport_commutes_of_rays L hdiag scale frt hr₀ hr hrh₀ hW₀ hW rays y x
  have hadj : C.P * C.M y x * C.Tᴴ = C.P * C.Tᴴ * C.M y x := by
    have := congrArg conjTranspose hT
    simp only [conjTranspose_mul, C.P_herm, C.M_herm, Matrix.mul_assoc] at this
    simpa only [Matrix.mul_assoc] using this
  have hPMP : C.P * (C.M y x * C.P) = C.M y x * C.P := by
    rw [← Matrix.mul_assoc, ← C.M_P, Matrix.mul_assoc, C.P_idem]
  rw [hD]
  calc C.Tᴴ * (C.M y x * C.P) = C.Tᴴ * C.P * (C.M y x * C.P) := by
        conv_lhs => rw [← hPMP]
        rw [Matrix.mul_assoc]
    _ = C.P * C.Tᴴ * C.P * (C.M y x * C.P) := by rw [C.Tstar_P]
    _ = C.P * C.Tᴴ * C.M y x * C.P := by
        rw [Matrix.mul_assoc (C.P * C.Tᴴ), hPMP, ← Matrix.mul_assoc]
    _ = C.P * C.M y x * C.Tᴴ * C.P := by rw [← hadj]
    _ = C.M y x * (C.P * C.Tᴴ * C.P) := by
        rw [← C.M_P]; simp only [Matrix.mul_assoc]
    _ = C.M y x * (C.Tᴴ * C.P) := by rw [← C.Tstar_P]

end SymPlGH.Evaluation.Ordinary
