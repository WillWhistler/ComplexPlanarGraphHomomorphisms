module

public import SymPlGH.Paper.Section14StepsChargedFramed
public import SymPlGH.Paper.Section14StepsBaseVector
public import SymPlGH.Paper.Section14StepsRealisable
public import SymPlGH.Paper.Section14StepsChannelBridgeRanks

/-!
# A displacement wire as a wire at the datum (Lemma 14.17, `Displacement wires')

A displacement wire `𝕄 = W 𝒜` of the left side is a space of matrices on the left colours with the orthonormal
basis `X_g = W E_g / √d` for the trace form. On the wire of the matrices `V ⊗ V^∨` of the colour wire `V`, a
matrix `X` is the vector of its entries; so `𝕄` is the range of the isometry `dispBasis M` whose columns are the
vectors of the entries of the `X_g`.

* `dispBasis`, `dispBasis_iso`: the isometry of `𝕄` into the matrices.
* `dispFrame V M proj`: `𝕄` as a framed wire, given that the orthogonal projection onto `𝕄` is realisable on
  the matrices of `V`; the chart is `V.matricesChart * dispBasis M`. `dispFrameC`: the same as a charged wire
  (currents `0`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsDisplacementFrame

open Matrix SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsBaseVector
  SymPlGH.TwoSorted

variable {l r₀ : ℕ} {P : Presentation l r₀} {R : ResiduePalette P} {D : FramedProductData P R}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r] {S : SideAlgebra ι r d}

/-- **The isometry of a displacement wire into the matrices**: the column `g` is the vector of the entries of
`X_g = W E_g / √d`. -/
def dispBasis (M : DisplacementWire S) : Matrix (ι × ι) (Fin r) ℂ :=
  Matrix.of fun p g => basis M g p.1 p.2

theorem dispBasis_iso [Nonempty ι] (M : DisplacementWire S) : (dispBasis M)ᴴ * dispBasis M = 1 := by
  ext g g'
  have h := tf_basis M g g'
  simp only [tf, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply] at h
  simp only [Matrix.mul_apply, conjTranspose_apply, dispBasis, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.one_apply]
  rw [← h, Finset.sum_comm]

/-- The orthogonal projection onto a displacement wire, on the vectors of entries. -/
def dispProj (M : DisplacementWire S) : Matrix (ι × ι) (ι × ι) ℂ := dispBasis M * (dispBasis M)ᴴ

/-- **A displacement wire as a framed wire**: the range of the realisable projection `dispProj M` on the
matrices of `V`, with the chart `V.matricesChart * dispBasis M`. -/
def dispFrame [Nonempty ι] (V : FramedWire D ι) (M : DisplacementWire S)
    (proj : RealisableOnMatrices V (dispProj M)) : FramedWire D (Fin r) where
  len := V.len + V.len
  word := V.matricesWord
  chart := V.matricesChart * dispBasis M
  iso := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V.matricesChartᴴ,
      matricesChart_iso V, Matrix.one_mul, dispBasis_iso]
  unit := by
    obtain ⟨G, s, hs, tab⟩ := proj
    refine ⟨G, s, hs, ?_⟩
    rw [tab, dispProj, conjTranspose_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]

@[simp] theorem dispFrame_chart [Nonempty ι] (V : FramedWire D ι) (M : DisplacementWire S)
    (proj : RealisableOnMatrices V (dispProj M)) : (dispFrame V M proj).chart = V.matricesChart * dispBasis M :=
  rfl

@[simp] theorem dispFrame_word [Nonempty ι] (V : FramedWire D ι) (M : DisplacementWire S)
    (proj : RealisableOnMatrices V (dispProj M)) : (dispFrame V M proj).word = V.matricesWord := rfl

/-- **A displacement wire as a charged wire** at the currents `0`. -/
def dispFrameC [Nonempty ι] (V : FramedWire D ι) (M : DisplacementWire S)
    (proj : RealisableOnMatrices V (dispProj M)) : ChargedWire D (Fin r) :=
  (dispFrame V M proj).toCharged


/-! ## The projection onto a displacement wire from its channel -/

open SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsChannelBridge SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Kronecker

theorem emptyChart_iso : (emptyPacketChart (l := l) (r := r₀))ᴴ * emptyPacketChart (l := l) (r := r₀) = 1 := by
  ext ⟨⟩ ⟨⟩
  simp [emptyPacketChart, Matrix.mul_apply]

/-- The Choi matrix is the matrix on the vectors of entries with its legs regrouped. -/
theorem choi_eq_sop {L : Type} [Fintype L] [DecidableEq L] (G : L → Matrix ι ι ℂ) (p q : ι × ι) :
    choi G p q = sop G (p.1, q.1) (p.2, q.2) := by
  simp only [choi, sop, Matrix.of_apply]; rfl

/-- Two Kraus expressions of one map have one Choi matrix. -/
theorem choi_eq_of_kraus {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
    {H : M → Matrix ι ι ℂ} {G : L → Matrix ι ι ℂ} (h : ∀ X, kraus H X = kraus G X) : choi H = choi G := by
  ext p q
  rw [choi_eq_sop, choi_eq_sop, sop_eq_of_kraus h]

/-- The turned Stinespring isometry `T((ξ, x), l) = conj H_l(ξ, x)`. -/
def turned {M : Type} (H : M → Matrix ι ι ℂ) : Matrix (ι × ι) (Unit × M) ℂ :=
  Matrix.of fun p q => star (H q.2 p.1 p.2)

theorem turned_eq {M : Type} [Fintype M] [DecidableEq M] (H : M → Matrix ι ι ℂ) :
    ((1 : Matrix ι ι ℂ) ⊗ₖ (stinespring H)ᴴ) *
      ((coordCup : Matrix (ι × ι) Unit ℂ) ⊗ₖ (1 : Matrix M M ℂ)).submatrix (Equiv.prodAssoc ι ι M).symm id =
      turned H := by
  ext ⟨ξ, x⟩ ⟨u, m⟩
  simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_symm_apply, conjTranspose_apply, stinespring, coordCup, Matrix.of_apply, turned,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ξ (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
  rw [Finset.sum_eq_single ξ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  rw [Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem turned_mul_adj {M : Type} [Fintype M] [DecidableEq M] (H : M → Matrix ι ι ℂ) :
    turned H * (turned H)ᴴ = (choi H).map star := by
  ext p q
  simp only [Matrix.mul_apply, turned, conjTranspose_apply, Matrix.of_apply, star_star, choi, Matrix.map_apply,
    star_sum, star_mul', Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]

variable (entryPeriod : ℕ) (positive : 0 < entryPeriod)
  (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)

include positive periodic in
/-- **The conjugated Choi matrix of a channel is realisable** on the matrices of a self-dual wire (a colour
wire): the Stinespring isometry with its input turned by the cup `r`, times its adjoint. -/
theorem realisable_choi_conj (V : FramedWire D ι) (selfWord : V.dualWord = V.word) (selfChart : V.dualChart = V.chart)
    {L : Type} [Fintype L] [DecidableEq L] {G : L → Matrix ι ι ℂ} (hG : IsChannel D V G) :
    RealisableOnMatrices V ((choi G).map star) := by
  obtain ⟨M, _, _, H, K, h1, hk⟩ := hG.aux
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement entryPeriod positive periodic
  have cup := V.cupR_holds
  unfold FramedWire.cupR at cup
  have P1 := D.neutralCodeMapBank_parallel cup K.unit
  have P2 := D.neutralCodeMapBank_assocOutputRight P1
  have Sa := D.neutralCodeMapBank_adjoint mirror edges left right h1
  have Q := D.neutralCodeMapBank_parallel V.dual.unit Sa
  have mid : (orderedProductChart V.dualChart (orderedProductChart V.chart K.chart))ᴴ *
      orderedProductChart V.dualChart (orderedProductChart V.chart K.chart) = 1 :=
    orderedProductChart_isometry _ _ V.dual.iso (orderedProductChart_isometry _ _ V.iso K.iso)
  have T := D.neutralCodeMapBank_series (by convert mid) P2 Q
  rw [turned_eq] at T
  have Ta := D.neutralCodeMapBank_adjoint mirror edges left right T
  have inIso : (orderedProductChart (emptyPacketChart (l := l) (r := r₀)) K.chart)ᴴ *
      orderedProductChart (emptyPacketChart (l := l) (r := r₀)) K.chart = 1 :=
    orderedProductChart_isometry _ _ emptyChart_iso K.iso
  have TT := D.neutralCodeMapBank_series (by convert inIso) Ta T
  rw [turned_mul_adj, choi_eq_of_kraus hk] at TT
  unfold RealisableOnMatrices FramedWire.matricesWord FramedWire.matricesChart
  change _ ∈ D.neutralCodeMapBank (Fin.append V.dualWord V.word) (Fin.append V.dualWord V.word)
    (orderedProductChart V.dualChart V.chart) (orderedProductChart V.dualChart V.chart) at TT
  rw [selfWord, selfChart] at TT ⊢
  exact TT

/-- The Choi matrix of the family `W E_g` is `d` times the projection onto the displacement wire. -/
theorem sideParts_ne_zero [Nonempty ι] (S : SideAlgebra ι r d) : d ≠ 0 := by
  intro h
  have c := card_eq S
  rw [h, mul_zero] at c
  exact Fintype.card_ne_zero c

theorem choi_WE [Nonempty ι] (M : DisplacementWire S) :
    choi (fun g => M.W * S.E g) = (d : ℂ) • dispProj M := by
  have dn := sideParts_ne_zero S
  have e : ∀ g, M.W * S.E g = sqd d • basis M g := fun g => by
    rw [basis, smul_smul]
    have : sqd d ≠ 0 := by
      have h := sqd_sq (d := d)
      intro z; rw [z, zero_mul] at h
      exact dn (by exact_mod_cast h.symm)
    rw [mul_inv_cancel₀ this, one_smul]
  rw [show (fun g => M.W * S.E g) = fun g => sqd d • basis M g from funext e]
  ext p q
  simp only [choi, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, star_mul', dispProj, Matrix.mul_apply,
    conjTranspose_apply, dispBasis, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have c : star (sqd d) = sqd d := conj_sqd
  rw [c]
  linear_combination (basis M g p.1 p.2 * star (basis M g q.1 q.2)) * (sqd_sq (d := d))

/-- **Two orthonormal bases of one space give one projection.** -/
theorem proj_eq_of_mem {X : Type} [Fintype X] [DecidableEq X] (B₁ B₂ : Matrix X (Fin r) ℂ)
    (iso₁ : B₁ᴴ * B₁ = 1) (iso₂ : B₂ᴴ * B₂ = 1) (mem : B₂ * B₂ᴴ * B₁ = B₁) : B₁ * B₁ᴴ = B₂ * B₂ᴴ := by
  set U := B₂ᴴ * B₁
  have e : B₁ = B₂ * U := by rw [← Matrix.mul_assoc]; exact mem.symm
  have uu : Uᴴ * U = 1 := by
    calc Uᴴ * U = B₁ᴴ * (B₂ * B₂ᴴ * B₁) := by
          simp only [U, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [mem, iso₁]
  have uu' : U * Uᴴ = 1 := mul_eq_one_comm.mp uu
  rw [e, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, uu', Matrix.one_mul]

theorem dispProj_map_star (M : DisplacementWire S) :
    (dispProj M).map star = (dispBasis M).map star * ((dispBasis M).map star)ᴴ := by
  ext p q
  simp [dispProj, Matrix.mul_apply, map_sum]

include positive periodic in
/-- **The projection onto a displacement wire is realisable** (Lemma 14.17, `Displacement wires'): if `G` is
a channel on the self-dual wire `V` whose Kraus map is that of the family `W E_g` of a displacement wire `M`, and
the conjugates of the basis of `M` lie in the displacement wire `N`, then the projection onto `N` is realisable
on the matrices of `V`. -/
theorem dispProj_realisable [Nonempty ι] (V : FramedWire D ι) (selfWord : V.dualWord = V.word)
    (selfChart : V.dualChart = V.chart) {L : Type} [Fintype L] [DecidableEq L] {G : L → Matrix ι ι ℂ}
    (hG : IsChannel D V G) (M N : DisplacementWire S) (hk : ∀ X, kraus G X = kraus (fun g => M.W * S.E g) X)
    (mem : ∀ g, (basis M g).map star ∈ Submodule.span ℂ (Set.range (basis N))) :
    RealisableOnMatrices V (dispProj N) := by
  have h := realisable_choi_conj entryPeriod positive periodic V selfWord selfChart hG
  rw [choi_eq_of_kraus hk, choi_WE] at h
  have e : ((d : ℂ) • dispProj M).map star = (d : ℂ) • (dispProj M).map star := by
    ext p q; simp
  rw [e] at h
  have dne : (d : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (sideParts_ne_zero S))
  have h' := D.neutralCodeMapBank_smul h _ dne
  rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (sideParts_ne_zero S)), one_smul, dispProj_map_star] at h'
  have iso₁ : ((dispBasis M).map star)ᴴ * (dispBasis M).map star = 1 := by
    ext g g'
    have := congrArg star (congrFun (congrFun (dispBasis_iso M) g) g')
    simpa [Matrix.mul_apply, Matrix.one_apply, star_sum, mul_comm, apply_ite star] using this
  have col : ∀ g, (dispBasis N * (dispBasis N)ᴴ) *ᵥ (fun p => star (basis M g p.1 p.2)) =
      fun p => star (basis M g p.1 p.2) := by
    intro g
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mem g)
    have v : (fun p : ι × ι => star (basis M g p.1 p.2)) = dispBasis N *ᵥ c := by
      funext p
      have := congrFun (congrFun hc p.1) p.2
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at this
      rw [← this]
      simp [dispBasis, mulVec, dotProduct, mul_comm]
    rw [v, Matrix.mulVec_mulVec, Matrix.mul_assoc, dispBasis_iso, Matrix.mul_one]
  have memB : dispBasis N * (dispBasis N)ᴴ * (dispBasis M).map star = (dispBasis M).map star := by
    ext p g
    have := congrFun (col g) p
    simpa [Matrix.mul_apply, mulVec, dotProduct, dispBasis] using this
  rw [proj_eq_of_mem _ _ iso₁ (dispBasis_iso N) memB] at h'
  exact h'

end SymPlGH.Paper.StepsDisplacementFrame
