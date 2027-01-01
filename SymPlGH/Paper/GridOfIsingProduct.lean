module

public import SymPlGH.Paper.DiamondOfPump
public import SymPlGH.Hardness.Ordinary.Chart.Meet
public import SymPlGH.Hardness.Ordinary.Chart.ChartNested
public import SymPlGH.Hardness.Ordinary.OrdinaryNecessityClosed

@[expose] public section

attribute [local simp] Function.swap

/-!
# The grid of a saturated Ising product

At a sheet that is not hard, let `X` be an insertable class matrix
(`RealAdjoinable`) that is real, symmetric, nonnegative and positive
semidefinite, with no zero row. Write `R` for its partition into classes of
equal rows (`twinSetoid X`), `C` for its partition into components
(`supportRel X`), and `ann` for the annihilator (`hadamardColumnDual` of the
Hadamard factor). If `R` and `C` are saturated and `R` refines `ann C`, then
`C ∧ ann C = R` and `C ∨ ann C = ann R` (`grid_of_saturated_isingProduct`).

The proof assembles the following.

* The Ising test for `X` and for its diamond (both insertable, nonnegative,
  positive semidefinite, with no zero row) gives two nonnegative endpoints;
  with the description of the diamond at a saturated partition of row classes,
  the two saturation hypotheses give all the data that the library's lattice
  argument uses (`selectedSaturation_of_saturated`).
* The lattice of insertable uniform partitions gives the size identities for
  `(C, ann C)` and `(ann C, C)` (`latticeWidths_of_saturation`).
* The crossed tests on the parts of `C ∧ ann C`, applied to `X ∘ 1_{ann C}`
  and its square, make the blocks of `X ∘ 1_{ann C}` on these parts multiples
  of projections (`nestedBlocks_of_saturation`).
* Blocks of an Ising product that are multiples of projections are single row
  classes (`meet_eq_twin_of_endpoints`), and taking annihilators gives the
  join (`sup_eq_dual_of_meet`).
-/

noncomputable section

namespace SymPlGH.Paper.FourCycle

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH SymPlGH.TwoSorted
  SymPlGH.Core SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart SymPlGH.Paper.IsingTest
  SymPlGH.Hardness.Ordinary.Channel
open scoped BigOperators Matrix
open scoped Classical ComplexOrder

section Generic

variable {C : Type} [Fintype C] [DecidableEq C]
variable (H : Matrix C C ℂ) (hadamard : H.IsHadamard)

/-- **Saturation data from saturated partitions.** Let `N` be nonnegative and
positive semidefinite, and let `N` and its diamond be nonnegative endpoints. If
the partitions of `N` into row classes and into components are saturated, then
the two endpoints have one ratio, the widths multiply to the order, the row
classes of the diamond are the annihilator of the components, its support is
the annihilator of the row classes, both partitions are their own double
annihilators, and the diamond of the row-class average is `m` times the
indicator of the annihilator of the row classes. -/
theorem selectedSaturation_of_saturated [Nonempty C] (symmetric : ∀ a b, H a b = H b a)
    {N : Matrix C C ℝ} (psd : N.PosSemidef) (nn : ∀ a b, 0 ≤ N a b)
    (endN : NonnegEndpoint N) (endD : NonnegEndpoint (realOppositeDiamond H N)) {a b : ℕ}
    (satR : IsSaturated H hadamard (twinSetoid N) a)
    (satC : IsSaturated H hadamard (supportRel N) b) :
    Nonempty (SelectedSaturation H hadamard N) := by
  obtain ⟨i0⟩ := ‹Nonempty C›
  rw [supportRel_eq_supp endN] at satC
  have ha : a = endN.t := by
    rw [← satR.1 i0, card_matrixAverageClass, ← endN.twin_width i0]; rfl
  have hb : b = endN.t * 2 ^ endN.e := by
    rw [← satC.1 i0, card_matrixAverageClass, ← endN.supp_width i0]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun j => (endN.supp_iff i0 j).symm)
  subst ha hb
  set Δ := realOppositeDiamond H N with hΔ
  have diam_twin : ∀ i j, Δ i = Δ j ↔ (hadamardColumnDual H hadamard endN.supp).r i j :=
    diam_sameRow_iff_dual H hadamard N psd nn endN.supp endN.supp_iff
  have diam_supp : ∀ i j, Δ i j ≠ 0 ↔ (hadamardColumnDual H hadamard (twinSetoid N)).r i j :=
    ((diamond_of_endpoint H hadamard psd nn endN).2 _ satR).1
  have sizes : endD.t * (endN.t * 2 ^ endN.e) = Fintype.card C := by
    rw [← endD.twin_width i0, ← satC.2 i0, card_matrixAverageClass]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight fun j => diam_twin i0 j)
  have h1 : endD.t * 2 ^ endD.e * endN.t = Fintype.card C := by
    rw [← endD.supp_width i0, ← satR.2 i0, card_matrixAverageClass]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight fun j => diam_supp i0 j)
  have h2 : (endD.t * endN.t) * 2 ^ endD.e = (endD.t * endN.t) * 2 ^ endN.e := by
    calc (endD.t * endN.t) * 2 ^ endD.e = endD.t * 2 ^ endD.e * endN.t := by ring
      _ = endD.t * (endN.t * 2 ^ endN.e) := h1.trans sizes.symm
      _ = (endD.t * endN.t) * 2 ^ endN.e := by ring
  have e_eq : endD.e = endN.e := Nat.pow_right_injective le_rfl
    (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos endD.t_pos endN.t_pos) h2)
  -- the diamond of the row-class average
  set R := twinSetoid N
  set bw := (matrixAverageClass (hadamardColumnDual H hadamard R) i0).card
  have widthY : ClassAverageWidth (hadamardColumnDual H hadamard R) bw := fun k =>
    Nat.eq_of_mul_eq_mul_right endN.t_pos ((satR.2 k).trans (satR.2 i0).symm)
  have size : endN.t * bw = Fintype.card C := by rw [mul_comm]; exact satR.2 i0
  have avg := (dual_eq_of_available_uniform_widths H hadamard R (hadamardColumnDual H hadamard R)
    endN.t bw endN.t_pos satR.1 widthY le_rfl size).2
  exact ⟨
    { endN := endN, endD := endD, e_eq := e_eq, sizes := sizes, twin_sat := satR,
      supp_sat := satC, diam_twin := diam_twin, diam_supp := diam_supp,
      dual_twin := dual_dual_of_saturated H hadamard symmetric endN.t_pos satR,
      dual_supp := dual_dual_of_saturated H hadamard symmetric
        (Nat.mul_pos endN.t_pos (Nat.two_pow_pos _)) satC,
      diam_twinAverage := avg }⟩

end Generic

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- An insertable matrix with a constant positive diagonal `c`, divided by `c`,
is insertable with exact algebraic entries. -/
theorem exactAdjoinable_inv_mul_of_diag {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hX : RealAdjoinable L X) {c : ℝ} (hc : 0 < c) (diag : ∀ a, X a a = c) :
    ExactAdjoinable L (fun a b => c⁻¹ * X a b) := by
  refine exactAdjoinable_iff.mpr ⟨RealAdjoinable.pos_mul hX (inv_pos.mpr hc), fun a b => ?_⟩
  obtain ⟨R, s, hs, -, read⟩ := hX
  refine ⟨R a b / R a a, ?_⟩
  rw [map_div₀, read a b, read a a, diag a]
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  push_cast
  field_simp

/-- **The lattice widths of `C` and its annihilator** for an insertable matrix
with saturation data: the meets and joins of `(C, ann C)` and of
`(ann C, ann ann C)` are uniform, with the product of the widths of the meet
and the join equal to the product of the widths of the two partitions. -/
theorem latticeWidths_of_saturation (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : RealAdjoinable L X) (psd : X.PosSemidef)
    (S : SelectedSaturation L.core core_isHadamard X) :
    LatticeWidths S.endN.supp (hadamardColumnDual L.core core_isHadamard S.endN.supp) ∧
    LatticeWidths (hadamardColumnDual L.core core_isHadamard S.endN.supp)
      (hadamardColumnDual L.core core_isHadamard
        (hadamardColumnDual L.core core_isHadamard S.endN.supp)) := by
  have hsym : ∀ a b, X a b = X b a := fun a b => (psd_symm psd a b).symm
  have hΔ : RealAdjoinable L (realOppositeDiamond L.core X) := by
    rw [← realDiam_eq_realOppositeDiamond]
    exact hX.diam hsym
  rw [S.dual_supp]
  set D := hadamardColumnDual L.core core_isHadamard
  have iF := realAdjoinable_indicator_of_supp hX S.endN.supp S.endN.supp_iff
  have iDF := realAdjoinable_indicator_of_twin hΔ S.endD (D S.endN.supp) S.diam_twin
  have wF := S.supp_sat.1
  have wDF := classAverageWidth_of_mul (Nat.mul_pos S.endN.t_pos (Nat.two_pow_pos _)) S.supp_sat.2
  have lat : ∀ (Y Z : Setoid (Fin L.order)) (a b : ℕ), ClassAverageWidth Y a →
      ClassAverageWidth Z b → RealAdjoinable L (setoidIndicator L Y) →
      RealAdjoinable L (setoidIndicator L Z) → LatticeWidths Y Z := by
    intro Y Z a b wa wb hY hZ
    obtain ⟨c, d, wc, wd, hcd⟩ := latticeWidths_of_adjoinable_core nh Y Z wa wb hY hZ
    exact ⟨a, b, c, d, wa, wb, wc, wd, hcd⟩
  exact ⟨lat _ _ _ _ wF wDF iF iDF, lat _ _ _ _ wDF wF iDF iF⟩

/-- **The nested blocks are multiples of projections** for an insertable
matrix `X` with saturation data: with `F` the support relation of `X` and
`G = ann F`, on every part of `F ∧ G` the square of `X ∘ 1_G` is a multiple of
`X ∘ 1_G`. -/
theorem nestedBlocks_of_saturation (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : RealAdjoinable L X) (nn : ∀ a b, 0 ≤ X a b)
    (psd : X.PosSemidef) (S : SelectedSaturation L.core core_isHadamard X)
    (lat3 : LatticeWidths S.endN.supp (hadamardColumnDual L.core core_isHadamard S.endN.supp))
    (lat4 : LatticeWidths (hadamardColumnDual L.core core_isHadamard S.endN.supp)
      (hadamardColumnDual L.core core_isHadamard
        (hadamardColumnDual L.core core_isHadamard S.endN.supp))) :
    ∀ y₀, ∃ s : ℝ, ∀ y y',
      (S.endN.supp ⊓ hadamardColumnDual L.core core_isHadamard S.endN.supp).r y₀ y →
      (S.endN.supp ⊓ hadamardColumnDual L.core core_isHadamard S.endN.supp).r y₀ y' →
        ((X ⊙ Chart.indicator (hadamardColumnDual L.core core_isHadamard S.endN.supp)) *
          (X ⊙ Chart.indicator (hadamardColumnDual L.core core_isHadamard S.endN.supp))) y y' =
          s * (X ⊙ Chart.indicator (hadamardColumnDual L.core core_isHadamard S.endN.supp)) y y' := by
  have : Nonempty (Fin L.order) := ⟨⟨0, L.order_pos⟩⟩
  have hsym : ∀ a b, X a b = X b a := fun a b => (psd_symm psd a b).symm
  have hHsym : ∀ i j, L.core i j = L.core j i := fun i j =>
    (congrFun (congrFun L.core_symmetric i) j).symm
  set D := hadamardColumnDual L.core core_isHadamard with hD
  set F := S.endN.supp with hF
  set G := D F with hG
  set Y := F ⊓ G with hY
  have hDG : D G = F := S.dual_supp
  set c := S.endN.c
  have hc : 0 < c := S.endN.c_pos
  have hdiag : ∀ a, X a a = c := S.endN.diag
  have eF := exactAdjoinable_setoidIndicator
    (realAdjoinable_indicator_of_supp hX F S.endN.supp_iff)
  have hΔ : RealAdjoinable L (realOppositeDiamond L.core X) := by
    rw [← realDiam_eq_realOppositeDiamond]
    exact hX.diam hsym
  have eG := exactAdjoinable_setoidIndicator
    (realAdjoinable_indicator_of_twin hΔ S.endD G S.diam_twin)
  -- the normalized matrix
  let T0 : Matrix (Fin L.order) (Fin L.order) ℝ := fun a b => c⁻¹ * X a b
  have eT0 : ExactAdjoinable L T0 := exactAdjoinable_inv_mul_of_diag hX hc hdiag
  let T : Matrix (Fin L.order) (Fin L.order) ℝ := fun a b => T0 a b * setoidIndicator L G a b
  have eT : ExactAdjoinable L T := eT0.had eG
  have hTval (a b : Fin L.order) : T a b = if G.r a b then c⁻¹ * X a b else 0 := by
    simp only [T, T0, setoidIndicator]
    split_ifs <;> ring
  have hM (a b : Fin L.order) : (X ⊙ Chart.indicator G) a b = c * T a b := by
    rw [hTval, Matrix.hadamard_apply]
    unfold Chart.indicator
    by_cases h : G.r a b
    · rw [ite_eq_left h, ite_eq_left h, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]
  have offT : ∀ y y', ¬ Y.r y y' → T y y' = 0 := by
    intro y y' h
    rw [hTval]
    split_ifs with hg
    · have hf : ¬ F.r y y' := fun hf => h ⟨hf, hg⟩
      rw [show X y y' = 0 from by
        by_contra hx; exact hf ((S.endN.supp_iff y y').mp hx), mul_zero]
    · rfl
  have nnT : ∀ a b, 0 ≤ T a b := fun a b => by
    rw [hTval]; split_ifs
    · exact mul_nonneg (inv_nonneg.mpr hc.le) (nn a b)
    · exact le_rfl
  have diagT : ∀ a, T a a = 1 := fun a => by
    rw [hTval, ite_eq_left (G.refl' a), hdiag, inv_mul_cancel₀ hc.ne']
  have symmT : T.IsSymm := by
    ext a b
    rw [Matrix.transpose_apply, hTval, hTval, hsym b a]
    by_cases h : G.r a b
    · rw [ite_eq_left h, ite_eq_left (G.symm' h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (G.symm' h')]
  -- saturation of the meet
  obtain ⟨bG, wG⟩ : ∃ b, ClassAverageWidth G b :=
    ⟨_, classAverageWidth_of_mul (Nat.mul_pos S.endN.t_pos (Nat.two_pow_pos _)) S.supp_sat.2⟩
  have satG : IsSaturated L.core core_isHadamard G bG := by
    refine ⟨wG, fun i => ?_⟩
    rw [show hadamardColumnDual L.core core_isHadamard G = F from S.dual_supp, S.supp_sat.1 i,
      mul_comm, ← wG ⟨0, L.order_pos⟩]
    exact S.supp_sat.2 _
  obtain ⟨-, ⟨cY, satY⟩, -⟩ :=
    dual_inf_of_saturated L.core core_isHadamard S.supp_sat satG lat3 lat4
  have wY : ClassAverageWidth Y cY := satY.1
  have hcY : 0 < cY := by rw [← wY ⟨0, L.order_pos⟩]; exact card_class_pos Y _
  have wDY := classAverageWidth_of_mul hcY satY.2
  set eY := (matrixAverageClass (D Y) ⟨0, L.order_pos⟩).card
  have hce : cY * eY = Fintype.card (Fin L.order) := by rw [mul_comm]; exact satY.2 _
  have incl : Y ≤ D Y := by
    have h1 : Y ≤ D G := by rw [hDG]; exact inf_le_left
    exact h1.trans (hadamardColumnDual_antitone L.core core_isHadamard inf_le_right)
  -- the class averages
  have avY : ExactAdjoinable L (matrixClassAverage Y) := by
    have h := (eF.had eG).smul ((cY : Qbar)⁻¹) ((cY : ℝ)⁻¹) (by simp)
    convert h using 2
    apply iff_of_eq
    congr 1
    funext a b
    rw [matrixClassAverage_apply_of_width wY]
    simp only [setoidIndicator]
    by_cases h1 : F.r a b <;> by_cases h2 : G.r a b
    · rw [ite_eq_left (show Y.r a b from ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]; ring
    · rw [ite_eq_right (show ¬ Y.r a b from fun h => h2 h.2), ite_eq_right h2]; ring
    · rw [ite_eq_right (show ¬ Y.r a b from fun h => h1 h.1), ite_eq_right h1]; ring
    · rw [ite_eq_right (show ¬ Y.r a b from fun h => h1 h.1), ite_eq_right h1]; ring
  have avDY : ExactAdjoinable L (matrixClassAverage (D Y)) := by
    have hdiam := (dual_eq_of_available_uniform_widths L.core core_isHadamard Y (D Y) cY eY hcY
      wY wDY le_rfl hce).2
    have hsymY : ∀ a b, matrixClassAverage Y a b = matrixClassAverage Y b a := fun a b => by
      rw [matrixClassAverage_apply_of_width wY, matrixClassAverage_apply_of_width wY]
      by_cases h : Y.r a b
      · rw [ite_eq_left h, ite_eq_left (Y.symm' h)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (Y.symm' h')]
    have h := avY.diam hsymY
    rw [realDiam_eq_realOppositeDiamond] at h
    have h' := h.smul (((Fintype.card (Fin L.order) * eY : ℕ) : Qbar)⁻¹)
      (((Fintype.card (Fin L.order) * eY : ℕ) : ℝ)⁻¹) (by simp)
    have heY : (eY : ℝ) ≠ 0 := by
      have : 0 < eY := by rw [← wDY ⟨0, L.order_pos⟩]; exact card_class_pos _ _
      exact_mod_cast this.ne'
    convert h' using 2
    apply iff_of_eq
    congr 1
    funext a b
    rw [matrixClassAverage_apply_of_width wDY, hdiam]
    split_ifs
    · push_cast; field_simp
    · ring
  -- the crossed tests and the odd unary
  have cr := fun (T' : Matrix (Fin L.order) (Fin L.order) ℝ) => crossedTestsStatement P nh L.core
    core_isHadamard hHsym (ExactAdjoinable L) (levelAccess_exactAdjoinable L)
    (fun A c hA => exactAdjoinable_natSmul hA c) (fun _ _ hA hB => hA.mul hB)
    (fun _ hA => hA.transpose) (fun _ hA => exactAdjoinable_nestedSquare hA) Y cY eY T' avY avDY
    wY wDY hce incl
  have odd := @oddUnary_exactAdjoinable q P L
    (fun {A} hA nnA posA => rowUnary_exactAdjoinable nh hA nnA posA)
  have psdT : T.PosSemidef := by
    have hInd : setoidIndicator L G = (bG : ℝ) • matrixClassAverage G := by
      funext a b
      rw [Matrix.smul_apply, matrixClassAverage_apply_of_width wG, setoidIndicator]
      have : (bG : ℝ) ≠ 0 := by
        have : 0 < bG := by rw [← wG ⟨0, L.order_pos⟩]; exact card_class_pos _ _
        exact_mod_cast this.ne'
      split_ifs
      · rw [smul_eq_mul, mul_inv_cancel₀ this]
      · rw [smul_zero]
    have hTeq : T = (c⁻¹ • X) ⊙ ((bG : ℝ) • matrixClassAverage G) := by
      rw [← hInd]
      ext a b
      rfl
    rw [hTeq]
    exact (psd.smul (inv_nonneg.mpr hc.le)).hadamard
      ((classAverage_posSemidef_of_width G bG wG).smul (Nat.cast_nonneg _))
  -- the square
  have symmTT : (T * T).IsSymm := isSymm_mul_self symmT
  have psdTT : (T * T).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self T
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, symmT.eq] at h
  have nnTT : ∀ a b, 0 ≤ (T * T) a b := fun a b => by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (nnT a k) (nnT k b)
  have offTT := off_mul offT offT
  have diagTT : ∀ a, 0 < (T * T) a a := fun a => by
    have h := Finset.single_le_sum (f := fun k => T a k * T k a)
      (fun k _ => mul_nonneg (nnT a k) (nnT k a)) (Finset.mem_univ a)
    simp only [diagT, mul_one] at h
    rw [Matrix.mul_apply]
    exact lt_of_lt_of_le one_pos h
  have posT := nestedUnary_pos_of_nonneg core_isHadamard hHsym incl symmT offT nnT
    (fun a => by rw [diagT]; exact one_pos)
  have posTT := nestedUnary_pos_of_nonneg core_isHadamard hHsym incl symmTT offTT nnTT diagTT
  obtain ⟨hα, hγ⟩ := cr T eT symmT psdT nnT offT
  obtain ⟨hα₂, hγ₂⟩ := cr (T * T) (eT.mul eT) symmTT psdTT nnTT offTT
  have proj := nestedBlocks_projection core_isHadamard hHsym incl wY symmT psdT offT hα
    (odd eT symmT psdT nnT posT) hγ (odd (eT.mul eT) symmTT psdTT nnTT posTT) hγ₂
  intro y₀
  obtain ⟨s, -, hs⟩ := proj y₀
  refine ⟨c * s, fun y y' hy hy' => ?_⟩
  have hMM : ((X ⊙ Chart.indicator G) * (X ⊙ Chart.indicator G)) y y' = c ^ 2 * (T * T) y y' := by
    simp only [Matrix.mul_apply, hM]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hMM, hs y y' hy hy', hM]
  ring

/-- **The grid of a saturated Ising product.** At a sheet that is not hard,
let `X` be an insertable real symmetric matrix on the indices (`RealAdjoinable`;
a real positive semidefinite matrix is symmetric) with nonnegative entries,
positive semidefinite and with no zero row. Let `R` be the partition into its
row classes and `C` the partition into its components, and suppose that `R`
and `C` are saturated and that `R` refines the annihilator of `C`. Then
`C ∧ ann C = R` and `C ∨ ann C = ann R`. -/
theorem grid_of_saturated_isingProduct (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : RealAdjoinable L X)
    (nn : ∀ a b, 0 ≤ X a b) (psd : X.PosSemidef) (full : FullRow X) {a b : ℕ}
    (satR : IsSaturated L.core core_isHadamard (twinSetoid X) a)
    (satC : IsSaturated L.core core_isHadamard (supportRel X) b)
    (nested : twinSetoid X ≤ hadamardColumnDual L.core core_isHadamard (supportRel X)) :
    supportRel X ⊓ hadamardColumnDual L.core core_isHadamard (supportRel X) = twinSetoid X ∧
      supportRel X ⊔ hadamardColumnDual L.core core_isHadamard (supportRel X) =
        hadamardColumnDual L.core core_isHadamard (twinSetoid X) := by
  have : Nonempty (Fin L.order) := ⟨⟨0, L.order_pos⟩⟩
  have hsym : ∀ a b, X a b = X b a := fun a b => (psd_symm psd a b).symm
  obtain ⟨E⟩ := nonnegEndpoint_of_realAdjoinable_fullRow nh hX nn psd full
  -- the diamond passes the Ising test as well
  have hΔ : RealAdjoinable L (realOppositeDiamond L.core X) := by
    rw [← realDiam_eq_realOppositeDiamond]
    exact hX.diam hsym
  have nnΔ : ∀ i j, 0 ≤ realOppositeDiamond L.core X i j :=
    realOppositeDiamond_nonnegative L.core X psd
  have psdΔ : (realOppositeDiamond L.core X).PosSemidef := by
    rw [← realDiam_eq_realOppositeDiamond]
    exact diam_posSemidef nn
  have fullΔ : FullRow (realOppositeDiamond L.core X) := by
    intro i
    refine ⟨i, ?_⟩
    rw [← realDiam_eq_realOppositeDiamond, diam_diag core_unimodular X i]
    have h1 : X i i ≤ ∑ d, X i d :=
      Finset.single_le_sum (fun d _ => nn i d) (Finset.mem_univ i)
    have h2 : ∑ d, X i d ≤ ∑ c, ∑ d, X c d :=
      Finset.single_le_sum (f := fun c => ∑ d, X c d)
        (fun c _ => Finset.sum_nonneg fun d _ => nn c d) (Finset.mem_univ i)
    have h3 := E.c_pos
    rw [← E.diag i] at h3
    linarith
  obtain ⟨endD⟩ := nonnegEndpoint_of_realAdjoinable_fullRow nh hΔ nnΔ psdΔ fullΔ
  obtain ⟨S⟩ := selectedSaturation_of_saturated L.core core_isHadamard core_symm_apply psd nn E
    endD satR satC
  rw [supportRel_eq_supp S.endN] at nested ⊢
  obtain ⟨lat3, lat4⟩ := latticeWidths_of_saturation nh hX psd S
  have hmeet := meet_eq_twin_of_endpoints L.core core_isHadamard S nested
    (nestedBlocks_of_saturation nh hX nn psd S lat3 lat4)
  exact ⟨hmeet, sup_eq_dual_of_meet L.core core_isHadamard core_symm_apply S hmeet lat3 lat4⟩

end SymPlGH.Paper.FourCycle
