module

public import SymPlGH.Paper.FourCycleGridLemma
public import SymPlGH.Paper.IsingTestTogether
public import SymPlGH.Paper.Section31LatticeFull
public import SymPlGH.Paper.Section32NestedFull

@[expose] public section

attribute [local simp] Function.swap

/-!
# The grid lemma for insertable matrices, in full (Lemma 32.8)

Lemma 32.8 with "insertable" as printed (Section 31): the matrix `X` is a member of an insertable
list on indices (`IndexListInsertable`), or, more generally, insertable together with a palette
carrying the edge (`InsertableTogether`). The proof is that of `grid_of_saturated_components`,
with the steps on insertable matrices taken for matrices insertable together with the palette:
the Ising test (`nonnegEndpoint_together_fullRow`), the diamond, the indicators of the support
and of the twin relation (`InsertableTogether.indicator_of_supp`, `indicator_of_twin`), the
lattice of insertable partitions (Lemma 31.3, `latticeWidths_together`), the crossed tests at the
level of the problem (`crossedTestsStatement`) and the odd unary from the row unary test
(`rowUnary_together`).

* `grid_of_saturated_components_together`: Lemma 32.8 for a matrix insertable together with a
  palette.
* `grid_of_saturated_components_full`: **Lemma 32.8** as printed.
-/

noncomputable section

namespace SymPlGH.Paper.Together

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH SymPlGH.TwoSorted
  SymPlGH.Core SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart SymPlGH.Paper.IsingTest
  SymPlGH.Hardness.Ordinary.Channel SymPlGH.Paper.FourCycle SymPlGH.Paper.IndexInsertable
open scoped BigOperators Matrix
open scoped Classical ComplexOrder

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {Pal₀ : ClassPalette P}

/-- An insertable matrix with a constant positive diagonal `c`, divided by `c`, is insertable. -/
theorem InsertableTogether.inv_mul_of_diag {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hX : InsertableTogether L Pal₀ X) {c : ℝ} (hc : 0 < c) (diag : ∀ a, X a a = c) :
    InsertableTogether L Pal₀ (fun a b => c⁻¹ * X a b) := by
  have _hc := hc
  obtain ⟨R, hR, read⟩ := hX
  refine InsertableTogether.smul ⟨R, hR, read⟩ (R ⟨0, L.order_pos⟩ ⟨0, L.order_pos⟩)⁻¹ c⁻¹ ?_
  rw [map_inv₀, read, diag, Complex.ofReal_inv]

/-- The indicator of a relation given by the support of an insertable matrix. -/
theorem InsertableTogether.indicator_of_supp {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hM : InsertableTogether L Pal₀ M) (S : Setoid (Fin L.order))
    (hS : ∀ a b, M a b ≠ 0 ↔ S.r a b) : InsertableTogether L Pal₀ (setoidIndicator L S) := by
  have h := hM.supp
  have heq : (fun a b => if M a b ≠ 0 then (1 : ℝ) else 0) = setoidIndicator L S := by
    funext a b
    simp only [setoidIndicator, hS a b]
  rwa [heq] at h

/-- The indicator of the twin relation of an insertable matrix with a nonnegative endpoint. -/
theorem InsertableTogether.indicator_of_twin {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hM : InsertableTogether L Pal₀ M) (E : NonnegEndpoint M) (S : Setoid (Fin L.order))
    (hS : ∀ a b, M a = M b ↔ S.r a b) : InsertableTogether L Pal₀ (setoidIndicator L S) := by
  have hM' := hM.inv_mul_of_diag E.c_pos E.diag
  have hval (a b : Fin L.order) : E.supp.r a b → E.c⁻¹ * M a b = isingEntry (E.ρ a) (E.φ a) (E.φ b) := by
    intro hab
    rw [E.form a b hab, ← mul_assoc, inv_mul_cancel₀ E.c_pos.ne', one_mul]
  have hzero (a b : Fin L.order) : ¬ E.supp.r a b → M a b = 0 := by
    intro hab
    by_contra h
    exact hab ((E.supp_iff a b).mp h)
  have h0 (a b : Fin L.order) : 0 ≤ E.c⁻¹ * M a b := by
    by_cases hab : E.supp.r a b
    · rw [hval a b hab]
      exact (isingEntry_pos_le_one (E.ρ_pos a) (E.ρ_lt_one a) _ _).1.le
    · rw [hzero a b hab, mul_zero]
  have h1 (a b : Fin L.order) : E.c⁻¹ * M a b ≤ 1 := by
    by_cases hab : E.supp.r a b
    · rw [hval a b hab]
      exact (isingEntry_pos_le_one (E.ρ_pos a) (E.ρ_lt_one a) _ _).2
    · rw [hzero a b hab, mul_zero]
      exact zero_le_one
  have h := hM'.twin h0 h1
  have heq : (fun a b => if E.c⁻¹ * M a b = 1 then (1 : ℝ) else 0) = setoidIndicator L S := by
    funext a b
    have hiff : E.c⁻¹ * M a b = 1 ↔ S.r a b := by
      rw [← hS, E.twin_iff]
      by_cases hab : E.supp.r a b
      · rw [hval a b hab, isingEntry_eq_one_iff (E.ρ_pos a) (E.ρ_lt_one a)]
        exact ⟨fun h => ⟨hab, h⟩, fun h => h.2⟩
      · rw [hzero a b hab, mul_zero]
        exact ⟨fun h => absurd h zero_ne_one, fun h => absurd h.1 hab⟩
    simp only [setoidIndicator, hiff]
  rwa [heq] at h

/-- **The row unary test**: an insertable nonnegative matrix with positive row sums has constant
row sums. -/
theorem rowUnary_together (nh : ¬ IsTuringHard P) (hedge : Pal₀.Carries (edgeQbar P))
    {A : Matrix (Fin L.order) (Fin L.order) ℝ} (hA : InsertableTogether L Pal₀ A)
    (_nn : ∀ a b, 0 ≤ A a b) (pos : ∀ a, 0 < ∑ b, A a b) :
    ∀ a a', ∑ b, A a b = ∑ b, A a' b := by
  have hJ := (InsertableTogether.of_exactAdjoinable hedge (classIdentity_exact (L := L))).diam hedge
    (fun a b => by rw [Matrix.one_apply, Matrix.one_apply]; simp only [eq_comm])
  have hJ' := hJ.supp
  have hJval (a b : Fin L.order) :
      (if realDiam L.core (1 : Matrix (Fin L.order) (Fin L.order) ℝ) a b ≠ 0 then (1 : ℝ) else 0)
        = 1 := by
    rw [ite_eq_left]
    rw [realDiam_one_apply, Fintype.card_fin]
    exact_mod_cast L.order_pos.ne'
  have hW := hA.mul hJ'
  obtain ⟨W, hW', hdW⟩ : ∃ W : Matrix (Fin L.order) (Fin L.order) ℝ,
      InsertableTogether L Pal₀ W ∧ ∀ e, W e e = ∑ b, A e b :=
    ⟨_, hW, fun e => by
      show ∑ b, A e b * _ = _
      simp only [hJval, mul_one]⟩
  intro a a'
  have := InsertableTogether.diag_eq hedge nh hW' (fun e => by rw [hdW]; exact (pos e).le)
    (a := a) (b := a') (by rw [hdW]; exact (pos a).ne') (by rw [hdW]; exact (pos a').ne')
  rwa [hdW, hdW] at this

/-- **The lattice widths of `C` and its annihilator** for an insertable matrix
with saturation data: the meets and joins of `(C, ann C)` and of
`(ann C, ann ann C)` are uniform, with the product of the widths of the meet
and the join equal to the product of the widths of the two partitions. -/
theorem latticeWidths_of_componentSaturation_together (nh : ¬ IsTuringHard P)
    (hedge : Pal₀.Carries (edgeQbar P))
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : InsertableTogether L Pal₀ X) (psd : X.PosSemidef)
    (S : ComponentSaturation L.core core_isHadamard X) :
    LatticeWidths S.endN.supp (hadamardColumnDual L.core core_isHadamard S.endN.supp) ∧
    LatticeWidths (hadamardColumnDual L.core core_isHadamard S.endN.supp)
      (hadamardColumnDual L.core core_isHadamard
        (hadamardColumnDual L.core core_isHadamard S.endN.supp)) := by
  have hsym : ∀ a b, X a b = X b a := fun a b => (psd_symm psd a b).symm
  have hΔ : InsertableTogether L Pal₀ (realOppositeDiamond L.core X) := by
    rw [← realDiam_eq_realOppositeDiamond]
    exact hX.diam hedge hsym
  rw [S.dual_supp]
  set D := hadamardColumnDual L.core core_isHadamard
  have iF := InsertableTogether.indicator_of_supp hX S.endN.supp S.endN.supp_iff
  have iDF := InsertableTogether.indicator_of_twin hΔ S.endD (D S.endN.supp) S.diam_twin
  have wF := S.supp_sat.1
  have wDF := classAverageWidth_of_mul (Nat.mul_pos S.endN.t_pos (Nat.two_pow_pos _)) S.supp_sat.2
  have lat : ∀ (Y Z : Setoid (Fin L.order)) (a b : ℕ), ClassAverageWidth Y a →
      ClassAverageWidth Z b → InsertableTogether L Pal₀ (setoidIndicator L Y) →
      InsertableTogether L Pal₀ (setoidIndicator L Z) → LatticeWidths Y Z := by
    intro Y Z a b wa wb hY hZ
    obtain ⟨c, d, wc, wd, hcd⟩ := latticeWidths_together nh Pal₀ hedge Y Z wa wb hY hZ
    exact ⟨a, b, c, d, wa, wb, wc, wd, hcd⟩
  exact ⟨lat _ _ _ _ wF wDF iF iDF, lat _ _ _ _ wDF wF iDF iF⟩

/-- **The nested blocks are multiples of projections** for an insertable
matrix `X` with saturation data: with `F` the support relation of `X` and
`G = ann F`, on every part of `F ∧ G` the square of `X ∘ 1_G` is a multiple of
`X ∘ 1_G`. -/
theorem nestedBlocks_of_componentSaturation_together (nh : ¬ IsTuringHard P)
    (hedge : Pal₀.Carries (edgeQbar P))
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : InsertableTogether L Pal₀ X) (nn : ∀ a b, 0 ≤ X a b)
    (psd : X.PosSemidef) (S : ComponentSaturation L.core core_isHadamard X)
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
  have eF := id
    (InsertableTogether.indicator_of_supp hX F S.endN.supp_iff)
  have hΔ : InsertableTogether L Pal₀ (realOppositeDiamond L.core X) := by
    rw [← realDiam_eq_realOppositeDiamond]
    exact hX.diam hedge hsym
  have eG := id
    (InsertableTogether.indicator_of_twin hΔ S.endD G S.diam_twin)
  -- the normalized matrix
  let T0 : Matrix (Fin L.order) (Fin L.order) ℝ := fun a b => c⁻¹ * X a b
  have eT0 : InsertableTogether L Pal₀ T0 := hX.inv_mul_of_diag hc hdiag
  let T : Matrix (Fin L.order) (Fin L.order) ℝ := fun a b => T0 a b * setoidIndicator L G a b
  have eT : InsertableTogether L Pal₀ T := eT0.had eG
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
  have avY : InsertableTogether L Pal₀ (matrixClassAverage Y) := by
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
  have avDY : InsertableTogether L Pal₀ (matrixClassAverage (D Y)) := by
    have hdiam := (dual_eq_of_available_uniform_widths L.core core_isHadamard Y (D Y) cY eY hcY
      wY wDY le_rfl hce).2
    have hsymY : ∀ a b, matrixClassAverage Y a b = matrixClassAverage Y b a := fun a b => by
      rw [matrixClassAverage_apply_of_width wY, matrixClassAverage_apply_of_width wY]
      by_cases h : Y.r a b
      · rw [ite_eq_left h, ite_eq_left (Y.symm' h)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (Y.symm' h')]
    have h := avY.diam hedge hsymY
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
    core_isHadamard hHsym (InsertableTogether L Pal₀) (InsertableTogether.levelAccess hedge)
    (fun A c hA => hA.natSmul c) (fun _ _ hA hB => hA.mul hB)
    (fun _ hA => hA.transpose) (fun _ hA => InsertableTogether.nestedSquare hedge hA) Y cY eY T' avY avDY
    wY wDY hce incl
  have odd := @oddUnary_of_rowUnary (Fin L.order) _ (InsertableTogether L Pal₀) L.core
    (fun {A} hA nnA posA => rowUnary_together nh hedge hA nnA posA)
    (fun {T} hT => InsertableTogether.nestedSquare hedge hT)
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

/-- **Lemma 32.8 (grid of a saturated Ising product).** Suppose that
the problem is not #P-hard. Let `X` be an insertable matrix on indices that is
real and symmetric (a real positive semidefinite matrix is symmetric), has
nonnegative entries, is positive semidefinite and has no zero row, and let `R`
and `C` be the partitions into its row classes and into its components.
Suppose that `C` is saturated and that `R` refines `ann C`. Then
`C ∧ ann C = R` and `C ∨ ann C = ann R`; in particular `R` is saturated. -/
theorem grid_of_saturated_components_together (nh : ¬ IsTuringHard P)
    (hedge : Pal₀.Carries (edgeQbar P))
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : InsertableTogether L Pal₀ X)
    (nn : ∀ a b, 0 ≤ X a b) (psd : X.PosSemidef) (full : FullRow X) {b : ℕ}
    (satC : IsSaturated L.core core_isHadamard (supportRel X) b)
    (nested : twinSetoid X ≤ hadamardColumnDual L.core core_isHadamard (supportRel X)) :
    supportRel X ⊓ hadamardColumnDual L.core core_isHadamard (supportRel X) = twinSetoid X ∧
      supportRel X ⊔ hadamardColumnDual L.core core_isHadamard (supportRel X) =
        hadamardColumnDual L.core core_isHadamard (twinSetoid X) ∧
      ∃ a, IsSaturated L.core core_isHadamard (twinSetoid X) a := by
  have : Nonempty (Fin L.order) := ⟨⟨0, L.order_pos⟩⟩
  have hsym : ∀ a b, X a b = X b a := fun a b => (psd_symm psd a b).symm
  obtain ⟨E⟩ := nonnegEndpoint_together_fullRow nh hedge hX nn psd full
  have hΔ : InsertableTogether L Pal₀ (realOppositeDiamond L.core X) := by
    rw [← realDiam_eq_realOppositeDiamond]
    exact hX.diam hedge hsym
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
  obtain ⟨endD⟩ := nonnegEndpoint_together_fullRow nh hedge hΔ nnΔ psdΔ fullΔ
  obtain ⟨S⟩ := componentSaturation_of_saturated L.core core_isHadamard core_symm_apply psd nn E
    endD satC
  rw [supportRel_eq_supp S.endN] at nested ⊢
  obtain ⟨lat3, lat4⟩ := latticeWidths_of_componentSaturation_together nh hedge hX psd S
  have hmeet := meet_eq_twin_of_endpoint L.core core_isHadamard S.endN nested
    (nestedBlocks_of_componentSaturation_together nh hedge hX nn psd S lat3 lat4)
  obtain ⟨hjoin, hsat⟩ :=
    sup_eq_dual_and_saturated_of_meet L.core core_isHadamard core_symm_apply S hmeet lat3 lat4
  exact ⟨hmeet, hjoin, hsat⟩

/-- **Lemma 32.8 (grid of a saturated Ising product).** Suppose that the problem is not
#P-hard. Let `X` be an insertable matrix on indices (a member of an insertable list `Xs`) that is
real and symmetric (a real positive semidefinite matrix is symmetric), has nonnegative entries, is
positive semidefinite and has no zero row, and let `R` and `C` be the partitions into its row
classes and into its components. Suppose that `C` is saturated and that `R` refines `ann C`. Then
`C ∧ ann C = R` and `C ∨ ann C = ann R`; in particular `R` is saturated. -/
theorem grid_of_saturated_components_full (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    {k : ℕ} (Xs : Fin k → Matrix (Fin L.order) (Fin L.order) ℂ) (ins : IndexListInsertable L Xs)
    (iX : Fin k) (hiX : ∀ u v, Xs iX u v = (X u v : ℂ))
    (nn : ∀ a b, 0 ≤ X a b) (psd : X.PosSemidef) (full : FullRow X) {b : ℕ}
    (satC : IsSaturated L.core core_isHadamard (supportRel X) b)
    (nested : twinSetoid X ≤ hadamardColumnDual L.core core_isHadamard (supportRel X)) :
    supportRel X ⊓ hadamardColumnDual L.core core_isHadamard (supportRel X) = twinSetoid X ∧
      supportRel X ⊔ hadamardColumnDual L.core core_isHadamard (supportRel X) =
        hadamardColumnDual L.core core_isHadamard (twinSetoid X) ∧
      ∃ a, IsSaturated L.core core_isHadamard (twinSetoid X) a := by
  obtain ⟨Pal₀, hedge, mem⟩ := exists_palette_of_indexListInsertable ins
  exact grid_of_saturated_components_together nh hedge (mem iX X hiX) nn psd full satC nested

/-- **Lemma 32.8 (grid of a saturated Ising product).** The printed statement: `SymPlGH.Paper.Together.grid_of_saturated_components_full`. -/
alias _root_.SymPlGH.Paper.FourCycle.grid_of_saturated_components := SymPlGH.Paper.Together.grid_of_saturated_components_full

end SymPlGH.Paper.Together
