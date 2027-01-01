module

public import SymPlGH.Paper.GridOfIsingProduct

@[expose] public section

attribute [local simp] Function.swap

/-!
# The grid lemma of Section 32 (Lemma 32.8)

At a sheet that is not hard, let `X` be an insertable matrix on the indices
(`RealAdjoinable`) that is real and symmetric, has nonnegative entries, is
positive semidefinite and has no zero row. Let `R` be its partition into row
classes (`twinSetoid X`) and `C` its partition into components
(`supportRel X`). If `C` is saturated and `R` refines `ann C`, then
`C ∧ ann C = R`, `C ∨ ann C = ann R`, and `R` is saturated
(`grid_of_saturated_components`).

Saturation of `R` is a conclusion. The data used are those of the endpoints
of `X` and of its diamond together with the saturation of `C` only
(`ComponentSaturation`): the partition test on `C` and `ann C` makes
`C ∧ ann C` saturated with annihilator `C ∨ ann C`; the nested step makes the
blocks of `X ∘ 1_{ann C}` on the parts of `C ∧ ann C` multiples of
projections; and the Ising product on a component, being positive definite,
makes each such part a single row class.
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

/-- The data of a nonnegative endpoint `N` whose partition into components is
saturated: the endpoints of `N` and of its diamond, the saturation of the components, the row classes of the diamond (the parts of
the annihilator of the components) and the double annihilator of the
components. -/
structure ComponentSaturation (N : Matrix C C ℝ) where
  endN : NonnegEndpoint N
  endD : NonnegEndpoint (realOppositeDiamond H N)
  supp_sat : IsSaturated H hadamard endN.supp (endN.t * 2 ^ endN.e)
  diam_twin : ∀ i j, realOppositeDiamond H N i = realOppositeDiamond H N j ↔
    (hadamardColumnDual H hadamard endN.supp).r i j
  dual_supp : hadamardColumnDual H hadamard (hadamardColumnDual H hadamard endN.supp) = endN.supp

/-- **Component saturation from a saturated partition into components.** Let
`N` be nonnegative and positive semidefinite, and let `N` and its diamond be
nonnegative endpoints. If the partition of `N` into components is saturated,
the data of `ComponentSaturation` hold. -/
theorem componentSaturation_of_saturated [Nonempty C] (symmetric : ∀ a b, H a b = H b a)
    {N : Matrix C C ℝ} (psd : N.PosSemidef) (nn : ∀ a b, 0 ≤ N a b)
    (endN : NonnegEndpoint N) (endD : NonnegEndpoint (realOppositeDiamond H N)) {b : ℕ}
    (satC : IsSaturated H hadamard (supportRel N) b) :
    Nonempty (ComponentSaturation H hadamard N) := by
  obtain ⟨i0⟩ := ‹Nonempty C›
  rw [supportRel_eq_supp endN] at satC
  have hb : b = endN.t * 2 ^ endN.e := by
    rw [← satC.1 i0, card_matrixAverageClass, ← endN.supp_width i0]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun j => (endN.supp_iff i0 j).symm)
  subst hb
  have diam_twin : ∀ i j, realOppositeDiamond H N i = realOppositeDiamond H N j ↔
      (hadamardColumnDual H hadamard endN.supp).r i j :=
    diam_sameRow_iff_dual H hadamard N psd nn endN.supp endN.supp_iff
  exact ⟨
    { endN := endN, endD := endD, supp_sat := satC, diam_twin := diam_twin,
      dual_supp := dual_dual_of_saturated H hadamard symmetric
        (Nat.mul_pos endN.t_pos (Nat.two_pow_pos _)) satC }⟩

/-- **The meet is the partition into row classes.** If the blocks of
`N ∘ 1_{ann C}` on the parts of `C ∧ ann C` are multiples of projections and
the row classes refine `ann C`, then `C ∧ ann C` is the partition into row
classes. -/
theorem meet_eq_twin_of_endpoint {N : Matrix C C ℝ} (E : NonnegEndpoint N)
    (hle : twinSetoid N ≤ hadamardColumnDual H hadamard E.supp)
    (nested : ∀ y₀, ∃ s : ℝ, ∀ y y',
      (E.supp ⊓ hadamardColumnDual H hadamard E.supp).r y₀ y →
      (E.supp ⊓ hadamardColumnDual H hadamard E.supp).r y₀ y' →
        ((N ⊙ Chart.indicator (hadamardColumnDual H hadamard E.supp)) *
          (N ⊙ Chart.indicator (hadamardColumnDual H hadamard E.supp))) y y' =
          s * (N ⊙ Chart.indicator (hadamardColumnDual H hadamard E.supp)) y y') :
    E.supp ⊓ hadamardColumnDual H hadamard E.supp = twinSetoid N := by
  set F := E.supp
  set DF := hadamardColumnDual H hadamard F
  set X := F ⊓ DF
  have hEF : twinSetoid N ≤ F := by
    intro a b hab
    have hab' : N a = N b := hab
    rw [← E.supp_iff, congrFun hab' b, E.diag]
    exact E.c_pos.ne'
  refine le_antisymm ?_ (le_inf hEF hle)
  intro y₀ y hy
  obtain ⟨s, hs⟩ := nested y₀
  let K : Finset C := Finset.univ.filter fun w => X.r y₀ w
  have memK : ∀ w, w ∈ K ↔ X.r y₀ w := fun w => by simp [K]
  have hTK : ∀ a ∈ K, ∀ w, (N ⊙ Chart.indicator DF) a w = if w ∈ K then N a w else 0 := by
    intro a ha w
    simp only [Matrix.hadamard_apply, Chart.indicator]
    have ha' := (memK a).mp ha
    by_cases hw : w ∈ K
    · have haw : X.r a w := X.trans (X.symm ha') ((memK w).mp hw)
      have : DF.r a w := haw.2
      simp [hw, this]
    · simp only [hw, ↓reduceIte]
      by_cases hDF : DF.r a w
      · have hF : ¬ F.r a w := fun hF => hw ((memK w).mpr (X.trans ha' ⟨hF, hDF⟩))
        rw [← E.supp_iff] at hF
        push Not at hF
        simp [hF]
      · simp [hDF]
  have hKclosed : ∀ a ∈ K, ∀ w, N a = N w → w ∈ K := by
    intro a ha w haw
    exact (memK w).mpr (X.trans ((memK a).mp ha) ⟨hEF haw, hle haw⟩)
  have hsq : ∀ a ∈ K, ∀ a' ∈ K, ∑ w ∈ K, N a w * N w a' = s * N a a' := by
    intro a ha a' ha'
    have e := hs a a' ((memK a).mp ha) ((memK a').mp ha')
    have hterm : ∀ j, (N ⊙ Chart.indicator DF) a j * (N ⊙ Chart.indicator DF) j a' =
        if j ∈ K then N a j * N j a' else 0 := by
      intro j
      rw [hTK a ha j]
      by_cases hj : j ∈ K
      · simp only [hj, ↓reduceIte, hTK j hj a', ha']
      · simp only [hj, ↓reduceIte, zero_mul]
    rw [Matrix.mul_apply, Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_filter,
      hTK a ha a'] at e
    simp only [ha', ↓reduceIte] at e
    rw [show (Finset.univ.filter fun j => j ∈ K) = K by ext; simp] at e
    exact e
  have hy0 : y₀ ∈ K := (memK y₀).mpr (X.refl y₀)
  have hyK : y ∈ K := (memK y).mpr hy
  have hne : N y₀ y ≠ 0 := (E.supp_iff y₀ y).mpr hy.1
  exact twins_of_block_sq E K hKclosed s hsq y₀ hy0 y hyK hne

/-- **The join and the saturation of the row classes.** If `C ∧ ann C` is the
partition into row classes, then `C ∨ ann C = ann R` and the partition into row
classes is saturated. -/
theorem sup_eq_dual_and_saturated_of_meet [Nonempty C] (symmetric : ∀ a b, H a b = H b a)
    {N : Matrix C C ℝ} (S : ComponentSaturation H hadamard N)
    (hmeet : S.endN.supp ⊓ hadamardColumnDual H hadamard S.endN.supp = twinSetoid N)
    (latF : LatticeWidths S.endN.supp (hadamardColumnDual H hadamard S.endN.supp))
    (latD : LatticeWidths (hadamardColumnDual H hadamard S.endN.supp)
      (hadamardColumnDual H hadamard (hadamardColumnDual H hadamard S.endN.supp))) :
    S.endN.supp ⊔ hadamardColumnDual H hadamard S.endN.supp =
        hadamardColumnDual H hadamard (twinSetoid N) ∧
      ∃ a, IsSaturated H hadamard (twinSetoid N) a := by
  obtain ⟨i0⟩ := ‹Nonempty C›
  have hsizes : (S.endN.t * 2 ^ S.endN.e) *
      (matrixAverageClass (hadamardColumnDual H hadamard S.endN.supp) i0).card =
        Fintype.card C := by
    rw [mul_comm]; exact S.supp_sat.2 i0
  have satDF := isSaturated_dual H hadamard symmetric (by have := S.endN.t_pos; positivity)
    S.supp_sat hsizes
  obtain ⟨h, ⟨c, satM⟩, -⟩ := dual_inf_of_saturated H hadamard S.supp_sat satDF latF latD
  rw [hmeet, S.dual_supp] at h
  rw [hmeet] at satM
  exact ⟨by rw [h, sup_comm], c, satM⟩

end Generic

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **The lattice widths of `C` and its annihilator** for an insertable matrix
with saturation data: the meets and joins of `(C, ann C)` and of
`(ann C, ann ann C)` are uniform, with the product of the widths of the meet
and the join equal to the product of the widths of the two partitions. -/
theorem latticeWidths_of_componentSaturation (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : RealAdjoinable L X) (psd : X.PosSemidef)
    (S : ComponentSaturation L.core core_isHadamard X) :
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
theorem nestedBlocks_of_componentSaturation (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : RealAdjoinable L X) (nn : ∀ a b, 0 ≤ X a b)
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

/-- **Lemma 32.8 (grid of a saturated Ising product).** Suppose that
the problem is not #P-hard. Let `X` be an insertable matrix on indices that is
real and symmetric (a real positive semidefinite matrix is symmetric), has
nonnegative entries, is positive semidefinite and has no zero row, and let `R`
and `C` be the partitions into its row classes and into its components.
Suppose that `C` is saturated and that `R` refines `ann C`. Then
`C ∧ ann C = R` and `C ∨ ann C = ann R`; in particular `R` is saturated. -/
theorem grid_of_saturated_components_core (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : RealAdjoinable L X)
    (nn : ∀ a b, 0 ≤ X a b) (psd : X.PosSemidef) (full : FullRow X) {b : ℕ}
    (satC : IsSaturated L.core core_isHadamard (supportRel X) b)
    (nested : twinSetoid X ≤ hadamardColumnDual L.core core_isHadamard (supportRel X)) :
    supportRel X ⊓ hadamardColumnDual L.core core_isHadamard (supportRel X) = twinSetoid X ∧
      supportRel X ⊔ hadamardColumnDual L.core core_isHadamard (supportRel X) =
        hadamardColumnDual L.core core_isHadamard (twinSetoid X) ∧
      ∃ a, IsSaturated L.core core_isHadamard (twinSetoid X) a := by
  have : Nonempty (Fin L.order) := ⟨⟨0, L.order_pos⟩⟩
  have hsym : ∀ a b, X a b = X b a := fun a b => (psd_symm psd a b).symm
  obtain ⟨E⟩ := nonnegEndpoint_of_realAdjoinable_fullRow nh hX nn psd full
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
  obtain ⟨S⟩ := componentSaturation_of_saturated L.core core_isHadamard core_symm_apply psd nn E
    endD satC
  rw [supportRel_eq_supp S.endN] at nested ⊢
  obtain ⟨lat3, lat4⟩ := latticeWidths_of_componentSaturation nh hX psd S
  have hmeet := meet_eq_twin_of_endpoint L.core core_isHadamard S.endN nested
    (nestedBlocks_of_componentSaturation nh hX nn psd S lat3 lat4)
  obtain ⟨hjoin, hsat⟩ :=
    sup_eq_dual_and_saturated_of_meet L.core core_isHadamard core_symm_apply S hmeet lat3 lat4
  exact ⟨hmeet, hjoin, hsat⟩

end SymPlGH.Paper.FourCycle
