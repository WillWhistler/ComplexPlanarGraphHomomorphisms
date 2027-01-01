module

public import SymPlGH.Hardness.Ordinary.Chart.IsoAdjoinable
public import SymPlGH.Hardness.Ordinary.Chart.ChartInputsProof
public import SymPlGH.Hardness.Ordinary.Chart.AssembleClosed
public import SymPlGH.Hardness.Ordinary.Channel.DiamondFacts
public import SymPlGH.Hardness.Ordinary.BlockFrame
public import SymPlGH.Hardness.Ordinary.AccessNeutral
public import SymPlGH.Hardness.Ordinary.PaletteSub

/-!
# The Kronecker form of Lemma 35.4 on the support components

Lemma 35.4 with Lemmas 31.6 and 31.7 (i): at a saturation datum of the selected pump, for every positive
rational `z`, the diamond of the isotropic family `R(z)` is, on each support
component, an Ising kernel read through the endpoint chart
(`endpointKronecker_point`, `kroneckerInputs`).

Proof. Three exact adjoinable binaries are carried by one palette with
access to the presentation (`levelAccess_exactAdjoinable`): `t R(1/2)`, the
diamond `Δ(R(z))` cut to the support relation `F`, and the twin indicator.
Dropping the charged labels (`binaryPaletteAccessU_sub`), restricting to the
`F`-class of `u₀` with the identity as bridge (`binaryPaletteAccessU_block`),
dropping the identity, and compressing the twin classes onto the cube by the
endpoint chart (`binaryPaletteAccessU_compress`; the twin indicator becomes the
identity) gives a neutral palette on the cube with access (`paletteAccess_of_U_zero`).
All three binaries are functions of the chart on the component: `R(z)` by its
form, the diamond because twins are related by `D(F)` (`secondaryMaximum`) and
the diamond of an `F`-supported matrix has equal rows on `D(F)`-classes
(`diamond_row_eq_of_dual`). The first binary reads the strict Ising point
`tensor (1/2)`, so the frame theorem (`blockFrame`) writes the second, whose
trace is positive, as a tied two-weight matrix; `ising_of_product` turns that
into `c · isingEntry t`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Core SymPlGH.TwoSorted SymPlGH.MixedTriangles
open SymPlGH.MixedRootedClass SymPlGH.IsingProbes
open scoped BigOperators Matrix
open scoped Classical

/-- **A product form with real values is an Ising kernel**: a real function on
a class, given on its cube labels by `C₀ ∏_l (a_l or b_l)` with a nonzero
diagonal, is `c · isingEntry t` for real `c`, `t`. -/
theorem ising_of_product {n : Type} {e : ℕ} (Dl : n → n → ℝ) (φ : n → Cube e) (cls : n → Prop)
    (u₀ : n) (hu₀ : cls u₀) (onto : ∀ x, ∃ v, cls v ∧ φ v = x) (C₀ : ℂ) (a b : Fin e → ℂ)
    (hform : ∀ u v, cls u → cls v →
      ((Dl u v : ℝ) : ℂ) = C₀ * ∏ l, (if φ u l = φ v l then a l else b l))
    (hdiag : Dl u₀ u₀ ≠ 0) :
    ∃ (c : ℝ) (t : Fin e → ℝ), ∀ u v, cls u → cls v → Dl u v = c * isingEntry t (φ u) (φ v) := by
  have hd := hform u₀ u₀ hu₀ hu₀
  simp only [↓reduceIte] at hd
  have ha : ∀ l, a l ≠ 0 := by
    intro l hl
    apply hdiag
    have : C₀ * ∏ k, a k = 0 :=
      mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ l) hl)
    exact_mod_cast hd.trans this
  -- normal form
  have hnorm : ∀ u v, cls u → cls v → ((Dl u v : ℝ) : ℂ) =
      (Dl u₀ u₀ : ℂ) * ∏ l, (if φ u l = φ v l then 1 else b l / a l) := by
    intro u v hu hv
    rw [hform u v hu hv, hd, mul_assoc, ← Finset.prod_mul_distrib]
    refine congrArg (HMul.hMul _) ?_
    refine Finset.prod_congr rfl fun l _ => ?_
    split_ifs
    · ring
    · field_simp [ha l]
  choose w hw1 hw2 using fun l : Fin e => onto (φ u₀ + unitVec l)
  let t : Fin e → ℝ := fun l => Dl u₀ (w l) / Dl u₀ u₀
  have hdiff (l k : Fin e) : φ u₀ k = φ (w l) k ↔ k ≠ l := by
    rw [hw2]
    simp only [Pi.add_apply, unitVec]
    by_cases hk : k = l
    · subst hk
      simp only [Pi.single_eq_same, ne_eq, not_true_eq_false, iff_false]
      intro h
      have : (1 : ZMod 2) = 0 := by
        have h' := congrArg (fun x => x - φ u₀ k) h
        simpa using h'.symm
      exact absurd this (by decide)
    · simp [hk]
  have ht : ∀ l, ((t l : ℝ) : ℂ) = b l / a l := by
    intro l
    have h := hnorm u₀ (w l) hu₀ (hw1 l)
    rw [Finset.prod_eq_single l (fun k _ hk => by rw [ite_eq_left ((hdiff l k).mpr hk)])
      (fun h => absurd (Finset.mem_univ l) h)] at h
    rw [ite_eq_right (fun h' => (hdiff l l).mp h' rfl)] at h
    have hd0 : (Dl u₀ u₀ : ℂ) ≠ 0 := by exact_mod_cast hdiag
    simp only [t]
    push_cast
    rw [h]
    field_simp
  refine ⟨Dl u₀ u₀, t, fun u v hu hv => ?_⟩
  have h := hnorm u v hu hv
  have : ((Dl u₀ u₀ * isingEntry t (φ u) (φ v) : ℝ) : ℂ) =
      (Dl u₀ u₀ : ℂ) * ∏ l, (if φ u l = φ v l then 1 else b l / a l) := by
    push_cast
    unfold isingEntry
    push_cast
    refine congrArg (HMul.hMul _) ?_
    refine Finset.prod_congr rfl fun l _ => ?_
    split_ifs
    · rfl
    · exact ht l
  exact_mod_cast h.trans this.symm

/-- The diagonal of the diamond is the total sum. -/
theorem realOppositeDiamond_diag {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHadamard) (S : Matrix ι ι ℝ) (i : ι) :
    realOppositeDiamond H S i i = ∑ a, ∑ b, S a b := by
  unfold realOppositeDiamond
  rw [oppositeDiamond_apply]
  have each (a b : ι) : (S a b : ℂ) * (H a i * star (H b i)) * star (H a i * star (H b i)) =
      (S a b : ℂ) := by
    have h1 := Channel.unit_mul_star hH a i
    have h2 := Channel.star_mul_unit hH b i
    rw [star_mul', star_star]
    calc (S a b : ℂ) * (H a i * star (H b i)) * (star (H a i) * H b i)
        = (S a b : ℂ) * (H a i * star (H a i)) * (star (H b i) * H b i) := by ring
      _ = S a b := by rw [h1, h2, mul_one, mul_one]
  simp only [each, Complex.re_sum, Complex.ofReal_re]

/-- Converting a bit to `ZMod 2` and back gives the bit. -/
theorem zBit_bitZ (b : Bool) : zBit (bitZ b) = b := by cases b <;> rfl

/-- The map from `ZMod 2` to bits is injective. -/
theorem zBit_injective : Function.Injective zBit := fun a b h => by
  rw [← bitZ_zBit a, ← bitZ_zBit b, h]

local instance (G : ExactFieldPresentation) : CharZero G.K := G.charZero

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **(Lemma 35.4), the Kronecker form at one point and one component.** -/
theorem endpointKronecker_point (I1 : ActualNonnegativeClassTheorem)
    (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hN : IsExtremalPump P L X)
    (S : SelectedSaturation L.core core_isHadamard X) (r : ℚ) (hr0 : 0 < r) (u₀ : Fin L.order) :
    ∃ (c : ℝ) (t : Fin S.endN.e → ℝ), ∀ u v, S.endN.supp.r u₀ u → S.endN.supp.r u₀ v →
      realOppositeDiamond L.core (endIso S.endN (r : ℝ)) u v =
        c * isingEntry t (S.endN.φ u) (S.endN.φ v) := by
  obtain ⟨l1, l2, -, -⟩ := chart_lattice_widths nh hN S
  obtain ⟨hle1, -⟩ := secondaryMaximum I1 hdiag nh hN S l1 l2
  have hpump := hN.1
  have nn : ∀ a b, 0 ≤ X a b := hpump.1.1
  have hXa : ClassActual P L X := hpump.2
  set E := S.endN with hEdef
  set F := E.supp with hFdef
  have hX : RealAdjoinable L X := realAdjoinable_of_classActual hXa nn
  have hH := (core_isHadamard (L := L))
  -- twins
  have twF : ∀ x x', X x = X x' → F.r x x' := fun x x' h => ((E.twin_iff x x').mp h).1
  have twφ : ∀ x x', X x = X x' → E.φ x = E.φ x' := fun x x' h => ((E.twin_iff x x').mp h).2
  have Fiff : ∀ x x' y y', F.r x x' → F.r y y' → (F.r x y ↔ F.r x' y') := fun x x' y y' hx hy =>
    ⟨fun h => F.trans' (F.trans' (F.symm' hx) h) hy,
      fun h => F.trans' (F.trans' hx h) (F.symm' hy)⟩
  -- the isotropic family
  set z : ℝ := (r : ℝ) with hzdef
  have hz0 : 0 < z := Rat.cast_pos.mpr hr0
  set R := endIso E z with hRdef
  have R_nn : ∀ a b, 0 ≤ R a b := by
    intro a b
    simp only [R, endIso]
    split_ifs
    · refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.prod_nonneg fun l _ => ?_)
      split_ifs
      · exact zero_le_one
      · exact hz0.le
    · exact le_rfl
  have r_supp : ∀ a b, R a b ≠ 0 → F.r a b := by
    intro a b h
    by_contra hf
    exact h (by simp only [R, endIso, hf, ↓reduceIte])
  have R_diag : ∀ a, 0 < R a a := by
    intro a
    simp only [R, endIso, F.refl' a, ↓reduceIte, Finset.prod_const_one, mul_one]
    exact inv_pos.mpr (by exact_mod_cast E.t_pos)
  set Δ := realOppositeDiamond L.core R with hΔdef
  have Δsymm : ∀ a b, Δ a b = Δ b a := fun a b => Channel.realOppositeDiamond_symm L.core R_nn a b
  have Δdiag : ∀ a, 0 < Δ a a := by
    intro a
    rw [hΔdef, realOppositeDiamond_diag hH]
    exact lt_of_lt_of_le (R_diag a) (le_trans
      (Finset.single_le_sum (f := fun b => R a b) (fun b _ => R_nn a b) (Finset.mem_univ a))
      (Finset.single_le_sum (f := fun c => ∑ b, R c b)
        (fun c _ => Finset.sum_nonneg fun b _ => R_nn c b) (Finset.mem_univ a)))
  have twinRow : ∀ x x', X x = X x' → Δ x = Δ x' := fun x x' h =>
    diamond_row_eq_of_dual L.core hH F R r_supp (hle1 h)
  -- the three binaries
  let T1 : Matrix (Fin L.order) (Fin L.order) ℝ := fun a b => (E.t : ℝ) * endIso E ((1 / 2 : ℚ) : ℝ) a b
  let Zm : Matrix (Fin L.order) (Fin L.order) ℝ := fun a b => Δ a b * setoidIndicator L F a b
  let IE : Matrix (Fin L.order) (Fin L.order) ℝ := setoidIndicator L (twinSetoid X)
  have eT1 : ExactAdjoinable L T1 :=
    (exactAdjoinable_endIso nh hXa nn E (1 / 2) (by norm_num)).smul (E.t : Qbar) (E.t : ℝ)
      (by simp)
  have eF : ExactAdjoinable L (setoidIndicator L F) :=
    exactAdjoinable_setoidIndicator (realAdjoinable_indicator_of_supp hX F E.supp_iff)
  have eΔ : ExactAdjoinable L Δ := by
    have h := (exactAdjoinable_endIso nh hXa nn E r hr0).diam fun a b => by
      simp only [endIso]
      by_cases h : F.r a b
      · rw [ite_eq_left h, ite_eq_left (F.symm' h)]
        refine congrArg (HMul.hMul _) ?_
        exact Finset.prod_congr rfl fun l _ => by simp only [eq_comm]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (F.symm' h')]
    rwa [realDiam_eq_realOppositeDiamond] at h
  have eZ : ExactAdjoinable L Zm := eΔ.had eF
  have eIE : ExactAdjoinable L IE := exactAdjoinable_setoidIndicator
    (realAdjoinable_indicator_of_twin hX E (twinSetoid X) fun a b => Iff.rfl)
  let Ts : Fin 3 → Matrix (Fin L.order) (Fin L.order) ℝ := ![T1, Zm, IE]
  have hTs : ∀ i, ExactAdjoinable L (Ts i) := by
    intro i
    fin_cases i
    · exact eT1
    · exact eZ
    · exact eIE
  -- values of the binaries
  have T1val : ∀ a b, T1 a b = if F.r a b then
      ∏ l, (if E.φ a l = E.φ b l then (1 : ℝ) else 1 / 2) else 0 := by
    intro a b
    simp only [T1, endIso]
    have ht : (E.t : ℝ) ≠ 0 := by exact_mod_cast E.t_pos.ne'
    split_ifs
    · rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]
      push_cast
      rfl
    · rw [mul_zero]
  have IEval : ∀ a b, IE a b = if X a = X b then 1 else 0 := by
    intro a b
    show (if (twinSetoid X).r a b then (1 : ℝ) else 0) = _
    by_cases h : X a = X b
    · rw [ite_eq_left (show (twinSetoid X).r a b from h), ite_eq_left h]
    · rw [ite_eq_right (show ¬ (twinSetoid X).r a b from h), ite_eq_right h]
  have Zval : ∀ a b, Zm a b = if F.r a b then Δ a b else 0 := by
    intro a b
    simp only [Zm, setoidIndicator]
    split_ifs <;> ring
  have vanish_real : ∀ i x y, ¬ F.r x y → Ts i x y = 0 := by
    intro i x y h
    fin_cases i
    · show T1 x y = 0
      rw [T1val, ite_eq_right h]
    · show Zm x y = 0
      rw [Zval, ite_eq_right h]
    · show IE x y = 0
      rw [IEval, ite_eq_right fun h' => h (twF x y h')]
  have twin_real : ∀ i x x' y y', X x = X x' → X y = X y' → Ts i x y = Ts i x' y' := by
    intro i x x' y y' hx hy
    have hF := Fiff x x' y y' (twF x x' hx) (twF y y' hy)
    fin_cases i
    · show T1 x y = T1 x' y'
      rw [T1val, T1val, twφ x x' hx, twφ y y' hy]
      by_cases h : F.r x y
      · rw [ite_eq_left h, ite_eq_left (hF.mp h)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (hF.mpr h')]
    · show Zm x y = Zm x' y'
      rw [Zval, Zval]
      have hΔ : Δ x y = Δ x' y' := by
        rw [twinRow x x' hx, Δsymm x' y, twinRow y y' hy, Δsymm]
      by_cases h : F.r x y
      · rw [ite_eq_left h, ite_eq_left (hF.mp h), hΔ]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (hF.mpr h')]
    · show IE x y = IE x' y'
      rw [IEval, IEval, hx, hy]
  -- the palette
  obtain ⟨Fld, b, M, charge, one, -, -, lab, acc, hone, hone0, -, -, -, -, hlab, hlab0⟩ :=
    levelAccess_exactAdjoinable L 3 Ts hTs
  have emb_inj : Function.Injective Fld.complexEmbedding := Fld.complexEmbedding.injective
  have Mvanish : ∀ i x y, ¬ F.r x y → M (lab i) x y = 0 := fun i x y h =>
    emb_inj (by rw [hlab, vanish_real i x y h, map_zero]; simp)
  have Mtwin : ∀ i x x' y y', X x = X x' → X y = X y' → M (lab i) x y = M (lab i) x' y' :=
    fun i x x' y y' hx hy => emb_inj (by rw [hlab, hlab, twin_real i x x' y y' hx hy])
  let ι1 : Fin 4 → Fin b := Fin.cons one lab
  have acc1 := binaryPaletteAccessU_sub P Fld M charge ι1 acc
  have ch1 : ∀ l, (charge ∘ ι1) l = 0 := by
    intro l
    refine Fin.cases ?_ (fun i => ?_) l
    · simp [ι1, hone0]
    · simp [ι1, hlab0]
  let blk : Fin L.order → Quotient F := fun x => Quotient.mk F x
  have blk_eq : ∀ x y, blk x = blk y ↔ F.r x y := fun x y => Quotient.eq
  have vanish1 : ∀ l x y, blk x ≠ blk y → (M ∘ ι1) l x y = 0 := by
    intro l x y h
    have hF : ¬ F.r x y := fun h' => h ((blk_eq x y).mpr h')
    refine Fin.cases ?_ (fun i => ?_) l
    · simp only [Function.comp_apply, ι1, Fin.cons_zero, hone]
      rw [ite_eq_right]
      rintro rfl
      exact hF (F.refl' x)
    · simp only [Function.comp_apply, ι1, Fin.cons_succ]
      exact Mvanish i x y hF
  have acc2 := binaryPaletteAccessU_block P Fld (M ∘ ι1) (charge ∘ ι1) acc1 blk vanish1 0
    (fun x y => by
      simp only [Function.comp_apply, ι1, Fin.cons_zero, hone]
      by_cases h : x = y <;> simp [h]) (ch1 0) (blk u₀)
  have acc3 := binaryPaletteAccessU_sub P Fld (supportComponentTables (M ∘ ι1) blk (blk u₀))
    (charge ∘ ι1) Fin.succ (by convert acc2)
  have M3val : ∀ i (x y : {x // blk x = blk u₀}),
      (supportComponentTables (M ∘ ι1) blk (blk u₀) ∘ Fin.succ) i x y = M (lab i) x.1 y.1 := by
    intro i x y
    simp only [Function.comp_apply, supportComponentTables, ι1, Fin.cons_succ]
  have memb : ∀ x : {x // blk x = blk u₀}, F.r u₀ x.1 := fun x => F.symm' ((blk_eq _ _).mp x.2)
  -- the chart on the cube
  choose sv hsv1 hsv2 using fun x' : PlanarHom.Boolean.Cube E.e => E.φ_onto u₀ (fun j => bitZ (x' j))
  let κ : {x // blk x = blk u₀} → PlanarHom.Boolean.Cube E.e := fun x j => zBit (E.φ x.1 j)
  have hκφ : ∀ x, (fun j => bitZ (κ x j)) = E.φ x.1 := fun x => funext fun j => bitZ_zBit _
  have hκeq : ∀ x y, κ x = κ y ↔ E.φ x.1 = E.φ y.1 := by
    intro x y
    constructor
    · intro h; rw [← hκφ x, ← hκφ y, h]
    · intro h; funext j; simp only [κ, h]
  have hsvφ : ∀ x', E.φ (sv x') = fun j => bitZ (x' j) := hsv2
  have twin_sec : ∀ x : {x // blk x = blk u₀}, X x.1 = X (sv (κ x)) := by
    intro x
    refine (E.twin_iff _ _).mpr ⟨F.trans' (F.symm' (memb x)) (hsv1 _), ?_⟩
    rw [hsvφ, hκφ]
  have fibres : ∀ c', Nat.card {x : {x // blk x = blk u₀} // κ x = c'} = E.t := by
    intro c'
    rw [← E.twin_width (sv c')]
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, (E.twin_iff _ _).mpr
          ⟨F.trans' (F.symm' (hsv1 c')) (memb x.1), by rw [hsvφ, ← hκφ x.1, x.2]⟩⟩
        invFun := fun w => ⟨⟨w.1, (blk_eq _ _).mpr
          (F.symm' (F.trans' (hsv1 c') (twF _ _ w.2)))⟩, by
            have h := twφ _ _ w.2
            rw [hsvφ] at h
            funext j
            show zBit (E.φ w.1 j) = c' j
            rw [← h, zBit_bitZ]⟩
        left_inv := fun x => rfl
        right_inv := fun w => rfl }
  let M' : Fin 3 → CubeMatrix E.e Fld.K := fun i x' y' => M (lab i) (sv x') (sv y')
  have blowUp : ∀ i (x y : {x // blk x = blk u₀}),
      (supportComponentTables (M ∘ ι1) blk (blk u₀) ∘ Fin.succ) i x y = M' i (κ x) (κ y) := by
    intro i x y
    rw [M3val]
    exact Mtwin i _ _ _ _ (twin_sec x) (twin_sec y)
  have blRead : ∀ x y : {x // blk x = blk u₀},
      (supportComponentTables (M ∘ ι1) blk (blk u₀) ∘ Fin.succ) 2 x y =
        if κ x = κ y then 1 else 0 := by
    intro x y
    rw [M3val]
    apply emb_inj
    rw [hlab]
    show ((IE x.1 y.1 : ℝ) : ℂ) = _
    rw [IEval]
    have hiff : X x.1 = X y.1 ↔ κ x = κ y := by
      rw [E.twin_iff, hκeq]
      exact ⟨fun h => h.2, fun h => ⟨F.trans' (F.symm' (memb x)) (memb y), h⟩⟩
    by_cases h : κ x = κ y
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, map_one]; simp
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h, map_zero]; simp
  have acc4 := (binaryPaletteAccessU_compress P Fld _ M' ((charge ∘ ι1) ∘ Fin.succ) κ E.t E.t_pos
    fibres blowUp acc3 2 (fun x y => by rw [blRead x y]; congr)).1
  have acc5 := paletteAccess_of_U_zero P Fld M' ((charge ∘ ι1) ∘ Fin.succ)
    (fun l => ch1 _) acc4
  have mem : ∀ l, M' l ∈ mixedFrame
      {A : CubeMatrix E.e Fld.K | ∃ l', ((charge ∘ ι1) ∘ Fin.succ) l' = 0 ∧ M' l' = A}
      (Set.range (Code.cycleTable M' (Fin.elim0 : Fin 0 → Fin 3 → Fin 3))) := fun l =>
    @subset_closure _ (matrixFrameTopology _ _) _ _
      (PlacedBinaryValue.of_binary (PlanarBinaryGraphValue.of_label _ _ ⟨l, ch1 _, rfl⟩))
  have read0 : ∀ x y, Fld.complexEmbedding (M' 0 x y) =
      (PlanarHom.Boolean.tensor (fun _ => (1 / 2 : ℝ)) x y : ℂ) := by
    intro x y
    show Fld.complexEmbedding (M (lab 0) (sv x) (sv y)) = _
    rw [hlab]
    show ((T1 (sv x) (sv y) : ℝ) : ℂ) = _
    rw [T1val, ite_eq_left (F.trans' (F.symm' (hsv1 x)) (hsv1 y)), hsvφ, hsvφ]
    congr 1
    unfold PlanarHom.Boolean.tensor PlanarHom.Boolean.W
    refine Finset.prod_congr rfl fun l _ => ?_
    simp only [bitZ_injective.eq_iff]
  obtain ⟨g, group, frm, -, -, hi, -, -⟩ := blockFrame_core P Fld M' ((charge ∘ ι1) ∘ Fin.succ)
    (Fin.elim0 : Fin 0 → Fin 3 → Fin 3) nh (fun l => l.elim0) acc5 (M' 0) (mem 0)
    (fun _ => 1 / 2) (fun _ => by norm_num) read0
  -- the diamond on the cube
  have emb1 : ∀ x' y', Fld.complexEmbedding (M' 1 x' y') = ((Zm (sv x') (sv y') : ℝ) : ℂ) :=
    fun x' y' => hlab 1 (sv x') (sv y')
  have trace1 : (M' 1).trace ≠ 0 := by
    intro h0
    have h := congrArg Fld.complexEmbedding h0
    rw [Matrix.trace, map_sum, map_zero] at h
    simp only [Matrix.diag, emb1, Zval, ite_eq_left (F.refl' _), ← Complex.ofReal_sum] at h
    have hpos : 0 < ∑ x', Δ (sv x') (sv x') :=
      Finset.sum_pos (fun x' _ => Δdiag _) Finset.univ_nonempty
    exact hpos.ne' (by exact_mod_cast h)
  obtain ⟨-, cK, w, hcw⟩ := hi (M' 1) (mem 1) trace1
  have hform : ∀ u v, F.r u₀ u → F.r u₀ v → ((Δ u v : ℝ) : ℂ) =
      Fld.complexEmbedding cK * ∏ l, (if E.φ u l = E.φ v l then
        Fld.complexEmbedding (w (group l, true)) else Fld.complexEmbedding (w (group l, false))) := by
    intro u v hu hv
    let xu : {x // blk x = blk u₀} := ⟨u, (blk_eq _ _).mpr (F.symm' hu)⟩
    let xv : {x // blk x = blk u₀} := ⟨v, (blk_eq _ _).mpr (F.symm' hv)⟩
    have h1 : Δ u v = Zm u v := by rw [Zval, ite_eq_left (F.trans' (F.symm' hu) hv)]
    have h2 : ((Zm u v : ℝ) : ℂ) = Fld.complexEmbedding (M' 1 (κ xu) (κ xv)) := by
      rw [← blowUp 1 xu xv, M3val, hlab]
      rfl
    rw [h1, h2, hcw]
    simp only [tiedTwoWeightMatrix, tiedBinaryWeight, Matrix.of_apply, map_mul, map_prod]
    refine congrArg (HMul.hMul _) ?_
    refine Finset.prod_congr rfl fun l _ => ?_
    have hκl : κ xu l = κ xv l ↔ E.φ u l = E.φ v l := ⟨fun h => zBit_injective h,
      fun h => by simp only [κ, xu, xv, h]⟩
    by_cases h : E.φ u l = E.φ v l
    · rw [ite_eq_left h, decide_eq_true (hκl.mpr h)]
    · rw [ite_eq_right h, decide_eq_false (fun h' => h (hκl.mp h'))]
  exact ising_of_product Δ E.φ (F.r u₀) u₀ (F.refl' u₀) (E.φ_onto u₀) _ _ _ hform
    (Δdiag u₀).ne'

/-- **(Lemma 35.4): the Kronecker form at every saturation datum.** -/
theorem kroneckerInputs (I1 : ActualNonnegativeClassTheorem) : KroneckerInputs := by
  intro q P L hdiag nh X hN S
  let f : ℕ → ℝ := fun k => ((1 / (k + 2) : ℚ) : ℝ)
  refine ⟨Set.range f, Set.infinite_range_of_injective ?_, ?_, ?_⟩
  · intro k k' h
    simp only [f, Rat.cast_inj] at h
    have : ((k : ℚ) + 2) = (k' : ℚ) + 2 := by
      have hk : ((k : ℚ) + 2) ≠ 0 := by positivity
      have hk' : ((k' : ℚ) + 2) ≠ 0 := by positivity
      field_simp at h
      linarith
    exact_mod_cast (by linarith : (k : ℚ) = k')
  · rintro _ ⟨k, rfl⟩
    simp only [f]
    push_cast
    constructor
    · positivity
    · rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  · rintro _ ⟨k, rfl⟩ u₀
    obtain ⟨c, t, h⟩ := endpointKronecker_point I1 hdiag nh hN S (1 / (k + 2)) (by positivity) u₀
    exact ⟨c, t, h⟩

/-- **(for Theorem 35.1)** from the crossed tests at the ordinary lifts. -/
theorem factorFormTheorem_of_crossed_exact (crossed : CrossedTestsExact) : FactorFormTheorem :=
  factorFormTheorem_of_tests_exact actual_nonnegative_class_theorem crossed
    (kroneckerInputs actual_nonnegative_class_theorem)

/-- **(for Theorem 35.1)** from the crossed tests. -/
theorem factorFormTheorem_of_crossed (crossed : CrossedTestsStatement) : FactorFormTheorem :=
  factorFormTheorem_of_crossed_exact crossed.exact

end SymPlGH.Hardness.Ordinary.Chart
