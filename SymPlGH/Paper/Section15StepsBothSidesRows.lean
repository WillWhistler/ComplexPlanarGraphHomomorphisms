module

public import SymPlGH.Paper.Section15StepsBothSidesListPass
public import SymPlGH.Paper.Section15StepsStringPassagesProofHerm
public import SymPlGH.Paper.Section15StepsDoubledPlaceReturn
public import SymPlGH.Paper.Section15StepsLiftsLetterString
public import SymPlGH.Paper.Section15StepsLiftsHostSupply
public import SymPlGH.Paper.Section15StepsShoreChartsKinds
public import SymPlGH.Paper.Section15StepsStringPassagesProofRealisable
public import SymPlGH.Paper.Section15StepsStringPassagesProofHost
public import SymPlGH.Evaluation.Odd.Fine.FrameCopy
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws
public import SymPlGH.Evaluation.Odd.Structure.OuterTransparent

/-!
# Section 15.11, Lemma 15.39 (7h): the fine classes of rows pass the strings returning to a place

At a place `p_c = γ_𝔩(e_{rsup}) γ_𝔯(e_{csup})` of a list of numbers of both kinds, the string `T^c` returning to the
place is cut from `𝒩 ⊗ T` by `l(p_c) r(p_c) = L_{p_c} ⊗ B_R A`, `B_R` and `A` the diagonal blocks of the coarse classes
of columns and of rows at their reference classes. The fine classes of rows pass `𝒩 ⊗ T` by `ρ` on the lists and by
`u_T` on the string; this passage commutes with `l(p_c) r(p_c)`, and cut by it on both sides it is the passage
`c_L` of the fine classes of rows through `T^c`.

* `listRhoPass_onRange`: `ρ` is a passage on the whole list wire (magic, unitary, carrying the unit);
* `returning_place_split`, `returning_herm`, `returning_refBlock`: the projection of the string returning to the place;
* `refBlock_host`, `hostCutChartAt_coiso`: `B_R = G̃ G̃^*`, and the chart of the host cut by the place maps onto
  the host `(V Vᵛ)^c`;
* `commutesPass_cut_left`, `commutesPass_cut_right`: cutting by a projection keeps the squares of the two actions;
* `rowsPass`: the passage `c_L`; `rowsPass_onRange`, `rowsPass_herm`, `rowsPass_actions`, `rowsPass_realisable`,
  `rowsPass_seed`, `stringSeedAt_ne`: the properties of a wire that the fine classes of rows pass;
* `rowsPass_host`: for `V Vᵛ` the passage is the passage `c_Z` of the host, the lists passed by `ρ`;
* `rowsPass_hostUnit`: the unit of the host is transparent for the passage through the host.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.TwoSorted.MarkedRectangularOperator Word
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {N : ℕ} (w : Fin N → σ)
  {Y : Type} [Fintype Y] [DecidableEq Y]

theorem listRhoPass_onRange (P : F.Carrier Y) (hm : ∀ t, Fine.CarrierMagic (P.pass t))
    (hu : ∀ t, Fine.CarrierRowUnit (P.pass t)) : PassageOnRange 1 (listRhoPass F w P) := by
  obtain ⟨u1, u2⟩ := framePassage_unitary F w P
  have hcol : Fine.ColumnProduct (listRhoPass F w P) :=
    (Fine.columnProduct_adjoint_iff _).2 (Fine.carrierMagic_cablePass _ fun i => hm (w i))
  have hrow : Fine.RowUnit (listRhoPass F w P) :=
    (Fine.rowUnit_adjoint_iff _).2 (Fine.carrierRowUnit_cablePass _ fun i => hu (w i))
  refine ⟨?_, ?_, fun a b => ⟨Matrix.mul_one _, Matrix.one_mul _⟩, hcol, hrow, fun x => ?_⟩
  · rw [listRhoPass, conjTranspose_conjTranspose, u1, Matrix.one_kronecker_one]
  · rw [listRhoPass, conjTranspose_conjTranspose, u2, Matrix.one_kronecker_one]
  · set ones : Matrix Y Unit ℂ := Matrix.of fun _ _ => 1
    have hw : ∀ i (x x' : F.X (w i)), passageBlock (P.pass (w i)) x x' * ones = if x = x' then ones else 0 := by
      intro i x x'
      ext y u
      have hh := ((P.magic (w i)).hermitian x x').eq
      have hr := hu (w i) x' x y
      have e : ∑ a, passageBlock (P.pass (w i)) x x' y a = star (∑ a, passageBlock (P.pass (w i)) x x' a y) := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        conv_lhs => rw [← hh]
        rfl
      simp only [Matrix.mul_apply, ones, Matrix.of_apply, mul_one]
      rw [e, hr]
      by_cases h : x = x'
      · subst h; simp
      · simp [h, Ne.symm h]
    ext z z'
    rw [Matrix.sum_apply]
    simp only [passageBlock_rhoPass]
    have hc := congrFun (congrFun (CodeFamily.cableBlocks_transparent (fun i => P.pass (w i)) ones hw z' z) x) ()
    simp only [Matrix.mul_apply, ones, Matrix.of_apply, mul_one] at hc
    rw [← star_sum, hc, Matrix.one_apply]
    by_cases h : z = z'
    · subst h; simp
    · simp [h, Ne.symm h]

end Generic

section Cut

variable {D W X : Type} [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]

theorem passageBlock_thetaPass_one {R : Matrix X X ℂ} (hR : Rᴴ = R) (c : Matrix (X × D) (D × X) ℂ) (a b : D) :
    passageBlock (thetaPass 1 R c) a b = R * passageBlock c a b * R := by
  rw [passageBlock_thetaPass, inv_one, one_smul, hR]

/-- **Cutting a passage by a projection keeps the square of a left action** that the projection intertwines. -/
theorem commutesPass_cut_left {ρ : Matrix (W × D) (D × W) ℂ} {c : Matrix (X × D) (D × X) ℂ}
    {f : Matrix X (W × X) ℂ} {R : Matrix X X ℂ} (hR : Rᴴ = R)
    (hf : CommutesPass (successiveCarrierPassage ρ c) c f) (hRf : R * f = f * ((1 : Matrix W W ℂ) ⊗ₖ R)) :
    CommutesPass (successiveCarrierPassage ρ (thetaPass 1 R c)) (thetaPass 1 R c) f := by
  rw [commutesPass_iff_block] at hf ⊢
  intro a b
  have e : passageBlock (successiveCarrierPassage ρ (thetaPass 1 R c)) a b =
      ((1 : Matrix W W ℂ) ⊗ₖ R) * passageBlock (successiveCarrierPassage ρ c) a b * ((1 : Matrix W W ℂ) ⊗ₖ R) := by
    simp only [passageBlock_successiveCarrierPassage, passageBlock_thetaPass_one hR, Matrix.mul_sum, Matrix.sum_mul,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [e, passageBlock_thetaPass_one hR, Matrix.mul_assoc, Matrix.mul_assoc, hRf, ← Matrix.mul_assoc
    (passageBlock c a b), hf, ← Matrix.mul_assoc R, ← Matrix.mul_assoc R, hRf]
  simp only [Matrix.mul_assoc]

/-- **Cutting a passage by a projection keeps the square of a right action** that the projection intertwines. -/
theorem commutesPass_cut_right {ρ : Matrix (W × D) (D × W) ℂ} {c : Matrix (X × D) (D × X) ℂ}
    {f : Matrix X (X × W) ℂ} {R : Matrix X X ℂ} (hR : Rᴴ = R)
    (hf : CommutesPass (successiveCarrierPassage c ρ) c f) (hRf : R * f = f * (R ⊗ₖ (1 : Matrix W W ℂ))) :
    CommutesPass (successiveCarrierPassage (thetaPass 1 R c) ρ) (thetaPass 1 R c) f := by
  rw [commutesPass_iff_block] at hf ⊢
  intro a b
  have e : passageBlock (successiveCarrierPassage (thetaPass 1 R c) ρ) a b =
      (R ⊗ₖ (1 : Matrix W W ℂ)) * passageBlock (successiveCarrierPassage c ρ) a b * (R ⊗ₖ (1 : Matrix W W ℂ)) := by
    simp only [passageBlock_successiveCarrierPassage, passageBlock_thetaPass_one hR, Matrix.mul_sum, Matrix.sum_mul,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [e, passageBlock_thetaPass_one hR, Matrix.mul_assoc, Matrix.mul_assoc, hRf, ← Matrix.mul_assoc
    (passageBlock c a b), hf, ← Matrix.mul_assoc R, ← Matrix.mul_assoc R, hRf]
  simp only [Matrix.mul_assoc]

end Cut

section ActMaps

variable {F : CodeFamily Bool} {N : ℕ} (w : Fin N → Bool) {Y : Type} [Fintype Y] [DecidableEq Y]

theorem adjLeft_eq_leftActMap (η : F.Tup w → ℂ) :
    adjLeft (Y := Y) F w η = leftActMap (F := F) w Y * vecInsL η := by
  ext ⟨x, t⟩ ⟨x', t'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, leftActMap, vecInsL, Matrix.of_apply, adjLeft,
    kroneckerMap_apply, listLeft, Evaluation.Odd.Structure.leftMulM, Pi.single_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  split_ifs <;> simp

theorem adjRight_eq_rightActMap (P : F.Carrier Y) (η : F.Tup w → ℂ) :
    adjRight F w P η = rightActMap (F := F) w P * vecInsR η := by
  ext ⟨x, t⟩ ⟨x', t'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, rightActMap, vecInsR, Matrix.of_apply, adjRight,
    Evaluation.Odd.Structure.rightActM, Pi.single_apply, mul_ite, Prod.mk.injEq,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ite_and]
  simp only [Finset.mul_sum, Finset.sum_mul]
  symm
  rw [Finset.sum_eq_single x', Finset.sum_eq_single t']
  · simp only [if_true]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem leftActMap_comm (A : Matrix (F.Tup w × Y) (F.Tup w × Y) ℂ)
    (hA : ∀ η, A * adjLeft F w η = adjLeft F w η * A) :
    A * leftActMap (F := F) w Y = leftActMap (F := F) w Y * ((1 : Matrix (F.Tup w) (F.Tup w) ℂ) ⊗ₖ A) := by
  ext x ⟨g, y⟩
  have h := congrFun (congrFun (hA (Pi.single g 1)) x) y
  have e1 : (A * leftActMap (F := F) w Y) x (g, y) = (A * adjLeft (Y := Y) F w (Pi.single g 1)) x y := by
    simp only [Matrix.mul_apply, leftActMap, Matrix.of_apply]
  have e2 : (leftActMap (F := F) w Y * ((1 : Matrix (F.Tup w) (F.Tup w) ℂ) ⊗ₖ A)) x (g, y) =
      (adjLeft (Y := Y) F w (Pi.single g 1) * A) x y := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single g]
    · simp only [Matrix.mul_apply, leftActMap, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply, if_true,
        one_mul]
    · intro g' _ hg
      exact Finset.sum_eq_zero fun _ _ => by simp [kroneckerMap_apply, Matrix.one_apply, hg]
    · simp
  rw [e1, e2, h]

theorem rightActMap_comm (P : F.Carrier Y) (A : Matrix (F.Tup w × Y) (F.Tup w × Y) ℂ)
    (hA : ∀ η, A * adjRight F w P η = adjRight F w P η * A) :
    A * rightActMap (F := F) w P = rightActMap (F := F) w P * (A ⊗ₖ (1 : Matrix (F.Tup w) (F.Tup w) ℂ)) := by
  ext x ⟨u, g⟩
  have h := congrFun (congrFun (hA (Pi.single g 1)) x) u
  have e1 : (A * rightActMap (F := F) w P) x (u, g) = (A * adjRight F w P (Pi.single g 1)) x u := by
    simp only [Matrix.mul_apply, rightActMap, Matrix.of_apply]
  have e2 : (rightActMap (F := F) w P * (A ⊗ₖ (1 : Matrix (F.Tup w) (F.Tup w) ℂ))) x (u, g) =
      (adjRight F w P (Pi.single g 1) * A) x u := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single g]
    · simp only [rightActMap, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply, if_true, mul_one]
    · intro g' _ hg
      simp [kroneckerMap_apply, Matrix.one_apply, hg]
    · simp
  rw [e1, e2, h]

theorem listLeft_eq_frameMul (η : F.Tup w → ℂ) :
    listLeft F w η = F.frameMul w * vecInsL (X := F.Tup w) η := by
  ext z z'
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, vecInsL, Matrix.of_apply, listLeft,
    Evaluation.Odd.Structure.leftMulM, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end ActMaps

section Place

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)

namespace Corner

theorem passageBlock_ref_eq {Y : Type} [Fintype Y] [DecidableEq Y] (W : (shoreFamily M).Carrier Y) {t : Bool}
    (ht : t = true) {b : (shoreFamily M).X t} (hb : HEq b S.charts.right.referenceClass) :
    passageBlock (W.pass t) b b = passageBlock (W.pass true) (refC M) (refC M) := by
  subst ht
  obtain rfl := eq_of_heq hb
  rfl

/-- **The string returning to a place, split**: `l(p_c) r(p_c) = L_{p_c} ⊗ B_R A`, `A` the diagonal block of the
coarse classes of rows at their reference class, a self-adjoint block commuting with `B_R` and fixing the seed. -/
theorem returning_place_split {N : ℕ} {sort : Fin N → Bool} {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (T : List Bool) :
    ∃ A : Matrix (strType q T) (strType q T) ℂ, Aᴴ = A ∧ A * refBlock M T = refBlock M T * A ∧
      A *ᵥ strSeed M T = strSeed M T ∧
      returning (shoreKindCharts M) sort pc T = listLeft (shoreFamily M) sort pc ⊗ₖ (refBlock M T * A) := by
  obtain ⟨lnum, rnum, hl, hr, a, b, ha, hb, rfl⟩ := hpc
  have fa := shore_flipsL M hl ha
  have fb := shore_flipsR M hr hb
  have h := returnProj_place₂ sort ((shoreKindCharts M).strCarrier T) lnum rnum a b fa fb
  have hA := ((((shoreKindCharts M).strCarrier T).magic (sort lnum)).hermitian a a).eq
  refine ⟨passageBlock (((shoreKindCharts M).strCarrier T).pass (sort lnum)) a a, hA,
    refBlock_comm M T (sort lnum) a a, ?_, ?_⟩
  · rw [strSeed_transparent M T (sort lnum)]
    simp
  · change returnProj (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) _ = _
    rw [h, passageBlock_ref_eq M _ hr hb, hA]

theorem listLeft_isPlace {N : ℕ} {sort : Fin N → Bool} {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) :
    (listLeft (shoreFamily M) sort pc)ᴴ = listLeft (shoreFamily M) sort pc ∧
      listLeft (shoreFamily M) sort pc * listLeft (shoreFamily M) sort pc = listLeft (shoreFamily M) sort pc ∧
      listLeft (shoreFamily M) sort pc *ᵥ pc = pc := by
  have hpp := (isPlace_letterFacts M sort pc hpc).1
  obtain ⟨lnum, rnum, hl, hr, a, b, ha, hb, rfl⟩ := hpc
  have fa := shore_flipsL M hl ha
  have fb := shore_flipsR M hr hb
  refine ⟨by rw [listLeft_place sort fa fb, placeInd_herm], by rw [listLeft_place sort fa fb, placeInd_idem], ?_⟩
  rw [listLeft_mulVec, hpp]

theorem returning_herm {N : ℕ} {sort : Fin N → Bool} {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (T : List Bool) :
    (returning (shoreKindCharts M) sort pc T)ᴴ = returning (shoreKindCharts M) sort pc T := by
  obtain ⟨A, hA, hAB, -, e⟩ := returning_place_split M hpc T
  rw [e, conjTranspose_kronecker, (listLeft_isPlace M hpc).1, conjTranspose_mul, hA, refBlock_herm, hAB]

theorem returning_idem' {N : ℕ} {sort : Fin N → Bool} {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (T : List Bool) :
    returning (shoreKindCharts M) sort pc T * returning (shoreKindCharts M) sort pc T =
      returning (shoreKindCharts M) sort pc T :=
  returning_idem _ sort pc T (isPlace_letterFacts M sort pc hpc).1

/-- **The string returning to the place lies in the range of `1 ⊗ B_R`.** -/
theorem returning_refBlock {N : ℕ} {sort : Fin N → Bool} {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (T : List Bool) :
    returning (shoreKindCharts M) sort pc T * ((1 : Matrix ((shoreFamily M).Tup sort) _ ℂ) ⊗ₖ refBlock M T) =
      returning (shoreKindCharts M) sort pc T := by
  obtain ⟨A, -, hAB, -, e⟩ := returning_place_split M hpc T
  rw [e, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, hAB, ← Matrix.mul_assoc, refBlock_idem]

theorem returning_mulVec_seed {N : ℕ} {sort : Fin N → Bool} {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (T : List Bool) :
    returning (shoreKindCharts M) sort pc T *ᵥ Evaluation.Frames.tensorVec pc (strSeed M T) =
      Evaluation.Frames.tensorVec pc (strSeed M T) := by
  obtain ⟨A, -, -, hAs, e⟩ := returning_place_split M hpc T
  rw [e, kronecker_mulVec_tensorVec', (listLeft_isPlace M hpc).2.2, ← Matrix.mulVec_mulVec, hAs, refBlock_seed]

theorem hostChartStr_eq :
    hostChartStr M = (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) * hostZChart S.charts :
      Matrix (strType q [true, false]) (pair.rightSupport × Fin q) ℂ) := by
  ext ⟨y1, y2, u⟩ w
  cases u
  change hostZChart S.charts (y1, y2) w =
    ∑ x : Fin q × Fin q, ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) (y1, (y2, ())) x *
      hostZChart S.charts x w
  rw [Finset.sum_eq_single (y1, y2)]
  · simp [strRightUnit]
  · rintro ⟨a, b⟩ _ hab
    by_cases ha : y1 = a
    · have hb : ¬ y2 = b := fun hb => hab (by rw [← ha, ← hb])
      simp [strRightUnit, Matrix.one_apply, hb]
    · simp [strRightUnit, ha]
  · simp

/-- **The host fills the cut of `V Vᵛ`**: `B_R = G̃ G̃^*` in the coordinates of the string. -/
theorem refBlock_host : refBlock M [true, false] = hostChartStr M * (hostChartStr M)ᴴ := by
  set K : Matrix (strType q [true, false]) (Fin q × Fin q) ℂ :=
    (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q) with hK
  have hom : Carrier.Hom (M.L1.tensor M.Lv) ((shoreKindCharts M).strCarrier [true, false]) K :=
    (Carrier.Hom.id M.L1).kron (hom_strRightUnit M.Lv)
  have hKK : K * Kᴴ = 1 := by
    change ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) *
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q))ᴴ = (1 : Matrix (Fin q × (Fin q × Unit)) _ ℂ)
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, strRightUnit_coiso,
      Matrix.one_kronecker_one]
  have hb := hom true (refC M) (refC M)
  rw [refBlock_eq, hostChartStr_eq]
  change _ = (K * hostZChart S.charts) * (K * hostZChart S.charts)ᴴ
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc K, ← blockHost_eq M]
  calc passageBlock (((shoreKindCharts M).strCarrier [true, false]).pass true) (refC M) (refC M)
      = passageBlock (((shoreKindCharts M).strCarrier [true, false]).pass true) (refC M) (refC M) * (K * Kᴴ) := by
        rw [hKK, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hb]

/-- **The chart of the host cut by the place maps onto the string returning to the place**: `J J^* = l(p_c) r(p_c)`. -/
theorem hostCutChartAt_coiso {N : ℕ} {sort : Fin N → Bool} {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) :
    hostCutChartAt M sort pc * (hostCutChartAt M sort pc)ᴴ = returning (shoreKindCharts M) sort pc [true, false] := by
  obtain ⟨A, -, hAB, -, e⟩ := returning_place_split M hpc [true, false]
  obtain ⟨hLh, hLL, -⟩ := listLeft_isPlace M hpc
  have hH : hostStrChartAt M sort pc * (hostStrChartAt M sort pc)ᴴ =
      listLeft (shoreFamily M) sort pc ⊗ₖ refBlock M [true, false] := by
    change (listLeft (shoreFamily M) sort pc ⊗ₖ hostChartStr M) * (listLeft (shoreFamily M) sort pc ⊗ₖ hostChartStr M)ᴴ = _
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hLh, hLL, ← refBlock_host]
  have hRH : returning (shoreKindCharts M) sort pc [true, false] *
      (listLeft (shoreFamily M) sort pc ⊗ₖ refBlock M [true, false]) = returning (shoreKindCharts M) sort pc [true, false] := by
    rw [e, ← mul_kronecker_mul, hLL, Matrix.mul_assoc, hAB, ← Matrix.mul_assoc, refBlock_idem]
  unfold hostCutChartAt
  rw [conjTranspose_mul, returning_herm M hpc, Matrix.mul_assoc, ← Matrix.mul_assoc (hostStrChartAt M sort pc), hH,
    ← Matrix.mul_assoc, hRH, returning_idem' M hpc]

end Corner

end Place


section Rows

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)
  (hfin : FinitePowerRays (transportedProjection (Corner.transferAmbPass M 1) (Corner.transferRangeProj M 1 0)))
  {N : ℕ} (sort : Fin N → Bool)

namespace Corner

include hfin in
/-- **The passage of the fine classes of rows through `𝒩 ⊗ T` is a passage on the range of `1 ⊗ B_R`.** -/
theorem rowListPass_onRange (T : List Bool) :
    PassageOnRange ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ refBlock M T)
      (rowListPass M sort T) :=
  passageOnRange_successive (listRhoPass_onRange (shoreFamily M) sort M.DL M.DL_magic M.DL_rowUnit)
    (stripPass_onRange M hfin T)

include xfer roots conj keep positive d hfin in
/-- **The projection of the string returning to a place commutes with the passage through `𝒩 ⊗ T`.** -/
theorem rowListPass_returning {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (T : List Bool) :
    CommutesPass (rowListPass M sort T) (rowListPass M sort T) (returning (shoreKindCharts M) sort pc T) := by
  have ht := rhoPass_place_transparent M sort hpc
  have hL : CommutesPass (rowListPass M sort T) (rowListPass M sort T) (adjLeft (shoreFamily M) sort pc) := by
    rw [adjLeft_eq_leftActMap]
    exact (commutesPass_vecInsL ht).passComp (rowListPass_left M sort T)
  have hR : CommutesPass (rowListPass M sort T) (rowListPass M sort T)
      (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) pc) := by
    rw [adjRight_eq_rightActMap]
    exact (commutesPass_vecInsR ht).passComp
      (rowListPass_right M xfer roots conj keep positive d hfin sort T)
  exact hR.passComp hL


theorem rowsTheta_data {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (T : List Bool) :
    ThetaData 1 (returning (shoreKindCharts M) sort pc T) (returning (shoreKindCharts M) sort pc T)
      (returning (shoreKindCharts M) sort pc T)
      ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ refBlock M T) := by
  have hh := returning_herm M hpc T
  have hi := returning_idem' M hpc T
  refine ⟨one_ne_zero, star_one ℂ, ?_, ?_, hh, hi, hh, hi, ?_, returning_refBlock M hpc T⟩
  · rw [hh, hi, one_smul]
  · rw [hh, hi, one_smul]
  · rw [conjTranspose_kronecker, conjTranspose_one, refBlock_herm]

/-- **The passage of the fine classes of rows through the string `T^c` returning to the place** (Lemma 15.39):
the passage through `𝒩 ⊗ T`, the lists passed by `ρ`, cut on both sides by `l(p_c) r(p_c)`. -/
def rowsPass (pc : (shoreFamily M).Tup sort → ℂ) (T : List Bool) :
    Matrix (((shoreFamily M).Tup sort × strType q T) × pair.rightSupport)
      (pair.rightSupport × ((shoreFamily M).Tup sort × strType q T)) ℂ :=
  thetaPass 1 (returning (shoreKindCharts M) sort pc T) (rowListPass M sort T)

include xfer roots conj keep positive d hfin

theorem rowsPass_onRange {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (T : List Bool) :
    PassageOnRange (returning (shoreKindCharts M) sort pc T) (rowsPass M sort pc T) :=
  (rowsTheta_data M sort hpc T).onRange (rowListPass_onRange M hfin sort T)
    (rowListPass_returning M xfer roots conj keep positive d hfin sort hpc T)

theorem rowsPass_herm {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (T : List Bool)
    (a b : pair.rightSupport) : (passageBlock (rowsPass M sort pc T) a b)ᴴ = passageBlock (rowsPass M sort pc T) a b :=
  (rowsPass_onRange M xfer roots conj keep positive d hfin sort hpc T).block_herm a b

theorem rowsPass_actions {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (T : List Bool) :
    CommutesPass (successiveCarrierPassage (listRhoPass (shoreFamily M) sort M.DL) (rowsPass M sort pc T))
        (rowsPass M sort pc T) (leftActMap (F := shoreFamily M) sort (strType q T)) ∧
      CommutesPass (successiveCarrierPassage (rowsPass M sort pc T) (listRhoPass (shoreFamily M) sort M.DL))
        (rowsPass M sort pc T) (rightActMap (F := shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) := by
  have hh := returning_herm M hpc T
  have hc := (isPlace_letterFacts M sort pc hpc).2.1
  refine ⟨commutesPass_cut_left hh (rowListPass_left M sort T) ?_,
    commutesPass_cut_right hh (rowListPass_right M xfer roots conj keep positive d hfin sort T) ?_⟩
  · exact leftActMap_comm sort _ fun η => (returning_comm _ sort pc T hc η).1
  · exact rightActMap_comm sort _ _ fun η => (returning_comm _ sort pc T hc η).2

theorem rowsPass_seed {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (T : List Bool) :
    Transparent (rowsPass M sort pc T) (stringSeedAt M sort pc T) := by
  have ht : Transparent (rowListPass M sort T) (Evaluation.Frames.tensorVec pc (strSeed M T)) :=
    Transparent.successive (rhoPass_place_transparent M sort hpc) (stripPass_seed M hfin T)
  have h := (rowsTheta_data M sort hpc T).transparent (returning_mulVec_seed M hpc T) ht
  rw [returning_mulVec_seed M hpc T] at h
  exact h


omit hfin in
/-- **The passage `ρ` of the fine classes of rows through the lists is realisable**, at lists of both kinds. -/
theorem listRhoPass_realisable {N' : ℕ} (sort' : Fin (N' + 1) → Bool) :
    ((fineRowsWord M d).tensor ((shoreKindCharts M).listChart sort')).Realisable
      (((shoreKindCharts M).listChart sort').tensor (fineRowsWord M d)) (listRhoPass (shoreFamily M) sort' M.DL) := by
  have pass : ∀ s, M.DL.pass s ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (outerCodeWord D period s)) (fineRowsWord M d).side)
      (Fin.append (fineRowsWord M d).side (shores (outerCodeWord D period s)))
      (Fin.append (currents (outerCodeWord D period s)) (fineRowsWord M d).current)
      (Fin.append (fineRowsWord M d).current (currents (outerCodeWord D period s)))
      (orderedProductChart (outerCodeChart S.charts s) (fineRowsWord M d).chart)
      (orderedProductChart (fineRowsWord M d).chart (outerCodeChart S.charts s)) := by
    intro s
    have h : M.DL.pass s ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (Fin.append (shores (outerCodeWord D period s)) (shores (leftHostAL M).word))
        (Fin.append (shores (leftHostAL M).word) (shores (outerCodeWord D period s)))
        (Fin.append (currents (outerCodeWord D period s)) (currents (leftHostAL M).word))
        (Fin.append (currents (leftHostAL M).word) (currents (outerCodeWord D period s)))
        (orderedProductChart (outerCodeChart S.charts s) (dChart M))
        (orderedProductChart (dChart M) (outerCodeChart S.charts s)) := FineBase.pass_mem xfer (leftFine M xfer) s
    rw [leftHostAL_currents] at h
    rw [fineRowsWord, fineWordL_eq M d]
    exact h
  have h := kindList_framePassage_realisable M xfer sort' M.DL (fineRowsWord M d) (fineWireL_wire xfer d) pass
  exact h.adjoint C conj keep


/-- **The passage of the fine classes of rows through the string returning to the place is realisable.** -/
theorem rowsPass_realisable {N' : ℕ} (sort' : Fin (N' + 1) → Bool) {pc : (shoreFamily M).Tup sort' → ℂ}
    (hpc : IsPlace M sort' pc) (T : List Bool) :
    ((((shoreKindCharts M).listChart sort').tensor ((shoreKindCharts M).legString T)).tensor (fineRowsWord M d)).Realisable
      ((fineRowsWord M d).tensor (((shoreKindCharts M).listChart sort').tensor ((shoreKindCharts M).legString T)))
      (rowsPass M sort' pc T)ᴴ := by
  have hρ := listRhoPass_realisable M xfer roots conj keep positive d sort'
  have hu : ((fineRowsWord M d).tensor ((shoreKindCharts M).legString T)).Realisable
      (((shoreKindCharts M).legString T).tensor (fineRowsWord M d)) (stripPass M T) := by
    have hc := stringPass_realisable M xfer roots conj keep positive d 0 0 T
    have hJ := listPlaceIns_adjoint_realisable M xfer roots conj keep positive 0 0 ((shoreKindCharts M).legString T)
      (legString_wire (M := M) C positive T)
    have hB : ((shoreKindCharts M).legString T).Realisable ((shoreKindCharts M).legString T) (refBlock M T) :=
      refBlock_mem M xfer roots conj keep positive T
    have hΘ := hJ.comp hB
    have h := WordChart.Realisable.sandwich (fineWireL_wire xfer d) hΘ (hΘ.adjoint C conj keep) hc
    have e : stripPass M T = (stripTheta M T ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
        stringPass M 1 0 T * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ (stripTheta M T)ᴴ) := by
      rw [stripPass, thetaPass, inv_one, one_smul]
    rw [e]
    exact h
  have hc := WordChart.Realisable.successive hρ hu (listChart_wire (M := M) xfer positive sort')
    (legString_wire (M := M) C positive T)
  have hR := kindList_returning_realisable M xfer roots conj keep sort' positive hpc T
  unfold KindCharts.Realisable at hR
  have hs := WordChart.Realisable.sandwich (fineWireL_wire xfer d) hR (hR.adjoint C conj keep) hc
  have e : rowsPass M sort' pc T = (returning (shoreKindCharts M) sort' pc T ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
      rowListPass M sort' T * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ (returning (shoreKindCharts M) sort' pc T)ᴴ) := by
    rw [rowsPass, thetaPass, inv_one, one_smul]
  rw [e]
  exact hs.adjoint C conj keep


omit xfer roots conj keep positive d hfin in
theorem stringSeedAt_ne {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (T : List Bool) :
    stringSeedAt M sort pc T ≠ 0 := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (strSeed_ne M T)
  obtain ⟨l, r, hl, hr, a, b, ha, hb, rfl⟩ := hpc
  have fa := shore_flipsL M hl ha
  have fb := shore_flipsR M hr hb
  have hlr : l ≠ r := fun h => by rw [h, hr] at hl; exact Bool.noConfusion hl
  let z0 : (shoreFamily M).Tup sort := fun i =>
    Bool.rec (motive := fun s => (shoreFamily M).X s) S.charts.left.referenceClass S.charts.right.referenceClass (sort i)
  let z : (shoreFamily M).Tup sort := Function.update (Function.update z0 l a) r b
  have zl : z l = a := by
    simp only [z]
    rw [Function.update_of_ne hlr, Function.update_self]
  have zr : z r = b := by simp only [z, Function.update_self]
  have hz : place (outerCodeFamily _ _ M.hL M.hR) sort l r a b z = 1 := by
    have e := listLeft_rowSum (F := outerCodeFamily _ _ M.hL M.hR) sort (place (outerCodeFamily _ _ M.hL M.hR) sort l r a b) z
    rw [← e, listLeft_place sort fa fb, Finset.sum_eq_single z]
    · simp [placeInd, zl, zr]
    · intro w _ hw; exact Matrix.diagonal_apply_ne _ (Ne.symm hw)
    · simp
  intro h0
  have h1 := congrFun h0 (z, t)
  simp only [stringSeedAt, Pi.zero_apply] at h1
  rw [hz, one_mul] at h1
  exact ht h1

/-- **For `V Vᵛ` the passage of the fine classes of rows through the string returning to the place is the passage
`c_Z` of the host**, read through the chart of the host cut by the place, the lists being passed by `ρ`. -/
theorem rowsPass_host {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    rowsPass M sort pc [true, false] * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ hostCutChartAt M sort pc) =
      (hostCutChartAt M sort pc ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * mixedListPass M sort (hostZPass M) := by
  have ht := rhoPass_place_transparent M sort hpc
  have hLρ : CommutesPass (listRhoPass (shoreFamily M) sort M.DL) (listRhoPass (shoreFamily M) sort M.DL)
      (listLeft (shoreFamily M) sort pc) := by
    rw [listLeft_eq_frameMul]
    exact (commutesPass_vecInsL ht).passComp (rhoPass_mul _ _ _)
  have hG : CommutesPass (hostZPass M) (stripPass M [true, false]) (hostChartStr M) := stripPass_host M hfin
  have hH : CommutesPass (mixedListPass M sort (hostZPass M)) (rowListPass M sort [true, false])
      (hostStrChartAt M sort pc) := hLρ.passKron hG
  have hR := rowListPass_returning M xfer roots conj keep positive d hfin sort hpc [true, false]
  unfold CommutesPass at hH hR
  have hh := returning_herm M hpc [true, false]
  have hi := returning_idem' M hpc [true, false]
  set R := returning (shoreKindCharts M) sort pc [true, false]
  have e : rowsPass M sort pc [true, false] = (R ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
      rowListPass M sort [true, false] * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R) := by
    rw [rowsPass, thetaPass, inv_one, one_smul, hh]
  unfold hostCutChartAt
  rw [e, ← oneKron_mul_oneKron, ← kronOne_mul_kronOne]
  calc (R ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * rowListPass M sort [true, false] *
        ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R) *
        (((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R) *
          ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ hostStrChartAt M sort pc))
      = (R ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
          (rowListPass M sort [true, false] * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R)) *
          ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ hostStrChartAt M sort pc) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R)
          ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ R), oneKron_mul_oneKron, hi]
    _ = (R ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * (R ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
          (rowListPass M sort [true, false] * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ hostStrChartAt M sort pc)) := by
        rw [hR]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [kronOne_mul_kronOne, hi, hH, ← Matrix.mul_assoc]


omit xfer roots conj keep positive d hfin in
/-- **The unit of the host is the image of `p_c ⊗ 𝟙` under the cut chart**, up to the scale of the chart unit. -/
theorem hostCutChartAt_unit {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    hostCutChartAt M sort pc *ᵥ Evaluation.Frames.tensorVec pc (fun _ : pair.rightSupport × Fin q => (1 : ℂ)) =
      chartUnitScale (Fin q) pair.rightSupport • hostUnit M sort pc := by
  obtain ⟨A, -, -, -, e⟩ := returning_place_split M hpc [true, false]
  obtain ⟨-, -, hLp⟩ := listLeft_isPlace M hpc
  set Ω : strType q [true, false] → ℂ := fun t => if t.1 = t.2.1 then 1 else 0
  have hG : hostChartStr M *ᵥ (fun _ : pair.rightSupport × Fin q => (1 : ℂ)) = chartUnitScale (Fin q) pair.rightSupport • Ω := by
    have h := outerChartL_mul_onesCol S.charts.right M.hadamard
    funext ⟨y1, y2, u⟩
    have hy := congrFun (congrFun h (y1, y2)) ()
    rw [Matrix.mul_apply] at hy
    simp only [Fine.onesCol, Matrix.of_apply, mul_one, Matrix.smul_apply, Matrix.mul_apply, coordinateCopy,
      Carrier.onesRow, Matrix.conjTranspose_apply, star_one, Prod.mk.injEq, smul_eq_mul] at hy
    show ∑ x, hostZChart S.charts (y1, y2) x * 1 = chartUnitScale (Fin q) pair.rightSupport * (if y1 = y2 then 1 else 0)
    simp only [mul_one]
    rw [hy]
    by_cases hyy : y1 = y2
    · subst hyy; simp
    · simp [hyy, Ne.symm hyy]
  have h1 : listLeft (shoreFamily M) sort pc *ᵥ (fun _ => 1) = pc := by
    funext z
    simp only [Matrix.mulVec, dotProduct, mul_one]
    exact listLeft_rowSum sort pc z
  have hcup : (fun a : (shoreFamily M).Tup sort × strType q (padded []) =>
      if (paddedEquiv [] a.2).1 = (paddedEquiv [] a.2).2.2 then (1 : ℂ) else 0) =
      Evaluation.Frames.tensorVec (fun _ => 1) Ω := by
    funext ⟨z, t1, t2, u⟩
    simp only [Evaluation.Frames.tensorVec, one_mul, Ω]
    rfl
  unfold hostCutChartAt hostUnit
  rw [hcup]
  show (returning (shoreKindCharts M) sort pc [true, false] * hostStrChartAt M sort pc) *ᵥ _ =
    _ • (returning (shoreKindCharts M) sort pc [true, false] *ᵥ _)
  rw [← Matrix.mulVec_mulVec]
  change returning (shoreKindCharts M) sort pc [true, false] *ᵥ
    ((listLeft (shoreFamily M) sort pc ⊗ₖ hostChartStr M) *ᵥ _) = _
  rw [kronecker_mulVec_tensorVec', hG, e, kronecker_mulVec_tensorVec', kronecker_mulVec_tensorVec']
  simp only [hLp, h1, Matrix.mulVec_smul]
  funext p
  simp [Evaluation.Frames.tensorVec, mul_left_comm]


/-- **The unit of the host is transparent for the passage of the fine classes of rows** through the host cut by
the place (7d). -/
theorem rowsPass_hostUnit {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    Transparent (rowsPass M sort pc [true, false] *
        ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc [true, false]))
      (hostUnit M sort pc) := by
  have hs := M.shoreScale_ne
  have hu := hostCutChartAt_unit M sort hpc
  have hU : hostUnit M sort pc = (chartUnitScale (Fin q) pair.rightSupport)⁻¹ •
      (hostCutChartAt M sort pc *ᵥ Evaluation.Frames.tensorVec pc (fun _ : pair.rightSupport × Fin q => (1 : ℂ))) := by
    rw [hu, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hRu : returning (shoreKindCharts M) sort pc [true, false] *ᵥ hostUnit M sort pc = hostUnit M sort pc := by
    change returning (shoreKindCharts M) sort pc [true, false] *ᵥ (returning (shoreKindCharts M) sort pc [true, false] *ᵥ _) = _
    rw [Matrix.mulVec_mulVec, returning_idem' M hpc]
    rfl
  have hv : Transparent (mixedListPass M sort (hostZPass M))
      (Evaluation.Frames.tensorVec pc (fun _ : pair.rightSupport × Fin q => (1 : ℂ))) :=
    Transparent.successive (rhoPass_place_transparent M sort hpc) (hostPass_unit M)
  have hb := (commutesPass_iff_block _ _ _).1 (rowsPass_host M xfer roots conj keep positive d hfin sort hpc)
  intro a b
  rw [passageBlock_mul_cut, ← Matrix.mulVec_mulVec, hRu]
  conv_lhs => rw [hU]
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hb a b, ← Matrix.mulVec_mulVec, hv a b]
  split_ifs
  · rw [← hU]
  · simp

end Corner

end Rows

end SymPlGH.Paper.Section15Steps
