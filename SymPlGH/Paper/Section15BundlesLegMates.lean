module

public import SymPlGH.Paper.Section15StepsBundlesStringPassAppend
public import SymPlGH.Paper.Section15StepsLiftsCupMaps
public import SymPlGH.Paper.Section15StepsBundlesStrings

/-!
# Section 15.11, Lemma 15.67: the bundle passes the dual leg by the mate

For a lift `X^♮` at the place of `𝒪 = 𝒞_L ⊗ 𝒞_R`, with the bundle `X̲`:

* `bundlePass_vec`: if the lift passes `η ↦ η ⊗ v` unchanged, for a vector `v` of a string `T` that every block of the
  coarse passages through `T` fixes, then the bundle passes `v` unchanged, `R̲_{X,T} (x ⊗ v) = v ⊗ x`;
* `mate_of_cupPass`: a unitary `A` and a passage `B` such that the passage made of `B` and then `A` carries the cup across
  are mates, `B (y₂, h') (h, y) = conj A (y₂, h) (h', y)`;
* `bundlePass_dual_mate`: with (L1) and the cup of `Vᵛ V` passed unchanged, the passage of the bundle through `Vᵛ` is
  the mate of its passage through `V` (Lemma 15.57, by Lemma 15.45).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Mate

variable {Y L : Type} [Fintype Y] [DecidableEq Y] [Fintype L] [DecidableEq L]

/-- **A passage carrying the cup across after a unitary is its mate**: if `A` is unitary and
`∑_{x, l₁} B (x₁, l₁) (l, x) A (x₂, l') (l₁, x) = [x₁ = x₂] [l = l']`, then
`B (y₂, h') (h, y) = conj A (y₂, h) (h', y)`. -/
theorem mate_of_cupPass (A B : Matrix (Y × L) (L × Y) ℂ) (hA : Aᴴ * A = 1)
    (hE : ∀ x₁ l x₂ l', ∑ x, ∑ l₁, B (x₁, l₁) (l, x) * A (x₂, l') (l₁, x) =
      if x₁ = x₂ ∧ l = l' then 1 else 0) (y₂ : Y) (h' h : L) (y : Y) :
    B (y₂, h') (h, y) = starRingEnd ℂ (A (y₂, h) (h', y)) := by
  have hA' : ∀ m z l₁ x, ∑ p : Y × L, starRingEnd ℂ (A p (m, z)) * A p (l₁, x) =
      if m = l₁ ∧ z = x then 1 else 0 := by
    intro m z l₁ x
    have e := congrFun (congrFun hA (m, z)) (l₁, x)
    rw [Matrix.mul_apply, Matrix.one_apply] at e
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, Prod.mk.injEq] at e
    exact e
  have e2 : ∀ x l₁, ∑ p : Y × L, B (y₂, l₁) (h, x) * A p (l₁, x) * starRingEnd ℂ (A p (h', y)) =
      B (y₂, l₁) (h, x) * (if h' = l₁ ∧ y = x then 1 else 0) := by
    intro x l₁
    rw [← hA' h' y l₁ x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  have rhs : ∑ p : Y × L, (if y₂ = p.1 ∧ h = p.2 then (1 : ℂ) else 0) * starRingEnd ℂ (A p (h', y)) =
      starRingEnd ℂ (A (y₂, h) (h', y)) := by
    rw [Finset.sum_eq_single (y₂, h) (fun p _ hp => by
        rw [if_neg (fun e => hp (Prod.ext e.1.symm e.2.symm)), zero_mul]) (by simp), if_pos ⟨rfl, rfl⟩, one_mul]
  calc B (y₂, h') (h, y) = ∑ x, ∑ l₁, B (y₂, l₁) (h, x) * (if h' = l₁ ∧ y = x then 1 else 0) := by
        rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun c _ => by
            rw [if_neg (fun e => hb e.2.symm), mul_zero]) (by simp),
          Finset.sum_eq_single h' (fun c _ hc => by rw [if_neg (fun e => hc e.1.symm), mul_zero]) (by simp),
          if_pos ⟨rfl, rfl⟩, mul_one]
    _ = ∑ x, ∑ l₁, ∑ p : Y × L, B (y₂, l₁) (h, x) * A p (l₁, x) * starRingEnd ℂ (A p (h', y)) := by
        simp only [e2]
    _ = ∑ x, ∑ p : Y × L, ∑ l₁, B (y₂, l₁) (h, x) * A p (l₁, x) * starRingEnd ℂ (A p (h', y)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ p : Y × L, ∑ x, ∑ l₁, B (y₂, l₁) (h, x) * A p (l₁, x) * starRingEnd ℂ (A p (h', y)) :=
        Finset.sum_comm
    _ = ∑ p : Y × L, (∑ x, ∑ l₁, B (y₂, l₁) (h, x) * A (p.1, p.2) (l₁, x)) * starRingEnd ℂ (A p (h', y)) := by
        simp only [Finset.sum_mul]
    _ = ∑ p : Y × L, (if y₂ = p.1 ∧ h = p.2 then (1 : ℂ) else 0) * starRingEnd ℂ (A p (h', y)) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hE y₂ h p.1 p.2]
    _ = _ := rhs

end Mate

section Vec

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

variable {Yt L : Type} [Fintype Yt] [DecidableEq Yt] [Fintype L] [DecidableEq L]

/-- `x ↦ x ⊗ v`, from `X̲` to `X̲ ⊗ T`. -/
def vecIn (v : Yt → ℂ) : Matrix (L × Yt) L ℂ :=
  Matrix.of fun p x => if p.1 = x then v p.2 else 0

/-- `x ↦ v ⊗ x`, from `X̲` to `T ⊗ X̲`. -/
def vecOut (v : Yt → ℂ) : Matrix (Yt × L) L ℂ :=
  Matrix.of fun p x => if p.2 = x then v p.1 else 0

/-- The insertion of `η ⊗ v` beside `x`, read at `x ⊗ 1`: the sum of the insertions at the points, after `x ↦ x ⊗ v`. -/
theorem insertVec_ones (v : Yt → ℂ) :
    ((1 : Matrix L L ℂ) ⊗ₖ insertVec (shoreFamily M) bundleSort v) *
        (Matrix.of fun (p : L × G) (x : L) => if p.1 = x then (1 : ℂ) else 0) =
      (∑ h : G, (1 : Matrix L L ℂ) ⊗ₖ insH Yt h) * vecIn v := by
  ext ⟨x', h0, t'⟩ y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, insertVec,
    Matrix.of_apply, Matrix.sum_apply, insH, vecIn]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  by_cases hx : x' = y
  · subst hx
    simp only [if_true]
    rw [Finset.sum_eq_single t' (fun b _ hb => by
        rw [Finset.sum_eq_zero (fun c _ => by rw [if_neg (fun e => hb e.2.symm)]), zero_mul]) (by simp)]
    rw [Finset.sum_eq_single h0 (fun c _ hc => by rw [if_neg (fun e => hc e.1.symm)]) (by simp), if_pos ⟨rfl, rfl⟩,
      one_mul]
  · simp [hx]

/-- The free module `X̲ ⊗ T` read back at the sum of the insertions at the points is the identity. -/
theorem freeR_adj_ones {r : (G → ℂ) → Matrix L L ℂ} (hr : IsRightActionOf bundleSort r)
    (rh : ∀ g, (r (bpt g))ᴴ = r (bpt g)) :
    (freeR Yt r)ᴴ * (∑ h : G, (1 : Matrix L L ℂ) ⊗ₖ insH Yt h) = 1 := by
  rw [freeR, sum_kron_adj_mul_sum_kron]
  rw [show (∑ i : G, ∑ j : G, ((r (bpt i))ᴴ * (1 : Matrix L L ℂ)) ⊗ₖ ((insH Yt i)ᴴ * insH Yt j)) =
      ∑ i : G, r (bpt i) ⊗ₖ (1 : Matrix Yt Yt ℂ) from Finset.sum_congr rfl fun i _ => by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [insH_gram, if_neg (Ne.symm hj), kronecker_zero])
      (by simp), rh, Matrix.mul_one, insH_gram, if_pos rfl]]
  rw [sum_kron_const, rightAct_sum hr, one_kronecker_one]

/-- A map `X` fixing `v` beside `l` acts on `x ↦ v ⊗ x` as `1 ⊗ l`. -/
theorem kron_vecOut {X : Matrix Yt Yt ℂ} {v : Yt → ℂ} (hX : X *ᵥ v = v) (l : Matrix L L ℂ) :
    (X ⊗ₖ l) * vecOut v = ((1 : Matrix Yt Yt ℂ) ⊗ₖ l) * vecOut v := by
  ext ⟨t, y⟩ x
  have e := congrFun hX t
  simp only [Matrix.mulVec, dotProduct] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, vecOut, Matrix.of_apply,
    Matrix.one_apply, mul_ite, mul_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [← e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t' _ => by ring

include M in
/-- The right side of a vector passed unchanged, `(η ⊗ v ⊗ 1) (∑_g r(e_g) ⊗ l(e_g))`, read at `1 ⊗ x`: the sum of the
insertions at the points beside `l(e_h)`, after `x ↦ v ⊗ x`. -/
theorem insertVec_balance (hM : MixedLiteral (shoreFamily M)) (v : Yt → ℂ) (l : (G → ℂ) → Matrix L L ℂ) :
    (insertVec (shoreFamily M) bundleSort v ⊗ₖ (1 : Matrix L L ℂ)) *
        balanceWith bundleSort (listRight (shoreFamily M) bundleSort) l *
        (Matrix.of fun (p : G × L) (x : L) => if p.2 = x then (1 : ℂ) else 0) =
      (∑ h : G, insH Yt h ⊗ₖ l (bpt h)) * vecOut v := by
  rw [balanceWith_bundle hM]
  simp only [listRight_bundle hM]
  ext ⟨⟨h0, t⟩, y⟩ x
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, insertVec,
    Matrix.of_apply, Matrix.sum_apply, insH, vecOut, Matrix.diagonal_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_eq_single h0 (fun g _ hg => by simp [Ne.symm hg]) (by simp)]
  rw [Finset.sum_eq_single t (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  rw [Finset.sum_eq_single h0 (fun g _ hg => by simp [Ne.symm hg]) (by simp)]
  simp [Finset.sum_mul, Finset.mul_sum, mul_comm, mul_left_comm]

/-- **The coarse passage through a string, read at a point on both sides, is the cable block there.** -/
theorem insHR_framePassage_insH (Pc : (shoreFamily M).Carrier Yt) (g : G) :
    (insHR Yt g)ᴴ * (shoreFamily M).framePassage Pc bundleSort * insH Yt g =
      cableBlocks (fun k => Pc.pass (bundleSort k)) g g := by
  ext y y'
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, insHR, insH, Matrix.conjTranspose_apply, Matrix.of_apply]
  simp only [star_ite, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single g (fun b _ hb => Finset.sum_eq_zero fun c _ => by rw [if_neg (fun e => hb e.1)])
    (by simp)]
  rw [Finset.sum_eq_single y' (fun c _ hc => by rw [if_neg (fun e => hc e.2)]) (by simp), if_pos ⟨rfl, rfl⟩]
  rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun c _ => by rw [if_neg (fun e => hb e.1)])
    (by simp)]
  rw [Finset.sum_eq_single g (fun c _ hc => by rw [if_neg (fun e => hc e.2)]) (by simp), if_pos ⟨rfl, rfl⟩]
  rfl



section Pass

variable (hM : MixedLiteral (shoreFamily M)) {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ} {Xo : Type}
  [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

include hM in
/-- **The bundle passes a vector of a string unchanged** (Lemma 15.57, with Lemma 15.45): if every block of the coarse
passages through `T` fixes `v` and the lift passes `η ↦ η ⊗ v` unchanged, then `R̲_{X,T} (x ⊗ v) = v ⊗ x`. -/
theorem bundlePass_vec (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (T : List Bool)
    (v : strType q T → ℂ)
    (hv : ∀ (r : Bool) (a b : (shoreFamily M).X r),
      passageBlock (((shoreKindCharts M).strCarrier T).pass r) a b *ᵥ v = if a = b then v else 0)
    (h : LiftPassesUnchanged Y T (insertVec (shoreFamily M) bundleSort v)) :
    bundlePass Y T * vecIn (L := Y.Λ.L) v = vecOut v := by
  have rh := bimod_r_single_herm hM Y.Λ.bim
  have lh := bimod_l_single_herm hM Y.Λ.bim
  have hr := Y.Λ.bim.isRightActionOf
  have hl := Y.Λ.bim.isLeftActionOf
  set fR := freeR (strType q T) Y.Λ.bim.r with hfR
  set fL := freeL ((shoreKindCharts M).strCarrier T) Y.Λ.bim.l with hfL
  set On : Matrix (Y.Λ.L × (G × strType q T)) (Y.Λ.L × strType q T) ℂ :=
    ∑ h : G, (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ insH (strType q T) h with hOn
  have g1 : fR * fRᴴ = (Y.R T)ᴴ * Y.R T := bundle_freeR_range hM Y T
  have iR : fRᴴ * fR = 1 := bundle_freeR_iso hM Y T
  have iL : fLᴴ * fL = 1 := bundle_freeL_iso hM Y T
  have hRR : Y.R T * (fR * fRᴴ) = Y.R T := by
    rw [g1]
    refine eq_of_gram_idem _ ?_
    rw [← g1, Matrix.mul_assoc, ← Matrix.mul_assoc fRᴴ, iR, Matrix.one_mul]
  have hOnR : fRᴴ * On = 1 := freeR_adj_ones hr rh
  have hlhs : Y.R T * fR * vecIn (L := Y.Λ.L) v =
      Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ insertVec (shoreFamily M) bundleSort v) *
        (Matrix.of fun (p : Y.Λ.L × G) (x : Y.Λ.L) => if p.1 = x then (1 : ℂ) else 0) := by
    have e : Y.R T * fR = Y.R T * On := by
      calc Y.R T * fR = Y.R T * (fR * (fRᴴ * On)) := by rw [hOnR, Matrix.mul_one]
        _ = Y.R T * (fR * fRᴴ) * On := by simp only [Matrix.mul_assoc]
        _ = Y.R T * On := by rw [hRR]
    rw [e, Matrix.mul_assoc, ← insertVec_ones, Matrix.mul_assoc]
  have hstep : fL * (bundlePass Y T * vecIn (L := Y.Λ.L) v) =
      (∑ h : G, insH (strType q T) h ⊗ₖ Y.Λ.bim.l (bpt h)) * vecOut v := by
    rw [← Matrix.mul_assoc, ← liftR_freeR hM Y T, hlhs, h, insertVec_balance hM]
  have hX : ∀ g : G, ((insHR (strType q T) g)ᴴ * (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T)
      bundleSort * insH (strType q T) g) *ᵥ v = v := by
    intro g
    rw [insHR_framePassage_insH, cableBlocks_mulVec_of_blocks _ v hv bundleSort g g, if_pos rfl]
  calc bundlePass Y T * vecIn (L := Y.Λ.L) v = fLᴴ * (fL * (bundlePass Y T * vecIn (L := Y.Λ.L) v)) := by
        rw [← Matrix.mul_assoc, iL, Matrix.one_mul]
    _ = fLᴴ * (∑ h : G, insH (strType q T) h ⊗ₖ Y.Λ.bim.l (bpt h)) * vecOut v := by
        rw [hstep, Matrix.mul_assoc]
    _ = (∑ g : G, ((insHR (strType q T) g)ᴴ * (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T)
          bundleSort * insH (strType q T) g) ⊗ₖ Y.Λ.bim.l (bpt g)) * vecOut v := by
        rw [hfL, freeL, sum_kron_adj_mul_sum_kron]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i (fun j _ hj => by
            rw [lh, leftAct_single_mul hM hl, if_neg (Ne.symm hj), kronecker_zero]) (by simp),
          lh, leftAct_single_mul hM hl, if_pos rfl, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = (∑ g : G, (1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ Y.Λ.bim.l (bpt g)) * vecOut v := by
        rw [Matrix.sum_mul, Matrix.sum_mul]
        exact Finset.sum_congr rfl fun g _ => kron_vecOut (hX g) _
    _ = vecOut v := by
        rw [const_kron_sum, leftAct_sum hl, one_kronecker_one, Matrix.one_mul]

/-- The entries of `(1 ⊗ R̲_{X,T'}) (R̲_{X,T} ⊗ 1)`: the bundle passes `T`, then `T'`. -/
theorem bundleAppendPass_apply (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (T T' : List Bool)
    (r : strType q (T ++ T')) (l' l : Y.Λ.L) (u : strType q (T ++ T')) :
    bundleAppendPass Y T T' (r, l') (l, u) =
      ∑ l₁, bundlePass Y T ((strAppendEquiv T T' r).1, l₁) (l, (strAppendEquiv T T' u).1) *
        bundlePass Y T' ((strAppendEquiv T T' r).2, l') (l₁, (strAppendEquiv T T' u).2) := by
  simp only [bundleAppendPass, Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, id, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

include hM in
/-- **The bundle passes the dual leg by the mate** (Lemma 15.57, with Lemma 15.45): with (L1) and the cup of `Vᵛ V`
passed unchanged by the lift, `R̲_{X,Vᵛ} (y₂, h') (h, y) = conj R̲_{X,V} (y₂, h) (h', y)`. -/
theorem bundlePass_dual_mate (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (hL1 : rule_L1 Y)
    (hcup : LiftPassesUnchanged Y [false, true] (cupMap (shoreFamily M) bundleSort)) (y₂ : strType q [false])
    (h' h : Y.Λ.L) (y : strType q [false]) :
    bundlePass Y [false] (y₂, h') (h, y) = starRingEnd ℂ (bundlePass Y [true] (y₂, h) (h', y)) := by
  have hvec := bundlePass_vec hM Y [false, true] (legCupVec [false, true] rfl) (legCup_block M) hcup
  rw [show bundlePass Y [false, true] = bundleAppendPass Y [false] [true] from
    bundlePass_append hM Y hL1 [false] [true]] at hvec
  refine mate_of_cupPass (Y := strType q [true]) (bundlePass Y [true]) (bundlePass Y [false])
    (bundlePass_unitary hM Y [true]).1 ?_ y₂ h' h y
  rintro ⟨x₁, u₁⟩ l ⟨x₂, u₂⟩ l'
  have e := congrFun (congrFun hvec ((show strType q [false, true] from (x₁, (x₂, u₂))), l')) l
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  simp only [vecIn, vecOut, Matrix.of_apply, mul_ite, mul_zero] at e
  rw [Finset.sum_eq_single l (fun b _ hb => Finset.sum_eq_zero fun c _ => by rw [if_neg hb]) (by simp)] at e
  simp only [if_true] at e
  have e2 : ∀ t : strType q [false, true], bundleAppendPass Y [false] [true] ((x₁, x₂, u₂), l') (l, t) =
      ∑ l₁, bundlePass Y [false] ((x₁, u₁), l₁) (l, (show strType q [false] from (t.1, u₁))) *
        bundlePass Y [true] ((x₂, u₂), l') (l₁, t.2) := fun t => bundleAppendPass_apply Y [false] [true] _ l' l t
  simp only [e2] at e
  have hc : ∀ t : strType q [false, true], legCupVec [false, true] rfl t = if t.1 = t.2.1 then 1 else 0 :=
    fun t => rfl
  simp only [hc] at e
  have e' : ∑ x : Fin q × strType q [true], (∑ x_1, bundlePass Y [false] ((x₁, u₁), x_1) (l, (x.1, u₁)) *
      bundlePass Y [true] ((x₂, u₂), l') (x_1, x.2)) * (if x.1 = x.2.1 then (1 : ℂ) else 0) =
      if l' = l then if x₁ = x₂ then 1 else 0 else 0 := e
  rw [Fintype.sum_prod_type, Finset.sum_comm] at e'
  have hu : ∀ (a : strType q []) (b : strType q []), a = b := fun a b => Subsingleton.elim (α := Unit) a b
  have e3 : ∀ x : strType q [true], (∑ a : Fin q, (∑ x_1, bundlePass Y [false] ((x₁, u₁), x_1) (l, (a, u₁)) *
      bundlePass Y [true] ((x₂, u₂), l') (x_1, x)) * (if a = x.1 then (1 : ℂ) else 0)) =
      ∑ l₁, bundlePass Y [false] ((x₁, u₁), l₁) (l, x) * bundlePass Y [true] ((x₂, u₂), l') (l₁, x) := by
    rintro ⟨a, ua⟩
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [if_neg hb, mul_zero]) (by simp), if_pos rfl, mul_one,
      hu u₁ ua]
  simp only [e3] at e'
  rw [e']
  rcases u₁ with ⟨⟩
  rcases u₂ with ⟨⟩
  by_cases hx : x₁ = x₂
  · subst hx
    by_cases hl : l = l' <;> simp [hl, eq_comm]
  · split_ifs <;> (try rfl) <;> (exfalso; rename_i hh; first | exact hx (congrArg Prod.fst hh.1) | exact hx hh)

end Pass

end Vec

end SymPlGH.Paper.Section15Steps
