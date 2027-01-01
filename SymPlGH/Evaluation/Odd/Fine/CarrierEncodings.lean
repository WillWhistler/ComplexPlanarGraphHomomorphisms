module

public import SymPlGH.Evaluation.Odd.Fine.LetterPresentation
public import SymPlGH.Evaluation.Odd.Fine.TwistCarrier
public import SymPlGH.Evaluation.Odd.Fine.FrameSlotConj
public import SymPlGH.Decision.Spaces.Pair.LineSupports

@[expose] public section

attribute [local simp] Function.swap

/-!
# The encodings of the literal coordinates of an opened carrier (Section 44)

Section 44 (with `j(p) = η ⊗ p`, the unit passage gives `j(p) ⋆ j(q) = j(p ⊗ q)`, and the passage
`L_g F(Y) → F(Y) L_g` sends `η ⋆ j(e_i)` to `j(e_i) ⋆ η`), Lemma 13.27, and
Section 44 (the dual of `V_{s,u}` is `V_{s,-u}`, with coordinate cup obtained by splitting the unit).

For bimodules over the reference:

* `BimCat.unitVec_rinner`: the unit of the reference reads its right action by the trace, `⟨η, η · x⟩ = τ(x)`;
* `BimCat.eq_of_presentation`, `BimCat.bc_mulVec_presentL`, `BimCat.bc_mulVec_presentR`: **a free presentation of a
  balanced product splits its balanced vectors**: when `(U ⊗ 1)ᴴ Π` is a coisometry onto the balancing `Π` of
  `M ⊗ N`, every balanced vector `x` is `∑_y u_y ⋆ (u_yᴴ ⊗ 1) x`, `u_y` the columns of `U`, and the mirror;
* `BimCat.dualCoev_unitVec_present`, `BimCat.adjDualEv_unitVec_present`: **the cups of the genuine dual at the unit
  are `∑_y u_y ⋆ ū_y` and `∑_y ū_y ⋆ u_y`** on a free presentation of `M` on the left, respectively on the right.

At a passing component of a slot resolution, for a carrier `P` on `Y`:

* `carrierEnc`: **the encoding `j(e_y) = (Vᴴ η) ⊗ e_y` of a literal coordinate**, the column `y` of the unit
  vectors `unitTensor` of the opening;
* `carrierEnc_rorth`, `carrierEnc_lorth`: the encodings are orthonormal for the right and for the left actions of
  the corner, read by its trace (`unitTensor_right`, `unitTensor_left`): `⟨j(e_j), j(e_i) · b⟩ = [i = j] τ(b)`;
* `carrierEnc_twist`: **the encodings are fixed by the slot action** `(Vᴴ α_g V) ⊗ 1` at a full corner, the slot
  action fixing the unit (`slotAct_unit`);
* `carrierEnc_dual_rorth`, `carrierEnc_dual_twist`: the conjugate encodings `j(e_y)ᵛ` of the genuine dual are
  orthonormal for its right action and fixed by the dual slot action;
* `carrierEnc_coev`, `carrierEnc_adjEv`: **the cups of an opened carrier and of its genuine dual at the unit are
  `∑_y j(e_y) ⋆ j(e_y)ᵛ` and `∑_y j(e_y)ᵛ ⋆ j(e_y)`** (the free presentations `presentMap_balancing`,
  `presentMapR_balancing`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory Matrix MulOpposite
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The unit of the reference reads its right action by the trace**: `⟨η, η · x⟩ = τ(x)`. -/
theorem unitVec_rinner (x : K) :
    star (unitVec F) ⬝ᵥ ((unitObj F).bim.right (op x) *ᵥ unitVec F) = F.τ x := by
  change star (unitVec F) ⬝ᵥ (F.rightMat (op x) *ᵥ unitVec F) = F.τ x
  rw [unitVec_eq_refCoord, rightMat_refCoord, one_mul]
  have hr : ∀ j, star (F.τ (F.b j * 1)) = F.τ (F.b j * 1) := fun j => by
    rw [mul_one, ← F.trace_star, F.sa]
  simp only [dotProduct, refCoord, Pi.star_apply, hr]
  have e := F.expand 1
  calc ∑ j, F.τ (F.b j * 1) * F.τ (F.b j * x) = F.τ (∑ j, F.τ (F.b j * 1) • (F.b j * x)) := by
        rw [map_sum]
        simp only [map_smul, smul_eq_mul]
    _ = F.τ ((∑ j, F.τ (F.b j * 1) • F.b j) * x) := by
        rw [Finset.sum_mul]
        simp only [smul_mul_assoc]
    _ = F.τ x := by rw [e, one_mul]

/-- **A coisometric presentation of a balanced range reproduces its vectors**: if `B = E Eᴴ` with `Eᴴ E = 1` and
`(Wᴴ B)ᴴ (Wᴴ B) = B`, then `Eᴴ x = Eᴴ (W Wᴴ x)` for every `x` with `B x = x`. -/
theorem eq_of_presentation {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    {B : Matrix α α ℂ} {W : Matrix α β ℂ} {E : Matrix α γ ℂ} (hE : E * Eᴴ = B) (hE' : Eᴴ * E = 1)
    (hW : (Wᴴ * B)ᴴ * (Wᴴ * B) = B) {x : α → ℂ} (hx : B *ᵥ x = x) :
    Eᴴ *ᵥ x = Eᴴ *ᵥ (W *ᵥ (Wᴴ *ᵥ x)) := by
  have hB : Bᴴ = B := by rw [← hE, conjTranspose_mul, conjTranspose_conjTranspose]
  have h1 : x = B *ᵥ (W *ᵥ (Wᴴ *ᵥ x)) := by
    calc x = ((Wᴴ * B)ᴴ * (Wᴴ * B)) *ᵥ x := by rw [hW, hx]
      _ = B *ᵥ (W *ᵥ (Wᴴ *ᵥ (B *ᵥ x))) := by
          rw [conjTranspose_mul, conjTranspose_conjTranspose, hB]
          simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = B *ᵥ (W *ᵥ (Wᴴ *ᵥ x)) := by rw [hx]
  have h2 : Eᴴ * B = Eᴴ := by rw [← hE, ← Matrix.mul_assoc, hE', Matrix.one_mul]
  calc Eᴴ *ᵥ x = Eᴴ *ᵥ (B *ᵥ (W *ᵥ (Wᴴ *ᵥ x))) := congrArg _ h1
    _ = (Eᴴ * B) *ᵥ (W *ᵥ (Wᴴ *ᵥ x)) := Matrix.mulVec_mulVec _ _ _
    _ = Eᴴ *ᵥ (W *ᵥ (Wᴴ *ᵥ x)) := by rw [h2]

/-- **A free presentation on the left splits the balanced vectors**: when `(U ⊗ 1)ᴴ Π` is a coisometry onto the
balancing `Π` of `M ⊗ N`, every balanced vector `x` is `∑_y u_y ⋆ w_y`, `u_y` the columns of `U` and
`w_y = (u_yᴴ ⊗ 1) x`. -/
theorem bc_mulVec_presentL {M N : BimCat F} {Y : Type} [Fintype Y] (U : Matrix M.bim.ι Y ℂ)
    (hU : ((U ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ))ᴴ * M.bim.balancing N.bim F.toSeparability)ᴴ *
      ((U ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ))ᴴ * M.bim.balancing N.bim F.toSeparability) =
        M.bim.balancing N.bim F.toSeparability)
    {x : M.bim.ι × N.bim.ι → ℂ} (hx : M.bim.balancing N.bim F.toSeparability *ᵥ x = x) :
    (bc M N).Eᴴ *ᵥ x =
      ∑ y, balancedVec (M := M) (N := N) (fun s => U s y) (fun t => ∑ s, star (U s y) * x (s, t)) := by
  rw [eq_of_presentation (bc M N).range (bc M N).iso hU hx]
  simp only [balancedVec, ← Matrix.mulVec_sum]
  congr 1
  have hin : (U ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ))ᴴ *ᵥ x = fun q => ∑ s, star (U s q.1) * x (s, q.2) := by
    funext q
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single q.2]
    · simp only [Matrix.one_apply_eq, mul_one]
    · intro t _ ht
      simp [Matrix.one_apply_ne ht]
    · simp
  rw [hin]
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single p.2]
  · simp only [Matrix.one_apply_eq, mul_one]
  · intro t _ ht
    simp [Matrix.one_apply_ne (Ne.symm ht)]
  · simp

/-- **A free presentation on the right splits the balanced vectors**: when `(1 ⊗ U)ᴴ Π` is a coisometry onto the
balancing `Π` of `M ⊗ N`, every balanced vector `x` is `∑_y w_y ⋆ u_y`, `u_y` the columns of `U` and
`w_y = (1 ⊗ u_yᴴ) x`. -/
theorem bc_mulVec_presentR {M N : BimCat F} {Y : Type} [Fintype Y] (U : Matrix N.bim.ι Y ℂ)
    (hU : (((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ U)ᴴ * M.bim.balancing N.bim F.toSeparability)ᴴ *
      (((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ U)ᴴ * M.bim.balancing N.bim F.toSeparability) =
        M.bim.balancing N.bim F.toSeparability)
    {x : M.bim.ι × N.bim.ι → ℂ} (hx : M.bim.balancing N.bim F.toSeparability *ᵥ x = x) :
    (bc M N).Eᴴ *ᵥ x =
      ∑ y, balancedVec (M := M) (N := N) (fun s => ∑ t, star (U t y) * x (s, t)) (fun t => U t y) := by
  rw [eq_of_presentation (bc M N).range (bc M N).iso hU hx]
  simp only [balancedVec, ← Matrix.mulVec_sum]
  congr 1
  have hin : ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ U)ᴴ *ᵥ x = fun q => ∑ t, star (U t q.2) * x (q.1, t) := by
    funext q
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply]
    rw [Finset.sum_eq_single q.1]
    · simp only [Matrix.one_apply_eq, one_mul]
    · intro s _ hs
      simp [Matrix.one_apply_ne hs]
    · simp
  rw [hin]
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single p.1]
  · simp only [Matrix.one_apply_eq, one_mul]
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  · intro s _ hs
    simp [Matrix.one_apply_ne (Ne.symm hs)]
  · simp

variable (M : BimCat F)

/-- The flat coevaluation of the genuine dual at the unit is the identity, `∑_s e_s ⊗ e_s`. -/
theorem dualCoevFlat_mulVec_unitVec :
    M.dualCoevFlat *ᵥ unitVec F = fun p => if p.1 = p.2 then 1 else 0 := by
  funext p
  have e := congrFun (congrFun (left_expand M 1) p.1) p.2
  rw [map_one, Matrix.one_apply] at e
  rw [e]
  simp only [Matrix.mulVec, dotProduct, dualCoevFlat, famCols_apply, unitVec, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, mul_one]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The adjoint of the flat evaluation of the genuine dual at the unit is the identity, `∑_s e_s ⊗ e_s`. -/
theorem dualEvFlat_adj_mulVec_unitVec :
    M.dualEvFlatᴴ *ᵥ unitVec F = fun p => if p.1 = p.2 then 1 else 0 := by
  funext p
  have e := congrFun (congrFun (right_expand M 1) p.2) p.1
  rw [op_one, map_one, Matrix.one_apply] at e
  have hs : ∀ i, star (M.bim.right (op (F.b i)) p.1 p.2) = M.bim.right (op (F.b i)) p.2 p.1 := by
    intro i
    have h := congrFun (congrFun (M.bim.right_star (F.b i)) p.2) p.1
    rw [F.sa, Matrix.conjTranspose_apply] at h
    exact h.symm
  rw [show (if p.1 = p.2 then (1 : ℂ) else 0) = if p.2 = p.1 then 1 else 0 from by
    by_cases h : p.1 = p.2 <;> simp [h, eq_comm], e]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, dualEvFlat, famRows_apply, hs, unitVec,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_one]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **The coevaluation of the genuine dual at the unit on a free presentation on the left** (Section 44, the coordinate
cup): `coev(η) = ∑_y u_y ⋆ ū_y`, `u_y` the columns of `U`. -/
theorem dualCoev_unitVec_present {Y : Type} [Fintype Y] (U : Matrix M.bim.ι Y ℂ)
    (hU : ((U ⊗ₖ (1 : Matrix (dualObj M).bim.ι (dualObj M).bim.ι ℂ))ᴴ *
        M.bim.balancing (dualObj M).bim F.toSeparability)ᴴ *
      ((U ⊗ₖ (1 : Matrix (dualObj M).bim.ι (dualObj M).bim.ι ℂ))ᴴ *
        M.bim.balancing (dualObj M).bim F.toSeparability) = M.bim.balancing (dualObj M).bim F.toSeparability) :
    mat (dualCoev M) *ᵥ unitVec F =
      ∑ y, balancedVec (M := M) (N := dualObj M) (fun s => U s y) (fun t => star (U t y)) := by
  let c : Matrix (M.bim.ι × (dualObj M).bim.ι) (Fin F.k) ℂ := M.dualCoevFlat
  have hbal : M.bim.balancing (dualObj M).bim F.toSeparability * c = c := M.dualCoevFlat_balanced
  have hx : M.bim.balancing (dualObj M).bim F.toSeparability *ᵥ (c *ᵥ unitVec F) = c *ᵥ unitVec F := by
    rw [Matrix.mulVec_mulVec, hbal]
  have hev : ∀ s t : M.bim.ι, (c *ᵥ unitVec F) ((s, t) : M.bim.ι × (dualObj M).bim.ι) =
      (1 : Matrix M.bim.ι M.bim.ι ℂ) s t := fun s t => by
    have h := congrFun (dualCoevFlat_mulVec_unitVec M) (s, t)
    rw [Matrix.one_apply]
    exact h
  have e0 : mat (dualCoev M) = (bc M (dualObj M)).Eᴴ * c := TwistIso.mat_dualCoev M
  have e1 : mat (dualCoev M) *ᵥ unitVec F = (bc M (dualObj M)).Eᴴ *ᵥ (c *ᵥ unitVec F) := by
    rw [Matrix.mulVec_mulVec]
    exact congrArg (fun A => A *ᵥ unitVec F) e0
  rw [e1, bc_mulVec_presentL U hU hx]
  refine Finset.sum_congr rfl fun y _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine funext fun (t : M.bim.ι) => ?_
  simp [hev, Matrix.one_apply]

/-- **The cup of the genuine dual at the unit on a free presentation on the right** (Section 44, the coordinate cup of
the dual): `ev^†(η) = ∑_y ū_y ⋆ u_y`, `u_y` the columns of `U`. -/
theorem adjDualEv_unitVec_present {Y : Type} [Fintype Y] (U : Matrix M.bim.ι Y ℂ)
    (hU : (((1 : Matrix (dualObj M).bim.ι (dualObj M).bim.ι ℂ) ⊗ₖ U)ᴴ *
        (dualObj M).bim.balancing M.bim F.toSeparability)ᴴ *
      (((1 : Matrix (dualObj M).bim.ι (dualObj M).bim.ι ℂ) ⊗ₖ U)ᴴ *
        (dualObj M).bim.balancing M.bim F.toSeparability) = (dualObj M).bim.balancing M.bim F.toSeparability) :
    mat (adj (dualEv M)) *ᵥ unitVec F =
      ∑ y, balancedVec (M := dualObj M) (N := M) (fun s => star (U s y)) (fun t => U t y) := by
  let c : Matrix ((dualObj M).bim.ι × M.bim.ι) (Fin F.k) ℂ := M.dualEvFlatᴴ
  have hbal : (dualObj M).bim.balancing M.bim F.toSeparability * c = c := by
    have h := congrArg Matrix.conjTranspose M.dualEvFlat_balanced
    rw [Matrix.conjTranspose_mul] at h
    rw [← (dualObj M).bim.balancing_conjTranspose M.bim F.toSeparability]
    exact h
  have hx : (dualObj M).bim.balancing M.bim F.toSeparability *ᵥ (c *ᵥ unitVec F) = c *ᵥ unitVec F := by
    rw [Matrix.mulVec_mulVec, hbal]
  have hev : ∀ s t : M.bim.ι, (c *ᵥ unitVec F) ((s, t) : (dualObj M).bim.ι × M.bim.ι) =
      (1 : Matrix M.bim.ι M.bim.ι ℂ) s t := fun s t => by
    have h := congrFun (dualEvFlat_adj_mulVec_unitVec M) (s, t)
    rw [Matrix.one_apply]
    exact h
  have e0 : mat (adj (dualEv M)) = (bc (dualObj M) M).Eᴴ * c := by
    rw [mat_adj, TwistIso.mat_dualEv]
    exact Matrix.conjTranspose_mul _ _
  have e1 : mat (adj (dualEv M)) *ᵥ unitVec F = (bc (dualObj M) M).Eᴴ *ᵥ (c *ᵥ unitVec F) := by
    rw [Matrix.mulVec_mulVec]
    exact congrArg (fun A => A *ᵥ unitVec F) e0
  rw [e1, bc_mulVec_presentR U hU hx]
  refine Finset.sum_congr rfl fun y _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine funext fun (s : M.bim.ι) => ?_
  simp [hev, Matrix.one_apply]

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (pP : CPass R V P)

/-- **The encoding `j(e_y) = (Vᴴ η) ⊗ e_y` of a literal coordinate of an opened carrier** Section 44, the column `y`
of the unit vectors of the opening. -/
def carrierEnc (y : Y) : (FO R hV hp P pP).bim.ι → ℂ := fun q => unitTensor R hV hp P pP q y

/-- **The encodings are orthonormal for the right action of the corner**, read by its trace: `⟨j(e_j), j(e_i) · b⟩ =
[i = j] τ(b)` (`unitTensor_right`, from the literal passage of the seed of the component). -/
theorem carrierEnc_rorth (i j : Y) (b : cornerAlg hV) :
    star (carrierEnc R hV hp P pP j) ⬝ᵥ ((FO R hV hp P pP).bim.right (op b) *ᵥ carrierEnc R hV hp P pP i) =
      if i = j then (cornerRefFrobenius hV).τ b else 0 := by
  have h := congrFun (congrFun (unitTensor_right R hV hp P pP b) j) i
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  rw [show (if i = j then (cornerRefFrobenius hV).τ b else 0) = if j = i then (cornerRefFrobenius hV).τ b else 0 from
    by by_cases hij : i = j <;> simp [hij, eq_comm], ← h]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, Pi.star_apply, carrierEnc,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q' _ => by ring

/-- **The encodings are orthonormal for the left action of the corner**, read by its trace (`unitTensor_left`). -/
theorem carrierEnc_lorth (i j : Y) (b : cornerAlg hV) :
    star (carrierEnc R hV hp P pP j) ⬝ᵥ ((FO R hV hp P pP).bim.left b *ᵥ carrierEnc R hV hp P pP i) =
      if i = j then (cornerRefFrobenius hV).τ b else 0 := by
  have h := congrFun (congrFun (unitTensor_left R hV hp P pP b) j) i
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  rw [show (if i = j then (cornerRefFrobenius hV).τ b else 0) = if j = i then (cornerRefFrobenius hV).τ b else 0 from
    by by_cases hij : i = j <;> simp [hij, eq_comm], ← h]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, Pi.star_apply, carrierEnc,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q' _ => by ring

/-- **The encodings are fixed by the slot action** `(Vᴴ α_g V) ⊗ 1` at a full corner (Lemma 13.27: at a
passage with `h = g` it is the identity `W_g` in the identifications), the slot action fixing the unit. -/
theorem carrierEnc_twist (h_vv : V * Vᴴ = 1) (g : SlotPerm (F.slotCount sort)) (y : Y) :
    (carrierTwist R hV hp h_vv g P pP).U *ᵥ carrierEnc R hV hp P pP y = carrierEnc R hV hp P pP y := by
  have hfix : cornerSlotMat R V g * (Vᴴ * R.unitCol) = Vᴴ * R.unitCol := by
    rw [cornerSlotMat, Matrix.mul_assoc, ← Matrix.mul_assoc V, h_vv, Matrix.one_mul, Matrix.mul_assoc, slotAct_unit R]
  have key : ∀ q : Fin r × Y, ((cornerSlotMat R V g ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ fun q' : Fin r × Y =>
      (Vᴴ * R.unitCol) q'.1 () * if q'.2 = y then 1 else 0) q =
        (Vᴴ * R.unitCol) q.1 () * if q.2 = y then 1 else 0 := by
    intro q
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
    have e : ∀ a : Fin r, ∑ y' : Y, cornerSlotMat R V g q.1 a * (if q.2 = y' then 1 else 0) *
        ((Vᴴ * R.unitCol) a () * if y' = y then 1 else 0) =
          cornerSlotMat R V g q.1 a * (Vᴴ * R.unitCol) a () * if q.2 = y then 1 else 0 := by
      intro a
      rw [Finset.sum_eq_single q.2]
      · rw [ite_eq_left (rfl : q.2 = q.2)]
        ring
      · intro y' _ hy'
        simp [Ne.symm hy']
      · simp
    rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.sum_mul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    have h := congrFun (congrFun hfix q.1) ()
    rw [Matrix.mul_apply] at h
    exact h
  exact funext key

/-- **The conjugate encodings are orthonormal for the right action of the genuine dual** (its right action is the
transpose of the left action of the carrier, `carrierEnc_lorth`). -/
theorem carrierEnc_dual_rorth (i j : Y) (b : cornerAlg hV) :
    star (star (carrierEnc R hV hp P pP j)) ⬝ᵥ ((dualObj (FO R hV hp P pP)).bim.right (op b) *ᵥ
      star (carrierEnc R hV hp P pP i)) = if i = j then (cornerRefFrobenius hV).τ b else 0 := by
  have h := carrierEnc_lorth R hV hp P pP j i b
  rw [show (if i = j then (cornerRefFrobenius hV).τ b else 0) = if j = i then (cornerRefFrobenius hV).τ b else 0 from
    by by_cases hij : i = j <;> simp [hij, eq_comm], ← h]
  change star (star (carrierEnc R hV hp P pP j)) ⬝ᵥ (((FO R hV hp P pP).bim.left b)ᵀ *ᵥ
    star (carrierEnc R hV hp P pP i)) = _
  simp only [star_star, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The conjugate encodings are fixed by the dual slot action** `ū` (Lemma 13.27, rule 2 on the genuine dual). -/
theorem carrierEnc_dual_twist (h_vv : V * Vᴴ = 1) (g : SlotPerm (F.slotCount sort)) (y : Y) :
    (carrierTwist R hV hp h_vv g P pP).dual.U *ᵥ star (carrierEnc R hV hp P pP y) =
      star (carrierEnc R hV hp P pP y) := by
  change ((carrierTwist R hV hp h_vv g P pP).U)ᴴᵀ *ᵥ star (carrierEnc R hV hp P pP y) =
    star (carrierEnc R hV hp P pP y)
  funext q
  have h := congrFun (carrierEnc_twist R hV hp P pP h_vv g y) q
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.conjTranspose_apply, Pi.star_apply] at h ⊢
  rw [← h, star_sum]
  simp only [star_mul']

/-- **The coevaluation of an opened carrier at the unit is `∑_y j(e_y) ⋆ j(e_y)ᵛ`** (Section 44, the coordinate cup of
`V V̄`; the free presentation on the left, `presentMap_balancing`). -/
theorem carrierEnc_coev :
    mat (dualCoev (FO R hV hp P pP)) *ᵥ unitVec (cornerRefFrobenius hV) =
      ∑ y, balancedVec (M := FO R hV hp P pP) (N := dualObj (FO R hV hp P pP)) (carrierEnc R hV hp P pP y)
        (star (carrierEnc R hV hp P pP y)) :=
  dualCoev_unitVec_present (FO R hV hp P pP) (unitTensor R hV hp P pP)
    (presentMap_balancing R hV hp P (dualObj (FO R hV hp P pP)) pP)

/-- **The cup of the genuine dual of an opened carrier at the unit is `∑_y j(e_y)ᵛ ⋆ j(e_y)`** (Section 44, the
coordinate cup of `V̄ V`; the free presentation on the right, `presentMapR_balancing`). -/
theorem carrierEnc_adjEv :
    mat (adj (dualEv (FO R hV hp P pP))) *ᵥ unitVec (cornerRefFrobenius hV) =
      ∑ y, balancedVec (M := dualObj (FO R hV hp P pP)) (N := FO R hV hp P pP) (star (carrierEnc R hV hp P pP y))
        (carrierEnc R hV hp P pP y) :=
  adjDualEv_unitVec_present (FO R hV hp P pP) (unitTensor R hV hp P pP)
    (presentMapR_balancing R hV hp P (dualObj (FO R hV hp P pP)) pP)

end SymPlGH.Evaluation.Odd.Fine
