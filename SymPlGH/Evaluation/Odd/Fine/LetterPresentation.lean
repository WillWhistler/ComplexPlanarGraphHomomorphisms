module

public import SymPlGH.Evaluation.Odd.Fine.HostOpened
public import SymPlGH.Evaluation.Odd.Fine.LetterFree

@[expose] public section

attribute [local simp] Function.swap

/-!
# The free presentations of an opened carrier (the proof of Lemma 15.16 and its padding)

The proof of Lemma 15.16 (for every carrier `X` with a unitary passage of `K`,
`F(X) = K ⊗ X` with the right action through that passage, and `x ⊗ k ↦ (1 ⊗ x) k` is a right
`K`-linear bijection `X ⊗ K → F(X)`), and its padding (`pP = p𝒜` is
free on the left with the presentation `pK ⊗ D_L`, and on the right with `D_L ⊗ pK` through the old
passage).

At a passing component of a slot resolution of a code family, for a carrier `P` on `Y`:

* `compPass_seed`: the seed `z η` of the component (`z = V Vᴴ`) passes the carrier literally,
  `c (z η ⊗ y) = y ⊗ z η`, from the unit flip of the compressed passage and the passing of `z`;
* `unitTensor_right`, `unitTensor_left`: the vectors `1 ⊗ y` of the opening `F(P) = K ⊗ Y` read the
  right and the left action of the corner by its trace, `ûᴴ F(b) û = τ(b) 1`;
* `presentLeft`, `presentLeft_unitary`, `presentLeft_natural`: for every bimodule `Z`, the coordinates
  of `F(P) ⊗_K Z` are those of `Y ⊗ Z`, by the unitary `y ⊗ z ↦ (1 ⊗ y) ⊗ z` read through the chosen
  coordinates of the balanced product, naturally in `Z`;
* `presentRight`, `presentRight_unitary`, `presentRight_natural`: the mirror, `Z ⊗_K F(P)` read as
  `Z ⊗ Y` by `z ⊗ y ↦ z ⊗ (1 ⊗ y)`;
* `presentCut`, `presentCut_unitary`, `presentCut_natural`: for the cut `D ↪ F(P)` by a position `z`
  passing `F(P)` (the probe `p calA` of Lemma 15.16) and every `Z` on which `z` acts as the identity on the
  left, the coordinates of `D ⊗_K Z` are those of `Y ⊗ Z` (`cut_whiskerRight_unitary`: `ι ▷ Z` is
  unitary there).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- `R_s η = s` in the Frobenius algebra of a slot resolution. -/
theorem frobRight_unitCol (s : Matrix (Fin k) Unit ℂ) :
    frobRight (F.compMulOf sort R.ι) s * R.unitCol = s := by
  rw [← leftAction_mul_eq_frobRight_mul,
    show frobeniusLeftAction (F.compMulOf sort R.ι) R.unitCol = 1 from R.specialDaggerFrobenius.leftUnit,
    Matrix.one_mul]

include hV in
/-- **The seed of a passing component passes the carrier literally**: `c (z η ⊗ y) = y ⊗ z η` for the
component `z = V Vᴴ`, from the unit flip of the compressed passage. -/
theorem compPass_seed
    (pass : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V * Vᴴ)) (y : Y) :
    F.compPass P sort R.ι *ᵥ (fun q : Fin k × Y => (V * Vᴴ * R.unitCol) q.1 () * (if q.2 = y then 1 else 0)) =
      fun q : Y × Fin k => (if q.1 = y then 1 else 0) * (V * Vᴴ * R.unitCol) q.2 () := by
  set c := F.compPass P sort R.ι with hc
  set z := V * Vᴴ with hz
  have cu' : c * cᴴ = 1 := (R.compPass_unitary' P).2
  let w : Fin k × Y → ℂ := fun q => R.unitCol q.1 () * (if q.2 = y then 1 else 0)
  have flip : c *ᵥ w = fun q => (if q.1 = y then 1 else 0) * R.unitCol q.2 () := by
    funext ⟨y', v⟩
    have h := F.compPass_unit P sort R.ι R.iso (R.comm P) y' v y
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, w, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [CodeFamily.SlotResolution.unitCol, Matrix.of_apply] at h ⊢
    rw [← hc] at h
    rw [show (∑ x : Fin k, c (y', v) (x, y) * (R.ιᴴ *ᵥ F.frameUnit sort) x) =
      ∑ u, (R.ιᴴ *ᵥ F.frameUnit sort) u * c (y', v) (u, y) from
        Finset.sum_congr rfl fun _ _ => mul_comm _ _, h]
    split_ifs <;> simp
  have zw : (z ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ w =
      fun q : Fin k × Y => (z * R.unitCol) q.1 () * (if q.2 = y then 1 else 0) := by
    funext ⟨t, y''⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, w, Matrix.mul_apply]
    by_cases hy : y'' = y
    · subst hy
      simp [Finset.sum_ite_eq', ite_mul, mul_ite]
    · simp [hy, ite_mul]
  have opened : z ⊗ₖ (1 : Matrix Y Y ℂ) =
      cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ frobRight (F.compMulOf sort R.ι) (z * R.unitCol)) * c := pass.symm
  rw [← zw, opened, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cu', Matrix.one_mul,
    ← Matrix.mulVec_mulVec, flip]
  funext ⟨y', v⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hy : y' = y
  · subst hy
    simp only [ite_true, one_mul, ite_mul, zero_mul]
    have e := congrFun (congrFun (frobRight_unitCol R (z * R.unitCol)) v) ()
    rw [Matrix.mul_apply] at e
    rw [← e, Finset.sum_eq_single y']
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · simp [hy]


include hV hp in
/-- The value of the right multiplication on the component seed: `(z η)ᴴ R_(T η) (z η) = Tr (z T)`. -/
theorem seed_frobRight_seed {T : Matrix (Fin k) (Fin k) ℂ} (hT : T ∈ R.refAlg) :
    ((V * Vᴴ * R.unitCol)ᴴ * frobRight (F.compMulOf sort R.ι) (T * R.unitCol) * (V * Vᴴ * R.unitCol)) () () =
      (V * Vᴴ * T).trace := by
  have laws := R.specialDaggerFrobenius
  have hz : V * Vᴴ ∈ R.refAlg := hp
  have hzT : V * Vᴴ * T ∈ R.refAlg := mul_mem hz hT
  -- `R_(Tη) (zη) = L_(zη) (Tη) = z T η`
  have e1 : frobRight (F.compMulOf sort R.ι) (T * R.unitCol) * (V * Vᴴ * R.unitCol) =
      V * Vᴴ * T * R.unitCol := by
    rw [← leftAction_mul_eq_frobRight_mul]
    have hl : frobeniusLeftAction (F.compMulOf sort R.ι) (V * Vᴴ * R.unitCol) = V * Vᴴ :=
      (IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one _) hz).symm
    rw [hl]
    simp only [Matrix.mul_assoc]
  have zadj : (V * Vᴴ)ᴴ = V * Vᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have zidem : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV.iso, Matrix.one_mul]
  rw [Matrix.mul_assoc, e1, Matrix.conjTranspose_mul, Matrix.mul_assoc, zadj,
    ← Matrix.mul_assoc (V * Vᴴ) (V * Vᴴ * T), ← Matrix.mul_assoc (V * Vᴴ) (V * Vᴴ), zidem]
  have std := R.unitValue_eq_leftTrace (V * Vᴴ * T * R.unitCol)
  rw [← Matrix.mul_assoc] at std ⊢
  rw [std]
  congr 1
  exact (IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one _) hzT).symm


/-- A vector placed beside the identity reads `1 ⊗ A` as its value: `Mᴴ (1 ⊗ A) M = (wᴴ A w) 1` for
`M (y', x) y = [y' = y] w x`. -/
theorem kron_vec_sandwich {X : Type} [Fintype X] (w : Matrix X Unit ℂ) (A : Matrix X X ℂ) :
    (Matrix.of fun (q : Y × X) (y : Y) => (if q.1 = y then 1 else 0) * w q.2 ())ᴴ *
        ((1 : Matrix Y Y ℂ) ⊗ₖ A) * (Matrix.of fun (q : Y × X) (y : Y) => (if q.1 = y then 1 else 0) * w q.2 ()) =
      ((wᴴ * A * w) () ()) • (1 : Matrix Y Y ℂ) := by
  ext y y'
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [apply_ite star, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  by_cases h : y = y'
  · subst h
    simp only [ite_true, mul_one]
  · simp [h, Ne.symm h]

/-- A vector placed before the identity reads `A ⊗ 1` as its value: `Mᴴ (A ⊗ 1) M = (wᴴ A w) 1` for
`M (x, y') y = w x [y' = y]`. -/
theorem kron_vec_sandwich_left {X : Type} [Fintype X] (w : Matrix X Unit ℂ) (A : Matrix X X ℂ) :
    (Matrix.of fun (q : X × Y) (y : Y) => w q.1 () * (if q.2 = y then 1 else 0))ᴴ *
        (A ⊗ₖ (1 : Matrix Y Y ℂ)) * (Matrix.of fun (q : X × Y) (y : Y) => w q.1 () * (if q.2 = y then 1 else 0)) =
      ((wᴴ * A * w) () ()) • (1 : Matrix Y Y ℂ) := by
  ext y y'
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero, mul_one]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  by_cases h : y = y'
  · subst h
    simp only [ite_true]
  · simp [h, Ne.symm h]

/-- **The coordinates of the unit of the corner tensored with the carrier**: `û (a, y) y' = (Vᴴ η)_a [y = y']`,
the vector `1 ⊗ y` of the opening `K ⊗ Y`. -/
def unitTensor (pP : CPass R V P) : Matrix (FO R hV hp P pP).bim.ι Y ℂ :=
  (Matrix.of fun (q : Fin r × Y) (y : Y) => (Vᴴ * R.unitCol) q.1 () * if q.2 = y then 1 else 0 :
    Matrix (Fin r × Y) Y ℂ)

/-- **The unit vectors of the opening read the right action by the trace**:
`ûᴴ F(b)_right û = τ(b) 1` (Lemma 15.16: the right `K`-linear map `x ⊗ k ↦ (1 ⊗ x) k` is
isometric, the seed `z η` passing the carrier literally). -/
theorem unitTensor_right (pP : CPass R V P) (b : cornerAlg hV) :
    (unitTensor R hV hp P pP)ᴴ * (FO R hV hp P pP).bim.right (MulOpposite.op b) * unitTensor R hV hp P pP =
      ((cornerRefFrobenius hV).τ b) • (1 : Matrix Y Y ℂ) := by
  set c := F.compPass P sort R.ι with hc
  set T : Matrix (Fin k) (Fin k) ℂ := ((Supported.pre b : R.refAlg) : Matrix (Fin k) (Fin k) ℂ) with hTdef
  have hT : T ∈ R.refAlg := (Supported.pre b : R.refAlg).2
  set zη := V * Vᴴ * R.unitCol with hzη
  set U₀ : Matrix (Fin r × Y) Y ℂ :=
    Matrix.of fun (q : Fin r × Y) (y : Y) => (Vᴴ * R.unitCol) q.1 () * if q.2 = y then 1 else 0 with hU₀
  set G : Matrix (Fin k × Y) Y ℂ := Matrix.of fun q y => zη q.1 () * if q.2 = y then 1 else 0 with hG
  have WG : (V ⊗ₖ (1 : Matrix Y Y ℂ)) * U₀ = G := by
    ext ⟨t, y''⟩ y
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, hU₀, Matrix.of_apply, hG, hzη]
    rw [Matrix.mul_assoc V, Matrix.mul_apply]
    by_cases h : y'' = y
    · subst h
      simp only [ite_true, mul_one]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single y'']
      · simp
      · intro y3 _ hy3
        simp [Ne.symm hy3]
      · simp
    · simp only [h, ite_false, mul_zero]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun y3 _ => ?_
      by_cases h3 : y'' = y3
      · subst h3
        simp [h]
      · simp [h3]
  have cG : c * G = Matrix.of fun (q : Y × Fin k) y => (if q.1 = y then 1 else 0) * zη q.2 () := by
    ext q y
    have h := congrFun (compPass_seed R hV P pP y) q
    rw [Matrix.mulVec] at h
    rw [Matrix.mul_apply]
    exact h
  have right := (carrierData R P hV hp pP).letter_right (MulOpposite.op b)
  rw [MulOpposite.unop_op] at right
  rw [right, OpenedCarrierData.rightW, OpenedCarrierData.W_adj]
  change U₀ᴴ * ((Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ frobRight (F.compMulOf sort R.ι) (T * R.unitCol)) * c) *
      (V ⊗ₖ (1 : Matrix Y Y ℂ))) * U₀ = _
  calc U₀ᴴ * ((Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ frobRight (F.compMulOf sort R.ι) (T * R.unitCol)) * c) *
        (V ⊗ₖ (1 : Matrix Y Y ℂ))) * U₀
      = (c * G)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ frobRight (F.compMulOf sort R.ι) (T * R.unitCol)) * (c * G) := by
        rw [← WG, Matrix.conjTranspose_mul c, Matrix.conjTranspose_mul (V ⊗ₖ (1 : Matrix Y Y ℂ)),
          Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [cG]
        have val := seed_frobRight_seed R hV hp hT
        have hb : Vᴴ * T * V = (b : Matrix (Fin r) (Fin r) ℂ) := Supported.pre_spec b
        have tr : (V * Vᴴ * T).trace = (cornerRefFrobenius hV).τ b := by
          rw [cornerTau_eq_trace (laws := R.specialDaggerFrobenius) (hp := hp) b, Matrix.mul_assoc,
            Matrix.trace_mul_comm, hb]
        rw [tr] at val
        rw [kron_vec_sandwich, val]


variable (Z : BimCat (cornerRefFrobenius hV))

/-- The balanced map `Y ⊗ Z → F(Y) ⊗ Z`, `y ⊗ z ↦ Pb ((1 ⊗ y) ⊗ z)`, read as a coisometry. -/
abbrev presentMap (pP : CPass R V P) : Matrix (Y × Z.bim.ι) ((FO R hV hp P pP).bim.ι × Z.bim.ι) ℂ :=
  (unitTensor R hV hp P pP ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ))ᴴ *
    (FO R hV hp P pP).bim.balancing Z.bim (cornerRefFrobenius hV).toSeparability

/-- The left presentation map of an opened carrier is a coisometry. -/
theorem presentMap_coisometry (pP : CPass R V P) :
    presentMap R hV hp P Z pP * (presentMap R hV hp P Z pP)ᴴ = 1 := by
  set B := (FO R hV hp P pP).bim.balancing Z.bim (cornerRefFrobenius hV).toSeparability
  set U := unitTensor R hV hp P pP ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)
  have hB : B * Bᴴ = B := by
    rw [(FO R hV hp P pP).bim.balancing_conjTranspose, (FO R hV hp P pP).bim.balancing_idem]
  change Uᴴ * B * (Uᴴ * B)ᴴ = 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc B, hB]
  change Uᴴ * ((∑ i, (FO R hV hp P pP).bim.right (MulOpposite.op ((cornerRefFrobenius hV).b i)) ⊗ₖ
    Z.bim.left ((cornerRefFrobenius hV).b i)) * U) = 1
  rw [Matrix.sum_mul, Matrix.mul_sum]
  simp only [← Matrix.mul_assoc]
  have term : ∀ i, Uᴴ * ((FO R hV hp P pP).bim.right (MulOpposite.op ((cornerRefFrobenius hV).b i)) ⊗ₖ
      Z.bim.left ((cornerRefFrobenius hV).b i)) * U =
      ((cornerRefFrobenius hV).τ ((cornerRefFrobenius hV).b i)) •
        ((1 : Matrix Y Y ℂ) ⊗ₖ Z.bim.left ((cornerRefFrobenius hV).b i)) := by
    intro i
    rw [show Uᴴ = (unitTensor R hV hp P pP)ᴴ ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ) by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one],
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      unitTensor_right, Matrix.smul_kronecker]
  simp only [term]
  have hsum : ∑ i, (cornerRefFrobenius hV).τ ((cornerRefFrobenius hV).b i) •
      Z.bim.left ((cornerRefFrobenius hV).b i) = 1 := by
    have e := congrArg Z.bim.left ((cornerRefFrobenius hV).expand 1)
    rw [map_sum, map_one] at e
    simp only [map_smul, mul_one] at e
    exact e
  ext ⟨y, z⟩ ⟨y', z'⟩
  have hz := congrFun (congrFun hsum z) z'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hz
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : y = y'
  · subst h
    simp only [ite_true, one_mul, Prod.mk.injEq, true_and]
    rw [hz, Matrix.one_apply]
  · simp [h]


/-- The left presentation map is balanced over the corner. -/
theorem presentMap_balanced (pP : CPass R V P) (a : cornerAlg hV) :
    presentMap R hV hp P Z pP * ((FO R hV hp P pP).bim.right (MulOpposite.op a) ⊗ₖ (1 : Matrix Z.bim.ι Z.bim.ι ℂ)) =
      presentMap R hV hp P Z pP * ((1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ) ⊗ₖ Z.bim.left a) := by
  simp only [presentMap, Matrix.mul_assoc, (FO R hV hp P pP).bim.balancing_right_eq_left]

/-- **`Pb` is spanned by the vectors `(1 ⊗ y) ⊗ z`** (dimension: both sides have dimension `|Y| dim Z`). -/
theorem presentMap_balancing (pP : CPass R V P) :
    (presentMap R hV hp P Z pP)ᴴ * presentMap R hV hp P Z pP =
      (FO R hV hp P pP).bim.balancing Z.bim (cornerRefFrobenius hV).toSeparability := by
  refine (FO R hV hp P pP).bim.coisometry_balancing Z.bim _ _ (presentMap_coisometry R hV hp P Z pP)
    (presentMap_balanced R hV hp P Z pP) ?_
  rw [RefBimodule.trace_balancing_of_free _ _ (cornerRefFrobenius hV) (Fintype.card Y)
    (fun x => (carrierData R P hV hp pP).trace_letter_right x), Fintype.card_prod]
  push_cast
  ring

/-- **The free presentation of an opened carrier on the left** (the proof of Lemma 15.16: `x ⊗ k ↦ (1 ⊗ x) k`
is a right `K`-linear bijection `X ⊗ K → F(X)`; the padding: `pP` is free on the right with
`D_L ⊗ pK`): the coordinates of `F(Y) ⊗_K Z` are those of `Y ⊗ Z`, by the unitary `y ⊗ z ↦ (1 ⊗ y) ⊗ z`. -/
def presentLeft (pP : CPass R V P) :
    Matrix (Y × Z.bim.ι) (Fin (BimCat.bc (FO R hV hp P pP) Z).d) ℂ :=
  presentMap R hV hp P Z pP * (BimCat.bc (FO R hV hp P pP) Z).E

/-- The left free presentation of an opened carrier is unitary. -/
theorem presentLeft_unitary (pP : CPass R V P) :
    presentLeft R hV hp P Z pP * (presentLeft R hV hp P Z pP)ᴴ = 1 ∧
      (presentLeft R hV hp P Z pP)ᴴ * presentLeft R hV hp P Z pP = 1 := by
  have hS : presentMap R hV hp P Z pP *
      (FO R hV hp P pP).bim.balancing Z.bim (cornerRefFrobenius hV).toSeparability =
        presentMap R hV hp P Z pP :=
    (FO R hV hp P pP).bim.mul_balancing_of_balanced Z.bim _ _ (presentMap_balanced R hV hp P Z pP)
  constructor
  · rw [presentLeft, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (BimCat.bc _ _).E,
      (BimCat.bc (FO R hV hp P pP) Z).range, ← Matrix.mul_assoc, hS, presentMap_coisometry]
  · rw [presentLeft, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (presentMap R hV hp P Z pP)ᴴ,
      presentMap_balancing, (BimCat.bc (FO R hV hp P pP) Z).balancing_E, (BimCat.bc (FO R hV hp P pP) Z).iso]

/-- **The free presentation is natural in `Z`**: `presentLeft Z' (F(Y) ◁ f) = (1 ⊗ f) presentLeft Z`. -/
theorem presentLeft_natural (pP : CPass R V P) {Z' : BimCat (cornerRefFrobenius hV)} (f : Z ⟶ Z') :
    presentLeft R hV hp P Z' pP *
        BimCat.tmat (M := FO R hV hp P pP) (M' := FO R hV hp P pP)
          (1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ) (BimCat.mat f) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ BimCat.mat f) * presentLeft R hV hp P Z pP := by
  have hS' : presentMap R hV hp P Z' pP *
      (FO R hV hp P pP).bim.balancing Z'.bim (cornerRefFrobenius hV).toSeparability =
        presentMap R hV hp P Z' pP :=
    (FO R hV hp P pP).bim.mul_balancing_of_balanced Z'.bim _ _ (presentMap_balanced R hV hp P Z' pP)
  have comm := RefBimodule.balancing_tensor_comm (cornerRefFrobenius hV).toSeparability
    (𝟙 (FO R hV hp P pP) : FO R hV hp P pP ⟶ FO R hV hp P pP) f
  have e1 : presentLeft R hV hp P Z' pP * BimCat.tmat (M := FO R hV hp P pP) (M' := FO R hV hp P pP)
      (1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ) (BimCat.mat f) =
      presentMap R hV hp P Z' pP * ((BimCat.bc (FO R hV hp P pP) Z').E * (BimCat.bc (FO R hV hp P pP) Z').Eᴴ) *
        (((1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ) ⊗ₖ BimCat.mat f) *
          (BimCat.bc (FO R hV hp P pP) Z).E) := by
    rw [presentLeft, BimCat.tmat]
    simp only [Matrix.mul_assoc]
  rw [e1, (BimCat.bc (FO R hV hp P pP) Z').range, hS', presentMap, Matrix.mul_assoc _ _ (_ * _),
    ← Matrix.mul_assoc _ ((1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ) ⊗ₖ BimCat.mat f)]
  have comm' : (FO R hV hp P pP).bim.balancing Z'.bim (cornerRefFrobenius hV).toSeparability *
      ((1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ) ⊗ₖ BimCat.mat f) =
      ((1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ) ⊗ₖ BimCat.mat f) *
        (FO R hV hp P pP).bim.balancing Z.bim (cornerRefFrobenius hV).toSeparability := comm
  rw [comm', presentLeft, presentMap, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_one]
  simp only [← Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one]


include hV hp in
/-- **The unit vectors of the opening read the left action by the trace**: `ûᴴ F(b)_left û = τ(b) 1`. -/
theorem unitTensor_left (pP : CPass R V P) (b : cornerAlg hV) :
    (unitTensor R hV hp P pP)ᴴ * (FO R hV hp P pP).bim.left b * unitTensor R hV hp P pP =
      ((cornerRefFrobenius hV).τ b) • (1 : Matrix Y Y ℂ) := by
  set T : Matrix (Fin k) (Fin k) ℂ := ((Supported.pre b : R.refAlg) : Matrix (Fin k) (Fin k) ℂ) with hTdef
  have hT : T ∈ R.refAlg := (Supported.pre b : R.refAlg).2
  have hb : Vᴴ * T * V = (b : Matrix (Fin r) (Fin r) ℂ) := Supported.pre_spec b
  set U₀ : Matrix (Fin r × Y) Y ℂ :=
    Matrix.of fun (q : Fin r × Y) (y : Y) => (Vᴴ * R.unitCol) q.1 () * if q.2 = y then 1 else 0 with hU₀
  have left := (carrierData R P hV hp pP).letter_left b
  rw [left]
  change U₀ᴴ * ((Vᴴ * T * V) ⊗ₖ (1 : Matrix Y Y ℂ)) * U₀ = _
  -- the scalar `(Vᴴ η)ᴴ (Vᴴ T V) (Vᴴ η) = ηᴴ z T z η = Tr (z T) = τ b`
  have val : ((Vᴴ * R.unitCol)ᴴ * (Vᴴ * T * V) * (Vᴴ * R.unitCol)) () () = (cornerRefFrobenius hV).τ b := by
    have laws := R.specialDaggerFrobenius
    have hzT : V * Vᴴ * T ∈ R.refAlg := mul_mem hp hT
    have central : T * (V * Vᴴ) = V * Vᴴ * T := (hV.central T hT).symm
    have zidem : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV.iso, Matrix.one_mul]
    have e : (Vᴴ * R.unitCol)ᴴ * (Vᴴ * T * V) * (Vᴴ * R.unitCol) = R.unitColᴴ * (V * Vᴴ * T * R.unitCol) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc R.unitColᴴ * V * (Vᴴ * T * V) * (Vᴴ * R.unitCol)
          = R.unitColᴴ * ((V * Vᴴ) * (T * (V * Vᴴ))) * R.unitCol := by simp only [Matrix.mul_assoc]
        _ = R.unitColᴴ * (V * Vᴴ * T * R.unitCol) := by
            rw [central, ← Matrix.mul_assoc (V * Vᴴ), zidem]
            simp only [Matrix.mul_assoc]
    rw [e, R.unitValue_eq_leftTrace,
      ← (IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one _) hzT),
      cornerTau_eq_trace (laws := R.specialDaggerFrobenius) (hp := hp) b, Matrix.mul_assoc, Matrix.trace_mul_comm, hb]
  rw [hU₀, kron_vec_sandwich_left, val]


/-- The balanced map `Z ⊗ Y → Z ⊗ F(Y)`, `z ⊗ y ↦ Pb (z ⊗ (1 ⊗ y))`, read as a coisometry. -/
abbrev presentMapR (pP : CPass R V P) : Matrix (Z.bim.ι × Y) (Z.bim.ι × (FO R hV hp P pP).bim.ι) ℂ :=
  ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ unitTensor R hV hp P pP)ᴴ *
    Z.bim.balancing (FO R hV hp P pP).bim (cornerRefFrobenius hV).toSeparability

/-- The right presentation map of an opened carrier is a coisometry. -/
theorem presentMapR_coisometry (pP : CPass R V P) :
    presentMapR R hV hp P Z pP * (presentMapR R hV hp P Z pP)ᴴ = 1 := by
  set B := Z.bim.balancing (FO R hV hp P pP).bim (cornerRefFrobenius hV).toSeparability
  set U := (1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ unitTensor R hV hp P pP
  have hB : B * Bᴴ = B := by
    rw [Z.bim.balancing_conjTranspose, Z.bim.balancing_idem]
  change Uᴴ * B * (Uᴴ * B)ᴴ = 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc B, hB]
  change Uᴴ * ((∑ i, Z.bim.right (MulOpposite.op ((cornerRefFrobenius hV).b i)) ⊗ₖ
    (FO R hV hp P pP).bim.left ((cornerRefFrobenius hV).b i)) * U) = 1
  rw [Matrix.sum_mul, Matrix.mul_sum]
  simp only [← Matrix.mul_assoc]
  have term : ∀ i, Uᴴ * (Z.bim.right (MulOpposite.op ((cornerRefFrobenius hV).b i)) ⊗ₖ
      (FO R hV hp P pP).bim.left ((cornerRefFrobenius hV).b i)) * U =
      ((cornerRefFrobenius hV).τ ((cornerRefFrobenius hV).b i)) •
        (Z.bim.right (MulOpposite.op ((cornerRefFrobenius hV).b i)) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    intro i
    rw [show Uᴴ = (1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ (unitTensor R hV hp P pP)ᴴ by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one],
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      unitTensor_left, Matrix.kronecker_smul]
  simp only [term]
  have hsum : ∑ i, (cornerRefFrobenius hV).τ ((cornerRefFrobenius hV).b i) •
      Z.bim.right (MulOpposite.op ((cornerRefFrobenius hV).b i)) = 1 := by
    have e := congrArg (fun a => Z.bim.right (MulOpposite.op a)) ((cornerRefFrobenius hV).expand 1)
    simp only [Finset.op_sum, map_sum, MulOpposite.op_smul, map_smul, mul_one, MulOpposite.op_one,
      map_one] at e
    exact e
  ext ⟨z, y⟩ ⟨z', y'⟩
  have hz := congrFun (congrFun hsum z) z'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hz
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : y = y'
  · subst h
    simp only [ite_true, mul_one, Prod.mk.injEq, and_true]
    rw [hz, Matrix.one_apply]
  · simp [h]

/-- The right presentation map is balanced over the corner. -/
theorem presentMapR_balanced (pP : CPass R V P) (a : cornerAlg hV) :
    presentMapR R hV hp P Z pP * (Z.bim.right (MulOpposite.op a) ⊗ₖ
        (1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ)) =
      presentMapR R hV hp P Z pP * ((1 : Matrix Z.bim.ι Z.bim.ι ℂ) ⊗ₖ (FO R hV hp P pP).bim.left a) := by
  simp only [presentMapR, Matrix.mul_assoc, Z.bim.balancing_right_eq_left]

/-- The range projection of the adjoint right presentation map is the balancing projection. -/
theorem presentMapR_balancing (pP : CPass R V P) :
    (presentMapR R hV hp P Z pP)ᴴ * presentMapR R hV hp P Z pP =
      Z.bim.balancing (FO R hV hp P pP).bim (cornerRefFrobenius hV).toSeparability := by
  refine Z.bim.coisometry_balancing (FO R hV hp P pP).bim _ _ (presentMapR_coisometry R hV hp P Z pP)
    (presentMapR_balanced R hV hp P Z pP) ?_
  rw [RefBimodule.trace_balancing_of_free_left _ _ (cornerRefFrobenius hV) (Fintype.card Y)
    (fun x => (carrierData R P hV hp pP).trace_letter_left x), Fintype.card_prod]
  push_cast
  ring

/-- **The free presentation of an opened carrier on the right** (the proof of Lemma 15.16: `F(X) = K ⊗ X`
with the left action on `K`; the padding: `pP = p𝒜` is free on the left with the
presentation `pK ⊗ D_L`): the coordinates of `Z ⊗_K F(Y)` are those of `Z ⊗ Y`, by the unitary
`z ⊗ y ↦ z ⊗ (1 ⊗ y)`. -/
def presentRight (pP : CPass R V P) :
    Matrix (Z.bim.ι × Y) (Fin (BimCat.bc Z (FO R hV hp P pP)).d) ℂ :=
  presentMapR R hV hp P Z pP * (BimCat.bc Z (FO R hV hp P pP)).E

/-- The right free presentation of an opened carrier is unitary. -/
theorem presentRight_unitary (pP : CPass R V P) :
    presentRight R hV hp P Z pP * (presentRight R hV hp P Z pP)ᴴ = 1 ∧
      (presentRight R hV hp P Z pP)ᴴ * presentRight R hV hp P Z pP = 1 := by
  have hS : presentMapR R hV hp P Z pP *
      Z.bim.balancing (FO R hV hp P pP).bim (cornerRefFrobenius hV).toSeparability =
        presentMapR R hV hp P Z pP :=
    Z.bim.mul_balancing_of_balanced (FO R hV hp P pP).bim _ _ (presentMapR_balanced R hV hp P Z pP)
  constructor
  · rw [presentRight, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (BimCat.bc _ _).E,
      (BimCat.bc Z (FO R hV hp P pP)).range, ← Matrix.mul_assoc, hS, presentMapR_coisometry]
  · rw [presentRight, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (presentMapR R hV hp P Z pP)ᴴ,
      presentMapR_balancing, (BimCat.bc Z (FO R hV hp P pP)).balancing_E, (BimCat.bc Z (FO R hV hp P pP)).iso]

/-- **The right free presentation is natural in `Z`**. -/
theorem presentRight_natural (pP : CPass R V P) {Z' : BimCat (cornerRefFrobenius hV)} (f : Z ⟶ Z') :
    presentRight R hV hp P Z' pP *
        BimCat.tmat (N := FO R hV hp P pP) (N' := FO R hV hp P pP) (BimCat.mat f)
          (1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ) =
      (BimCat.mat f ⊗ₖ (1 : Matrix Y Y ℂ)) * presentRight R hV hp P Z pP := by
  have hS' : presentMapR R hV hp P Z' pP *
      Z'.bim.balancing (FO R hV hp P pP).bim (cornerRefFrobenius hV).toSeparability =
        presentMapR R hV hp P Z' pP :=
    Z'.bim.mul_balancing_of_balanced (FO R hV hp P pP).bim _ _ (presentMapR_balanced R hV hp P Z' pP)
  have comm := RefBimodule.balancing_tensor_comm (cornerRefFrobenius hV).toSeparability f
    (𝟙 (FO R hV hp P pP) : FO R hV hp P pP ⟶ FO R hV hp P pP)
  have e1 : presentRight R hV hp P Z' pP * BimCat.tmat (N := FO R hV hp P pP) (N' := FO R hV hp P pP)
      (BimCat.mat f) (1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ) =
      presentMapR R hV hp P Z' pP * ((BimCat.bc Z' (FO R hV hp P pP)).E * (BimCat.bc Z' (FO R hV hp P pP)).Eᴴ) *
        ((BimCat.mat f ⊗ₖ (1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ)) *
          (BimCat.bc Z (FO R hV hp P pP)).E) := by
    rw [presentRight, BimCat.tmat]
    simp only [Matrix.mul_assoc]
  rw [e1, (BimCat.bc Z' (FO R hV hp P pP)).range, hS', presentMapR, Matrix.mul_assoc _ _ (_ * _),
    ← Matrix.mul_assoc _ (BimCat.mat f ⊗ₖ (1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ))]
  have comm' : Z'.bim.balancing (FO R hV hp P pP).bim (cornerRefFrobenius hV).toSeparability *
      (BimCat.mat f ⊗ₖ (1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ)) =
      (BimCat.mat f ⊗ₖ (1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ)) *
        Z.bim.balancing (FO R hV hp P pP).bim (cornerRefFrobenius hV).toSeparability := comm
  rw [comm', presentRight, presentMapR, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_one]
  simp only [← Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one]


section Cut

variable {D : BimCat (cornerRefFrobenius hV)} (pP : CPass R V P) (ι : D ⟶ FO R hV hp P pP)
  {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}

/-- **The cut of an opened carrier, whiskered by a bimodule on which the position acts trivially, is
unitary**: for an isometric inclusion `ι : D → F(P)` with range the left action of the position `z`,
`z` passing `F(P)` and acting as the identity on the left of `Z`, `ι ▷ Z` is unitary. -/
theorem cut_whiskerRight_unitary (iso : ι ≫ BimCat.adj ι = 𝟙 D)
    (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP)) (pF : UnitCommutes z (FO R hV hp P pP))
    (hZ : unitLeft z Z = 𝟙 Z) :
    (ι ▷ Z) ≫ (BimCat.adj ι ▷ Z) = 𝟙 _ ∧ (BimCat.adj ι ▷ Z) ≫ (ι ▷ Z) = 𝟙 _ := by
  constructor
  · rw [← comp_whiskerRight, iso, id_whiskerRight]
  · rw [← comp_whiskerRight, range, unitLeft_eq_unitRight pF, ← whiskerLeft_unitLeft, hZ, whiskerLeft_id]

/-- **The free presentation of a cut of an opened carrier** (the padding of Lemma 15.16: `pP` is free on the
right with `D_L ⊗ pK`): the coordinates of `D ⊗_K Z`, `D ↪ F(P)` the cut by a position passing `F(P)`,
are those of `Y ⊗ Z` when the position acts as the identity on the left of `Z`. -/
def presentCut : Matrix (Y × Z.bim.ι) (Fin (BimCat.bc D Z).d) ℂ :=
  presentLeft R hV hp P Z pP * BimCat.tmat (N := Z) (N' := Z) (BimCat.mat ι) (1 : Matrix Z.bim.ι Z.bim.ι ℂ)

/-- The cut free presentation of an opened carrier is unitary. -/
theorem presentCut_unitary (iso : ι ≫ BimCat.adj ι = 𝟙 D)
    (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP)) (pF : UnitCommutes z (FO R hV hp P pP))
    (hZ : unitLeft z Z = 𝟙 Z) :
    presentCut R hV hp P Z pP ι * (presentCut R hV hp P Z pP ι)ᴴ = 1 ∧
      (presentCut R hV hp P Z pP ι)ᴴ * presentCut R hV hp P Z pP ι = 1 := by
  obtain ⟨u1, u2⟩ := cut_whiskerRight_unitary R hV hp P Z pP ι iso range pF hZ
  have m1 := congrArg BimCat.mat u1
  have m2 := congrArg BimCat.mat u2
  rw [BimCat.mat_comp, BimCat.mat_id, BimCat.mat_whiskerRight', BimCat.mat_whiskerRight', BimCat.mat_adj] at m1 m2
  have adjT : (BimCat.tmat (N := Z) (N' := Z) (BimCat.mat ι) (1 : Matrix Z.bim.ι Z.bim.ι ℂ))ᴴ =
      BimCat.tmat (N := Z) (N' := Z) (BimCat.mat ι)ᴴ (1 : Matrix Z.bim.ι Z.bim.ι ℂ) := by
    rw [BimCat.tmat_conjTranspose, Matrix.conjTranspose_one]
  have m1' : BimCat.tmat (N := Z) (N' := Z) (BimCat.mat ι)ᴴ (1 : Matrix Z.bim.ι Z.bim.ι ℂ) *
      BimCat.tmat (N := Z) (N' := Z) (BimCat.mat ι) (1 : Matrix Z.bim.ι Z.bim.ι ℂ) = 1 := m1
  have m2' : BimCat.tmat (N := Z) (N' := Z) (BimCat.mat ι) (1 : Matrix Z.bim.ι Z.bim.ι ℂ) *
      BimCat.tmat (N := Z) (N' := Z) (BimCat.mat ι)ᴴ (1 : Matrix Z.bim.ι Z.bim.ι ℂ) = 1 := m2
  obtain ⟨l1, l2⟩ := presentLeft_unitary R hV hp P Z pP
  constructor
  · rw [presentCut, Matrix.conjTranspose_mul, adjT, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ (presentLeft R hV hp P Z pP)ᴴ,
      m2', Matrix.one_mul, l1]
  · rw [presentCut, Matrix.conjTranspose_mul, adjT, Matrix.mul_assoc, ← Matrix.mul_assoc (presentLeft R hV hp P Z pP)ᴴ,
      l2, Matrix.one_mul, m1']

/-- **The free presentation of a cut is natural in `Z`**. -/
theorem presentCut_natural {Z' : BimCat (cornerRefFrobenius hV)} (f : Z ⟶ Z') :
    presentCut R hV hp P Z' pP ι * BimCat.tmat (M := D) (M' := D) (1 : Matrix D.bim.ι D.bim.ι ℂ) (BimCat.mat f) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ BimCat.mat f) * presentCut R hV hp P Z pP ι := by
  have ex := congrArg BimCat.mat (MonoidalCategory.whisker_exchange ι f)
  rw [BimCat.mat_comp, BimCat.mat_comp, BimCat.mat_whiskerLeft', BimCat.mat_whiskerLeft',
    BimCat.mat_whiskerRight', BimCat.mat_whiskerRight'] at ex
  have ex' : BimCat.tmat (N := Z') (N' := Z') (BimCat.mat ι) (1 : Matrix Z'.bim.ι Z'.bim.ι ℂ) *
      BimCat.tmat (M := D) (M' := D) (1 : Matrix D.bim.ι D.bim.ι ℂ) (BimCat.mat f) =
      BimCat.tmat (M := FO R hV hp P pP) (M' := FO R hV hp P pP)
          (1 : Matrix (FO R hV hp P pP).bim.ι (FO R hV hp P pP).bim.ι ℂ) (BimCat.mat f) *
        BimCat.tmat (N := Z) (N' := Z) (BimCat.mat ι) (1 : Matrix Z.bim.ι Z.bim.ι ℂ) := ex
  rw [presentCut, presentCut, Matrix.mul_assoc, ex', ← Matrix.mul_assoc, presentLeft_natural, Matrix.mul_assoc]

end Cut

end SymPlGH.Evaluation.Odd.Fine
