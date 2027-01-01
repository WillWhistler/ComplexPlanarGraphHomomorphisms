module

public import SymPlGH.Evaluation.Odd.Record.ExteriorClasses
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftAdjoint
public import SymPlGH.Evaluation.Odd.Record.RowsRoot
public import SymPlGH.Evaluation.Odd.Record.CentralIdem

/-!
# The permitted lists discard only zero terms

Section 14 (a nonzero summand of the block expansion uses only nonzero blocks along the path, so its column
there belongs to `B_f`, and the permitted-list restriction discards only zero terms; every nonzero summand uses such a
list, and a list outside `S_f` gives zero), read in the labelled frame of Section 14.

The record of a closed expression is read at the right column of the reading's block `c₀` at the root lift `1`
(`MoritaLines.blockUnit_ne_zero_of_readRoot`). A nonzero right column of a node at a block of its class gives nonzero
right columns of its children at blocks of their classes:

* at a composite `f ; g` the value is `X_g X_f` at the consistent label and `0` otherwise (`unitL_comp_ite`), and
  `X_f` is right-linear, so both factors have nonzero right columns at the same block (`comp_rightCol`);
* at a tensor product `f ⊗ g` the value is `(X_f c_B⁻¹ ⊗ I)(I ⊗ X_g)(c_F ⊗ I)` (`unitL_tensor_ite`, `tensorConjAt_eq`)
  and the right action of the input word is `(c_F⁻¹ ⊗ I)(I ⊗ r_(u'))(c_F ⊗ I)` (`rightAct_cable_eq`), so `X_g` has a
  nonzero right column at the same block, and inserting the central projections `z_d` between the arms, `X_f` has a
  nonzero right column at a block `d` with a nonzero part of the output word `v'` of `g` between `d` and the block
  (`tensor_rightCol_arms`, `tensor_rightCol`): `d` lies in the class of the left end of `v'`;
* at a coupon, inserting the central projections at the left end of its input word, its column at a block `c'` of the
  class of the left end of the input word is nonzero, and by its twisted left-linearity so is its column at the first
  matrix unit of `c'`, `twColumnNonzero` (`coupon_rightCol`).

`LiftedLetters.permitted_of_rightCol` is the descent, `LiftedLetters.permitted_of_twRecord` **the path argument**:
at a labelling of a closed expression with a nonzero record, the label of every coupon lies in the permitted lists of
the coupon at the class of its node.

`MoritaLines.exists_letterLinks`, `LiftedLetters.ExtClass.blocks_nonempty`: **every class of `C_0` has a block** when
every letter has a positive dimension: the right action of a central projection on `F(x)` is nonzero (the passage is
invertible and `z_c ≠ 0`), so every right block of a letter has a left block joined to it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## Matrix identities of the two arms -/

section Arms

/-- `(T ⊗ I_(V'))(I_Y ⊗ N ⊗ I_(V')) = (T(I_Y ⊗ N)) ⊗ I_(V')`. -/
theorem onFirst_mul_onSecond_kron {Y V V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V'] [DecidableEq V']
    (T₀ : Matrix (R.Reg × V) (Y × R.Reg) L.K) (N : Matrix R.Reg R.Reg L.K) :
    onFirst T₀ V' * onSecond Y (N ⊗ₖ (1 : Matrix V' V' L.K)) =
      onFirst (T₀ * ((1 : Matrix Y Y L.K) ⊗ₖ N)) V' := by
  ext ⟨r, v, v'⟩ ⟨y, t, w'⟩
  simp only [onFirst, onSecond, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  by_cases hv : v' = w'
  · subst hv
    simp only [ite_true]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    by_cases hy : y₁ = y
    · subst hy
      simp
    · simp [hy]
  · simp only [hv, ite_false]
    refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : v' = b
    · subst hb
      simp [hv]
    · simp [hb]

/-- The inverse passage followed by a right multiplication is the right action followed by the inverse passage. -/
theorem cinv_mul_one_kron_rightMul {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage R.Reg Y L.K)
    (z : R.Reg → L.K) :
    P.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z) =
      passRightAct (R.regAlgebra laws) P z * P.cinv := by
  unfold passRightAct
  rw [Matrix.mul_assoc, P.c_cinv, Matrix.mul_one]

private alias onFirst_zero_aux := SymPlGH.Evaluation.Odd.Record.onFirst_zero'

private theorem onSecond_zero_aux {Y Y' V' : Type} [DecidableEq Y] :
    onSecond Y (0 : Matrix (R.Reg × V') (R.Reg × Y') L.K) = 0 := by
  ext ⟨y, p⟩ ⟨y', q⟩
  simp [onSecond]

private theorem onSecond_sum_aux {Y Y' V' : Type} [DecidableEq Y] {ι : Type} (s : Finset ι)
    (S : ι → Matrix (R.Reg × V') (R.Reg × Y') L.K) :
    onSecond Y (∑ i ∈ s, S i) = ∑ i ∈ s, onSecond Y (S i) := by
  ext p q
  simp only [onSecond, Matrix.of_apply, Matrix.sum_apply]
  split_ifs <;> simp

variable (M : MoritaLines R laws)

/-- **The two arms of a tensor product at a nonzero right column** (the tensor rule at two lifts): the right arm has a
nonzero right column at the same block, and the left arm a nonzero right column at a block `d` with a nonzero part of
the output word of the right arm between `d` and the block. -/
theorem tensor_rightCol_arms {Y Y' V V' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] (PF PB : RefPassage R.Reg Y L.K)
    (Pu' : RefPassage R.Reg Y' L.K)
    (Pv' : RefPassage R.Reg V' L.K) (Zt : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K)
    (Xt : Matrix (R.Reg × V') ((R.Reg × R.Reg) × Y') L.K)
    (hX : RightLin (R.regAlgebra laws) Pu' Pv' (atUnit (R.regAlgebra laws) Xt)) (c : Fin M.blocks)
    (h : tensorConjAt (R.regAlgebra laws) PF PB Zt Xt *
      passRightAct (R.regAlgebra laws) (PF.cable Pu') (M.blockUnit c) ≠ 0) :
    atUnit (R.regAlgebra laws) Xt * passRightAct (R.regAlgebra laws) Pu' (M.blockUnit c) ≠ 0 ∧
      ∃ d, atUnit (R.regAlgebra laws) Zt * passRightAct (R.regAlgebra laws) PB (M.blockUnit d) ≠ 0 ∧
        M.blockPart Pv' d c ≠ 0 := by
  set T₀ := atUnit (R.regAlgebra laws) Zt * PB.cinv with hT₀
  set Xu := atUnit (R.regAlgebra laws) Xt with hXu
  set R' := passRightAct (R.regAlgebra laws) Pu' (M.blockUnit c) with hR'
  have hprod : tensorConjAt (R.regAlgebra laws) PF PB Zt Xt *
      passRightAct (R.regAlgebra laws) (PF.cable Pu') (M.blockUnit c) =
      onFirst T₀ V' * onSecond Y (Xu * R') * passFirst PF Y' := by
    rw [tensorConjAt_eq, rightAct_cable_eq]
    calc onFirst T₀ V' * onSecond Y Xu * passFirst PF Y' *
          (passFirstInv PF Y' * onSecond Y R' * passFirst PF Y')
          = onFirst T₀ V' * onSecond Y Xu * (passFirst PF Y' * passFirstInv PF Y') * onSecond Y R' *
              passFirst PF Y' := by simp only [Matrix.mul_assoc]
      _ = onFirst T₀ V' * onSecond Y (Xu * R') * passFirst PF Y' := by
            rw [passFirst_mul_inv, Matrix.mul_one, Matrix.mul_assoc (onFirst T₀ V'), onSecond_mul]
  rw [hprod] at h
  refine ⟨fun h0 => h (by rw [h0, onSecond_zero_aux, Matrix.mul_zero, Matrix.zero_mul]), ?_⟩
  by_contra hno
  apply h
  have hsplit : Xu * R' =
      ∑ d, (leftMulR (R.regAlgebra laws) (M.blockUnit d) ⊗ₖ (1 : Matrix V' V' L.K)) * (Xu * R') := by
    rw [← Matrix.sum_mul, ← sum_kronecker', M.sum_leftMulR_blockUnit, Matrix.one_kronecker_one, Matrix.one_mul]
  rw [hsplit, onSecond_sum_aux, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases hd : atUnit (R.regAlgebra laws) Zt * passRightAct (R.regAlgebra laws) PB (M.blockUnit d) = 0
  · have hT : T₀ * ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) (M.blockUnit d)) =
        atUnit (R.regAlgebra laws) Zt * passRightAct (R.regAlgebra laws) PB (M.blockUnit d) * PB.cinv := by
      rw [hT₀, Matrix.mul_assoc, cinv_mul_one_kron_rightMul, Matrix.mul_assoc]
    rw [← onSecond_mul, ← Matrix.mul_assoc (onFirst T₀ V'), onFirst_mul_onSecond_kron, M.leftMulR_blockUnit, hT,
      hd, Matrix.zero_mul, onFirst_zero_aux, Matrix.zero_mul, Matrix.zero_mul]
  · have hb : M.blockPart Pv' d c = 0 := by
      by_contra hb
      exact hno ⟨d, hd, hb⟩
    have hz : (leftMulR (R.regAlgebra laws) (M.blockUnit d) ⊗ₖ (1 : Matrix V' V' L.K)) * (Xu * R') = 0 := by
      rw [hX (M.blockUnit c), ← Matrix.mul_assoc]
      change M.blockPart Pv' d c * Xu = 0
      rw [hb, Matrix.zero_mul]
    rw [hz, onSecond_zero_aux, Matrix.mul_zero, Matrix.zero_mul]

end Arms

/-! ## The descent through the lifted term -/

variable {n : ℕ} {H : Type} [Group H]

namespace LiftedLetters

variable (T : LiftedLetters R n H) (M : MoritaLines R laws) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) {act : H → R.Perms → R.Perms} (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The value at the unit of the term with twisted resolutions** is the value at the unit `unitL`. -/
theorem twX_eq_unitL (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) :
    twX R laws T mat A readers (T.liftedReader readers hreaders) ρ e ℓ =
      T.unitL laws mat A readers hreaders ρ e ℓ := by
  unfold twX twTerm
  rw [T.liftTerm_eq_leftExtend readers hreaders ρ e ℓ, atUnit_leftExtend]

/-- **The record of a closed expression is the root reading of the left extension of its value at the unit.** -/
theorem twRecord_eq_readRoot (E : Expr S [] []) (ℓ : Expr.Labels R.Perms readers E) :
    twRecord R laws T mat A readers (T.liftedReader readers hreaders) E ℓ =
      Expr.readRoot R.comul R.root R.reading
        (leftExtend (R.regAlgebra laws) (T.unitL laws mat A readers hreaders 1 E ℓ)) := by
  unfold twRecord twTerm
  rw [T.liftTerm_eq_leftExtend readers hreaders 1 E ℓ]

/-- The right action of a concatenated word at a lift is the reindexed right action of the cable of its two parts. -/
theorem passRightAct_wordPassageAt_append (u u' : List (Fin n)) (l : H) (z : R.Reg → L.K) :
    passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) (u ++ u') l) z =
      (passRightAct (R.regAlgebra laws) ((wordPassageAt T.σ (T.passage laws) u l).cable
        (wordPassageAt T.σ (T.passage laws) u' (wordPerm T.σ u * l))) z).submatrix
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim u u'))
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim u u')) :=
  passRightAct_reindex (R.regAlgebra laws) _ _ (appendEquiv T.dim u u')
    (wordPassageAt_append_c T.σ (T.passage laws) u u' l _ rfl)
    (wordPassageAt_append_cinv T.σ (T.passage laws) u u' l _ rfl) z

variable {T M mat A readers hreaders}

/-- **A coupon with a nonzero right column at a block** has a nonzero column at the first matrix unit of a block `c'`
of its input reference with a nonzero part of its input word between `c'` and the block. -/
theorem coupon_rightCol (hA : TwistLaws R A act) (ρ : H) (k : Fin S.coupons) (g : R.Perms) (c : Fin M.blocks)
    (h : T.unitL laws mat A readers hreaders ρ (Expr.coupon k) g *
      passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) (S.input k) (leftLift T.σ (S.input k) ρ))
        (M.blockUnit c) ≠ 0) :
    ∃ c', M.blockPart (wordPassageAt T.σ (T.passage laws) (S.input k) (leftLift T.σ (S.input k) ρ)) c' c ≠ 0 ∧
      twColumnNonzero R laws T mat A readers (T.liftedReader readers hreaders) M k ρ g c' := by
  set P := wordPassageAt T.σ (T.passage laws) (S.input k) (leftLift T.σ (S.input k) ρ) with hP
  set X := T.unitL laws mat A readers hreaders ρ (Expr.coupon (S := S) k) g with hXdef
  have hsplit : X * passRightAct (R.regAlgebra laws) P (M.blockUnit c) = ∑ c', X * M.blockPart P c' c := by
    unfold MoritaLines.blockPart
    rw [← Matrix.mul_sum, ← Matrix.sum_mul, ← sum_kronecker', M.sum_leftMulR_blockUnit, Matrix.one_kronecker_one,
      Matrix.one_mul]
  rw [hsplit] at h
  obtain ⟨c', -, hc'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨c', fun h0 => hc' (by rw [h0, Matrix.mul_zero]), ?_⟩
  -- the column at the whole block `c'` is nonzero
  have hcol : X * (leftMulR (R.regAlgebra laws) (M.blockUnit c') ⊗ₖ
      (1 : Matrix (WordIdx T.dim (S.input k)) (WordIdx T.dim (S.input k)) L.K)) ≠ 0 := by
    intro h0
    apply hc'
    unfold MoritaLines.blockPart
    rw [← Matrix.mul_assoc, h0, Matrix.zero_mul]
  -- the twisted left-linearity moves the column to the first matrix unit
  have htw := T.unitL_twistedBy (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ
    (Expr.coupon (S := S) k) g
  unfold twColumnNonzero
  rw [T.twX_eq_unitL mat A readers hreaders, ← R.leftMulR_eq laws]
  intro h00
  apply hcol
  have hsize := M.size_pos c'
  have hk : ∀ a b : Matrix R.Reg R.Reg L.K, (a * b) ⊗ₖ
      (1 : Matrix (WordIdx T.dim (S.input k)) (WordIdx T.dim (S.input k)) L.K) =
      (a ⊗ₖ (1 : Matrix (WordIdx T.dim (S.input k)) (WordIdx T.dim (S.input k)) L.K)) *
        (b ⊗ₖ (1 : Matrix (WordIdx T.dim (S.input k)) (WordIdx T.dim (S.input k)) L.K)) := by
    intro a b
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hjj : ∀ j : Fin (M.size c'), X * (leftMulR (R.regAlgebra laws) (M.unit c' j j) ⊗ₖ
      (1 : Matrix (WordIdx T.dim (S.input k)) (WordIdx T.dim (S.input k)) L.K)) = 0 := by
    intro j
    have e1 : M.unit c' j j = R.prod (R.prod (M.unit c' j ⟨0, hsize⟩) (M.unit c' ⟨0, hsize⟩ ⟨0, hsize⟩))
        (M.unit c' ⟨0, hsize⟩ j) := by
      rw [M.unit_mul, dite_eq_left rfl, ite_eq_left rfl, M.unit_mul, dite_eq_left rfl, ite_eq_left rfl]
    rw [e1, R.leftMulR_prod laws, R.leftMulR_prod laws, hk, hk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, htw,
      Matrix.mul_assoc _ X, h00, Matrix.mul_zero, Matrix.zero_mul]
  unfold MoritaLines.blockUnit
  rw [R.leftMulR_finsum laws, sum_kronecker', Matrix.mul_sum]
  exact Finset.sum_eq_zero fun j _ => hjj j

/-- **A composite with a nonzero right column** has nonzero right columns of both factors at the same block. -/
theorem comp_rightCol (hA : TwistLaws R A act) (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels R.Perms readers (Expr.comp f g)) (c : Fin M.blocks)
    (h : T.unitL laws mat A readers hreaders ρ (Expr.comp f g) ℓ *
      passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ)) (M.blockUnit c) ≠ 0) :
    T.unitL laws mat A readers hreaders ρ f ℓ.2.1 *
        passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ)) (M.blockUnit c) ≠
          0 ∧
      T.unitL laws mat A readers hreaders ρ g ℓ.2.2 *
        passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v ρ)) (M.blockUnit c) ≠
          0 := by
  obtain ⟨k₀, ℓf, ℓg⟩ := ℓ
  rw [T.unitL_comp_ite hA ρ f g k₀ ℓf ℓg] at h
  split_ifs at h with hc
  · refine ⟨fun h0 => h (by rw [Matrix.mul_assoc, h0, Matrix.mul_zero]), fun h0 => h ?_⟩
    rw [Matrix.mul_assoc, T.unitL_rightLin hA ρ f ℓf, ← Matrix.mul_assoc, h0, Matrix.zero_mul]
  · exact absurd (Matrix.zero_mul _) h

/-- **A tensor product with a nonzero right column**: the right arm has a nonzero right column at the same block, and
the left arm a nonzero right column at a block with a nonzero part of the output word of the right arm between it and
the block. -/
theorem tensor_rightCol (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g)) (c : Fin M.blocks)
    (h : T.unitL laws mat A readers hreaders ρ (Expr.tensor f g) ℓ *
      passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) (u ++ u') (leftLift T.σ (u ++ u') ρ))
        (M.blockUnit c) ≠ 0) :
    T.unitL laws mat A readers hreaders ρ g ℓ.2.2 *
        passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u' (leftLift T.σ u' ρ))
          (M.blockUnit c) ≠ 0 ∧
      ∃ d, T.unitL laws mat A readers hreaders (leftLift T.σ v' ρ) f ℓ.2.1 *
          passRightAct (R.regAlgebra laws)
            (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ))) (M.blockUnit d) ≠ 0 ∧
        M.blockPart (wordPassageAt T.σ (T.passage laws) v' (leftLift T.σ v' ρ)) d c ≠ 0 := by
  obtain ⟨k₀, ℓf, ℓg⟩ := ℓ
  rw [T.unitL_tensor_ite hA hT ρ f g k₀ ℓf ℓg] at h
  split_ifs at h with hc
  · rw [T.passRightAct_wordPassageAt_append u u' (leftLift T.σ (u ++ u') ρ) (M.blockUnit c),
      wordPerm_mul_leftLift_append, Matrix.submatrix_mul_equiv] at h
    have h' : tensorConjAt (R.regAlgebra laws)
        (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ))
        (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)))
        (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (fun t g => R.conjResolution (A t) g)
          readers (T.liftedReader readers hreaders) (leftLift T.σ v' ρ) f ℓf)
        (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (fun t g => R.conjResolution (A t) g)
          readers (T.liftedReader readers hreaders) ρ g ℓg) *
        passRightAct (R.regAlgebra laws) ((wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ)).cable
          (wordPassageAt T.σ (T.passage laws) u' (leftLift T.σ u' ρ))) (M.blockUnit c) ≠ 0 := by
      intro h0
      apply h
      rw [h0]
      ext p q
      simp
    exact tensor_rightCol_arms M _ _ _ _ _ _ (T.unitL_rightLin hA ρ g ℓg) c h'
  · exact absurd (Matrix.zero_mul _) h

/-- **The descent of the permitted lists** (Section 14): when the value at the unit of an expression at the lift of
a class has a nonzero right column at a block of the class, the label of every coupon of the expression lies in the
permitted lists of the coupon at the class of its node. -/
theorem permitted_of_rightCol (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (β : T.ExtClass M) (ℓ : Expr.Labels R.Perms readers e),
      (∃ c ∈ β.blocks, T.unitL laws mat A readers hreaders β.lift e ℓ *
          passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u β.lift))
            (M.blockUnit c) ≠ 0) →
      ∀ (j : ℕ) (k : Fin S.coupons), Expr.coordCoupon e j = some k →
        ∃ g, Expr.coordPerm e ℓ j = some g ∧
          g ∈ T.permitted M mat A readers (T.liftedReader readers hreaders) k (T.nodeClass M e β j)
  | _, _, .coupon k', β, g, ⟨c, hc, h⟩, 0, k, hk => by
      simp only [Expr.coordCoupon, Option.some.injEq] at hk
      subst hk
      refine ⟨g, rfl, ?_⟩
      obtain ⟨c', hpart, hcol⟩ := coupon_rightCol hA β.lift k' g c h
      refine ⟨c', ?_, hcol⟩
      exact (ExtClass.mem_blocks_word (S.input k') β c').mpr
        ⟨c, hc, T.wordLinks_of_blockPart M (S.input k') β.lift c' c hpart⟩
  | _, _, .coupon _, _, _, _, _ + 1, _, hk => by simp [Expr.coordCoupon] at hk
  | _, _, .id _, _, _, _, _, _, hk => by simp [Expr.coordCoupon] at hk
  | _, _, .read _, _, _, _, _, _, hk => by simp [Expr.coordCoupon] at hk
  | _, _, .comp _ _, _, _, _, 0, _, hk => by simp [Expr.coordCoupon] at hk
  | _, _, .comp f g, β, ℓ, ⟨c, hc, h⟩, j + 1, k, hk => by
      obtain ⟨hf, hg⟩ := comp_rightCol hA β.lift f g ℓ c h
      simp only [Expr.coordCoupon] at hk
      simp only [Expr.coordPerm, nodeClass]
      split_ifs at hk ⊢ with hj
      · exact permitted_of_rightCol hA hT f β ℓ.2.1 ⟨c, hc, hf⟩ j k hk
      · exact permitted_of_rightCol hA hT g β ℓ.2.2 ⟨c, hc, hg⟩ (j - Expr.arity f) k hk
  | _, _, .tensor _ _, _, _, _, 0, _, hk => by simp [Expr.coordCoupon] at hk
  | _, _, .tensor (v' := v') f g, β, ℓ, ⟨c, hc, h⟩, j + 1, k, hk => by
      obtain ⟨hg, d, hf, hpart⟩ := tensor_rightCol hA hT β.lift f g ℓ c h
      simp only [Expr.coordCoupon] at hk
      simp only [Expr.coordPerm, nodeClass]
      split_ifs at hk ⊢ with hj
      · refine permitted_of_rightCol hA hT f (ExtClass.word v' β) ℓ.2.1 ⟨d, ?_, ?_⟩ j k hk
        · exact (ExtClass.mem_blocks_word v' β d).mpr ⟨c, hc, T.wordLinks_of_blockPart M v' β.lift d c hpart⟩
        · rw [ExtClass.lift_word]
          exact hf
      · exact permitted_of_rightCol hA hT g β ℓ.2.2 ⟨c, hc, hg⟩ (j - Expr.arity f) k hk

/-- **The path argument** (Section 14): at a labelling of a closed expression with a
nonzero record, the label of every coupon lies in the permitted lists of the coupon at the class of its node. -/
theorem permitted_of_twRecord (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (E : Expr S [] [])
    (ℓ : Expr.Labels R.Perms readers E)
    (h : twRecord R laws T mat A readers (T.liftedReader readers hreaders) E ℓ ≠ 0) (j : ℕ) (k : Fin S.coupons)
    (hk : Expr.coordCoupon E j = some k) :
    ∃ g, Expr.coordPerm E ℓ j = some g ∧
      g ∈ T.permitted M mat A readers (T.liftedReader readers hreaders) k (T.nodeClassAt M E j) := by
  rw [T.twRecord_eq_readRoot mat A readers hreaders] at h
  have hcol := M.blockUnit_ne_zero_of_readRoot _ (T.unitL_rightLin hA 1 E ℓ) h
  exact permitted_of_rightCol hA hT E (ExtClass.root T M) ℓ
    ⟨M.readingBlock, Finset.mem_singleton_self _, hcol⟩ j k hk

end LiftedLetters

/-! ## Every class has a block -/

namespace MoritaLines

variable (M : MoritaLines R laws)

/-- The central projection of a block is nonzero. -/
theorem blockUnit_ne_zero (c : Fin M.blocks) : M.blockUnit c ≠ 0 := by
  intro h
  have e := M.blockUnit_prod_unit c c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩
  rw [h, ite_eq_left rfl] at e
  have hz : R.prod (0 : R.Reg → L.K) (M.unit c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩) = 0 := by
    funext i
    simp [RecordDatum.prod]
  exact M.unit_ne c _ _ (e.symm.trans hz)

/-- **The right action of a central projection on a letter of positive dimension is nonzero.** -/
theorem passRightAct_blockUnit_ne_zero (x : Fin R.letters) (hx : 0 < R.letterDim x) (c : Fin M.blocks) :
    passRightAct (R.regAlgebra laws) (R.refPassage laws x) (M.blockUnit c) ≠ 0 := by
  intro h
  have hR : rightMulR (R.regAlgebra laws) (M.blockUnit c) ≠ 0 := by
    intro h0
    apply M.blockUnit_ne_zero c
    have e : rightMulR (R.regAlgebra laws) (M.blockUnit c) *ᵥ R.unit = M.blockUnit c := by
      rw [R.rightMulR_eq laws, ← R.prod_eq_rightMul_mulVec, R.prod_unit_left' laws]
    rw [← e, h0, Matrix.zero_mulVec]
  apply hR
  have h1 : (1 : Matrix (Fin (R.letterDim x)) (Fin (R.letterDim x)) L.K) ⊗ₖ
      rightMulR (R.regAlgebra laws) (M.blockUnit c) = 0 := by
    have e : (1 : Matrix (Fin (R.letterDim x)) (Fin (R.letterDim x)) L.K) ⊗ₖ
        rightMulR (R.regAlgebra laws) (M.blockUnit c) =
        (R.refPassage laws x).c * passRightAct (R.regAlgebra laws) (R.refPassage laws x) (M.blockUnit c) *
          (R.refPassage laws x).cinv := by
      unfold passRightAct
      simp only [← Matrix.mul_assoc, (R.refPassage laws x).c_cinv, Matrix.one_mul]
      rw [Matrix.mul_assoc, (R.refPassage laws x).c_cinv, Matrix.mul_one]
    rw [e, h, Matrix.mul_zero, Matrix.zero_mul]
  ext s t
  have := congrFun (congrFun h1 (⟨0, hx⟩, s)) (⟨0, hx⟩, t)
  simpa [Matrix.kroneckerMap_apply] using this

/-- **Every right block of a letter of positive dimension has a left block joined to it.** -/
theorem exists_letterLinks (x : Fin R.letters) (hx : 0 < R.letterDim x) (c : Fin M.blocks) :
    ∃ b, M.letterLinks x b c := by
  have h := M.passRightAct_blockUnit_ne_zero x hx c
  have hsplit : passRightAct (R.regAlgebra laws) (R.refPassage laws x) (M.blockUnit c) =
      ∑ b, M.blockPart (R.refPassage laws x) b c := by
    unfold blockPart
    rw [← Matrix.sum_mul, ← sum_kronecker', M.sum_leftMulR_blockUnit, Matrix.one_kronecker_one, Matrix.one_mul]
  rw [hsplit] at h
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨b, M.letterLinks_of_blockPart x b c hb⟩

end MoritaLines

namespace LiftedLetters

variable {T : LiftedLetters R n H} {M : MoritaLines R laws}

/-- **Every class of `C_0` has a block** when every letter has a positive dimension (Section 14: every block has
neighbours in either direction by freeness on both sides). -/
theorem ExtClass.blocks_nonempty (hdim : ∀ a, 0 < T.dim a) (β : T.ExtClass M) : β.blocks.Nonempty := by
  obtain ⟨l, B, hr⟩ := β
  suffices key : ∀ p : H × Finset (Fin M.blocks), T.ExtReach M p → p.2.Nonempty from key (l, B) hr
  intro p hp
  induction hp with
  | root => exact Finset.singleton_nonempty _
  | @step a q hβ ih =>
      obtain ⟨c, hc⟩ := ih
      have hx : 0 < R.letterDim (T.lo (leftLift T.σ [a] q.1) a) := by
        rw [T.dim_lo]
        exact hdim a
      obtain ⟨b, hb⟩ := M.exists_letterLinks _ hx c
      exact ⟨b, (T.mem_stepBlocks M a q.1 q.2 b).mpr ⟨c, hc, hb⟩⟩

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
