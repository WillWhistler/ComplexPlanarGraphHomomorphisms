module

public import SymPlGH.Evaluation.Odd.Record.PermittedTest
public import SymPlGH.Evaluation.Odd.Record.PermittedPath
public import SymPlGH.Evaluation.Odd.Record.LoopTransportWords
public import SymPlGH.Evaluation.Odd.Record.LoopTransportCodes

/-!
# The test of the permitted lists of a coupon at a class

Section 14 (the slot tests are inserted at `f` and glued to the mirror, the input port closed by its right cup
and adjoint; at a right block the result is a squared norm, positive exactly when the column is nonzero; from any pair
`p` in `C_0` a walk to a block of `B_f` is chosen, and the tests are enclosed in the loops of this
word). At one step each nonzero block of the carrier contributes a strictly positive weight, so the supports are the
required unions over `B_f`; the kernel test of a state is read in the labelled frame of Section 14.

The test of the coupon `k` at a class `β` of `C_0`: the class `γ = word (input k) β` is reached from the exterior class
by a word `W`; the kernel test of the bent coupon (`Expr.bentE`) is enclosed in the unselected loops of `W`:
`testE := loopU W (kernelE (bentE k))`. Its record, at the labels with the edges of the mirrors reversed, is nonzero
only when the list of the first copy of the coupon is permitted at `β` (the loops and the composites of the kernel test
carry a nonzero reading to a nonzero column of the first copy at a block of `γ`, `twColumnNonzero_of_bentE`), and at
every permitted list there is a nonzero record (the loops weigh the kernels at the blocks of `γ` with nonnegative
weights, positive exactly at the blocks of `γ`, and the kernel at a block is a nonnegative real, positive exactly when
the column of the bent coupon is nonzero there, `bentE_col_iff`).

* `wordPerm_dualRev`, `leftLift_bent`, `dualRev_dualRev`: the dual word inverts the permutation, so the bent coupon
  sits at the lift of the class `β`;
* `Expr.encode_twInvAt_getElem?`: the reversal of the masked edges keeps the codes at the unmasked coordinates;
* `LiftedLetters.twRecord_eq_twReadAt`: the record of a closed expression with the list `1` at its root is its reading
  at the block of the reading;
* `LiftedLetters.rightCol_of_twReadAt`: a nonzero reading of a closed expression at a block is a nonzero column there;
* `LiftedLetters.rightCol_of_kernelE`: a nonzero column of the kernel test is a nonzero column of its first copy;
* `LoopCaps.permTestE`, `LoopCaps.permTestMask`, `LoopCaps.permTestCoord`: the test, its mask (the mirrors of the
  kernel test) and the coordinate of the coupon of the first copy;
* `LoopCaps.mem_permitted_of_permTest`, `LoopCaps.exists_permTest_of_mem_permitted`: **the lists at that coordinate of
  the nonzero records of the test are exactly the permitted lists of the coupon at `β`**;
* `LoopCaps.permitted_preserved`: **when the record of the test is zero or a scaled member of a closed family, every
  operation preserving the supports of the members preserves the slot blocks of the permitted lists**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker ComplexOrder

/-! ## The dual word and the lift of the bent coupon -/

section Dual

variable {n : ℕ} {H : Type} [Group H] (σ : Fin n → H) (dual : Fin n → Fin n)

/-- **The reversed dual word inverts the permutation** when every letter and its dual have inverse permutations. -/
theorem wordPerm_dualRev (hσ : ∀ a, σ a * σ (dual a) = 1) :
    ∀ w : List (Fin n), wordPerm σ (dualRev dual w) = (wordPerm σ w)⁻¹
  | [] => by simp [dualRev]
  | a :: w => by
      rw [dualRev, wordPerm_append, wordPerm_dualRev hσ w, wordPerm_cons, wordPerm_cons, wordPerm_nil, one_mul,
        _root_.mul_inv_rev, eq_inv_of_mul_eq_one_right (hσ a)]

/-- **The bent coupon sits at the lift of the right end of its input word**: `leftLift w (leftLift wᵛ ρ) = ρ`. -/
theorem leftLift_bent (hσ : ∀ a, σ a * σ (dual a) = 1) (w : List (Fin n)) (ρ : H) :
    leftLift σ w (leftLift σ (dualRev dual w) ρ) = ρ := by
  rw [← leftLift_append, leftLift, wordPerm_append, wordPerm_dualRev σ dual hσ w, inv_mul_cancel, inv_one, one_mul]

/-- **The reversed dual word of an involution is an involution.** -/
theorem dualRev_dualRev (hdd : ∀ a, dual (dual a) = a) (w : List (Fin n)) : dualRev dual (dualRev dual w) = w := by
  rw [dualRev_eq, dualRev_eq, List.map_reverse, List.map_map, List.map_reverse, List.reverse_reverse]
  exact List.map_id'' hdd w

end Dual

/-! ## The codes at the unmasked coordinates -/

namespace Expr

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {G : Type} [Group G] {readers : Fin n → ℕ} {d : ℕ}

/-- **The reversal of the masked edges keeps the codes at the unmasked coordinates.** -/
theorem encode_twInvAt_getElem? (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) (σ : Fin n → H) (act : H → G → G) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (m : ℕ → Bool) (ℓ : Labels G readers e) (j : ℕ), m j = false →
      (encode code hr e (twInvAt σ act ρ e m ℓ))[j]? = (encode code hr e ℓ)[j]?
  | _, _, _, coupon _, _, _, 0, h => by simp [twInvAt, encode, twInvIf, h]
  | _, _, _, coupon _, _, _, _ + 1, _ => by simp [encode]
  | _, _, _, id _, _, _, 0, h => by simp [twInvAt, encode, twInvIf, h]
  | _, _, _, id _, _, _, _ + 1, _ => by simp [encode]
  | _, _, _, read _, _, _, 0, h => by simp [twInvAt, encode, twInvIf, h]
  | _, _, _, read _, _, _, _ + 1, _ => by simp [twInvAt, encode]
  | _, _, _, comp _ _, _, _, 0, h => by simp [twInvAt, encode, twInvIf, h]
  | ρ, _, _, comp f g, m, ℓ, j + 1, h => by
      simp only [twInvAt, encode, List.getElem?_cons_succ]
      by_cases hj : j < arity f
      · rw [List.getElem?_append_left (by rw [length_encode]; exact hj),
          List.getElem?_append_left (by rw [length_encode]; exact hj)]
        exact encode_twInvAt_getElem? code hr σ act ρ f _ ℓ.2.1 j (by rw [Nat.add_comm]; exact h)
      · rw [List.getElem?_append_right (by rw [length_encode]; omega),
          List.getElem?_append_right (by rw [length_encode]; omega), length_encode, length_encode]
        exact encode_twInvAt_getElem? code hr σ act ρ g _ ℓ.2.2 (j - arity f)
          (by rw [show 1 + arity f + (j - arity f) = j + 1 by omega]; exact h)
  | _, _, _, tensor _ _, _, _, 0, h => by simp [twInvAt, encode, twInvIf, h]
  | ρ, _, _, tensor (v' := v') f g, m, ℓ, j + 1, h => by
      simp only [twInvAt, encode, List.getElem?_cons_succ]
      by_cases hj : j < arity f
      · rw [List.getElem?_append_left (by rw [length_encode]; exact hj),
          List.getElem?_append_left (by rw [length_encode]; exact hj)]
        exact encode_twInvAt_getElem? code hr σ act (leftLift σ v' ρ) f _ ℓ.2.1 j (by rw [Nat.add_comm]; exact h)
      · rw [List.getElem?_append_right (by rw [length_encode]; omega),
          List.getElem?_append_right (by rw [length_encode]; omega), length_encode, length_encode]
        exact encode_twInvAt_getElem? code hr σ act ρ g _ ℓ.2.2 (j - arity f)
          (by rw [show 1 + arity f + (j - arity f) = j + 1 by omega]; exact h)

/-- The codes of a labelling with reversed masked edges at an unmasked coordinate. -/
theorem codeTuple_twInvAt (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) (σ : Fin n → H) (act : H → G → G) (ρ : H)
    (e : Expr S [] []) (m : ℕ → Bool) (ℓ : Labels G readers e) (j : Fin (arity e)) (h : m j = false) :
    codeTuple code hr e (twInvAt σ act ρ e m ℓ) j = codeTuple code hr e ℓ j := by
  have h1 := encode_twInvAt_getElem? code hr σ act ρ e m ℓ j h
  have hl1 : j.val < (encode code hr e (twInvAt σ act ρ e m ℓ)).length := by rw [length_encode]; exact j.isLt
  have hl2 : j.val < (encode code hr e ℓ).length := by rw [length_encode]; exact j.isLt
  rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2] at h1
  simp only [codeTuple, List.get_eq_getElem]
  exact Option.some.inj h1

/-- The bent coupon has four nodes besides those of its cups. -/
theorem arity_bentE (dual : Fin n → Fin n) (cupL : ∀ a, Expr S [] [dual a, a]) (k : Fin S.coupons)
    (w : List (Fin n)) (hw : dualRev dual w = S.input k) :
    arity (bentE dual cupL k w hw) = arity (Bend.cupW dual cupL w) + 4 := by
  simp only [arity, arity_couponCast]
  omega

omit [Group G] in
/-- The code of a composite at a coordinate of its first map. -/
theorem encode_comp_getElem?_left (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) {u v w : List (Fin n)}
    (f : Expr S u v) (g : Expr S v w) (ℓ : Labels G readers (comp f g)) (j : ℕ) (hj : j < arity f) :
    (encode code hr (comp f g) ℓ)[j + 1]? = (encode code hr f ℓ.2.1)[j]? := by
  simp only [encode, List.getElem?_cons_succ]
  exact List.getElem?_append_left (by rw [length_encode]; exact hj)

omit [Group G] in
/-- The code of a composite at a coordinate of its second map. -/
theorem encode_comp_getElem?_right (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) {u v w : List (Fin n)}
    (f : Expr S u v) (g : Expr S v w) (ℓ : Labels G readers (comp f g)) (j : ℕ) (hj : arity f ≤ j) :
    (encode code hr (comp f g) ℓ)[j + 1]? = (encode code hr g ℓ.2.2)[j - arity f]? := by
  simp only [encode, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [length_encode]; exact hj), length_encode]

omit [Group G] in
/-- The code of a tensor product at a coordinate of its first arm. -/
theorem encode_tensor_getElem?_left (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) {u v u' v' : List (Fin n)}
    (f : Expr S u v) (g : Expr S u' v') (ℓ : Labels G readers (tensor f g)) (j : ℕ) (hj : j < arity f) :
    (encode code hr (tensor f g) ℓ)[j + 1]? = (encode code hr f ℓ.2.1)[j]? := by
  simp only [encode, List.getElem?_cons_succ]
  exact List.getElem?_append_left (by rw [length_encode]; exact hj)

end Expr

/-! ## Readings and columns of closed expressions -/

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} (M : MoritaLines R laws)

/-- **The record of a closed expression with the list `1` at its root is its reading at the block of the reading**
(Section 14: the reading at the character of the root pair). -/
theorem twRecord_eq_twReadAt (hA : TwistLaws R A act) (E : Expr S [] []) (ℓ : Expr.Labels R.Perms readers E)
    (htop : Expr.top E ℓ = 1) :
    twRecord R laws T mat A readers (T.liftedReader readers hreaders) E ℓ =
      twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M M.readingBlock 1 E ℓ := by
  have hz := LoopCaps.isCentral_twValue (T := T) (laws := laws) (mat := mat) (hreaders := hreaders) hA 1 E ℓ htop
  have hz' : R.IsCentral (fun s => (T.unitL laws mat A readers hreaders 1 E ℓ *ᵥ R.unitVec) (s, ())) := hz
  rw [T.twRecord_eq_readRoot mat A readers hreaders E ℓ]
  refine (RecordDatum.readRoot_leftExtend laws (T.unitL laws mat A readers hreaders 1 E ℓ)
    (T.unitL_rightLin hA 1 E ℓ)).trans ?_
  rw [RecordDatum.rootWeight_sum laws, R.centralExpect_of_isCentral laws _ hz']
  have hread := laws.reading_mul _ R.root hz' laws.root_central
  rw [laws.reading_root, mul_one] at hread
  change R.readOf _ = R.readOf _ at hread
  exact hread.trans (M.readOf_of_central M.readOf_readingBlock hz')

/-- **A nonzero reading of a closed expression at a block is a nonzero column there**: the value is the left
multiplication by its value at the unit, and the coordinate at the first matrix unit of a block only sees the part of
the value in that block. -/
theorem rightCol_of_twReadAt (hA : TwistLaws R A act) (ρ : H) (D : Expr S [] [])
    (ℓ : Expr.Labels R.Perms readers D) (c : Fin M.blocks)
    (h : twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c ρ D ℓ ≠ 0) :
    T.unitL laws mat A readers hreaders ρ D ℓ *
      passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (M.blockUnit c) ≠ 0 := by
  set v := twValue R laws T mat A readers (T.liftedReader readers hreaders) ρ D ℓ with hv
  intro h0
  apply h
  -- the value times the central projection of the block vanishes
  have hvz : R.prod v (M.blockUnit c) = 0 := by
    have h1 := congrArg (fun X => X *ᵥ twUnitVec (R := R) (T := T)) h0
    simp only [Matrix.zero_mulVec] at h1
    rw [← Matrix.mulVec_mulVec, MoritaLines.passRightAct_nil_mulVec (laws := laws)] at h1
    have hu : (fun t => twUnitVec (R := R) (T := T) (t, ())) = R.unit := rfl
    rw [hu, R.prod_unit_left' laws,
      LoopCaps.unitL_closed (T := T) (laws := laws) (mat := mat) (hreaders := hreaders) hA ρ D ℓ] at h1
    funext t
    have h2 := congrFun h1 (t, ())
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_unique,
      Pi.zero_apply, RecordDatum.leftMul_apply] at h2
    rw [Pi.zero_apply, ← h2]
    simp only [RecordDatum.prod, Finset.sum_mul]
    rw [Finset.sum_comm]
  -- so does the value times the first matrix unit of the block, and the coordinate vanishes
  have he : R.prod (M.blockUnit c) (M.corner c) = M.corner c := by
    rw [RecordDatum.IsCentral.prod_comm R (M.blockUnit_central c), M.unit_prod_blockUnit c c, ite_eq_left rfl]
  have hve : R.prod v (M.corner c) = 0 := by
    rw [← he, ← R.prod_assoc laws, hvz]
    funext i
    simp [RecordDatum.prod]
  have hs := M.corner_sandwich c v
  rw [R.prod_assoc laws, hve] at hs
  have h00 : R.prod (M.corner c) (0 : R.Reg → L.K) = 0 := by
    funext i
    simp [RecordDatum.prod]
  rw [h00] at hs
  rcases smul_eq_zero.mp hs.symm with h3 | h3
  · exact h3
  · exact absurd h3 (M.unit_ne c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩)

/-- The right action of the central projection of a block on the reference of a closed word is its left
multiplication. -/
theorem passRightAct_trivial_blockUnit (c : Fin M.blocks) :
    passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (M.blockUnit c) =
      leftMulR (R.regAlgebra laws) (M.blockUnit c) ⊗ₖ (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K) := by
  ext ⟨s, ⟨⟩⟩ ⟨t, ⟨⟩⟩
  rw [R.passRightAct_trivial laws, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, R.leftMulR_eq laws,
    M.blockUnit_central c]
  rfl

/-- **A nonzero column of the kernel test of a state is a nonzero column of its first copy** (the composites keep the
right column, `comp_rightCol`). -/
theorem rightCol_of_kernelE (hA : TwistLaws R A act) (Mr : LiftMirrors R T.dim S mat) (ρ : H) {w : List (Fin n)}
    (P : Expr S [] w) (hP : Mr.Good P) (ℓ : Expr.Labels R.Perms readers (Mr.kernelE P hP)) (c : Fin M.blocks)
    (h : T.unitL laws mat A readers hreaders ρ (Mr.kernelE P hP) ℓ *
      passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (M.blockUnit c) ≠ 0) :
    T.unitL laws mat A readers hreaders ρ P ℓ.2.1.2.1.2.1 *
      passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (M.blockUnit c) ≠ 0 :=
  (comp_rightCol hA ρ P (Mr.adjE P hP) _ c
    (comp_rightCol hA ρ _ P _ c (comp_rightCol hA ρ _ (Mr.adjE P hP) ℓ c h).1).1).1

end LiftedLetters

/-! ## The genuine cups of the loops bend the coupon -/

namespace LoopCaps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A)

/-- The genuine cups of the pair words are natural at every lift. -/
theorem forcedBy_cupE (a : Fin n) :
    SymPlGH.Record.Direct.ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k)
      (K.cupE a) := by
  have key : ∀ {u v : List (Fin n)} (hu : S.input (K.cup a) = u) (hv : S.output (K.cup a) = v),
      SymPlGH.Record.Direct.ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k)
        (Expr.couponCast (K.cup a) hu hv) := by
    intro u v hu hv
    subst hu hv
    exact K.cup_natural a
  exact key _ _

/-- The genuine cups of the pair words are untwisted. -/
theorem untwisted_cupE (a : Fin n) : Expr.Untwisted T.σ (K.cupE a) := by
  have key : ∀ {u v : List (Fin n)} (hu : S.input (K.cup a) = u) (hv : S.output (K.cup a) = v),
      wordPerm T.σ u = wordPerm T.σ v → Expr.Untwisted T.σ (Expr.couponCast (K.cup a) hu hv) := by
    intro u v hu hv h
    subst hu hv
    exact h
  exact key _ _ (by rw [K.wordPerm_pair a]; rfl)

/-- The genuine cups of the pair words pair the coordinates of equal values. -/
theorem value_cupE (a : Fin n) (y₁ : Fin (T.dim (K.dual a))) (y₂ : Fin (T.dim a)) :
    Expr.value T.dim mat (K.cupE a) (y₁, y₂, ()) () = if y₁ = Fin.cast (K.dim_dual a).symm y₂ then 1 else 0 := by
  have key : ∀ {u v : List (Fin n)} (hu : S.input (K.cup a) = u) (hv : S.output (K.cup a) = v)
      (N : Matrix (WordIdx T.dim v) (WordIdx T.dim u) L.K), HEq (mat (K.cup a)) N →
      Expr.value T.dim mat (Expr.couponCast (K.cup a) hu hv) = N := by
    intro u v hu hv N hN
    subst hu hv
    cases hN
    rfl
  rw [show K.cupE a = Expr.couponCast (K.cup a) (K.cup_input a) (K.cup_output a) from rfl,
    key _ _ _ (K.cup_mat a)]
  simp only [pairCup, Matrix.of_apply, Fin.ext_iff, Fin.val_cast]

variable (Mr : LiftMirrors R T.dim S mat)

/-- **The test of the permitted lists of a coupon** (Section 14): the kernel test of the bent coupon enclosed in the
unselected loops of a word. -/
abbrev permTestE (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (hP : Mr.Good (Expr.bentE K.dual K.cupE k w hw)) (W : List (Fin n)) : Expr S [] [] :=
  K.loopU W (Mr.kernelE (Expr.bentE K.dual K.cupE k w hw) hP)

/-- **The mask of the test of the permitted lists**: the mirrors of its kernel test. -/
abbrev permTestMask (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (hP : Mr.Good (Expr.bentE K.dual K.cupE k w hw)) (W : List (Fin n)) : ℕ → Bool :=
  loopM W (Mr.kernelE (Expr.bentE K.dual K.cupE k w hw) hP) (Mr.kernelMask (Expr.bentE K.dual K.cupE k w hw) hP)

/-- The coordinate of the coupon of the first copy of the bent coupon in its kernel test. -/
def permKernCoord (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (hP : Mr.Good (Expr.bentE K.dual K.cupE k w hw)) :
    Fin (Expr.arity (Mr.kernelE (Expr.bentE K.dual K.cupE k w hw) hP)) :=
  ⟨Expr.arity (Bend.cupW K.dual K.cupE w) + 2 + 3, by
    simp only [Expr.arity, Expr.arity_couponCast]
    omega⟩

/-- **The coordinate of the coupon of the first copy of the bent coupon in the test of the permitted lists.** -/
def permTestCoord (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (hP : Mr.Good (Expr.bentE K.dual K.cupE k w hw)) (W : List (Fin n)) :
    Fin (Expr.arity (K.permTestE Mr k w hw hP W)) :=
  ⟨posE W (K.permKernCoord Mr k w hw hP), by
    rw [K.arity_loopU]
    unfold posE
    have := (K.permKernCoord Mr k w hw hP).isLt
    omega⟩

end LoopCaps

/-! ## The coordinate of the coupon in the test -/

namespace LoopCaps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) (Mr : LiftMirrors R T.dim S mat)
  {readers : Fin n → ℕ}

/-- The code at the coupon of the first copy of the bent coupon in its kernel test is the code of its list. -/
theorem encode_kernelE_coupon {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d) (k : Fin S.coupons)
    (w : List (Fin n)) (hw : dualRev K.dual w = S.input k) (hP : Mr.Good (Expr.bentE K.dual K.cupE k w hw))
    (ℓ : Expr.Labels R.Perms readers (Mr.kernelE (Expr.bentE K.dual K.cupE k w hw) hP)) :
    (Expr.encode code hr (Mr.kernelE (Expr.bentE K.dual K.cupE k w hw) hP) ℓ)[
        Expr.arity (Bend.cupW K.dual K.cupE w) + 2 + 3]? =
      some (code (Expr.top (Expr.couponCast k hw.symm rfl) ℓ.2.1.2.1.2.1.2.2.2.1)) := by
  have ha := Expr.arity_bentE K.dual K.cupE k w hw
  set a := Expr.arity (Bend.cupW K.dual K.cupE w) with ha'
  rw [show a + 2 + 3 = (a + 4) + 1 by omega,
    Expr.encode_comp_getElem?_left code hr _ _ ℓ (a + 4) (by simp only [Expr.arity] at ha ⊢; omega),
    show a + 4 = (a + 3) + 1 by omega,
    Expr.encode_comp_getElem?_left code hr _ _ _ (a + 3) (by simp only [Expr.arity] at ha ⊢; omega),
    show a + 3 = (a + 2) + 1 by omega,
    Expr.encode_comp_getElem?_left code hr _ _ _ (a + 2) (by omega),
    show a + 2 = (a + 1) + 1 by omega,
    Expr.encode_comp_getElem?_right code hr _ _ _ (a + 1) (by omega),
    show a + 1 - a = 0 + 1 by omega,
    Expr.encode_tensor_getElem?_left code hr _ _ _ 0 (by simp only [Expr.arity_couponCast]; omega)]
  obtain ⟨g, hg⟩ := exists_couponCastLabel k hw.symm rfl ℓ.2.1.2.1.2.1.2.2.2.1
  rw [hg, Expr.encode_couponCast, Expr.top_couponCastLabel]
  rfl

/-- **The code at the coupon of the first copy in the test of the permitted lists**, at the labels of the loops. -/
theorem codeTuple_permTest {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d) (k : Fin S.coupons)
    (w : List (Fin n)) (hw : dualRev K.dual w = S.input k) (hP : Mr.Good (Expr.bentE K.dual K.cupE k w hw))
    (W : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (Mr.kernelE (Expr.bentE K.dual K.cupE k w hw) hP)) :
    Expr.codeTuple code hr (K.permTestE Mr k w hw hP W) (K.loopLU W ℓ) (K.permTestCoord Mr k w hw hP W) =
      code (Expr.top (Expr.couponCast k hw.symm rfl) ℓ.2.1.2.1.2.1.2.2.2.1) := by
  rw [permTestCoord, K.codeTuple_loopU_posE code hr W _ ℓ (K.permKernCoord Mr k w hw hP)]
  have h := K.encode_kernelE_coupon Mr code hr k w hw hP ℓ
  have hl : (K.permKernCoord Mr k w hw hP).val < (Expr.encode code hr _ ℓ).length := by
    rw [Expr.length_encode]
    exact (K.permKernCoord Mr k w hw hP).isLt
  change Expr.arity (Bend.cupW K.dual K.cupE w) + 2 + 3 < _ at hl
  rw [List.getElem?_eq_getElem hl] at h
  simp only [Expr.codeTuple, List.get_eq_getElem]
  exact Option.some.inj h

/-- **The coupon of the first copy is unmasked.** -/
theorem permTestMask_coord (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (hP : Mr.Good (Expr.bentE K.dual K.cupE k w hw)) (W : List (Fin n)) :
    K.permTestMask Mr k w hw hP W (K.permTestCoord Mr k w hw hP W) = false := by
  have ha := Expr.arity_bentE K.dual K.cupE k w hw
  simp only [permTestMask, permTestCoord, permKernCoord, loopM, posE, LiftMirrors.kernelMask, Expr.maskComp,
    Expr.arity, Expr.arity_couponCast]
  split_ifs <;> first | rfl | omega

/-- **The list at the root of the nested unselected loops** is `1` when it is `1` at the root of `D`. -/
theorem top_loopLU : ∀ (W : List (Fin n)) {D : Expr S [] []} (ℓ : Expr.Labels R.Perms readers D),
    Expr.top D ℓ = 1 → Expr.top (K.loopU W D) (K.loopLU W ℓ) = 1
  | [], _, _, h => h
  | a :: W, D, ℓ, _ => top_loopLU W (D := K.loop1U a D) (K.loop1LU a ℓ) rfl

end LoopCaps

/-! ## The support of the test of the permitted lists -/

namespace LoopCaps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) (Mr : LiftMirrors R T.dim S mat)
  {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  (M : MoritaLines R laws)

/-- The lift of the right end of the input word of the coupon is the lift reached by the word of its class. -/
theorem leftLift_permTest (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (β : T.ExtClass M) (W : List (Fin n))
    (hW : LiftedLetters.ExtClass.word W (LiftedLetters.ExtClass.root T M) =
      LiftedLetters.ExtClass.word (S.input k) β) :
    leftLift T.σ w (leftLift T.σ W 1) = β.lift := by
  have h1 := congrArg LiftedLetters.ExtClass.lift hW
  rw [LiftedLetters.ExtClass.lift_word, LiftedLetters.ExtClass.lift_word, LiftedLetters.ExtClass.root_lift] at h1
  rw [h1, ← hw]
  exact leftLift_bent T.σ K.dual K.sigma_dual w β.lift

/-- **The lists of the coupon at the nonzero records of its test are permitted** (Section 14: a nonzero summand of
the block expansion uses only nonzero blocks along the path, so its column there belongs to `B_f`): the record is
read at the block of the reading, the loops carry it to a nonzero reading of the kernel test at a block of the class
of the left end of the input word, and the composites of the kernel test to a nonzero column of the first copy of the
bent coupon there. -/
theorem mem_permitted_of_permTest (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {d : ℕ}
    (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d) (k : Fin S.coupons) (w : List (Fin n))
    (hw : dualRev K.dual w = S.input k) (hP : Mr.Good (Expr.bentE K.dual K.cupE k w hw)) (β : T.ExtClass M)
    (W : List (Fin n))
    (hW : LiftedLetters.ExtClass.word W (LiftedLetters.ExtClass.root T M) =
      LiftedLetters.ExtClass.word (S.input k) β)
    (ℓ : Expr.Labels R.Perms readers (K.permTestE Mr k w hw hP W))
    (hF : twRecord R laws T mat A readers (T.liftedReader readers hreaders) (K.permTestE Mr k w hw hP W)
      (Expr.twInvAt T.σ act 1 (K.permTestE Mr k w hw hP W) (K.permTestMask Mr k w hw hP W) ℓ) ≠ 0)
    (g : R.Perms)
    (hg : Expr.codeTuple code hr (K.permTestE Mr k w hw hP W) ℓ (K.permTestCoord Mr k w hw hP W) = code g) :
    g ∈ T.permitted M mat A readers (T.liftedReader readers hreaders) k β := by
  have hg' : Expr.codeTuple code hr (K.permTestE Mr k w hw hP W)
      (Expr.twInvAt T.σ act 1 (K.permTestE Mr k w hw hP W) (K.permTestMask Mr k w hw hP W) ℓ)
      (K.permTestCoord Mr k w hw hP W) = code g := by
    rw [Expr.codeTuple_twInvAt code hr T.σ act 1 _ _ ℓ _ (K.permTestMask_coord Mr k w hw hP W)]
    exact hg
  generalize Expr.twInvAt T.σ act 1 (K.permTestE Mr k w hw hP W) (K.permTestMask Mr k w hw hP W) ℓ = ℓ' at hF hg'
  -- the root carries the list `1` and the value is nonzero
  have htop : Expr.top (K.permTestE Mr k w hw hP W) ℓ' = 1 := by
    by_contra hne
    apply hF
    exact R.liftRecord_eq_zero_of_not_consistent laws T.dim T.σ (T.passage laws) mat A act readers
      (T.liftedReader readers hreaders) hA.one hA.mul hA.mul_adj hA.mul_hom hA.slotAction (T.passLeft_passage laws)
      (fun w b d g => wordPassageAt_twist hT hA w b d g)
      (fun l a i => T.twistedBy_liftedReader laws readers hreaders l a i) _ ℓ' (fun h => hne h.2)
  have hU : T.unitL laws mat A readers hreaders 1 (K.permTestE Mr k w hw hP W) ℓ' ≠ 0 := by
    intro h0
    apply hF
    rw [T.twRecord_eq_readRoot mat A readers hreaders _ ℓ', h0, R.leftExtend_zero laws, map_zero]
  obtain ⟨ℓD, rfl, htopD, -⟩ := K.forced_loopU hA hT W 1 _ ℓ' hU htop
  -- the reading at the block of the reading, transported by the loops
  rw [T.twRecord_eq_twReadAt M hA _ _ htop, K.twReadAt_loopU M hA hT W 1 _ ℓD htopD M.readingBlock] at hF
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hF
  -- the block lies in the class of the left end of the input word
  have hγ : c ∈ (LiftedLetters.ExtClass.word (S.input k) β).blocks := by
    rw [← hW, LiftedLetters.ExtClass.mem_blocks_word]
    exact ⟨M.readingBlock, Finset.mem_singleton_self _,
      (T.unselWeight_ne_zero_iff M W 1 c M.readingBlock).mp (left_ne_zero_of_mul hc)⟩
  -- the column of the first copy of the coupon
  have h1 := T.rightCol_of_twReadAt M hA _ _ ℓD c (right_ne_zero_of_mul hc)
  have h2 := T.rightCol_of_kernelE M hA Mr _ _ hP ℓD c h1
  rw [T.passRightAct_trivial_blockUnit M c] at h2
  have h3 := T.twColumnNonzero_of_bentE K.dual K.cupE hA hT K.forcedBy_cupE K.untwisted_cupE M
    (T.liftedReader readers hreaders) k w hw _ _ c h2
  rw [K.leftLift_permTest M k w hw β W hW] at h3
  rw [K.codeTuple_permTest Mr code hr k w hw hP W ℓD] at hg'
  rw [code.injective hg'] at h3
  exact ⟨c, hγ, h3⟩

/-- **Every permitted list of the coupon is the list of the first copy at a nonzero record of its test** (Section 14:
each nonzero block of the carrier contributes a strictly positive weight, so the supports are the required unions over
`B_f`): at the bent labels with the permitted list, the record is the sum over the blocks of the class of
the nonnegative weights of the loops times the kernels of the bent coupon, a nonnegative real, positive at the block
where the column of the coupon is nonzero. -/
theorem exists_permTest_of_mem_permitted (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {d : ℕ}
    (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d) (k : Fin S.coupons) (w : List (Fin n))
    (hw : dualRev K.dual w = S.input k) (hP : Mr.Good (Expr.bentE K.dual K.cupE k w hw)) (β : T.ExtClass M)
    (W : List (Fin n))
    (hW : LiftedLetters.ExtClass.word W (LiftedLetters.ExtClass.root T M) =
      LiftedLetters.ExtClass.word (S.input k) β)
    (g : R.Perms) (hg : g ∈ T.permitted M mat A readers (T.liftedReader readers hreaders) k β) :
    ∃ ℓ : Expr.Labels R.Perms readers (K.permTestE Mr k w hw hP W),
      Expr.codeTuple code hr (K.permTestE Mr k w hw hP W) ℓ (K.permTestCoord Mr k w hw hP W) = code g ∧
      twRecord R laws T mat A readers (T.liftedReader readers hreaders) (K.permTestE Mr k w hw hP W)
        (Expr.twInvAt T.σ act 1 (K.permTestE Mr k w hw hP W) (K.permTestMask Mr k w hw hP W) ℓ) ≠ 0 := by
  obtain ⟨c, hcγ, hcol⟩ := hg
  obtain ⟨ν, hν⟩ := Expr.exists_isOnes (G := R.Perms) (readers := readers) (Bend.cupW K.dual K.cupE w)
    (Expr.forcedBy_cupW K.dual K.cupE K.forcedBy_cupE w)
  refine ⟨K.loopLU W (Mr.kernelLabels T.σ act (leftLift T.σ W 1) _ hP
    (Expr.bentLabels K.dual K.cupE k w hw ν g) (Expr.bentLabels K.dual K.cupE k w hw ν g)), ?_, ?_⟩
  · rw [K.codeTuple_permTest Mr code hr k w hw hP W]
    simp only [LiftMirrors.kernelLabels, Expr.bentLabels, Expr.top_couponCastLabel]
  · rw [K.twInvAt_loopU W 1 _ _ _]
    have htopD : Expr.top (Mr.kernelE (Expr.bentE K.dual K.cupE k w hw) hP)
        (Expr.twInvAt T.σ act (leftLift T.σ W 1) _ (Mr.kernelMask _ hP)
          (Mr.kernelLabels T.σ act (leftLift T.σ W 1) _ hP (Expr.bentLabels K.dual K.cupE k w hw ν g)
            (Expr.bentLabels K.dual K.cupE k w hw ν g))) = 1 := by
      rw [T.twInvAt_kernelLabels Mr]
      exact T.top_kernelLabels (laws := laws) Mr hA _ _ hP _ _
    rw [T.twRecord_eq_twReadAt M hA _ _ (K.top_loopLU W _ htopD),
      K.twReadAt_loopU M hA hT W 1 _ _ htopD M.readingBlock]
    have hkern : ∀ c' : Fin M.blocks,
        twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' (leftLift T.σ W 1)
          (Mr.kernelE (Expr.bentE K.dual K.cupE k w hw) hP)
          (Expr.twInvAt T.σ act (leftLift T.σ W 1) _ (Mr.kernelMask _ hP)
            (Mr.kernelLabels T.σ act (leftLift T.σ W 1) _ hP (Expr.bentLabels K.dual K.cupE k w hw ν g)
              (Expr.bentLabels K.dual K.cupE k w hw ν g))) =
          twKernAt R laws T mat A readers (T.liftedReader readers hreaders) M (leftLift T.σ W 1) c'
            (Expr.bentE K.dual K.cupE k w hw) (Expr.bentLabels K.dual K.cupE k w hw ν g)
            (Expr.bentLabels K.dual K.cupE k w hw ν g) :=
      fun c' => T.kernelE_coord Mr hA hT M (leftLift T.σ W 1) c' _ hP _ _
    simp only [hkern]
    have hΘ := T.rightLin_liftedReader laws readers hreaders
    rw [emb_sum_ne_zero_iff _ _ fun c' _ => emb_mul_nonneg (T.unselWeight_nonneg M W 1 c' _)
      (twKernAt_self_nonneg (T := T) (mat := mat) (M := M) hA hΘ _ c' _ _)]
    refine ⟨c, Finset.mem_univ _, mul_ne_zero ?_ ?_⟩
    · rw [T.unselWeight_ne_zero_iff]
      rw [← hW] at hcγ
      obtain ⟨c', hc', hlink⟩ := (LiftedLetters.ExtClass.mem_blocks_word W (LiftedLetters.ExtClass.root T M) c).mp hcγ
      rw [LiftedLetters.ExtClass.root_blocks, Finset.mem_singleton] at hc'
      subst hc'
      exact hlink
    · rw [twKernAt_self_ne_zero_iff (T := T) (mat := mat) (M := M) hA hΘ _ c _ _]
      change T.unitL laws mat A readers hreaders _ _ _ * twColMat (T := T) M c ≠ 0
      rw [T.bentE_col_iff K.dual K.cupE hA hT K.forcedBy_cupE K.untwisted_cupE K.dim_dual K.value_cupE M
        (T.liftedReader readers hreaders) k w hw _ ν hν g c, K.leftLift_permTest M k w hw β W hW]
      exact hcol

end LoopCaps

/-! ## The coupon of the first copy in the test, and the preservation of the permitted lists -/

namespace Expr

variable {n : ℕ} {S : CouponSignature n}

/-- The coupon at a coordinate of the first map of a composite. -/
theorem coordCoupon_comp_left {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) (j : ℕ) (hj : j < arity f) :
    coordCoupon (comp f g) (j + 1) = coordCoupon f j := by
  simp only [coordCoupon, ite_eq_left hj]

/-- The coupon at a coordinate of the second map of a composite. -/
theorem coordCoupon_comp_right {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) (j : ℕ)
    (hj : arity f ≤ j) : coordCoupon (comp f g) (j + 1) = coordCoupon g (j - arity f) := by
  simp only [coordCoupon, ite_eq_right (Nat.not_lt.mpr hj)]

/-- The coupon at a coordinate of the first arm of a tensor product. -/
theorem coordCoupon_tensor_left {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (j : ℕ)
    (hj : j < arity f) : coordCoupon (tensor f g) (j + 1) = coordCoupon f j := by
  simp only [coordCoupon, ite_eq_left hj]

/-- The coupon at a coordinate of the second arm of a tensor product. -/
theorem coordCoupon_tensor_right {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (j : ℕ)
    (hj : arity f ≤ j) : coordCoupon (tensor f g) (j + 1) = coordCoupon g (j - arity f) := by
  simp only [coordCoupon, ite_eq_right (Nat.not_lt.mpr hj)]

/-- The coupon of a cast coupon sits at its coordinate `0`. -/
theorem coordCoupon_couponCast (k : Fin S.coupons) {u v : List (Fin n)} (hu : S.input k = u)
    (hv : S.output k = v) : coordCoupon (couponCast k hu hv) 0 = some k := by
  subst hu hv
  rfl

/-- **The coupon of the bent coupon** sits after the cups and the tensor product. -/
theorem coordCoupon_bentE (dual : Fin n → Fin n) (cupL : ∀ a, Expr S [] [dual a, a]) (k : Fin S.coupons)
    (w : List (Fin n)) (hw : dualRev dual w = S.input k) :
    coordCoupon (bentE dual cupL k w hw) (arity (Bend.cupW dual cupL w) + 2) = some k := by
  rw [show arity (Bend.cupW dual cupL w) + 2 = (arity (Bend.cupW dual cupL w) + 1) + 1 by omega,
    coordCoupon_comp_right _ _ _ (by omega), show arity (Bend.cupW dual cupL w) + 1 - arity (Bend.cupW dual cupL w) =
      0 + 1 by omega, coordCoupon_tensor_left _ _ _ (by rw [arity_couponCast]; omega), coordCoupon_couponCast]

end Expr

namespace LiftMirrors

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {dim : Fin n → ℕ} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K} (Mr : LiftMirrors R dim S mat)

/-- The coupons of the first copy of a state in its kernel test are shifted by three coordinates. -/
theorem coordCoupon_kernelE {w : List (Fin n)} (P : Expr S [] w) (hP : Mr.Good P) (j : ℕ)
    (hj : j < Expr.arity P) : Expr.coordCoupon (Mr.kernelE P hP) (j + 3) = Expr.coordCoupon P j := by
  rw [show j + 3 = (j + 2) + 1 by omega, Expr.coordCoupon_comp_left _ _ _ (by simp only [Expr.arity]; omega),
    show j + 2 = (j + 1) + 1 by omega, Expr.coordCoupon_comp_left _ _ _ (by simp only [Expr.arity]; omega),
    Expr.coordCoupon_comp_left _ _ _ hj]

end LiftMirrors

namespace LoopCaps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) (Mr : LiftMirrors R T.dim S mat)

/-- The coupons of the expression inside the loop of a letter are shifted by six coordinates. -/
theorem coordCoupon_loop1U (a : Fin n) (D : Expr S [] []) (j : ℕ) (hj : j < Expr.arity D) :
    Expr.coordCoupon (K.loop1U a D) (j + 6) = Expr.coordCoupon D j := by
  unfold loop1U cupE capE
  rw [show j + 6 = (j + 5) + 1 by omega, Expr.coordCoupon_comp_right _ _ _ (by rw [Expr.arity_couponCast]; omega),
    Expr.arity_couponCast, show j + 5 - 1 = (j + 3) + 1 by omega,
    Expr.coordCoupon_comp_left _ _ _ (by simp only [Expr.arity]; omega),
    show j + 3 = (j + 2) + 1 by omega, Expr.coordCoupon_tensor_right _ _ _ (by simp only [Expr.arity]; omega),
    show j + 2 - Expr.arity (Expr.id (S := S) [K.dual a]) = j + 1 by simp only [Expr.arity]; omega,
    Expr.coordCoupon_tensor_left _ _ _ hj]

/-- **The coupons of the expression inside the nested unselected loops sit at the coordinates `posE W j`.** -/
theorem coordCoupon_loopU : ∀ (W : List (Fin n)) (D : Expr S [] []) (j : ℕ), j < Expr.arity D →
    Expr.coordCoupon (K.loopU W D) (posE W j) = Expr.coordCoupon D j
  | [], _, _, _ => by simp [posE, loopU]
  | a :: W, D, j, hj => by
      change Expr.coordCoupon (K.loopU W (K.loop1U a D)) _ = _
      rw [show posE (a :: W) j = posE W (j + 6) by simp only [posE, List.length_cons]; ring,
        coordCoupon_loopU W (K.loop1U a D) (j + 6) (by rw [K.arity_loop1U]; omega), K.coordCoupon_loop1U a D j hj]

/-- **The coupon of the first copy of the bent coupon in the test of the permitted lists.** -/
theorem coordCoupon_permTest (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (hP : Mr.Good (Expr.bentE K.dual K.cupE k w hw)) (W : List (Fin n)) :
    Expr.coordCoupon (K.permTestE Mr k w hw hP W) (K.permTestCoord Mr k w hw hP W) = some k := by
  have ha := Expr.arity_bentE K.dual K.cupE k w hw
  change Expr.coordCoupon (K.loopU W _) (posE W (K.permKernCoord Mr k w hw hP).val) = some k
  rw [K.coordCoupon_loopU W _ _ (K.permKernCoord Mr k w hw hP).isLt]
  change Expr.coordCoupon (Mr.kernelE _ hP) (Expr.arity (Bend.cupW K.dual K.cupE w) + 2 + 3) = some k
  rw [Mr.coordCoupon_kernelE (Expr.bentE K.dual K.cupE k w hw) hP _ (by omega), Expr.coordCoupon_bentE]

variable {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  (M : MoritaLines R laws)

open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen in
/-- **The permitted lists of a coupon at a class are preserved** (Section 14: `S_f` is the support of a
native test at every pair of `C_0`): when the record of the test of the permitted lists of the coupon `k` at the class
`β` is zero or a scaled member of a closed family, every operation preserving the supports of the members preserves
the slot blocks of the permitted lists. -/
theorem permitted_preserved {q d : ℕ} (hq : R.slotWidth ≤ q) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    {fam : ClosedRecordFamily (L.toMatrixValuePresentation q)} {op : Fin q → Fin q → Fin q → Fin q}
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K), F ∈ fam.functions m → PreservesRelation op (fun a => F a ≠ 0))
    (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d) (k : Fin S.coupons) (w : List (Fin n))
    (hw : dualRev K.dual w = S.input k) (hP : Mr.Good (Expr.bentE K.dual K.cupE k w hw)) (β : T.ExtClass M)
    (W : List (Fin n))
    (hW : LiftedLetters.ExtClass.word W (LiftedLetters.ExtClass.root T M) =
      LiftedLetters.ExtClass.word (S.input k) β)
    (hmem : blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth
          ((T.liftKinds 1 (K.permTestE Mr k w hw hP W)).get
            (Fin.cast (T.length_liftKinds 1 (K.permTestE Mr k w hw hP W)).symm j)))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code
          ((T.liftKinds 1 (K.permTestE Mr k w hw hP W)).get
            (Fin.cast (T.length_liftKinds 1 (K.permTestE Mr k w hw hP W)).symm j)))
        (Expr.tupleRecord code fun ℓ => twRecord R laws T mat A readers (T.liftedReader readers hreaders)
          (K.permTestE Mr k w hw hP W)
          (Expr.twInvAt T.σ act 1 (K.permTestE Mr k w hw hP W) (K.permTestMask Mr k w hw hP W) ℓ)) = 0 ∨
      blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth
          ((T.liftKinds 1 (K.permTestE Mr k w hw hP W)).get
            (Fin.cast (T.length_liftKinds 1 (K.permTestE Mr k w hw hP W)).symm j)))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code
          ((T.liftKinds 1 (K.permTestE Mr k w hw hP W)).get
            (Fin.cast (T.length_liftKinds 1 (K.permTestE Mr k w hw hP W)).symm j)))
        (Expr.tupleRecord code fun ℓ => twRecord R laws T mat A readers (T.liftedReader readers hreaders)
          (K.permTestE Mr k w hw hP W)
          (Expr.twInvAt T.σ act 1 (K.permTestE Mr k w hw hP W) (K.permTestMask Mr k w hw hP W) ℓ)) ∈
        fam.scaled.functions (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth
          ((T.liftKinds 1 (K.permTestE Mr k w hw hP W)).get
            (Fin.cast (T.length_liftKinds 1 (K.permTestE Mr k w hw hP W)).symm j)))) :
    PreservesRelation op (SlotBlockRel R hq (T.permitted M mat A readers (T.liftedReader readers hreaders) k β)) := by
  have hcc := K.coordCoupon_permTest Mr k w hw hP W
  refine preserves_slotBlockRel_of_test hq code hfam hr (K.permTestE Mr k w hw hP W)
    (T.liftCoding (RecordCodeLegs.ofSlots R hq laws) code readers hreaders hr 1 (K.permTestE Mr k w hw hP W)) rfl
    _ hmem (K.permTestCoord Mr k w hw hP W) ?_ _ ?_ ?_ ?_
  · -- the coupon coordinate has the kind of a slot permutation
    have h := T.liftKinds_getElem?_of_coordCoupon 1 _ _ k hcc
    change (T.liftKinds 1 (K.permTestE Mr k w hw hP W)).get _ = LabShape.perm
    rw [List.getElem?_eq_getElem (by rw [T.length_liftKinds]; exact (K.permTestCoord Mr k w hw hP W).isLt)] at h
    exact Option.some.inj h
  · -- every labelling has a slot permutation at the coupon coordinate
    intro ℓ
    obtain ⟨g, hg⟩ := Expr.exists_coordPerm_of_coordCoupon _ ℓ _ k hcc
    refine ⟨g, ?_⟩
    have he := Expr.encode_getElem?_of_coordPerm code hr _ ℓ _ g hg
    have hl : (K.permTestCoord Mr k w hw hP W).val < (Expr.encode code hr _ ℓ).length := by
      rw [Expr.length_encode]
      exact (K.permTestCoord Mr k w hw hP W).isLt
    rw [List.getElem?_eq_getElem hl] at he
    simp only [Expr.codeTuple, List.get_eq_getElem]
    exact Option.some.inj he
  · intro ℓ hF g hg
    exact K.mem_permitted_of_permTest Mr M hA hT code hr k w hw hP β W hW ℓ hF g hg
  · intro g hg
    exact K.exists_permTest_of_mem_permitted Mr M hA hT code hr k w hw hP β W hW g hg

end LoopCaps

end SymPlGH.Evaluation.Odd.Record
