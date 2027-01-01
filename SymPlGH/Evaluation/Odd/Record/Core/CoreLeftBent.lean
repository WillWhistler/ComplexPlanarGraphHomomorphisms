module

public import SymPlGH.Evaluation.Odd.Record.ActionGraphTest
public import SymPlGH.Evaluation.Odd.Record.RightLinVectors

/-!
# The left-bent state of an expression and its column at a block

Section 14 (the trace kernel `G(λ, μ) = Tr(M_λ M_μ)` at an enlarged port, read at the column
`c` on the outer block of the trace; the left bend: the nested genuine cups of a word on
the left of the reference, with the identity of their left half beside the map on their right half), read in the
labelled frame of Section 14.

The left-bent state of an expression `G : Z → v'` is `cupW Z ; (1_(Zᵛ) ⊗ G)`. Its outer region is the region on the
right of the input word of `G`: the reference of the state is read by `G` at the right action of its input word
Lemma 13.19. So the column of the state at a block of its reference reads `G` at that block of its right region, the
column of the enlarged port of Lemma 14.37:

* `LoopCaps.cupBendMap`, `LoopCaps.unitL_leftBent_mul_rightAct`: the right column `X r_z` of the state is the bend
  `Φ(G r_z)` of the right column of `G` (the rewriting of `unitL_cupBend_rightCol` as an identity);
* `LoopCaps.cupBendMap_sub_smul`, `LoopCaps.cupBendMap_ne_zero`, `LoopCaps.cupBendMap_smul_iff`: the bend is linear and
  injective (the genuine cups pair every coordinate, `leftBend_ne_zero`);
* `RightLinVec.colL_smul_iff_colR`: for two right-linear maps `R → F(Y)` twisted by one stored list, the columns at the
  left multiplication by `e` are parallel exactly when the columns at the right multiplication by `e` are: both are
  determined by the value at `e` (`X L_e = extend (X e)`, and `X(r e) = α(r) X(e)`);
* `LoopCaps.leftBent_col_smul_iff`: **at two labellings of one top list, the columns of the left-bent states at the
  first matrix unit `e` of a block are parallel exactly when the right columns `G r_e` are.**
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker ComplexOrder

/-! ## Columns at the left and at the right multiplication -/

namespace RightLinVec

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The vector of `R ⊗ []` of an element of `R`. -/
def hatV (w : R.Reg → L.K) : R.Reg × Unit → L.K := fun p => w p.1

/-- Every vector on `R.Reg × Unit` is the hat of its restriction. -/
theorem hatV_surj (w : R.Reg × Unit → L.K) : hatV (fun s => w (s, ())) = w := by
  funext ⟨s, u⟩
  cases u
  rfl

omit [Fintype Y] [DecidableEq Y] in
/-- `x ⊗ 1` applied to the hat vector of `w` is the hat vector of `x w`. -/
theorem kron_one_mulVec_hatV (x : Matrix R.Reg R.Reg L.K) (w : R.Reg → L.K) :
    (x ⊗ₖ (1 : Matrix Unit Unit L.K)) *ᵥ hatV w = hatV (x *ᵥ w) := by
  funext ⟨s, u⟩
  cases u
  simp only [hatV, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.kroneckerMap_apply,
    Matrix.one_apply_eq, mul_one]

omit [Fintype Y] [DecidableEq Y] in
/-- The right action of `z` through the trivial passage, applied to the hat vector of `w`, is the
    hat vector of the right multiplication of `w` by `z`. -/
theorem passRightAct_trivial_mulVec_hatV (z w : R.Reg → L.K) :
    passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) z *ᵥ hatV w = hatV (R.rightMul z *ᵥ w) := by
  funext ⟨s, u⟩
  cases u
  simp only [hatV, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_unique, passRightAct_trivial laws]

omit [Fintype Y] [DecidableEq Y] in
/-- Right multiplication by `z` applied to `w` is the product `w z`. -/
theorem rightMul_mulVec_eq_prod (z w : R.Reg → L.K) : R.rightMul z *ᵥ w = R.prod w z := by
  funext i
  simp only [RecordDatum.rightMul, RecordDatum.prod, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype Y] [DecidableEq Y] in
/-- The value of a map is the map applied to the hat of the unit. -/
theorem value_eq_mulVec (X : Matrix (R.Reg × Y) (R.Reg × Unit) L.K) : value X = X *ᵥ hatV R.unit := by
  funext p
  simp only [value, hatV, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_unique]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype Y] [DecidableEq Y] in
/-- The left multiplication by `e` and the right multiplication by `z` on `R ⊗ []` commute. -/
theorem leftMul_kron_comm_passRightAct (e z : R.Reg → L.K) :
    (leftMulR (R.regAlgebra laws) e ⊗ₖ (1 : Matrix Unit Unit L.K)) *
        passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) z =
      passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) z *
        (leftMulR (R.regAlgebra laws) e ⊗ₖ (1 : Matrix Unit Unit L.K)) := by
  refine mat_ext_mulVec fun w => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hatV_surj w, passRightAct_trivial_mulVec_hatV laws,
    kron_one_mulVec_hatV, kron_one_mulVec_hatV, passRightAct_trivial_mulVec_hatV laws, rightMul_mulVec_eq_prod,
    rightMul_mulVec_eq_prod, R.leftMulR_eq laws, ← R.prod_eq_leftMul_mulVec, ← R.prod_eq_leftMul_mulVec,
    R.prod_assoc laws]

/-- **The columns at the left and at the right multiplication by one element** of two right-linear maps `R → F(Y)`
twisted by one stored list `φ` are parallel together: the columns at `L_e` are right-linear with the value `X(e)` at
the unit, and `X(r e) = α(r) X(e)` reads the columns at `r_e` off `X(e)`. -/
theorem colL_smul_iff_colR (P : RefPassage R.Reg Y L.K) {φ : Matrix R.Reg R.Reg L.K}
    {X X' : Matrix (R.Reg × Y) (R.Reg × Unit) L.K}
    (hX : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) P X)
    (hX' : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) P X')
    (tX : R.TwistedBy laws φ X) (tX' : R.TwistedBy laws φ X') (e : R.Reg → L.K) (u : L.K) :
    X * (leftMulR (R.regAlgebra laws) e ⊗ₖ (1 : Matrix Unit Unit L.K)) =
        u • (X' * (leftMulR (R.regAlgebra laws) e ⊗ₖ (1 : Matrix Unit Unit L.K))) ↔
      X * passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) e =
        u • (X' * passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) e) := by
  set Le := leftMulR (R.regAlgebra laws) e ⊗ₖ (1 : Matrix Unit Unit L.K) with hLe
  set Re := passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) e with hRe
  -- the columns at `r_e` applied to a vector `w` are read off the columns at `L_e` at the unit
  have hcolR : ∀ (Z : Matrix (R.Reg × Y) (R.Reg × Unit) L.K), R.TwistedBy laws φ Z → ∀ w : R.Reg × Unit → L.K,
      (Z * Re) *ᵥ w = (leftMulR (R.regAlgebra laws) (φ *ᵥ fun s => w (s, ())) ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ
        ((Z * Le) *ᵥ hatV R.unit) := by
    intro Z tZ w
    have h1 : Re *ᵥ w = (leftMulR (R.regAlgebra laws) (fun s => w (s, ())) ⊗ₖ (1 : Matrix Unit Unit L.K)) *ᵥ
        (Le *ᵥ hatV R.unit) := by
      rw [← hatV_surj w, passRightAct_trivial_mulVec_hatV laws, hLe, kron_one_mulVec_hatV, kron_one_mulVec_hatV,
        rightMul_mulVec_eq_prod, R.leftMulR_eq laws, R.leftMulR_eq laws, R.leftMul_mulVec_unit laws,
        ← R.prod_eq_leftMul_mulVec]
      rfl
    calc (Z * Re) *ᵥ w = Z *ᵥ (Re *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = Z *ᵥ ((leftMulR (R.regAlgebra laws) (fun s => w (s, ())) ⊗ₖ (1 : Matrix Unit Unit L.K)) *ᵥ
            (Le *ᵥ hatV R.unit)) := by rw [h1]
      _ = (Z * (leftMulR (R.regAlgebra laws) (fun s => w (s, ())) ⊗ₖ (1 : Matrix Unit Unit L.K))) *ᵥ
            (Le *ᵥ hatV R.unit) := Matrix.mulVec_mulVec _ _ _
      _ = ((leftMulR (R.regAlgebra laws) (φ *ᵥ fun s => w (s, ())) ⊗ₖ (1 : Matrix Y Y L.K)) * Z) *ᵥ
            (Le *ᵥ hatV R.unit) := by rw [tZ]
      _ = _ := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  -- the columns at `L_e` are right-linear
  have hlin : ∀ (Z : Matrix (R.Reg × Y) (R.Reg × Unit) L.K),
      RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) P Z →
        RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) P (Z * Le) := by
    intro Z hZ z
    rw [Matrix.mul_assoc, hLe, leftMul_kron_comm_passRightAct laws, ← Matrix.mul_assoc, hZ z, Matrix.mul_assoc]
  -- the values at the unit of the columns at `L_e` and at `r_e` agree
  have hval : ∀ Z : Matrix (R.Reg × Y) (R.Reg × Unit) L.K, value (Z * Le) = value (Z * Re) := by
    intro Z
    rw [value_eq_mulVec, value_eq_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hLe, hRe,
      kron_one_mulVec_hatV, passRightAct_trivial_mulVec_hatV laws, rightMul_mulVec_eq_prod, R.leftMulR_eq laws,
      R.leftMul_mulVec_unit laws, R.prod_eq_leftMul_mulVec, R.leftMul_unit laws, Matrix.one_mulVec]
  constructor
  · intro h
    refine mat_ext_mulVec fun w => ?_
    rw [Matrix.smul_mulVec, hcolR X tX w, hcolR X' tX' w, h, Matrix.smul_mulVec, Matrix.mulVec_smul]
  · intro h
    have hu : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) P (u • (X' * Le)) := by
      intro z
      rw [Matrix.smul_mul, Matrix.mul_smul, hlin X' hX' z]
    rw [rightLin_eq_extend laws P (X * Le) (hlin X hX), rightLin_eq_extend laws P (u • (X' * Le)) hu, hval X, h,
      value_eq_mulVec, value_eq_mulVec, Matrix.smul_mulVec, ← Matrix.smul_mul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hLe, hRe, kron_one_mulVec_hatV, passRightAct_trivial_mulVec_hatV laws,
      rightMul_mulVec_eq_prod, R.leftMulR_eq laws, R.leftMul_mulVec_unit laws, R.prod_eq_leftMul_mulVec,
      R.leftMul_unit laws, Matrix.one_mulVec, Matrix.smul_mulVec]

end RightLinVec

/-! ## The left-bent state -/

section OnSecond

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type}

/-- The identity of a word beside a map is linear in the map. -/
theorem onSecond_sub_smul {Y B C : Type} [DecidableEq Y] (W W' : Matrix (Λ × B) (Λ × C) 𝕜) (u : 𝕜) :
    onSecond Y (W - u • W') = onSecond Y W - u • onSecond Y W' := by
  ext p q
  simp only [onSecond, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- A sandwich of matrices with a row renumbering is linear in its middle factor. -/
theorem sandwich_sub_smul {a b c d f g h : Type} [Fintype b] [Fintype c] [Fintype d] [Fintype f]
    (F : Matrix a b 𝕜) (X X' : Matrix b c 𝕜) (B : Matrix c d 𝕜) (C : Matrix d f 𝕜) (e : g → a) (P : Matrix f h 𝕜)
    (u : 𝕜) :
    (F * (X - u • X') * B * C).submatrix e id * P =
      (F * X * B * C).submatrix e id * P - u • ((F * X' * B * C).submatrix e id * P) := by
  have hs : ∀ (M N : Matrix a f 𝕜) (t : 𝕜), (M - t • N).submatrix e id = M.submatrix e id - t • N.submatrix e id := by
    intro M N t
    ext i j
    simp
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hs,
    Matrix.sub_mul, Matrix.smul_mul]

end OnSecond

namespace LoopCaps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {act : H → R.Perms → R.Perms}
  {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **The left-bent state of an expression** (Section 14): the nested genuine cups of its input word `Z` on the left,
then the identity of their left half beside the expression: `cupW Z ; (1_(Zᵛ) ⊗ G)`, the right region of the input
word of `G` on the outer region. -/
abbrev leftBentE (Z : List (Fin n)) {v' : List (Fin n)} (G : Expr S Z v') : Expr S [] (dualRev K.dual Z ++ v') :=
  Expr.comp (Bend.cupW K.dual K.cupE Z) (Expr.tensor (Expr.id (dualRev K.dual Z)) G)

/-- **The labels of the left-bent state** with the labels `ℓ` of the expression, the labels `ν` at the cups and the list
`1` at the identity, the composite and the tensor product carrying the top list of the expression. -/
abbrev leftBentLabels (Z : List (Fin n)) {v' : List (Fin n)} (G : Expr S Z v')
    (ν : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE Z)) (ℓ : Expr.Labels R.Perms readers G) :
    Expr.Labels R.Perms readers (K.leftBentE Z G) :=
  (Expr.top G ℓ, ν, (Expr.top G ℓ, (1 : R.Perms), ℓ))

/-- **The left bend of a map of the input word**: beside the identity of the dual word, the reference passed through
it, after the genuine cups through the passage of the word they create. -/
def cupBendMap (ρ : H) (Z v' : List (Fin n))
    (W : Matrix (R.Reg × WordIdx T.dim v') (R.Reg × WordIdx T.dim Z) L.K) :
    Matrix (R.Reg × WordIdx T.dim (dualRev K.dual Z ++ v')) (R.Reg × WordIdx T.dim []) L.K :=
  (onFirst (wordPassageAt T.σ (T.passage laws) (dualRev K.dual Z)
        (leftLift T.σ (dualRev K.dual Z) (leftLift T.σ v' ρ))).cinv (WordIdx T.dim v') *
      onSecond (WordIdx T.dim (dualRev K.dual Z)) W *
      passFirst (wordPassageAt T.σ (T.passage laws) (dualRev K.dual Z) (leftLift T.σ (dualRev K.dual Z ++ Z) ρ))
        (WordIdx T.dim Z) *
      (((wordPassageAt T.σ (T.passage laws) (dualRev K.dual Z) (leftLift T.σ (dualRev K.dual Z ++ Z) ρ)).cable
          (wordPassageAt T.σ (T.passage laws) Z (leftLift T.σ Z ρ))).cinv *
        ((Expr.value T.dim mat (Bend.cupW K.dual K.cupE Z)).submatrix
          (appendEquiv T.dim (dualRev K.dual Z) Z).symm id ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)))).submatrix
    (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim (dualRev K.dual Z) v')) id *
    (RefPassage.trivial R.Reg L.K).c

/-- **The right column of the left-bent state is the bend of the right column of the expression** (Section 14): at
the bent labels, the state times the right multiplication by `z` on its reference is `Φ(G r_z)`, `r_z` the right
action of `z` through the passage of the input word of `G`. -/
theorem unitL_leftBent_mul_rightAct (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (ρ : H) (Z : List (Fin n)) {v' : List (Fin n)} (G : Expr S Z v') (ℓG : Expr.Labels R.Perms readers G)
    (νZ : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE Z)) (hνZ : Expr.IsOnes _ νZ) (z : R.Reg → L.K) :
    T.unitL laws mat A readers hreaders ρ (K.leftBentE Z G) (K.leftBentLabels Z G νZ ℓG) *
        passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) z =
      K.cupBendMap ρ Z v' (T.unitL laws mat A readers hreaders ρ G ℓG *
        passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) Z (leftLift T.σ Z ρ)) z) := by
  have hk : Expr.top (Expr.tensor (Expr.id (S := S) (dualRev K.dual Z)) G) (Expr.top G ℓG, (1 : R.Perms), ℓG) *
      act (nodeTwist T.σ (dualRev K.dual Z ++ Z) (dualRev K.dual Z ++ v') ρ)
        (Expr.top (Bend.cupW K.dual K.cupE Z) νZ) = Expr.top G ℓG := by
    rw [Expr.top_of_isOnes _ νZ hνZ, RecordDatum.act_one_right laws hA, mul_one]
    rfl
  rw [T.unitL_comp_ite hA ρ (Bend.cupW K.dual K.cupE Z) (Expr.tensor (Expr.id (dualRev K.dual Z)) G) _ νZ _,
    ite_eq_left hk]
  have hcup_r := T.unitL_rightLin (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ
    (Bend.cupW K.dual K.cupE Z) νZ z
  have hcupV : T.unitL laws mat A readers hreaders ρ (Bend.cupW K.dual K.cupE Z) νZ =
      conjugate (RefPassage.trivial R.Reg L.K)
        (wordPassageAt T.σ (T.passage laws) (dualRev K.dual Z ++ Z) (leftLift T.σ (dualRev K.dual Z ++ Z) ρ))
        (Expr.value T.dim mat (Bend.cupW K.dual K.cupE Z)) := by
    rw [T.unitL_natural hA hT _ (Expr.forcedBy_cupW K.dual K.cupE K.forcedBy_cupE Z)
      (Expr.untwisted_cupW T.σ K.dual K.cupE K.untwisted_cupE Z) ρ νZ, ite_eq_left hνZ,
      T.conjugate_cupW hA hT readers hreaders K.dual K.cupE K.forcedBy_cupE K.untwisted_cupE Z ρ]
  rw [Matrix.mul_assoc, show passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) z =
      passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) [] (leftLift T.σ [] ρ)) z
        from rfl, hcup_r, ← Matrix.mul_assoc, hcupV]
  have hkT : Expr.top (Expr.id (S := S) (dualRev K.dual Z)) (readers := readers) (1 : R.Perms) *
      act (nodeTwist T.σ (dualRev K.dual Z) (dualRev K.dual Z) (leftLift T.σ v' ρ)) (Expr.top G ℓG) =
        Expr.top G ℓG := by
    rw [show Expr.top (Expr.id (S := S) (dualRev K.dual Z)) (readers := readers) (1 : R.Perms) = 1 from rfl,
      nodeTwist_self, RecordDatum.one_act laws hA, one_mul]
  have hid : atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
      (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) (leftLift T.σ v' ρ)
        (Expr.id (S := S) (dualRev K.dual Z)) (1 : R.Perms)) = 1 := by
    have h' := T.unitL_id_ite (S := S) (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA
      (leftLift T.σ v' ρ) (dualRev K.dual Z) (1 : R.Perms)
    rw [ite_eq_left rfl] at h'
    exact h'
  rw [T.unitL_tensor_ite hA hT ρ (Expr.id (dualRev K.dual Z)) G _ (1 : R.Perms) ℓG, ite_eq_left hkT,
    T.passRightAct_wordPassageAt_append (dualRev K.dual Z) Z (leftLift T.σ (dualRev K.dual Z ++ Z) ρ) z,
    wordPerm_mul_leftLift_append, Matrix.submatrix_mul_equiv, tensorConjAt_mul_rightAct, hid, Matrix.one_mul]
  have hcinv : (wordPassageAt T.σ (T.passage laws) (dualRev K.dual Z ++ Z)
      (leftLift T.σ (dualRev K.dual Z ++ Z) ρ)).cinv =
      ((wordPassageAt T.σ (T.passage laws) (dualRev K.dual Z) (leftLift T.σ (dualRev K.dual Z ++ Z) ρ)).cable
        (wordPassageAt T.σ (T.passage laws) Z (leftLift T.σ Z ρ))).cinv.submatrix
        ⇑(Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim (dualRev K.dual Z) Z))
        ⇑(Equiv.prodCongr (appendEquiv T.dim (dualRev K.dual Z) Z) (Equiv.refl R.Reg)) := by
    rw [T.wordPassageAt_append_reindex laws (dualRev K.dual Z) Z, wordPerm_mul_leftLift_append]
    rfl
  have hcv : Expr.value T.dim mat (Bend.cupW K.dual K.cupE Z) ⊗ₖ (1 : Matrix R.Reg R.Reg L.K) =
      (((Expr.value T.dim mat (Bend.cupW K.dual K.cupE Z)).submatrix (appendEquiv T.dim (dualRev K.dual Z) Z).symm
        id) ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)).submatrix
        ⇑(Equiv.prodCongr (appendEquiv T.dim (dualRev K.dual Z) Z) (Equiv.refl R.Reg)) id := by
    ext ⟨x, r⟩ ⟨u, s⟩
    simp [Matrix.kroneckerMap_apply]
  unfold conjugate
  rw [hcinv, hcv, ← Matrix.mul_assoc, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

/-- The cup bend map of a difference with a scalar. -/
theorem cupBendMap_sub_smul (ρ : H) (Z v' : List (Fin n))
    (W W' : Matrix (R.Reg × WordIdx T.dim v') (R.Reg × WordIdx T.dim Z) L.K) (u : L.K) :
    K.cupBendMap ρ Z v' (W - u • W') = K.cupBendMap ρ Z v' W - u • K.cupBendMap ρ Z v' W' := by
  unfold cupBendMap
  rw [onSecond_sub_smul]
  exact sandwich_sub_smul _ _ _ _ _ _ _ _

/-- **The left bend keeps a nonzero map nonzero** (`leftBend_ne_zero`). -/
theorem cupBendMap_ne_zero (ρ : H) (Z v' : List (Fin n))
    {W : Matrix (R.Reg × WordIdx T.dim v') (R.Reg × WordIdx T.dim Z) L.K} (hW : W ≠ 0) :
    K.cupBendMap ρ Z v' W ≠ 0 := by
  have hL := leftBend_ne_zero
    (wordPassageAt T.σ (T.passage laws) (dualRev K.dual Z) (leftLift T.σ (dualRev K.dual Z ++ Z) ρ))
    (wordPassageAt T.σ (T.passage laws) (dualRev K.dual Z) (leftLift T.σ (dualRev K.dual Z) (leftLift T.σ v' ρ)))
    (wordPassageAt T.σ (T.passage laws) Z (leftLift T.σ Z ρ)) W hW
    ((Expr.value T.dim mat (Bend.cupW K.dual K.cupE Z)).submatrix (appendEquiv T.dim (dualRev K.dual Z) Z).symm id)
    (dualRevIdx T.dim K.dual K.dim_dual Z) (revIdx_bijective T.dim K.dual K.dim_dual Z).1
    (fun y y' => Bend.value_cupW K.dual K.dim_dual mat K.cupE K.value_cupE Z y y')
  unfold cupBendMap
  refine mul_passage_ne_zero _ (submatrix_equiv_ne_zero ?_ _ (Equiv.refl _))
  rw [← Matrix.mul_assoc]
  exact hL

/-- **The left bend is injective on lines**: two bends are parallel exactly when the maps are. -/
theorem cupBendMap_smul_iff (ρ : H) (Z v' : List (Fin n))
    (W W' : Matrix (R.Reg × WordIdx T.dim v') (R.Reg × WordIdx T.dim Z) L.K) (u : L.K) :
    K.cupBendMap ρ Z v' W = u • K.cupBendMap ρ Z v' W' ↔ W = u • W' := by
  constructor
  · intro h
    by_contra hne
    exact K.cupBendMap_ne_zero ρ Z v' (sub_ne_zero.mpr hne) (by rw [K.cupBendMap_sub_smul, h, sub_self])
  · intro h
    have h0 : K.cupBendMap ρ Z v' 0 = 0 := by
      have e := K.cupBendMap_sub_smul ρ Z v' 0 0 1
      simp only [one_smul, sub_self] at e
      exact e
    have e := K.cupBendMap_sub_smul ρ Z v' (u • W') W' u
    rw [sub_self, h0] at e
    rw [h]
    exact (sub_eq_zero.mp e.symm)

/-- **The columns of the left-bent states at two labellings of one top list** (Lemma 12.7 at the column `c` on the outer
block): at the first matrix unit `e` of a block on the reference, the columns of the states are parallel exactly when
the right columns `G r_e` of the expression are. -/
theorem leftBent_col_smul_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (ρ : H) (Z : List (Fin n)) {v' : List (Fin n)} (G : Expr S Z v') (ℓ ℓ' : Expr.Labels R.Perms readers G)
    (htop : Expr.top G ℓ = Expr.top G ℓ')
    (νZ : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE Z)) (hνZ : Expr.IsOnes _ νZ) (e : R.Reg → L.K)
    (u : L.K) :
    T.unitL laws mat A readers hreaders ρ (K.leftBentE Z G) (K.leftBentLabels Z G νZ ℓ) *
        (leftMulR (R.regAlgebra laws) e ⊗ₖ (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K)) =
      u • (T.unitL laws mat A readers hreaders ρ (K.leftBentE Z G) (K.leftBentLabels Z G νZ ℓ') *
        (leftMulR (R.regAlgebra laws) e ⊗ₖ (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K))) ↔
      T.unitL laws mat A readers hreaders ρ G ℓ *
          passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) Z (leftLift T.σ Z ρ)) e =
        u • (T.unitL laws mat A readers hreaders ρ G ℓ' *
          passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) Z (leftLift T.σ Z ρ)) e) := by
  have tX := T.unitL_twistedBy (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ
    (K.leftBentE Z G) (K.leftBentLabels Z G νZ ℓ)
  have tX' := T.unitL_twistedBy (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ
    (K.leftBentE Z G) (K.leftBentLabels Z G νZ ℓ')
  have hX := T.unitL_rightLin (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ
    (K.leftBentE Z G) (K.leftBentLabels Z G νZ ℓ)
  have hX' := T.unitL_rightLin (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ
    (K.leftBentE Z G) (K.leftBentLabels Z G νZ ℓ')
  have hφ : Expr.top (K.leftBentE Z G) (K.leftBentLabels Z G νZ ℓ') =
      Expr.top (K.leftBentE Z G) (K.leftBentLabels Z G νZ ℓ) := htop.symm
  rw [hφ] at tX'
  rw [RightLinVec.colL_smul_iff_colR laws _ hX hX' tX tX' e u,
    K.unitL_leftBent_mul_rightAct hA hT ρ Z G ℓ νZ hνZ e, K.unitL_leftBent_mul_rightAct hA hT ρ Z G ℓ' νZ hνZ e,
    K.cupBendMap_smul_iff]

end LoopCaps

end SymPlGH.Evaluation.Odd.Record
