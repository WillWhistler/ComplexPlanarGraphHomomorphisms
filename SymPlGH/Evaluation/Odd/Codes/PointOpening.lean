module

public import SymPlGH.Evaluation.Odd.Codes.BimBlockReading
public import SymPlGH.Evaluation.Odd.Codes.LetterBlocks
public import SymPlGH.Evaluation.Odd.Fine.OpenedBimodule
public import SymPlGH.Evaluation.Odd.Fine.MatrixRefFrobenius

/-!
# The reference of one slot of each sort in coordinates of its points, and its openings
(Section 15 and Lemma 13.19)

Section 15 (with `A := O_L ⊗ O_R` with one slot of each sort, `X_` is the bundle of `X`, the ordinary
Hilbert space underlying `X` as a bimodule over `A`, and for an original word `T`,
`U_A(X ⊗_A F_A(T)) = X_ ⊗ T` and `U_A(F_A(T) ⊗_A X) = T ⊗ X_`; the source
identification), Section 13 (a passage natural for COPY is a magic array) and Lemma 13.19 (the opening
`F(Y) = A ⊗ Y`, right action `(m ⊗ I)(I ⊗ c⁻¹)`).

A commutative reference with `r` points in the coordinates of its points is the COPY product on `Fin r` with
the vector of ones as unit (`pointRefMul`, `pointRefUnit`); its algebra of left multiplications `pointRef r` is
the algebra of diagonal matrices (`pointRef_mem_iff`). Its chart `refPointChart r` has the points `Fin r`, every
block of size one, and reads a diagonal matrix by its diagonal entries; so the reading by blocks of the
bimodules over it (`pointReading r := bimBlockReadingOf _ (refPointChart r)`, full) has the points of the
reference as its points.

A magic array of projections `c` (the passage of the reference through a physical letter `Y`, natural for COPY,
Section 13) opens `Y` as a bimodule over the reference (`pointOpening c hc`, the opening `A ⊗ Y` of Lemma 13.19).
The `(a, b)` corner of the opening is `E_a Q_(ba) E_aᴴ`, `Q_(ba)` the passage block of `c` from `a` to `b` and
`E_a = e_a ⊗ 1` (`cornerP_pointOpening`). So the coordinates of the `(a, b)` block of the reading give an
isometry `J = E_aᴴ W` of the block into `Y` with `J Jᴴ = Q_(ba)` (`openingJ_iso`, `openingJ_range`): the blocks of
the opened letter are the ranges of the passage blocks of the reference (the source identification).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

section Reference

variable (r : ℕ)

/-- The COPY product on the points `Fin r`. -/
abbrev pointRefMul : Matrix (Fin r) (Fin r × Fin r) ℂ := (coordinateCopy (C := Fin r))ᴴ

/-- The unit of the COPY product, the vector of ones. -/
abbrev pointRefUnit : Matrix (Fin r) Unit ℂ := onesCol (Fin r)

/-- The point reference is a special dagger Frobenius matrix algebra. -/
theorem pointRef_laws : SpecialDaggerFrobeniusMatrix (pointRefMul r) (pointRefUnit r) 1 :=
  coordinateCopy_specialDaggerFrobenius

/-- **The commutative reference with `r` points**, as its algebra of left multiplications. -/
abbrev pointRef : StarSubalgebra ℂ (Matrix (Fin r) (Fin r) ℂ) := regularAlg (pointRefMul r) (pointRef_laws r)

variable {r}

/-- The entry of the point reference multiplication at `(i, (a, b))` is `1` when `a = i` and `b =
    i`, and `0` otherwise. -/
theorem pointRefMul_apply (i a b : Fin r) : pointRefMul r i (a, b) = if a = i ∧ b = i then 1 else 0 := by
  simp only [pointRefMul, conjTranspose_apply, coordinateCopy, Prod.mk.injEq]
  split_ifs <;> simp

/-- The entry of `T` times the point reference multiplication at `(i, (a, b))` is `T i a` when `a =
    b`, and `0` otherwise. -/
theorem mul_pointRefMul_apply (T : Matrix (Fin r) (Fin r) ℂ) (i a b : Fin r) :
    (T * pointRefMul r) i (a, b) = if a = b then T i a else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · rw [pointRefMul_apply]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro t _ ht
    rw [pointRefMul_apply, ite_eq_right (fun h => ht h.1.symm), mul_zero]
  · simp

/-- The entry of the point reference multiplication after `T ⊗ₖ 1` at `(i, (a, b))` is `T i a` when
    `i = b`, and `0` otherwise. -/
theorem pointRefMul_mul_kron_apply (T : Matrix (Fin r) (Fin r) ℂ) (i a b : Fin r) :
    (pointRefMul r * (T ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))) i (a, b) = if i = b then T i a else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · rw [pointRefMul_apply, kroneckerMap_apply, Matrix.one_apply]
      simp
    · intro s _ hs
      rw [pointRefMul_apply, ite_eq_right (fun h => hs h.2), zero_mul]
    · simp
  · intro t _ ht
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [pointRefMul_apply, ite_eq_right (fun h => ht h.1), zero_mul]
  · simp

/-- **The algebra of left multiplications is the algebra of diagonal matrices.** -/
theorem pointRef_mem_iff (T : Matrix (Fin r) (Fin r) ℂ) : T ∈ pointRef r ↔ ∀ i j, i ≠ j → T i j = 0 := by
  rw [mem_regularAlg]
  constructor
  · intro h i j hij
    have e := congrFun (congrFun h i) (j, j)
    rw [mul_pointRefMul_apply, pointRefMul_mul_kron_apply, ite_eq_left rfl, ite_eq_right hij] at e
    exact e
  · intro h
    ext i ⟨a, b⟩
    rw [mul_pointRefMul_apply, pointRefMul_mul_kron_apply]
    by_cases hab : a = b
    · subst hab
      by_cases hia : i = a
      · subst hia; simp
      · simp [hia, h i a hia]
    · by_cases hib : i = b
      · subst hib
        simp [hab, h i a (fun e => hab e.symm)]
      · simp [hab, hib]

/-- Diagonal matrices lie in the point reference. -/
theorem diagonal_mem_pointRef (f : Fin r → ℂ) : diagonal f ∈ pointRef r :=
  (pointRef_mem_iff _).mpr fun _ _ h => diagonal_apply_ne _ h

/-- A diagonal matrix unit is a diagonal indicator. -/
theorem single_eq_diagonal (a : Fin r) : Matrix.single a a (1 : ℂ) = diagonal (Pi.single a 1) := by
  ext i j
  rw [Matrix.single_apply, diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases h : a = i
    · subst h; simp
    · simp [h, Ne.symm h]
  · rw [ite_eq_right (fun e => hij (e.1.symm.trans e.2)), ite_eq_right hij]

/-- Diagonal matrix units lie in the point reference. -/
theorem single_mem_pointRef (a : Fin r) : Matrix.single a a (1 : ℂ) ∈ pointRef r := by
  rw [single_eq_diagonal]
  exact diagonal_mem_pointRef _

/-- Elements of the point reference are diagonal. -/
theorem eq_diagonal_of_mem {T : Matrix (Fin r) (Fin r) ℂ} (hT : T ∈ pointRef r) :
    T = diagonal fun i => T i i := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · rw [diagonal_apply_ne _ h]; exact (pointRef_mem_iff T).mp hT i j h

/-- The left action of the point reference is diagonal. -/
theorem leftAction_pointRef (v : Matrix (Fin r) Unit ℂ) :
    frobeniusLeftAction (pointRefMul r) v = diagonal fun i => v i () := by
  ext i j
  rw [Structure.frobeniusLeftAction_apply, Finset.sum_eq_single i]
  · rw [pointRefMul_apply, diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [ite_eq_right (fun e => h e.2.symm), ite_eq_right h, zero_mul]
  · intro t _ ht
    rw [pointRefMul_apply, ite_eq_right (fun e => ht e.1), zero_mul]
  · simp

/-- The standard form of the COPY reference: the counit is the trace of the left multiplication. -/
theorem pointRef_std : ∀ a, ((pointRefUnit r)ᴴ * a) () () = (frobeniusLeftAction (pointRefMul r) a).trace := by
  intro a
  rw [leftAction_pointRef, trace_diagonal, Matrix.mul_apply]
  simp [onesCol]

/-- The reference read at its points. -/
def pointRefChi : pointRef r →ₐ[ℂ] (Fin r → Matrix Unit Unit ℂ) where
  toFun T a := Matrix.of fun _ _ => (T : Matrix (Fin r) (Fin r) ℂ) a a
  map_one' := by
    funext a
    ext u v
    simp
  map_mul' T S := by
    funext a
    ext u v
    have hT := eq_diagonal_of_mem T.2
    have hS := eq_diagonal_of_mem S.2
    simp only [Pi.mul_apply, Matrix.of_apply, Matrix.mul_apply, Fintype.univ_unit, Finset.sum_singleton]
    change ((T : Matrix (Fin r) (Fin r) ℂ) * (S : Matrix (Fin r) (Fin r) ℂ)) a a = _
    rw [hT, hS, diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq, diagonal_apply_eq]
  map_zero' := by
    funext a
    ext u v
    simp
  map_add' T S := by
    funext a
    ext u v
    simp
  commutes' c := by
    funext a
    ext u v
    simp [Algebra.algebraMap_eq_smul_one]

/-- The point chart reads the diagonal entries. -/
theorem pointRefChi_apply (T : pointRef r) (a : Fin r) (u v : Unit) :
    pointRefChi T a u v = (T : Matrix (Fin r) (Fin r) ℂ) a a := rfl

/-- The point chart is bijective. -/
theorem pointRefChi_bijective : Function.Bijective (pointRefChi (r := r)) := by
  constructor
  · intro T S h
    apply Subtype.ext
    rw [eq_diagonal_of_mem T.2, eq_diagonal_of_mem S.2]
    congr 1
    funext i
    have := congrFun (congrFun (congrFun h i) ()) ()
    simpa [pointRefChi_apply] using this
  · intro f
    refine ⟨⟨diagonal fun i => f i () (), diagonal_mem_pointRef _⟩, ?_⟩
    funext a
    ext u v
    rw [pointRefChi_apply]
    simp only [diagonal_apply_eq]

variable (r)

/-- **The chart of the points of the reference**: blocks of size one, a diagonal matrix read by its
diagonal entries. -/
abbrev refPointChart : RefChart (pointRef r) where
  Pt := Fin r
  I _ := Unit
  o _ := ()
  χ := AlgEquiv.ofBijective pointRefChi pointRefChi_bijective
  χ_star T a := by
    ext u v
    simp only [AlgEquiv.ofBijective_apply, pointRefChi_apply, conjTranspose_apply]
    rfl

variable {r}

/-- The chart map of the point chart sends `T` at the point `a` to the constant matrix with entry
    `T a a`. -/
theorem refPointChart_chi (T : pointRef r) (a : Fin r) :
    (refPointChart r).χ T a = Matrix.of fun _ _ => (T : Matrix (Fin r) (Fin r) ℂ) a a := rfl

/-- The minimal projection of the chart at a point is the projection onto that point. -/
theorem refPointChart_e (a : Fin r) :
    ((refPointChart r).e a : Matrix (Fin r) (Fin r) ℂ) = Matrix.single a a 1 := by
  have h : (refPointChart r).χ ⟨Matrix.single a a 1, single_mem_pointRef a⟩ =
      Pi.single a (Matrix.single () () 1) := by
    funext b
    ext u v
    rw [refPointChart_chi]
    by_cases h : b = a
    · subst h; simp
    · simp [Ne.symm h]
  have e : (refPointChart r).e a = ⟨Matrix.single a a 1, single_mem_pointRef a⟩ := by
    change (refPointChart r).χ.symm (Pi.single a (Matrix.single () () 1)) = _
    rw [← h, AlgEquiv.symm_apply_apply]
  rw [e]

variable (r)

end Reference

section Opening

variable {r : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] (c : Matrix (Y × Fin r) (Fin r × Y) ℂ)
  (hc : CheckerboardBlockProjections c)

/-- The whole reference as its own corner. -/
theorem pointRef_corner : CornerData (pointRef r) (1 : Matrix (Fin r) (Fin r) ℂ) :=
  ⟨by rw [conjTranspose_one, Matrix.mul_one], fun T _ => by
    rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]⟩

/-- The identity lies in the point reference. -/
theorem one_mem_pointRef : (1 : Matrix (Fin r) (Fin r) ℂ) * (1 : Matrix (Fin r) (Fin r) ℂ)ᴴ ∈ pointRef r := by
  rw [conjTranspose_one, Matrix.mul_one]
  exact one_mem _

include hc in
/-- **A magic array is natural for the COPY product**, in the index form of the opening. -/
theorem point_pass_mul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * pointRefMul r t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * pointRefMul r v (t, s) := by
  intro y' v x y'' y
  have hrow := congrFun (congrFun (hc.rowProduct v x y'') y') y
  rw [Matrix.mul_apply] at hrow
  have lhs : (∑ t, c (y', v) (t, y) * pointRefMul r t (x, y'')) =
      if x = y'' then c (y', v) (x, y) else 0 := by
    rw [Finset.sum_eq_single x]
    · rw [pointRefMul_apply]
      by_cases h : x = y''
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro t _ ht
      rw [pointRefMul_apply, ite_eq_right (fun e => ht e.1.symm), mul_zero]
    · simp
  have rhs : (∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * pointRefMul r v (t, s)) =
      ∑ y₁, c (y', v) (x, y₁) * c (y₁, v) (y'', y) := by
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single v]
      · rw [pointRefMul_apply, ite_eq_left ⟨rfl, rfl⟩, mul_one, mul_comm]
      · intro t _ ht
        rw [pointRefMul_apply, ite_eq_right (fun e => ht e.1), mul_zero]
      · simp
    · intro s _ hs
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [pointRefMul_apply, ite_eq_right (fun e => hs e.2), mul_zero]
    · simp
  rw [lhs, rhs]
  simp only [passageBlock] at hrow
  rw [hrow]
  by_cases h : x = y''
  · subst h; simp [passageBlock]
  · simp [h]

/-- **The opening of a physical letter as a bimodule over the reference** (Lemma 13.19): `A ⊗ Y` with the left
multiplication and the right action through the passage `c` (the bimodule `openedStrandBim` at the whole
reference, on the coordinates `Fin r × Y`). -/
abbrev pointOpeningBim : RefBimodule (pointRef r) where
  ι := Fin r × Y
  left := (openedStrandBim (pointRef_laws r) pointRef_corner one_mem_pointRef hc.unitary.1 hc.unitary.2
    pointRef_std (point_pass_mul c hc)).left
  right := (openedStrandBim (pointRef_laws r) pointRef_corner one_mem_pointRef hc.unitary.1 hc.unitary.2
    pointRef_std (point_pass_mul c hc)).right
  left_star := (openedStrandBim (pointRef_laws r) pointRef_corner one_mem_pointRef hc.unitary.1 hc.unitary.2
    pointRef_std (point_pass_mul c hc)).left_star
  right_star := (openedStrandBim (pointRef_laws r) pointRef_corner one_mem_pointRef hc.unitary.1 hc.unitary.2
    pointRef_std (point_pass_mul c hc)).right_star
  commute := (openedStrandBim (pointRef_laws r) pointRef_corner one_mem_pointRef hc.unitary.1 hc.unitary.2
    pointRef_std (point_pass_mul c hc)).commute

variable (Y) in
/-- The point `a` placed on the reference factor of the opening. -/
def refPointCol (a : Fin r) : Matrix (Fin r × Y) Y ℂ :=
  Matrix.of fun p y => if p.1 = a ∧ p.2 = y then 1 else 0

/-- The point columns are isometries. -/
theorem refPointCol_iso (a : Fin r) : (refPointCol Y a)ᴴ * refPointCol Y a = 1 := by
  ext y z
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single y]
    · simp [conjTranspose_apply, refPointCol, Matrix.one_apply]
    · intro w _ hw
      simp [conjTranspose_apply, refPointCol, hw]
    · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun w _ => ?_
    simp [conjTranspose_apply, refPointCol, hi]
  · simp

/-- The left action of the point opening is `T ⊗ₖ 1`. -/
theorem pointOpeningBim_left (T : pointRef r) :
    (pointOpeningBim c hc).left T = (T : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  change ((1 : Matrix (Fin r) (Fin r) ℂ)ᴴ * (T : Matrix (Fin r) (Fin r) ℂ) * 1) ⊗ₖ (1 : Matrix Y Y ℂ) = _
  rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- The right action of the point opening is the opened right action. -/
theorem pointOpeningBim_right (T : pointRef r) :
    (pointOpeningBim c hc).right (op T) =
      openedRight (pointRefMul r) (pointRefUnit r) c (T : Matrix (Fin r) (Fin r) ℂ) := by
  change ((1 : Matrix (Fin r) (Fin r) ℂ)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
      openedRight (pointRefMul r) (pointRefUnit r) c (T : Matrix (Fin r) (Fin r) ℂ) *
      ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (1 : Matrix Y Y ℂ)) = _
  rw [conjTranspose_one, one_kronecker_one, Matrix.one_mul, Matrix.mul_one]

/-- The right multiplication by a point is its diagonal matrix unit. -/
theorem frobRight_single (b : Fin r) :
    frobRight (pointRefMul r) (Matrix.single b b (1 : ℂ) * pointRefUnit r) = Matrix.single b b 1 := by
  rw [single_eq_diagonal]
  ext i j
  simp only [frobRight, of_apply]
  rw [Finset.sum_eq_single i]
  · rw [pointRefMul_apply, diagonal_mul, diagonal_apply]
    simp only [onesCol, of_apply, mul_one]
    by_cases hij : j = i
    · subst hij; simp
    · rw [ite_eq_right (fun e => hij e.1), ite_eq_right (Ne.symm hij), zero_mul]
  · intro k _ hk
    rw [pointRefMul_apply, ite_eq_right (fun e => hk e.2), zero_mul]
  · simp

/-- A diagonal unit tensored with the identity selects rows. -/
theorem single_kron_mul {N : Type} [Fintype N] (a : Fin r) (M : Matrix (Fin r × Y) N ℂ) :
    (Matrix.single a a (1 : ℂ) ⊗ₖ (1 : Matrix Y Y ℂ)) * M = Matrix.of fun p n => if p.1 = a then M p n else 0 := by
  ext ⟨i, y⟩ n
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single y]
    · rw [kroneckerMap_apply, one_apply_eq, mul_one, Matrix.single_apply, of_apply]
      by_cases h : i = a
      · subst h; simp
      · rw [ite_eq_right (fun e => h e.1.symm), ite_eq_right h, zero_mul]
    · intro y' _ hy'
      rw [kroneckerMap_apply, one_apply_ne (Ne.symm hy'), mul_zero, zero_mul]
    · simp
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun y' _ => ?_
    rw [kroneckerMap_apply, Matrix.single_apply, ite_eq_right (fun e => hi' e.2.symm), zero_mul, zero_mul]
  · simp

/-- The identity tensored with a diagonal unit selects rows. -/
theorem kron_single_mul {N : Type} [Fintype N] (b : Fin r) (M : Matrix (Y × Fin r) N ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ Matrix.single b b (1 : ℂ)) * M = Matrix.of fun p n => if p.2 = b then M p n else 0 := by
  ext ⟨w, k⟩ n
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single w]
  · rw [Finset.sum_eq_single b]
    · rw [kroneckerMap_apply, one_apply_eq, one_mul, Matrix.single_apply, of_apply]
      by_cases h : k = b
      · subst h; simp
      · rw [ite_eq_right (fun e => h e.1.symm), ite_eq_right h, zero_mul]
    · intro k' _ hk'
      rw [kroneckerMap_apply, Matrix.single_apply, ite_eq_right (fun e => hk' e.2.symm), mul_zero, zero_mul]
    · simp
  · intro w' _ hw'
    refine Finset.sum_eq_zero fun k' _ => ?_
    rw [kroneckerMap_apply, one_apply_ne (Ne.symm hw'), zero_mul, zero_mul]
  · simp

include hc in
/-- The corner `(l(e_a) ⊗ 1) cᴴ (1 ⊗ R(e_b)) c` in matrices. -/
theorem corner_matrix (a b : Fin r) :
    (Matrix.single a a (1 : ℂ) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Matrix.single b b (1 : ℂ)) * c) =
      refPointCol Y a * passageBlock c b a * (refPointCol Y a)ᴴ := by
  rw [Matrix.mul_assoc cᴴ, kron_single_mul, single_kron_mul]
  have hherm : ∀ y w, star (c (w, b) (a, y)) = c (y, b) (a, w) := by
    intro y w
    have := congrFun (congrFun (hc.hermitian b a) y) w
    simpa [passageBlock, conjTranspose_apply] using this
  ext ⟨i, y⟩ ⟨j, z⟩
  have rhs : (refPointCol Y a * passageBlock c b a * (refPointCol Y a)ᴴ) (i, y) (j, z) =
      if i = a ∧ j = a then c (y, b) (a, z) else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single z]
    · rw [Matrix.mul_apply, Finset.sum_eq_single y]
      · simp only [refPointCol, of_apply, conjTranspose_apply, passageBlock]
        by_cases hi : i = a
        · subst hi
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        · simp [hi]
      · intro w _ hw
        simp [refPointCol, Ne.symm hw]
      · simp
    · intro w _ hw
      simp [refPointCol, conjTranspose_apply, Ne.symm hw]
    · simp
  rw [rhs, of_apply]
  by_cases hi : i = a
  · subst hi
    have hrow := congrFun (congrFun (hc.rowProduct b i j) y) z
    simp only [passageBlock, Matrix.mul_apply] at hrow
    rw [ite_eq_left rfl, Matrix.mul_apply, Fintype.sum_prod_type]
    have e1 : (∑ w, ∑ k, cᴴ (i, y) (w, k) * (Matrix.of fun p n => if p.2 = b then c p n else 0) (w, k) (j, z)) =
        ∑ w, c (y, b) (i, w) * c (w, b) (j, z) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_eq_single b]
      · rw [of_apply, ite_eq_left rfl, conjTranspose_apply, hherm]
      · intro k _ hk
        rw [of_apply, ite_eq_right hk, mul_zero]
      · simp
    rw [e1, hrow]
    by_cases hj : i = j
    · subst hj; simp [passageBlock]
    · rw [ite_eq_right hj, ite_eq_right (fun e => hj e.2.symm)]
      rfl
  · rw [ite_eq_right hi, ite_eq_right (fun e => hi e.1)]

include hc in
/-- **The corner of the opened letter at the points `a`, `b`** is `E_a Q_(ba) E_aᴴ`. -/
theorem cornerP_pointOpening (a b : Fin r) :
    (pointOpeningBim c hc).cornerP (refPointChart r) a b =
      refPointCol Y a * passageBlock c b a * (refPointCol Y a)ᴴ := by
  unfold RefBimodule.cornerP
  rw [pointOpeningBim_left, pointOpeningBim_right, refPointChart_e, refPointChart_e]
  unfold openedRight
  rw [frobRight_single]
  exact corner_matrix c hc a b

/-- **The identification of a block of the opened letter with the range of a passage block** (Section 15, the
source identification): `J = E_aᴴ W`. -/
def openingJ (a b : Fin r) : Matrix Y ((pointOpeningBim c hc).blockIdx (refPointChart r) a b) ℂ :=
  (refPointCol Y a)ᴴ * (pointOpeningBim c hc).cornerW (refPointChart r) a b

/-- The opening isometries between points are isometries. -/
theorem openingJ_iso (a b : Fin r) : (openingJ c hc a b)ᴴ * openingJ c hc a b = 1 :=
  blockJ_iso (refPointCol_iso a) ((pointOpeningBim c hc).cornerW_iso (refPointChart r) a b)
    (by rw [(pointOpeningBim c hc).cornerW_range (refPointChart r) a b, cornerP_pointOpening])

/-- The range of the opening isometry is the passage block. -/
theorem openingJ_range (a b : Fin r) : openingJ c hc a b * (openingJ c hc a b)ᴴ = passageBlock c b a :=
  blockJ_range (refPointCol_iso a)
    (by rw [(pointOpeningBim c hc).cornerW_range (refPointChart r) a b, cornerP_pointOpening])

end Opening

end SymPlGH.Evaluation.Odd.Codes
