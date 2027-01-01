module

public import SymPlGH.Evaluation.Odd.Record.PermittedLoop

@[expose] public section

attribute [local simp] Function.swap

/-!
# The readers of a probe strand beside a twisted arm

Lemma 13.27 (`(β_(r,j) ⊗ 1) χ_(D_r) (1 ⊗ β_(r,i)^*) π_g^* π_g = [j = g_r(i)] π_g^* π_g`;
a reader inserted at `(r, i)` on the `μ` side becomes the point at `(r, g_r(i))` on the `λ` side, and
selection at a second slot kills the result unless that slot is the image, by orthogonality), read in the labelled
frame of Lemmas 13.25 and 13.27.

A strand of a letter `a` on the left of an expression `G` (the arm) carries a reader below the tensor product
`read a ⊗ G` and the reader of `read a` inside it. The stored list `α_h A_t` of the arm, `h` its top list and `t` its
twist, moves the slot `i` of the reader below, at the left lift `b` of the strand on the input side, to the slot
`h(i)` of the typed letter at the left lift `d = b t⁻¹` on the output side, and the readers of one typed letter are
orthogonal idempotents. So the value of the tensor product after the reader below is zero unless the slot `j` of the
reader inside is `h(i)`, and is the value of the tensor product otherwise.

* `LiftedLetters.liftedReader_mul`: the readers of a letter at one lift are orthogonal idempotents;
* `LiftedLetters.moveReader`, `LiftedLetters.liftedReader_slotAction`, `LiftedLetters.liftedReader_conj`: **the stored
  list `α_h A_t`, `t = d⁻¹ b`, carries the reader at the slot `i` at the lift `b` to the reader at the slot `h(i)` at
  the lift `d`**;
* `RecordDatum.tensorConjAt_mul_firstOn`: the tensor rule at two lifts on an input selected on the left word reads the
  first map after the moved selection;
* `LiftedLetters.unitL_read_tensor_id`: the reader of a letter beside an identity is the reader on the first factor;
* `LiftedLetters.unitL_probe_mul`: **the forcing of the reader inside by the reader below**.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

/-! ## The readers of a letter at a lift -/

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- The reader of an untyped letter at a slot is its reader at the position of the slot. -/
theorem liftedReader_eq_readerAtL (l : H) (a : Fin n) (i : Fin (readers a)) :
    T.liftedReader readers hreaders l a i = (T.readerAtL l a i.val).submatrix
      (Prod.map id (Equiv.prodPUnit (Fin (T.dim a)))) (Prod.map id (Equiv.prodPUnit (Fin (T.dim a)))) := by
  rw [T.readerAtL_eq_liftedReader hreaders l a i.val i.isLt]
  ext ⟨x, y, u⟩ ⟨x', y', u'⟩
  rfl

/-- **The readers of an untyped letter at one lift are orthogonal idempotents.** -/
theorem liftedReader_mul (laws : R.Laws) (l : H) (a : Fin n) (i j : Fin (readers a)) :
    T.liftedReader readers hreaders l a i * T.liftedReader readers hreaders l a j =
      if i = j then T.liftedReader readers hreaders l a i else 0 := by
  rw [T.liftedReader_eq_readerAtL hreaders, T.liftedReader_eq_readerAtL hreaders,
    show (Prod.map id ⇑(Equiv.prodPUnit (Fin (T.dim a))) : R.Reg × WordIdx T.dim [a] → R.Reg × Fin (T.dim a)) =
      ⇑((Equiv.refl R.Reg).prodCongr (Equiv.prodPUnit (Fin (T.dim a)))) from rfl,
    Matrix.submatrix_mul_equiv, T.readerAtL_mul laws]
  by_cases h : i = j
  · subst h
    simp
  · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp only [h', h, ite_false]
    ext p q
    simp

/-- **The slot of a reader moved by a slot permutation**: the position `h(i)` on the sort of the typed letter at the
lift `l`. -/
def moveReader (h : R.Perms) (l : H) (a : Fin n) (i : Fin (readers a)) : Fin (readers a) :=
  ⟨R.moveAt h (T.lo l a) i.val, by
    have hi : i.val < R.readerCount (T.lo l a) := by rw [hreaders]; exact i.isLt
    have hm : R.moveAt h (T.lo l a) i.val < R.readerCount (T.lo l a) := by
      simp only [RecordDatum.moveAt, hi, ↓reduceDIte]
      exact (R.readerAct h (T.lo l a) ⟨i.val, hi⟩).isLt
    rw [hreaders] at hm
    exact hm⟩

/-- **`α_h` moves the reader of an untyped letter at a lift to the moved slot.** -/
theorem liftedReader_slotAction (laws : R.Laws) (h : R.Perms) (l : H) (a : Fin n) (i : Fin (readers a)) :
    (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K)) *
        T.liftedReader readers hreaders l a i =
      T.liftedReader readers hreaders l a (T.moveReader hreaders h l a i) *
        (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K)) := by
  rw [T.liftedReader_eq_readerAtL hreaders, T.liftedReader_eq_readerAtL hreaders,
    kron_one_submatrix (Equiv.prodPUnit (Fin (T.dim a))) (R.slotAction h),
    show (Prod.map id ⇑(Equiv.prodPUnit (Fin (T.dim a))) : R.Reg × WordIdx T.dim [a] → R.Reg × Fin (T.dim a)) =
      ⇑((Equiv.refl R.Reg).prodCongr (Equiv.prodPUnit (Fin (T.dim a)))) from rfl,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, T.readerAtL_slotAction laws]
  rfl

/-- **The stored list `α_h A_t` with `t = d⁻¹ b` carries the reader at the slot `i` at the lift `b` to the reader at
the slot `h(i)` at the lift `d`** (Lemma 13.27). -/
theorem liftedReader_conj {A : H → Matrix R.Reg R.Reg L.K} (hR : TwistsReaders A T readers hreaders) (laws : R.Laws)
    (h : R.Perms) (b d : H) (a : Fin n) (i : Fin (readers a)) :
    ((R.slotAction h * A (d⁻¹ * b)) ⊗ₖ (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K)) *
        T.liftedReader readers hreaders b a i =
      T.liftedReader readers hreaders d a (T.moveReader hreaders h d a i) *
        ((R.slotAction h * A (d⁻¹ * b)) ⊗ₖ (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K)) := by
  rw [← Matrix.mul_one (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K), Matrix.mul_kronecker_mul,
    Matrix.mul_assoc, hR a b d i, ← Matrix.mul_assoc, T.liftedReader_slotAction hreaders laws h d a i,
    Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]

end LiftedLetters

/-! ## The tensor rule on a selected input -/

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}
variable {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']

omit [Fintype V] [DecidableEq V] in
/-- **The tensor rule at two lifts on an input selected on the left word** (Lemma 15.23 at a tensor node; Lemma 13.25):
with the selection `T_s` of the left word conjugated by the stored list `φ` of the second branch into `T_hs`, the left
word passed forward by `PF` and back by `PB` with `PB^{-1}(1 ⊗ φ)PF = φ ⊗ 1`, the tensor rule after the selection is
the first map after `T_hs`, beside the second map. -/
theorem tensorConjAt_mul_firstOn (laws : R.Laws) (PF PB : RefPassage R.Reg Y L.K)
    {φ ψ : Matrix R.Reg R.Reg L.K} (hφ : φ * R.mul = R.mul * (φ ⊗ₖ φ)) (hψ : φ * ψ = 1) (hψ' : ψ * φ = 1)
    (hrel : PB.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ φ) * PF.c = φ ⊗ₖ (1 : Matrix Y Y L.K))
    {Z : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K} {X : Matrix (R.Reg × V') ((R.Reg × R.Reg) × Y') L.K}
    {Ts Ths : Matrix (R.Reg × Y) (R.Reg × Y) L.K} {St : Matrix (R.Reg × Y') (R.Reg × Y') L.K}
    (hTs : RightLin (R.regAlgebra laws) PF PF Ts)
    (hconj : (φ ⊗ₖ (1 : Matrix Y Y L.K)) * Ts = Ths * (φ ⊗ₖ (1 : Matrix Y Y L.K)))
    (hUg : R.TwistedBy laws φ (atUnit (R.regAlgebra laws) X)) :
    tensorConjAt (R.regAlgebra laws) PF PB Z X * (firstOn Ts Y' * passOn PF St) =
      onFirst (atUnit (R.regAlgebra laws) Z * Ths * PB.cinv) V' *
        onSecond Y (atUnit (R.regAlgebra laws) X * St) * passFirst PF Y' := by
  obtain ⟨Uf, hUfd⟩ : ∃ U, U = atUnit (R.regAlgebra laws) Z := ⟨_, rfl⟩
  obtain ⟨Ug, hUgd⟩ : ∃ U, U = atUnit (R.regAlgebra laws) X := ⟨_, rfl⟩
  rw [← hUgd] at hUg
  rw [← hUfd, ← hUgd]
  -- `K = c_F T_s c_F^{-1}` is of left-multiplication type
  obtain ⟨K, hK⟩ : ∃ K : Matrix (Y × R.Reg) (Y × R.Reg) L.K, K = PF.c * Ts * PF.cinv := ⟨_, rfl⟩
  have hKc : ∀ z, K * ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z) =
      ((1 : Matrix Y Y L.K) ⊗ₖ rightMulR (R.regAlgebra laws) z) * K := by
    rw [hK]; exact R.comm_rightMul_of_rightLin PF PF hTs
  have hKw := eq_leftType_of_comm_rightMul (R.regAlgebra laws) hKc
  obtain ⟨w, hwd⟩ : ∃ w : Y → Y → R.Reg → L.K, w = fun v y t => ∑ u, R.unit u * K (v, t) (y, u) :=
    ⟨_, rfl⟩
  have hw : ∀ y' v y s, K (y', v) (y, s) = ∑ t, w y' y t * R.mul v (t, s) := by
    intro y' v y s; rw [hwd]; exact hKw y' v y s
  obtain ⟨Kh, hKhd⟩ : ∃ Kh : Matrix (Y × R.Reg) (Y × R.Reg) L.K,
      Kh = Matrix.of fun p q => ∑ t, (φ *ᵥ w p.1 q.1) t * R.mul p.2 (t, q.2) := ⟨_, rfl⟩
  -- the inverse forward passage through the backward one: `c_F^{-1} = (ψ ⊗ 1) c_B^{-1} (1 ⊗ φ)`
  have hFinv : PF.cinv = (ψ ⊗ₖ (1 : Matrix Y Y L.K)) * PB.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ φ) := by
    have h1 : (ψ ⊗ₖ (1 : Matrix Y Y L.K)) * PB.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ φ) * PF.c = 1 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc PB.cinv, hrel, ← Matrix.mul_kronecker_mul, hψ',
        Matrix.mul_one, Matrix.one_kronecker_one]
    calc PF.cinv = ((ψ ⊗ₖ (1 : Matrix Y Y L.K)) * PB.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ φ) * PF.c) * PF.cinv := by
          rw [h1, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc _ PF.c, PF.c_cinv, Matrix.mul_one]
  -- `c_B^{-1} K^φ = T_{φ s} c_B^{-1}`
  have hKh : PB.cinv * Kh = Ths * PB.cinv := by
    have hc := R.leftType_conj laws hφ hψ w hw
    rw [← hKhd] at hc
    calc PB.cinv * Kh
          = PB.cinv * (((1 : Matrix Y Y L.K) ⊗ₖ φ) * (PF.c * Ts * PF.cinv) * ((1 : Matrix Y Y L.K) ⊗ₖ ψ)) := by
            rw [hc, hK]
      _ = (PB.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ φ) * PF.c) * Ts * (PF.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ ψ)) := by
            simp only [Matrix.mul_assoc]
      _ = Ths * (φ ⊗ₖ (1 : Matrix Y Y L.K)) * (PF.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ ψ)) := by rw [hrel, hconj]
      _ = Ths * ((φ ⊗ₖ (1 : Matrix Y Y L.K)) * (ψ ⊗ₖ (1 : Matrix Y Y L.K))) * PB.cinv *
            (((1 : Matrix Y Y L.K) ⊗ₖ φ) * ((1 : Matrix Y Y L.K) ⊗ₖ ψ)) := by
            rw [hFinv]; simp only [Matrix.mul_assoc]
      _ = Ths * PB.cinv := by
            simp only [← Matrix.mul_kronecker_mul, hψ, Matrix.one_kronecker_one, Matrix.mul_one]
  have e1 := passFirst_firstOn (R := R) (Y' := Y') PF Ts
  rw [← hK] at e1
  have e2 := R.onSecond_kronFirst_twistedBy (Y' := Y') hUg w hw
  rw [← hKhd] at e2
  calc tensorConjAt (R.regAlgebra laws) PF PB Z X * (firstOn Ts Y' * passOn PF St)
        = onFirst (Uf * PB.cinv) V' * onSecond Y Ug * (passFirst PF Y' * firstOn Ts Y') *
            passOn PF St := by
          rw [tensorConjAt_eq, ← hUfd, ← hUgd]; simp only [Matrix.mul_assoc]
    _ = onFirst (Uf * PB.cinv) V' * (onSecond Y Ug * kronFirst K Y') *
            (passFirst PF Y' * passOn PF St) := by
          rw [e1]; simp only [Matrix.mul_assoc]
    _ = onFirst (Uf * PB.cinv) V' * (kronFirst Kh V' * onSecond Y Ug) *
            (onSecond Y St * passFirst PF Y') := by
          rw [e2, passFirst_passOn (R := R)]
    _ = onFirst (Uf * PB.cinv * Kh) V' * (onSecond Y Ug * onSecond Y St) * passFirst PF Y' := by
          rw [← R.onFirst_mul_kronFirst]; simp only [Matrix.mul_assoc]
    _ = _ := by
          rw [onSecond_mul, Matrix.mul_assoc Uf, hKh, ← Matrix.mul_assoc]

end RecordDatum

/-! ## The passages around a first factor -/

section Passes

variable {𝕜 : Type} [CommRing 𝕜]

/-- The identity on the second factor. -/
theorem onSecond_one' {Λ Y B : Type} [DecidableEq Λ] [DecidableEq Y] [DecidableEq B] :
    onSecond Y (1 : Matrix (Λ × B) (Λ × B) 𝕜) = 1 := by
  ext ⟨y, p⟩ ⟨y', p'⟩
  simp only [onSecond, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hy : y = y' <;> by_cases hp : p = p' <;> simp [hy, hp]

/-- **A first factor after a passage and its inverse at one lift**: `(T c^{-1} ⊗ I)(c ⊗ I) = T ⊗ I`. -/
theorem onFirst_mul_passFirst {L : ExactFieldPresentation} {R : RecordDatum L} {Y W : Type} [Fintype Y]
    [DecidableEq Y] [Fintype W] [DecidableEq W] (T : Matrix (R.Reg × Y) (R.Reg × Y) L.K)
    (P : RefPassage R.Reg Y L.K) :
    onFirst (T * P.cinv) W * passFirst P W = firstOn T W := by
  rw [← RecordDatum.firstOn_mul_onFirst (R := R), show onFirst P.cinv W = passFirstInv P W from rfl, Matrix.mul_assoc,
    passFirstInv_mul, Matrix.mul_one]

end Passes

/-! ## The forcing of a reader by the reader below -/

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **The reader of a letter beside an identity** at its consistent labels: the reader at the left lift of the
letter on the first factor. -/
theorem unitL_read_tensor_id (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (a : Fin n)
    (u' : List (Fin n)) (i : Fin (readers a)) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.read a) (Expr.id u'))
        ((1 : R.Perms), ((1 : R.Perms), i), (1 : R.Perms)) =
      (firstOn (T.liftedReader readers hreaders (leftLift T.σ ([a] ++ u') ρ) a i) (WordIdx T.dim u')).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim [a] u'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim [a] u')) := by
  have h1 : ∀ t : H, act t (1 : R.Perms) = 1 := fun t => RecordDatum.act_one_right laws hA t
  rw [T.unitL_tensor_ite hA hT ρ (Expr.read (S := S) a) (Expr.id (S := S) u') (1 : R.Perms) ((1 : R.Perms), i)
    (1 : R.Perms)]
  rw [show Expr.top (Expr.read (S := S) a) ((1 : R.Perms), i) = 1 from rfl,
    show Expr.top (Expr.id (S := S) u') (readers := readers) (1 : R.Perms) = 1 from rfl, h1, mul_one,
    ite_eq_left rfl, tensorConjAt_eq]
  have hZ : atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
      (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) (leftLift T.σ u' ρ)
      (Expr.read (S := S) a) ((1 : R.Perms), i)) =
        T.liftedReader readers hreaders (leftLift T.σ [a] (leftLift T.σ u' ρ)) a i := by
    have h := T.unitL_read_ite (S := S) (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA
      (leftLift T.σ u' ρ) a ((1 : R.Perms), i)
    rw [ite_eq_left rfl] at h
    exact h
  have hI : atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
      (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) ρ (Expr.id (S := S) u')
      (1 : R.Perms)) = 1 := by
    have h := T.unitL_id_ite (S := S) (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ u'
      (1 : R.Perms)
    rw [ite_eq_left rfl] at h
    exact h
  rw [hZ, hI, onSecond_one', Matrix.mul_one, ← leftLift_append T.σ [a] u' ρ, onFirst_mul_passFirst]

/-- **The reader inside a tensor product is forced by the reader below** (Lemma 13.27): after the
reader at the slot `i` of the letter `a` beside the identity of the input of the arm `G`, the value of
`read a ⊗ G` at the slot `j` is zero unless `j` is the slot `h(i)` moved by the top list `h` of the arm at the left
lift `d` of the letter on the output side, and is the value of `read a ⊗ G` otherwise. -/
theorem unitL_probe_mul (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) (a : Fin n) {u' v' : List (Fin n)} (G : Expr S u' v')
    (k : R.Perms) (j i : Fin (readers a)) (ℓG : Expr.Labels R.Perms readers G) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.read a) G) (k, ((1 : R.Perms), j), ℓG) *
        T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.read a) (Expr.id u'))
          ((1 : R.Perms), ((1 : R.Perms), i), (1 : R.Perms)) =
      if j = T.moveReader hreaders (Expr.top G ℓG) (leftLift T.σ [a] (leftLift T.σ v' ρ)) a i then
        T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.read a) G) (k, ((1 : R.Perms), j), ℓG) else 0 := by
  set b := leftLift T.σ ([a] ++ u') ρ with hb
  set d := leftLift T.σ [a] (leftLift T.σ v' ρ) with hd
  set t := nodeTwist T.σ u' v' ρ with ht
  set h := Expr.top G ℓG with hh
  have hdb : d⁻¹ * b = t := arm_twist T.σ [a] v' u' ρ
  rw [T.unitL_read_tensor_id hA hT ρ a u' i, T.unitL_tensor_ite hA hT ρ (Expr.read a) G k ((1 : R.Perms), j) ℓG]
  by_cases hk : Expr.top (Expr.read (S := S) a) ((1 : R.Perms), j) * act (nodeTwist T.σ [a] [a] (leftLift T.σ v' ρ))
      (Expr.top G ℓG) = k
  swap
  · simp only [hk, ite_false, Matrix.zero_mul, ite_self]
  simp only [hk, ite_true]
  rw [Matrix.submatrix_mul_equiv]
  -- the tensor rule on the input selected by the reader below
  have hrel := wordPassageAt_twist hT hA [a] b d h
  rw [hdb] at hrel
  have hconj := T.liftedReader_conj hreaders hR laws h b d a i
  rw [hdb] at hconj
  have hZ : atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
      (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) (leftLift T.σ v' ρ)
      (Expr.read (S := S) a) ((1 : R.Perms), j)) = T.liftedReader readers hreaders d a j := by
    have h' := T.unitL_read_ite (S := S) (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA
      (leftLift T.σ v' ρ) a ((1 : R.Perms), j)
    rw [ite_eq_left rfl] at h'
    exact h'
  have hAu : R.adj (A t) * A t = 1 := hA.adj_mul _
  have key := RecordDatum.tensorConjAt_mul_firstOn laws (wordPassageAt T.σ (T.passage laws) [a] b)
    (wordPassageAt T.σ (T.passage laws) [a] d) (R.mulHom_mul (R.slotAction_mul_eq laws _) (hA.mul_hom _))
    (ψ := R.adj (A t) * R.slotAction h⁻¹)
    (by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A _), hA.mul_adj, Matrix.one_mul, ← laws.slotAction_mul,
        mul_inv_cancel, laws.slotAction_one])
    (by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R.slotAction _), ← laws.slotAction_mul, inv_mul_cancel,
        laws.slotAction_one, Matrix.one_mul, hAu])
    hrel (Z := Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
      (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) (leftLift T.σ v' ρ)
      (Expr.read (S := S) a) ((1 : R.Perms), j))
    (X := Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
      (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) ρ G ℓG)
    (St := 1) (T.rightLin_liftedReader laws readers hreaders b a i) hconj
    (T.unitL_twistedBy (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ G ℓG)
  rw [passOn_one, Matrix.mul_one, Matrix.mul_one, hZ, T.liftedReader_mul hreaders laws d a j] at key
  rw [key]
  by_cases hj : j = T.moveReader hreaders h d a i
  · rw [ite_eq_left hj, ite_eq_left hj, tensorConjAt_eq, hZ]
  · rw [ite_eq_right hj, ite_eq_right hj, Matrix.zero_mul]
    have h0 : onFirst (0 : Matrix (R.Reg × WordIdx T.dim [a]) (WordIdx T.dim [a] × R.Reg) L.K) (WordIdx T.dim v') =
        0 := by
      ext p q
      simp [onFirst]
    rw [h0, Matrix.zero_mul, Matrix.zero_mul]
    ext p q
    simp

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
