module

public import SymPlGH.Evaluation.Odd.Record.LoopReading
public import SymPlGH.Evaluation.Odd.Record.TwistKernel
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftAdjoint
public import SymPlGH.Evaluation.Odd.Record.Loop
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal

@[expose] public section

attribute [local simp] Function.swap

/-!
# The loop transport at the lifts

Section 13 (the loop transport: a closed one-output test at `p` is enclosed in `m` nested closed loops of
`X_m, …, X_1`, `X_m` innermost, each the genuine cap of its letter glued to its mirror, with the reader of the letter
on the loop), Section 12 (the loop of `X` around a nonnegative central test reads at a block `b` a positive multiple
of the test at `l(b)`), Section 14 (if two pairs are connected by selected old letters, a closed test is transported
by enclosing it in their nested loops with the specified selections, the lifted types matching since the second side
of each loop is dual to the first; the loops of the unselected carriers, where each nonzero block of the carrier
contributes a strictly positive weight).

In the calculus of terms with lifts (`twX`), a closed expression `D` is read at a pair `(ρ, c)` of a right lift and a
block by the coordinate at the first matrix unit of `c` of its value applied to the unit (`twValue`, `twReadAt`). The
loop of a letter `a` around `D` is the closed expression
`cup (a^∨ a) ; (1_(a^∨) ⊗ (D ⊗ Θ_a)) ; cap (a^∨ a)`, with the genuine cup and cap of the pair word `a^∨ a`, `D` in
the region on the left of `a` and the reader of `a` on its strand (`LoopCaps.loop1S`), or the identity of `a` for the
unselected carrier (`LoopCaps.loop1U`); the loop of a word nests the loops of its letters, the first letter innermost
(`LoopCaps.loopS`, `LoopCaps.loopU`). The labels of the loop are the list `1` at its own nodes, the given reader
slots at its readers and the labels of `D` (`LoopCaps.loopLS`, `LoopCaps.loopLU`); the inner region is at the left lift
of the word (`leftLift T.σ W ρ`), the outer at its right lift `ρ`.

* `LoopCaps`: the genuine cups and caps of the pair words of the letters, natural at every lift.
* `twValue`, `twReadAt`: the value and the reading at a block of a closed expression at a right lift.
* `RecordDatum.cable_loopMap_cable`: the loop of the left letter of a cable, passed through the cable, acts on the
  right letter alone.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

/-! ## The loop of the left letter of a cable -/

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}
variable {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- The passage of a cable is the second passage on the right factor after passing the first strand. -/
theorem cable_c_passFirst (P₁ : RefPassage R.Reg Y₁ L.K) (P₂ : RefPassage R.Reg Y₂ L.K) :
    (P₁.cable P₂).c = ((1 : Matrix Y₁ Y₁ L.K) ⊗ₖ P₂.c).submatrix (Equiv.prodAssoc Y₁ Y₂ R.Reg) id *
      passFirst P₁ Y₂ := by
  show _ * _ = _ * _
  congr 1

/-- The inverse passage of a cable is the inverse first-strand passage followed by the inverse second passage on the
right factor. -/
theorem cable_cinv_passFirstInv (P₁ : RefPassage R.Reg Y₁ L.K) (P₂ : RefPassage R.Reg Y₂ L.K) :
    (P₁.cable P₂).cinv = passFirstInv P₁ Y₂ *
      ((1 : Matrix Y₁ Y₁ L.K) ⊗ₖ P₂.cinv).submatrix id (Equiv.prodAssoc Y₁ Y₂ R.Reg) := by
  show _ * _ = _ * _
  congr 1

/-- **The loop of the left letter of a cable, passed through the cable, acts on the right letter alone**:
`c_(Y₁Y₂) c_(Y₁)^{-1} (1 ⊗ W) c_(Y₁) c_(Y₁Y₂)^{-1} = 1_(Y₁) ⊗ c_(Y₂) W c_(Y₂)^{-1}`. -/
theorem cable_loopMap_cable (P₁ : RefPassage R.Reg Y₁ L.K) (P₂ : RefPassage R.Reg Y₂ L.K)
    (W : Matrix (R.Reg × Y₂) (R.Reg × Y₂) L.K) :
    (P₁.cable P₂).c * R.loopMap P₁ W * (P₁.cable P₂).cinv =
      Matrix.of fun p q => if p.1.1 = q.1.1 then (P₂.c * W * P₂.cinv) (p.1.2, p.2) (q.1.2, q.2) else 0 := by
  rw [cable_c_passFirst, cable_cinv_passFirstInv, loopMap]
  have h1 : ((1 : Matrix Y₁ Y₁ L.K) ⊗ₖ P₂.c).submatrix (Equiv.prodAssoc Y₁ Y₂ R.Reg) id * passFirst P₁ Y₂ *
      (passFirstInv P₁ Y₂ * onSecond Y₁ W * passFirst P₁ Y₂) *
      (passFirstInv P₁ Y₂ * ((1 : Matrix Y₁ Y₁ L.K) ⊗ₖ P₂.cinv).submatrix id (Equiv.prodAssoc Y₁ Y₂ R.Reg)) =
      ((1 : Matrix Y₁ Y₁ L.K) ⊗ₖ P₂.c).submatrix (Equiv.prodAssoc Y₁ Y₂ R.Reg) id * onSecond Y₁ W *
        ((1 : Matrix Y₁ Y₁ L.K) ⊗ₖ P₂.cinv).submatrix id (Equiv.prodAssoc Y₁ Y₂ R.Reg) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (passFirst P₁ Y₂) (passFirstInv P₁ Y₂), passFirst_mul_inv, Matrix.one_mul,
      ← Matrix.mul_assoc (passFirst P₁ Y₂) (passFirstInv P₁ Y₂), passFirst_mul_inv, Matrix.one_mul]
  rw [h1]
  ext ⟨⟨y₁, y₂⟩, s⟩ ⟨⟨y₁', y₂'⟩, r⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, onSecond,
    Matrix.of_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, id]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- **The value of a loop through the cable of a pair word** (the loop of a letter in the reference tree): the cap of
the pair word through its passage, the left letter passed around `W` on the right letter, and the cup of the pair word
through its passage give, at the unit, `∑_(z,z') cap(z) [z₁ = z'₁] (c_2 W c_2^{-1})((z₂, s), (z'₂, r)) cup(z')`; the
passage of the left letter cancels. -/
theorem loop_value_trace (P₁ : RefPassage R.Reg Y₁ L.K) (P₂ : RefPassage R.Reg Y₂ L.K) {Z : Type} [Fintype Z]
    [DecidableEq Z] (e : Z ≃ Y₁ × Y₂) (Pz : RefPassage R.Reg Z L.K)
    (hc : Pz.c = (P₁.cable P₂).c.submatrix (Equiv.prodCongr e (Equiv.refl R.Reg))
      (Equiv.prodCongr (Equiv.refl R.Reg) e))
    (hcinv : Pz.cinv = (P₁.cable P₂).cinv.submatrix (Equiv.prodCongr (Equiv.refl R.Reg) e)
      (Equiv.prodCongr e (Equiv.refl R.Reg)))
    (W : Matrix (R.Reg × Y₂) (R.Reg × Y₂) L.K) (Ncup : Matrix Z Unit L.K) (Ncap : Matrix Unit Z L.K) (s r : R.Reg) :
    (conjugate Pz (RefPassage.trivial R.Reg L.K) Ncap *
        (R.loopMap P₁ W).submatrix (Equiv.prodCongr (Equiv.refl R.Reg) e) (Equiv.prodCongr (Equiv.refl R.Reg) e) *
        conjugate (RefPassage.trivial R.Reg L.K) Pz Ncup) (s, ()) (r, ()) =
      ∑ z, ∑ z', Ncap () z * ((if (e z).1 = (e z').1 then (P₂.c * W * P₂.cinv) ((e z).2, s) ((e z').2, r) else 0) *
        Ncup z' ()) := by
  have hmid : Pz.c * (R.loopMap P₁ W).submatrix (Equiv.prodCongr (Equiv.refl R.Reg) e)
      (Equiv.prodCongr (Equiv.refl R.Reg) e) * Pz.cinv =
      ((P₁.cable P₂).c * R.loopMap P₁ W * (P₁.cable P₂).cinv).submatrix (Equiv.prodCongr e (Equiv.refl R.Reg))
        (Equiv.prodCongr e (Equiv.refl R.Reg)) := by
    rw [hc, hcinv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  have hsplit : conjugate Pz (RefPassage.trivial R.Reg L.K) Ncap *
      (R.loopMap P₁ W).submatrix (Equiv.prodCongr (Equiv.refl R.Reg) e) (Equiv.prodCongr (Equiv.refl R.Reg) e) *
      conjugate (RefPassage.trivial R.Reg L.K) Pz Ncup =
      (RefPassage.trivial R.Reg L.K).cinv * (Ncap ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) *
        (Pz.c * (R.loopMap P₁ W).submatrix (Equiv.prodCongr (Equiv.refl R.Reg) e)
          (Equiv.prodCongr (Equiv.refl R.Reg) e) * Pz.cinv) *
        (Ncup ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) * (RefPassage.trivial R.Reg L.K).c := by
    simp only [conjugate, Matrix.mul_assoc]
  rw [hsplit, hmid, cable_loopMap_cable]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, Fintype.sum_prod_type, RefPassage.trivial, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
    id]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Fintype.sum_unique, mul_one, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
  split_ifs
  · simp only [Finset.mul_sum, Finset.sum_mul, PUnit.default_eq_unit]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  · simp

/-- **The tensor rule with the identity on the left** is the loop of the left word: `c^{-1} (1 ⊗ W) c`. -/
theorem tensorConjVal_one_left (P : RefPassage R.Reg Y₁ L.K) (W : Matrix (R.Reg × Y₂) (R.Reg × Y₂) L.K) :
    tensorConjVal P P (1 : Matrix (R.Reg × Y₁) (R.Reg × Y₁) L.K) W = R.loopMap P W := by
  ext ⟨r, y', w'⟩ ⟨b, y, w⟩
  rw [loopMap_apply]
  simp only [tensorConjVal, Matrix.of_apply, Matrix.one_mul]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  exact Finset.sum_comm

/-- **The tensor rule with a closed left map** carries nothing past the empty left word: the left map multiplies on
the left of the reference. -/
theorem tensorConjVal_trivial {V' Y' : Type} [Fintype Y'] [DecidableEq Y']
    (z : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K) (x : Matrix (R.Reg × V') (R.Reg × Y') L.K)
    (p : R.Reg × (Unit × V')) (q : R.Reg × (Unit × Y')) :
    tensorConjVal (RefPassage.trivial R.Reg L.K) (RefPassage.trivial R.Reg L.K) z x p q =
      ∑ t, z (p.1, ()) (t, ()) * x (t, p.2.2) (q.1, q.2.2) := by
  simp only [tensorConjVal, Matrix.of_apply, Matrix.mul_apply, RefPassage.trivial, Fintype.sum_prod_type,
    Fintype.sum_unique, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single q.1 (fun b _ hb => by simp [hb]) (by simp)]
  simp

end RecordDatum

/-! ## The value and the reading of a closed expression at a block -/

section Readings

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws) {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx T.dim [a]) (R.Reg × WordIdx T.dim [a]) L.K)

/-- **The value of a closed expression at a right lift**: its value at the unit applied to the unit of the reference
(Section 13: the output of a closed one-output test). -/
def twValue (ρ : H) (E : Expr S [] []) (ℓ : Expr.Labels R.Perms readers E) : R.Reg → L.K :=
  fun s => (twX R laws T mat A readers Θ ρ E ℓ *ᵥ twUnitVec (R := R) (T := T)) (s, ())

/-- **The reading of a closed expression at the pair `(ρ, c)`** (Sections 13 and 14: a closed scalar at an exterior
pair with some point positions left open is read at the character of that block): the coordinate of its value at the
first matrix unit of the block `c`. For a central value this is its character at `c`. -/
def twReadAt (M : MoritaLines R laws) (c : Fin M.blocks) (ρ : H) (E : Expr S [] [])
    (ℓ : Expr.Labels R.Perms readers E) : L.K :=
  M.coord (twValue R laws T mat A readers Θ ρ E ℓ) c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩

end Readings

/-! ## The reader slots of a typed word -/

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)

/-- The reader slot of the first typed letter of a word with reader slots at its positions. -/
def posHead {a : Fin n} {W : List (Fin n)} {l : H}
    (pos : (i : Fin (T.word (a :: W) l).length) → Fin (R.readerCount ((T.word (a :: W) l).get i))) :
    Fin (R.readerCount (T.lo l a)) :=
  pos ⟨0, Nat.succ_pos _⟩

/-- The reader slots of the rest of the word. -/
def posTail {a : Fin n} {W : List (Fin n)} {l : H}
    (pos : (i : Fin (T.word (a :: W) l).length) → Fin (R.readerCount ((T.word (a :: W) l).get i))) :
    (i : Fin (T.word W (T.σ a * l)).length) → Fin (R.readerCount ((T.word W (T.σ a * l)).get i)) :=
  fun i => pos i.succ

end LiftedLetters

/-! ## The genuine cups and caps of the pair words -/

section Caps

variable {L : ExactFieldPresentation} {n : ℕ}

/-- **The genuine cup of a pair word** `x a`: the identity pairing of the coordinates with equal values. -/
def pairCup (dim : Fin n → ℕ) (x a : Fin n) : Matrix (WordIdx dim [x, a]) (WordIdx dim []) L.K :=
  Matrix.of fun o _ => if o.1.val = o.2.1.val then 1 else 0

/-- **The genuine cap of a pair word** `x a`. -/
def pairCap (dim : Fin n → ℕ) (x a : Fin n) : Matrix (WordIdx dim []) (WordIdx dim [x, a]) L.K :=
  Matrix.of fun _ i => if i.1.val = i.2.1.val then 1 else 0

variable (R : RecordDatum L) (laws : R.Laws) {H : Type} [Group H] (T : LiftedLetters R n H) (S : CouponSignature n)
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K)

/-- **The genuine cups and caps of the pair words of the letters** (Theorem 14.1 and Section 13: the genuine cap of a
letter glued to its mirror): for every letter `a` a dual letter `a^∨` with `σ_a σ_(a^∨) = 1` and the same dimension, a
coupon type with the genuine cup into the pair word `a^∨ a` and one with the genuine cap out of it, both natural at
every right lift (the conjugate of the matrix by the passages of its words commutes with left multiplication). -/
structure LoopCaps where
  dual : Fin n → Fin n
  cup : Fin n → Fin S.coupons
  cap : Fin n → Fin S.coupons
  cup_input : ∀ a, S.input (cup a) = []
  cup_output : ∀ a, S.output (cup a) = [dual a, a]
  cap_input : ∀ a, S.input (cap a) = [dual a, a]
  cap_output : ∀ a, S.output (cap a) = []
  sigma_dual : ∀ a, T.σ a * T.σ (dual a) = 1
  dim_dual : ∀ a, T.dim (dual a) = T.dim a
  cup_mat : ∀ a, HEq (mat (cup a)) (pairCup (L := L) T.dim (dual a) a)
  cap_mat : ∀ a, HEq (mat (cap a)) (pairCap (L := L) T.dim (dual a) a)
  cup_natural : ∀ a ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ (cup a)
  cap_natural : ∀ a ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ (cap a)

end Caps

namespace LoopCaps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}

/-! ### The loop expressions -/

/-- The genuine cup into the pair word `a^∨ a`. -/
def cupE (a : Fin n) : Expr S [] [K.dual a, a] := Expr.couponCast (K.cup a) (K.cup_input a) (K.cup_output a)

/-- The genuine cap out of the pair word `a^∨ a`. -/
def capE (a : Fin n) : Expr S [K.dual a, a] [] := Expr.couponCast (K.cap a) (K.cap_input a) (K.cap_output a)

/-- **The loop of a selected letter around a closed expression** (Section 13): `D` in the region on
the left of the letter
`a`, the reader of `a` on its strand. -/
def loop1S (a : Fin n) (D : Expr S [] []) : Expr S [] [] :=
  Expr.comp (K.cupE a) (Expr.comp (Expr.tensor (Expr.id [K.dual a]) (Expr.tensor D (Expr.read a))) (K.capE a))

/-- **The loop of an unselected letter around a closed expression** (Section 14): the identity of `a` on its
strand. -/
def loop1U (a : Fin n) (D : Expr S [] []) : Expr S [] [] :=
  Expr.comp (K.cupE a) (Expr.comp (Expr.tensor (Expr.id [K.dual a]) (Expr.tensor D (Expr.id [a]))) (K.capE a))

/-- **The nested loops of a word of selected letters**, its first letter innermost (Section 13). -/
def loopS : List (Fin n) → Expr S [] [] → Expr S [] []
  | [], D => D
  | a :: W, D => loopS W (K.loop1S a D)

/-- **The nested loops of a word of unselected letters**, its first letter innermost (Section 14). -/
def loopU : List (Fin n) → Expr S [] [] → Expr S [] []
  | [], D => D
  | a :: W, D => loopU W (K.loop1U a D)

/-! ### The labels of the loops -/

/-- The labels of the loop of a selected letter: the list `1` at its own nodes, the reader slot `j` at its reader and
the labels of the inner expression. -/
def loop1LS (a : Fin n) {D : Expr S [] []} (j : Fin (readers a)) (ℓ : Expr.Labels R.Perms readers D) :
    Expr.Labels R.Perms readers (K.loop1S a D) :=
  ((1 : R.Perms), Expr.couponCastLabel (K.cup a) (K.cup_input a) (K.cup_output a) (1 : R.Perms),
    ((1 : R.Perms), ((1 : R.Perms), (1 : R.Perms), ((1 : R.Perms), ℓ, ((1 : R.Perms), j))),
      Expr.couponCastLabel (K.cap a) (K.cap_input a) (K.cap_output a) (1 : R.Perms)))

/-- The labels of the loop of an unselected letter. -/
def loop1LU (a : Fin n) {D : Expr S [] []} (ℓ : Expr.Labels R.Perms readers D) :
    Expr.Labels R.Perms readers (K.loop1U a D) :=
  ((1 : R.Perms), Expr.couponCastLabel (K.cup a) (K.cup_input a) (K.cup_output a) (1 : R.Perms),
    ((1 : R.Perms), ((1 : R.Perms), (1 : R.Perms), ((1 : R.Perms), ℓ, (1 : R.Perms))),
      Expr.couponCastLabel (K.cap a) (K.cap_input a) (K.cap_output a) (1 : R.Perms)))

/-- **The labels of the nested selected loops** of a word starting at the left lift `l`: the reader slot `pos i` of
the typed letter at the position `i` (numbered as the reader slots of its untyped letter), the list `1` at every other
node of the loops. -/
def loopLS (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) :
    ∀ (W : List (Fin n)) (l : H) {D : Expr S [] []},
      ((i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i))) →
      Expr.Labels R.Perms readers D → Expr.Labels R.Perms readers (K.loopS W D)
  | [], _, _, _, ℓ => ℓ
  | a :: W, l, _, pos, ℓ => loopLS hreaders W (T.σ a * l) (T.posTail pos)
      (K.loop1LS a (Fin.cast (hreaders l a) (T.posHead pos)) ℓ)

/-- **The labels of the nested unselected loops** of a word: the list `1` at every node of the loops. -/
def loopLU : ∀ (W : List (Fin n)) {D : Expr S [] []},
    Expr.Labels R.Perms readers D → Expr.Labels R.Perms readers (K.loopU W D)
  | [], _, ℓ => ℓ
  | a :: W, _, ℓ => loopLU W (K.loop1LU a ℓ)

/-! ### The value of the loop of a letter at the unit -/

/-- **The loop of a letter around a map of its strand**: `cup (a^∨ a) ; (1_(a^∨) ⊗ Mid) ; cap (a^∨ a)`. -/
def loopMid (a : Fin n) (Mid : Expr S [a] [a]) : Expr S [] [] :=
  Expr.comp (K.cupE a) (Expr.comp (Expr.tensor (Expr.id [K.dual a]) Mid) (K.capE a))

/-- The labels of the loop of a letter around a map of its strand: the list `1` at its own nodes. -/
def loopMidL (a : Fin n) {Mid : Expr S [a] [a]} (ℓ : Expr.Labels R.Perms readers Mid) :
    Expr.Labels R.Perms readers (K.loopMid a Mid) :=
  ((1 : R.Perms), Expr.couponCastLabel (K.cup a) (K.cup_input a) (K.cup_output a) (1 : R.Perms),
    ((1 : R.Perms), ((1 : R.Perms), (1 : R.Perms), ℓ),
      Expr.couponCastLabel (K.cap a) (K.cap_input a) (K.cap_output a) (1 : R.Perms)))

/-- The pair word `a^∨ a` does not change the lift. -/
theorem wordPerm_pair (a : Fin n) : wordPerm T.σ [K.dual a, a] = 1 := by
  simp [wordPerm, K.sigma_dual a]

/-- The left lift past `[aᵛ, a]` is the lift itself. -/
theorem leftLift_pair (a : Fin n) (ρ : H) : leftLift T.σ [K.dual a, a] ρ = ρ := by
  simp [leftLift, K.wordPerm_pair a]

/-- The twist of a cup node is the identity. -/
theorem nodeTwist_cup (a : Fin n) (ρ : H) : nodeTwist T.σ [] [K.dual a, a] ρ = 1 := by
  simp [nodeTwist, K.leftLift_pair a]

/-- The twist of a cap node is the identity. -/
theorem nodeTwist_cap (a : Fin n) (ρ : H) : nodeTwist T.σ [K.dual a, a] [] ρ = 1 := by
  simp [nodeTwist, K.leftLift_pair a]

omit K in
/-- **The genuine cup and cap of a pair word of letters of one dimension contract to the trace on the right
letter.** -/
theorem sum_pairs (x a : Fin n) (h : T.dim x = T.dim a)
    (F : Fin (T.dim a) × Unit → Fin (T.dim a) × Unit → L.K) :
    ∑ z : Fin (T.dim x) × (Fin (T.dim a) × Unit), ∑ z' : Fin (T.dim x) × (Fin (T.dim a) × Unit),
      (if (z.1 : ℕ) = z.2.1 then (1 : L.K) else 0) *
        ((if ((z.1, ()) : Fin (T.dim x) × Unit) = (z'.1, ()) then F z.2 z'.2 else 0) *
          (if (z'.1 : ℕ) = z'.2.1 then 1 else 0)) = ∑ w, F w w := by
  simp only [Fintype.sum_prod_type, Prod.mk.injEq, and_true]
  have h4 : ∀ (x₁ : Fin (T.dim x)) (x₂ : Fin (T.dim a)) (x₃ : Unit),
      (∑ x₄ : Fin (T.dim x), ∑ x₅ : Fin (T.dim a), ∑ x₆ : Unit,
        (if (x₁ : ℕ) = x₂ then (1 : L.K) else 0) * ((if x₁ = x₄ then F (x₂, x₃) (x₅, x₆) else 0) *
          if (x₄ : ℕ) = x₅ then 1 else 0)) =
      ∑ x₅ : Fin (T.dim a), ∑ x₆ : Unit,
        (if (x₁ : ℕ) = x₂ then (1 : L.K) else 0) * (F (x₂, x₃) (x₅, x₆) * if (x₁ : ℕ) = x₅ then 1 else 0) := by
    intro x₁ x₂ x₃
    rw [Finset.sum_eq_single x₁]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  simp only [h4]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₃ _ => ?_
  rw [Finset.sum_eq_single ⟨x₂.val, x₂.2.trans_eq h.symm⟩]
  · rw [Finset.sum_eq_single x₂]
    · simp
    · intro b _ hb
      have hv : (x₂ : ℕ) ≠ b := fun e => hb (Fin.ext e.symm)
      simp [hv]
    · simp
  · intro b _ hb
    have hv : (b : ℕ) ≠ x₂ := fun e => hb (Fin.ext e)
    simp [hv]
  · simp

/-- A natural coupon read along equalities of its words is twisted by the twist of its node. -/
theorem twistedBy_cast {k : Fin S.coupons} {u v : List (Fin n)} (hu : S.input k = u) (hv : S.output k = v)
    {N : Matrix (WordIdx T.dim v) (WordIdx T.dim u) L.K} (hN : HEq (mat k) N) (ρ : H)
    (h : R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) :
    R.TwistedBy laws (A (nodeTwist T.σ u v ρ))
      (conjugate (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ))
        (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v ρ)) N) := by
  subst hu hv
  cases hN
  exact h

variable {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}

/-- **The genuine cup of the pair word at the unit** (natural, at the list `1`): the conjugate of the cup by the
passage of the pair word. -/
theorem unitL_cupE (hA : TwistLaws R A act) (ρ : H) (a : Fin n) :
    T.unitL laws mat A readers hreaders ρ (Expr.couponCast (K.cup a) (K.cup_input a) (K.cup_output a))
        (Expr.couponCastLabel (K.cup a) (K.cup_input a) (K.cup_output a) (1 : R.Perms)) =
      conjugate (RefPassage.trivial R.Reg L.K) (wordPassageAt T.σ (T.passage laws) [K.dual a, a] ρ)
        (pairCup (L := L) T.dim (K.dual a) a) := by
  rw [T.unitL_couponCast ρ (K.cup a) (K.cup_input a) (K.cup_output a) 1 _ (K.cup_mat a)]
  have hN := twistedBy_cast (K.cup_input a) (K.cup_output a) (K.cup_mat a) ρ (K.cup_natural a ρ)
  rw [K.nodeTwist_cup a ρ, hA.one] at hN ⊢
  have hN' : R.TwistedBy laws (R.slotAction 1 * 1)
      (conjugate (wordPassageAt T.σ (T.passage laws) [] (leftLift T.σ [] ρ))
        (wordPassageAt T.σ (T.passage laws) [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))
        (pairCup (L := L) T.dim (K.dual a) a)) := by
    rw [laws.slotAction_one, Matrix.one_mul]
    exact hN
  rw [RecordDatum.twPart_of_twistedBy laws (by rw [R.adj_one_reg, Matrix.mul_one]) hN', ite_eq_left rfl,
    K.leftLift_pair a ρ]
  rfl

/-- **The genuine cap of the pair word at the unit** (natural, at the list `1`). -/
theorem unitL_capE (hA : TwistLaws R A act) (ρ : H) (a : Fin n) :
    T.unitL laws mat A readers hreaders ρ (Expr.couponCast (K.cap a) (K.cap_input a) (K.cap_output a))
        (Expr.couponCastLabel (K.cap a) (K.cap_input a) (K.cap_output a) (1 : R.Perms)) =
      conjugate (wordPassageAt T.σ (T.passage laws) [K.dual a, a] ρ) (RefPassage.trivial R.Reg L.K)
        (pairCap (L := L) T.dim (K.dual a) a) := by
  rw [T.unitL_couponCast ρ (K.cap a) (K.cap_input a) (K.cap_output a) 1 _ (K.cap_mat a)]
  have hN := twistedBy_cast (K.cap_input a) (K.cap_output a) (K.cap_mat a) ρ (K.cap_natural a ρ)
  rw [K.nodeTwist_cap a ρ, hA.one] at hN ⊢
  have hN' : R.TwistedBy laws (R.slotAction 1 * 1)
      (conjugate (wordPassageAt T.σ (T.passage laws) [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ))
        (wordPassageAt T.σ (T.passage laws) [] (leftLift T.σ [] ρ)) (pairCap (L := L) T.dim (K.dual a) a)) := by
    rw [laws.slotAction_one, Matrix.one_mul]
    exact hN
  rw [RecordDatum.twPart_of_twistedBy laws (by rw [R.adj_one_reg, Matrix.mul_one]) hN', ite_eq_left rfl,
    K.leftLift_pair a ρ]
  rfl

omit K in
/-- The top label of a composition is the first component of its labels. -/
theorem top_comp {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) {G : Type}
    (ℓ : Expr.Labels G readers (Expr.comp f g)) : Expr.top (Expr.comp f g) ℓ = ℓ.1 := rfl

omit K in
/-- The top label of a tensor product is the first component of its labels. -/
theorem top_tensor {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') {G : Type}
    (ℓ : Expr.Labels G readers (Expr.tensor f g)) : Expr.top (Expr.tensor f g) ℓ = ℓ.1 := rfl

omit K in
/-- The top label of an identity is its label. -/
theorem top_id (w : List (Fin n)) {G : Type} (g : G) : Expr.top (Expr.id (S := S) w) (readers := readers) g = g := rfl

/-- **The value at the unit of the loop of a letter around a map of its strand** (Section 13): zero unless the list at
the root of the map is `1`, and then `T(r) = ∑_w (e_w^* ⊗ 1) c_a W c_a^{-1} (e_w ⊗ r)`, `W` the value of the map and
`c_a` the passage of the letter at its left lift, the passage of `a^∨` cancelling between the cap and the cup. -/
theorem unitL_loopMid (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (a : Fin n)
    (Mid : Expr S [a] [a]) (ℓ : Expr.Labels R.Perms readers Mid) :
    T.unitL laws mat A readers hreaders ρ (K.loopMid a Mid) (K.loopMidL a ℓ) =
      if Expr.top Mid ℓ = 1 then
        Matrix.of fun p q => ∑ w, ((wordPassageAt T.σ (T.passage laws) [a] (leftLift T.σ [a] ρ)).c *
          T.unitL laws mat A readers hreaders ρ Mid ℓ *
            (wordPassageAt T.σ (T.passage laws) [a] (leftLift T.σ [a] ρ)).cinv) (w, p.1) (w, q.1)
      else 0 := by
  unfold loopMid loopMidL cupE capE
  have h1 : ∀ t : H, act t (1 : R.Perms) = 1 := fun t => RecordDatum.act_one_right laws hA t
  rw [T.unitL_comp_ite hA ρ _ _ 1 _ _, T.unitL_comp_ite hA ρ _ _ 1 _ _, T.unitL_tensor_ite hA hT ρ _ _ 1 1 ℓ]
  simp only [top_comp, top_tensor, top_id, Expr.top_couponCastLabel, h1, mul_one, nodeTwist_self,
    RecordDatum.one_act laws hA, one_mul, ite_true]
  rw [K.unitL_cupE hA ρ a, K.unitL_capE hA ρ a]
  by_cases htop : Expr.top Mid ℓ = 1
  swap
  · rw [ite_eq_right htop, ite_eq_right htop, Matrix.mul_zero, Matrix.zero_mul]
  rw [ite_eq_left htop, ite_eq_left htop, tensorConjAt_eq_val]
  have hPF : leftLift T.σ ([K.dual a] ++ [a]) ρ = ρ := K.leftLift_pair a ρ
  have hPB : leftLift T.σ [K.dual a] (leftLift T.σ [a] ρ) = ρ := by
    rw [← leftLift_append]
    exact K.leftLift_pair a ρ
  have hid : atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
      (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) (leftLift T.σ [a] ρ)
      (Expr.id (S := S) [K.dual a]) (1 : R.Perms)) = 1 := by
    have h := T.unitL_id_ite (S := S) (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA
      (leftLift T.σ [a] ρ) [K.dual a] (1 : R.Perms)
    rw [ite_eq_left rfl] at h
    exact h
  rw [hPF, hPB, hid, RecordDatum.tensorConjVal_one_left]
  have hl : wordPerm T.σ [K.dual a] * ρ = leftLift T.σ [a] ρ := by
    have hx : T.σ (K.dual a) = (T.σ a)⁻¹ := eq_inv_of_mul_eq_one_right (K.sigma_dual a)
    simp only [leftLift, wordPerm_cons, wordPerm_nil, one_mul, hx]
  ext ⟨s, ⟨⟩⟩ ⟨r, ⟨⟩⟩
  rw [RecordDatum.loop_value_trace (wordPassageAt T.σ (T.passage laws) [K.dual a] ρ)
    (wordPassageAt T.σ (T.passage laws) [a] (wordPerm T.σ [K.dual a] * ρ)) (appendEquiv T.dim [K.dual a] [a])
    (wordPassageAt T.σ (T.passage laws) [K.dual a, a] ρ)
    (wordPassageAt_append_c T.σ (T.passage laws) [K.dual a] [a] ρ _ rfl)
    (wordPassageAt_append_cinv T.σ (T.passage laws) [K.dual a] [a] ρ _ rfl), hl]
  exact sum_pairs (K.dual a) a (K.dim_dual a) (fun w w' =>
    ((wordPassageAt T.σ (T.passage laws) [a] (leftLift T.σ [a] ρ)).c * T.unitL laws mat A readers hreaders ρ Mid ℓ *
      (wordPassageAt T.σ (T.passage laws) [a] (leftLift T.σ [a] ρ)).cinv) (w, s) (w', r))

/-! ### Closed values -/

omit K in
/-- **The value of a closed expression at the unit is the left multiplication by its value** (right linearity,
Lemma 13.19). -/
theorem unitL_closed (hA : TwistLaws R A act) (ρ : H) (D : Expr S [] []) (ℓ : Expr.Labels R.Perms readers D) :
    T.unitL laws mat A readers hreaders ρ D ℓ = Matrix.of fun p q =>
      R.leftMul (twValue R laws T mat A readers (T.liftedReader readers hreaders) ρ D ℓ) p.1 q.1 := by
  have hX : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (RefPassage.trivial R.Reg L.K)
      (T.unitL laws mat A readers hreaders ρ D ℓ) := T.unitL_rightLin hA ρ D ℓ
  ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
  rw [R.closed_eq_leftMul laws hX i b, Matrix.of_apply, RecordDatum.leftMul_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  simp only [twValue, twUnitVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_unique, twX]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit K in
/-- **The value of a closed expression with the list `1` at its root is central** (it is twisted by `1` and right
linear). -/
theorem isCentral_twValue (hA : TwistLaws R A act) (ρ : H) (D : Expr S [] []) (ℓ : Expr.Labels R.Perms readers D)
    (htop : Expr.top D ℓ = 1) :
    R.IsCentral (twValue R laws T mat A readers (T.liftedReader readers hreaders) ρ D ℓ) := by
  have hT := T.unitL_twistedBy (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ D ℓ
  rw [htop, nodeTwist_self, hA.one, laws.slotAction_one, Matrix.mul_one] at hT
  set z := twValue R laws T mat A readers (T.liftedReader readers hreaders) ρ D ℓ
  have hM := unitL_closed (laws := laws) (mat := mat) (hreaders := hreaders) hA ρ D ℓ
  apply R.isCentral_of_ev
  intro y
  have hX := hT (R.ev y)
  rw [Matrix.one_mulVec, hM] at hX
  have key : R.leftMul (R.prod z (R.ev y)) = R.leftMul (R.prod (R.ev y) z) := by
    rw [← RecordDatum.leftMul_mul_leftMul laws, ← RecordDatum.leftMul_mul_leftMul laws]
    ext i b
    have h := congrFun (congrFun hX (i, ())) (b, ())
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.kroneckerMap_apply,
      Matrix.one_apply_eq, mul_one] at h
    simp only [Matrix.mul_apply, Matrix.of_apply] at h ⊢
    exact h
  have h2 := congrArg (· *ᵥ R.unit) key
  simp only [RecordDatum.leftMul_mulVec_unit laws] at h2
  exact h2.symm

/-! ### The strand of the letter inside the loop -/

omit K in
/-- The top label of a reader is the first component of its label. -/
theorem top_read (a : Fin n) {G : Type} (ℓ : G × Fin (readers a)) :
    Expr.top (Expr.read (S := S) a) (readers := readers) ℓ = ℓ.1 := rfl

omit K in
/-- **The strand of a selected letter beside a closed expression** at the unit: the left multiplication by the value
of the expression, after the reader of the letter at its left lift. -/
theorem unitL_tensor_read (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (a : Fin n)
    (D : Expr S [] []) (ℓ : Expr.Labels R.Perms readers D) (j : Fin (readers a)) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor D (Expr.read a)) ((1 : R.Perms), ℓ, ((1 : R.Perms), j)) =
      if Expr.top D ℓ = 1 then
        (leftMulR (R.regAlgebra laws)
            (twValue R laws T mat A readers (T.liftedReader readers hreaders) (leftLift T.σ [a] ρ) D ℓ) ⊗ₖ
          (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K)) *
          T.liftedReader readers hreaders (leftLift T.σ [a] ρ) a j
      else 0 := by
  rw [T.unitL_tensor_ite hA hT ρ D (Expr.read a) 1 ℓ (1, j)]
  simp only [top_read, RecordDatum.act_one_right laws hA, mul_one]
  by_cases htop : Expr.top D ℓ = 1
  swap
  · rw [ite_eq_right htop, ite_eq_right htop]
  rw [ite_eq_left htop, ite_eq_left htop, tensorConjAt_eq_val]
  have hD := unitL_closed (laws := laws) (mat := mat) (hreaders := hreaders) hA (leftLift T.σ [a] ρ) D ℓ
  have hr := T.unitL_read_ite (S := S) (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ a
    ((1 : R.Perms), j)
  rw [ite_eq_left rfl] at hr
  ext ⟨s, w⟩ ⟨r, w'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id]
  erw [RecordDatum.tensorConjVal_trivial]
  change ∑ t, T.unitL laws mat A readers hreaders (leftLift T.σ [a] ρ) D ℓ (s, ()) (t, ()) *
    T.unitL laws mat A readers hreaders ρ (Expr.read a) ((1 : R.Perms), j) (t, w) (r, w') = _
  rw [hD, hr, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, leftMulR, RecordDatum.leftMul, RecordDatum.regAlgebra]

omit K in
/-- **The strand of an unselected letter beside a closed expression** at the unit: the left multiplication by the
value of the expression. -/
theorem unitL_tensor_id (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (a : Fin n)
    (D : Expr S [] []) (ℓ : Expr.Labels R.Perms readers D) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor D (Expr.id [a])) ((1 : R.Perms), ℓ, (1 : R.Perms)) =
      if Expr.top D ℓ = 1 then
        leftMulR (R.regAlgebra laws)
            (twValue R laws T mat A readers (T.liftedReader readers hreaders) (leftLift T.σ [a] ρ) D ℓ) ⊗ₖ
          (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K)
      else 0 := by
  rw [T.unitL_tensor_ite hA hT ρ D (Expr.id [a]) 1 ℓ 1]
  simp only [top_id, RecordDatum.act_one_right laws hA, mul_one]
  by_cases htop : Expr.top D ℓ = 1
  swap
  · rw [ite_eq_right htop, ite_eq_right htop]
  rw [ite_eq_left htop, ite_eq_left htop, tensorConjAt_eq_val]
  have hD := unitL_closed (laws := laws) (mat := mat) (hreaders := hreaders) hA (leftLift T.σ [a] ρ) D ℓ
  have hr := T.unitL_id_ite (S := S) (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ [a]
    (1 : R.Perms)
  rw [ite_eq_left rfl] at hr
  ext ⟨s, w⟩ ⟨r, w'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id]
  erw [RecordDatum.tensorConjVal_trivial]
  change ∑ t, T.unitL laws mat A readers hreaders (leftLift T.σ [a] ρ) D ℓ (s, ()) (t, ()) *
    T.unitL laws mat A readers hreaders ρ (Expr.id [a]) (1 : R.Perms) (t, w) (r, w') = _
  rw [hD, hr]
  simp only [Matrix.one_apply, Matrix.kroneckerMap_apply, leftMulR, RecordDatum.leftMul, RecordDatum.regAlgebra,
    Prod.mk.injEq, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  by_cases hw : w = w' <;> simp [hw]

/-! ### The strand in the coordinates of its typed letter -/

omit K in
/-- The coordinates of the one-letter word of an untyped letter at a lift as those of its typed letter. -/
def wordE (l : H) (a : Fin n) : WordIdx T.dim [a] ≃ Fin (R.letterDim (T.lo l a)) :=
  (T.wordEquiv [a] l).symm.trans (Equiv.prodPUnit _)

omit K in
/-- The lifted reader of a letter at a lift is the reader of the typed letter, reindexed along the word index. -/
theorem liftedReader_eq_submatrix (l : H) (a : Fin n) (j : Fin (readers a)) :
    T.liftedReader readers hreaders l a j =
      (R.reader (T.lo l a) (Fin.cast (hreaders l a).symm j)).submatrix (Prod.map id (wordE (T := T) l a))
        (Prod.map id (wordE (T := T) l a)) := rfl

omit K in
/-- Tensoring with the identity of a one-letter word is tensoring with the identity of the typed letter, reindexed. -/
theorem kron_one_wordE (l : H) (a : Fin n) (X : Matrix R.Reg R.Reg L.K) :
    X ⊗ₖ (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K) =
      (X ⊗ₖ (1 : Matrix (Fin (R.letterDim (T.lo l a))) (Fin (R.letterDim (T.lo l a))) L.K)).submatrix
        (Prod.map id (wordE (T := T) l a)) (Prod.map id (wordE (T := T) l a)) := by
  ext ⟨s, w⟩ ⟨r, w'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Prod.map, id, Matrix.one_apply,
    (wordE (T := T) l a).injective.eq_iff]

omit K in
/-- The passage of a one-letter word at a lift is the passage of the typed letter, reindexed. -/
theorem wordPassageAt_single_c (l : H) (a : Fin n) :
    (wordPassageAt T.σ (T.passage laws) [a] l).c =
      (R.passage (T.lo l a)).submatrix (Prod.map (wordE (T := T) l a) id) (Prod.map id (wordE (T := T) l a)) := by
  ext ⟨⟨y, ⟨⟩⟩, v⟩ ⟨u, ⟨y', ⟨⟩⟩⟩
  change ((T.passage laws l a).cable (wordPassageAt T.σ (T.passage laws) [] (T.σ a * l))).c ((y, ()), v)
    (u, (y', ())) = _
  rw [RefPassage.cable_c_apply]
  simp only [wordPassageAt, RefPassage.trivial, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Matrix.submatrix_apply, Prod.map, id]
  rfl

omit K in
/-- The inverse passage of a one-letter word at a lift is the adjoint passage of the typed letter, reindexed. -/
theorem wordPassageAt_single_cinv (l : H) (a : Fin n) :
    (wordPassageAt T.σ (T.passage laws) [a] l).cinv =
      (R.adj (R.passage (T.lo l a))).submatrix (Prod.map id (wordE (T := T) l a))
        (Prod.map (wordE (T := T) l a) id) := by
  rw [T.wordPassageAt_cinv_eq_adj laws [a] l, wordPassageAt_single_c, RecordDatum.adj_submatrix]

omit K in
/-- **The trace of the loop on the strand of a letter is the loop of its typed letter.** -/
theorem sum_trace_word (l : H) (a : Fin n)
    (W : Matrix (R.Reg × Fin (R.letterDim (T.lo l a))) (R.Reg × Fin (R.letterDim (T.lo l a))) L.K) (s r : R.Reg) :
    ∑ w, ((wordPassageAt T.σ (T.passage laws) [a] l).c *
        W.submatrix ⇑(Equiv.prodCongr (Equiv.refl R.Reg) (wordE (T := T) l a))
          ⇑(Equiv.prodCongr (Equiv.refl R.Reg) (wordE (T := T) l a)) *
          (wordPassageAt T.σ (T.passage laws) [a] l).cinv) (w, s) (w, r) = R.letterLoop (T.lo l a) W s r := by
  rw [wordPassageAt_single_c, wordPassageAt_single_cinv,
    show (Prod.map id (wordE (T := T) l a) : R.Reg × WordIdx T.dim [a] → R.Reg × Fin (R.letterDim (T.lo l a))) =
      ⇑(Equiv.prodCongr (Equiv.refl R.Reg) (wordE (T := T) l a)) from rfl,
    show (Prod.map (wordE (T := T) l a) id : WordIdx T.dim [a] × R.Reg → Fin (R.letterDim (T.lo l a)) × R.Reg) =
      ⇑(Equiv.prodCongr (wordE (T := T) l a) (Equiv.refl R.Reg)) from rfl,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, RecordDatum.letterLoop,
    Matrix.of_apply]
  exact Equiv.sum_comp (wordE (T := T) l a)
    (fun y => (R.passage (T.lo l a) * W * R.adj (R.passage (T.lo l a))) (y, s) (y, r))

/-! ### The value and the reading of the loop of one letter -/

/-- **The value of the loop of a selected letter** at the outer right lift `ρ`: zero unless the list at the root of
`D` is `1`, and then the loop of the typed letter of `a` at its left lift around the left multiplication by the value
of `D` after the reader of the letter. -/
theorem twValue_loop1S (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (a : Fin n)
    (D : Expr S [] []) (j : Fin (readers a)) (ℓ : Expr.Labels R.Perms readers D) :
    twValue R laws T mat A readers (T.liftedReader readers hreaders) ρ (K.loop1S a D) (K.loop1LS a j ℓ) =
      if Expr.top D ℓ = 1 then
        R.letterLoop (T.lo (leftLift T.σ [a] ρ) a)
          ((leftMulR (R.regAlgebra laws)
              (twValue R laws T mat A readers (T.liftedReader readers hreaders) (leftLift T.σ [a] ρ) D ℓ) ⊗ₖ
            (1 : Matrix (Fin (R.letterDim (T.lo (leftLift T.σ [a] ρ) a)))
              (Fin (R.letterDim (T.lo (leftLift T.σ [a] ρ) a))) L.K)) *
            R.reader (T.lo (leftLift T.σ [a] ρ) a) (Fin.cast (hreaders (leftLift T.σ [a] ρ) a).symm j)) *ᵥ R.unit
      else 0 := by
  funext s
  change (twX R laws T mat A readers (T.liftedReader readers hreaders) ρ (K.loop1S a D) (K.loop1LS a j ℓ) *ᵥ
    twUnitVec (R := R) (T := T)) (s, ()) = _
  change (T.unitL laws mat A readers hreaders ρ (K.loopMid a (Expr.tensor D (Expr.read a)))
    (K.loopMidL a ((1 : R.Perms), ℓ, ((1 : R.Perms), j))) *ᵥ twUnitVec (R := R) (T := T)) (s, ()) = _
  rw [K.unitL_loopMid hA hT, top_tensor, ite_eq_left rfl, unitL_tensor_read hA hT]
  by_cases htop : Expr.top D ℓ = 1
  swap
  · simp only [ite_eq_right htop, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, Finset.sum_const_zero]
    simp [Matrix.mulVec, dotProduct]
  rw [ite_eq_left htop, ite_eq_left htop]
  set l := leftLift T.σ [a] ρ with hl
  set z := twValue R laws T mat A readers (T.liftedReader readers hreaders) l D ℓ with hz
  have hW : (leftMulR (R.regAlgebra laws) z ⊗ₖ (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K)) *
      T.liftedReader readers hreaders l a j =
      ((leftMulR (R.regAlgebra laws) z ⊗ₖ
          (1 : Matrix (Fin (R.letterDim (T.lo l a))) (Fin (R.letterDim (T.lo l a))) L.K)) *
        R.reader (T.lo l a) (Fin.cast (hreaders l a).symm j)).submatrix
        ⇑(Equiv.prodCongr (Equiv.refl R.Reg) (wordE (T := T) l a))
        ⇑(Equiv.prodCongr (Equiv.refl R.Reg) (wordE (T := T) l a)) := by
    rw [kron_one_wordE l a, liftedReader_eq_submatrix,
      show (Prod.map id (wordE (T := T) l a) : R.Reg × WordIdx T.dim [a] → R.Reg × Fin (R.letterDim (T.lo l a))) =
        ⇑(Equiv.prodCongr (Equiv.refl R.Reg) (wordE (T := T) l a)) from rfl, Matrix.submatrix_mul_equiv]
  rw [hW]
  have hmat : (Matrix.of fun (p q : R.Reg × WordIdx T.dim []) => ∑ w,
      ((wordPassageAt T.σ (T.passage laws) [a] l).c *
        ((leftMulR (R.regAlgebra laws) z ⊗ₖ
            (1 : Matrix (Fin (R.letterDim (T.lo l a))) (Fin (R.letterDim (T.lo l a))) L.K)) *
          R.reader (T.lo l a) (Fin.cast (hreaders l a).symm j)).submatrix
          ⇑(Equiv.prodCongr (Equiv.refl R.Reg) (wordE (T := T) l a))
          ⇑(Equiv.prodCongr (Equiv.refl R.Reg) (wordE (T := T) l a)) *
        (wordPassageAt T.σ (T.passage laws) [a] l).cinv) (w, p.1) (w, q.1)) =
      Matrix.of fun (p q : R.Reg × WordIdx T.dim []) => R.letterLoop (T.lo l a)
        ((leftMulR (R.regAlgebra laws) z ⊗ₖ
            (1 : Matrix (Fin (R.letterDim (T.lo l a))) (Fin (R.letterDim (T.lo l a))) L.K)) *
          R.reader (T.lo l a) (Fin.cast (hreaders l a).symm j)) p.1 q.1 := by
    ext p q
    exact sum_trace_word (laws := laws) l a _ p.1 q.1
  rw [hmat]
  simp only [Matrix.mulVec, dotProduct, twUnitVec, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.of_apply]

/-- **The value of the loop of an unselected letter** at the outer right lift `ρ`: the loop of the typed letter around
the left multiplication by the value of `D`, all its readers summed. -/
theorem twValue_loop1U (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (a : Fin n)
    (D : Expr S [] []) (ℓ : Expr.Labels R.Perms readers D) :
    twValue R laws T mat A readers (T.liftedReader readers hreaders) ρ (K.loop1U a D) (K.loop1LU a ℓ) =
      if Expr.top D ℓ = 1 then
        R.letterLoop (T.lo (leftLift T.σ [a] ρ) a)
          ((leftMulR (R.regAlgebra laws)
              (twValue R laws T mat A readers (T.liftedReader readers hreaders) (leftLift T.σ [a] ρ) D ℓ) ⊗ₖ
            (1 : Matrix (Fin (R.letterDim (T.lo (leftLift T.σ [a] ρ) a)))
              (Fin (R.letterDim (T.lo (leftLift T.σ [a] ρ) a))) L.K)) *
            ∑ i ∈ Finset.univ, R.reader (T.lo (leftLift T.σ [a] ρ) a) i) *ᵥ R.unit
      else 0 := by
  funext s
  change (twX R laws T mat A readers (T.liftedReader readers hreaders) ρ (K.loop1U a D) (K.loop1LU a ℓ) *ᵥ
    twUnitVec (R := R) (T := T)) (s, ()) = _
  change (T.unitL laws mat A readers hreaders ρ (K.loopMid a (Expr.tensor D (Expr.id [a])))
    (K.loopMidL a ((1 : R.Perms), ℓ, (1 : R.Perms))) *ᵥ twUnitVec (R := R) (T := T)) (s, ()) = _
  rw [K.unitL_loopMid hA hT, top_tensor, ite_eq_left rfl, unitL_tensor_id hA hT]
  by_cases htop : Expr.top D ℓ = 1
  swap
  · simp only [ite_eq_right htop, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, Finset.sum_const_zero]
    simp [Matrix.mulVec, dotProduct]
  rw [ite_eq_left htop, ite_eq_left htop]
  set l := leftLift T.σ [a] ρ with hl
  set z := twValue R laws T mat A readers (T.liftedReader readers hreaders) l D ℓ with hz
  have hW : leftMulR (R.regAlgebra laws) z ⊗ₖ (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K) =
      ((leftMulR (R.regAlgebra laws) z ⊗ₖ
          (1 : Matrix (Fin (R.letterDim (T.lo l a))) (Fin (R.letterDim (T.lo l a))) L.K)) *
        ∑ i ∈ Finset.univ, R.reader (T.lo l a) i).submatrix
        ⇑(Equiv.prodCongr (Equiv.refl R.Reg) (wordE (T := T) l a))
        ⇑(Equiv.prodCongr (Equiv.refl R.Reg) (wordE (T := T) l a)) := by
    rw [laws.reader_sum, Matrix.mul_one, kron_one_wordE l a]
    rfl
  rw [hW]
  have hmat : (Matrix.of fun (p q : R.Reg × WordIdx T.dim []) => ∑ w,
      ((wordPassageAt T.σ (T.passage laws) [a] l).c *
        ((leftMulR (R.regAlgebra laws) z ⊗ₖ
            (1 : Matrix (Fin (R.letterDim (T.lo l a))) (Fin (R.letterDim (T.lo l a))) L.K)) *
          ∑ i ∈ Finset.univ, R.reader (T.lo l a) i).submatrix
          ⇑(Equiv.prodCongr (Equiv.refl R.Reg) (wordE (T := T) l a))
          ⇑(Equiv.prodCongr (Equiv.refl R.Reg) (wordE (T := T) l a)) *
        (wordPassageAt T.σ (T.passage laws) [a] l).cinv) (w, p.1) (w, q.1)) =
      Matrix.of fun (p q : R.Reg × WordIdx T.dim []) => R.letterLoop (T.lo l a)
        ((leftMulR (R.regAlgebra laws) z ⊗ₖ
            (1 : Matrix (Fin (R.letterDim (T.lo l a))) (Fin (R.letterDim (T.lo l a))) L.K)) *
          ∑ i ∈ Finset.univ, R.reader (T.lo l a) i) p.1 q.1 := by
    ext p q
    exact sum_trace_word (laws := laws) l a _ p.1 q.1
  rw [hmat]
  simp only [Matrix.mulVec, dotProduct, twUnitVec, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.of_apply]

variable (M : MoritaLines R laws)

omit K in
/-- The coordinates of zero are zero. -/
theorem coord_zero (b : Fin M.blocks) (j k : Fin (M.size b)) : M.coord (0 : R.Reg → L.K) b j k = 0 := by
  rw [M.coord_eq, MoritaRel.inner_zero_right, zero_div]

/-- **The reading of the loop of a selected letter at a right block** (Sections 12 and 13): zero unless the list at the
root of `D` is `1`, and then `∑_b κ_(Θ_i)(b, c') ·` the reading of `D` at `b` at the inner lift, the weight of the
reader `i` of the typed letter from its left block `b` to its right block `c'`. -/
theorem twReadAt_loop1S (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (a : Fin n)
    (D : Expr S [] []) (j : Fin (readers a)) (ℓ : Expr.Labels R.Perms readers D) (c' : Fin M.blocks) :
    twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loop1S a D) (K.loop1LS a j ℓ) =
      if Expr.top D ℓ = 1 then
        ∑ b, M.loopWeight (T.lo (leftLift T.σ [a] ρ) a) {Fin.cast (hreaders (leftLift T.σ [a] ρ) a).symm j} b c' *
          twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M b (leftLift T.σ [a] ρ) D ℓ
      else 0 := by
  unfold twReadAt
  rw [K.twValue_loop1S hA hT]
  by_cases htop : Expr.top D ℓ = 1
  swap
  · rw [ite_eq_right htop, ite_eq_right htop, coord_zero]
  rw [ite_eq_left htop, ite_eq_left htop,
    ← Finset.sum_singleton (fun i => R.reader (T.lo (leftLift T.σ [a] ρ) a) i)
      (Fin.cast (hreaders (leftLift T.σ [a] ρ) a).symm j)]
  exact M.coord_letterLoop _ _ (isCentral_twValue (laws := laws) (mat := mat) (hreaders := hreaders) hA _ D ℓ htop) c'

/-- **The reading of the loop of an unselected letter at a right block** (Section 14): zero unless the list at the
root of `D` is `1`, and then `∑_b κ(b, c') ·` the reading of `D` at `b` at the inner lift, the weight of all the
readers of the typed letter. -/
theorem twReadAt_loop1U (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (a : Fin n)
    (D : Expr S [] []) (ℓ : Expr.Labels R.Perms readers D) (c' : Fin M.blocks) :
    twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loop1U a D) (K.loop1LU a ℓ) =
      if Expr.top D ℓ = 1 then
        ∑ b, M.loopWeight (T.lo (leftLift T.σ [a] ρ) a) Finset.univ b c' *
          twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M b (leftLift T.σ [a] ρ) D ℓ
      else 0 := by
  unfold twReadAt
  rw [K.twValue_loop1U hA hT]
  by_cases htop : Expr.top D ℓ = 1
  swap
  · rw [ite_eq_right htop, ite_eq_right htop, coord_zero]
  rw [ite_eq_left htop, ite_eq_left htop]
  exact M.coord_letterLoop _ _ (isCentral_twValue (laws := laws) (mat := mat) (hreaders := hreaders) hA _ D ℓ htop) c'

end LoopCaps

/-- **The mask of the nested loops of a word** around `D`: the mask of `D` on its coordinates, no masked node of the
loops (the inner expression starts at the coordinate `6 |W|`). -/
def loopM {n : ℕ} {S : CouponSignature n} (W : List (Fin n)) (D : Expr S [] []) (m : ℕ → Bool) : ℕ → Bool :=
  fun k => if 6 * W.length ≤ k ∧ k < 6 * W.length + Expr.arity D then m (k - 6 * W.length) else false

end SymPlGH.Evaluation.Odd.Record
