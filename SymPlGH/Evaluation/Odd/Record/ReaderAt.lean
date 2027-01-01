module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStates
public import SymPlGH.Evaluation.Odd.Record.SelectedTransport
public import SymPlGH.Evaluation.Odd.Record.Verification

/-!
# The reader at a position of a word

Lemma 15.17 (the piece projection at a reader slot is the reader `Θ_i`, a
bimodule projection), Lemma 15.17 (`α_g Θ_i = Θ_{g(i)} α_g`), Lemma 13.25
(the tensor rule), Lemma 15.24 (the product `P_U` of the piece projections
of the selected word).

The reader `Θ_i` acting at the position `q` of a word `w` (`posReader`) is defined by recursion on the
word: at the first letter it is `Θ_i ⊗ I`, at a later position it is the loop of the reader on the
rest of the word through the first letter. It is the map `growOp l r Θ_i` of the tensor rule at
every split `w = l a r` with `|l| = q` (`growOp_wordReader`). It is a projection that commutes with
left multiplication (`posReader_idem`, `twisted_posReader`), and it passes a coupon `X` applied at the
gap after `l` by the tensor rule:

* a reader left of the coupon is transported by the coupon's label `h`, `Θ_i ↦ Θ_{h(i)}`
  (`growOp_posReader_left`): the line of `R` passes the letters before the coupon and back, twisted by
  `α_h` (the core loop identity, `loopMap_catMat`);
* a reader right of the coupon keeps its slot and moves by the change of length
  (`growOp_posReader_right`): it commutes with left multiplication, so its loop passes the coupon.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

section Generic

variable {Y U W W' : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
  [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

/-- **Maps on `F(Y W)` are determined on the products `θ ⋆ ψ`.** -/
theorem catMat_ext {Z : Type} (P : RefPassage R.Reg Y L.K) {M N : Matrix Z (R.Reg × (Y × W)) L.K}
    (h : ∀ θ, M * R.catMat (R.regAlgebra laws) P θ W = N * R.catMat (R.regAlgebra laws) P θ W) :
    M = N := by
  ext z ⟨r, y, w⟩
  have hv := congrArg (fun T => (T *ᵥ (fun q : R.Reg × W => R.unit q.1 * if q.2 = w then 1 else 0)) z)
    (h (Pi.single (r, y) 1))
  simp only [← Matrix.mulVec_mulVec, R.catMat_mulVec_unit laws] at hv
  have e : (fun p : R.Reg × (Y × W) => (Pi.single (r, y) (1 : L.K) : R.Reg × Y → L.K) (p.1, p.2.1) *
      if p.2.2 = w then 1 else 0) = Pi.single (r, (y, w)) 1 := by
    funext ⟨r', y', w'⟩
    simp only [Pi.single_apply, Prod.mk.injEq]
    by_cases h1 : r' = r <;> by_cases h2 : y' = y <;> by_cases h3 : w' = w <;> simp [h1, h2, h3]
  rw [e] at hv
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hv

/-- The loop map through a passage is multiplicative. -/
theorem loopMap_mul (P : RefPassage R.Reg Y L.K) (M : Matrix (R.Reg × U) (R.Reg × W') L.K)
    (N : Matrix (R.Reg × W') (R.Reg × W) L.K) :
    R.loopMap P M * R.loopMap P N = R.loopMap P (M * N) := by
  simp only [loopMap, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (passFirst P W') (passFirstInv P W'), passFirst_mul_inv, Matrix.one_mul,
    ← Matrix.mul_assoc (onSecond Y M), onSecond_mul]

omit [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] [DecidableEq W'] in
/-- The right extension is multiplicative. -/
theorem extendRight_mul (M : Matrix (R.Reg × U) (R.Reg × W') L.K)
    (N : Matrix (R.Reg × W') (R.Reg × Y) L.K) :
    R.extendRight M W * R.extendRight N W = R.extendRight (M * N) W := by
  ext ⟨r, v, w⟩ ⟨b, y, w'⟩
  simp only [extendRight, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hw : w = w'
  · subst hw
    simp
  · simp only [hw, ite_false, mul_zero]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : w = x
    · subst hx; simp [hw]
    · simp [hx]

/-- The loop of a map commuting with left multiplication passes the products `θ ⋆ ψ`. -/
theorem loop_catMat_one (P : RefPassage R.Reg Y L.K) (θ : R.Reg × Y → L.K)
    {Q : Matrix (R.Reg × W') (R.Reg × W) L.K} (hQ : R.Twisted laws 1 Q)
    (hP : R.SlotComm P (R.slotAction 1)) :
    R.loopMap P Q * R.catMat (R.regAlgebra laws) P θ W =
      R.catMat (R.regAlgebra laws) P θ W' * Q := by
  rw [R.loopMap_catMat laws P θ hQ hP, laws.slotAction_one, Matrix.one_kronecker_one,
    Matrix.one_mulVec]

/-- **A bimodule map on the first factor passes a coupon looped past it**, transported by the
coupon's label: if `(α_h ⊗ I) Q = Q' (α_h ⊗ I)`, then `loop(X)(Q ⊗ I) = (Q' ⊗ I) loop(X)`. -/
theorem loopMap_extendRight_comm (P : RefPassage R.Reg Y L.K) {h : R.Perms}
    (hP : R.SlotComm P (R.slotAction h)) {Q Q' : Matrix (R.Reg × Y) (R.Reg × Y) L.K}
    (hQ : RightLin (R.regAlgebra laws) P P Q) (hQ' : RightLin (R.regAlgebra laws) P P Q')
    (hα : (R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)) * Q = Q' * (R.slotAction h ⊗ₖ (1 : Matrix Y Y L.K)))
    {X : Matrix (R.Reg × W') (R.Reg × W) L.K} (hX : R.Twisted laws h X) :
    R.loopMap P X * R.extendRight Q W = R.extendRight Q' W' * R.loopMap P X := by
  refine R.catMat_ext laws P fun θ => ?_
  rw [Matrix.mul_assoc, R.extendRight_catMat laws P P hQ, R.loopMap_catMat laws P _ hX hP,
    Matrix.mul_assoc (R.extendRight Q' W'), R.loopMap_catMat laws P _ hX hP, ← Matrix.mul_assoc,
    R.extendRight_catMat laws P P hQ', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hα]

/-- **A map commuting with left multiplication, looped past the first factor, passes a
right-linear map on that factor.** -/
theorem extendRight_loopMap_comm (PU : RefPassage R.Reg U L.K) (PV : RefPassage R.Reg Y L.K)
    {X : Matrix (R.Reg × Y) (R.Reg × U) L.K} (hX : RightLin (R.regAlgebra laws) PU PV X)
    {Q : Matrix (R.Reg × W) (R.Reg × W) L.K} (hQ : R.Twisted laws 1 Q)
    (hU : R.SlotComm PU (R.slotAction 1)) (hV : R.SlotComm PV (R.slotAction 1)) :
    R.extendRight X W * R.loopMap PU Q = R.loopMap PV Q * R.extendRight X W := by
  refine R.catMat_ext laws PU fun θ => ?_
  rw [Matrix.mul_assoc, R.loop_catMat_one laws PU θ hQ hU, ← Matrix.mul_assoc,
    R.extendRight_catMat laws PU PV hX, Matrix.mul_assoc (R.loopMap PV Q),
    R.extendRight_catMat laws PU PV hX, R.loop_catMat_one laws PV _ hQ hV]

end Generic

/-! ## Peeling the first letter -/

/-- A five-fold sum can be rotated. -/
theorem sum_rotate5 {A B C D E M : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] [AddCommMonoid M] (f : A → B → C → D → E → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ d, ∑ e, ∑ a, ∑ b, ∑ c, f a b c d e := by
  have s1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ a, ∑ b, ∑ d, ∑ e, ∑ c, f a b c d e := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_comm
  have s2 : ∑ a, ∑ b, ∑ d, ∑ e, ∑ c, f a b c d e = ∑ a, ∑ d, ∑ e, ∑ b, ∑ c, f a b c d e := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_comm
  rw [s1, s2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_comm

section Cable

variable {Y Y' W W' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

/-- **The loop through a cable is the nested loop** through its two parts. -/
theorem loopMap_cable (P : RefPassage R.Reg Y L.K) (P' : RefPassage R.Reg Y' L.K)
    (Z : Matrix (R.Reg × W') (R.Reg × W) L.K) :
    R.loopMap (P.cable P') Z = (R.loopMap P (R.loopMap P' Z)).submatrix
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc Y Y' W'))
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc Y Y' W)) := by
  ext ⟨r, ⟨y, y'⟩, w'⟩ ⟨b, ⟨z, z'⟩, w⟩
  rw [R.loopMap_apply, Matrix.submatrix_apply]
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, Equiv.prodAssoc_apply,
    R.loopMap_apply, Fintype.sum_prod_type, RefPassage.cable_c_apply, RefPassage.cable_cinv_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [sum_rotate5, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl
    fun x' _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by ring

end Cable

/-- **The tensor rule after a first letter** is the loop of the tensor rule on the rest through that
letter. -/
theorem growOp_cons (b : Fin R.letters) (l r : List (Fin R.letters)) {u V : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim V) (R.Reg × WordIdx R.letterDim u) L.K) :
    R.growOp laws (b :: l) r X = R.loopMap (R.refPassage laws b) (R.growOp laws l r X) := by
  ext ⟨r₀, y₀, z⟩ ⟨b₀, y₁, z'⟩
  rw [R.loopMap_apply]
  simp only [growOp, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
    extendRight, Matrix.of_apply]
  change R.loopMap ((R.refPassage laws b).cable (wordPassage (R.refPassage laws) l)) X _ _ * _ = _
  have e1 : appendEquiv R.letterDim (b :: l) V ((appendEquiv R.letterDim (b :: l ++ V) r) (y₀, z)).1 =
      ((y₀, (appendEquiv R.letterDim l V (appendEquiv R.letterDim (l ++ V) r z).1).1),
        (appendEquiv R.letterDim l V (appendEquiv R.letterDim (l ++ V) r z).1).2) := rfl
  have e2 : appendEquiv R.letterDim (b :: l) u ((appendEquiv R.letterDim (b :: l ++ u) r) (y₁, z')).1 =
      ((y₁, (appendEquiv R.letterDim l u (appendEquiv R.letterDim (l ++ u) r z').1).1),
        (appendEquiv R.letterDim l u (appendEquiv R.letterDim (l ++ u) r z').1).2) := rfl
  have e3 : ((appendEquiv R.letterDim (b :: l ++ V) r) (y₀, z)).2 =
      (appendEquiv R.letterDim (l ++ V) r z).2 := rfl
  have e4 : ((appendEquiv R.letterDim (b :: l ++ u) r) (y₁, z')).2 =
      (appendEquiv R.letterDim (l ++ u) r z').2 := rfl
  rw [e1, e2, e3, e4, R.loopMap_cable]
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
    Equiv.prodAssoc_apply, R.loopMap_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl
    fun t' _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl
    fun _ _ => by ring

/-- **The tensor rule at the start of the word** is the map on the first factor. -/
theorem growOp_nil (r : List (Fin R.letters)) {u V : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim V) (R.Reg × WordIdx R.letterDim u) L.K) :
    R.growOp laws [] r X = (R.extendRight X (WordIdx R.letterDim r)).submatrix
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim V r))
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u r)) := by
  ext ⟨r₀, z⟩ ⟨b₀, z'⟩
  simp only [growOp, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
    extendRight, Matrix.of_apply, R.loopMap_apply]
  congr 1
  change (∑ y : Unit, ∑ s, ∑ s', (RefPassage.trivial R.Reg L.K).cinv _ (y, s) * X (s, _) (s', _) *
    (RefPassage.trivial R.Reg L.K).c (y, s') _) = _
  simp [RefPassage.trivial]
  rfl

/-- The loop through the empty word. -/
theorem loopMap_trivial {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    (Q : Matrix (R.Reg × W') (R.Reg × W) L.K) :
    R.loopMap (RefPassage.trivial R.Reg L.K) Q = Q.submatrix
      (Equiv.prodCongr (Equiv.refl _) (Equiv.punitProd W'))
      (Equiv.prodCongr (Equiv.refl _) (Equiv.punitProd W)) := by
  ext ⟨r₀, ⟨⟩, z⟩ ⟨b₀, ⟨⟩, z'⟩
  rw [R.loopMap_apply]
  simp [RefPassage.trivial]

/-! ## The reader at a position -/

/-- **The reader `Θ_i` at the position `q` of a word** (Lemma 15.17): `Θ_i ⊗ I` at the first letter,
the loop through the first letter of the reader on the rest at a later position; the identity if
`i` is not a slot of the letter or `q` is not a position. -/
def posReader : ∀ (w : List (Fin R.letters)), ℕ → ℕ →
    Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K
  | [], _, _ => 1
  | b :: w, 0, i => if h : i < R.readerCount b then
      (R.extendRight (R.reader b ⟨i, h⟩) (WordIdx R.letterDim w) :
        Matrix (R.Reg × (Fin (R.letterDim b) × WordIdx R.letterDim w))
          (R.Reg × (Fin (R.letterDim b) × WordIdx R.letterDim w)) L.K) else 1
  | b :: w, q + 1, i => R.loopMap (R.refPassage laws b) (posReader w q i)

/-- The positional reader of `b :: w` at position zero, for a slot of `b`, is the reader of `b`
extended to the right. -/
theorem posReader_zero_of_lt (b : Fin R.letters) (w : List (Fin R.letters)) {i : ℕ}
    (h : i < R.readerCount b) :
    R.posReader laws (b :: w) 0 i = R.extendRight (R.reader b ⟨i, h⟩) (WordIdx R.letterDim w) := by
  simp [posReader, h]

/-- The positional reader of `b :: w` at position zero, beyond the slots of `b`, is the identity. -/
theorem posReader_zero_of_not_lt (b : Fin R.letters) (w : List (Fin R.letters)) {i : ℕ}
    (h : ¬ i < R.readerCount b) : R.posReader laws (b :: w) 0 i = 1 := by
  simp [posReader, h]

/-- The positional reader of `b :: w` at position `q + 1` is the loop map of the positional reader
of `w` at `q`. -/
theorem posReader_succ (b : Fin R.letters) (w : List (Fin R.letters)) (q i : ℕ) :
    R.posReader laws (b :: w) (q + 1) i = R.loopMap (R.refPassage laws b) (R.posReader laws w q i) :=
  rfl

/-- **The reader at a position is idempotent.** -/
theorem posReader_idem : ∀ (w : List (Fin R.letters)) (q i : ℕ),
    R.posReader laws w q i * R.posReader laws w q i = R.posReader laws w q i
  | [], _, _ => Matrix.mul_one 1
  | b :: w, 0, i => by
    by_cases h : i < R.readerCount b
    · rw [R.posReader_zero_of_lt laws b w h, R.extendRight_mul, laws.reader_orth]
      simp
    · rw [R.posReader_zero_of_not_lt laws b w h, Matrix.mul_one]
  | b :: w, q + 1, i => by
    rw [R.posReader_succ, R.loopMap_mul, posReader_idem w q i]

/-- **The reader at a position commutes with left multiplication.** -/
theorem twisted_posReader : ∀ (w : List (Fin R.letters)) (q i : ℕ),
    R.Twisted laws 1 (R.posReader laws w q i)
  | [], _, _ => R.twisted_one_mat laws
  | b :: w, 0, i => by
    by_cases h : i < R.readerCount b
    · rw [R.posReader_zero_of_lt laws b w h]
      exact R.twisted_extendRight laws (reader_twisted laws b _)
    · rw [R.posReader_zero_of_not_lt laws b w h]
      exact R.twisted_one_mat laws
  | b :: w, q + 1, i => by
    rw [R.posReader_succ]
    exact R.twisted_loopMap laws _ (R.passLeft_letter laws b) (fun g => R.slotComm_letter laws b g)
      (twisted_posReader w q i)

/-- **The reader at a split position is the tensor rule of the reader.** -/
theorem growOp_wordReader (a : Fin R.letters) (r : List (Fin R.letters)) (i : ℕ)
    (hi : i < R.readerCount a) : ∀ l : List (Fin R.letters),
    R.growOp laws l r (R.wordReader a ⟨i, hi⟩) = R.posReader laws ((l ++ [a]) ++ r) l.length i
  | [] => by
    rw [R.growOp_nil]
    change _ = R.posReader laws (a :: r) 0 i
    rw [R.posReader_zero_of_lt laws a r hi]
    ext ⟨r₀, y, z⟩ ⟨b₀, y', z'⟩
    rfl
  | b :: l => by
    rw [R.growOp_cons, growOp_wordReader a r i hi l]
    rfl

/-- **The tensor rule is twisted by the label of the map.** -/
theorem twisted_growOp (l r : List (Fin R.letters)) {u V : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim V) (R.Reg × WordIdx R.letterDim u) L.K} {h : R.Perms}
    (hX : R.Twisted laws h X) : R.Twisted laws h (R.growOp laws l r X) :=
  R.twisted_submatrix laws (R.twisted_extendRight laws (R.twisted_submatrix laws
    (R.twisted_loopMap laws _ (R.passLeft_wordPassage laws l) (fun g => R.slotComm_word laws g l) hX)
    _ _)) _ _

/-- **A reader left of a coupon passes it, transported by the coupon's label** (Lemma 13.27). -/
theorem growOp_posReader_left (r : List (Fin R.letters)) {u V : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim V) (R.Reg × WordIdx R.letterDim u) L.K} {h : R.Perms}
    (hX : R.Twisted laws h X) : ∀ (l : List (Fin R.letters)) (q : ℕ) (hq : q < l.length) (i : ℕ),
    R.growOp laws l r X * R.posReader laws ((l ++ u) ++ r) q i =
      R.posReader laws ((l ++ V) ++ r) q (R.slotAct h l[q] i) * R.growOp laws l r X
  | [], q, hq, _ => absurd hq (Nat.not_lt_zero q)
  | b :: l, 0, _, i => by
    rw [R.growOp_cons]
    change R.loopMap (R.refPassage laws b) (R.growOp laws l r X) *
        R.posReader laws (b :: ((l ++ u) ++ r)) 0 i =
      R.posReader laws (b :: ((l ++ V) ++ r)) 0 (R.slotAct h b i) *
        R.loopMap (R.refPassage laws b) (R.growOp laws l r X)
    by_cases hi : i < R.readerCount b
    · have hs : R.slotAct h b i = (R.readerAct h b ⟨i, hi⟩).val := by
        simp [RecordDatum.slotAct, hi]
      rw [R.posReader_zero_of_lt laws b _ hi, hs,
        R.posReader_zero_of_lt laws b _ (R.readerAct h b ⟨i, hi⟩).isLt]
      simp only [Fin.eta]
      exact R.loopMap_extendRight_comm laws _ (R.slotComm_letter laws b h)
        (R.reader_rightLin_letter laws b _) (R.reader_rightLin_letter laws b _)
        (laws.reader_slotAction b ⟨i, hi⟩ h) (R.twisted_growOp laws l r hX)
    · have hs : R.slotAct h b i = i := by simp [RecordDatum.slotAct, hi]
      rw [hs, R.posReader_zero_of_not_lt laws b _ hi, R.posReader_zero_of_not_lt laws b _ hi,
        Matrix.mul_one, Matrix.one_mul]
  | b :: l, q + 1, hq, i => by
    rw [R.growOp_cons]
    change R.loopMap (R.refPassage laws b) (R.growOp laws l r X) *
        R.loopMap (R.refPassage laws b) (R.posReader laws ((l ++ u) ++ r) q i) =
      R.loopMap (R.refPassage laws b)
          (R.posReader laws ((l ++ V) ++ r) q (R.slotAct h (l[q]'(by simpa using hq)) i)) *
        R.loopMap (R.refPassage laws b) (R.growOp laws l r X)
    rw [R.loopMap_mul, R.loopMap_mul,
      growOp_posReader_left r hX l q (by simpa using hq) i]

/-- **The reader at a position after a word is the loop of the reader through that word.** -/
theorem posReader_append_right : ∀ (u r : List (Fin R.letters)) (q i : ℕ),
    R.posReader laws (u ++ r) (u.length + q) i =
      (R.loopMap (wordPassage (R.refPassage laws) u) (R.posReader laws r q i)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u r))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u r))
  | [], r, q, i => by
    change R.posReader laws r (0 + q) i = _
    rw [Nat.zero_add]
    change _ = (R.loopMap (RefPassage.trivial R.Reg L.K) (R.posReader laws r q i)).submatrix _ _
    rw [R.loopMap_trivial, Matrix.submatrix_submatrix]
    ext ⟨r₀, z⟩ ⟨b₀, z'⟩
    rfl
  | b :: u, r, q, i => by
    have e : (b :: u).length + q = (u.length + q) + 1 := by simp; omega
    rw [e]
    change R.loopMap (R.refPassage laws b) (R.posReader laws (u ++ r) (u.length + q) i) = _
    rw [posReader_append_right u r q i]
    change _ = (R.loopMap ((R.refPassage laws b).cable (wordPassage (R.refPassage laws) u))
      (R.posReader laws r q i)).submatrix _ _
    rw [R.loopMap_cable]
    ext ⟨r₀, y₀, z⟩ ⟨b₀, y₁, z'⟩
    simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
      R.loopMap_apply]
    rfl

/-- **A reader right of a coupon passes it** and moves by the change of length. -/
theorem growOp_posReader_right (r : List (Fin R.letters)) {u V : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim V) (R.Reg × WordIdx R.letterDim u) L.K}
    (hXr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
      (wordPassage (R.refPassage laws) V) X) : ∀ (l : List (Fin R.letters)) (q i : ℕ),
    R.growOp laws l r X * R.posReader laws ((l ++ u) ++ r) (l.length + u.length + q) i =
      R.posReader laws ((l ++ V) ++ r) (l.length + V.length + q) i * R.growOp laws l r X
  | [], q, i => by
    have e1 : ([] : List (Fin R.letters)).length + u.length + q = u.length + q := by simp
    have e2 : ([] : List (Fin R.letters)).length + V.length + q = V.length + q := by simp
    rw [e1, e2]
    have key : (R.extendRight X (WordIdx R.letterDim r)).submatrix
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim V r))
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u r)) *
          R.posReader laws (u ++ r) (u.length + q) i =
        R.posReader laws (V ++ r) (V.length + q) i *
          (R.extendRight X (WordIdx R.letterDim r)).submatrix
            (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim V r))
            (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u r)) := by
      rw [R.posReader_append_right, R.posReader_append_right,
        Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
        R.extendRight_loopMap_comm laws _ _ hXr (R.twisted_posReader laws r q i)
          (R.slotComm_word laws 1 u) (R.slotComm_word laws 1 V)]
    rw [R.growOp_nil]
    exact key
  | b :: l, q, i => by
    have e1 : (b :: l).length + u.length + q = (l.length + u.length + q) + 1 := by simp; omega
    have e2 : (b :: l).length + V.length + q = (l.length + V.length + q) + 1 := by simp; omega
    rw [e1, e2, R.growOp_cons]
    change R.loopMap (R.refPassage laws b) (R.growOp laws l r X) *
        R.loopMap (R.refPassage laws b) (R.posReader laws ((l ++ u) ++ r) (l.length + u.length + q) i) =
      R.loopMap (R.refPassage laws b) (R.posReader laws ((l ++ V) ++ r) (l.length + V.length + q) i) *
        R.loopMap (R.refPassage laws b) (R.growOp laws l r X)
    rw [R.loopMap_mul, R.loopMap_mul, growOp_posReader_right r hXr l q i]

/-- **The reader at a position of the first word of a concatenation.** -/
theorem posReader_append_left : ∀ (w w' : List (Fin R.letters)) (q i : ℕ), q < w.length →
    R.posReader laws (w ++ w') q i =
      (R.extendRight (R.posReader laws w q i) (WordIdx R.letterDim w')).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim w w'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim w w'))
  | [], _, q, _, hq => absurd hq (Nat.not_lt_zero q)
  | b :: w, w', 0, i, _ => by
    change R.posReader laws (b :: (w ++ w')) 0 i = _
    by_cases hi : i < R.readerCount b
    · rw [R.posReader_zero_of_lt laws b _ hi, R.posReader_zero_of_lt laws b _ hi]
      ext ⟨r₀, y₀, z⟩ ⟨b₀, y₁, z'⟩
      simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
        extendRight, Matrix.of_apply]
      change _ = R.reader b ⟨i, hi⟩ (r₀, y₀) (b₀, y₁) *
          (if (appendEquiv R.letterDim w w' z).1 = (appendEquiv R.letterDim w w' z').1 then 1 else 0) *
          (if (appendEquiv R.letterDim w w' z).2 = (appendEquiv R.letterDim w w' z').2 then 1 else 0)
      by_cases hz : z = z'
      · subst hz; simp
      · have : ¬ ((appendEquiv R.letterDim w w' z).1 = (appendEquiv R.letterDim w w' z').1 ∧
            (appendEquiv R.letterDim w w' z).2 = (appendEquiv R.letterDim w w' z').2) := by
          rw [← Prod.ext_iff]
          exact fun h => hz ((appendEquiv R.letterDim w w').injective h)
        by_cases h1 : (appendEquiv R.letterDim w w' z).1 = (appendEquiv R.letterDim w w' z').1
        · simp [hz, h1, show ¬ (appendEquiv R.letterDim w w' z).2 =
            (appendEquiv R.letterDim w w' z').2 from fun h2 => this ⟨h1, h2⟩]
        · simp [hz, h1]
    · rw [R.posReader_zero_of_not_lt laws b _ hi, R.posReader_zero_of_not_lt laws b _ hi,
        R.extendRight_one, Matrix.submatrix_one_equiv]
  | b :: w, w', q + 1, i, hq => by
    change R.loopMap (R.refPassage laws b) (R.posReader laws (w ++ w') q i) = _
    rw [posReader_append_left w w' q i (by simpa using hq)]
    ext ⟨r₀, y₀, z⟩ ⟨b₀, y₁, z'⟩
    simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
      extendRight, Matrix.of_apply, R.loopMap_apply, R.posReader_succ]
    change _ = (∑ x, ∑ s, ∑ s', (R.refPassage laws b).cinv (r₀, y₀) (x, s) *
        R.posReader laws w q i (s, (appendEquiv R.letterDim w w' z).1)
          (s', (appendEquiv R.letterDim w w' z').1) *
        (R.refPassage laws b).c (x, s') (b₀, y₁)) *
      (if (appendEquiv R.letterDim w w' z).2 = (appendEquiv R.letterDim w w' z').2 then 1 else 0)
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl
      fun _ _ => by ring

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
