module

public import SymPlGH.Paper.Section14PlusCrossDualTyped
public import SymPlGH.Paper.Section14WrapCrossDualWordDef

/-!
# The dual colour passing a whole word (Lemma 14.51)

In the proof of Lemma 14.51 (Rule 2) a whole string `Y` wraps a disc, and the crossings of its letters with the colour
wires of the port are unitary and respect the numbered parts number by number. The dual colour passing `Y` is the
colour passing `Y` from its right, bent along the genuine cup and cap of the colour (`crossDualXW`).

* `unitOf_eq_one_kron_value`: an expression with no reader whose coupons pass the reference has the value `1 ⊗ V` at
  every consistent label, `V` its plain value.
* `BentLawW`: a crossing of a colour with a word is a coisometry with its colour legs exchanged. It holds for one
  letter from its entries (`bentLawW_one`) and passes along a step of the crossing with a word (`bentLawW_cons`,
  `bentLawW_crossChainStep`).
* `value_crossDualXW_apply`, `value_crossDualXW_apply_genuine`: the entries of the plain value of the dual colour
  passing a word; at the genuine cup and cap they are those of the crossing with its colour legs exchanged.
* `value_crossDualXW_mul_conj`, `rightInvProp_crossDualXW`: **the dual colour passing a word has a right inverse**
  when its pieces are plain and the crossing of the colour with the word satisfies the bent law.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section PlainValue

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **An expression whose coupons pass the reference, with no reader.** -/
def Expr.PlainPass (R : RecordDatum L) : ∀ {u v : List (Fin R.letters)}, Expr R.signature u v → Prop
  | _, _, .coupon k => PassesReference (R := R) (R.signature.input k) (R.signature.output k) (R.signatureMat k)
  | _, _, .id _ => True
  | _, _, .read _ => False
  | _, _, .comp f g => Expr.PlainPass R f ∧ Expr.PlainPass R g
  | _, _, .tensor f g => Expr.PlainPass R f ∧ Expr.PlainPass R g

/-- `I_Y ⊗ (1 ⊗ N)` moves past the passage of `Y` as `1 ⊗ (1 ⊗ N)`. -/
theorem onSecond_oneKron_passFirst {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage R.Reg Y L.K)
    {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (N : Matrix B C L.K) :
    onSecond Y ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ N) * passFirst P C =
      passFirst P B * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ ((1 : Matrix Y Y L.K) ⊗ₖ N)) := by
  ext ⟨y, r, b⟩ ⟨r', y', c⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, onSecond, passFirst, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  ring

/-- **The value of an expression whose coupons pass the reference is plain** (Lemma 13.19): at every consistent label
the value at the unit is `1 ⊗ V`, `V` the plain value of the expression. -/
theorem unitOf_eq_one_kron_value : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.PlainPass R e →
    ∀ ℓ, R.ConsistentNode laws e ℓ →
      R.unitOf laws e ℓ = (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value R.letterDim R.signatureMat e
  | _, _, .coupon k, hp, ℓ, hc => by
      rw [unitOf_coupon_natural laws k (naturalCoupon_of_passes laws k hp) ℓ hc, conjugate_eq_of_passes laws hp]
      rfl
  | _, _, .id w, _, ℓ, hc => by
      rw [R.unitOf_id laws w ℓ hc]
      exact Matrix.one_kronecker_one.symm
  | _, _, .read _, hp, _, _ => hp.elim
  | _, _, .comp f g, hp, ℓ, hc => by
      rw [R.unitOf_comp laws f g ℓ hc, unitOf_eq_one_kron_value g hp.2 ℓ.2.2 hc.2.1,
        unitOf_eq_one_kron_value f hp.1 ℓ.2.1 hc.1, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      rfl
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, hp, ℓ, hc => by
      have hf := unitOf_eq_one_kron_value f hp.1 ℓ.2.1 hc.1
      have hg := unitOf_eq_one_kron_value g hp.2 ℓ.2.2 hc.2.1
      rw [R.unitOf_tensor laws f g ℓ hc, tensorConj_eq]
      have hf' : atUnit (R.regAlgebra laws) (R.termOf laws f ℓ.2.1) =
          (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value R.letterDim R.signatureMat f := hf
      have hg' : atUnit (R.regAlgebra laws) (R.termOf laws g ℓ.2.2) =
          (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value R.letterDim R.signatureMat g := hg
      rw [hf', hg', Matrix.mul_assoc, onSecond_oneKron_passFirst, ← Matrix.mul_assoc,
        onFirst_passFirst_eq_firstOnR, firstOnR_oneKron, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, one_kron_submatrix_prodCongr]
      rfl

end PlainValue

section BentLaw

variable {n : ℕ} (dim : Fin n → ℕ) {K : Type} [Field K] (conj : K →+* K)

/-- **A crossing of a colour with a word is a coisometry with its colour legs exchanged** (Lemma 14.51: the crossings
are unitary): for every input colour `o`, the entries over the output colour and the input word are orthonormal. -/
def BentLawW {c c₁ : Fin n} {Y : List (Fin n)}
    (M : Matrix (WordIdx dim ([c] ++ Y)) (WordIdx dim ([] ++ (Y ++ [c₁]))) K) : Prop :=
  ∀ (o o₂ : Fin (dim c₁)) (a' a₂ : WordIdx dim Y),
    ∑ m : Fin (dim c), ∑ a : WordIdx dim Y,
      M (m, a') ((appendEquiv dim Y [c₁]).symm (a, (o, ()))) *
        conj (M (m, a₂) ((appendEquiv dim Y [c₁]).symm (a, (o₂, ())))) =
      if o = o₂ ∧ a' = a₂ then 1 else 0

/-- The splitting of a word after a first letter. -/
theorem appendEquiv_cons_symm (y : Fin n) (Y u : List (Fin n)) (a₁ : Fin (dim y)) (a : WordIdx dim Y)
    (b : WordIdx dim u) :
    (appendEquiv dim (y :: Y) u).symm ((a₁, a), b) = (a₁, (appendEquiv dim Y u).symm (a, b)) := rfl

/-- **The bent law passes to a longer word** (Lemma 14.51): the crossing of a colour with `y :: Y`, the crossing
`M'` of the colour with `Y` followed by the crossing `C` of the colour with `y`, is a coisometry with its colour legs
exchanged when `C` and `M'` are. -/
theorem bentLawW_cons {c c₂ c₁ y : Fin n} {Y : List (Fin n)}
    (C : Matrix (WordIdx dim ([c] ++ [y])) (WordIdx dim ([] ++ ([y] ++ [c₂]))) K)
    (M' : Matrix (WordIdx dim ([c₂] ++ Y)) (WordIdx dim ([] ++ (Y ++ [c₁]))) K)
    (M : Matrix (WordIdx dim ([c] ++ (y :: Y))) (WordIdx dim ([] ++ ((y :: Y) ++ [c₁]))) K)
    (hM : ∀ (m : Fin (dim c)) (a'₁ : Fin (dim y)) (a'r : WordIdx dim Y) (a₁ : Fin (dim y))
      (r : WordIdx dim (Y ++ [c₁])),
      M (m, (a'₁, a'r)) (a₁, r) = ∑ k : Fin (dim c₂), C (m, (a'₁, ())) (a₁, (k, ())) * M' (k, a'r) r)
    (hC : BentLawW dim conj C) (hM' : BentLawW dim conj M') : BentLawW dim conj M := by
  intro o o₂ ⟨a'₁, a'r⟩ ⟨a₂₁, a₂r⟩
  have hsplit : ∀ F : WordIdx dim (y :: Y) → K, ∑ a : WordIdx dim (y :: Y), F a = ∑ a₁ : Fin (dim y),
      ∑ ar : WordIdx dim Y, F (a₁, ar) := fun F => Fintype.sum_prod_type' (fun a₁ ar => F (a₁, ar))
  have key : ∀ k k' : Fin (dim c₂),
      ∑ m : Fin (dim c), ∑ a₁ : Fin (dim y), C (m, (a'₁, ())) (a₁, (k, ())) * conj (C (m, (a₂₁, ())) (a₁, (k', ()))) =
        if k = k' ∧ a'₁ = a₂₁ then 1 else 0 := fun k k' => by
    have h := hC k k' (a'₁, ()) (a₂₁, ())
    have hs : ∀ F : WordIdx dim [y] → K, ∑ a : WordIdx dim [y], F a = ∑ a₁ : Fin (dim y), F (a₁, ()) :=
      fun F => (Fintype.sum_prod_type' (fun a₁ (u : Unit) => F (a₁, u))).trans (by simp)
    rw [show (if k = k' ∧ ((a'₁, ()) : WordIdx dim [y]) = (a₂₁, ()) then (1 : K) else 0) =
      if k = k' ∧ a'₁ = a₂₁ then 1 else 0 by simp] at h
    rw [← h]
    exact Finset.sum_congr rfl fun m _ =>
      (hs (fun a => C (m, (a'₁, ())) ((appendEquiv dim [y] [c₂]).symm (a, (k, ()))) *
      conj (C (m, (a₂₁, ())) ((appendEquiv dim [y] [c₂]).symm (a, (k', ())))))).symm
  set F : Fin (dim c₂) → Fin (dim c₂) → K := fun k k' => ∑ ar : WordIdx dim Y,
    M' (k, a'r) ((appendEquiv dim Y [c₁]).symm (ar, (o, ()))) *
      conj (M' (k', a₂r) ((appendEquiv dim Y [c₁]).symm (ar, (o₂, ())))) with hF
  calc ∑ m : Fin (dim c), ∑ a : WordIdx dim (y :: Y),
        M (m, (a'₁, a'r)) ((appendEquiv dim (y :: Y) [c₁]).symm (a, (o, ()))) *
          conj (M (m, (a₂₁, a₂r)) ((appendEquiv dim (y :: Y) [c₁]).symm (a, (o₂, ()))))
      = ∑ m : Fin (dim c), ∑ a₁ : Fin (dim y), ∑ ar : WordIdx dim Y,
          (∑ k : Fin (dim c₂), C (m, (a'₁, ())) (a₁, (k, ())) *
            M' (k, a'r) ((appendEquiv dim Y [c₁]).symm (ar, (o, ())))) *
          conj (∑ k' : Fin (dim c₂), C (m, (a₂₁, ())) (a₁, (k', ())) *
            M' (k', a₂r) ((appendEquiv dim Y [c₁]).symm (ar, (o₂, ())))) :=
        Finset.sum_congr rfl fun m _ => (hsplit _).trans (Finset.sum_congr rfl fun a₁ _ =>
          Finset.sum_congr rfl fun ar _ => congrArg₂ (· * ·) (hM m a'₁ a'r a₁ _) (congrArg conj (hM m a₂₁ a₂r a₁ _)))
    _ = ∑ k : Fin (dim c₂), ∑ k' : Fin (dim c₂),
          (∑ m : Fin (dim c), ∑ a₁ : Fin (dim y),
            C (m, (a'₁, ())) (a₁, (k, ())) * conj (C (m, (a₂₁, ())) (a₁, (k', ())))) * F k k' := by
        simp only [hF, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
        simp only [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv
          { toFun := fun x => (x.2.2.2.2, x.2.2.2.1, x.2.2.1, x.1, x.2.1)
            invFun := fun x => (x.2.2.2.1, x.2.2.2.2, x.2.2.1, x.2.1, x.1)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } _ _ ?_
        rintro ⟨m, a₁, ar, k', k⟩
        simp only [Equiv.coe_fn_mk]
        ring
    _ = ∑ k : Fin (dim c₂), ∑ k' : Fin (dim c₂), (if k = k' ∧ a'₁ = a₂₁ then (1 : K) else 0) * F k k' := by
        simp only [key]
    _ = if o = o₂ ∧ ((a'₁, a'r) : WordIdx dim (y :: Y)) = (a₂₁, a₂r) then 1 else 0 := by
        by_cases ha : a'₁ = a₂₁
        · subst ha
          simp only [and_true, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hF]
          rw [hM' o o₂ a'r a₂r]
          simp [Prod.mk.injEq]
        · simp [ha]

end BentLaw

section WordValue

variable {n : ℕ} {S : CouponSignature n} (dim : Fin n → ℕ) {K : Type} [CommRing K]
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K)

/-- The plain value of an expression with its source retyped, at a retyped input index. -/
theorem value_castSource_apply {u u' v : List (Fin n)} (h : u = u') (e : OExpr S u v) (x : WordIdx dim v)
    (z : WordIdx dim u') :
    Expr.value dim mat (castSource h e) x z = Expr.value dim mat e x (cast (congrArg (WordIdx dim) h.symm) z) := by
  subst h; rfl

/-- A retyping of the coordinates of a word with a first letter keeps the first coordinate. -/
theorem cast_wordIdx_cons_eq (a : Fin n) {l l' : List (Fin n)} (h : a :: l = a :: l') (i : Fin (dim a))
    (r : WordIdx dim l) :
    cast (congrArg (WordIdx dim) h) ((i, r) : WordIdx dim (a :: l)) =
      (i, cast (congrArg (WordIdx dim) (List.cons.inj h).2) r) := by
  obtain rfl := (List.cons.inj h).2
  rfl

/-- A retyping of the coordinates of a word with a first letter keeps the first coordinate. -/
theorem cast_wordIdx_single_append (a : Fin n) {l l' : List (Fin n)} (h : [a] ++ l = [a] ++ l')
    (i : Fin (dim a)) (r : WordIdx dim l) :
    cast (congrArg (WordIdx dim) h) ((i, r) : WordIdx dim ([a] ++ l)) =
      (i, cast (congrArg (WordIdx dim) (List.append_cancel_left h)) r) := by
  obtain rfl := List.append_cancel_left h
  rfl

/-- The coordinates of a word with two letters appended, reassociated. -/
theorem appendEquiv_append_pair : ∀ (Y : List (Fin n)) (c₁ c'₁ : Fin n) (a : WordIdx dim Y) (y : Fin (dim c₁))
    (o : Fin (dim c'₁)) (h : Y ++ [c₁, c'₁] = (Y ++ [c₁]) ++ [c'₁]),
    appendEquiv dim (Y ++ [c₁]) [c'₁] (cast (congrArg (WordIdx dim) h)
        ((appendEquiv dim Y [c₁, c'₁]).symm (a, (y, (o, ()))))) =
      ((appendEquiv dim Y [c₁]).symm (a, (y, ())), (o, ()))
  | [], _, _, _, _, _, _ => rfl
  | b :: Y, c₁, c'₁, (a₀, a), y, o, h => by
      have hc := cast_wordIdx_cons_eq dim b h a₀ ((appendEquiv dim Y [c₁, c'₁]).symm (a, (y, (o, ()))))
      change appendEquiv dim (b :: (Y ++ [c₁])) [c'₁] (cast (congrArg (WordIdx dim) h)
        ((a₀, (appendEquiv dim Y [c₁, c'₁]).symm (a, (y, (o, ())))) : WordIdx dim (b :: (Y ++ [c₁, c'₁])))) = _
      rw [hc]
      have ih := appendEquiv_append_pair Y c₁ c'₁ a y o (List.cons.inj h).2
      exact congrArg (fun p : WordIdx dim (Y ++ [c₁]) × WordIdx dim [c'₁] =>
        (((a₀, p.1) : WordIdx dim (b :: (Y ++ [c₁]))), p.2)) ih

/-- **The entries of the plain value of the dual colour passing a word** (Lemma 14.51): at the output `(a', o)` and the
input `(i, a)`, the sum over the colour legs of the cap, the crossing and the cup. -/
theorem value_crossDualXW_apply {Y : List (Fin n)} {c c₁ c'₀ c'₁ : Fin n} (cA : OExpr S [] [c₁, c'₁])
    (L : OExpr S ([] ++ (Y ++ [c₁])) ([c] ++ Y)) (kA : OExpr S [c'₀, c] []) (a' : WordIdx dim Y)
    (o : Fin (dim c'₁)) (i : Fin (dim c'₀)) (a : WordIdx dim Y) :
    Expr.value dim mat (Section14Record.crossDualXW cA L kA) ((appendEquiv dim Y [c'₁]).symm (a', (o, ())))
        (i, (appendEquiv dim Y []).symm (a, ())) =
      ∑ x : Fin (dim c), ∑ y : Fin (dim c₁), Expr.value dim mat kA () (i, (x, ())) *
        Expr.value dim mat L (x, a') ((appendEquiv dim Y [c₁]).symm (a, (y, ()))) *
          Expr.value dim mat cA (y, (o, ())) () := by
  unfold Section14Record.crossDualXW
  simp only [Expr.value, Matrix.mul_apply]
  -- split the middle index: the dual colour, then the word and the colour legs
  have hcons : ∀ (b : Fin n) (w : List (Fin n)) (F : WordIdx dim (b :: w) → K),
      ∑ j, F j = ∑ j₁ : Fin (dim b), ∑ r : WordIdx dim w, F (j₁, r) :=
    fun b w F => Fintype.sum_prod_type' (fun j₁ r => F (j₁, r))
  have hunit : ∀ (b : Fin n) (F : WordIdx dim [b] → K), ∑ j, F j = ∑ j₁ : Fin (dim b), F (j₁, ()) :=
    fun b F => (hcons b [] F).trans (Finset.sum_congr rfl fun j₁ _ => by simp)
  have hsplitW : ∀ (F : WordIdx dim (Y ++ [c₁, c'₁]) → K), ∑ r, F r =
      ∑ b : WordIdx dim Y, ∑ y : Fin (dim c₁), ∑ o' : Fin (dim c'₁),
        F ((appendEquiv dim Y [c₁, c'₁]).symm (b, (y, (o', ())))) := fun F => by
    rw [← (appendEquiv dim Y [c₁, c'₁]).symm.sum_comp]
    refine (Fintype.sum_prod_type' (fun b p => F ((appendEquiv dim Y [c₁, c'₁]).symm (b, p)))).trans ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine (hcons c₁ [c'₁] _).trans (Finset.sum_congr rfl fun y _ => hunit c'₁ _)
  refine (hcons c'₀ (Y ++ [c₁, c'₁]) _).trans ?_
  simp only [hsplitW]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, appendEquiv, Equiv.trans_apply,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, Equiv.prodAssoc_symm_apply, Equiv.punitProd_symm_apply,
    Equiv.apply_symm_apply, Matrix.one_apply]
  have hpc : ∀ (w : List (Fin n)) (x : Fin (dim c'₀)) (r : WordIdx dim w),
      ((Equiv.refl (Fin (dim c'₀))).prodCongr (Equiv.punitProd (WordIdx dim w)).symm) (x, r) = (x, ((), r)) :=
    fun _ _ _ => rfl
  simp only [hpc, Equiv.apply_symm_apply, Prod.mk.injEq, and_true, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  simp only [value_castSource_apply]
  have hG : ∀ (h : [c'₀] ++ (Y ++ [c₁, c'₁]) = [c'₀] ++ (([] ++ (Y ++ [c₁])) ++ [c'₁]))
      (h₂ : [c'₀, c] ++ (Y ++ [c'₁]) = [c'₀] ++ (([c] ++ Y) ++ [c'₁])) (y : Fin (dim c₁)) (o' : Fin (dim c'₁)),
      Expr.value dim mat (Expr.comp (Expr.tensor (Expr.id [c'₀]) (Expr.tensor L (Expr.id [c'₁])))
          (castSource h₂ (Expr.tensor kA (Expr.tensor (Expr.id Y) (Expr.id [c'₁])))))
        ((appendEquiv dim Y [c'₁]).symm (a', (o, ())))
        (cast (congrArg (WordIdx dim) h) (i, (appendEquiv dim Y [c₁, c'₁]).symm (a, (y, (o', ()))))) =
      ∑ x : Fin (dim c), Expr.value dim mat kA () (i, (x, ())) *
        Expr.value dim mat L (x, a') ((appendEquiv dim Y [c₁]).symm (a, (y, ()))) * (if o = o' then 1 else 0) := by
    intro h h₂ y o'
    rw [cast_wordIdx_single_append dim c'₀ h]
    have e3 : ∀ (x : WordIdx dim ([] ++ (Y ++ [c'₁]))) (q : WordIdx dim ([c'₀] ++ (([c] ++ Y) ++ [c'₁]))),
        Expr.value dim mat (castSource h₂ (Expr.tensor kA (Expr.tensor (Expr.id Y) (Expr.id [c'₁])))) x q =
          Expr.value dim mat (Expr.tensor kA (Expr.tensor (Expr.id Y) (Expr.id [c'₁]))) x q := fun _ _ => rfl
    simp only [Expr.value, Matrix.mul_apply, e3]
    have hsplit2 : ∀ F : WordIdx dim ([c'₀] ++ (([c] ++ Y) ++ [c'₁])) → K, ∑ x, F x =
        ∑ q₁ : Fin (dim c'₀), ∑ q₂ : Fin (dim c), ∑ b : WordIdx dim Y, ∑ o'' : Fin (dim c'₁),
          F (q₁, (q₂, (appendEquiv dim Y [c'₁]).symm (b, (o'', ())))) := fun F => by
      refine (hcons c'₀ _ _).trans (Finset.sum_congr rfl fun q₁ _ => (hcons c _ _).trans
        (Finset.sum_congr rfl fun q₂ _ => ?_))
      exact ((appendEquiv dim Y [c'₁]).symm.sum_comp (fun r => F (q₁, (q₂, r)))).symm.trans
        ((Fintype.sum_prod_type' (fun b p => F (q₁, (q₂, (appendEquiv dim Y [c'₁]).symm (b, p))))).trans
        (Finset.sum_congr rfl fun b _ => hunit c'₁ _))
    rw [hsplit2]
    have hpc' : ∀ {α β γ : Type} (e : β ≃ γ) (x : α) (r : β), ((Equiv.refl α).prodCongr e) (x, r) = (x, e r) :=
      fun _ _ _ => rfl
    have hpu : ∀ {β : Type} (r : β), (Equiv.punitProd β).symm r = ((), r) := fun _ => rfl
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, appendEquiv, Equiv.trans_apply,
      Equiv.prodAssoc_symm_apply, Equiv.apply_symm_apply, Matrix.one_apply, hpc, hpc', hpu]
    have hcY : ∀ (x₁ : Fin (dim c)) (r : WordIdx dim (Y ++ [c'₁])), appendEquiv dim ([c] ++ Y) [c'₁] (x₁, r) =
        ((x₁, (appendEquiv dim Y [c'₁] r).1), (appendEquiv dim Y [c'₁] r).2) := fun _ _ => rfl
    have hpair := appendEquiv_append_pair dim Y c₁ c'₁ a y o' (List.append_cancel_left h)
    have hpu' : ∀ (r : WordIdx dim (Y ++ [c'₁])), (Equiv.punitProd (WordIdx dim (Y ++ [c'₁]))).symm r = ((), r) :=
      fun _ => rfl
    simp only [hcY, hpu', Equiv.apply_symm_apply]
    erw [hpair]
    simp only [Prod.mk.injEq, and_true, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, ite_and, mul_one,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc _ = ∑ y : Fin (dim c₁), ∑ o' : Fin (dim c'₁), (∑ x : Fin (dim c), Expr.value dim mat kA () (i, (x, ())) *
          Expr.value dim mat L (x, a') ((appendEquiv dim Y [c₁]).symm (a, (y, ()))) * (if o = o' then 1 else 0)) *
          Expr.value dim mat cA (y, (o', ())) () :=
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun o' _ => by rw [hG (by simp) (by simp) y o']
    _ = _ := by
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
        exact Finset.sum_comm

end WordValue

section WordCoisometry

variable {n : ℕ} {S : CouponSignature n} (dim : Fin n → ℕ) {K : Type} [Field K] (conj : K →+* K)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K)

/-- **The plain value of the dual colour passing a word at the genuine cup and cap** has the entries of the crossing
with its colour legs exchanged. -/
theorem value_crossDualXW_apply_genuine {Y : List (Fin n)} {c c₁ c'₀ c'₁ : Fin n} (cA : OExpr S [] [c₁, c'₁])
    (L : OExpr S ([] ++ (Y ++ [c₁])) ([c] ++ Y)) (kA : OExpr S [c'₀, c] [])
    (hcup : ∀ y o, Expr.value dim mat cA (y, (o, ())) () = if y.val = o.val then 1 else 0)
    (hcap : ∀ i x, Expr.value dim mat kA () (i, (x, ())) = if i.val = x.val then 1 else 0)
    (e₀ : dim c'₀ = dim c) (e₁ : dim c'₁ = dim c₁) (a' : WordIdx dim Y) (o : Fin (dim c'₁)) (i : Fin (dim c'₀))
    (a : WordIdx dim Y) :
    Expr.value dim mat (Section14Record.crossDualXW cA L kA) ((appendEquiv dim Y [c'₁]).symm (a', (o, ())))
        (i, (appendEquiv dim Y []).symm (a, ())) =
      Expr.value dim mat L (Fin.cast e₀ i, a') ((appendEquiv dim Y [c₁]).symm (a, (Fin.cast e₁ o, ()))) := by
  rw [value_crossDualXW_apply, Finset.sum_eq_single (Fin.cast e₀ i)]
  · rw [Finset.sum_eq_single (Fin.cast e₁ o)]
    · simp [hcup, hcap]
    · intro y _ hy
      have hv : y.val ≠ o.val := fun h => hy (Fin.ext (by simp [h]))
      simp [hcup, hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    have hv : i.val ≠ x.val := fun h => hx (Fin.ext (by simp [h]))
    simp [hcap, hv]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The plain value of the dual colour passing a word at the genuine cup and cap is a coisometry** when the crossing
of the colour with the word is one with its colour legs exchanged (Lemma 14.51: the crossings are unitary). -/
theorem value_crossDualXW_mul_conj {Y : List (Fin n)} {c c₁ c'₀ c'₁ : Fin n} (cA : OExpr S [] [c₁, c'₁])
    (L : OExpr S ([] ++ (Y ++ [c₁])) ([c] ++ Y)) (kA : OExpr S [c'₀, c] [])
    (hcup : ∀ y o, Expr.value dim mat cA (y, (o, ())) () = if y.val = o.val then 1 else 0)
    (hcap : ∀ i x, Expr.value dim mat kA () (i, (x, ())) = if i.val = x.val then 1 else 0)
    (e₀ : dim c'₀ = dim c) (e₁ : dim c'₁ = dim c₁) (hB : BentLawW dim conj (Expr.value dim mat L)) :
    Expr.value dim mat (Section14Record.crossDualXW cA L kA) *
      (Expr.value dim mat (Section14Record.crossDualXW cA L kA)).transpose.map conj = 1 := by
  ext p p₂
  obtain ⟨⟨a'₁, o₁, ⟨⟩⟩, rfl⟩ := (appendEquiv dim Y [c'₁]).symm.surjective p
  obtain ⟨⟨a'₂, o₂, ⟨⟩⟩, rfl⟩ := (appendEquiv dim Y [c'₁]).symm.surjective p₂
  rw [Matrix.mul_apply]
  have hsplit : ∀ F : WordIdx dim ([c'₀] ++ (Y ++ [])) → K, ∑ z, F z =
      ∑ i : Fin (dim c'₀), ∑ a : WordIdx dim Y, F (i, (appendEquiv dim Y []).symm (a, ())) := fun F =>
    (Fintype.sum_prod_type' (fun i t => F (i, t))).trans (Finset.sum_congr rfl fun i _ =>
      ((appendEquiv dim Y []).symm.sum_comp (fun t => F (i, t))).symm.trans
        ((Fintype.sum_prod_type' (fun a u => F (i, (appendEquiv dim Y []).symm (a, u)))).trans
          (Finset.sum_congr rfl fun a _ => by simp)))
  refine (hsplit _).trans ?_
  simp only [Matrix.map_apply, Matrix.transpose_apply,
    value_crossDualXW_apply_genuine dim mat cA L kA hcup hcap e₀ e₁]
  rw [show (∑ i : Fin (dim c'₀), ∑ a : WordIdx dim Y,
      Expr.value dim mat L (Fin.cast e₀ i, a'₁) ((appendEquiv dim Y [c₁]).symm (a, (Fin.cast e₁ o₁, ()))) *
        conj (Expr.value dim mat L (Fin.cast e₀ i, a'₂) ((appendEquiv dim Y [c₁]).symm (a, (Fin.cast e₁ o₂, ()))))) =
      ∑ m : Fin (dim c), ∑ a : WordIdx dim Y,
        Expr.value dim mat L (m, a'₁) ((appendEquiv dim Y [c₁]).symm (a, (Fin.cast e₁ o₁, ()))) *
          conj (Expr.value dim mat L (m, a'₂) ((appendEquiv dim Y [c₁]).symm (a, (Fin.cast e₁ o₂, ())))) from
    Fintype.sum_equiv (finCongr e₀) _ _ fun i => rfl]
  rw [hB, Matrix.one_apply]
  have h1 : (Fin.cast e₁ o₁ = Fin.cast e₁ o₂) ↔ o₁ = o₂ :=
    ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => h ▸ rfl⟩
  have h2 : ((appendEquiv dim Y [c'₁]).symm (a'₁, (o₁, ())) = (appendEquiv dim Y [c'₁]).symm (a'₂, (o₂, ()))) ↔
      (a'₁ = a'₂ ∧ o₁ = o₂) := by
    rw [Equiv.apply_eq_iff_eq]; simp
  by_cases ho : o₁ = o₂ <;> by_cases ha : a'₁ = a'₂ <;> simp [ho, ha, h1, h2]

end WordCoisometry

section WordRightInv

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A plain expression whose plain value has a right inverse has a right inverse at every consistent label.** -/
theorem rightInvProp_of_plainPass {u v : List (Fin R.letters)} (e : Expr R.signature u v) (hp : Expr.PlainPass R e)
    (W : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim v) L.K)
    (hW : Expr.value R.letterDim R.signatureMat e * W = 1) : RightInvProp R laws _ _ e := fun ℓ hc =>
  ⟨(1 : Matrix R.Reg R.Reg L.K) ⊗ₖ W, by
    rw [unitOf_eq_one_kron_value laws e hp ℓ hc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hW,
      Matrix.one_kronecker_one]⟩

/-- A cast of the source keeps a plain expression. -/
theorem plainPass_castSource {u u' v : List (Fin R.letters)} (h : u = u') (e : Expr R.signature u v)
    (hp : Expr.PlainPass R e) : Expr.PlainPass R (castSource h e) := by
  subst h; exact hp

/-- **The dual colour passing a word is plain** when its cup, its crossing and its cap are. -/
theorem plainPass_crossDualXW {Y : List (Fin R.letters)} {c c₁ c'₀ c'₁ : Fin R.letters}
    (cA : OExpr R.signature [] [c₁, c'₁]) (Lx : OExpr R.signature ([] ++ (Y ++ [c₁])) ([c] ++ Y))
    (kA : OExpr R.signature [c'₀, c] []) (hcA : Expr.PlainPass R cA) (hL : Expr.PlainPass R Lx)
    (hkA : Expr.PlainPass R kA) : Expr.PlainPass R (Section14Record.crossDualXW cA Lx kA) :=
  ⟨⟨trivial, trivial, hcA⟩, plainPass_castSource _ _ ⟨⟨trivial, hL, trivial⟩,
    plainPass_castSource _ _ ⟨hkA, trivial, trivial⟩⟩⟩

/-- **The dual colour passing a word has a right inverse** (Lemma 14.51: the crossings are unitary): at the genuine cup
and cap, when its pieces are plain and the crossing of the colour with the word is a coisometry with its colour legs
exchanged. -/
theorem rightInvProp_crossDualXW (conj : L.K →+* L.K) {Y : List (Fin R.letters)} {c c₁ c'₀ c'₁ : Fin R.letters}
    (cA : OExpr R.signature [] [c₁, c'₁]) (Lx : OExpr R.signature ([] ++ (Y ++ [c₁])) ([c] ++ Y))
    (kA : OExpr R.signature [c'₀, c] []) (hcA : Expr.PlainPass R cA) (hL : Expr.PlainPass R Lx)
    (hkA : Expr.PlainPass R kA)
    (hcup : ∀ y o, Expr.value R.letterDim R.signatureMat cA (y, (o, ())) () = if y.val = o.val then 1 else 0)
    (hcap : ∀ i x, Expr.value R.letterDim R.signatureMat kA () (i, (x, ())) = if i.val = x.val then 1 else 0)
    (e₀ : R.letterDim c'₀ = R.letterDim c) (e₁ : R.letterDim c'₁ = R.letterDim c₁)
    (hB : BentLawW R.letterDim conj (Expr.value R.letterDim R.signatureMat Lx)) :
    RightInvProp R laws _ _ (Section14Record.crossDualXW cA Lx kA) :=
  rightInvProp_of_plainPass laws _ (plainPass_crossDualXW cA Lx kA hcA hL hkA) _
    (value_crossDualXW_mul_conj R.letterDim conj R.signatureMat cA Lx kA hcup hcap e₀ e₁ hB)

end WordRightInv

section ChainStep

variable {n : ℕ} {S : CouponSignature n} (dim : Fin n → ℕ) {K : Type} [Field K] (conj : K →+* K)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K)

/-- **One step of the crossing of a colour with a word**: the crossing `M'` of the colour with `Y` beside the identity
of `y`, then the crossing `C` of the colour with `y` beside the identity of `Y`. -/
abbrev crossChainStep {c c₂ c₁ y : Fin n} {Y : List (Fin n)} (C : OExpr S ([] ++ ([y] ++ [c₂])) ([c] ++ [y]))
    (M' : OExpr S ([] ++ (Y ++ [c₁])) ([c₂] ++ Y)) : OExpr S ([] ++ ((y :: Y) ++ [c₁])) ([c] ++ (y :: Y)) :=
  SymPlGH.Evaluation.Odd.Record.Expr.comp (show OExpr S ([] ++ ((y :: Y) ++ [c₁])) ([y] ++ ([c₂] ++ Y)) from
      SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [y]) (v := [y]) (u' := [] ++ (Y ++ [c₁])) (v' := [c₂] ++ Y)
        (SymPlGH.Evaluation.Odd.Record.Expr.id [y]) M')
    (show OExpr S ([y] ++ ([c₂] ++ Y)) ([c] ++ (y :: Y)) from
      SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [] ++ ([y] ++ [c₂])) (v := [c] ++ [y]) (u' := Y) (v' := Y) C
        (SymPlGH.Evaluation.Odd.Record.Expr.id Y))

/-- **The bent law passes along a step of the crossing of a colour with a word** (Lemma 14.51): when the crossing of
the colour with `y` and that with `Y` are coisometries with their colour legs exchanged, so is their step. -/
theorem bentLawW_crossChainStep {c c₂ c₁ y : Fin n} {Y : List (Fin n)}
    (C : OExpr S ([] ++ ([y] ++ [c₂])) ([c] ++ [y])) (M' : OExpr S ([] ++ (Y ++ [c₁])) ([c₂] ++ Y))
    (hC : BentLawW dim conj (Expr.value dim mat C)) (hM' : BentLawW dim conj (Expr.value dim mat M')) :
    BentLawW dim conj (Expr.value dim mat (crossChainStep C M')) := by
  refine bentLawW_cons dim conj (Expr.value dim mat C) (Expr.value dim mat M') _ ?_ hC hM'
  intro m a'₁ a'r a₁ r
  have hcons : ∀ (b : Fin n) (w : List (Fin n)) (F : WordIdx dim (b :: w) → K),
      ∑ j, F j = ∑ j₁ : Fin (dim b), ∑ rr : WordIdx dim w, F (j₁, rr) :=
    fun b w F => Fintype.sum_prod_type' (fun j₁ rr => F (j₁, rr))
  simp only [crossChainStep, Expr.value, Matrix.mul_apply]
  refine (hcons y _ _).trans ?_
  rw [Finset.sum_eq_single a₁]
  · refine (hcons c₂ _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
    refine (Fintype.sum_eq_single a'r fun b hb => ?_).trans ?_
    · simp [appendEquiv, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hb]
    · simp [appendEquiv, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, mul_comm]
  · intro b _ hb
    refine Finset.sum_eq_zero fun rr _ => ?_
    simp [appendEquiv, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The bent law of the crossing of a colour with one letter**, from its entries. -/
theorem bentLawW_one {c c₁ y : Fin n}
    (M : Matrix (WordIdx dim ([c] ++ [y])) (WordIdx dim ([] ++ ([y] ++ [c₁]))) K)
    (hB : ∀ (o o₂ : Fin (dim c₁)) (a' a₂ : Fin (dim y)),
      ∑ m : Fin (dim c), ∑ a : Fin (dim y), M (m, (a', ())) (a, (o, ())) * conj (M (m, (a₂, ())) (a, (o₂, ()))) =
        if o = o₂ ∧ a' = a₂ then 1 else 0) : BentLawW dim conj M := by
  intro o o₂ ⟨a', ⟨⟩⟩ ⟨a₂, ⟨⟩⟩
  have hs : ∀ F : WordIdx dim [y] → K, ∑ a : WordIdx dim [y], F a = ∑ a₁ : Fin (dim y), F (a₁, ()) :=
    fun F => (Fintype.sum_prod_type' (fun a₁ (u : Unit) => F (a₁, u))).trans (by simp)
  refine (Finset.sum_congr rfl fun m _ => hs _).trans ?_
  rw [show (if o = o₂ ∧ ((a', ()) : WordIdx dim [y]) = (a₂, ()) then (1 : K) else 0) =
    if o = o₂ ∧ a' = a₂ then 1 else 0 by simp]
  exact hB o o₂ a' a₂

end ChainStep

section CouponPlain

/-- The value of a coupon retyped along its words is its matrix. -/
theorem value_castCoupon_heq {n : ℕ} {S : CouponSignature n} (dim : Fin n → ℕ) {K : Type} [CommRing K]
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K) (k : Fin S.coupons)
    {u v : List (Fin n)} (h₁ : S.output k = v) (h₂ : S.input k = u) :
    HEq (Expr.value dim mat (castTarget h₁ (castSource h₂ (Expr.coupon (S := S) k)))) (mat k) := by
  subst h₁ h₂; rfl

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A coupon retyped along its words is plain** when its matrix passes the reference. -/
theorem plainPass_castCoupon (k : Fin R.signature.coupons) {u v : List (Fin R.letters)}
    (hin : R.signature.input k = u) (hout : R.signature.output k = v)
    (B : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K) (hB : HEq B (R.signatureMat k))
    (hpass : PassesReference u v B) :
    Expr.PlainPass R (castTarget hout (castSource hin (Expr.coupon (S := R.signature) k))) := by
  subst hin hout
  obtain rfl := eq_of_heq hB
  exact hpass

end CouponPlain

section BentShape

variable {n : ℕ} {S : CouponSignature n} (dim : Fin n → ℕ) {K : Type} [Field K] (conj : K →+* K)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K)

/-- **The bent law on any words**: at every reading of the two words of the expression as `[] ++ (Y ++ [c₁])` and
`[c] ++ Y`, the plain value is a coisometry with its colour legs exchanged. -/
def BentShape {u v : List (Fin n)} (e : OExpr S u v) : Prop :=
  ∀ (c c₁ : Fin n) (Y : List (Fin n)) (hu : u = [] ++ (Y ++ [c₁])) (hv : v = [c] ++ Y),
    BentLawW dim conj (Expr.value dim mat (castTarget hv (castSource hu e)))

/-- On its own words the bent law on any words is the bent law. -/
theorem bentShape_iff {c c₁ : Fin n} {Y : List (Fin n)} (e : OExpr S ([] ++ (Y ++ [c₁])) ([c] ++ Y)) :
    BentShape dim conj mat e ↔ BentLawW dim conj (Expr.value dim mat e) := by
  refine ⟨fun h => h c c₁ Y rfl rfl, fun h c' c₁' Y' hu hv => ?_⟩
  have hu' : Y ++ [c₁] = Y' ++ [c₁'] := hu
  obtain ⟨rfl, hc₁⟩ := List.append_inj' hu' rfl
  obtain rfl : c₁ = c₁' := by simpa using hc₁
  have hv' : c = c' := by simpa using congrArg List.head? hv
  subst hv'
  exact h

/-- On two-letter words the bent law on any words is the bent law. -/
theorem bentShape_pair {a b d : Fin n} (e : OExpr S [a, b] [d, a]) :
    BentShape dim conj mat e ↔
      BentLawW dim conj (Expr.value dim mat (show OExpr S ([] ++ ([a] ++ [b])) ([d] ++ [a]) from e)) :=
  bentShape_iff dim conj mat (c := d) (c₁ := b) (Y := [a]) e

/-- The bent law on any words passes along an equality of expressions with their words. -/
theorem bentShape_of_sigma {u v u' v' : List (Fin n)} {e : OExpr S u v} {e' : OExpr S u' v'}
    (he : (⟨u, v, e⟩ : Σ u v, OExpr S u v) = ⟨u', v', e'⟩) (h : BentShape dim conj mat e) :
    BentShape dim conj mat e' := by
  cases he; exact h

end BentShape

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record


open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section TypedWord

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {T : LiftedLetters R n H} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat)

/-- The dual colour passing a word is untwisted when its pieces are. -/
theorem untwisted_crossDualXW {Y : List (Fin n)} {c c₁ c'₀ c'₁ : Fin n} {cA : OExpr S [] [c₁, c'₁]}
    {Lx : OExpr S ([] ++ (Y ++ [c₁])) ([c] ++ Y)} {kA : OExpr S [c'₀, c] []} (hcA : Expr.Untwisted T.σ cA)
    (hL : Expr.Untwisted T.σ Lx) (hkA : Expr.Untwisted T.σ kA) : Expr.Untwisted T.σ (crossDualXW cA Lx kA) := by
  exact ⟨⟨trivial, trivial, hcA⟩, (untwisted_castSource _ _).mpr ⟨⟨trivial, hL, trivial⟩,
    (untwisted_castSource _ _).mpr ⟨hkA, trivial, trivial⟩⟩⟩

set_option linter.unusedSimpArgs false in
/-- **The typed dual colour passing a word** (Lemma 14.51): at the right lift `κ`, the colour letters having the
trivial permutation, the typed image of `crossDualXW cA Lx kA` is `crossDualXW` of the typed pieces, the word typed
from `κ`, the input colours at the lift `μ` before the word, the output colours at `κ`. -/
theorem exists_sigma_typedImage_crossDualXW {Y : List (Fin n)} {c c₁ c'₀ c'₁ : Fin n} (cA : OExpr S [] [c₁, c'₁])
    (Lx : OExpr S ([] ++ (Y ++ [c₁])) ([c] ++ Y)) (kA : OExpr S [c'₀, c] []) (κ : H) (hc : T.σ c = 1)
    (hc₁ : T.σ c₁ = 1) (hc'₀ : T.σ c'₀ = 1) (hc'₁ : T.σ c'₁ = 1) (hcA : Expr.Untwisted T.σ cA)
    (hL : Expr.Untwisted T.σ Lx) (hkA : Expr.Untwisted T.σ kA) :
    ∃ (cAS : OExpr R.signature [] [T.lo κ c₁, T.lo κ c'₁])
      (LS : OExpr R.signature ([] ++ (T.word Y (leftLift T.σ Y κ) ++ [T.lo κ c₁]))
        ([T.lo (leftLift T.σ Y κ) c] ++ T.word Y (leftLift T.σ Y κ)))
      (kAS : OExpr R.signature [T.lo (leftLift T.σ Y κ) c'₀, T.lo (leftLift T.σ Y κ) c] []),
      (⟨_, _, cAS⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, LiftedLetters.typedImage I κ cA hcA⟩ ∧
        (⟨_, _, LS⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, LiftedLetters.typedImage I κ Lx hL⟩ ∧
        (⟨_, _, kAS⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I (leftLift T.σ Y κ) kA hkA⟩ ∧
        (⟨_, _, LiftedLetters.typedImage I κ (crossDualXW cA Lx kA) (untwisted_crossDualXW hcA hL hkA)⟩ :
          Σ u v, OExpr R.signature u v) = ⟨_, _, crossDualXW cAS LS kAS⟩ := by
  have l1 : ∀ (b : Fin n), T.σ b = 1 → ∀ ρ : H, leftLift T.σ [b] ρ = ρ := fun b hb ρ => by simp [leftLift, hb]
  have l2 : ∀ (b : Fin n), T.σ b = 1 → ∀ ρ : H, leftLift T.σ (Y ++ [b]) ρ = leftLift T.σ Y ρ := fun b hb ρ => by
    rw [leftLift_append, l1 b hb]
  have wcA : T.word [c₁, c'₁] (leftLift T.σ [c₁, c'₁] κ) = [T.lo κ c₁, T.lo κ c'₁] := by
    simp [LiftedLetters.word, leftLift, hc₁, hc'₁]
  have wLi : T.word ([] ++ (Y ++ [c₁])) (leftLift T.σ ([] ++ (Y ++ [c₁])) κ) =
      [] ++ (T.word Y (leftLift T.σ Y κ) ++ [T.lo κ c₁]) := by
    rw [List.nil_append, List.nil_append, T.word_append, l2 c₁ hc₁, wordPerm_mul_leftLift]
    simp [LiftedLetters.word]
  have wLo : T.word ([c] ++ Y) (leftLift T.σ ([c] ++ Y) κ) =
      [T.lo (leftLift T.σ Y κ) c] ++ T.word Y (leftLift T.σ Y κ) := by
    rw [leftLift_append, l1 c hc]
    simp [LiftedLetters.word, hc]
  have wk : T.word [c'₀, c] (leftLift T.σ [c'₀, c] (leftLift T.σ Y κ)) =
      [T.lo (leftLift T.σ Y κ) c'₀, T.lo (leftLift T.σ Y κ) c] := by
    simp [LiftedLetters.word, leftLift, hc, hc'₀]
  refine ⟨castTarget wcA (LiftedLetters.typedImage I κ cA hcA),
    castSource wLi (castTarget wLo (LiftedLetters.typedImage I κ Lx hL)),
    castSource wk (LiftedLetters.typedImage I (leftLift T.σ Y κ) kA hkA), Record.Direct.sigma_castTarget _ _,
    (Record.Direct.sigma_castSource _ _).trans (Record.Direct.sigma_castTarget _ _),
    Record.Direct.sigma_castSource _ _, ?_⟩
  unfold crossDualXW
  refine sigma_comp ((sigma_typedImage_tensor I κ (Expr.id [c'₀]) (Expr.tensor (Expr.id Y) cA)
    ⟨trivial, trivial, hcA⟩).trans (sigma_tensor (sigma_id (by simp [LiftedLetters.word, leftLift, wordPerm_append,
      hc, hc₁, hc'₀, hc'₁]))
      ((sigma_typedImage_tensor I κ (Expr.id Y) cA ⟨trivial, hcA⟩).trans
        (sigma_tensor (sigma_id (by simp [LiftedLetters.word, leftLift, wordPerm_append,
      hc, hc₁, hc'₀, hc'₁])) (Record.Direct.sigma_castTarget wcA _).symm)))) ?_
  refine (sigma_typedImage_castSource' I κ _ _ _ ?_).trans ?_
  · exact ⟨⟨trivial, hL, trivial⟩, (untwisted_castSource _ _).mpr ⟨hkA, trivial, trivial⟩⟩
  refine Eq.trans ?_ (Record.Direct.sigma_castSource _ _).symm
  refine sigma_comp ((sigma_typedImage_tensor I κ (Expr.id [c'₀]) (Expr.tensor Lx (Expr.id [c'₁]))
    ⟨trivial, hL, trivial⟩).trans (sigma_tensor (sigma_id (by simp [LiftedLetters.word, leftLift, wordPerm_append,
      hc, hc₁, hc'₀, hc'₁]))
      ((sigma_typedImage_tensor I κ Lx (Expr.id [c'₁]) ⟨hL, trivial⟩).trans (sigma_tensor
        ((sigma_typedImage_lift_congr I (l1 c'₁ hc'₁ κ) Lx hL).trans
          ((Record.Direct.sigma_castSource wLi _).trans (Record.Direct.sigma_castTarget wLo _)).symm)
        (sigma_id (by simp [LiftedLetters.word, leftLift, wordPerm_append,
      hc, hc₁, hc'₀, hc'₁])))))) ?_
  refine (sigma_typedImage_castSource' I κ _ _ _ ?_).trans ?_
  · exact ⟨hkA, trivial, trivial⟩
  refine Eq.trans ?_ (Record.Direct.sigma_castSource _ _).symm
  exact (sigma_typedImage_tensor I κ kA (Expr.tensor (Expr.id Y) (Expr.id [c'₁])) ⟨hkA, trivial, trivial⟩).trans
    (sigma_tensor ((sigma_typedImage_lift_congr I (l2 c'₁ hc'₁ κ) kA hkA).trans
      (Record.Direct.sigma_castSource wk _).symm)
      ((sigma_typedImage_tensor I κ (Expr.id Y) (Expr.id [c'₁]) ⟨trivial, trivial⟩).trans
        (sigma_tensor (sigma_id (by simp [LiftedLetters.word, leftLift, wordPerm_append,
      hc, hc₁, hc'₀, hc'₁])) (sigma_id (by simp [LiftedLetters.word, leftLift, wordPerm_append,
      hc, hc₁, hc'₀, hc'₁])))))

end TypedWord


section PlusWord

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open scoped Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The range section of the field of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The plain bent law on any words at the typed datum. -/
local notation "𝐁" => StepsDiscs.BentShape (plusTDatum X R ex).letterDim 𝐜 (plusTDatum X R ex).signatureMat
/-- Plain expressions of the typed datum. -/
local notation "𝐏" => StepsDiscs.Expr.PlainPass (plusTDatum X R ex)

/-- A plain expression stays plain along an equality of expressions with their words. -/
theorem plainPass_of_sigma {u v u' v' : List (Fin (plusTDatum X R ex).letters)}
    {E : OExpr (plusTDatum X R ex).signature u v} {E' : OExpr (plusTDatum X R ex).signature u' v'}
    (h : (⟨u, v, E⟩ : Σ u v, OExpr (plusTDatum X R ex).signature u v) = ⟨u', v', E'⟩) (hp : 𝐏 E) : 𝐏 E' := by
  cases h; exact hp

end PlusWord

end SymPlGH.Paper.Section14Record
