module

public import SymPlGH.Paper.Section13StepsFamilyNumbering
public import SymPlGH.Evaluation.Frames.SlotResolutionPositive

/-!
# The algebra of numberings of a family is commutative iff every passage is the exchange
# (Lemma 13.18, read for a family: Lemma 13.28(a))

Let `L_1, …, L_m` be label wires with passages as in Lemma 13.17, with as many numbers as labels in
each wire. The product of the algebra of numberings `N` of the family is commutative if and only if
every passage `P_{ii'}` (`F.cross s t`) is the exchange of the basis vectors (`IsExchange`)
(`famAlg_comm_iff`).

The proof of "only if" is that of Lemma 13.18 for every pair of wires, with the commutator read in
`N` rather than through its norm. For numbers `j` of `L_s` and `j'` of `L_t` (`j ≠ j'` if `s = t`) put
`f_{ab} = γ^{(s)}_j(e_a) γ^{(t)}_{j'}(e_b)`. By Lemma 13.18(c),
`f_{ab} = ∑ P_{st}[(b', a'), (a, b)] γ^{(t)}_{j'}(e_{b'}) γ^{(s)}_j(e_{a'})`. If `N` is commutative, the
`f_{ab}` are orthogonal idempotents, and multiplying by `f_{a''b''}` gives
`P_{st}[(b'', a''), (a, b)] f_{a''b''} = [(a'', b'') = (a, b)] f_{ab}` (`entry_smul_f`). Every pair of
labels is taken at `(j, j')` by some numbering: here, `f_{ab} ≠ 0` (`f_ne_zero_of_ne`,
`f_ne_zero_self`), because the renumberings are automorphisms of `N` that move the numbers, so that a
vanishing `f_{ab}` would make `γ^{(s)}_j(e_a)` vanish for every `j`, and these sum to `1 ≠ 0`. Hence
the entries of `P_{st}` are those of the exchange (`isExchange_of_ne`); for `s = t` the entries in the
rows of the pairs `(c, c)` follow from `P_{ss}^* = P_{ss}` and the unit flip (`isExchange_self`).

For "if": with exchanges as passages the frame product is the product of functions on the tuples
(`frameMul_of_exchange`), which is commutative.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.StepsWedderburnExchange

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Paper.StepsNumberedAlgebra
open SymPlGH.Paper.StepsFamilyNumbering SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **A passage is the exchange of the basis vectors**: `P (e_u ⊗ e_v) = e_v ⊗ e_u`. -/
def IsExchange {U V : Type} [DecidableEq U] [DecidableEq V] (P : Matrix (V × U) (U × V) ℂ) : Prop :=
  ∀ v u u' v', P (v, u) (u', v') = if u = u' ∧ v = v' then 1 else 0

/-! ### Products in an algebra of numberings -/

section Products

variable {K : Type} [Fintype K] [DecidableEq K] (A : NumAlg K)

theorem lmulVec (x v : K → ℂ) : leftMulM A.m x *ᵥ v = A.mul x v := by
  funext k
  simp only [Matrix.mulVec, dotProduct, leftMulM, Matrix.of_apply, NumAlg.mul, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem rmulVec (x v : K → ℂ) : rightMulM A.m x *ᵥ v = A.mul v x := by
  funext k
  simp only [Matrix.mulVec, dotProduct, rightMulM, Matrix.of_apply, NumAlg.mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem mul_assoc' (x y z : K → ℂ) : A.mul (A.mul x y) z = A.mul x (A.mul y z) := by
  have h : leftMulM A.m (A.mul x y) = leftMulM A.m x * leftMulM A.m y :=
    (StepsNumbering.leftMulM_mul_of_assoc A.m A.assoc x y).symm
  rw [← lmulVec, h, ← Matrix.mulVec_mulVec, lmulVec, lmulVec]

theorem numMul_sum_right {ι : Type} [Fintype ι] (x : K → ℂ) (f : ι → K → ℂ) :
    A.mul x (∑ i, f i) = ∑ i, A.mul x (f i) := by
  simp only [← lmulVec, Matrix.mulVec_sum]

theorem mul_sum_smul_left {ι : Type} [Fintype ι] (c : ι → ℂ) (f : ι → K → ℂ) (y : K → ℂ) :
    A.mul (∑ i, c i • f i) y = ∑ i, c i • A.mul (f i) y := by
  simp only [← rmulVec, Matrix.mulVec_sum, Matrix.mulVec_smul]

theorem mul_zero_right (x : K → ℂ) : A.mul x 0 = 0 := by
  rw [← lmulVec, Matrix.mulVec_zero]

theorem inNum_mul (x y : K → ℂ) : A.InNum (A.mul x y) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, NumAlg.mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← A.out_apply k (a, b), Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem mul_unit_right {x : K → ℂ} (hx : A.InNum x) : A.mul x A.u = x := by
  rw [← rmulVec, A.rmul_unit]; exact hx

end Products

/-! ### The entries of a passage from a commutative algebra of numberings -/

section Abstract

variable {K : Type} [Fintype K] [DecidableEq K] {A : NumAlg K}
  {ι : Type} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (W : NumWires A ι X J)

/-- `f_{ab} = γ^{(s)}_j(e_a) γ^{(t)}_{j'}(e_b)`. -/
def fpair (s t : ι) (j : J s) (j' : J t) (a : X s) (b : X t) : K → ℂ :=
  A.mul (W.γ s j a) (W.γ t j' b)

theorem mulGam_apply (s t : ι) (j : J s) (j' : J t) (k : K) (a : X s) (b : X t) :
    (A.m * (W.Gam s j ⊗ₖ W.Gam t j')) k (a, b) = fpair W s t j j' a b k := by
  simp only [fpair, NumAlg.mul, Matrix.mul_apply, kroneckerMap_apply, NumWires.Gam, Matrix.of_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The exchange relation of Lemma 13.18(c) for the products `f_{ab}`. -/
theorem fpair_exchange (s t : ι) (j : J s) (j' : J t) (P : Matrix (X t × X s) (X s × X t) ℂ)
    (h : A.m * (W.Gam s j ⊗ₖ W.Gam t j') = A.m * (W.Gam t j' ⊗ₖ W.Gam s j) * P) (a : X s) (b : X t) :
    fpair W s t j j' a b = ∑ q : X t × X s, P q (a, b) • fpair W t s j' j q.1 q.2 := by
  funext k
  have e := congrFun (congrFun h k) (a, b)
  rw [mulGam_apply, Matrix.mul_apply] at e
  rw [e, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mulGam_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

variable (comm : ∀ x y : K → ℂ, A.InNum x → A.InNum y → A.mul x y = A.mul y x)

include comm in
/-- In a commutative algebra of numberings the `f_{ab}` are orthogonal idempotents. -/
theorem fpair_mul (s t : ι) (j : J s) (j' : J t) (a a' : X s) (b b' : X t) :
    A.mul (fpair W s t j j' a b) (fpair W s t j j' a' b') =
      if a = a' ∧ b = b' then fpair W s t j j' a b else 0 := by
  simp only [fpair]
  set x := W.γ s j a; set y := W.γ t j' b; set x' := W.γ s j a'; set y' := W.γ t j' b'
  have e : A.mul (A.mul x y) (A.mul x' y') = A.mul (A.mul x x') (A.mul y y') := by
    rw [mul_assoc', ← mul_assoc' A y, comm y x' (W.inN _ _ _) (W.inN _ _ _), mul_assoc', ← mul_assoc']
  rw [e, W.mul_same, W.mul_same]
  by_cases ha : a = a'
  · by_cases hb : b = b'
    · subst ha hb
      rw [if_pos rfl, if_pos rfl, if_pos ⟨rfl, rfl⟩]
    · simp [hb, mul_zero_right]
  · simp only [ha, if_false, false_and]
    funext k; simp [NumAlg.mul]

include comm in
/-- **The entries of the passage against the `f_{ab}`**: in a commutative algebra of numberings,
`P_{st}[(b'', a''), (a, b)] f_{a''b''} = [(a'', b'') = (a, b)] f_{ab}`. -/
theorem entry_smul_f (s t : ι) (j : J s) (j' : J t) (P : Matrix (X t × X s) (X s × X t) ℂ)
    (h : A.m * (W.Gam s j ⊗ₖ W.Gam t j') = A.m * (W.Gam t j' ⊗ₖ W.Gam s j) * P)
    (a a'' : X s) (b b'' : X t) :
    P (b'', a'') (a, b) • fpair W s t j j' a'' b'' =
      if a = a'' ∧ b = b'' then fpair W s t j j' a b else 0 := by
  have swap : ∀ (a' : X s) (b' : X t), fpair W t s j' j b' a' = fpair W s t j j' a' b' := fun a' b' =>
    comm _ _ (W.inN _ _ _) (W.inN _ _ _)
  have hf := fpair_exchange W s t j j' P h a b
  have m : A.mul (fpair W s t j j' a b) (fpair W s t j j' a'' b'') =
      A.mul (∑ q : X t × X s, P q (a, b) • fpair W t s j' j q.1 q.2) (fpair W s t j j' a'' b'') := by
    rw [← hf]
  rw [fpair_mul W comm, mul_sum_smul_left] at m
  rw [m, Fintype.sum_prod_type, Finset.sum_eq_single b'', Finset.sum_eq_single a'']
  · rw [swap, fpair_mul W comm]; simp
  · intro a' _ ha'; rw [swap, fpair_mul W comm]; simp [ha']
  · simp
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun a' _ => ?_
    rw [swap, fpair_mul W comm]; simp [hb']
  · simp

include comm in
/-- **Two different wires** (Lemma 13.18 for a pair of wires): if every `f_{ab}` is nonzero, the
passage is the exchange. -/
theorem isExchange_of_ne (s t : ι) (j : J s) (j' : J t) (P : Matrix (X t × X s) (X s × X t) ℂ)
    (h : A.m * (W.Gam s j ⊗ₖ W.Gam t j') = A.m * (W.Gam t j' ⊗ₖ W.Gam s j) * P)
    (nz : ∀ a b, fpair W s t j j' a b ≠ 0) : IsExchange P := by
  intro b'' a'' a b
  have e := entry_smul_f W comm s t j j' P h a a'' b b''
  by_cases hab : a'' = a ∧ b'' = b
  · obtain ⟨rfl, rfl⟩ := hab
    simp only [and_self, ite_true] at e ⊢
    have : (P (b'', a'') (a'', b'') - 1) • fpair W s t j j' a'' b'' = 0 := by rw [sub_smul, e, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right (nz _ _))
  · have hab' : ¬ (a = a'' ∧ b = b'') := fun h' => hab ⟨h'.1.symm, h'.2.symm⟩
    simp only [hab', ite_false] at e
    simp only [hab, ite_false]
    exact (smul_eq_zero.mp e).resolve_right (nz _ _)

include comm in
/-- **Two numbers of one wire** (Lemma 13.18): if `f_{ab} ≠ 0` for `a ≠ b`, the self-passage, which
is self-adjoint and whose blocks fix or kill the constant vector, is the exchange. -/
theorem isExchange_self (s : ι) (j j' : J s) (P : Matrix (X s × X s) (X s × X s) ℂ)
    (h : A.m * (W.Gam s j ⊗ₖ W.Gam s j') = A.m * (W.Gam s j' ⊗ₖ W.Gam s j) * P)
    (nz : ∀ a b, a ≠ b → fpair W s s j j' a b ≠ 0) (herm : Pᴴ = P)
    (flip : ∀ a b : X s, passageBlock P a b *ᵥ (fun _ : X s => (1 : ℂ)) =
      if a = b then (fun _ => (1 : ℂ)) else (0 : X s → ℂ)) : IsExchange P := by
  -- rows of pairs of different labels
  have off : ∀ a'' b'' a b, a'' ≠ b'' → P (b'', a'') (a, b) = if a'' = a ∧ b'' = b then 1 else 0 := by
    intro a'' b'' a b hne
    have e := entry_smul_f W comm s s j j' P h a a'' b b''
    by_cases hab : a'' = a ∧ b'' = b
    · obtain ⟨rfl, rfl⟩ := hab
      simp only [and_self, ite_true] at e ⊢
      have : (P (b'', a'') (a'', b'') - 1) • fpair W s s j j' a'' b'' = 0 := by
        rw [sub_smul, e, one_smul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right (nz _ _ hne))
    · have hab' : ¬ (a = a'' ∧ b = b'') := fun h' => hab ⟨h'.1.symm, h'.2.symm⟩
      simp only [hab', ite_false] at e
      simp only [hab, ite_false]
      exact (smul_eq_zero.mp e).resolve_right (nz _ _ hne)
  -- the rows of the pairs `(c, c)` vanish off the diagonal pairs
  have diagOff : ∀ c a b, a ≠ b → P (c, c) (a, b) = 0 := by
    intro c a b hab
    have e : P (c, c) (a, b) = star (P (a, b) (c, c)) := by
      conv_lhs => rw [← herm]
      rfl
    rw [e, off b a c c (Ne.symm hab)]
    have : ¬ (b = c ∧ a = c) := fun h' => hab (h'.2.trans h'.1.symm)
    simp [this]
  -- and on the diagonal pairs they are read from the unit flip
  have diag : ∀ c d, P (c, c) (d, d) = if c = d then 1 else 0 := by
    intro c d
    have e := congrFun (flip c d) c
    simp only [Matrix.mulVec, dotProduct, passageBlock, mul_one] at e
    rw [Finset.sum_eq_single d (fun z _ hz => diagOff c d z (Ne.symm hz)) (by simp)] at e
    rw [e]
    by_cases hcd : c = d <;> simp [hcd]
  intro v u u' v'
  by_cases huv : u = v
  · subst huv
    by_cases hu' : u' = v'
    · subst hu'
      rw [diag]
      by_cases h' : u = u' <;> simp [h']
    · rw [diagOff u u' v' hu']
      have : ¬ (u = u' ∧ u = v') := fun h' => hu' (h'.1.symm.trans h'.2)
      simp [this]
  · exact off u v u' v' huv

variable (ren : ∀ g : ∀ t, Equiv.Perm (J t), ∃ φ : Matrix K K ℂ,
    (∀ x y, φ *ᵥ A.mul x y = A.mul (φ *ᵥ x) (φ *ᵥ y)) ∧ ∀ t j x, φ *ᵥ W.γ t j x = W.γ t (g t j) x)

variable [DecidableEq ι]

include ren in
theorem fpair_zero_move (g : ∀ t, Equiv.Perm (J t)) {s t : ι} {j : J s} {j' : J t} {a : X s} {b : X t}
    (h0 : fpair W s t j j' a b = 0) : fpair W s t (g s j) (g t j') a b = 0 := by
  obtain ⟨φ, hmul, hγ⟩ := ren g
  have := hmul (W.γ s j a) (W.γ t j' b)
  rw [hγ, hγ] at this
  simp only [fpair] at h0 ⊢
  rw [← this, h0, Matrix.mulVec_zero]

include ren in
theorem γ_zero_move (g : ∀ t, Equiv.Perm (J t)) {s : ι} {j : J s} {a : X s} (h0 : W.γ s j a = 0) :
    W.γ s (g s j) a = 0 := by
  obtain ⟨φ, -, hγ⟩ := ren g
  rw [← hγ, h0, Matrix.mulVec_zero]

/-- The renumbering of the wire `s` by the transposition of two of its numbers. -/
def swapAt (s : ι) (j₁ j₂ : J s) : ∀ t, Equiv.Perm (J t) :=
  Function.update (fun t => (1 : Equiv.Perm (J t))) s (Equiv.swap j₁ j₂)

theorem swapAt_self (s : ι) (j₁ j₂ : J s) : swapAt s j₁ j₂ s = Equiv.swap j₁ j₂ := by
  simp [swapAt]

theorem swapAt_ne {s t : ι} (h : t ≠ s) (j₁ j₂ : J s) (j : J t) : swapAt s j₁ j₂ t j = j := by
  simp [swapAt, Function.update_of_ne h]

include ren in
/-- If `γ^{(s)}_j(e_a) = 0` for one number, then `1 = ∑_j γ^{(s)}_j(e_a) = 0`. -/
theorem unit_zero_of_γ_zero {s : ι} {j : J s} {a : X s} (h0 : W.γ s j a = 0) : A.u = 0 := by
  rw [← W.sum_j s a]
  refine Finset.sum_eq_zero fun j₂ _ => ?_
  have := γ_zero_move W ren (swapAt s j j₂) h0
  rwa [swapAt_self, Equiv.swap_apply_left] at this

include ren in
/-- **Every pair of labels of two different wires is taken at every pair of numbers**:
`f_{ab} ≠ 0` for `s ≠ t`, if `N ≠ 0`. -/
theorem fpair_ne_zero_of_ne (hu : A.u ≠ 0) {s t : ι} (hst : s ≠ t) (j : J s) (j' : J t) (a : X s)
    (b : X t) : fpair W s t j j' a b ≠ 0 := by
  intro h0
  apply hu
  have all : ∀ j'', fpair W s t j j'' a b = 0 := by
    intro j''
    have := fpair_zero_move W ren (swapAt t j' j'') h0
    rwa [swapAt_ne hst, swapAt_self, Equiv.swap_apply_left] at this
  have hγ : W.γ s j a = 0 := by
    rw [← mul_unit_right A (W.inN s j a), ← W.sum_j t b, numMul_sum_right]
    exact Finset.sum_eq_zero fun j'' _ => all j''
  exact unit_zero_of_γ_zero W ren hγ

include ren in
/-- **Two different labels of one wire are taken at every pair of different numbers**:
`f_{ab} ≠ 0` for `j ≠ j'` and `a ≠ b`, if `N ≠ 0`. -/
theorem fpair_ne_zero_self (hu : A.u ≠ 0) {s : ι} {j j' : J s} (hj : j ≠ j') {a b : X s}
    (hab : a ≠ b) : fpair W s s j j' a b ≠ 0 := by
  intro h0
  apply hu
  have all : ∀ j'', fpair W s s j j'' a b = 0 := by
    intro j''
    by_cases e : j'' = j
    · subst e
      simp only [fpair, W.mul_same, hab, ite_false]
    · have := fpair_zero_move W ren (swapAt s j' j'') h0
      rwa [swapAt_self, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hj (Ne.symm e)] at this
  have hγ : W.γ s j a = 0 := by
    rw [← mul_unit_right A (W.inN s j a), ← W.sum_j s b, numMul_sum_right]
    exact Finset.sum_eq_zero fun j'' _ => all j''
  exact unit_zero_of_γ_zero W ren hγ

end Abstract

/-! ### The frame product with exchanges as passages -/

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

theorem passageBlock_of_exchange {U V : Type} [DecidableEq U] [DecidableEq V]
    {P : Matrix (V × U) (U × V) ℂ} (hP : IsExchange P) (a c : U) :
    passageBlock P a c = if a = c then 1 else 0 := by
  ext y z
  show P (y, a) (c, z) = _
  rw [hP]
  by_cases h : a = c <;> by_cases h' : y = z <;> simp [h, h', Matrix.one_apply]

theorem cableBlocks_of_exchange {Y : Type} [Fintype Y] [DecidableEq Y] {N : ℕ} {C : Fin N → Type}
    [∀ i, DecidableEq (C i)] (P : ∀ i, Matrix (Y × C i) (C i × Y) ℂ) (hP : ∀ i, IsExchange (P i))
    (a c : ∀ i, C i) : cableBlocks P a c = if a = c then 1 else 0 := by
  unfold cableBlocks
  by_cases h : a = c
  · subst h
    simp only [ite_true]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    rw [passageBlock_of_exchange (hP i), if_pos rfl]
  · simp only [h, ite_false]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ c i := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    refine List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, ?_⟩)
    simp only [passageBlock_of_exchange (hP i), hi, ite_false]

/-- **With exchanges as passages the frame product is the product of functions on the tuples.** -/
theorem frameMul_of_exchange (hX : ∀ s t, IsExchange (F.cross s t)) :
    ∀ {N : ℕ} (sort : Fin N → σ) (z x y : F.Tup sort),
      F.frameMul sort z (x, y) = if x = z ∧ y = z then 1 else 0
  | 0, sort, z, x, y => by
    have hx : x = z := funext fun i => i.elim0
    have hy : y = z := funext fun i => i.elim0
    simp [CodeFamily.frameMul_zero, hx, hy]
  | N + 1, sort, z, x, y => by
    rw [CodeFamily.frameMul_succ]
    have hc : ∀ a : F.Tup (fun i : Fin N => sort i.succ), F.headCross sort a (Fin.tail x) (z 0) (y 0) =
        if a = Fin.tail x then (if z 0 = y 0 then 1 else 0) else 0 := by
      intro a
      rw [CodeFamily.headCross, cableBlocks_of_exchange _ (fun i => hX _ _)]
      by_cases h : a = Fin.tail x <;> simp [h, Matrix.one_apply]
    simp only [hc, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [frameMul_of_exchange hX (fun i : Fin N => sort i.succ) (Fin.tail z) (Fin.tail x) (Fin.tail y)]
    simp only [F.tup_eq_iff sort x z, F.tup_eq_iff sort y z]
    by_cases h0 : x 0 = z 0 <;> by_cases h1 : z 0 = y 0 <;> by_cases h2 : Fin.tail x = Fin.tail z <;>
      by_cases h3 : Fin.tail y = Fin.tail z <;> simp [h0, h1, h2, h3, eq_comm]

end Frame

/-! ### Lemma 13.28(a): commutativity for the family -/

section Family

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

theorem famAlg_mul_apply (x y : Fin k → ℂ) (t : Fin k) :
    (famAlg R).mul x y t = ∑ a, ∑ b, F.compMulOf sort R.ι t (a, b) * x a * y b := rfl

theorem numSum_four_swap {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **The renumberings are automorphisms of the algebra of numberings** that move the numbers. -/
theorem famAlg_renumber (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (g : ∀ t, Equiv.Perm (Fin (F.slotCount sort t))) :
    (∀ x y, R.α g *ᵥ (famAlg R).mul x y = (famAlg R).mul (R.α g *ᵥ x) (R.α g *ᵥ y)) ∧
      ∀ t j x, R.α g *ᵥ (famWires R full).γ t j x = (famWires R full).γ t (g t j) x := by
  refine ⟨fun x y => ?_, fun t j x => ?_⟩
  · funext i
    have hom := fun a b => R.α_mul_hom g i a b
    simp only [F.compMul_eq_compMulOf] at hom
    simp only [Matrix.mulVec, dotProduct, famAlg_mul_apply, Finset.mul_sum]
    calc ∑ t, ∑ a, ∑ b, R.α g i t * (F.compMulOf sort R.ι t (a, b) * x a * y b)
        = ∑ a, ∑ b, (∑ t, R.α g i t * F.compMulOf sort R.ι t (a, b)) * x a * y b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ a, ∑ b, (∑ s, ∑ s', F.compMulOf sort R.ι i (s, s') * R.α g s a * R.α g s' b) * x a * y b := by
          simp only [hom]
      _ = _ := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [numSum_four_swap]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · have h := R.compSlotImage_moves g ⟨t, x⟩ (F.slotAt sort t j)
    rw [CodeFamily.slotPerm_slotAt] at h
    funext i
    have e := congrFun (congrFun h i) ()
    simp only [Matrix.mul_apply] at e
    simpa [famWires, famγ, Matrix.mulVec, dotProduct] using e

/-- An injective filling of the slots by labels of the right sorts. -/
theorem exists_injective_sorted (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) :
    ∃ x : Fin (n + 2) → F.Pt, Function.Injective x ∧ ∀ i, (x i).1 = sort i := by
  let e : ∀ s, Fin (F.slotCount sort s) ≃ F.X s := fun s => (Fintype.equivFinOfCardEq (full s).symm).symm
  refine ⟨fun i => Sigma.map id (fun s => e s) (slotSigma sort i), ?_, fun i => rfl⟩
  exact (Function.Injective.sigma_map (fun _ _ h => h) (fun s => (e s).injective)).comp
    (slotSigma sort).injective

/-- **The algebra of numberings is not zero**: its dimension is the number of numberings, at least
one. -/
theorem famAlg_unit_ne_zero (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) :
    (famAlg R).u ≠ 0 := by
  classical
  have hk : k ≠ 0 := by
    intro hk0
    have tr : ((k : ℕ) : ℂ) = (F.regularProjectionOn sort).trace := by
      rw [← R.range, Matrix.trace_mul_comm, R.iso, Matrix.trace_one, Fintype.card_fin]
    rw [F.regularProjectionOn_trace sort, hk0] at tr
    obtain ⟨x₀, inj, srt⟩ := exists_injective_sorted (F := F) full
    have pos : (0 : ℝ) < (∑ x : Fin (n + 2) → F.Pt,
        if Function.Injective x then (if ∀ i, (x i).1 = sort i then (1 : ℂ) else 0) else 0).re := by
      rw [Complex.re_sum]
      refine lt_of_lt_of_le (b := (if Function.Injective x₀ then
          (if ∀ i, (x₀ i).1 = sort i then (1 : ℂ) else 0) else 0).re) (by simp [inj, srt]) ?_
      refine Finset.single_le_sum (f := fun x : Fin (n + 2) → F.Pt => (if Function.Injective x then
          (if ∀ i, (x i).1 = sort i then (1 : ℂ) else 0) else 0).re) (fun x _ => ?_) (Finset.mem_univ x₀)
      split_ifs <;> simp
    rw [← tr] at pos
    simp at pos
  intro hu
  obtain ⟨i⟩ : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  have h := mul_unit_right (famAlg R) (x := Pi.single i 1)
    (show (1 : Matrix (Fin k) (Fin k) ℂ) *ᵥ _ = _ from Matrix.one_mulVec _)
  rw [hu, mul_zero_right] at h
  have := congrFun h i
  simp at this

/-- **Lemma 13.28(a), commutativity**: the algebra of numberings of a family, with as many numbers as
labels in each wire, is commutative if and only if every passage `P_{st}` of the family is the
exchange of the basis vectors. -/
theorem famAlg_comm_iff (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) :
    (∀ x y : Fin k → ℂ, (famAlg R).mul x y = (famAlg R).mul y x) ↔
      ∀ s t, IsExchange (F.cross s t) := by
  constructor
  · intro comm s t
    have comm' : ∀ x y : Fin k → ℂ, (famAlg R).InNum x → (famAlg R).InNum y →
        (famAlg R).mul x y = (famAlg R).mul y x := fun x y _ _ => comm x y
    have ren : ∀ g : ∀ t, Equiv.Perm (Fin (F.slotCount sort t)), ∃ φ : Matrix (Fin k) (Fin k) ℂ,
        (∀ x y, φ *ᵥ (famAlg R).mul x y = (famAlg R).mul (φ *ᵥ x) (φ *ᵥ y)) ∧
          ∀ t j x, φ *ᵥ (famWires R full).γ t j x = (famWires R full).γ t (g t j) x :=
      fun g => ⟨R.α g, famAlg_renumber R full g⟩
    have hu := famAlg_unit_ne_zero R full
    -- the exchange relation of Lemma 13.18(c)
    have rel : ∀ (s t : σ) (j : Fin (F.slotCount sort s)) (j' : Fin (F.slotCount sort t)),
        (famAlg R).m * ((famWires R full).Gam s j ⊗ₖ (famWires R full).Gam t j') =
          (famAlg R).m * ((famWires R full).Gam t j' ⊗ₖ (famWires R full).Gam s j) * F.cross s t := by
      intro s t j j'
      have h := (famWires R full).mul_exchange s t j j' _ (F.cross t s) (fam_selfEq R full s j)
        (famPass R full (F.lineCarrier s)).iso ((famPass R full (F.lineCarrier s)).slide_mat t j')
        (F.unitary t s).2
      rwa [F.opposite s t, Matrix.conjTranspose_conjTranspose] at h
    by_cases hst : s = t
    · subst hst
      by_cases two : 2 ≤ Fintype.card (F.X s)
      · let j₀ : Fin (F.slotCount sort s) := ⟨0, by rw [full]; omega⟩
        let j₁ : Fin (F.slotCount sort s) := ⟨1, by rw [full]; omega⟩
        have hj : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
        refine isExchange_self (famWires R full) comm' s j₀ j₁ (F.cross s s) (rel s s j₀ j₁)
          (fun a b hab => fpair_ne_zero_self (famWires R full) ren hu hj hab) ?_ (F.unitFlip s s)
        rw [← F.opposite s s]
      · intro v u u' v'
        have sub : Subsingleton (F.X s) := by
          rw [← Fintype.card_le_one_iff_subsingleton]; omega
        rw [Subsingleton.elim v u, Subsingleton.elim u' u, Subsingleton.elim v' u, if_pos ⟨rfl, rfl⟩]
        have e := congrFun (congrFun (F.fixesCopy s) (u, u)) u
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_subsingleton _ u,
          Fintype.sum_subsingleton _ u] at e
        simpa [copyMatrix] using e
    · by_cases hs : IsEmpty (F.X s)
      · intro v u; exact (hs.false u).elim
      by_cases ht : IsEmpty (F.X t)
      · intro v; exact (ht.false v).elim
      rw [not_isEmpty_iff] at hs ht
      have js : Fin (F.slotCount sort s) := ⟨0, by rw [full]; exact Fintype.card_pos⟩
      have jt : Fin (F.slotCount sort t) := ⟨0, by rw [full]; exact Fintype.card_pos⟩
      exact isExchange_of_ne (famWires R full) comm' s t js jt (F.cross s t) (rel s t js jt)
        (fun a b => fpair_ne_zero_of_ne (famWires R full) ren hu hst js jt a b)
  · intro hX x y
    have sym : ∀ t a b, F.compMulOf sort R.ι t (a, b) = F.compMulOf sort R.ι t (b, a) := by
      intro t a b
      simp only [CodeFamily.compMulOf, Matrix.of_apply, frameMul_of_exchange F hX]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
      by_cases h1 : e = d <;> by_cases h2 : f = d <;> simp [h1, h2] <;> ring
    funext t
    rw [famAlg_mul_apply, famAlg_mul_apply, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [sym]; ring

end Family

end SymPlGH.Paper.StepsWedderburnExchange
