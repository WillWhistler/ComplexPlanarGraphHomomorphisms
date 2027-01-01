module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.TensorBasis
public import SymPlGH.Algebra.Super.Basic

/-!
# Supercommuting systems of matrix units give a graded tensor decomposition

Lemma 10.8, Theorem 15.22 (the identification of a site with the ordered product of
the retained spaces).

A list of systems of homogeneous matrix units `e^{(l)}_{ab}` (`SlotSys`) on a graded space, pairwise
supercommuting, gives the vectors `v(a, k) = e^{(1)}_{a_1 0} ⋯ e^{(u)}_{a_u 0} r_k`, `r_k` an
orthonormal homogeneous basis of the common range of the `e^{(l)}_{00}` (`tvec`). They form an
orthonormal basis (`tvec_orth`, `tvec_complete`), the system `l` acts on the `l`-th index with the
graded sign (`tvec_sys`), and every homogeneous operator supercommuting with all the systems acts on
the last index (`tvec_act`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

open Matrix
open Algebra.Super (sgn sgn_add sgn_mul_self sgn_zero)
open scoped BigOperators ComplexOrder

variable {N : Type} [Fintype N] [DecidableEq N]

/-- A system of matrix units with natural-number indices, of size `d`, with parities `q` of the
indices. -/
structure SlotSys (N : Type) where
  d : ℕ
  q : ℕ → ZMod 2
  e : ℕ → ℕ → Matrix N N ℂ

/-- The laws of a system of homogeneous matrix units with algebraic entries. -/
structure SlotSys.Valid (par : N → ZMod 2) (s : SlotSys N) : Prop where
  pos : 0 < s.d
  zero : ∀ a b, (s.d ≤ a ∨ s.d ≤ b) → s.e a b = 0
  mul : ∀ a b c c', b < s.d → s.e a b * s.e c c' = if b = c then s.e a c' else 0
  sum : ∑ a ∈ Finset.range s.d, s.e a a = 1
  herm : ∀ a b, (s.e a b)ᴴ = s.e b a
  hom : ∀ a b, Algebra.Super.IsHom par (s.q a + s.q b) (s.e a b)
  alg : ∀ a b i j, IsAlgebraic ℚ (s.e a b i j)

/-- A homogeneous operator of parity `p` supercommutes with a system. -/
def SCWith (X : Matrix N N ℂ) (p : ZMod 2) (s : SlotSys N) : Prop :=
  ∀ a b, X * s.e a b = sgn (p * (s.q a + s.q b)) • (s.e a b * X)

/-- The product `e^{(1)}_{a_1 0} ⋯ e^{(u)}_{a_u 0}`. -/
def prodE : List (SlotSys N) → List ℕ → Matrix N N ℂ
  | [], [] => 1
  | s :: ss, a :: as => s.e a 0 * prodE ss as
  | _, _ => 0

/-- The parity `∑_l (q_l(a_l) + q_l(0))` of the product. -/
def totE : List (SlotSys N) → List ℕ → ZMod 2
  | s :: ss, a :: as => s.q a + s.q 0 + totE ss as
  | _, _ => 0

/-- The valid index lists. -/
def validE : List (SlotSys N) → Finset (List ℕ)
  | [] => {[]}
  | s :: ss => (Finset.range s.d ×ˢ validE ss).image fun p => p.1 :: p.2

/-- A homogeneous operator supercommuting with every system passes the product with the graded sign. -/
theorem pass_prodE {X : Matrix N N ℂ} {p : ZMod 2} :
    ∀ (ss : List (SlotSys N)) (as : List ℕ), (∀ s ∈ ss, SCWith X p s) →
      X * prodE ss as = sgn (p * totE ss as) • (prodE ss as * X)
  | [], [] => fun _ => by simp [prodE, totE, sgn]
  | [], _ :: _ => fun _ => by simp [prodE]
  | _ :: _, [] => fun _ => by simp [prodE]
  | s :: ss, a :: as => fun h => by
    simp only [prodE, totE]
    rw [← Matrix.mul_assoc, h s (List.mem_cons_self) a 0, Matrix.smul_mul, Matrix.mul_assoc,
      pass_prodE ss as (fun s' hs' => h s' (List.mem_cons_of_mem _ hs')), Matrix.mul_smul,
      smul_smul, ← Matrix.mul_assoc]
    congr 1
    simp only [mul_add, sgn_add]
/-- The product `∏_l e^{(l)}_{00}`. -/
def P0 (ss : List (SlotSys N)) : Matrix N N ℂ := prodE ss (List.replicate ss.length 0)

/-- Two systems supercommute. -/
def SysSC (s s' : SlotSys N) : Prop :=
  ∀ a b c c', s.e a b * s'.e c c' = sgn ((s.q a + s.q b) * (s'.q c + s'.q c')) • (s'.e c c' * s.e a b)

/-- In `ZMod 2`, `x + x = 0`. -/
theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  have two : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases two x with rfl | rfl <;> decide

omit [DecidableEq N] in
/-- If two slot systems supercommute, every matrix unit of the first supercommutes with the second,
    with the parity of its indices. -/
theorem scWith_of_sysSC {s s' : SlotSys N} (h : SysSC s s') (b c : ℕ) :
    SCWith (s.e b c) (s.q b + s.q c) s' := fun a a' => h b c a a'

/-- **The action of the system `j`** on the product: the graded sign of the earlier factors. -/
theorem act_e (b c : ℕ) : ∀ (ss : List (SlotSys N)) (as : List ℕ) (j : ℕ) (s : SlotSys N),
    ss[j]? = some s → (∀ a, s.e b c * s.e a 0 = if c = a then s.e b 0 else 0) →
    (∀ l (s' : SlotSys N), l < j → ss[l]? = some s' → SCWith (s.e b c) (s.q b + s.q c) s') →
    as.length = ss.length →
    s.e b c * prodE ss as = sgn ((s.q b + s.q c) * totE (ss.take j) (as.take j)) •
      (if as[j]? = some c then prodE ss (as.set j b) else 0)
  | [], _, _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, hl => by simp at hl
  | s0 :: ss, a :: as, 0, s, h, hmul, _, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [prodE, List.take_zero, totE, mul_zero, sgn, ite_true, one_smul,
      List.getElem?_cons_zero, Option.some.injEq, List.set_cons_zero]
    rw [← Matrix.mul_assoc, hmul]
    by_cases hac : a = c
    · subst hac; simp
    · simp [hac, Ne.symm hac]
  | s0 :: ss, a :: as, j + 1, s, h, hmul, hsc, hl => by
    simp only [List.getElem?_cons_succ] at h
    simp only [prodE, List.take_succ_cons, totE, List.getElem?_cons_succ, List.set_cons_succ]
    have h0 := hsc 0 s0 (Nat.zero_lt_succ j) rfl a 0
    rw [← Matrix.mul_assoc, h0, Matrix.smul_mul, Matrix.mul_assoc,
      act_e b c ss as j s h hmul (fun l s' hl' hs' => hsc (l + 1) s' (by omega) (by simpa using hs'))
        (by simpa using hl)]
    rw [Matrix.mul_smul, smul_smul]
    split_ifs
    · congr 1
      simp only [mul_add, sgn_add]
    · simp

/-- `P0` of a cons. -/
theorem P0_cons (s : SlotSys N) (ss : List (SlotSys N)) : P0 (s :: ss) = s.e 0 0 * P0 ss := rfl

/-- The unit `e_{00}` of a system commutes with every product of a supercommuting family. -/
theorem e00_comm {s : SlotSys N} {ss : List (SlotSys N)} (h : ∀ s' ∈ ss, SysSC s s') (as : List ℕ) :
    s.e 0 0 * prodE ss as = prodE ss as * s.e 0 0 := by
  have := pass_prodE (X := s.e 0 0) (p := s.q 0 + s.q 0) ss as
    (fun s' hs' => scWith_of_sysSC (h s' hs') 0 0)
  rw [this, zmod2_add_self, zero_mul]
  simp [sgn]
omit [DecidableEq N] in
/-- Supercommutation of systems is symmetric. -/
theorem sysSC_symm {s s' : SlotSys N} (h : SysSC s s') : SysSC s' s := by
  intro c c' a b
  rw [h a b c c', smul_smul, mul_comm ((s'.q c + s'.q c')) _, sgn_mul_self, one_smul]

omit [Fintype N] [DecidableEq N] in
/-- The valid exponent lists of `s :: ss`. -/
theorem mem_validE_cons {s : SlotSys N} {ss : List (SlotSys N)} {as : List ℕ} :
    as ∈ validE (s :: ss) ↔ ∃ a r, as = a :: r ∧ a < s.d ∧ r ∈ validE ss := by
  simp only [validE, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨a, r, ⟨ha, hr⟩, rfl⟩; exact ⟨a, r, rfl, ha, hr⟩
  · rintro ⟨a, r, rfl, ha, hr⟩; exact ⟨a, r, ⟨ha, hr⟩, rfl⟩

/-- The all-zero index list is a valid index for every list of valid slot systems. -/
theorem replicate_mem_validE (par : N → ZMod 2) :
    ∀ ss : List (SlotSys N), (∀ s ∈ ss, s.Valid par) →
      List.replicate ss.length 0 ∈ validE ss
  | [] => fun _ => by simp [validE]
  | s :: ss => fun h => by
    rw [List.length_cons, List.replicate_succ, mem_validE_cons]
    exact ⟨0, _, rfl, (h s List.mem_cons_self).pos,
      replicate_mem_validE par ss fun s' hs' => h s' (List.mem_cons_of_mem _ hs')⟩

omit [Fintype N] [DecidableEq N] in
/-- A valid index list has one entry per slot system. -/
theorem length_of_mem_validE : ∀ {ss : List (SlotSys N)} {as : List ℕ}, as ∈ validE ss →
    as.length = ss.length
  | [], as, h => by simp [validE] at h; simp [h]
  | s :: ss, as, h => by
    obtain ⟨a, r, rfl, -, hr⟩ := mem_validE_cons.mp h
    simp [length_of_mem_validE hr]

/-- **The products are orthogonal**: `(∏ e_{a 0})^* (∏ e_{a' 0}) = [a = a'] P0`. -/
theorem prodE_adj_mul (par : N → ZMod 2) :
    ∀ (ss : List (SlotSys N)), (∀ s ∈ ss, s.Valid par) → ss.Pairwise SysSC →
      ∀ as ∈ validE ss, ∀ as' ∈ validE ss,
        (prodE ss as)ᴴ * prodE ss as' = if as = as' then P0 ss else 0
  | [] => fun _ _ as has as' has' => by
    simp [validE] at has has'
    subst has; subst has'
    simp [prodE, P0]
  | s :: ss => fun hv hsc as has as' has' => by
    obtain ⟨a, r, rfl, ha, hr⟩ := mem_validE_cons.mp has
    obtain ⟨a', r', rfl, -, hr'⟩ := mem_validE_cons.mp has'
    have hs := hv s List.mem_cons_self
    have hv' : ∀ s' ∈ ss, s'.Valid par := fun s' hs' => hv s' (List.mem_cons_of_mem _ hs')
    have hsc' := (List.pairwise_cons.mp hsc)
    simp only [prodE]
    rw [conjTranspose_mul, hs.herm, Matrix.mul_assoc, ← Matrix.mul_assoc (s.e 0 a), hs.mul _ _ _ _ ha]
    by_cases haa : a = a'
    · subst haa
      simp only [ite_true]
      have hc := e00_comm hsc'.1 r
      have hcadj : (prodE ss r)ᴴ * s.e 0 0 = s.e 0 0 * (prodE ss r)ᴴ := by
        have := congrArg conjTranspose hc
        rw [conjTranspose_mul, conjTranspose_mul, hs.herm] at this
        exact this
      rw [← Matrix.mul_assoc, hcadj, Matrix.mul_assoc, prodE_adj_mul par ss hv' hsc'.2 r hr r' hr']
      by_cases hrr : r = r'
      · subst hrr; simp [P0_cons]
      · simp [hrr]
    · simp [haa]

/-- The base projection of supercommuting valid systems is an orthogonal projection. -/
theorem P0_herm_idem (par : N → ZMod 2) (ss : List (SlotSys N)) (hv : ∀ s ∈ ss, s.Valid par)
    (hsc : ss.Pairwise SysSC) : (P0 ss)ᴴ = P0 ss ∧ P0 ss * P0 ss = P0 ss := by
  have hm := replicate_mem_validE par ss hv
  have h := prodE_adj_mul par ss hv hsc _ hm _ hm
  simp only [ite_true] at h
  change (P0 ss)ᴴ * P0 ss = P0 ss at h
  have hh : (P0 ss)ᴴ = P0 ss := by
    have := congrArg conjTranspose h
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at this
    rw [← this, h]
  exact ⟨hh, by rw [← hh, ← conjTranspose_mul] at h ⊢; rw [hh] at h ⊢; exact h⟩

/-- **Completeness**: `∑_a (∏ e_{a 0}) P0 (∏ e_{a 0})^* = 1`. -/
theorem sum_prodE_P0 (par : N → ZMod 2) :
    ∀ (ss : List (SlotSys N)), (∀ s ∈ ss, s.Valid par) → ss.Pairwise SysSC →
      ∑ as ∈ validE ss, prodE ss as * P0 ss * (prodE ss as)ᴴ = 1
  | [] => fun _ _ => by simp [validE, prodE, P0]
  | s :: ss => fun hv hsc => by
    have hs := hv s List.mem_cons_self
    have hv' : ∀ s' ∈ ss, s'.Valid par := fun s' hs' => hv s' (List.mem_cons_of_mem _ hs')
    have hsc' := (List.pairwise_cons.mp hsc)
    rw [validE, Finset.sum_image (fun p _ q _ h => by
      simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2), Finset.sum_product]
    have term : ∀ a r, prodE (s :: ss) (a :: r) * P0 (s :: ss) * (prodE (s :: ss) (a :: r))ᴴ =
        s.e a 0 * (prodE ss r * P0 ss * (prodE ss r)ᴴ) * s.e 0 a := by
      intro a r
      simp only [prodE, P0_cons, conjTranspose_mul, hs.herm]
      have hc := e00_comm hsc'.1 r
      calc s.e a 0 * prodE ss r * (s.e 0 0 * P0 ss) * ((prodE ss r)ᴴ * s.e 0 a)
          = s.e a 0 * (prodE ss r * s.e 0 0) * P0 ss * ((prodE ss r)ᴴ * s.e 0 a) := by
            simp only [Matrix.mul_assoc]
        _ = s.e a 0 * s.e 0 0 * prodE ss r * P0 ss * ((prodE ss r)ᴴ * s.e 0 a) := by
            rw [← hc]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hs.mul _ _ _ _ hs.pos]; simp only [ite_true, Matrix.mul_assoc]
    simp only [term, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [sum_prodE_P0 par ss hv' hsc'.2]
    simp only [Matrix.mul_one, hs.mul _ 0 _ _ hs.pos, ite_true]
    exact hs.sum

/-! ## Products are homogeneous and algebraic -/

/-- Finite sums of algebraic numbers are algebraic. -/
theorem alg_sumT {κ : Type*} (s : Finset κ) (f : κ → ℂ) (h : ∀ i ∈ s, IsAlgebraic ℚ (f i)) :
    IsAlgebraic ℚ (∑ i ∈ s, f i) :=
  mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).sum_mem fun i hi =>
    mem_algebraicClosure_iff.mpr (h i hi))

omit [Fintype N] [DecidableEq N] in
/-- The total degree of the zero exponent list is zero. -/
theorem totE_replicate (ss : List (SlotSys N)) : totE ss (List.replicate ss.length 0) = 0 := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.length_cons, List.replicate_succ]
    change s.q 0 + s.q 0 + totE ss (List.replicate ss.length 0) = 0
    rw [ih, zmod2_add_self, add_zero]

/-- The product of matrix units of valid systems is homogeneous of the total degree. -/
theorem prodE_hom (par : N → ZMod 2) : ∀ (ss : List (SlotSys N)) (as : List ℕ),
    (∀ s ∈ ss, s.Valid par) → Algebra.Super.IsHom par (totE ss as) (prodE ss as)
  | [], [] => fun _ => by simpa [prodE, totE] using Algebra.Super.isHom_one (par := par)
  | [], _ :: _ => fun _ => by simpa [prodE] using Algebra.Super.isHom_zero (par := par) _
  | _ :: _, [] => fun _ => by simpa [prodE] using Algebra.Super.isHom_zero (par := par) _
  | s :: ss, a :: as => fun h => by
    simp only [prodE, totE]
    exact ((h s List.mem_cons_self).hom a 0).mul
      (prodE_hom par ss as fun s' hs' => h s' (List.mem_cons_of_mem _ hs'))

/-- The product of matrix units of valid systems has algebraic entries. -/
theorem prodE_alg (par : N → ZMod 2) : ∀ (ss : List (SlotSys N)) (as : List ℕ),
    (∀ s ∈ ss, s.Valid par) → ∀ i j, IsAlgebraic ℚ (prodE ss as i j)
  | [], [] => fun _ i j => by
    simp only [prodE, Matrix.one_apply]; split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  | [], _ :: _ => fun _ i j => by simpa [prodE] using isAlgebraic_zero
  | _ :: _, [] => fun _ i j => by simpa [prodE] using isAlgebraic_zero
  | s :: ss, a :: as => fun h i j => by
    simp only [prodE]
    exact alg_sumT _ _ fun k _ => ((h s List.mem_cons_self).alg a 0 i k).mul
      (prodE_alg par ss as (fun s' hs' => h s' (List.mem_cons_of_mem _ hs')) k j)

omit [Fintype N] [DecidableEq N] in
/-- Changing one entry of a valid index list to an index below the dimension of that slot keeps it
    valid. -/
theorem set_mem_validE {b : ℕ} : ∀ {ss : List (SlotSys N)} {as : List ℕ} {j : ℕ} {s : SlotSys N},
    as ∈ validE ss → ss[j]? = some s → b < s.d → as.set j b ∈ validE ss
  | [], _, _, _, _, h, _ => by simp at h
  | s0 :: ss, as, 0, s, has, h, hb => by
    obtain ⟨a, r, rfl, -, hr⟩ := mem_validE_cons.mp has
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact mem_validE_cons.mpr ⟨b, r, rfl, hb, hr⟩
  | s0 :: ss, as, j + 1, s, has, h, hb => by
    obtain ⟨a, r, rfl, ha, hr⟩ := mem_validE_cons.mp has
    simp only [List.getElem?_cons_succ] at h
    exact mem_validE_cons.mpr ⟨a, r.set j b, rfl, ha, set_mem_validE hr h hb⟩

/-! ## The tensor vectors -/

section Vectors

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq N] in
/-- The inner product of `A u` and `B u'` is that of `u` and `Aᴴ B u'`. -/
theorem star_mulVec_dot (A B : Matrix N N ℂ) (u u' : N → ℂ) :
    star (A *ᵥ u) ⬝ᵥ (B *ᵥ u') = star u ⬝ᵥ ((Aᴴ * B) *ᵥ u') := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

omit [DecidableEq N] in
/-- The rank-one matrix `u vᵀ` applied to `w` is `(v · w) u`. -/
theorem vecMulVec_mulVecT (u v w : N → ℂ) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq N] in
/-- The rank-one projection onto `A u` is `A` conjugating the rank-one projection onto `u`. -/
theorem vecMulVec_conj (A : Matrix N N ℂ) (u : N → ℂ) :
    vecMulVec (A *ᵥ u) (star (A *ᵥ u)) = A * vecMulVec u (star u) * Aᴴ := by
  ext i j
  simp only [vecMulVec_apply, Matrix.mul_apply, mulVec, dotProduct, conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

omit [DecidableEq N] in
/-- The sum of the rank-one projections of an orthonormal family fixes each member. -/
theorem sum_vecMulVec_orth (r : ι → N → ℂ)
    (hro : ∀ i j, star (r i) ⬝ᵥ r j = if i = j then 1 else 0) (k : ι) :
    (∑ i, vecMulVec (r i) (star (r i))) *ᵥ r k = r k := by
  have e : (∑ i, vecMulVec (r i) (star (r i))) *ᵥ r k = ∑ i, vecMulVec (r i) (star (r i)) *ᵥ r k := by
    ext y; simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [e]; simp only [vecMulVec_mulVecT, hro]; simp

/-- The tensor vector `v(a, k) = (∏_l e^{(l)}_{a_l 0}) r_k`. -/
def tvec (ss : List (SlotSys N)) (r : ι → N → ℂ) (as : List ℕ) (k : ι) : N → ℂ :=
  prodE ss as *ᵥ r k

/-- **Orthonormality** of the tensor vectors. -/
theorem tvec_orth (par : N → ZMod 2) {ss : List (SlotSys N)} (hv : ∀ s ∈ ss, s.Valid par)
    (hsc : ss.Pairwise SysSC) {r : ι → N → ℂ}
    (hro : ∀ i j, star (r i) ⬝ᵥ r j = if i = j then 1 else 0)
    (hrs : P0 ss = ∑ i, vecMulVec (r i) (star (r i))) :
    ∀ as ∈ validE ss, ∀ as' ∈ validE ss, ∀ k k',
      star (tvec ss r as k) ⬝ᵥ tvec ss r as' k' = if as = as' ∧ k = k' then 1 else 0 := by
  intro as has as' has' k k'
  unfold tvec
  rw [star_mulVec_dot, prodE_adj_mul par ss hv hsc as has as' has']
  by_cases h : as = as'
  · simp only [h, ite_true, true_and]
    rw [hrs, sum_vecMulVec_orth r hro, hro]
  · simp [h]

omit [DecidableEq ι] in
/-- **Completeness** of the tensor vectors. -/
theorem tvec_complete (par : N → ZMod 2) {ss : List (SlotSys N)} (hv : ∀ s ∈ ss, s.Valid par)
    (hsc : ss.Pairwise SysSC) {r : ι → N → ℂ}
    (hrs : P0 ss = ∑ i, vecMulVec (r i) (star (r i))) :
    ∑ as ∈ validE ss, ∑ k, vecMulVec (tvec ss r as k) (star (tvec ss r as k)) = 1 := by
  rw [← sum_prodE_P0 par ss hv hsc]
  refine Finset.sum_congr rfl fun as _ => ?_
  rw [hrs, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => vecMulVec_conj _ _

omit [Fintype ι] [DecidableEq ι] in
/-- The tensor vectors are homogeneous. -/
theorem tvec_hom (par : N → ZMod 2) {ss : List (SlotSys N)} (hv : ∀ s ∈ ss, s.Valid par)
    {r : ι → N → ℂ} {pr : ι → ZMod 2} (hr : ∀ k y, r k y ≠ 0 → par y = pr k) (as : List ℕ)
    (k : ι) (y : N) (h : tvec ss r as k y ≠ 0) : par y = totE ss as + pr k := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := prodE_hom par ss as hv y x (left_ne_zero_of_mul hx)
  have h2 := hr k x (right_ne_zero_of_mul hx)
  have h3 := zmod2_add_self (pr k)
  linear_combination h1 - h2 - h3

/-- **The action of a supercommuting operator**: on the last index, with the graded sign of the
earlier ones. -/
theorem tvec_act (par : N → ZMod 2) {ss : List (SlotSys N)} (hv : ∀ s ∈ ss, s.Valid par)
    (hsc : ss.Pairwise SysSC) {r : ι → N → ℂ}
    (hro : ∀ i j, star (r i) ⬝ᵥ r j = if i = j then 1 else 0)
    (hrs : P0 ss = ∑ i, vecMulVec (r i) (star (r i))) {X : Matrix N N ℂ} {p : ZMod 2}
    (hX : ∀ s ∈ ss, SCWith X p s) :
    ∀ as ∈ validE ss, ∀ as' ∈ validE ss, ∀ k k',
      star (tvec ss r as k) ⬝ᵥ (X *ᵥ tvec ss r as' k') =
        if as = as' then sgn (p * totE ss as) * (star (r k) ⬝ᵥ (X *ᵥ r k')) else 0 := by
  intro as has as' has' k k'
  unfold tvec
  rw [mulVec_mulVec, star_mulVec_dot, pass_prodE ss as' hX, Matrix.mul_smul, ← Matrix.mul_assoc,
    prodE_adj_mul par ss hv hsc as has as' has']
  by_cases h : as = as'
  · subst h
    simp only [ite_true]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec,
      dotProduct_mulVec]
    have hh := (P0_herm_idem par ss hv hsc).1
    have e : star (r k) ᵥ* P0 ss = star (r k) := by
      rw [← hh, ← star_mulVec, hrs, sum_vecMulVec_orth r hro]
    rw [e]
  · simp [h]

/-- **The action of a system** on its own index, with the graded sign of the earlier ones. -/
theorem tvec_sys (par : N → ZMod 2) {ss : List (SlotSys N)} (hv : ∀ s ∈ ss, s.Valid par)
    (hsc : ss.Pairwise SysSC) {r : ι → N → ℂ}
    (hro : ∀ i j, star (r i) ⬝ᵥ r j = if i = j then 1 else 0)
    (hrs : P0 ss = ∑ i, vecMulVec (r i) (star (r i))) {j : ℕ} {s : SlotSys N}
    (hj : ss[j]? = some s) {b c : ℕ} (hb : b < s.d) (hc : c < s.d) :
    ∀ as ∈ validE ss, ∀ as' ∈ validE ss, ∀ k k',
      star (tvec ss r as k) ⬝ᵥ (s.e b c *ᵥ tvec ss r as' k') =
        sgn ((s.q b + s.q c) * totE (ss.take j) (as'.take j)) *
          if as'[j]? = some c ∧ as = as'.set j b ∧ k = k' then 1 else 0 := by
  intro as has as' has' k k'
  have hs : s ∈ ss := List.mem_of_getElem? hj
  have hsc' : ∀ l (s' : SlotSys N), l < j → ss[l]? = some s' →
      SCWith (s.e b c) (s.q b + s.q c) s' := by
    intro l s' hl hl'
    obtain ⟨hl1, hl2⟩ := List.getElem?_eq_some_iff.mp hl'
    obtain ⟨hj1, hj2⟩ := List.getElem?_eq_some_iff.mp hj
    have := List.pairwise_iff_getElem.mp hsc l j hl1 hj1 hl
    rw [hl2, hj2] at this
    exact scWith_of_sysSC (sysSC_symm this) b c
  have ho := tvec_orth par hv hsc hro hrs as has (as'.set j b) (set_mem_validE has' hj hb) k k'
  unfold tvec at ho ⊢
  rw [mulVec_mulVec, act_e b c ss as' j s hj (fun a => (hv s hs).mul b c a 0 hc) hsc' (length_of_mem_validE has'),
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  by_cases hc : as'[j]? = some c
  · simp only [hc, ite_true, true_and]
    exact ho
  · simp [hc]

end Vectors

end Structure

end SymPlGH.Evaluation.Odd.Overlap
