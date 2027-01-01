module

public import SymPlGH.Evaluation.Frames.FusedExchangeCopy
public import SymPlGH.Evaluation.Frames.FusedResolution

/-!
# The COPY of the last wire and the exchanges are algebra maps of the fused frame (Lemma 13.19)

See Lemma 13.19 (the blocks of a crossing form a magic array, by naturality for the COPY of both codes and
their adjoints; slot products, units, adjoints and permutations on the full frame are actual; the merges copy slots
into new wires) and Lemma 15.17 (the merge `m_A : K → A` is a
coisometric algebra map; the old slot maps into the bundle by a unital algebra map, onto in coordinate copies).

For a code family `F` and the fused frame product `F.fusedMul N` on `N` wires:

* `cableBlocks_appendLastCopy_input`, `cableBlocks_appendLastCopy_output`: a wire passing a cable whose last two
  wires are copies of one wire passes that wire once and copies its image, and a cable whose image copies its last
  wire comes from a cable with equal last two wires (the column and row products of the magic array of the fused
  crossing, with `fusedCross_diag`, `fusedCross_copy`, `fusedCross_copy_row`: the crossing fixes the COPY);
* `fusedMul_appendLastCopy`, `fusedMul_appendLastCopy_left`: the products with copied last wires, entrywise;
* `copyLastWireMatrix_mul_fusedMul`, `copyLastWireMatrix_adjoint_mul_fusedMul`: **the COPY `D` of the last wire and
  its adjoint are multiplicative**: `D m = m (D ⊗ D)` and `Dᴴ m = m (Dᴴ ⊗ Dᴴ)`;
* `ExchangeCopy.mul_fusedMul`, `ExchangeCopy.adjoint_mul_fusedMul`, `ExchangeCopy.adjoint_mul_self`: a product of
  exchanges and COPYs of the last wire and its adjoint are multiplicative, and it is an isometry;
* `ExchangeCopy.sectorConj_mul_frameMul`, `ExchangeCopy.sectorConj_adjoint_mul_frameMul`,
  `ExchangeCopy.sectorConj_adjoint_mul_self`: read on the sectors of the sorts, such a map is an isometric algebra
  map of the frames of the family, with multiplicative adjoint.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Opened Equiv
open scoped Kronecker

namespace CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-! ### Copied wires -/

omit [Fintype σ] [DecidableEq σ] in
/-- Copying the last wire does not change the first entry. -/
theorem appendLastCopy_zero {C : Type*} {k : ℕ} (t : Fin (k + 1) → C) : appendLastCopy t 0 = t 0 := by
  have h : appendLastCopy t (Fin.castSucc 0) = t 0 := by rw [appendLastCopy, Fin.snoc_castSucc]
  exact h

omit [Fintype σ] [DecidableEq σ] in
/-- After copying the last wire, the new last entry is the old last entry. -/
theorem appendLastCopy_last {C : Type*} {k : ℕ} (t : Fin (k + 1) → C) :
    appendLastCopy t (Fin.last (k + 1)) = t (Fin.last k) := by
  rw [appendLastCopy, Fin.snoc_last]

omit [Fintype σ] [DecidableEq σ] in
/-- Copying the last wire commutes with taking the tail. -/
theorem tail_appendLastCopy {C : Type*} {k : ℕ} (t : Fin (k + 2) → C) :
    Fin.tail (appendLastCopy t) = appendLastCopy (Fin.tail t) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change appendLastCopy t (Fin.last (k + 2)) = appendLastCopy (Fin.tail t) (Fin.last (k + 1))
    rw [appendLastCopy_last, appendLastCopy_last]
    rfl
  · change appendLastCopy t (Fin.castSucc j.succ) = appendLastCopy (Fin.tail t) (Fin.castSucc j)
    rw [appendLastCopy, appendLastCopy, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rfl

omit [Fintype σ] [DecidableEq σ] in
/-- The first entry of `Fin.init z` is the first entry of `z`. -/
theorem fin_init_apply_zero {C : Type*} {k : ℕ} (z : Fin (k + 2) → C) : Fin.init z 0 = z 0 := rfl

omit [Fintype σ] [DecidableEq σ] in
/-- **A sum over the tuples with equal last two entries** is the sum over the copied tuples. -/
theorem sum_appendLastCopy {C : Type*} [Fintype C] [DecidableEq C] {k : ℕ} {Mo : Type*} [AddCommMonoid Mo]
    (f : (Fin (k + 2) → C) → Mo) :
    ∑ a : Fin (k + 2) → C, (if a (Fin.last (k + 1)) = a (Fin.last k).castSucc then f a else 0) =
      ∑ a : Fin (k + 1) → C, f (appendLastCopy a) := by
  rw [← (Fin.snocEquiv fun _ : Fin (k + 2) => C).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e (c : C) : (Fin.snocEquiv fun _ : Fin (k + 2) => C) (c, a) = Fin.snoc a c := rfl
  simp only [e, Fin.snoc_last, Fin.snoc_castSucc]
  rw [Finset.sum_ite_eq' Finset.univ (a (Fin.last k)), ite_eq_left (Finset.mem_univ _)]
  rfl

/-! ### The magic array of the fused crossing -/

/-- The fused crossing at a column of copies: `R(u, v; c, c) = [u = v = c]` (the crossing fixes the COPY). -/
theorem fusedCross_copy (u v c : F.Pt) :
    F.fusedCross (u, v) (c, c) = if u = c ∧ v = c then 1 else 0 := by
  have h := congrFun (congrFun F.fusedCross_fixesCopy (u, v)) c
  rw [Matrix.mul_apply, Finset.sum_eq_single (c, c)] at h
  · simpa [copyMatrix] using h
  · intro b _ hb
    have : ¬ (b.1 = c ∧ b.2 = c) := fun e => hb (Prod.ext e.1 e.2)
    simp [copyMatrix, this]
  · simp

/-- The fused crossing at a row of copies: `R(c, c; u, v) = [u = v = c]`. -/
theorem fusedCross_copy_row (u v c : F.Pt) :
    F.fusedCross (c, c) (u, v) = if u = c ∧ v = c then 1 else 0 := by
  have h := congrFun (congrFun F.fusedCross_opposite (c, c)) (u, v)
  rw [conjTranspose_apply, fusedCross_copy] at h
  rw [h]
  split_ifs <;> simp

/-- The diagonal of the fused crossing: `R(u, v; u, v) = [u = v]`. -/
theorem fusedCross_diag (u v : F.Pt) : F.fusedCross (u, v) (u, v) = if u = v then 1 else 0 := by
  have h := (F.fusedCross_magic.hermitian v u).apply u v
  change star (F.fusedCross (v, v) (u, u)) = F.fusedCross (u, v) (u, v) at h
  rw [← h, fusedCross_copy]
  by_cases e : u = v
  · subst e; simp
  · simp [e, Ne.symm e]

/-- The fused cable blocks on no wires are the identity. -/
theorem cableBlocks_fused_zero (b c : Fin 0 → F.Pt) : cableBlocks (fun _ : Fin 0 => F.fusedCross) b c = 1 := by
  simp [cableBlocks]

/-- The fused cable blocks on one wire are the blocks of the fused crossing. -/
theorem cableBlocks_fused_one (b c : Fin 1 → F.Pt) :
    cableBlocks (fun _ : Fin 1 => F.fusedCross) b c = passageBlock F.fusedCross (b 0) (c 0) := by
  rw [cableBlocks_succ, cableBlocks_fused_zero, Matrix.mul_one]

/-- **A wire passing two copies of a wire** passes it once, its image copied (the column product of the magic
array). -/
theorem cableBlocks_appendLastCopy_input : ∀ {k : ℕ} (a : Fin (k + 2) → F.Pt) (t : Fin (k + 1) → F.Pt),
    cableBlocks (fun _ : Fin (k + 2) => F.fusedCross) a (appendLastCopy t) =
      if a (Fin.last (k + 1)) = a (Fin.last k).castSucc then
        cableBlocks (fun _ : Fin (k + 1) => F.fusedCross) (Fin.init a) t else 0
  | 0, a, t => by
    rw [cableBlocks_succ, cableBlocks_fused_one, cableBlocks_fused_one]
    have e0 : appendLastCopy t 0 = t 0 := appendLastCopy_zero t
    have e1 : appendLastCopy t (Fin.succ 0) = t 0 := appendLastCopy_last t
    rw [e0, e1, F.fusedCross_magic.columnProduct]
    change (if a 0 = a 1 then _ else 0) = if a 1 = a 0 then passageBlock F.fusedCross (a 0) (t 0) else 0
    by_cases h : a 0 = a 1
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  | k + 1, a, t => by
    rw [cableBlocks_succ, appendLastCopy_zero]
    have ht : (fun i : Fin (k + 2) => appendLastCopy t i.succ) = appendLastCopy (Fin.tail t) :=
      tail_appendLastCopy t
    rw [ht, cableBlocks_appendLastCopy_input (fun i => a i.succ) (Fin.tail t)]
    by_cases h : a (Fin.last (k + 1 + 1)) = a (Fin.last (k + 1)).castSucc
    · have hc : a (Fin.last (k + 1)).succ = a (Fin.last k).castSucc.succ := h
      rw [ite_eq_left hc, ite_eq_left h, cableBlocks_succ (fun _ => F.fusedCross) (Fin.init a) t]
      rfl
    · have hc : ¬ a (Fin.last (k + 1)).succ = a (Fin.last k).castSucc.succ := h
      rw [ite_eq_right hc, ite_eq_right h, Matrix.mul_zero]

/-- **A cable copying the last wire of its image** comes from a cable with equal last two wires (the row product
of the magic array). -/
theorem cableBlocks_appendLastCopy_output : ∀ {k : ℕ} (a : Fin (k + 1) → F.Pt) (t : Fin (k + 2) → F.Pt),
    cableBlocks (fun _ : Fin (k + 2) => F.fusedCross) (appendLastCopy a) t =
      if t (Fin.last (k + 1)) = t (Fin.last k).castSucc then
        cableBlocks (fun _ : Fin (k + 1) => F.fusedCross) a (Fin.init t) else 0
  | 0, a, t => by
    rw [cableBlocks_succ, cableBlocks_fused_one, cableBlocks_fused_one]
    have e0 : appendLastCopy a 0 = a 0 := appendLastCopy_zero a
    have e1 : appendLastCopy a (Fin.succ 0) = a 0 := appendLastCopy_last a
    rw [e0, e1, F.fusedCross_magic.rowProduct]
    change (if t 0 = t 1 then _ else 0) = if t 1 = t 0 then passageBlock F.fusedCross (a 0) (t 0) else 0
    by_cases h : t 0 = t 1
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  | k + 1, a, t => by
    rw [cableBlocks_succ, appendLastCopy_zero]
    have ha : (fun i : Fin (k + 2) => appendLastCopy a i.succ) = appendLastCopy (Fin.tail a) :=
      tail_appendLastCopy a
    rw [ha, cableBlocks_appendLastCopy_output (Fin.tail a) (fun i => t i.succ)]
    by_cases h : t (Fin.last (k + 1 + 1)) = t (Fin.last (k + 1)).castSucc
    · have hc : t (Fin.last (k + 1)).succ = t (Fin.last k).castSucc.succ := h
      rw [ite_eq_left hc, ite_eq_left h, cableBlocks_succ (fun _ => F.fusedCross) a (Fin.init t)]
      rfl
    · have hc : ¬ t (Fin.last (k + 1)).succ = t (Fin.last k).castSucc.succ := h
      rw [ite_eq_right hc, ite_eq_right h, Matrix.mul_zero]

/-! ### The products with copied last wires -/

/-- The fused product on one wire is the coordinate product. -/
theorem fusedMul_one (z x y : Fin 1 → F.Pt) :
    F.fusedMul 1 z (x, y) = if x 0 = z 0 ∧ y 0 = z 0 then 1 else 0 := by
  rw [fusedMul_succ]
  simp only [cableBlocks_fused_zero, fusedMul_zero, Finset.sum_const, Finset.card_univ, Fintype.card_unique,
    one_smul, Matrix.one_apply]
  by_cases hx : x 0 = z 0
  · by_cases hy : y 0 = z 0
    · simp [hx, hy]
    · simp [hx, hy, Ne.symm hy]
  · simp [hx]

/-- A sum over the tuples of one wire. -/
theorem sum_fin_one_tuples {Mo : Type*} [AddCommMonoid Mo] (g : F.Pt → Mo) :
    ∑ a : Fin 1 → F.Pt, g (a 0) = ∑ b : F.Pt, g b :=
  (Equiv.funUnique (Fin 1) F.Pt).sum_comp g

/-- **The product of two tuples with copied last wires**: `m(z; D x, D y) = [z copies its last wire] m(init z; x, y)`
(the COPY of the last wire is multiplicative). -/
theorem fusedMul_appendLastCopy : ∀ (M : ℕ) (z : Fin (M + 2) → F.Pt) (x y : Fin (M + 1) → F.Pt),
    F.fusedMul (M + 2) z (appendLastCopy x, appendLastCopy y) =
      if z (Fin.last (M + 1)) = z (Fin.last M).castSucc then F.fusedMul (M + 1) (Fin.init z) (x, y) else 0
  | 0, z, x, y => by
    rw [fusedMul_succ, appendLastCopy_zero, appendLastCopy_zero]
    have term : ∀ a : Fin 1 → F.Pt,
        cableBlocks (fun _ : Fin 1 => F.fusedCross) a (Fin.tail (appendLastCopy x)) (z 0) (y 0) *
          F.fusedMul 1 (Fin.tail z) (a, Fin.tail (appendLastCopy y)) =
        if a 0 = z 1 ∧ y 0 = z 1 then F.fusedCross (z 0, a 0) (x 0, y 0) else 0 := by
      intro a
      rw [fusedMul_one, cableBlocks_fused_one]
      change F.fusedCross (z 0, a 0) (appendLastCopy x (Fin.last 1), y 0) *
        (if a 0 = z 1 ∧ appendLastCopy y (Fin.last 1) = z 1 then 1 else 0) = _
      rw [appendLastCopy_last, appendLastCopy_last]
      change F.fusedCross (z 0, a 0) (x 0, y 0) * (if a 0 = z 1 ∧ y 0 = z 1 then 1 else 0) = _
      split_ifs <;> simp
    simp only [term]
    rw [F.sum_fin_one_tuples (fun b => if b = z 1 ∧ y 0 = z 1 then F.fusedCross (z 0, b) (x 0, y 0) else 0),
      fusedMul_one]
    change (if x 0 = z 0 then ∑ b : F.Pt, (if b = z 1 ∧ y 0 = z 1 then F.fusedCross (z 0, b) (x 0, y 0) else 0)
        else 0) = if z 1 = z 0 then (if x 0 = z 0 ∧ y 0 = z 0 then 1 else 0) else 0
    simp only [ite_and]
    rw [Finset.sum_ite_eq' Finset.univ (z 1), ite_eq_left (Finset.mem_univ _)]
    by_cases hx : x 0 = z 0
    · by_cases hy : y 0 = z 1
      · rw [ite_eq_left hx, ite_eq_left hy, hx, hy, fusedCross_diag]
        by_cases e : z 0 = z 1
        · rw [ite_eq_left e, ite_eq_left e.symm, ite_eq_left rfl, ite_eq_left e.symm]
        · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
      · rw [ite_eq_left hx, ite_eq_right hy]
        by_cases e : z 1 = z 0
        · rw [ite_eq_left e, ite_eq_left hx, ite_eq_right (fun h => hy (h.trans e.symm))]
        · rw [ite_eq_right e]
    · rw [ite_eq_right hx]
      by_cases e : z 1 = z 0
      · rw [ite_eq_left e, ite_eq_right hx]
      · rw [ite_eq_right e]
  | M + 1, z, x, y => by
    rw [fusedMul_succ, appendLastCopy_zero, appendLastCopy_zero, tail_appendLastCopy, tail_appendLastCopy]
    simp only [cableBlocks_appendLastCopy_input]
    have step : ∀ a : Fin (M + 2) → F.Pt,
        (if a (Fin.last (M + 1)) = a (Fin.last M).castSucc then
            cableBlocks (fun _ : Fin (M + 1) => F.fusedCross) (Fin.init a) (Fin.tail x) else 0) (z 0) (y 0) *
          F.fusedMul (M + 2) (Fin.tail z) (a, appendLastCopy (Fin.tail y)) =
        if a (Fin.last (M + 1)) = a (Fin.last M).castSucc then
          cableBlocks (fun _ : Fin (M + 1) => F.fusedCross) (Fin.init a) (Fin.tail x) (z 0) (y 0) *
            F.fusedMul (M + 2) (Fin.tail z) (a, appendLastCopy (Fin.tail y)) else 0 := by
      intro a
      split_ifs <;> simp
    simp only [step]
    rw [sum_appendLastCopy (fun a => cableBlocks (fun _ : Fin (M + 1) => F.fusedCross) (Fin.init a) (Fin.tail x)
      (z 0) (y 0) * F.fusedMul (M + 2) (Fin.tail z) (a, appendLastCopy (Fin.tail y)))]
    simp only [appendLastCopy_init, fusedMul_appendLastCopy M (Fin.tail z)]
    rw [F.fusedMul_succ (Fin.init z), fin_init_apply_zero, Fin.tail_init_eq_init_tail]
    by_cases hC : z (Fin.last (M + 1 + 1)) = z (Fin.last (M + 1)).castSucc
    · have hC' : Fin.tail z (Fin.last (M + 1)) = Fin.tail z (Fin.last M).castSucc := hC
      simp only [ite_eq_left hC, ite_eq_left hC']
    · have hC' : ¬ Fin.tail z (Fin.last (M + 1)) = Fin.tail z (Fin.last M).castSucc := hC
      simp only [ite_eq_right hC, ite_eq_right hC', mul_zero, Finset.sum_const_zero, ite_self]

/-- **The product into a copied last wire**: `m(D z; x, y) = [x, y copy their last wires] m(z; init x, init y)`
(the adjoint of the COPY of the last wire is multiplicative). -/
theorem fusedMul_appendLastCopy_left : ∀ (M : ℕ) (z : Fin (M + 1) → F.Pt) (x y : Fin (M + 2) → F.Pt),
    F.fusedMul (M + 2) (appendLastCopy z) (x, y) =
      if x (Fin.last (M + 1)) = x (Fin.last M).castSucc ∧ y (Fin.last (M + 1)) = y (Fin.last M).castSucc then
        F.fusedMul (M + 1) z (Fin.init x, Fin.init y) else 0
  | 0, z, x, y => by
    rw [fusedMul_succ, appendLastCopy_zero]
    have term : ∀ a : Fin 1 → F.Pt,
        cableBlocks (fun _ : Fin 1 => F.fusedCross) a (Fin.tail x) (z 0) (y 0) *
          F.fusedMul 1 (Fin.tail (appendLastCopy z)) (a, Fin.tail y) =
        if a 0 = z 0 ∧ y 1 = z 0 then F.fusedCross (z 0, a 0) (x 1, y 0) else 0 := by
      intro a
      rw [fusedMul_one, cableBlocks_fused_one]
      change F.fusedCross (z 0, a 0) (x 1, y 0) *
        (if a 0 = appendLastCopy z (Fin.last 1) ∧ y 1 = appendLastCopy z (Fin.last 1) then 1 else 0) = _
      rw [appendLastCopy_last]
      change F.fusedCross (z 0, a 0) (x 1, y 0) * (if a 0 = z 0 ∧ y 1 = z 0 then 1 else 0) = _
      split_ifs <;> simp
    simp only [term]
    rw [F.sum_fin_one_tuples (fun b => if b = z 0 ∧ y 1 = z 0 then F.fusedCross (z 0, b) (x 1, y 0) else 0),
      fusedMul_one]
    change (if x 0 = z 0 then ∑ b : F.Pt, (if b = z 0 ∧ y 1 = z 0 then F.fusedCross (z 0, b) (x 1, y 0) else 0)
        else 0) = if x 1 = x 0 ∧ y 1 = y 0 then (if x 0 = z 0 ∧ y 0 = z 0 then 1 else 0) else 0
    simp only [ite_and]
    rw [Finset.sum_ite_eq' Finset.univ (z 0), ite_eq_left (Finset.mem_univ _), fusedCross_copy_row]
    simp only [ite_and]
    clear term
    by_cases a : x 0 = z 0
    · rw [a]
      by_cases d : y 0 = z 0
      · rw [d]
        by_cases b : y 1 = z 0 <;> by_cases c : x 1 = z 0 <;> simp [b, c]
      · simp [d]
    · simp [a]
  | M + 1, z, x, y => by
    rw [fusedMul_succ, appendLastCopy_zero, tail_appendLastCopy]
    simp only [fusedMul_appendLastCopy_left M (Fin.tail z)]
    by_cases hY : y (Fin.last (M + 1 + 1)) = y (Fin.last (M + 1)).castSucc
    · have hY' : Fin.tail y (Fin.last (M + 1)) = Fin.tail y (Fin.last M).castSucc := hY
      have hB : ∀ P : Prop, (P ∧ Fin.tail y (Fin.last (M + 1)) = Fin.tail y (Fin.last M).castSucc) ↔ P :=
        fun P => and_iff_left hY'
      have hB' : ∀ P : Prop, (P ∧ y (Fin.last (M + 1 + 1)) = y (Fin.last (M + 1)).castSucc) ↔ P :=
        fun P => and_iff_left hY
      simp only [hB, hB', mul_ite, mul_zero]
      rw [sum_appendLastCopy (fun a => cableBlocks (fun _ : Fin (M + 2) => F.fusedCross) a (Fin.tail x) (z 0)
        (y 0) * F.fusedMul (M + 1) (Fin.tail z) (Fin.init a, Fin.init (Fin.tail y)))]
      simp only [appendLastCopy_init, cableBlocks_appendLastCopy_output]
      rw [F.fusedMul_succ z, fin_init_apply_zero, fin_init_apply_zero, Fin.tail_init_eq_init_tail,
        Fin.tail_init_eq_init_tail]
      by_cases hX : x (Fin.last (M + 1 + 1)) = x (Fin.last (M + 1)).castSucc
      · have hX' : Fin.tail x (Fin.last (M + 1)) = Fin.tail x (Fin.last M).castSucc := hX
        simp only [ite_eq_left hX, ite_eq_left hX']
      · have hX' : ¬ Fin.tail x (Fin.last (M + 1)) = Fin.tail x (Fin.last M).castSucc := hX
        simp only [ite_eq_right hX, ite_eq_right hX', Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
          ite_self]
    · have hY' : ¬ Fin.tail y (Fin.last (M + 1)) = Fin.tail y (Fin.last M).castSucc := hY
      have hB : ∀ P : Prop, (P ∧ Fin.tail y (Fin.last (M + 1)) = Fin.tail y (Fin.last M).castSucc) ↔ False :=
        fun P => ⟨fun h => hY' h.2, False.elim⟩
      have hB' : ∀ P : Prop, (P ∧ y (Fin.last (M + 1 + 1)) = y (Fin.last (M + 1)).castSucc) ↔ False :=
        fun P => ⟨fun h => hY h.2, False.elim⟩
      simp only [hB, hB', ite_false, mul_zero, Finset.sum_const_zero, ite_self]

/-- **The COPY of the last wire is multiplicative**: `D m = m (D ⊗ D)`. -/
theorem copyLastWireMatrix_mul_fusedMul (M : ℕ) :
    copyLastWireMatrix (C := F.Pt) (K := ℂ) (n := M) * F.fusedMul (M + 1) =
      F.fusedMul (M + 2) * (copyLastWireMatrix (C := F.Pt) (K := ℂ) (n := M) ⊗ₖ
        copyLastWireMatrix (C := F.Pt) (K := ℂ) (n := M)) := by
  ext z ⟨x, y⟩
  rw [copyLastWireMatrix_mul, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, copyLastWireMatrix, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (appendLastCopy x), Finset.sum_eq_single (appendLastCopy y)]
  · simp only [ite_true]
    rw [fusedMul_appendLastCopy]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- **The adjoint of the COPY of the last wire is multiplicative**: `Dᴴ m = m (Dᴴ ⊗ Dᴴ)`. -/
theorem copyLastWireMatrix_adjoint_mul_fusedMul (M : ℕ) :
    (copyLastWireMatrix (C := F.Pt) (K := ℂ) (n := M))ᴴ * F.fusedMul (M + 2) =
      F.fusedMul (M + 1) * ((copyLastWireMatrix (C := F.Pt) (K := ℂ) (n := M))ᴴ ⊗ₖ
        (copyLastWireMatrix (C := F.Pt) (K := ℂ) (n := M))ᴴ) := by
  ext z ⟨x, y⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, conjTranspose_apply, copyLastWireMatrix, apply_ite star, star_one, star_zero,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (appendLastCopy z)]
  · rw [ite_eq_left rfl, fusedMul_appendLastCopy_left]
    simp only [appendLastCopy_eq_iff]
    by_cases hx : x (Fin.last (M + 1)) = x (Fin.last M).castSucc <;>
      by_cases hy : y (Fin.last (M + 1)) = y (Fin.last M).castSucc
    · simp only [hx, hy, true_and, and_self, ite_true]
      rw [Finset.sum_eq_single (Fin.init x), Finset.sum_eq_single (Fin.init y)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    all_goals simp [hx, hy]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-! ### Products of exchanges and COPYs -/

omit [Fintype σ] [DecidableEq σ] in
/-- A product of isometries is an isometry. -/
theorem mul_isometry {l m n : Type*} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] [Fintype n]
    {A : Matrix n m ℂ} {B : Matrix m l ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) : (A * B)ᴴ * (A * B) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A B, hA, Matrix.one_mul, hB]

variable {F}

/-- **A product of exchanges and COPYs of the last wire is multiplicative**: `M m = m (M ⊗ M)`. -/
theorem ExchangeCopy.mul_fusedMul {a b : ℕ} {w : Fin (a + 1) → σ} {v : Fin (b + 1) → σ}
    {M : Matrix (Fin (b + 1) → F.Pt) (Fin (a + 1) → F.Pt) ℂ} (h : F.ExchangeCopy w v M) :
    M * F.fusedMul (a + 1) = F.fusedMul (b + 1) * (M ⊗ₖ M) := by
  induction h with
  | exchange π w v hv => exact (F.fusedMul_exchange _ π).symm
  | copy w v hv => exact F.copyLastWireMatrix_mul_fusedMul _
  | comp _ _ ihB ihA =>
    rw [Matrix.mul_assoc, ihB, ← Matrix.mul_assoc, ihA, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]

/-- **The adjoint of a product of exchanges and COPYs of the last wire is multiplicative**: `Mᴴ m = m (Mᴴ ⊗ Mᴴ)`. -/
theorem ExchangeCopy.adjoint_mul_fusedMul {a b : ℕ} {w : Fin (a + 1) → σ} {v : Fin (b + 1) → σ}
    {M : Matrix (Fin (b + 1) → F.Pt) (Fin (a + 1) → F.Pt) ℂ} (h : F.ExchangeCopy w v M) :
    Mᴴ * F.fusedMul (b + 1) = F.fusedMul (a + 1) * (Mᴴ ⊗ₖ Mᴴ) := by
  induction h with
  | exchange π w v hv =>
    rw [fusedExchange_adjoint]
    exact (F.fusedMul_exchange _ π⁻¹).symm
  | copy w v hv => exact F.copyLastWireMatrix_adjoint_mul_fusedMul _
  | comp _ _ ihB ihA =>
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ihA, ← Matrix.mul_assoc, ihB, Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul]

/-- **A product of exchanges and COPYs of the last wire is an isometry.** -/
theorem ExchangeCopy.adjoint_mul_self {a b : ℕ} {w : Fin (a + 1) → σ} {v : Fin (b + 1) → σ}
    {M : Matrix (Fin (b + 1) → F.Pt) (Fin (a + 1) → F.Pt) ℂ} (h : F.ExchangeCopy w v M) : Mᴴ * M = 1 := by
  induction h with
  | exchange π w v hv => rw [fusedExchange_adjoint, ← map_mul, inv_mul_cancel, map_one]
  | copy w v hv => exact copyLastWireMatrix_adjoint_mul
  | comp _ _ ihB ihA => exact mul_isometry ihA ihB

/-! ### On the sectors of the sorts -/

variable (F) in
/-- **The fused product of two tuples of a sector lies in the sector.** -/
theorem sortProjection_mul_fusedMul_sector {N : ℕ} (w : Fin N → σ) :
    F.sortProjection w * F.fusedMul N * (F.sectorMat w ⊗ₖ F.sectorMat w) =
      F.fusedMul N * (F.sectorMat w ⊗ₖ F.sectorMat w) := by
  ext z ⟨x, y⟩
  rw [Matrix.mul_assoc, sortProjection, Matrix.diagonal_mul]
  by_cases hz : ∀ i, (z i).1 = w i
  · rw [ite_eq_left hz, one_mul]
  · rw [ite_eq_right hz, zero_mul]
    symm
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    rw [kroneckerMap_apply]
    by_cases hp : p = F.sectorEmb w x
    · by_cases hq : q = F.sectorEmb w y
      · subst hp hq
        by_contra hne
        have h0 := F.fused_frameMul_ne_zero z _ _ (left_ne_zero_of_mul hne)
        exact hz fun i => (h0.1 i).symm
      · simp [sectorMat, hq]
    · simp [sectorMat, hp]

/-- **Read on the sectors of the sorts, a product of exchanges and COPYs is an algebra map of the frames**:
`Mg m_w = m_v (Mg ⊗ Mg)` for `Mg = S_vᴴ M S_w`. -/
theorem ExchangeCopy.sectorConj_mul_frameMul {a b : ℕ} {w : Fin (a + 1) → σ} {v : Fin (b + 1) → σ}
    {M : Matrix (Fin (b + 1) → F.Pt) (Fin (a + 1) → F.Pt) ℂ} (h : F.ExchangeCopy w v M) :
    ((F.sectorMat v)ᴴ * M * F.sectorMat w) * F.frameMul w =
      F.frameMul v * (((F.sectorMat v)ᴴ * M * F.sectorMat w) ⊗ₖ ((F.sectorMat v)ᴴ * M * F.sectorMat w)) := by
  have hMS : M * F.sectorMat w = F.sectorMat v * ((F.sectorMat v)ᴴ * M * F.sectorMat w) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, F.sectorMat_range, ← h.sector, Matrix.mul_assoc,
      ← F.sectorMat_range w, Matrix.mul_assoc, F.sectorMat_iso, Matrix.mul_one]
  rw [F.frameMul_eq_sectorMat w, F.frameMul_eq_sectorMat v]
  calc (F.sectorMat v)ᴴ * M * F.sectorMat w *
        ((F.sectorMat w)ᴴ * F.fusedMul (a + 1) * (F.sectorMat w ⊗ₖ F.sectorMat w))
      = (F.sectorMat v)ᴴ * M * (F.sortProjection w * F.fusedMul (a + 1) * (F.sectorMat w ⊗ₖ F.sectorMat w)) := by
        rw [← F.sectorMat_range w]; simp only [Matrix.mul_assoc]
    _ = (F.sectorMat v)ᴴ * (M * F.fusedMul (a + 1)) * (F.sectorMat w ⊗ₖ F.sectorMat w) := by
        rw [F.sortProjection_mul_fusedMul_sector w]; simp only [Matrix.mul_assoc]
    _ = (F.sectorMat v)ᴴ * F.fusedMul (b + 1) * ((M * F.sectorMat w) ⊗ₖ (M * F.sectorMat w)) := by
        rw [h.mul_fusedMul, Matrix.mul_kronecker_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hMS, Matrix.mul_kronecker_mul]; simp only [Matrix.mul_assoc]

/-- **Read on the sectors of the sorts, the adjoint of a product of exchanges and COPYs is multiplicative**:
`Mgᴴ m_v = m_w (Mgᴴ ⊗ Mgᴴ)`. -/
theorem ExchangeCopy.sectorConj_adjoint_mul_frameMul {a b : ℕ} {w : Fin (a + 1) → σ} {v : Fin (b + 1) → σ}
    {M : Matrix (Fin (b + 1) → F.Pt) (Fin (a + 1) → F.Pt) ℂ} (h : F.ExchangeCopy w v M) :
    ((F.sectorMat v)ᴴ * M * F.sectorMat w)ᴴ * F.frameMul v =
      F.frameMul w * (((F.sectorMat v)ᴴ * M * F.sectorMat w)ᴴ ⊗ₖ ((F.sectorMat v)ᴴ * M * F.sectorMat w)ᴴ) := by
  have hsec : Mᴴ * F.sortProjection v = F.sortProjection w * Mᴴ := by
    have e := congrArg conjTranspose h.sector
    rw [conjTranspose_mul, conjTranspose_mul, F.sortProjection_adjoint, F.sortProjection_adjoint] at e
    exact e.symm
  have hadj : ((F.sectorMat v)ᴴ * M * F.sectorMat w)ᴴ = (F.sectorMat w)ᴴ * Mᴴ * F.sectorMat v := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hMS : Mᴴ * F.sectorMat v = F.sectorMat w * ((F.sectorMat v)ᴴ * M * F.sectorMat w)ᴴ := by
    rw [hadj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.sectorMat_range, ← hsec, Matrix.mul_assoc,
      ← F.sectorMat_range v, Matrix.mul_assoc, F.sectorMat_iso, Matrix.mul_one]
  rw [F.frameMul_eq_sectorMat w, F.frameMul_eq_sectorMat v]
  calc ((F.sectorMat v)ᴴ * M * F.sectorMat w)ᴴ *
        ((F.sectorMat v)ᴴ * F.fusedMul (b + 1) * (F.sectorMat v ⊗ₖ F.sectorMat v))
      = (F.sectorMat w)ᴴ * Mᴴ * (F.sortProjection v * F.fusedMul (b + 1) * (F.sectorMat v ⊗ₖ F.sectorMat v)) := by
        rw [hadj, ← F.sectorMat_range v]; simp only [Matrix.mul_assoc]
    _ = (F.sectorMat w)ᴴ * (Mᴴ * F.fusedMul (b + 1)) * (F.sectorMat v ⊗ₖ F.sectorMat v) := by
        rw [F.sortProjection_mul_fusedMul_sector v]; simp only [Matrix.mul_assoc]
    _ = (F.sectorMat w)ᴴ * F.fusedMul (a + 1) * ((Mᴴ * F.sectorMat v) ⊗ₖ (Mᴴ * F.sectorMat v)) := by
        rw [h.adjoint_mul_fusedMul, Matrix.mul_kronecker_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hMS, Matrix.mul_kronecker_mul]; simp only [Matrix.mul_assoc]

/-- **Read on the sectors of the sorts, a product of exchanges and COPYs is an isometry.** -/
theorem ExchangeCopy.sectorConj_adjoint_mul_self {a b : ℕ} {w : Fin (a + 1) → σ} {v : Fin (b + 1) → σ}
    {M : Matrix (Fin (b + 1) → F.Pt) (Fin (a + 1) → F.Pt) ℂ} (h : F.ExchangeCopy w v M) :
    ((F.sectorMat v)ᴴ * M * F.sectorMat w)ᴴ * ((F.sectorMat v)ᴴ * M * F.sectorMat w) = 1 := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc (F.sectorMat w)ᴴ * (Mᴴ * F.sectorMat v) * ((F.sectorMat v)ᴴ * M * F.sectorMat w)
      = (F.sectorMat w)ᴴ * Mᴴ * (F.sortProjection v * M) * F.sectorMat w := by
        rw [← F.sectorMat_range v]; simp only [Matrix.mul_assoc]
    _ = (F.sectorMat w)ᴴ * (Mᴴ * M) * (F.sortProjection w * F.sectorMat w) := by
        rw [← h.sector]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [h.adjoint_mul_self, Matrix.mul_one, ← F.sectorMat_range w, Matrix.mul_assoc, F.sectorMat_iso,
          Matrix.mul_one, F.sectorMat_iso]

end CodeFamily

end SymPlGH.Evaluation.Frames
