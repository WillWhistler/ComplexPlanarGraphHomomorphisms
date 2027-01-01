module

public import SymPlGH.Paper.Section15StepsBundlesThetaNumberings

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, group D10: equal labels on two pairs of numbers (Lemma 15.58)

On the list algebra `𝒪 ⊗ 𝒪'` with two numbers of each kind (the sorts `![false, true, false, true]`, the first pair the
numbers of `𝒪`, the second those of `𝒪'`), let `Δ` be the product of the two projections `cp cp*` of the two kinds,
`Δ = ∑_{(a, b)} γ_0(e_a) γ_2(e_a) γ_1(e_b) γ_3(e_b)`: "the two pairs of labels are equal". It is a central idempotent
whose left multiplication is self-adjoint (Lemma 15.58, proof).

* `frameProd_assoc_any`, `frameProd_sum_left`, `frameProd_sum_right`, `frameProd_smul_left`: the frame product is
  associative and bilinear.
* `passageBlock_self_diag`, `passageBlock_cross_transpose`: the blocks of a self-passage that fixes the copying,
  and the transposition symmetry of the blocks of a crossing.
* `equalLabelsL`, `equalLabelsR`, `equalLabels`: `cp cp*` of the rows, of the columns, and their product `Δ`.
* `equalLabels_central`, `equalLabels_idem`, `listLeft_equalLabels_herm`: `Δ` is a central idempotent with self-adjoint
  left multiplication.
* `equalLabels_mul_point`, `listLeft_equalLabels_diag`: `L_Δ` is the diagonal projection onto the tuples whose two pairs
  of labels are equal.
* `pairCopyTup`, `copyIncl`, `copyIncl_isometry`, `listLeft_equalLabels_range`: its range is `𝒪`, embedded by the
  copying, `L_Δ = J J^*`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section FrameAlgebra

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool)

theorem frameProd_eq_mulVec (v w : F.Tup sort → ℂ) :
    F.frameProd sort v w = leftMulM (F.frameMul sort) v *ᵥ w :=
  funext fun z => by rw [frameProd_eq_leftMulM]; rfl

theorem frameProd_assoc_any (a b c : F.Tup sort → ℂ) :
    F.frameProd sort (F.frameProd sort a b) c = F.frameProd sort a (F.frameProd sort b c) := by
  rw [frameProd_eq_mulVec sort (F.frameProd sort a b), leftMulM_frameProd, ← Matrix.mulVec_mulVec,
    ← frameProd_eq_mulVec, ← frameProd_eq_mulVec]

theorem leftMulM_sum_any {ι : Type} (s : Finset ι) (f : ι → F.Tup sort → ℂ) :
    leftMulM (F.frameMul sort) (∑ i ∈ s, f i) = ∑ i ∈ s, leftMulM (F.frameMul sort) (f i) := by
  ext k' k
  simp only [leftMulM, Matrix.of_apply, Matrix.sum_apply, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem frameProd_sum_left {ι : Type} (s : Finset ι) (f : ι → F.Tup sort → ℂ) (g : F.Tup sort → ℂ) :
    F.frameProd sort (∑ i ∈ s, f i) g = ∑ i ∈ s, F.frameProd sort (f i) g := by
  rw [frameProd_eq_mulVec, leftMulM_sum_any, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun i _ => (frameProd_eq_mulVec sort _ _).symm

theorem frameProd_sum_right {ι : Type} (s : Finset ι) (f : F.Tup sort → ℂ) (g : ι → F.Tup sort → ℂ) :
    F.frameProd sort f (∑ i ∈ s, g i) = ∑ i ∈ s, F.frameProd sort f (g i) := by
  rw [frameProd_eq_mulVec, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun i _ => (frameProd_eq_mulVec sort _ _).symm

theorem frameProd_smul_left (r : ℂ) (f g : F.Tup sort → ℂ) :
    F.frameProd sort (r • f) g = r • F.frameProd sort f g := by
  funext z
  simp only [CodeFamily.frameProd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- An element that commutes with two elements commutes with their product. -/
theorem frameProd_comm_mul {x u v : F.Tup sort → ℂ} (hu : F.frameProd sort x u = F.frameProd sort u x)
    (hv : F.frameProd sort x v = F.frameProd sort v x) :
    F.frameProd sort x (F.frameProd sort u v) = F.frameProd sort (F.frameProd sort u v) x := by
  rw [← frameProd_assoc_any, hu, frameProd_assoc_any, hv, frameProd_assoc_any]

theorem frameProd_comm_sum {ι : Type} (s : Finset ι) {x : F.Tup sort → ℂ} {f : ι → F.Tup sort → ℂ}
    (h : ∀ i, F.frameProd sort x (f i) = F.frameProd sort (f i) x) :
    F.frameProd sort x (∑ i ∈ s, f i) = F.frameProd sort (∑ i ∈ s, f i) x := by
  rw [frameProd_sum_left, frameProd_sum_right]
  exact Finset.sum_congr rfl fun i _ => h i

end FrameAlgebra

section Blocks

variable (F : CodeFamily Bool)

/-- **The row of a block of a self-passage at its input label**: `B_{q p}(p, y) = [q = p = y]`, the self-passage fixing
the copying. -/
theorem passageBlock_self_diag (s : Bool) (q p y : F.X s) :
    passageBlock (F.cross s s) q p p y = if q = p ∧ y = p then 1 else 0 := by
  have h := congrFun (congrFun ((F.magic s s).hermitian q p).eq p) y
  rw [conjTranspose_apply] at h
  rw [← h]
  have e := congrFun (congrFun (F.fixesCopy s) (y, q)) p
  simp only [Matrix.mul_apply, copyMatrix, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero] at e
  rw [Finset.sum_eq_single p, Finset.sum_eq_single p] at e
  · change star (F.cross s s (y, q) (p, p)) = _
    simp only [if_true, and_self] at e
    rw [e]
    by_cases h1 : y = p <;> by_cases h2 : q = p <;> simp [h1, h2]
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun c _ => by simp [hb]
  · simp

/-- **The transposition symmetry of the blocks of a crossing.** -/
theorem passageBlock_cross_transpose (u s : Bool) (a b : F.X u) (x y : F.X s) :
    passageBlock (F.cross u s) a b x y = passageBlock (F.cross u s) b a y x := by
  rw [passageBlock_cross_star F u s a b x y]
  have h := congrFun (congrFun ((F.magic u s).hermitian b a).eq y) x
  rw [conjTranspose_apply] at h
  exact h

end Blocks

section EqualLabels

variable {F : CodeFamily Bool}

/-- The sorts of the list algebra `𝒪 ⊗ 𝒪'` with two numbers of each kind: the numbers of `𝒪`, then those of `𝒪'`. -/
abbrev pairPairSort : Fin 4 → Bool := ![false, true, false, true]

local notation "PP" => pairPairSort

theorem frameProd_unit_right_any {N : ℕ} (sort : Fin N → Bool) (η : F.Tup sort → ℂ) :
    F.frameProd sort η (F.frameUnit sort) = η := by
  funext z
  simp only [CodeFamily.frameProd, CodeFamily.frameUnit, mul_one]
  have h : ∀ x, ∑ y, F.frameMul sort z (x, y) * η x = η x * (if z = x then 1 else 0) := fun x => by
    rw [← Finset.sum_mul, F.frame_mul_unit, mul_comm]
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem frameProd_unit_left_any {N : ℕ} (sort : Fin N → Bool) (η : F.Tup sort → ℂ) :
    F.frameProd sort (F.frameUnit sort) η = η := by
  funext z
  simp only [CodeFamily.frameProd, CodeFamily.frameUnit, mul_one]
  rw [Finset.sum_comm]
  have h : ∀ y, ∑ x, F.frameMul sort z (x, y) * η y = η y * (if z = y then 1 else 0) := fun y => by
    rw [← Finset.sum_mul, F.frame_unit_mul, mul_comm]
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem frameProd_add_left_any {N : ℕ} (sort : Fin N → Bool) (u v w : F.Tup sort → ℂ) :
    F.frameProd sort (u + v) w = F.frameProd sort u w + F.frameProd sort v w := by
  funext z
  simp only [CodeFamily.frameProd, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem frameProd_add_right_any {N : ℕ} (sort : Fin N → Bool) (u v w : F.Tup sort → ℂ) :
    F.frameProd sort u (v + w) = F.frameProd sort u v + F.frameProd sort u w := by
  funext z
  simp only [CodeFamily.frameProd, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem frameProd_smul_right_any {N : ℕ} (sort : Fin N → Bool) (r : ℂ) (f g : F.Tup sort → ℂ) :
    F.frameProd sort f (r • g) = r • F.frameProd sort f g := by
  funext z
  simp only [CodeFamily.frameProd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- **An element is central when it commutes with the images of the labels at every number.** -/
theorem frameProd_central_of_gen {N : ℕ} (sort : Fin N → Bool) (c : F.Tup sort → ℂ)
    (h : ∀ k a, F.frameProd sort c (slotPoint F sort k a) = F.frameProd sort (slotPoint F sort k a) c)
    (η : F.Tup sort → ℂ) : F.frameProd sort c η = F.frameProd sort η c := by
  refine frame_induction F sort (fun η => F.frameProd sort c η = F.frameProd sort η c) h ?_ ?_ ?_ ?_ η
  · rw [frameProd_unit_right_any, frameProd_unit_left_any]
  · intro v w hv hw
    rw [frameProd_add_left_any, frameProd_add_right_any, hv, hw]
  · intro r v hv
    rw [frameProd_smul_left, frameProd_smul_right_any, hv]
  · intro v w hv hw
    exact frameProd_comm_mul sort hv hw

/-- **`cp cp*` of the rows**: the labels at the two numbers of the left kind are equal. -/
def equalLabelsL : F.Tup PP → ℂ :=
  ∑ a : F.X (PP 0), F.frameProd PP (slotPoint F PP 0 a) (slotPoint F PP 2 a)

/-- **`cp cp*` of the columns**: the labels at the two numbers of the right kind are equal. -/
def equalLabelsR : F.Tup PP → ℂ :=
  ∑ b : F.X (PP 1), F.frameProd PP (slotPoint F PP 1 b) (slotPoint F PP 3 b)

/-- **`Δ`, the two pairs of labels are equal** (Lemma 15.58). -/
def equalLabels : F.Tup PP → ℂ := F.frameProd PP (equalLabelsL (F := F)) (equalLabelsR (F := F))

/-- A function of the two entries at two numbers, as a combination of the products of their images. -/
theorem two_slot_expand (i j : Fin 4) (hij : i < j) (f : F.X (PP i) → F.X (PP j) → ℂ) :
    (fun z : F.Tup PP => f (z i) (z j)) =
      ∑ c : F.X (PP i), ∑ c' : F.X (PP j), f c c' • F.frameProd PP (slotPoint F PP i c) (slotPoint F PP j c') := by
  funext z
  simp only [FrameChain.frameProd_slotPoints F PP i j hij, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, slotPoint,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (z i)]
  · rw [Finset.sum_eq_single (z j)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun c _ => by simp [Ne.symm hb]
  · simp

theorem ite_and_eq_mul_ite {α : Type} [DecidableEq α] (p q x : α) :
    (if q = p ∧ x = p then (1 : ℂ) else 0) = (if p = x then 1 else 0) * (if q = x then 1 else 0) := by
  by_cases h1 : p = x
  · subst h1; by_cases h2 : q = p <;> simp [h2]
  · have : ¬ (q = p ∧ x = p) := fun h => h1 h.2.symm
    rw [if_neg this, if_neg h1, zero_mul]

theorem equalLabelsL_mul_slot0 (x : F.X (PP 0)) :
    F.frameProd PP (equalLabelsL (F := F)) (slotPoint F PP 0 x) =
      F.frameProd PP (slotPoint F PP 0 x) (slotPoint F PP 2 x) := by
  have e : ∀ a : F.X (PP 0), F.frameProd PP (F.frameProd PP (slotPoint F PP 0 a) (slotPoint F PP 2 a))
      (slotPoint F PP 0 x) =
      fun z => if z 0 = a then passageBlock (F.cross (PP 2) (PP 0)) (z 2) a (z 0) x else 0 := by
    intro a
    rw [frameProd_assoc_any, frameProd_slotPoint_lt F PP 0 2 (by decide) a x, frameProd_slotPoint_zero]
  rw [equalLabelsL, frameProd_sum_left, Finset.sum_congr rfl fun a _ => e a]
  refine Eq.trans ?_ (FrameChain.frameProd_slotPoints F PP 0 2 (by decide) x x).symm
  funext z
  rw [Finset.sum_apply, Finset.sum_eq_single (z 0)]
  · rw [if_pos rfl]
    exact (passageBlock_self_diag F false (z 2) (z 0) x).trans (ite_and_eq_mul_ite (z 0) (z 2) x)
  · intro b _ hb
    exact if_neg (Ne.symm hb)
  · intro h; exact absurd (Finset.mem_univ _) h


theorem ite_and_eq_mul_ite' {α : Type} [DecidableEq α] (p q x : α) :
    (if x = p ∧ q = p then (1 : ℂ) else 0) = (if q = x then 1 else 0) * (if p = x then 1 else 0) := by
  by_cases h1 : p = x
  · subst h1; by_cases h2 : q = p <;> simp [h2]
  · have : ¬ (x = p ∧ q = p) := fun h => h1 h.1.symm
    rw [if_neg this, if_neg h1, mul_zero]

theorem equalLabelsL_mul_slot2 (x : F.X (PP 0)) :
    F.frameProd PP (equalLabelsL (F := F)) (slotPoint F PP 2 x) =
      F.frameProd PP (slotPoint F PP 0 x) (slotPoint F PP 2 x) := by
  have e : ∀ a : F.X (PP 0), F.frameProd PP (F.frameProd PP (slotPoint F PP 0 a) (slotPoint F PP 2 a))
      (slotPoint F PP 2 x) = if a = x then F.frameProd PP (slotPoint F PP 0 a) (slotPoint F PP 2 a) else 0 := by
    intro a
    rw [frameProd_assoc_any, listGamma_mul F PP 2 a x]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · funext z
      simp [CodeFamily.frameProd]
  rw [equalLabelsL, frameProd_sum_left, Finset.sum_congr rfl fun a _ => e a, Finset.sum_ite_eq']
  exact if_pos (Finset.mem_univ _)

theorem slot0_mul_equalLabelsL (x : F.X (PP 0)) :
    F.frameProd PP (slotPoint F PP 0 x) (equalLabelsL (F := F)) =
      F.frameProd PP (slotPoint F PP 0 x) (slotPoint F PP 2 x) := by
  have e : ∀ a : F.X (PP 0), F.frameProd PP (slotPoint F PP 0 x)
      (F.frameProd PP (slotPoint F PP 0 a) (slotPoint F PP 2 a)) =
      if x = a then F.frameProd PP (slotPoint F PP 0 x) (slotPoint F PP 2 a) else 0 := by
    intro a
    rw [← frameProd_assoc_any, listGamma_mul F PP 0 x a]
    by_cases h : x = a
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      funext z
      simp [CodeFamily.frameProd]
  rw [equalLabelsL, frameProd_sum_right, Finset.sum_congr rfl fun a _ => e a, Finset.sum_ite_eq]
  exact if_pos (Finset.mem_univ _)

theorem slot2_mul_equalLabelsL (x : F.X (PP 0)) :
    F.frameProd PP (slotPoint F PP 2 x) (equalLabelsL (F := F)) =
      F.frameProd PP (slotPoint F PP 0 x) (slotPoint F PP 2 x) := by
  have e : ∀ a : F.X (PP 0), F.frameProd PP (slotPoint F PP 2 x)
      (F.frameProd PP (slotPoint F PP 0 a) (slotPoint F PP 2 a)) =
      ∑ c : F.X (PP 0), passageBlock (F.cross (PP 2) (PP 0)) a x c a •
        F.frameProd PP (slotPoint F PP 0 c) (slotPoint F PP 2 a) := by
    intro a
    rw [← frameProd_assoc_any, frameProd_slotPoint_lt F PP 0 2 (by decide) x a,
      two_slot_expand 0 2 (by decide) (fun c c' => passageBlock (F.cross (PP 2) (PP 0)) c' x c a),
      frameProd_sum_left]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [frameProd_sum_left]
    simp only [frameProd_smul_left, frameProd_assoc_any]
    refine (Finset.sum_eq_single a ?_ ?_).trans ?_
    · intro b _ hb
      rw [listGamma_mul F PP 2 b a]
      split_ifs with h
      · exact absurd h hb
      · have : F.frameProd PP (slotPoint F PP 0 c) 0 = 0 := by
          funext z; simp [CodeFamily.frameProd]
        rw [this, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
    · rw [listGamma_mul F PP 2 a a]
      split_ifs with h
      · rfl
      · exact absurd rfl h
  rw [equalLabelsL, frameProd_sum_right, Finset.sum_congr rfl fun a _ => e a]
  refine Eq.trans ?_ (FrameChain.frameProd_slotPoints F PP 0 2 (by decide) x x).symm
  funext z
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hI : ∀ (c : F.X (PP 0)) (a : F.X (PP 0)),
      F.frameProd PP (slotPoint F PP 0 c) (slotPoint F PP 2 a) z =
        slotPoint F PP 0 c z * slotPoint F PP 2 a z := fun c a =>
    congrFun (FrameChain.frameProd_slotPoints F PP 0 2 (by decide) c a) z
  simp only [hI]
  refine (Finset.sum_eq_single (z 2) ?_ ?_).trans ?_
  · intro b _ hb
    refine Finset.sum_eq_zero fun c _ => ?_
    have : slotPoint F PP 2 b z = 0 := if_neg fun h => hb h.symm
    rw [this, mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
  · refine (Finset.sum_eq_single (z 0) ?_ ?_).trans ?_
    · intro b _ hb
      have : slotPoint F PP 0 b z = 0 := if_neg fun h => hb h.symm
      rw [this, zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
    · have h0 : slotPoint F PP 0 (z 0) z = 1 := if_pos rfl
      have h2 : slotPoint F PP 2 (z 2) z = 1 := if_pos rfl
      rw [h0, h2, one_mul, mul_one]
      refine (passageBlock_cross_transpose F (PP 2) (PP 0) (z 2) x (z 0) (z 2)).trans ?_
      exact (passageBlock_self_diag F false x (z 2) (z 0)).trans (ite_and_eq_mul_ite' (z 2) (z 0) x)

/-- **The left multiplication by a label at the first number of the right kind is diagonal**, the codes of the two
kinds passing each other by the exchange. -/
theorem leftMulM_slotPoint_one (hM : MixedLiteral F) (b : F.X (PP 1)) (z y : F.Tup PP) :
    leftMulM (F.frameMul PP) (slotPoint F PP 1 b) z y = if z = y ∧ z 1 = b then 1 else 0 := by
  simp only [leftMulM, Matrix.of_apply]
  rw [F.sum_tup_succ PP]
  simp only [F.frameMul_succ PP, Fin.cons_zero, Fin.tail_cons]
  rw [Finset.sum_eq_single (z 0)]
  · simp only [if_true]
    have hs : ∀ a' : F.Tup (fun i : Fin 3 => PP i.succ),
        ∑ t : F.Tup (fun i : Fin 3 => PP i.succ), (if t 0 = b then (1 : ℂ) else 0) • F.headCross PP a' t =
          passageBlock (F.cross (PP 1) (PP 0)) (a' 0) b :=
      fun a' => sum_cableBlocks_input (fun i : Fin 3 => F.cross (PP i.succ) (PP 0))
        (fun i a => (F.magic _ _).rowSum a) 0 a' b
    have e : ∀ t : F.Tup (fun i : Fin 3 => PP i.succ),
        (∑ a', F.headCross PP a' t (z 0) (y 0) * F.frameMul (fun i : Fin 3 => PP i.succ) (Fin.tail z) (a', Fin.tail y)) *
          slotPoint F PP 1 b (Fin.cons (z 0) t) =
        ∑ a', (if t 0 = b then (1 : ℂ) else 0) * F.headCross PP a' t (z 0) (y 0) *
          F.frameMul (fun i : Fin 3 => PP i.succ) (Fin.tail z) (a', Fin.tail y) := by
      intro t
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a' _ => ?_
      change _ * (if t 0 = b then (1 : ℂ) else 0) = _
      ring
    rw [Finset.sum_congr rfl fun t _ => e t, Finset.sum_comm]
    have e2 : ∀ a' : F.Tup (fun i : Fin 3 => PP i.succ),
        ∑ t, (if t 0 = b then (1 : ℂ) else 0) * F.headCross PP a' t (z 0) (y 0) *
          F.frameMul (fun i : Fin 3 => PP i.succ) (Fin.tail z) (a', Fin.tail y) =
        (if a' 0 = b then 1 else 0) * (if z 0 = y 0 then 1 else 0) *
          F.frameMul (fun i : Fin 3 => PP i.succ) (Fin.tail z) (a', Fin.tail y) := by
      intro a'
      rw [← Finset.sum_mul]
      congr 1
      have h := congrFun (congrFun (hs a') (z 0)) (y 0)
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
      rw [h, hM (PP 1) (PP 0) (by decide) (a' 0) b]
      by_cases h1 : a' 0 = b
      · rw [if_pos h1, if_pos h1, Matrix.one_apply, one_mul]
      · rw [if_neg h1, if_neg h1, Matrix.zero_apply, zero_mul]
    rw [Finset.sum_congr rfl fun a' _ => e2 a']
    have e3 := leftMulM_slotPoint_zero F (fun i : Fin 3 => PP i.succ) b (Fin.tail z) (Fin.tail y)
    simp only [leftMulM, Matrix.of_apply, slotPoint] at e3
    have e4 : ∑ a' : F.Tup (fun i : Fin 3 => PP i.succ), (if a' 0 = b then (1 : ℂ) else 0) *
        (if z 0 = y 0 then 1 else 0) * F.frameMul (fun i : Fin 3 => PP i.succ) (Fin.tail z) (a', Fin.tail y) =
        (if z 0 = y 0 then 1 else 0) * (if Fin.tail z = Fin.tail y ∧ Fin.tail z 0 = b then 1 else 0) := by
      rw [← e3, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a' _ => by ring
    rw [e4]
    by_cases h0 : z 0 = y 0
    · rw [if_pos h0, one_mul]
      by_cases ht : Fin.tail z = Fin.tail y
      · have hzy : z = y := (F.tup_eq_iff PP z y).2 ⟨h0, ht⟩
        subst hzy
        by_cases hb : z 1 = b
        · rw [if_pos ⟨rfl, hb⟩, if_pos ⟨rfl, hb⟩]
        · rw [if_neg fun h => hb h.2, if_neg fun h => hb h.2]
      · rw [if_neg (show ¬ (Fin.tail z = Fin.tail y ∧ Fin.tail z 0 = b) from fun h => ht h.1),
          if_neg (show ¬ (z = y ∧ z 1 = b) from fun h => ht (h.1 ▸ rfl))]
    · rw [if_neg h0, zero_mul, if_neg (show ¬ (z = y ∧ z 1 = b) from fun h => h0 (h.1 ▸ rfl))]
  · intro c _ hc
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with h
    · exact absurd h hc
    · rw [zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem frameProd_slotPoint_one (hM : MixedLiteral F) (b : F.X (PP 1)) (w : F.Tup PP → ℂ) :
    F.frameProd PP (slotPoint F PP 1 b) w = fun z => if z 1 = b then w z else 0 := by
  funext z
  rw [frameProd_eq_leftMulM]
  simp only [leftMulM_slotPoint_one hM, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single z]
  · by_cases h : z 1 = b
    · rw [if_pos ⟨rfl, h⟩, if_pos h]
    · rw [if_neg (fun h' => h h'.2), if_neg h]
  · intro y _ hy
    exact if_neg fun h => hy h.1.symm
  · intro h; exact absurd (Finset.mem_univ _) h

theorem equalLabelsR_mul_slot1 (hM : MixedLiteral F) (x : F.X (PP 1)) :
    F.frameProd PP (equalLabelsR (F := F)) (slotPoint F PP 1 x) =
      F.frameProd PP (slotPoint F PP 1 x) (slotPoint F PP 3 x) := by
  have e : ∀ a : F.X (PP 1), F.frameProd PP (F.frameProd PP (slotPoint F PP 1 a) (slotPoint F PP 3 a))
      (slotPoint F PP 1 x) =
      fun z => if z 1 = a then passageBlock (F.cross (PP 3) (PP 1)) (z 3) a (z 1) x else 0 := by
    intro a
    rw [frameProd_assoc_any, frameProd_slotPoint_lt F PP 1 3 (by decide) a x, frameProd_slotPoint_one hM]
  rw [equalLabelsR, frameProd_sum_left, Finset.sum_congr rfl fun a _ => e a]
  refine Eq.trans ?_ (FrameChain.frameProd_slotPoints F PP 1 3 (by decide) x x).symm
  funext z
  rw [Finset.sum_apply, Finset.sum_eq_single (z 1)]
  · rw [if_pos rfl]
    exact (passageBlock_self_diag F true (z 3) (z 1) x).trans (ite_and_eq_mul_ite (z 1) (z 3) x)
  · intro b _ hb
    exact if_neg (Ne.symm hb)
  · intro h; exact absurd (Finset.mem_univ _) h


theorem equalLabelsR_mul_slot3 (x : F.X (PP 1)) :
    F.frameProd PP (equalLabelsR (F := F)) (slotPoint F PP 3 x) =
      F.frameProd PP (slotPoint F PP 1 x) (slotPoint F PP 3 x) := by
  have e : ∀ a : F.X (PP 1), F.frameProd PP (F.frameProd PP (slotPoint F PP 1 a) (slotPoint F PP 3 a))
      (slotPoint F PP 3 x) = if a = x then F.frameProd PP (slotPoint F PP 1 a) (slotPoint F PP 3 a) else 0 := by
    intro a
    rw [frameProd_assoc_any, listGamma_mul F PP 3 a x]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · funext z
      simp [CodeFamily.frameProd]
  rw [equalLabelsR, frameProd_sum_left, Finset.sum_congr rfl fun a _ => e a, Finset.sum_ite_eq']
  exact if_pos (Finset.mem_univ _)

theorem slot1_mul_equalLabelsR (x : F.X (PP 1)) :
    F.frameProd PP (slotPoint F PP 1 x) (equalLabelsR (F := F)) =
      F.frameProd PP (slotPoint F PP 1 x) (slotPoint F PP 3 x) := by
  have e : ∀ a : F.X (PP 1), F.frameProd PP (slotPoint F PP 1 x)
      (F.frameProd PP (slotPoint F PP 1 a) (slotPoint F PP 3 a)) =
      if x = a then F.frameProd PP (slotPoint F PP 1 x) (slotPoint F PP 3 a) else 0 := by
    intro a
    rw [← frameProd_assoc_any, listGamma_mul F PP 1 x a]
    by_cases h : x = a
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      funext z
      simp [CodeFamily.frameProd]
  rw [equalLabelsR, frameProd_sum_right, Finset.sum_congr rfl fun a _ => e a, Finset.sum_ite_eq]
  exact if_pos (Finset.mem_univ _)

theorem slot3_mul_equalLabelsR (x : F.X (PP 1)) :
    F.frameProd PP (slotPoint F PP 3 x) (equalLabelsR (F := F)) =
      F.frameProd PP (slotPoint F PP 1 x) (slotPoint F PP 3 x) := by
  have e : ∀ a : F.X (PP 1), F.frameProd PP (slotPoint F PP 3 x)
      (F.frameProd PP (slotPoint F PP 1 a) (slotPoint F PP 3 a)) =
      ∑ c : F.X (PP 1), passageBlock (F.cross (PP 3) (PP 1)) a x c a •
        F.frameProd PP (slotPoint F PP 1 c) (slotPoint F PP 3 a) := by
    intro a
    rw [← frameProd_assoc_any, frameProd_slotPoint_lt F PP 1 3 (by decide) x a,
      two_slot_expand 1 3 (by decide) (fun c c' => passageBlock (F.cross (PP 3) (PP 1)) c' x c a),
      frameProd_sum_left]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [frameProd_sum_left]
    simp only [frameProd_smul_left, frameProd_assoc_any]
    refine (Finset.sum_eq_single a ?_ ?_).trans ?_
    · intro b _ hb
      rw [listGamma_mul F PP 3 b a]
      split_ifs with h
      · exact absurd h hb
      · have : F.frameProd PP (slotPoint F PP 1 c) 0 = 0 := by
          funext z; simp [CodeFamily.frameProd]
        rw [this, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
    · rw [listGamma_mul F PP 3 a a]
      split_ifs with h
      · rfl
      · exact absurd rfl h
  rw [equalLabelsR, frameProd_sum_right, Finset.sum_congr rfl fun a _ => e a]
  refine Eq.trans ?_ (FrameChain.frameProd_slotPoints F PP 1 3 (by decide) x x).symm
  funext z
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hI : ∀ (c : F.X (PP 1)) (a : F.X (PP 1)),
      F.frameProd PP (slotPoint F PP 1 c) (slotPoint F PP 3 a) z =
        slotPoint F PP 1 c z * slotPoint F PP 3 a z := fun c a =>
    congrFun (FrameChain.frameProd_slotPoints F PP 1 3 (by decide) c a) z
  simp only [hI]
  refine (Finset.sum_eq_single (z 3) ?_ ?_).trans ?_
  · intro b _ hb
    refine Finset.sum_eq_zero fun c _ => ?_
    have : slotPoint F PP 3 b z = 0 := if_neg fun h => hb h.symm
    rw [this, mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
  · refine (Finset.sum_eq_single (z 1) ?_ ?_).trans ?_
    · intro b _ hb
      have : slotPoint F PP 1 b z = 0 := if_neg fun h => hb h.symm
      rw [this, zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
    · have h0 : slotPoint F PP 1 (z 1) z = 1 := if_pos rfl
      have h2 : slotPoint F PP 3 (z 3) z = 1 := if_pos rfl
      rw [h0, h2, one_mul, mul_one]
      refine (passageBlock_cross_transpose F (PP 3) (PP 1) (z 3) x (z 1) (z 3)).trans ?_
      exact (passageBlock_self_diag F true x (z 3) (z 1)).trans (ite_and_eq_mul_ite' (z 3) (z 1) x)


theorem slot_comm_equalLabelsL (hM : MixedLiteral F) (k : Fin 4) (hk : PP k = true) (x : F.X (PP k)) :
    F.frameProd PP (equalLabelsL (F := F)) (slotPoint F PP k x) =
      F.frameProd PP (slotPoint F PP k x) (equalLabelsL (F := F)) := by
  refine (frameProd_comm_sum PP Finset.univ fun a => ?_).symm
  refine frameProd_comm_mul PP ?_ ?_
  · exact slotPoint_comm_mixed hM PP k 0 (by rw [hk]; decide) x a
  · exact slotPoint_comm_mixed hM PP k 2 (by rw [hk]; decide) x a

theorem slot_comm_equalLabelsR (hM : MixedLiteral F) (k : Fin 4) (hk : PP k = false) (x : F.X (PP k)) :
    F.frameProd PP (equalLabelsR (F := F)) (slotPoint F PP k x) =
      F.frameProd PP (slotPoint F PP k x) (equalLabelsR (F := F)) := by
  refine (frameProd_comm_sum PP Finset.univ fun a => ?_).symm
  refine frameProd_comm_mul PP ?_ ?_
  · exact slotPoint_comm_mixed hM PP k 1 (by rw [hk]; decide) x a
  · exact slotPoint_comm_mixed hM PP k 3 (by rw [hk]; decide) x a

/-- **`cp cp*` of the rows is central.** -/
theorem equalLabelsL_central (hM : MixedLiteral F) (η : F.Tup PP → ℂ) :
    F.frameProd PP (equalLabelsL (F := F)) η = F.frameProd PP η (equalLabelsL (F := F)) := by
  refine frameProd_central_of_gen PP _ (fun k x => ?_) η
  fin_cases k
  · exact (equalLabelsL_mul_slot0 x).trans (slot0_mul_equalLabelsL x).symm
  · exact slot_comm_equalLabelsL hM 1 rfl x
  · exact (equalLabelsL_mul_slot2 x).trans (slot2_mul_equalLabelsL x).symm
  · exact slot_comm_equalLabelsL hM 3 rfl x

/-- **`cp cp*` of the columns is central.** -/
theorem equalLabelsR_central (hM : MixedLiteral F) (η : F.Tup PP → ℂ) :
    F.frameProd PP (equalLabelsR (F := F)) η = F.frameProd PP η (equalLabelsR (F := F)) := by
  refine frameProd_central_of_gen PP _ (fun k x => ?_) η
  fin_cases k
  · exact slot_comm_equalLabelsR hM 0 rfl x
  · exact (equalLabelsR_mul_slot1 hM x).trans (slot1_mul_equalLabelsR x).symm
  · exact slot_comm_equalLabelsR hM 2 rfl x
  · exact (equalLabelsR_mul_slot3 x).trans (slot3_mul_equalLabelsR x).symm

/-- **`Δ` is central** (Lemma 15.58). -/
theorem equalLabels_central (hM : MixedLiteral F) (η : F.Tup PP → ℂ) :
    F.frameProd PP (equalLabels (F := F)) η = F.frameProd PP η (equalLabels (F := F)) := by
  rw [equalLabels, frameProd_assoc_any, equalLabelsR_central hM, ← frameProd_assoc_any, equalLabelsL_central hM,
    frameProd_assoc_any]

theorem equalLabelsL_idem :
    F.frameProd PP (equalLabelsL (F := F)) (equalLabelsL (F := F)) = equalLabelsL (F := F) := by
  rw [show F.frameProd PP (equalLabelsL (F := F)) (equalLabelsL (F := F)) = ∑ a : F.X (PP 0),
      F.frameProd PP (F.frameProd PP (slotPoint F PP 0 a) (slotPoint F PP 2 a)) (equalLabelsL (F := F)) from
    frameProd_sum_left PP Finset.univ _ _]
  refine (Finset.sum_congr rfl fun a _ => ?_).trans rfl
  rw [frameProd_assoc_any, slot2_mul_equalLabelsL, ← frameProd_assoc_any, listGamma_mul F PP 0 a a, if_pos rfl]

theorem equalLabelsR_idem :
    F.frameProd PP (equalLabelsR (F := F)) (equalLabelsR (F := F)) = equalLabelsR (F := F) := by
  rw [show F.frameProd PP (equalLabelsR (F := F)) (equalLabelsR (F := F)) = ∑ a : F.X (PP 1),
      F.frameProd PP (F.frameProd PP (slotPoint F PP 1 a) (slotPoint F PP 3 a)) (equalLabelsR (F := F)) from
    frameProd_sum_left PP Finset.univ _ _]
  refine (Finset.sum_congr rfl fun a _ => ?_).trans rfl
  rw [frameProd_assoc_any, slot3_mul_equalLabelsR, ← frameProd_assoc_any, listGamma_mul F PP 1 a a, if_pos rfl]

/-- **`Δ` is an idempotent** (Lemma 15.58). -/
theorem equalLabels_idem (hM : MixedLiteral F) :
    F.frameProd PP (equalLabels (F := F)) (equalLabels (F := F)) = equalLabels (F := F) := by
  rw [equalLabels, frameProd_assoc_any, ← frameProd_assoc_any PP (equalLabelsR (F := F)),
    equalLabelsR_central hM (equalLabelsL (F := F)), frameProd_assoc_any, equalLabelsR_idem,
    ← frameProd_assoc_any, equalLabelsL_idem]

theorem ite_and_one (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ∧ Q then (1 : ℂ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem passageBlock_self_col (s : Bool) (q p y : F.X s) :
    passageBlock (F.cross s s) q p y p = if y = p ∧ q = p then 1 else 0 := by
  have e := congrFun (congrFun (F.fixesCopy s) (y, q)) p
  simp only [Matrix.mul_apply, copyMatrix, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero] at e
  rw [Finset.sum_eq_single p, Finset.sum_eq_single p] at e
  · simp only [if_true, and_self] at e
    exact e
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun c _ => by simp [hb]
  · simp

theorem listRight_equalLabelsL_herm :
    (listRight F PP (equalLabelsL (F := F)))ᴴ = listRight F PP (equalLabelsL (F := F)) := by
  have hs : ∀ a : F.X (PP 0), F.frameProd PP (slotPoint F PP 2 a) (slotPoint F PP 0 a) =
      F.frameProd PP (slotPoint F PP 0 a) (slotPoint F PP 2 a) := by
    intro a
    rw [frameProd_slotPoint_lt F PP 0 2 (by decide) a a]
    refine Eq.trans ?_ (FrameChain.frameProd_slotPoints F PP 0 2 (by decide) a a).symm
    funext z
    exact (passageBlock_self_col (F := F) false (z 2) a (z 0)).trans (@ite_and_one (z 0 = a) (z 2 = a) (F.decEq _ (z 0) a) (F.decEq _ (z 2) a))
  have hR : listRight F PP (equalLabelsL (F := F)) = ∑ a : F.X (PP 0),
      listRight F PP (slotPoint F PP 2 a) * listRight F PP (slotPoint F PP 0 a) := by
    rw [equalLabelsL, listRight, rightMulM_sum]
    exact Finset.sum_congr rfl fun a _ => listRight_mul F PP _ _
  rw [hR, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_mul, listRight_slotPoint_herm F PP 0 a]
  refine (congrArg (fun M => listRight F PP (slotPoint F PP 0 a) * M) (listRight_slotPoint_herm F PP 2 a)).trans ?_
  exact (listRight_mul F PP _ _).symm.trans ((congrArg _ (hs a)).trans (listRight_mul F PP _ _))

theorem listRight_equalLabelsR_herm :
    (listRight F PP (equalLabelsR (F := F)))ᴴ = listRight F PP (equalLabelsR (F := F)) := by
  have hs : ∀ a : F.X (PP 1), F.frameProd PP (slotPoint F PP 3 a) (slotPoint F PP 1 a) =
      F.frameProd PP (slotPoint F PP 1 a) (slotPoint F PP 3 a) := by
    intro a
    rw [frameProd_slotPoint_lt F PP 1 3 (by decide) a a]
    refine Eq.trans ?_ (FrameChain.frameProd_slotPoints F PP 1 3 (by decide) a a).symm
    funext z
    exact (passageBlock_self_col (F := F) true (z 3) a (z 1)).trans (@ite_and_one (z 1 = a) (z 3 = a) (F.decEq _ (z 1) a) (F.decEq _ (z 3) a))
  have hR : listRight F PP (equalLabelsR (F := F)) = ∑ a : F.X (PP 1),
      listRight F PP (slotPoint F PP 3 a) * listRight F PP (slotPoint F PP 1 a) := by
    rw [equalLabelsR, listRight, rightMulM_sum]
    exact Finset.sum_congr rfl fun a _ => listRight_mul F PP _ _
  rw [hR, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_mul, listRight_slotPoint_herm F PP 1 a]
  refine (congrArg (fun M => listRight F PP (slotPoint F PP 1 a) * M) (listRight_slotPoint_herm F PP 3 a)).trans ?_
  exact (listRight_mul F PP _ _).symm.trans ((congrArg _ (hs a)).trans (listRight_mul F PP _ _))

/-- **The left multiplication by `Δ` is its right multiplication**, `Δ` being central. -/
theorem listLeft_equalLabels_eq (hM : MixedLiteral F) :
    listLeft F PP (equalLabels (F := F)) = listRight F PP (equalLabels (F := F)) := by
  refine leftMulM_eq_rightMulM _ _ fun k b => ?_
  have h := congrFun (equalLabels_central hM (fun y => if y = b then 1 else 0)) k
  simp only [CodeFamily.frameProd, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [Finset.sum_comm] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  exact h

/-- **The left multiplication by `Δ` is self-adjoint** (Lemma 15.58). -/
theorem listLeft_equalLabels_herm (hM : MixedLiteral F) :
    (listLeft F PP (equalLabels (F := F)))ᴴ = listLeft F PP (equalLabels (F := F)) := by
  rw [listLeft_equalLabels_eq hM, equalLabels, listRight_mul, Matrix.conjTranspose_mul,
    listRight_equalLabelsL_herm, listRight_equalLabelsR_herm, ← listRight_mul, ← listRight_mul,
    equalLabelsL_central hM]


theorem slotPoint_mul_same {N : ℕ} (sort : Fin N → Bool) (k : Fin N) (a b : F.X (sort k)) :
    F.frameProd sort (slotPoint F sort k a) (slotPoint F sort k b) = (if a = b then (1 : ℂ) else 0) • slotPoint F sort k b := by
  rw [listGamma_mul F sort k a b]
  by_cases h : a = b
  · subst h; rw [if_pos rfl, if_pos rfl, one_smul]
  · rw [if_neg h, if_neg h, zero_smul]

/-- The tuple of `𝒪 ⊗ 𝒪'` that repeats a tuple of `𝒪`. -/
def pairCopyTup (q : F.Tup bundleSort) : F.Tup PP
  | ⟨0, _⟩ => q 0
  | ⟨1, _⟩ => q 1
  | ⟨2, _⟩ => q 0
  | ⟨3, _⟩ => q 1

/-- **The indicator of a tuple is the ordered product of the images of its entries.** -/
theorem point_eq_slotPoints (hM : MixedLiteral F) (w : F.Tup PP) :
    (fun z => if z = w then (1 : ℂ) else 0) = F.frameProd PP (slotPoint F PP 0 (w 0))
      (F.frameProd PP (slotPoint F PP 1 (w 1)) (F.frameProd PP (slotPoint F PP 2 (w 2)) (slotPoint F PP 3 (w 3)))) := by
  rw [FrameChain.frameProd_slotPoints F PP 2 3 (by decide), frameProd_slotPoint_one hM, frameProd_slotPoint_zero]
  funext z
  by_cases h : z = w
  · subst h
    simp only [slotPoint]
    simp only [if_true, one_mul]
  · rw [if_neg h]
    have : ¬ (z 0 = w 0 ∧ z 1 = w 1 ∧ z 2 = w 2 ∧ z 3 = w 3) := by
      rintro ⟨h0, h1, h2, h3⟩
      exact h (funext fun i => by fin_cases i <;> assumption)
    by_cases h0 : z 0 = w 0
    · rw [if_pos h0]
      by_cases h1 : z 1 = w 1
      · rw [if_pos h1]
        simp only [slotPoint]
        by_cases h2 : z 2 = w 2
        · have h3 : ¬ z 3 = w 3 := fun h3 => this ⟨h0, h1, h2, h3⟩
          rw [if_pos h2, if_neg h3, mul_zero]
        · rw [if_neg h2, zero_mul]
      · rw [if_neg h1]
    · rw [if_neg h0]


theorem slotPoint_mul_slot2 (w : F.Tup PP) :
    F.frameProd PP (slotPoint F PP 2 (w 0)) (slotPoint F PP 2 (w 2)) = slotPoint F PP 2 (w 0) w • slotPoint F PP 2 (w 2) := by
  rw [listGamma_mul F PP 2 (w 0) (w 2)]
  by_cases h : w 2 = w 0
  · rw [if_pos h.symm]
    have hv : slotPoint F PP 2 (w 0) w = 1 := if_pos h
    rw [hv, one_smul, h]
  · rw [if_neg (fun h' => h h'.symm)]
    have hv : slotPoint F PP 2 (w 0) w = 0 := if_neg h
    rw [hv, zero_smul]

theorem slotPoint_mul_slot3 (w : F.Tup PP) :
    F.frameProd PP (slotPoint F PP 3 (w 1)) (slotPoint F PP 3 (w 3)) = slotPoint F PP 3 (w 1) w • slotPoint F PP 3 (w 3) := by
  rw [listGamma_mul F PP 3 (w 1) (w 3)]
  by_cases h : w 3 = w 1
  · rw [if_pos h.symm]
    have hv : slotPoint F PP 3 (w 1) w = 1 := if_pos h
    rw [hv, one_smul, h]
  · rw [if_neg (fun h' => h h'.symm)]
    have hv : slotPoint F PP 3 (w 1) w = 0 := if_neg h
    rw [hv, zero_smul]

theorem equalLabelsR_mul_point (hM : MixedLiteral F) (w : F.Tup PP) :
    F.frameProd PP (equalLabelsR (F := F)) (fun z => if z = w then 1 else 0) =
      slotPoint F PP 3 (w 1) w • (fun z => if z = w then (1 : ℂ) else 0) := by
  rw [point_eq_slotPoints hM w, ← frameProd_assoc_any, equalLabelsR_central hM, frameProd_assoc_any,
    ← frameProd_assoc_any PP (equalLabelsR (F := F)), equalLabelsR_mul_slot1 hM, frameProd_assoc_any,
    ← frameProd_assoc_any PP (slotPoint F PP 3 (w 1)), ← slotPoint_comm_mixed hM PP 2 3 (by decide) (w 2) (w 1),
    frameProd_assoc_any, slotPoint_mul_slot3, frameProd_smul_right_any, frameProd_smul_right_any,
    frameProd_smul_right_any]

theorem equalLabelsL_mul_point (hM : MixedLiteral F) (w : F.Tup PP) :
    F.frameProd PP (equalLabelsL (F := F)) (fun z => if z = w then 1 else 0) =
      slotPoint F PP 2 (w 0) w • (fun z => if z = w then (1 : ℂ) else 0) := by
  rw [point_eq_slotPoints hM w, ← frameProd_assoc_any, equalLabelsL_mul_slot0, frameProd_assoc_any,
    ← frameProd_assoc_any PP (slotPoint F PP 2 (w 0)), ← slotPoint_comm_mixed hM PP 1 2 (by decide) (w 1) (w 0),
    frameProd_assoc_any, ← frameProd_assoc_any PP (slotPoint F PP 2 (w 0)), slotPoint_mul_slot2,
    frameProd_smul_left, frameProd_smul_right_any, frameProd_smul_right_any]

/-- **`Δ` times the indicator of a tuple**: the indicator, times `1` or `0` as the two pairs of labels of the tuple
are equal or not. -/
theorem equalLabels_mul_point (hM : MixedLiteral F) (w : F.Tup PP) :
    F.frameProd PP (equalLabels (F := F)) (fun z => if z = w then 1 else 0) =
      (slotPoint F PP 2 (w 0) w * slotPoint F PP 3 (w 1) w) • (fun z => if z = w then (1 : ℂ) else 0) := by
  rw [equalLabels, frameProd_assoc_any, equalLabelsR_mul_point hM, frameProd_smul_right_any,
    equalLabelsL_mul_point hM, smul_smul, mul_comm]

/-- **The left multiplication by `Δ` is diagonal**: the projection onto the tuples whose two pairs of labels are
equal. -/
theorem listLeft_equalLabels_diag (hM : MixedLiteral F) :
    listLeft F PP (equalLabels (F := F)) =
      Matrix.diagonal fun w => slotPoint F PP 2 (w 0) w * slotPoint F PP 3 (w 1) w := by
  ext z w
  have h := congrFun (equalLabels_mul_point hM w) z
  simp only [CodeFamily.frameProd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Pi.smul_apply, smul_eq_mul] at h
  simp only [listLeft, leftMulM, Matrix.of_apply, Matrix.diagonal_apply]
  rw [h]
  by_cases hz : z = w
  · subst hz; simp
  · simp [hz]


/-- The tuple of `𝒪` read at the first pair of numbers. -/
def firstPair (z : F.Tup PP) : F.Tup bundleSort
  | ⟨0, _⟩ => z 0
  | ⟨1, _⟩ => z 1

theorem pairCopyTup_firstPair (z : F.Tup PP) (q : F.Tup bundleSort) (h : z = pairCopyTup q) : q = firstPair z := by
  subst h
  exact bundleTup_ext _ _ rfl rfl

/-- **The copying `𝒪 → 𝒪 ⊗ 𝒪'`**, `e_q ↦ e_{(q, q)}`. -/
def copyIncl : Matrix (F.Tup PP) (F.Tup bundleSort) ℂ := Matrix.of fun z q => if z = pairCopyTup q then 1 else 0

/-- **The copying is an isometry.** -/
theorem copyIncl_isometry : (copyIncl (F := F))ᴴ * copyIncl (F := F) = 1 := by
  ext q q'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, copyIncl, Matrix.of_apply, Matrix.one_apply,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : q = q'
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro e
    exact h ((pairCopyTup_firstPair _ q rfl).trans (pairCopyTup_firstPair _ q' e).symm)

theorem sum_copy_point (z : F.Tup PP) :
    ∑ q : F.Tup bundleSort, (if z = pairCopyTup q then (1 : ℂ) else 0) =
      slotPoint F PP 2 (z 0) z * slotPoint F PP 3 (z 1) z := by
  rw [Finset.sum_eq_single (firstPair z)]
  · by_cases h2 : z 2 = z 0
    · by_cases h3 : z 3 = z 1
      · have hv2 : slotPoint F PP 2 (z 0) z = 1 := if_pos h2
        have hv3 : slotPoint F PP 3 (z 1) z = 1 := if_pos h3
        rw [hv2, hv3, mul_one, if_pos]
        funext i
        fin_cases i
        · rfl
        · rfl
        · exact h2
        · exact h3
      · have hv3 : slotPoint F PP 3 (z 1) z = 0 := if_neg h3
        rw [hv3, mul_zero, if_neg]
        intro e
        exact h3 (congrFun e 3)
    · have hv2 : slotPoint F PP 2 (z 0) z = 0 := if_neg h2
      rw [hv2, zero_mul, if_neg]
      intro e
      exact h2 (congrFun e 2)
  · intro q _ hq
    rw [if_neg]
    intro e
    exact hq (pairCopyTup_firstPair z q e)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Lemma 15.58, the range of `Δ`**: the left multiplication by `Δ` is the projection onto the copy of `𝒪`,
`L_Δ = J J^*` with the isometry `J : e_q ↦ e_{(q, q)}`. -/
theorem listLeft_equalLabels_range (hM : MixedLiteral F) :
    listLeft F PP (equalLabels (F := F)) = copyIncl (F := F) * (copyIncl (F := F))ᴴ := by
  rw [listLeft_equalLabels_diag hM]
  ext z z'
  simp only [Matrix.diagonal_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, copyIncl, Matrix.of_apply,
    apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]
  by_cases h : z = z'
  · subst h
    rw [if_pos rfl, ← sum_copy_point]
    exact Finset.sum_congr rfl fun q _ => by split_ifs <;> rfl
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun q _ => ?_
    split_ifs with h1 h2
    · exact absurd (h2.trans h1.symm) h
    · rfl
    · rfl

end EqualLabels


end SymPlGH.Paper.Section15Steps
