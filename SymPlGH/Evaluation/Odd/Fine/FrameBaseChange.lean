module

public import SymPlGH.Evaluation.Odd.Fine.PaletteFrameExact
public import SymPlGH.Evaluation.Odd.Fine.BankCompression
public import SymPlGH.Evaluation.Odd.Fine.OpenedFrameActual
public import SymPlGH.Evaluation.Frames.FrameRestrictCount

@[expose] public section

attribute [local simp] Function.swap

/-!
# The base change of the frame to the last pair of slots ((Lemma 15.17); (b), (d))

Lemma 15.17 and its proof (base change: the realisation of a lift `X` at the first pair of slots of `K` is
`X^1 := F_B(U X)` with the opened `A`-actions; on free words `F_B(U F_A(T)) = F_K(T)` by reordering the two old
factors, the right action moving the new coefficient back across `T` and the old one by the inverse passages;
`F_R(X_)` is the direct sum over the position pairs `c` of the transported `X^c`); Section 13 (the regular part
consists of bijective lists); Lemma 15.16 (the full power `K⁺ = O_L^(⊗ n_L) ⊗ O_R^(⊗ n_R)` with its
cabled braided product).

The frame matrices of a palette (`PaletteFrameData.bank`) live on `Tup ⊗ Y_u`, the tuples of all slots beside the
coordinates of a word. With the cell `A` the last two slots and `B` the slots before them, the realization of a matrix
`f` on `A ⊗ Y_u` at the cell is `F_B(f) = 1_B ⊗ f`, with no reordering of the factors.

* `FirstOpened`: diagonal in the point of the first slot, with one matrix of the other slots at every point; closed
  under products, adjoints, differences, scalars, the identity, the coherence openings, the right tensor rule and the
  left tensor rule (the cable of the frame through a word is the passage of the first slot followed by the cable of the
  others, `cableBlocks_succ`, and the blocks of a unitary passage are orthonormal in the input). `FirstOpened.mem`: the
  matrix of the other slots of an opened member is a member, read by inserting a point of the first slot whose state is
  a member (`pointInsert_mem`).
* `PairOpened sort M f`: `M = F_B(f)` with `f` on the frame of the last two slots (`lastTwo sort`), by recursion on the
  slots of `B`, with the same closure properties and `PairOpened.mem`.
* `PairOpened.eq_zero_of_regular`: when every code has at least as many points as slots of its sort and the last two
  slots have different sorts, `(Q ⊗ 1) F_B(f) = 0` for the regular projection `Q` of all slots forces `f = 0`. The
  regular projection is not the diagonal indicator of distinct tuples (its pair tests are conjugated by the
  crossings), but the count of free labels `Q Hᴴ Q' H Q = (|X| − m) Q` of Section 13 (`regular_headMat_count`) removes
  the slots of `B` one at a time, and on two slots of different sorts the regular projection is the identity
  (`regularProjectionOn_two`).
* `FrameBank.pairOpened`, `pairOpenedAct`: the members of a frame bank of the form `F_B(f)`, again a frame bank, and the
  actual class of the opened words over it, inside the actual class of the bank (`pairOpenedAct_le`).
* `pairRead`: the reading of an actual map at the cell, the matrix `f` of a regular member `F_B(f)` whose compression
  is its transport (`PairReads`). For a unitary corner it is unique (`PairReads.unique`); it takes composites to
  products, adjoints to adjoints, the whiskerings to the right and the left tensor rule of the frame of the cell, and
  the coherence maps and the openings of natural maps to the same maps on the cell (`pairRead_comp`, …); and it is a
  member of the palette at the frame of the cell (`pairRead_mem`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open scoped Kronecker

section Blocks

variable {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]

/-- **The blocks of an isometric passage are orthonormal in the input**: `∑ₖ P(k,i)ᴴ P(k,j) = δᵢⱼ`. -/
theorem sum_passageBlock_conjTranspose_mul (P : Matrix (Y × U) (U × Y) ℂ) (iso : Pᴴ * P = 1) (i j : U) :
    ∑ k, (passageBlock P k i)ᴴ * passageBlock P k j = if i = j then 1 else 0 := by
  ext u v
  have h := congrFun (congrFun iso (i, u)) (j, v)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.one_apply,
    Prod.mk.injEq] at h
  rw [Finset.sum_comm] at h
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock]
  rw [h]
  by_cases hij : i = j
  · subst hij
    simp [Matrix.one_apply]
  · simp [hij]

end Blocks

section Ltensor

variable {X Z Y Y' : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y']

/-- **The entries of the left tensor rule**: `g` moved past `Z` by the passage `c`, read through its blocks. -/
theorem ltensorMat_apply (c : Matrix (Z × X) (X × Z) ℂ) (g : Matrix (X × Y') (X × Y) ℂ) (ρ : X) (z : Z) (y : Y')
    (ρ' : X) (z' : Z) (y'' : Y) :
    ltensorMat c g (ρ, (z, y)) (ρ', (z', y'')) =
      ∑ τ, ∑ τ', g (τ, y) (τ', y'') * ((passageBlock c τ ρ)ᴴ * passageBlock c τ' ρ') z z' := by
  simp only [ltensorMat, Matrix.mul_apply, Matrix.conjTranspose_apply, passInMat, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, passageBlock]
  simp only [star_mul', apply_ite star, star_one, star_zero, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero,
    Finset.sum_ite_irrel]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext τ'; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun τ' _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Ltensor

section FirstSlot

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} (sort : Fin (n + 1) → σ)
  {Ya Yb Yc : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb] [Fintype Yc] [DecidableEq Yc]

/-- The sorts of the slots after the first. -/
abbrev slotTail : Fin n → σ := fun i => sort i.succ

/-- **A frame matrix opened by its first slot** (Lemma 15.17: the opening `1 ⊗ f` of a matrix `f` of the other
slots): diagonal in the point of the first slot, with the same matrix `f` of the other slots at every point. -/
def FirstOpened (M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ)
    (f : Matrix (F.Tup (slotTail sort) × Yb) (F.Tup (slotTail sort) × Ya) ℂ) : Prop :=
  ∀ (x : F.X (sort 0)) (ρ : F.Tup (slotTail sort)) (y : Yb) (x' : F.X (sort 0)) (ρ' : F.Tup (slotTail sort))
    (y' : Ya), M ((Fin.cons x ρ : F.Tup sort), y) ((Fin.cons x' ρ' : F.Tup sort), y') =
      if x = x' then f (ρ, y) (ρ', y') else 0

variable {sort}

/-- The matrix of the other slots is determined by an opened matrix. -/
theorem FirstOpened.unique {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f f' : Matrix (F.Tup (slotTail sort) × Yb) (F.Tup (slotTail sort) × Ya) ℂ} (h : FirstOpened sort M f)
    (h' : FirstOpened sort M f') (x : F.X (sort 0)) : f = f' := by
  ext ⟨ρ, y⟩ ⟨ρ', y'⟩
  have e := (h x ρ y x ρ' y').symm.trans (h' x ρ y x ρ' y')
  simpa using e

/-- The identity is opened at the first slot. -/
theorem firstOpened_one : FirstOpened sort (1 : Matrix (F.Tup sort × Ya) (F.Tup sort × Ya) ℂ) 1 := by
  intro x ρ y x' ρ' y'
  simp only [Matrix.one_apply, Prod.mk.injEq, Fin.cons_inj]
  by_cases hx : x = x' <;> simp [hx]

/-- **Opened matrices are closed under products.** -/
theorem FirstOpened.mul {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {N : Matrix (F.Tup sort × Yc) (F.Tup sort × Yb) ℂ}
    {f : Matrix (F.Tup (slotTail sort) × Yb) (F.Tup (slotTail sort) × Ya) ℂ}
    {g : Matrix (F.Tup (slotTail sort) × Yc) (F.Tup (slotTail sort) × Yb) ℂ}
    (hM : FirstOpened sort M f) (hN : FirstOpened sort N g) : FirstOpened sort (N * M) (g * f) := by
  intro x ρ y x' ρ' y'
  unfold FirstOpened at hM hN
  rw [Matrix.mul_apply, Fintype.sum_prod_type, F.sum_tup_succ sort]
  simp only [hM, hN, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  by_cases hx : x = x'
  · subst hx
    simp only [ite_true, Matrix.mul_apply, Fintype.sum_prod_type]
  · simp [hx]

/-- **Opened matrices are closed under adjoints.** -/
theorem FirstOpened.adjoint {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f : Matrix (F.Tup (slotTail sort) × Yb) (F.Tup (slotTail sort) × Ya) ℂ} (hM : FirstOpened sort M f) :
    FirstOpened sort Mᴴ fᴴ := by
  intro x ρ y x' ρ' y'
  rw [Matrix.conjTranspose_apply, hM x' ρ' y' x ρ y, Matrix.conjTranspose_apply]
  by_cases hx : x = x'
  · subst hx; simp
  · simp [hx, Ne.symm hx]

/-- **Opened matrices are closed under differences.** -/
theorem FirstOpened.sub {M M' : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f f' : Matrix (F.Tup (slotTail sort) × Yb) (F.Tup (slotTail sort) × Ya) ℂ} (hM : FirstOpened sort M f)
    (hM' : FirstOpened sort M' f') : FirstOpened sort (M - M') (f - f') := by
  intro x ρ y x' ρ' y'
  rw [Matrix.sub_apply, hM x ρ y x' ρ' y', hM' x ρ y x' ρ' y', Matrix.sub_apply]
  by_cases hx : x = x' <;> simp [hx]

/-- **Opened matrices are closed under scalar multiples.** -/
theorem FirstOpened.smul (c : ℂ) {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f : Matrix (F.Tup (slotTail sort) × Yb) (F.Tup (slotTail sort) × Ya) ℂ} (hM : FirstOpened sort M f) :
    FirstOpened sort (c • M) (c • f) := by
  intro x ρ y x' ρ' y'
  rw [Matrix.smul_apply, hM x ρ y x' ρ' y', Matrix.smul_apply]
  by_cases hx : x = x' <;> simp [hx]

/-- **A matrix of the letters opened by the whole frame is opened by its first slot.** -/
theorem firstOpened_one_kron {Wa Wb : Type} [Fintype Wa] [DecidableEq Wa] [Fintype Wb] [DecidableEq Wb]
    (A : Matrix Wb Wa ℂ) :
    FirstOpened sort ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ A)
      ((1 : Matrix (F.Tup (slotTail sort)) (F.Tup (slotTail sort)) ℂ) ⊗ₖ A) := by
  intro x ρ y x' ρ' y'
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Fin.cons_inj]
  by_cases hx : x = x' <;> simp [hx]

/-- **Opened matrices are closed under the right tensor rule.** -/
theorem FirstOpened.rtensor {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f : Matrix (F.Tup (slotTail sort) × Yb) (F.Tup (slotTail sort) × Ya) ℂ} (hM : FirstOpened sort M f)
    (W : Type) [Fintype W] [DecidableEq W] : FirstOpened sort (rtensorMat M W) (rtensorMat f W) := by
  rintro x ρ ⟨y, w⟩ x' ρ' ⟨y', w'⟩
  simp only [rtensorMat, Matrix.of_apply, hM x ρ y x' ρ' y']
  by_cases hx : x = x' <;> simp [hx]

/-- **The block of the cable of the frame** at two tuples is the block of the first slot followed by the block of the
cable of the other slots. -/
theorem passageBlock_framePassage_cons {Z : Type} [Fintype Z] [DecidableEq Z] (P : F.Carrier Z)
    (a : F.X (sort 0)) (τ : F.Tup (slotTail sort)) (b : F.X (sort 0)) (κ : F.Tup (slotTail sort)) :
    passageBlock (F.framePassage P sort) (Fin.cons a τ : F.Tup sort) (Fin.cons b κ : F.Tup sort) =
      passageBlock (P.pass (sort 0)) a b * passageBlock (F.framePassage P (slotTail sort)) τ κ := by
  rw [passageBlock_cablePass, cableBlocks_succ, passageBlock_cablePass]
  rfl

/-- **Opened matrices are closed under the left tensor rule** (the base change in the proof of Lemma 15.17: the right
action moves the new coefficient back across `T` and the old one by the inverse passages): the cable of the frame
through a
word is the passage of the first slot followed by the cable of the others, and the blocks of the first passage are
orthonormal in the input, so the first slot cancels. -/
theorem FirstOpened.ltensor {Z : Type} [Fintype Z] [DecidableEq Z] (P : F.Carrier Z)
    {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f : Matrix (F.Tup (slotTail sort) × Yb) (F.Tup (slotTail sort) × Ya) ℂ} (hM : FirstOpened sort M f) :
    FirstOpened sort (ltensorMat (F.framePassage P sort) M) (ltensorMat (F.framePassage P (slotTail sort)) f) := by
  rintro x ρ ⟨z, y⟩ x' ρ' ⟨z', y'⟩
  unfold FirstOpened at hM
  set B := fun (t a : F.X (sort 0)) => passageBlock (P.pass (sort 0)) t a with hB
  set T := fun (τ κ : F.Tup (slotTail sort)) => passageBlock (F.framePassage P (slotTail sort)) τ κ with hT
  have hiso := sum_passageBlock_conjTranspose_mul (P.pass (sort 0)) (P.unitary (sort 0)).1 x x'
  have key : ∀ (τ τ' : F.Tup (slotTail sort)),
      ∑ t : F.X (sort 0), ((B t x * T τ ρ)ᴴ * (B t x' * T τ' ρ')) z z' =
        if x = x' then ((T τ ρ)ᴴ * T τ' ρ') z z' else 0 := by
    intro τ τ'
    rw [← Matrix.sum_apply]
    have e : ∑ t : F.X (sort 0), (B t x * T τ ρ)ᴴ * (B t x' * T τ' ρ') =
        (T τ ρ)ᴴ * (∑ t : F.X (sort 0), (B t x)ᴴ * B t x') * T τ' ρ' := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [e, hB, hiso]
    by_cases hx : x = x'
    · simp [hx]
    · simp [hx]
  have lhs : ltensorMat (F.framePassage P sort) M ((Fin.cons x ρ : F.Tup sort), (z, y))
      ((Fin.cons x' ρ' : F.Tup sort), (z', y')) =
      ∑ τ, ∑ τ', f (τ, y) (τ', y') * ∑ t : F.X (sort 0), ((B t x * T τ ρ)ᴴ * (B t x' * T τ' ρ')) z z' := by
    rw [ltensorMat_apply]
    simp only [F.sum_tup_succ sort, hM, passageBlock_framePassage_cons, ite_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun τ _ => Finset.sum_ite_eq _ _ _]
    simp only [Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    rw [Finset.mul_sum]
  rw [lhs, ltensorMat_apply]
  by_cases hx : x = x'
  · subst hx
    simp only [ite_true]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun τ' _ => ?_
    rw [key τ τ']
    simp [hT]
  · simp only [hx, ite_false]
    refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun τ' _ => ?_
    rw [key τ τ']
    simp [hx]

end FirstSlot

section LastPair

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {Ya Yb Yc : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb] [Fintype Yc] [DecidableEq Yc]

/-- **The sorts of the last two slots** of a frame on `n + 2` slots. -/
def lastTwo : {n : ℕ} → (Fin (n + 2) → σ) → Fin 2 → σ
  | 0, sort => sort
  | n + 1, sort => lastTwo (n := n) (slotTail sort)

/-- The first of the last two slots is the slot `n`. -/
theorem lastTwo_zero : ∀ {n : ℕ} (sort : Fin (n + 2) → σ), lastTwo sort 0 = sort (Fin.castSucc (Fin.last n))
  | 0, _ => rfl
  | n + 1, sort => (lastTwo_zero (n := n) (slotTail sort)).trans (congrArg sort (Fin.ext rfl))

/-- The second of the last two slots is the last slot. -/
theorem lastTwo_one : ∀ {n : ℕ} (sort : Fin (n + 2) → σ), lastTwo sort 1 = sort (Fin.last (n + 1))
  | 0, _ => rfl
  | n + 1, sort => (lastTwo_one (n := n) (slotTail sort)).trans (congrArg sort (Fin.ext rfl))

/-- **A frame matrix opened by the slots before the last two** (Lemma 15.17 of the base change: the realization
`F_B(U X)` at the last pair of slots, `B` the slots before them): opened by its first slot, with a matrix of the other
slots opened in the same way; on two slots, the matrix itself. -/
def PairOpened : {n : ℕ} → (sort : Fin (n + 2) → σ) → Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ →
    Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ → Prop
  | 0, _, M, f => M = f
  | n + 1, sort, M, f => ∃ g : Matrix (F.Tup (slotTail sort) × Yb) (F.Tup (slotTail sort) × Ya) ℂ,
      FirstOpened sort M g ∧ PairOpened (n := n) (slotTail sort) g f

/-- The identity is opened at the last pair of slots. -/
theorem pairOpened_one : ∀ {n : ℕ} (sort : Fin (n + 2) → σ),
    PairOpened sort (1 : Matrix (F.Tup sort × Ya) (F.Tup sort × Ya) ℂ) 1
  | 0, _ => rfl
  | _ + 1, sort => ⟨1, firstOpened_one, pairOpened_one (slotTail sort)⟩

/-- **Matrices opened by the slots before the last two are closed under products.** -/
theorem PairOpened.mul : ∀ {n : ℕ} {sort : Fin (n + 2) → σ} {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {N : Matrix (F.Tup sort × Yc) (F.Tup sort × Yb) ℂ}
    {f : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ}
    {g : Matrix (F.Tup (lastTwo sort) × Yc) (F.Tup (lastTwo sort) × Yb) ℂ},
    PairOpened sort M f → PairOpened sort N g → PairOpened sort (N * M) (g * f)
  | 0, _, M, N, f, g, hM, hN => by
    change M = f at hM
    change N = g at hN
    subst hM hN
    rfl
  | _ + 1, _, _, _, _, _, ⟨_, hM, hM'⟩, ⟨_, hN, hN'⟩ => ⟨_, hM.mul hN, PairOpened.mul hM' hN'⟩

/-- **Matrices opened by the slots before the last two are closed under adjoints.** -/
theorem PairOpened.adjoint : ∀ {n : ℕ} {sort : Fin (n + 2) → σ}
    {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ},
    PairOpened sort M f → PairOpened sort Mᴴ fᴴ
  | 0, _, M, f, hM => by
    change M = f at hM
    subst hM
    rfl
  | _ + 1, _, _, _, ⟨_, hM, hM'⟩ => ⟨_, hM.adjoint, PairOpened.adjoint hM'⟩

/-- **Matrices opened by the slots before the last two are closed under differences.** -/
theorem PairOpened.sub : ∀ {n : ℕ} {sort : Fin (n + 2) → σ}
    {M M' : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f f' : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ},
    PairOpened sort M f → PairOpened sort M' f' → PairOpened sort (M - M') (f - f')
  | 0, _, M, M', f, f', hM, hM' => by
    change M = f at hM
    change M' = f' at hM'
    subst hM hM'
    rfl
  | _ + 1, _, _, _, _, _, ⟨_, hM, hM₁⟩, ⟨_, hM', hM₁'⟩ => ⟨_, hM.sub hM', PairOpened.sub hM₁ hM₁'⟩

/-- **Matrices opened by the slots before the last two are closed under scalar multiples.** -/
theorem PairOpened.smul (c : ℂ) : ∀ {n : ℕ} {sort : Fin (n + 2) → σ}
    {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ},
    PairOpened sort M f → PairOpened sort (c • M) (c • f)
  | 0, _, M, f, hM => by
    change M = f at hM
    subst hM
    rfl
  | _ + 1, _, _, _, ⟨_, hM, hM'⟩ => ⟨_, hM.smul c, PairOpened.smul c hM'⟩

/-- **A matrix of the letters opened by the whole frame is opened by the slots before the last two.** -/
theorem pairOpened_one_kron {Wa Wb : Type} [Fintype Wa] [DecidableEq Wa] [Fintype Wb] [DecidableEq Wb]
    (A : Matrix Wb Wa ℂ) : ∀ {n : ℕ} (sort : Fin (n + 2) → σ),
    PairOpened sort ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ A)
      ((1 : Matrix (F.Tup (lastTwo sort)) (F.Tup (lastTwo sort)) ℂ) ⊗ₖ A)
  | 0, _ => rfl
  | _ + 1, sort => ⟨_, firstOpened_one_kron A, pairOpened_one_kron A (slotTail sort)⟩

/-- **Matrices opened by the slots before the last two are closed under the right tensor rule.** -/
theorem PairOpened.rtensor (W : Type) [Fintype W] [DecidableEq W] : ∀ {n : ℕ} {sort : Fin (n + 2) → σ}
    {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ},
    PairOpened sort M f → PairOpened sort (rtensorMat M W) (rtensorMat f W)
  | 0, _, M, f, hM => by
    change M = f at hM
    subst hM
    rfl
  | _ + 1, _, _, _, ⟨_, hM, hM'⟩ => ⟨_, hM.rtensor W, PairOpened.rtensor W hM'⟩

/-- **Matrices opened by the slots before the last two are closed under the left tensor rule** (the base change in
the proof of Lemma 15.17: the right action moves the new coefficient back across `T` and the old one by the
inverse passages): the
cable of the frame through a word is the passage of the first slot followed by the cable of the others. -/
theorem PairOpened.ltensor {Z : Type} [Fintype Z] [DecidableEq Z] (P : F.Carrier Z) : ∀ {n : ℕ}
    {sort : Fin (n + 2) → σ} {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ},
    PairOpened sort M f →
      PairOpened sort (ltensorMat (F.framePassage P sort) M) (ltensorMat (F.framePassage P (lastTwo sort)) f)
  | 0, _, M, f, hM => by
    change M = f at hM
    subst hM
    rfl
  | _ + 1, _, _, _, ⟨_, hM, hM'⟩ => ⟨_, hM.ltensor P, PairOpened.ltensor P hM'⟩

/-- **The matrix of the last two slots is determined by an opened matrix**, when every code has a point. -/
theorem PairOpened.unique (pt : ∀ s, F.X s) : ∀ {n : ℕ} {sort : Fin (n + 2) → σ}
    {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f f' : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ},
    PairOpened sort M f → PairOpened sort M f' → f = f'
  | 0, _, M, f, f', hM, hM' => by
    change M = f at hM
    change M = f' at hM'
    exact hM.symm.trans hM'
  | _ + 1, sort, _, _, _, ⟨_, hM, hM₁⟩, ⟨_, hM', hM₁'⟩ => by
    have e := hM.unique hM' (pt (sort 0))
    subst e
    exact PairOpened.unique (sort := slotTail sort) pt hM₁ hM₁'

end LastPair

section PointRead

open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed Word

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr}
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
  (D : PaletteFrameData Pal F Y) {n : ℕ} (sort : Fin (n + 3) → σ)

/-- **The insertion of a point at the first slot** of the frame beside a word: `(ρ, y) ↦ (x₀ ρ, y)`. -/
def pointInsert (x₀ : F.X (sort 0)) (u : Word L) :
    Matrix (F.Tup sort × wordTy Y u) (F.Tup (slotTail sort) × wordTy Y u) ℂ :=
  Matrix.of fun a b => if a.1 = (Fin.cons x₀ b.1 : F.Tup sort) ∧ a.2 = b.2 then 1 else 0

private theorem append_nil_cast {T : Type} {a : ℕ} (e : Fin 0 → T) (x : Fin a → T) :
    Fin.append e x ∘ Fin.cast (Nat.zero_add a).symm = x := by
  rw [← append_emptyLeft e x]
  funext j
  simp

private theorem chart_nil_cast {a : ℕ} {I : Type} [Fintype I] (A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ) :
    (orderedProductChart (emptyChart q) A).submatrix (fun pins => pins ∘ Fin.cast (Nat.zero_add a))
      (Equiv.punitProd I).symm = A := by
  rw [← chart_emptyLeft A]
  ext pins i
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  congr 1

/-- **The insertion of a point of the first slot is a member** when the point state of its code is a
member (Lemma 15.17,
proof of the base change: the fibre of a matrix opened by the first slot is read by inserting a point there). -/
theorem pointInsert_mem (x₀ : F.X (sort 0))
    (hpt : (Matrix.of fun (d : F.X (sort 0)) (_ : Unit) => if d = x₀ then (1 : ℂ) else 0) ∈
      Pal.currentCodeMapBank (shores (.empty : Word (Letter Pal))) (shores (D.codeWord (sort 0)))
        (currents (.empty : Word (Letter Pal))) (currents (D.codeWord (sort 0))) (emptyChart q)
        (D.codeChart (sort 0)))
    (u : Word L) :
    pointInsert sort x₀ u ∈ Pal.currentCodeMapBank (D.fullShores (slotTail sort) u) (D.fullShores sort u)
      (D.fullCurrents (slotTail sort) u) (D.fullCurrents sort u) (D.fullChart (slotTail sort) u)
      (D.fullChart sort u) := by
  have h1 := Pal.currentCodeMapBank_parallel hpt (PaletteFrameData.bank_id D (slotTail sort) u)
  have h2 := Pal.currentCodeMapBank_assocOutputLeft h1
  have h3 := Pal.currentCodeMapBank_recastCuts (u' := D.fullShores (slotTail sort) u) (v' := D.fullShores sort u)
    (p' := D.fullCurrents (slotTail sort) u) (q' := D.fullCurrents sort u) (A' := D.fullChart (slotTail sort) u)
    (B' := D.fullChart sort u) h2 (Nat.zero_add _).symm rfl (append_nil_cast _ _)
    (by
      show _ = Fin.append (shores (frameCableWord fun i => D.codeWord (sort i))) (D.palShores u)
      rw [shores_frameCableWord_succ]
      rfl) (append_nil_cast _ _)
    (by
      show _ = Fin.append (currents (frameCableWord fun i => D.codeWord (sort i))) (D.palCurrents u)
      rw [currents_frameCableWord_succ]
      rfl)
    (Equiv.punitProd _).symm ((Fin.consEquiv fun i => F.X (sort i)).symm.prodCongr (Equiv.refl _))
    (chart_nil_cast _) rfl
  convert h3 using 1
  ext ⟨τ, y⟩ ⟨ρ, y'⟩
  simp only [pointInsert, Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map_apply, id_eq, Equiv.punitProd_symm_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq, Fin.consEquiv, Equiv.coe_fn_symm_mk]
  have key : τ = (Fin.cons x₀ ρ : F.Tup sort) ↔ τ 0 = x₀ ∧ Fin.tail τ = ρ := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h0, h1⟩
      rw [← Fin.cons_self_tail τ, h0, h1]
  by_cases h0 : τ 0 = x₀ <;> by_cases h1 : Fin.tail τ = ρ <;> by_cases h2 : y = y' <;> simp [key, h0, h1, h2]

/-- The fibre of a matrix at the point `x₀` of the first slot is the compression by the point insertions. -/
theorem pointInsert_compress (x₀ : F.X (sort 0)) {u v : Word L}
    (M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ) (ρ : F.Tup (slotTail sort)) (y : wordTy Y v)
    (ρ' : F.Tup (slotTail sort)) (y' : wordTy Y u) :
    ((pointInsert (Y := Y) sort x₀ v)ᴴ * M * pointInsert (Y := Y) sort x₀ u) (ρ, y) (ρ', y') =
      M ((Fin.cons x₀ ρ : F.Tup sort), y) ((Fin.cons x₀ ρ' : F.Tup sort), y') := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pointInsert, Matrix.of_apply, Fintype.sum_prod_type,
    apply_ite star, star_one, star_zero, ite_and, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]

/-- **The matrix of the other slots of an opened member is a member** (Lemma 15.17: the fibre of `1 ⊗ f` at a point
of the first slot is `f`), when the point state of the code of the first slot is a member. -/
theorem FirstOpened.mem (adj : Pal.AdjointClosed) (x₀ : F.X (sort 0))
    (hpt : (Matrix.of fun (d : F.X (sort 0)) (_ : Unit) => if d = x₀ then (1 : ℂ) else 0) ∈
      Pal.currentCodeMapBank (shores (.empty : Word (Letter Pal))) (shores (D.codeWord (sort 0)))
        (currents (.empty : Word (Letter Pal))) (currents (D.codeWord (sort 0))) (emptyChart q)
        (D.codeChart (sort 0)))
    {u v : Word L} {M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ}
    {f : Matrix (F.Tup (slotTail sort) × wordTy Y v) (F.Tup (slotTail sort) × wordTy Y u) ℂ}
    (hM : FirstOpened sort M f) (mem : M ∈ D.bank sort u v) : f ∈ D.bank (slotTail sort) u v := by
  have e : f = (pointInsert (Y := Y) sort x₀ v)ᴴ * (M * pointInsert (Y := Y) sort x₀ u) := by
    ext ⟨ρ, y⟩ ⟨ρ', y'⟩
    rw [← Matrix.mul_assoc, pointInsert_compress, hM x₀ ρ y x₀ ρ' y']
    simp
  rw [e]
  exact Pal.currentCodeMapBank_series (by convert D.full_iso sort v)
    (Pal.currentCodeMapBank_series (by convert D.full_iso sort u) (pointInsert_mem D sort x₀ hpt u) mem)
    (adj (pointInsert_mem D sort x₀ hpt v))

end PointRead

section PairPointRead

open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed Word

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr}
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
  (D : PaletteFrameData Pal F Y)

/-- **The matrix of the last two slots of an opened member is a member** (Lemma 15.17: the fibre of `F_B(f)` at a point
of the slots before the last two is `f`), when every code has a point whose state is a member. -/
theorem PairOpened.mem (adj : Pal.AdjointClosed) (pt : ∀ s, F.X s)
    (hpt : ∀ s : σ, (Matrix.of fun (d : F.X s) (_ : Unit) => if d = pt s then (1 : ℂ) else 0) ∈
      Pal.currentCodeMapBank (shores (.empty : Word (Letter Pal))) (shores (D.codeWord s))
        (currents (.empty : Word (Letter Pal))) (currents (D.codeWord s)) (emptyChart q) (D.codeChart s))
    {u v : Word L} : ∀ {n : ℕ} {sort : Fin (n + 2) → σ}
    {M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ}
    {f : Matrix (F.Tup (lastTwo sort) × wordTy Y v) (F.Tup (lastTwo sort) × wordTy Y u) ℂ},
    PairOpened sort M f → M ∈ D.bank sort u v → f ∈ D.bank (lastTwo sort) u v
  | 0, _, M, f, hM, mem => by
    change M = f at hM
    subst hM
    exact mem
  | _ + 1, sort, _, _, ⟨_, hM, hM'⟩, mem =>
    PairOpened.mem adj pt hpt (sort := slotTail sort) hM'
      (FirstOpened.mem D sort adj (pt (sort 0)) (hpt _) hM mem)

end PairPointRead

section RegularRead

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]

/-- **The regular projection of two slots of different sorts is the identity**: the pair tests between slots of
different sorts vanish on the sector Section 13. -/
theorem regularProjectionOn_two (w : Fin (0 + 2) → σ) (hw : w 0 ≠ w 1) : F.regularProjectionOn w = 1 := by
  have hJJ := F.sectorMat_range w
  have hΛJ : F.sortProjection w * F.sectorMat w = F.sectorMat w := by
    rw [← hJJ, Matrix.mul_assoc, F.sectorMat_iso w, Matrix.mul_one]
  have hU : ∀ p ∈ (Finset.univ.filter fun p : Fin (0 + 2) × Fin (0 + 2) => p.1 ≠ p.2), w p.1 ≠ w p.2 := by
    rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have h2 : ∀ c : Fin (0 + 2), c = 0 ∨ c = 1 := fun c => by
      rcases c with ⟨_ | _ | c, hc⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hc (by omega)
    rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl
    · exact absurd rfl hp
    · exact hw
    · exact Ne.symm hw
    · exact absurd rfl hp
  have hQ : F.fQ 0 * F.sortProjection w = F.sortProjection w := by
    rw [F.fQ_eq_prod 0]
    exact F.prod_one_sub_mul_sortProjection 0 w _ hU
  have h1 : F.fQ 0 * F.sectorMat w = F.sectorMat w := by
    calc F.fQ 0 * F.sectorMat w = F.fQ 0 * (F.sortProjection w * F.sectorMat w) := by rw [hΛJ]
      _ = F.sortProjection w * F.sectorMat w := by rw [← Matrix.mul_assoc, hQ]
      _ = F.sectorMat w := hΛJ
  change (F.sectorMat w)ᴴ * F.fQ 0 * F.sectorMat w = 1
  rw [Matrix.mul_assoc, h1, F.sectorMat_iso w]

/-- The slots of a sort are slot `0` if it has that sort, and the slots of that sort among the others. -/
theorem slotCount_head {n : ℕ} (sort : Fin (n + 1) → σ) (s : σ) :
    F.slotCount sort s = (if sort 0 = s then 1 else 0) + F.slotCount (slotTail sort) s :=
  Fin.card_filter_univ_succ' (fun i => sort i = s)

/-- Dropping the first slot does not increase the slot count of any sort. -/
theorem slotCount_tail_le {n : ℕ} (sort : Fin (n + 1) → σ) (s : σ) :
    F.slotCount (slotTail sort) s ≤ F.slotCount sort s := by
  rw [slotCount_head (F := F) sort s]
  exact Nat.le_add_left _ _

private theorem kron_one_mul {α β γ W : Type} [Fintype β] [Fintype W] [DecidableEq W] (A : Matrix α β ℂ)
    (B : Matrix β γ ℂ) :
    (A ⊗ₖ (1 : Matrix W W ℂ)) * (B ⊗ₖ (1 : Matrix W W ℂ)) = (A * B) ⊗ₖ (1 : Matrix W W ℂ) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- **A matrix opened by its first slot vanishes on the regular lists only if its matrix of the other slots does**
(Section 13, the count of free labels `Q Hᴴ Q' H Q = (|X| − m) Q`): with at least as many points of the sort of slot `0`
as slots of that sort, `(Q' ⊗ 1) M = 0` for the regular projection `Q'` of all slots gives `(Q ⊗ 1) f = 0` for the
regular projection `Q` of the others. -/
theorem FirstOpened.regular_eq_zero {n : ℕ} {sort : Fin (n + 1 + 2) → σ}
    (hcard : F.slotCount sort (sort 0) ≤ Fintype.card (F.X (sort 0)))
    {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f : Matrix (F.Tup (slotTail sort) × Yb) (F.Tup (slotTail sort) × Ya) ℂ} (hM : FirstOpened sort M f)
    (h : (F.regularProjectionOn sort ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M = 0) :
    (F.regularProjectionOn (slotTail sort) ⊗ₖ (1 : Matrix Yb Yb ℂ)) * f = 0 := by
  set H := F.headMat sort with hH
  set Q := F.regularProjectionOn (slotTail sort) with hQdef
  set Q' := F.regularProjectionOn sort with hQ'def
  have hMH : M * (H ⊗ₖ (1 : Matrix Ya Ya ℂ)) = (H ⊗ₖ (1 : Matrix Yb Yb ℂ)) * f := by
    unfold FirstOpened at hM
    ext ⟨τ, y⟩ ⟨ρ', y'⟩
    rw [← Fin.cons_self_tail τ]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, hH,
      CodeFamily.headMat, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fin.tail_cons]
    rw [F.sum_tup_succ sort]
    simp only [hM, Fin.tail_cons, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hQH : Q' * H * Q = Q' * H := by
    rw [Matrix.mul_assoc, ← F.headKron_mul_headMat sort Q, ← Matrix.mul_assoc,
      F.regularProjection_mul_headKron sort]
  have key : Q * Hᴴ * Q' * H =
      ((Fintype.card (F.X (sort 0)) : ℂ) - (CodeFamily.headCount sort : ℂ)) • Q := by
    calc Q * Hᴴ * Q' * H = Q * Hᴴ * (Q' * H) := by simp only [Matrix.mul_assoc]
      _ = Q * Hᴴ * (Q' * H * Q) := by rw [hQH]
      _ = Q * Hᴴ * Q' * H * Q := by simp only [Matrix.mul_assoc]
      _ = _ := F.regular_headMat_count sort
  have hlt : CodeFamily.headCount sort < Fintype.card (F.X (sort 0)) := by
    have e := slotCount_head (F := F) sort (sort 0)
    simp only [ite_true] at e
    change F.slotCount (slotTail sort) (sort 0) < _
    omega
  have hc : ((Fintype.card (F.X (sort 0)) : ℂ) - (CodeFamily.headCount sort : ℂ)) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hlt.ne'
  have h4 : ((Q * Hᴴ * Q' * H) ⊗ₖ (1 : Matrix Yb Yb ℂ)) * f = 0 := by
    have e : (Q * Hᴴ * Q' * H) ⊗ₖ (1 : Matrix Yb Yb ℂ) =
        (Q ⊗ₖ (1 : Matrix Yb Yb ℂ)) * ((Hᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)) *
          ((Q' ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (H ⊗ₖ (1 : Matrix Yb Yb ℂ)))) := by
      rw [kron_one_mul, kron_one_mul, kron_one_mul]
      simp only [Matrix.mul_assoc]
    rw [e]
    simp only [Matrix.mul_assoc]
    rw [← hMH, ← Matrix.mul_assoc (Q' ⊗ₖ (1 : Matrix Yb Yb ℂ)) M, h, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.mul_zero]
  rw [key, Matrix.smul_kronecker, Matrix.smul_mul] at h4
  exact (smul_eq_zero.mp h4).resolve_left hc

/-- **The regular reading of a matrix opened by the slots before the last two** (Lemma 15.17 of the base change: the
realization at the last pair of slots is determined by its regular part): with at least as many points of every code
as slots of its sort, and the last two slots of different sorts, a matrix opened with `f` vanishing on the regular lists
has `f = 0`. -/
theorem PairOpened.eq_zero_of_regular : ∀ {n : ℕ} {sort : Fin (n + 2) → σ},
    (∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) → lastTwo sort 0 ≠ lastTwo sort 1 →
    ∀ {M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
      {f : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ}, PairOpened sort M f →
      (F.regularProjectionOn sort ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M = 0 → f = 0
  | 0, sort, _, hA, M, f, hM, h => by
    change M = f at hM
    subst hM
    rw [regularProjectionOn_two (F := F) sort hA, Matrix.one_kronecker_one, Matrix.one_mul] at h
    exact h
  | n + 1, sort, hcard, hA, _, _, ⟨_, hM, hg⟩, h =>
    PairOpened.eq_zero_of_regular (n := n) (sort := slotTail sort)
      (fun s => (slotCount_tail_le (F := F) sort s).trans (hcard s)) hA hg (hM.regular_eq_zero (hcard (sort 0)) h)

/-- The corner compression `X ↦ (Vᴴ ⊗ 1) X (V ⊗ 1)` is undone by `V` when `V Vᴴ = 1`. -/
theorem cancel_corner {k r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} (h_vv : V * Vᴴ = 1) {W W' : Type} [Fintype W]
    [DecidableEq W] [Fintype W'] [DecidableEq W'] (X : Matrix (Fin k × W) (Fin k × W') ℂ) :
    (V ⊗ₖ (1 : Matrix W W ℂ)) * ((Vᴴ ⊗ₖ (1 : Matrix W W ℂ)) * X * (V ⊗ₖ (1 : Matrix W' W' ℂ))) *
      (Vᴴ ⊗ₖ (1 : Matrix W' W' ℂ)) = X := by
  have e : ∀ (Z : Type) [Fintype Z] [DecidableEq Z],
      (V ⊗ₖ (1 : Matrix Z Z ℂ)) * (Vᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) = 1 := fun Z _ _ => by
    rw [← Matrix.mul_kronecker_mul, h_vv, Matrix.one_mul, Matrix.one_kronecker_one]
  calc _ = ((V ⊗ₖ (1 : Matrix W W ℂ)) * (Vᴴ ⊗ₖ (1 : Matrix W W ℂ))) * X *
        ((V ⊗ₖ (1 : Matrix W' W' ℂ)) * (Vᴴ ⊗ₖ (1 : Matrix W' W' ℂ))) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [e, e, Matrix.one_mul, Matrix.mul_one]

end RegularRead

section Reading

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))

/-- **The members opened by the slots before the last two** (Lemma 15.17 of the base change: the realizations
`F_B(f)` at the last pair of slots): a frame bank inside the bank. -/
def FrameBank.pairOpened (B : FrameBank (sort := sort) (Y := Y) P) : FrameBank (sort := sort) (Y := Y) P where
  mem u v := {M | M ∈ B.mem u v ∧ ∃ f, PairOpened sort M f}
  id_mem u := ⟨B.id_mem u, 1, pairOpened_one sort⟩
  comp_mem := by
    rintro u v w M N ⟨hM, f, hf⟩ ⟨hN, g, hg⟩
    exact ⟨B.comp_mem hM hN, g * f, hf.mul hg⟩
  adjoint_mem := by
    rintro u v M ⟨hM, f, hf⟩
    exact ⟨B.adjoint_mem hM, fᴴ, hf.adjoint⟩
  rtensor_mem := by
    rintro u v w M ⟨hM, f, hf⟩
    exact ⟨B.rtensor_mem w hM, _, hf.rtensor _⟩
  ltensor_mem := by
    rintro u v w M ⟨hM, f, hf⟩
    exact ⟨B.ltensor_mem w hM, _, hf.ltensor (wordCar P w)⟩
  assoc_mem u v w := ⟨B.assoc_mem u v w, _, pairOpened_one_kron _ sort⟩
  leftUnitor_mem u := ⟨B.leftUnitor_mem u, _, pairOpened_one_kron _ sort⟩
  rightUnitor_mem u := ⟨B.rightUnitor_mem u, _, pairOpened_one_kron _ sort⟩
  finite u v := (B.finite u v).subset (Set.image_mono fun _ h => by exact h.1)

/-- **The actual class of the opened words over the members opened by the slots before the last two.** -/
abbrev pairOpenedAct (B : FrameBank (sort := sort) (Y := Y) P) :
    ActualClass (ReadWords.dagger (letterRead R hV hp P pass) (BimCat.bimMonoidalDagger)) :=
  frameAct R hV hp P pass B.pairOpened

/-- **A map of opened words read at the last two slots** (Lemma 15.17 of the base change): its transport to the
openings is the compression of a regular member of the bank opened with `f`. -/
def PairReads (B : FrameBank (sort := sort) (Y := Y) P) {u v : Word L}
    (φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v)
    (f : Matrix (F.Tup (lastTwo sort) × wordTy Y v) (F.Tup (lastTwo sort) × wordTy Y u) ℂ) : Prop :=
  ∃ M ∈ B.mem u v, PairOpened sort M f ∧ FrameBank.Regular (R := R) M ∧
    ∃ (g : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ)
      (hb : OpenedCarrierData.IsBimMat (wordData R hV hp P pass u) (wordData R hV hp P pass v) g),
      g = FrameBank.cmp (R := R) M ∧ wordTransport R hV hp P pass φ.hom = OpenedCarrierData.cmpHom g hb

/-- **The reading at the last two slots** of a map of opened words (Lemma 15.17 of the base change): the matrix it
reads as, and zero for a map without a reading. -/
def pairRead (B : FrameBank (sort := sort) (Y := Y) P) {u v : Word L}
    (φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v) :
    Matrix (F.Tup (lastTwo sort) × wordTy Y v) (F.Tup (lastTwo sort) × wordTy Y u) ℂ :=
  open Classical in if h : ∃ f, PairReads R hV hp P pass B φ f then h.choose else 0

variable {R hV hp P pass}

/-- **The maps actual over the opened members are actual.** -/
theorem pairOpenedAct_le (B : FrameBank (sort := sort) (Y := Y) P) {u v : Word L}
    {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    (hφ : φ ∈ (pairOpenedAct R hV hp P pass B).actual) : φ ∈ (frameAct R hV hp P pass B).actual := by
  obtain ⟨g, ⟨hb, M, ⟨hM, _⟩, rM, hgM⟩, e⟩ := hφ
  exact ⟨g, ⟨hb, M, hM, rM, hgM⟩, e⟩

/-- **An actual map over the opened members reads at the last two slots.** -/
theorem PairReads.of_actual {B : FrameBank (sort := sort) (Y := Y) P} {u v : Word L}
    {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    (hφ : φ ∈ (pairOpenedAct R hV hp P pass B).actual) : ∃ f, PairReads R hV hp P pass B φ f := by
  obtain ⟨g, ⟨hb, M, ⟨hM, f, hf⟩, rM, hgM⟩, e⟩ := hφ
  exact ⟨f, M, hM, hf, rM, g, hb, hgM, e⟩

/-- The compression of a regular member, read back on the frame, is the member on the regular lists. -/
theorem regular_cmp {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
    (M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ) (rM : FrameBank.Regular (R := R) M) :
    (R.ι ⊗ₖ (1 : Matrix Yb Yb ℂ)) * FrameBank.cmp (R := R) M * (R.ιᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)) =
      (F.regularProjectionOn sort ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M := by
  have pp : (R.ι * R.ιᴴ) * (R.ι * R.ιᴴ) = R.ι * R.ιᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc R.ιᴴ, R.iso, Matrix.one_mul]
  rw [← R.range]
  calc (R.ι ⊗ₖ (1 : Matrix Yb Yb ℂ)) * FrameBank.cmp (R := R) M * (R.ιᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))
      = ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (M * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Ya Ya ℂ))) := by
        rw [← kron_one_mul, ← kron_one_mul]
        simp only [FrameBank.cmp, Matrix.mul_assoc]
    _ = ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M := by
        rw [rM, ← Matrix.mul_assoc, kron_one_mul, pp]

/-- The compression to the openings is injective for a unitary corner. -/
theorem cmpHom_injective (h_vv : V * Vᴴ = 1)
    {D₁ D₂ : OpenedCarrierData R.specialDaggerFrobenius R.unitValue_eq_leftTrace hV hp}
    {g g' : Matrix (Fin k × D₂.Y) (Fin k × D₁.Y) ℂ} (hg : OpenedCarrierData.IsBimMat D₁ D₂ g)
    (hg' : OpenedCarrierData.IsBimMat D₁ D₂ g')
    (e : OpenedCarrierData.cmpHom g hg = OpenedCarrierData.cmpHom g' hg') : g = g' := by
  have h := congrArg BimCat.mat e
  rw [mat_cmpHom_V R hV hp, mat_cmpHom_V R hV hp] at h
  rw [← cancel_corner h_vv g, h, cancel_corner h_vv g']

/-- **The reading at the last two slots is unique** (Lemma 15.17 of the base change): with at least as many points
of every code as slots of its sort, the last two slots of different sorts and a unitary corner. -/
theorem PairReads.unique (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s))
    (hA : lastTwo sort 0 ≠ lastTwo sort 1) (h_vv : V * Vᴴ = 1) {B : FrameBank (sort := sort) (Y := Y) P}
    {u v : Word L} {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    {f f' : Matrix (F.Tup (lastTwo sort) × wordTy Y v) (F.Tup (lastTwo sort) × wordTy Y u) ℂ}
    (h : PairReads R hV hp P pass B φ f) (h' : PairReads R hV hp P pass B φ f') : f = f' := by
  obtain ⟨M, -, hM, rM, g, hb, hgM, e⟩ := h
  obtain ⟨M', -, hM', rM', g', hb', hgM', e'⟩ := h'
  have hcmp : FrameBank.cmp (R := R) M = FrameBank.cmp (R := R) M' :=
    hgM.symm.trans ((cmpHom_injective h_vv hb hb' (e.symm.trans e')).trans hgM')
  have hQ : (F.regularProjectionOn sort ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * (M - M') = 0 := by
    rw [Matrix.mul_sub, ← regular_cmp M rM, ← regular_cmp M' rM', hcmp, sub_self]
  exact sub_eq_zero.mp ((hM.sub hM').eq_zero_of_regular hcard hA hQ)

/-- **The reading of a map that reads as `f` is `f`.** -/
theorem pairRead_eq (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s))
    (hA : lastTwo sort 0 ≠ lastTwo sort 1) (h_vv : V * Vᴴ = 1) {B : FrameBank (sort := sort) (Y := Y) P}
    {u v : Word L} {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    {f : Matrix (F.Tup (lastTwo sort) × wordTy Y v) (F.Tup (lastTwo sort) × wordTy Y u) ℂ}
    (h : PairReads R hV hp P pass B φ f) : pairRead R hV hp P pass B φ = f := by
  have hex : ∃ f, PairReads R hV hp P pass B φ f := ⟨f, h⟩
  rw [pairRead, dite_eq_left hex]
  exact PairReads.unique hcard hA h_vv hex.choose_spec h

/-- **An actual map reads as its reading.** -/
theorem pairReads_pairRead {B : FrameBank (sort := sort) (Y := Y) P} {u v : Word L}
    {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    (hφ : φ ∈ (pairOpenedAct R hV hp P pass B).actual) :
    PairReads R hV hp P pass B φ (pairRead R hV hp P pass B φ) := by
  have hex := PairReads.of_actual hφ
  rw [pairRead, dite_eq_left hex]
  exact hex.choose_spec

/-- The identity reads as the identity. -/
theorem pairReads_id (B : FrameBank (sort := sort) (Y := Y) P) (u : Word L) :
    PairReads R hV hp P pass B (@CategoryStruct.id (ReadWords.Words (letterRead R hV hp P pass)) _ u) 1 := by
  have e1 : (1 : Matrix (Fin k × wordTy Y u) (Fin k × wordTy Y u) ℂ) =
      FrameBank.cmp (R := R) (1 : Matrix (F.Tup sort × wordTy Y u) (F.Tup sort × wordTy Y u) ℂ) := by
    rw [FrameBank.cmp, Matrix.mul_one, ← Matrix.mul_kronecker_mul, R.iso, Matrix.one_mul, Matrix.one_kronecker_one]
  refine ⟨1, B.id_mem u, pairOpened_one sort, ?_, 1, OpenedCarrierData.isBimMat_one _, e1, ?_⟩
  · unfold FrameBank.Regular
    rw [Matrix.mul_one, Matrix.one_mul]
  · change wordTransport R hV hp P pass (𝟙 (Words.real (letterRead R hV hp P pass) u)) = _
    rw [wordTransport_id]
    exact (OpenedCarrierData.cmpHom_one _).symm

/-- Readings compose. -/
theorem PairReads.comp {B : FrameBank (sort := sort) (Y := Y) P} {u v w : Word L}
    {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    {ψ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ v w}
    {f : Matrix (F.Tup (lastTwo sort) × wordTy Y v) (F.Tup (lastTwo sort) × wordTy Y u) ℂ}
    {g : Matrix (F.Tup (lastTwo sort) × wordTy Y w) (F.Tup (lastTwo sort) × wordTy Y v) ℂ}
    (hφ : PairReads R hV hp P pass B φ f) (hψ : PairReads R hV hp P pass B ψ g) :
    PairReads R hV hp P pass B (φ ≫ ψ) (g * f) := by
  obtain ⟨M, hM, hf, rM, a, ha, haM, e⟩ := hφ
  obtain ⟨N, hN, hg, rN, b, hb, hbN, e'⟩ := hψ
  refine ⟨N * M, B.comp_mem hM hN, hf.mul hg, FrameBank.regular_mul rM rN, b * a, ha.comp hb, ?_, ?_⟩
  · rw [haM, hbN]
    exact FrameBank.cmp_mul rM
  · change wordTransport R hV hp P pass (φ.hom ≫ ψ.hom) = _
    rw [wordTransport_comp, e, e']
    exact OpenedCarrierData.cmpHom_comp ha hb

/-- Readings pass to adjoints. -/
theorem PairReads.adjoint {B : FrameBank (sort := sort) (Y := Y) P} {u v : Word L}
    {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    {f : Matrix (F.Tup (lastTwo sort) × wordTy Y v) (F.Tup (lastTwo sort) × wordTy Y u) ℂ}
    (h : PairReads R hV hp P pass B φ f) :
    PairReads R hV hp P pass B ((ReadWords.dagger (letterRead R hV hp P pass) BimCat.bimMonoidalDagger).adjoint φ)
      fᴴ := by
  obtain ⟨M, hM, hf, rM, a, ha, haM, e⟩ := h
  refine ⟨Mᴴ, B.adjoint_mem hM, hf.adjoint, FrameBank.regular_adjoint rM, aᴴ, ha.adjoint, ?_, ?_⟩
  · rw [haM]
    exact FrameBank.cmp_adjoint M
  · change wordTransport R hV hp P pass (BimCat.adj φ.hom) = _
    rw [wordTransport_adj, e]
    exact OpenedCarrierData.adj_cmpHom ha

/-- Readings pass to the right tensor rule. -/
theorem PairReads.whiskerRight {B : FrameBank (sort := sort) (Y := Y) P} {u v : Word L}
    {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    {f : Matrix (F.Tup (lastTwo sort) × wordTy Y v) (F.Tup (lastTwo sort) × wordTy Y u) ℂ}
    (h : PairReads R hV hp P pass B φ f) (w : Word L) :
    PairReads R hV hp P pass B
      (@MonoidalCategoryStruct.whiskerRight (ReadWords.Words (letterRead R hV hp P pass)) _ _ u v φ w)
      (rtensorMat f (wordTy Y w)) := by
  obtain ⟨M, hM, hf, rM, a, ha, haM, e⟩ := h
  have hr : OpenedCarrierData.IsBimMat (wordData R hV hp P pass (.tensor u w))
      (wordData R hV hp P pass (.tensor v w)) (rtensor w a) :=
    OpenedCarrierData.isBimMat_rtensor (wordData R hV hp P pass u) (wordData R hV hp P pass v)
      (wordData R hV hp P pass w) _ (CodeFamily.compPass_tensor R _ _) (R.compPass_mul' _) (pass (.tensor u w)) _
      (CodeFamily.compPass_tensor R _ _) (R.compPass_mul' _) (pass (.tensor v w)) ha
  refine ⟨rtensorMat M (wordTy Y w), B.rtensor_mem w hM, hf.rtensor _, FrameBank.regular_rtensor rM _,
    rtensor w a, hr, ?_, ?_⟩
  · rw [haM]
    exact (FrameBank.cmp_rtensor M _).symm
  · change wordTransport R hV hp P pass (u := .tensor u w) (v := .tensor v w)
      (φ.hom ▷ Words.real (letterRead R hV hp P pass) w) = _
    rw [← MonoidalCategory.tensorHom_id, wordTransport_tensor, wordTransport_id, e, MonoidalCategory.tensorHom_id,
      ← (word_tensor_rules R hV hp P pass).right w ha hr, Iso.inv_hom_id_assoc]

/-- Readings pass to the left tensor rule, through the passage of the last two slots. -/
theorem PairReads.whiskerLeft {B : FrameBank (sort := sort) (Y := Y) P} {u v : Word L}
    {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    {f : Matrix (F.Tup (lastTwo sort) × wordTy Y v) (F.Tup (lastTwo sort) × wordTy Y u) ℂ}
    (h : PairReads R hV hp P pass B φ f) (w : Word L) :
    PairReads R hV hp P pass B
      (@MonoidalCategoryStruct.whiskerLeft (ReadWords.Words (letterRead R hV hp P pass)) _ _ w u v φ)
      (ltensorMat (F.framePassage (wordCar P w) (lastTwo sort)) f) := by
  obtain ⟨M, hM, hf, rM, a, ha, haM, e⟩ := h
  have hl : OpenedCarrierData.IsBimMat (wordData R hV hp P pass (.tensor w u))
      (wordData R hV hp P pass (.tensor w v)) (ltensor R P w a) :=
    OpenedCarrierData.isBimMat_ltensor (wordData R hV hp P pass w) (wordData R hV hp P pass u)
      (wordData R hV hp P pass v) _ (CodeFamily.compPass_tensor R _ _) (R.compPass_mul' _) (pass (.tensor w u)) _
      (CodeFamily.compPass_tensor R _ _) (R.compPass_mul' _) (pass (.tensor w v)) ha
  refine ⟨_, B.ltensor_mem w hM, hf.ltensor (wordCar P w),
    FrameBank.regular_ltensor _ (FrameBank.compPass_regular (R := R) (P := P) w) rM, ltensor R P w a, hl, ?_, ?_⟩
  · rw [haM]
    exact FrameBank.cmp_ltensor _ (FrameBank.compPass_regular (R := R) (P := P) w) rM
  · change wordTransport R hV hp P pass (u := .tensor w u) (v := .tensor w v)
      (Words.real (letterRead R hV hp P pass) w ◁ φ.hom) = _
    rw [← MonoidalCategory.id_tensorHom, wordTransport_tensor, wordTransport_id, e, MonoidalCategory.id_tensorHom,
      ← (word_tensor_rules R hV hp P pass).left w ha hl, Iso.inv_hom_id_assoc]

/-- **The opening of a natural map reads as its opening on the last two slots**: the opening `1 ⊗ g` of a map `g` of
word carriers natural for the passages of the codes, a member on the frame. -/
theorem pairReads_wordHom (B : FrameBank (sort := sort) (Y := Y) P) {u v : Word L}
    {g : Matrix (wordTy Y v) (wordTy Y u) ℂ} (hg : CodeFamily.Carrier.Hom (wordCar P u) (wordCar P v) g)
    (mem : ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ g) ∈ B.mem u v) :
    PairReads R hV hp P pass B
      (InducedCategory.homMk ((wordIso R hV hp P pass u).hom ≫ wordHom R hV hp P pass hg ≫
        (wordIso R hV hp P pass v).inv) : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v)
      ((1 : Matrix (F.Tup (lastTwo sort)) (F.Tup (lastTwo sort)) ℂ) ⊗ₖ g) := by
  have hn := passNatural_of_hom R hV hp hg (pass u) (pass v)
  refine ⟨_, mem, pairOpened_one_kron g sort, FrameBank.regular_one_kron _, (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ g,
    OpenedCarrierData.isBimMat_opening hn, (FrameBank.cmp_one_kron _).symm, ?_⟩
  change (wordIso R hV hp P pass u).inv ≫ ((wordIso R hV hp P pass u).hom ≫ wordHom R hV hp P pass hg ≫
      (wordIso R hV hp P pass v).inv) ≫ (wordIso R hV hp P pass v).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  exact wordHom_eq_cmpHom hg (OpenedCarrierData.isBimMat_opening hn)

/-- The associator reads as the reassociation on the last two slots. -/
theorem pairReads_associator (B : FrameBank (sort := sort) (Y := Y) P) (u v w : Word L) :
    PairReads R hV hp P pass B
      (@MonoidalCategoryStruct.associator (ReadWords.Words (letterRead R hV hp P pass)) _ _ u v w).hom
      ((1 : Matrix (F.Tup (lastTwo sort)) (F.Tup (lastTwo sort)) ℂ) ⊗ₖ
        (CodeFamily.Carrier.assocMat (wordTy Y u) (wordTy Y v) (wordTy Y w))ᴴ) := by
  have hn := passNatural_of_hom R hV hp
    (CodeFamily.Carrier.Hom.assoc (wordCar P u) (wordCar P v) (wordCar P w)).adjoint
    (pass (.tensor (.tensor u v) w)) (pass (.tensor u (.tensor v w)))
  exact ⟨_, B.assoc_mem u v w, pairOpened_one_kron _ sort, FrameBank.regular_one_kron _, _,
    OpenedCarrierData.isBimMat_opening hn, (FrameBank.cmp_one_kron _).symm,
    (wordTransport_associator (word_coherence R hV hp P pass) u v w).trans
      (wordHom_eq_cmpHom _ (OpenedCarrierData.isBimMat_opening hn))⟩

/-- The left unitor reads as the unitor on the last two slots. -/
theorem pairReads_leftUnitor (B : FrameBank (sort := sort) (Y := Y) P) (u : Word L) :
    PairReads R hV hp P pass B
      (@MonoidalCategoryStruct.leftUnitor (ReadWords.Words (letterRead R hV hp P pass)) _ _ u).hom
      ((1 : Matrix (F.Tup (lastTwo sort)) (F.Tup (lastTwo sort)) ℂ) ⊗ₖ
        (CodeFamily.Carrier.leftUnitorMat (wordTy Y u) : Matrix (wordTy Y u) (wordTy Y (.tensor .empty u)) ℂ)) := by
  have hn := passNatural_of_hom R hV hp (CodeFamily.Carrier.hom_unitor (wordCar P u))
    (pass (.tensor .empty u)) (pass u)
  exact ⟨_, B.leftUnitor_mem u, pairOpened_one_kron _ sort, FrameBank.regular_one_kron _, _,
    OpenedCarrierData.isBimMat_opening hn, (FrameBank.cmp_one_kron _).symm,
    (wordTransport_leftUnitor (word_coherence R hV hp P pass) u).trans
      (wordHom_eq_cmpHom _ (OpenedCarrierData.isBimMat_opening hn))⟩

/-- The right unitor reads as the unitor on the last two slots. -/
theorem pairReads_rightUnitor (B : FrameBank (sort := sort) (Y := Y) P) (u : Word L) :
    PairReads R hV hp P pass B
      (@MonoidalCategoryStruct.rightUnitor (ReadWords.Words (letterRead R hV hp P pass)) _ _ u).hom
      ((1 : Matrix (F.Tup (lastTwo sort)) (F.Tup (lastTwo sort)) ℂ) ⊗ₖ
        (CodeFamily.Carrier.rightUnitorMat (wordTy Y u) : Matrix (wordTy Y u) (wordTy Y (.tensor u .empty)) ℂ)) := by
  have hn := passNatural_of_hom R hV hp (CodeFamily.Carrier.hom_rightUnitor (wordCar P u))
    (pass (.tensor u .empty)) (pass u)
  exact ⟨_, B.rightUnitor_mem u, pairOpened_one_kron _ sort, FrameBank.regular_one_kron _, _,
    OpenedCarrierData.isBimMat_opening hn, (FrameBank.cmp_one_kron _).symm,
    (wordTransport_rightUnitor (word_coherence R hV hp P pass) u).trans
      (wordHom_eq_cmpHom _ (OpenedCarrierData.isBimMat_opening hn))⟩

section Laws

variable (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) (hA : lastTwo sort 0 ≠ lastTwo sort 1)
  (h_vv : V * Vᴴ = 1) {B : FrameBank (sort := sort) (Y := Y) P}

include hcard hA h_vv

/-- **The reading at the last two slots is a functor on the actual maps** (Lemma 15.17 of the base change): it
takes composites to products. -/
theorem pairRead_comp {u v w : Word L} {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    {ψ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ v w}
    (hφ : φ ∈ (pairOpenedAct R hV hp P pass B).actual) (hψ : ψ ∈ (pairOpenedAct R hV hp P pass B).actual) :
    pairRead R hV hp P pass B (φ ≫ ψ) = pairRead R hV hp P pass B ψ * pairRead R hV hp P pass B φ :=
  pairRead_eq hcard hA h_vv ((pairReads_pairRead hφ).comp (pairReads_pairRead hψ))

/-- The pair reading of an identity is the identity. -/
theorem pairRead_id (u : Word L) :
    pairRead R hV hp P pass B (@CategoryStruct.id (ReadWords.Words (letterRead R hV hp P pass)) _ u) = 1 :=
  pairRead_eq hcard hA h_vv (pairReads_id B u)

/-- **The reading at the last two slots takes adjoints to adjoints.** -/
theorem pairRead_adjoint {u v : Word L} {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    (hφ : φ ∈ (pairOpenedAct R hV hp P pass B).actual) :
    pairRead R hV hp P pass B
        ((ReadWords.dagger (letterRead R hV hp P pass) BimCat.bimMonoidalDagger).adjoint φ) =
      (pairRead R hV hp P pass B φ)ᴴ :=
  pairRead_eq hcard hA h_vv (pairReads_pairRead hφ).adjoint

/-- **The reading at the last two slots takes the right whiskering to the right tensor rule.** -/
theorem pairRead_whiskerRight {u v : Word L} {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    (hφ : φ ∈ (pairOpenedAct R hV hp P pass B).actual) (w : Word L) :
    pairRead R hV hp P pass B
        (@MonoidalCategoryStruct.whiskerRight (ReadWords.Words (letterRead R hV hp P pass)) _ _ u v φ w) =
      rtensorMat (pairRead R hV hp P pass B φ) (wordTy Y w) :=
  pairRead_eq hcard hA h_vv ((pairReads_pairRead hφ).whiskerRight w)

/-- **The reading at the last two slots takes the left whiskering to the left tensor rule** through the passage of the
last two slots. -/
theorem pairRead_whiskerLeft {u v : Word L} {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    (hφ : φ ∈ (pairOpenedAct R hV hp P pass B).actual) (w : Word L) :
    pairRead R hV hp P pass B
        (@MonoidalCategoryStruct.whiskerLeft (ReadWords.Words (letterRead R hV hp P pass)) _ _ w u v φ) =
      ltensorMat (F.framePassage (wordCar P w) (lastTwo sort)) (pairRead R hV hp P pass B φ) :=
  pairRead_eq hcard hA h_vv ((pairReads_pairRead hφ).whiskerLeft w)

/-- **The reading of the opening of a natural map is its opening on the last two slots.** -/
theorem pairRead_wordHom {u v : Word L} {g : Matrix (wordTy Y v) (wordTy Y u) ℂ}
    (hg : CodeFamily.Carrier.Hom (wordCar P u) (wordCar P v) g)
    (mem : ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ g) ∈ B.mem u v) :
    pairRead R hV hp P pass B
        (InducedCategory.homMk ((wordIso R hV hp P pass u).hom ≫ wordHom R hV hp P pass hg ≫
          (wordIso R hV hp P pass v).inv) : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v) =
      (1 : Matrix (F.Tup (lastTwo sort)) (F.Tup (lastTwo sort)) ℂ) ⊗ₖ g :=
  pairRead_eq hcard hA h_vv (pairReads_wordHom B hg mem)

/-- The pair reading of the associator is the identity tensored with the reassociation matrix. -/
theorem pairRead_associator (u v w : Word L) :
    pairRead R hV hp P pass B
        (@MonoidalCategoryStruct.associator (ReadWords.Words (letterRead R hV hp P pass)) _ _ u v w).hom =
      (1 : Matrix (F.Tup (lastTwo sort)) (F.Tup (lastTwo sort)) ℂ) ⊗ₖ
        (CodeFamily.Carrier.assocMat (wordTy Y u) (wordTy Y v) (wordTy Y w))ᴴ :=
  pairRead_eq hcard hA h_vv (pairReads_associator B u v w)

/-- The pair reading of the left unitor is the identity tensored with the left unitor matrix. -/
theorem pairRead_leftUnitor (u : Word L) :
    pairRead R hV hp P pass B
        (@MonoidalCategoryStruct.leftUnitor (ReadWords.Words (letterRead R hV hp P pass)) _ _ u).hom =
      (1 : Matrix (F.Tup (lastTwo sort)) (F.Tup (lastTwo sort)) ℂ) ⊗ₖ
        (CodeFamily.Carrier.leftUnitorMat (wordTy Y u) : Matrix (wordTy Y u) (wordTy Y (.tensor .empty u)) ℂ) :=
  pairRead_eq hcard hA h_vv (pairReads_leftUnitor B u)

/-- The pair reading of the right unitor is the identity tensored with the right unitor matrix. -/
theorem pairRead_rightUnitor (u : Word L) :
    pairRead R hV hp P pass B
        (@MonoidalCategoryStruct.rightUnitor (ReadWords.Words (letterRead R hV hp P pass)) _ _ u).hom =
      (1 : Matrix (F.Tup (lastTwo sort)) (F.Tup (lastTwo sort)) ℂ) ⊗ₖ
        (CodeFamily.Carrier.rightUnitorMat (wordTy Y u) : Matrix (wordTy Y u) (wordTy Y (.tensor u .empty)) ℂ) :=
  pairRead_eq hcard hA h_vv (pairReads_rightUnitor B u)

end Laws

section PaletteRead

open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed Word

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr} (D : PaletteFrameData Pal F Y)
  (adj : Pal.AdjointClosed) (hP : D.SlotPassesBank P) (fin : D.RaysFinite sort)

/-- **The reading at the last two slots of a map actual over the opened members of the palette is a member** at the
frame of the last two slots (Lemma 15.17: the bundle at the last pair of slots is the full lift read at a point of the
slots before them), when every code has a point whose state is a member. -/
theorem pairRead_mem (pt : ∀ s, F.X s)
    (hpt : ∀ s : σ, (Matrix.of fun (d : F.X s) (_ : Unit) => if d = pt s then (1 : ℂ) else 0) ∈
      Pal.currentCodeMapBank (shores (.empty : Word (Letter Pal))) (shores (D.codeWord s))
        (currents (.empty : Word (Letter Pal))) (currents (D.codeWord s)) (emptyChart q) (D.codeChart s))
    {u v : Word L} {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    (hφ : φ ∈ (pairOpenedAct R hV hp P pass (D.bankFrameBank sort adj hP fin)).actual) :
    pairRead R hV hp P pass (D.bankFrameBank sort adj hP fin) φ ∈ D.bank (lastTwo sort) u v := by
  obtain ⟨M, hM, hf, -⟩ := pairReads_pairRead hφ
  exact PairOpened.mem D adj pt hpt hf hM

end PaletteRead

end Reading

end SymPlGH.Evaluation.Odd.Fine
