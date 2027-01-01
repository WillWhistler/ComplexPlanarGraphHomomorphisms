module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresent
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedFrameWord
public import SymPlGH.Evaluation.Frames.Frame
public import SymPlGH.Evaluation.Odd.Structure.OpenedReader

/-!
# The passage of the pairs through a carrier is natural for the merge of a pair (Lemmas 13.19 and 15.17)

Lemma 13.19 (the product law of the passage of a frame through a carrier, which for frames follows by
cabling and restricting; opened points: moving `γ_i(d)` from the left to the right of `Y` by `c_Y` equals passing `d`
through `Y` and merging it into that same slot there), Section 15 (lifts at independent slots, the
other slots supplying their units, passed literally).

Let `Pc` be a carrier of a family `F` of COPY codes on two sorts, and consider `n` pairs of slots of the two sorts, with
the frame `frameMul (pairSlotSorts n)` read on the points of the pairs through `pairSlotTupEquiv`.

* `slotPairsPass_block_eq_cable`: the passage of the `n` pairs through the carrier (`slotPairsPass`) is the cabled
  passage of the frame of the pairs;
* `slotPairsPass_rowSum`, `slotPairsPass_unitFlip`: the units of the pairs pass the carrier, so a point of the pairs
  constant off the pair `j` passes at `j` only, by the passage of one pair (`slotPairPass`);
* `slotPairsPass_frameMul`: the product law of the frame of the pairs, on the points of the pairs;
* `slotPairsPass_merge_blocks`, `slotPairsPass_mul_merge`: for the merge `pM` of a pair into the pair at `j` (the left
  multiplication of the frame of the pairs by the point of the pair at `j`), merging and then passing the `n` pairs is
  passing the pair, then the `n` pairs, then merging;
* `slotPairsPass_adjoint_merge`: the same with the pairs passing back, for a unitary passage of the pairs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open SymPlGH.Evaluation.Odd.Structure (leftMulM)
open scoped Matrix Kronecker

section PairsCable

variable {F : CodeFamily Bool} {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : F.Carrier Y)

/-! ### Rearrangements of sums of blocks -/

private theorem sum_sum_mul_smul {A B : Type} [Fintype A] [Fintype B] (c : A → ℂ) (d : B → A → ℂ)
    (M : B → Matrix Y Y ℂ) : ∑ b, (∑ a, c a * d b a) • M b = ∑ a, c a • ∑ b, d b a • M b := by
  simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

private theorem smul_sum_sum_smul_mul {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (c : A → ℂ)
    (m : B → C → ℂ) (U : B → A → Matrix Y Y ℂ) (V : C → Matrix Y Y ℂ) :
    ∑ a, c a • ∑ b, ∑ k, m b k • (U b a * V k) = ∑ b, ∑ k, m b k • ((∑ a, c a • U b a) * V k) := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_mul, Matrix.smul_mul]
  rw [sum_rotate_three]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm (c a)]

private theorem sum_sum_ite_smul {A Q C : Type} [Fintype A] [Fintype Q] [DecidableEq Q] [Fintype C] (κ : A → Q)
    (m : A → C → ℂ) (W : Q → Matrix Y Y ℂ) (V : C → Matrix Y Y ℂ) :
    ∑ q, ∑ h, (∑ a, (if κ a = q then (1 : ℂ) else 0) * m a h) • (W q * V h) =
      ∑ a, ∑ h, m a h • (W (κ a) * V h) := by
  simp only [Finset.sum_smul, ite_mul, one_mul, zero_mul, ite_smul, zero_smul]
  rw [sum_rotate_three]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_comm

private theorem sum_pairs_succ {P M : Type} [Fintype P] [AddCommMonoid M] (n : ℕ) (φ : (Fin (n + 1) → P) → M) :
    ∑ f, φ f = ∑ f₀, ∑ f', φ (Fin.cons f₀ f') := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => P).sum_comp, Fintype.sum_prod_type]
  rfl

/-- From `A M = L Q`, with `A` an isometry and `Q'` a right inverse of `Q`: `Aᴴ L = M Q'`. -/
private theorem adjoint_mul_eq_of_mul_eq {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq β] [DecidableEq γ] {A : Matrix α β ℂ} {M : Matrix β δ ℂ} {L : Matrix α γ ℂ} {Q : Matrix γ δ ℂ}
    {Q' : Matrix δ γ ℂ} (h : A * M = L * Q) (hQ : Q * Q' = 1) (hA : Aᴴ * A = 1) : Aᴴ * L = M * Q' := by
  calc Aᴴ * L = Aᴴ * L * (Q * Q') := by rw [hQ, Matrix.mul_one]
    _ = Aᴴ * (L * Q) * Q' := by simp only [Matrix.mul_assoc]
    _ = Aᴴ * (A * M) * Q' := by rw [h]
    _ = M * Q' := by rw [← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul]

/-! ### The units of the pairs pass the carrier -/

/-- **The units of one pair pass the carrier**: the blocks of the passage of a pair sum to the identity along each
row (the row sums of the magic arrays of the two sorts). -/
theorem slotPairPass_rowSum (q : F.X false × F.X true) : ∑ p, passageBlock (slotPairPass Pc) q p = 1 := by
  obtain ⟨q₁, q₂⟩ := q
  rw [Fintype.sum_prod_type]
  simp only [slotPairPass, passageBlock_successiveCablePassage, ← Finset.mul_sum, (Pc.magic true).rowSum,
    Matrix.mul_one, (Pc.magic false).rowSum]

/-- The passage of `n + 1` pairs: the first pair, then the others, in blocks. -/
theorem slotPairsPass_block_succ (n : ℕ) (g f : Fin (n + 1) → F.X false × F.X true) :
    passageBlock (slotPairsPass Pc (n + 1)) g f =
      passageBlock (slotPairPass Pc) (g 0) (f 0) * passageBlock (slotPairsPass Pc n) (Fin.tail g) (Fin.tail f) :=
  rfl

/-- **The units of the pairs pass the carrier**: the blocks of the passage of `n` pairs sum to the identity along each
row. -/
theorem slotPairsPass_rowSum : ∀ (n : ℕ) (g : Fin n → F.X false × F.X true),
    ∑ f, passageBlock (slotPairsPass Pc n) g f = 1
  | 0, g => by
    rw [Fintype.sum_unique]
    ext y z
    simp [slotPairsPass, passageBlock, Matrix.one_apply]
  | n + 1, g => by
    rw [sum_pairs_succ]
    simp only [slotPairsPass_block_succ, Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum, slotPairsPass_rowSum n,
      Matrix.mul_one, slotPairPass_rowSum]

/-- **A point of the pairs constant off the pair `j` passes the carrier at `j` only** (Lemma 13.19, opened points; the
units at the other pairs pass literally): the blocks of the passage of `n` pairs, summed over the points with the pair
`p` at `j`, are the block of the passage of one pair. -/
theorem slotPairsPass_unitFlip : ∀ (n : ℕ) (j : Fin n) (g : Fin n → F.X false × F.X true) (p : F.X false × F.X true),
    ∑ f, (if f j = p then (1 : ℂ) else 0) • passageBlock (slotPairsPass Pc n) g f =
      passageBlock (slotPairPass Pc) (g j) p
  | 0, j, _, _ => j.elim0
  | n + 1, j, g, p => by
    rw [sum_pairs_succ]
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp only [slotPairsPass_block_succ, Fin.cons_zero, Fin.tail_cons, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_irrel, Finset.sum_const_zero, ← Finset.mul_sum, slotPairsPass_rowSum Pc n, Matrix.mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · simp only [slotPairsPass_block_succ, Fin.cons_zero, Fin.tail_cons, Fin.cons_succ, ← Matrix.mul_smul,
        ← Finset.mul_sum, slotPairsPass_unitFlip n j' (Fin.tail g) p, ← Finset.sum_mul, slotPairPass_rowSum,
        Matrix.one_mul]
      rfl

/-! ### The passage of the pairs is the cable of the frame of the pairs -/

private theorem cableBlocks_of_eq_zero {k : ℕ} (hk : k = 0) {C : Fin k → Type} (P : ∀ i, Matrix (Y × C i) (C i × Y) ℂ)
    (a c : ∀ i, C i) : cableBlocks P a c = 1 := by
  subst hk
  simp [cableBlocks]

/-- **The passage of `n` pairs is the cabled passage of the frame of the pairs** (Lemma 13.19: for a word take
successive passages), read on the points of the pairs by `pairSlotTupEquiv`. -/
theorem slotPairsPass_block_eq_cable : ∀ (n : ℕ) (g f : Fin n → F.X false × F.X true),
    passageBlock (slotPairsPass Pc n) g f =
      cableBlocks (fun i => Pc.pass (pairSlotSorts n i)) ((pairSlotTupEquiv F n).symm g)
        ((pairSlotTupEquiv F n).symm f)
  | 0, g, f => by
    rw [cableBlocks_of_eq_zero (Nat.mul_zero 2)]
    ext y z
    simp [slotPairsPass, passageBlock, Matrix.one_apply]
  | n + 1, g, f => by
    rw [slotPairsPass_block_succ, slotPairsPass_block_eq_cable n, cableBlocks_succ, cableBlocks_succ,
      ← Matrix.mul_assoc]
    rfl

/-- **The product law of the frame of the pairs** (Lemma 13.19, product law of the cabled passage
`frameMul_cable`), on the points of the pairs:
`∑_g m(g; h, k) B(a, g) = ∑_{h₂, k₂} m(a; h₂, k₂) B(h₂, h) B(k₂, k)` for the blocks `B` of the passage of the pairs. -/
theorem slotPairsPass_frameMul (n : ℕ) (a h k : Fin n → F.X false × F.X true) :
    ∑ g, F.frameMul (pairSlotSorts n) ((pairSlotTupEquiv F n).symm g)
        ((pairSlotTupEquiv F n).symm h, (pairSlotTupEquiv F n).symm k) • passageBlock (slotPairsPass Pc n) a g =
      ∑ h₂, ∑ k₂, F.frameMul (pairSlotSorts n) ((pairSlotTupEquiv F n).symm a)
          ((pairSlotTupEquiv F n).symm h₂, (pairSlotTupEquiv F n).symm k₂) •
        (passageBlock (slotPairsPass Pc n) h₂ h * passageBlock (slotPairsPass Pc n) k₂ k) := by
  simp only [slotPairsPass_block_eq_cable]
  calc ∑ g, F.frameMul (pairSlotSorts n) ((pairSlotTupEquiv F n).symm g)
          ((pairSlotTupEquiv F n).symm h, (pairSlotTupEquiv F n).symm k) •
        cableBlocks (fun i => Pc.pass (pairSlotSorts n i)) ((pairSlotTupEquiv F n).symm a)
          ((pairSlotTupEquiv F n).symm g)
      = ∑ c, F.frameMul (pairSlotSorts n) c ((pairSlotTupEquiv F n).symm h, (pairSlotTupEquiv F n).symm k) •
          cableBlocks (fun i => Pc.pass (pairSlotSorts n i)) ((pairSlotTupEquiv F n).symm a) c :=
        Fintype.sum_equiv (pairSlotTupEquiv F n).symm _ _ fun _ => rfl
    _ = ∑ x', ∑ y', F.frameMul (pairSlotSorts n) ((pairSlotTupEquiv F n).symm a) (x', y') •
          (cableBlocks (fun i => Pc.pass (pairSlotSorts n i)) x' ((pairSlotTupEquiv F n).symm h) *
            cableBlocks (fun i => Pc.pass (pairSlotSorts n i)) y' ((pairSlotTupEquiv F n).symm k)) :=
        F.frameMul_cable Pc.pass Pc.magic Pc.braid (pairSlotSorts n) _ _ _
    _ = _ := Eq.symm (Fintype.sum_equiv (pairSlotTupEquiv F n).symm _ _ fun _ =>
          Fintype.sum_equiv (pairSlotTupEquiv F n).symm _ _ fun _ => rfl)

/-! ### The merge of a pair passes the carrier -/

/-- The merge of a pair into the pair at `j`, on the points of the pairs: the sum over the points of the pairs with
the merged pair at `j`. -/
theorem slotPairsMerge_apply (n : ℕ) (j : Fin n)
    (pM : Matrix (Fin n → F.X false × F.X true) ((F.X false × F.X true) × (Fin n → F.X false × F.X true)) ℂ)
    (hpM : ∀ f' pf, pM f' pf = leftMulM (F.frameMul (pairSlotSorts n))
      (fun x => if (pairSlotTupEquiv F n x) j = pf.1 then 1 else 0)
      ((pairSlotTupEquiv F n).symm f') ((pairSlotTupEquiv F n).symm pf.2))
    (f' h : Fin n → F.X false × F.X true) (q : F.X false × F.X true) :
    pM f' (q, h) = ∑ h₂, (if h₂ j = q then (1 : ℂ) else 0) *
      F.frameMul (pairSlotSorts n) ((pairSlotTupEquiv F n).symm f')
        ((pairSlotTupEquiv F n).symm h₂, (pairSlotTupEquiv F n).symm h) := by
  rw [hpM]
  simp only [leftMulM, Matrix.of_apply]
  refine Fintype.sum_equiv (pairSlotTupEquiv F n) _ _ fun x => ?_
  simp only [Equiv.symm_apply_apply]
  exact mul_comm _ _

/-- **Merging a pair and passing the pairs, in blocks** (Lemma 13.19, opened points, with the product law): for the
merge `pM` of a pair into the pair at `j`,
`∑_g pM(g; p, f) B(f'', g) = ∑_{q, h} pM(f''; q, h) β(q, p) B(h, f)`, with `B` the blocks of the passage of the `n`
pairs and `β` those of the passage of one pair. -/
theorem slotPairsPass_merge_blocks (n : ℕ) (j : Fin n)
    (pM : Matrix (Fin n → F.X false × F.X true) ((F.X false × F.X true) × (Fin n → F.X false × F.X true)) ℂ)
    (hpM : ∀ f' pf, pM f' pf = leftMulM (F.frameMul (pairSlotSorts n))
      (fun x => if (pairSlotTupEquiv F n x) j = pf.1 then 1 else 0)
      ((pairSlotTupEquiv F n).symm f') ((pairSlotTupEquiv F n).symm pf.2))
    (f'' f : Fin n → F.X false × F.X true) (p : F.X false × F.X true) :
    ∑ g, pM g (p, f) • passageBlock (slotPairsPass Pc n) f'' g =
      ∑ q, ∑ h, pM f'' (q, h) • (passageBlock (slotPairPass Pc) q p * passageBlock (slotPairsPass Pc n) h f) := by
  simp only [slotPairsMerge_apply n j pM hpM]
  rw [sum_sum_ite_smul, sum_sum_mul_smul]
  simp only [slotPairsPass_frameMul]
  rw [smul_sum_sum_smul_mul]
  simp only [slotPairsPass_unitFlip]

/-- The passage of a pair followed by the passage of `n` pairs, in blocks. -/
theorem slotPairPass_pairsPass_apply (n : ℕ) (y z : Y) (q p : F.X false × F.X true)
    (h f : Fin n → F.X false × F.X true) :
    ((slotPairPass Pc ⊗ₖ (1 : Matrix (Fin n → F.X false × F.X true) (Fin n → F.X false × F.X true) ℂ)).submatrix
        (Equiv.prodAssoc Y (F.X false × F.X true) (Fin n → F.X false × F.X true)).symm
        (Equiv.prodAssoc (F.X false × F.X true) Y (Fin n → F.X false × F.X true)).symm *
      ((1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ) ⊗ₖ slotPairsPass Pc n).submatrix id
        (Equiv.prodAssoc (F.X false × F.X true) (Fin n → F.X false × F.X true) Y)) (y, (q, h)) ((p, f), z) =
      (passageBlock (slotPairPass Pc) q p * passageBlock (slotPairsPass Pc n) h f) y z := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply,
    Equiv.prodAssoc_apply, id_eq, Matrix.kronecker_apply, Matrix.one_apply, passageBlock, mul_ite, ite_mul, mul_one,
    one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_const_zero,
    Finset.mem_univ, ite_true]

/-- **Merging a pair and then passing the pairs is passing the pair, then the pairs, then merging** (Lemma 13.19,
opened points: moving the merged point past the carrier equals passing it through the carrier and merging it into the
same slot there): with `pM` the merge of a pair into the pair at `j`,
`P_n (pM ⊗ 1_Y) = (1_Y ⊗ pM) (P_1 ⊗ 1) (1 ⊗ P_n)`, regrouped, for the passages `P_n` of `n` pairs and `P_1` of one
pair. -/
theorem slotPairsPass_mul_merge (n : ℕ) (j : Fin n)
    (pM : Matrix (Fin n → F.X false × F.X true) ((F.X false × F.X true) × (Fin n → F.X false × F.X true)) ℂ)
    (hpM : ∀ f' pf, pM f' pf = leftMulM (F.frameMul (pairSlotSorts n))
      (fun x => if (pairSlotTupEquiv F n x) j = pf.1 then 1 else 0)
      ((pairSlotTupEquiv F n).symm f') ((pairSlotTupEquiv F n).symm pf.2)) :
    slotPairsPass Pc n * (pM ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ pM) *
          (slotPairPass Pc ⊗ₖ (1 : Matrix (Fin n → F.X false × F.X true) (Fin n → F.X false × F.X true) ℂ)).submatrix
            (Equiv.prodAssoc Y (F.X false × F.X true) (Fin n → F.X false × F.X true)).symm
            (Equiv.prodAssoc (F.X false × F.X true) Y (Fin n → F.X false × F.X true)).symm *
        ((1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ) ⊗ₖ slotPairsPass Pc n).submatrix id
          (Equiv.prodAssoc (F.X false × F.X true) (Fin n → F.X false × F.X true) Y) := by
  ext ⟨y₀, f''⟩ ⟨⟨p, f⟩, z⟩
  have key := congrFun (congrFun (slotPairsPass_merge_blocks Pc n j pM hpM f'' f p) y₀) z
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at key
  have hL : (slotPairsPass Pc n * (pM ⊗ₖ (1 : Matrix Y Y ℂ))) (y₀, f'') ((p, f), z) =
      ∑ g, pM g (p, f) * passageBlock (slotPairsPass Pc n) f'' g y₀ z := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun g _ => mul_comm _ _
  have hR : (((1 : Matrix Y Y ℂ) ⊗ₖ pM) *
          (slotPairPass Pc ⊗ₖ (1 : Matrix (Fin n → F.X false × F.X true) (Fin n → F.X false × F.X true) ℂ)).submatrix
            (Equiv.prodAssoc Y (F.X false × F.X true) (Fin n → F.X false × F.X true)).symm
            (Equiv.prodAssoc (F.X false × F.X true) Y (Fin n → F.X false × F.X true)).symm *
        ((1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ) ⊗ₖ slotPairsPass Pc n).submatrix id
          (Equiv.prodAssoc (F.X false × F.X true) (Fin n → F.X false × F.X true) Y)) (y₀, f'') ((p, f), z) =
      ∑ q, ∑ h, pM f'' (q, h) * (passageBlock (slotPairPass Pc) q p * passageBlock (slotPairsPass Pc n) h f) y₀ z := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Fintype.sum_prod_type]
    simp only [slotPairPass_pairsPass_apply]
  exact hL.trans (key.trans hR.symm)

/-- **The merge of a pair commutes with the pairs passing back** (the inverse passage): for a unitary passage of the
`n` pairs, `P_nᴴ (1_Y ⊗ pM) (P_1 ⊗ 1) = (pM ⊗ 1_Y) (1 ⊗ P_nᴴ)`, regrouped. -/
theorem slotPairsPass_adjoint_merge (n : ℕ) (j : Fin n)
    (pM : Matrix (Fin n → F.X false × F.X true) ((F.X false × F.X true) × (Fin n → F.X false × F.X true)) ℂ)
    (hpM : ∀ f' pf, pM f' pf = leftMulM (F.frameMul (pairSlotSorts n))
      (fun x => if (pairSlotTupEquiv F n x) j = pf.1 then 1 else 0)
      ((pairSlotTupEquiv F n).symm f') ((pairSlotTupEquiv F n).symm pf.2))
    (hU : (slotPairsPass Pc n)ᴴ * slotPairsPass Pc n = 1) (hU' : slotPairsPass Pc n * (slotPairsPass Pc n)ᴴ = 1) :
    (slotPairsPass Pc n)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ pM) *
        (slotPairPass Pc ⊗ₖ (1 : Matrix (Fin n → F.X false × F.X true) (Fin n → F.X false × F.X true) ℂ)).submatrix
          (Equiv.prodAssoc Y (F.X false × F.X true) (Fin n → F.X false × F.X true)).symm
          (Equiv.prodAssoc (F.X false × F.X true) Y (Fin n → F.X false × F.X true)).symm =
      (pM ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ) ⊗ₖ (slotPairsPass Pc n)ᴴ).submatrix
          (Equiv.prodAssoc (F.X false × F.X true) (Fin n → F.X false × F.X true) Y) id := by
  have hQ : ((1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ) ⊗ₖ slotPairsPass Pc n).submatrix id
        (Equiv.prodAssoc (F.X false × F.X true) (Fin n → F.X false × F.X true) Y) *
      ((1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ) ⊗ₖ (slotPairsPass Pc n)ᴴ).submatrix
        (Equiv.prodAssoc (F.X false × F.X true) (Fin n → F.X false × F.X true) Y) id = 1 := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hU', Matrix.one_kronecker_one,
      Matrix.submatrix_id_id]
  rw [Matrix.mul_assoc]
  exact adjoint_mul_eq_of_mul_eq (slotPairsPass_mul_merge Pc n j pM hpM) hQ hU

end PairsCable

end SymPlGH.Evaluation.Odd.Codes
