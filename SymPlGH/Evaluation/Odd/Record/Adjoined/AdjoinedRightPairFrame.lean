module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightFrame
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightOld
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPairs

/-!
# The right action of a pair of the adjoined frame through the passage (Section 15)

Lemmas 13.19 and 15.17 (the frame
product: the second factor passes the first by the crossings, the slots multiply by COPY; the right action of the
frame through the inverse passage of a carrier).

For a family `F` of COPY codes on two sorts:

* `FrameChain.sum_cableBlocks_two`, `FrameChain.rightActM_of_read`, `FrameChain.rightActM_pairRead`: summed over the
  labels with given points at two slots, a cable of magic arrays leaves the blocks of the two slots; the right action
  through the inverse passage of the indicator of a point of a pair read at two slots is the sum of the right
  multiplications by the points of the pair beside the adjoint blocks of the pair passing the carrier
  (`rightActM_adjoined_pairPt`, `rightActM_pairs_pairPt`, `rightActM_pair_pt`: in the adjoined frame, in the frame of
  the pairs and in the frame of one pair);
* `FrameChain.frameProd_slotPoints`, `FrameChain.rightMulM_slotPoints`: the points at two slots multiply to the
  indicator of both, and their right multiplications compose;
* `FrameChain.rightMulM_adjoined_pairSlot`, `FrameChain.rightMulM_adjoined_pairPt`: in the adjoined frame the right
  multiplication by a point of a pair is the identity of the old tuple beside the right multiplication of the frame of
  the pairs (`FrameChain.pairsRight`): the multiplier does not pass the old slots, which come first;
* `FrameChain.rightMul_headPoint`, `FrameChain.rightMul_twoHead`, `FrameChain.rightMul_headConst`: the right
  multiplication of a frame by a point at the first slot, by points at the first two slots, and by an element
  constant in the first slot;
* `FrameChain.cableBlocks_successiveCarrier_apply`: the cable of the successive passages of two strands;
* `FrameChain.pairsRight_succ`, `FrameChain.pairsRight_zero`: the right multiplication of the frame of the pairs by
  a point of a later pair is that of the later pairs beside the identity of the first; by a point of the first pair it
  is the pair passing back through the later pairs, as a carrier (`FrameChain.pairCarrier`), then the right
  multiplication of the first pair (`pairRightMul_apply`);
* `FrameChain.pairRight_conj_apply`, `FrameChain.pairsRight_conj_apply`: the right multiplications conjugated by the
  passage of the pairs through a carrier are the right actions through the inverse passage;
* `FrameChain.slotPairPass_tensor_block`: the pair passing a tensor of carriers passes the second, then the first.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Opened
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply ofEquiv_mul mul_ofEquiv)
open scoped Matrix Kronecker

namespace FrameChain

section CableTwo

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **Two points at two slots passing a cable**: summing the cable over the labels with the given points at the two
slots, the other slots pass freely and the blocks of the two slots remain, in the order of the slots. -/
theorem sum_cableBlocks_two : ∀ {N : ℕ} {D : Fin N → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (P : ∀ i, Matrix (Y × D i) (D i × Y) ℂ), (∀ i c, ∑ a, passageBlock (P i) a c = 1) →
    ∀ (k₁ k₂ : Fin N), k₁ < k₂ → ∀ (a₁ : D k₁) (a₂ : D k₂) (t : ∀ i, D i),
      ∑ b : (∀ i, D i), ((if b k₁ = a₁ then (1 : ℂ) else 0) * (if b k₂ = a₂ then (1 : ℂ) else 0)) •
        cableBlocks P b t = passageBlock (P k₁) a₁ (t k₁) * passageBlock (P k₂) a₂ (t k₂)
  | 0, _, _, _, _, _, k₁, _, _, _, _, _ => k₁.elim0
  | N + 1, D, _, _, P, h, k₁, k₂, hk, a₁, a₂, t => by
    rw [← (Fin.consEquiv D).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, cableBlocks_succ]
    obtain ⟨k₂', rfl⟩ : ∃ k₂' : Fin N, k₂ = k₂'.succ := by
      rcases Fin.eq_zero_or_eq_succ k₂ with rfl | ⟨k₂', rfl⟩
      · exact absurd hk (Fin.not_lt_zero _)
      · exact ⟨k₂', rfl⟩
    rcases Fin.eq_zero_or_eq_succ k₁ with rfl | ⟨k₁', rfl⟩
    · have hs := sum_cableBlocks_slot (fun i => P i.succ) (fun i => h i.succ) k₂' a₂ (fun i => t i.succ)
      simp only [Fin.cons_zero, Fin.cons_succ]
      calc ∑ x : D 0, ∑ y : (∀ i : Fin N, D i.succ), ((if x = a₁ then (1 : ℂ) else 0) *
            (if y k₂' = a₂ then (1 : ℂ) else 0)) •
            (passageBlock (P 0) x (t 0) * cableBlocks (fun i => P i.succ) y fun i => t i.succ)
          = ∑ x : D 0, (if x = a₁ then (1 : ℂ) else 0) • (passageBlock (P 0) x (t 0) *
              ∑ y : (∀ i : Fin N, D i.succ), (if y k₂' = a₂ then (1 : ℂ) else 0) •
                cableBlocks (fun i => P i.succ) y fun i => t i.succ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Matrix.mul_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Matrix.mul_smul, smul_smul]
        _ = passageBlock (P 0) a₁ (t 0) * passageBlock (P k₂'.succ) a₂ (t k₂'.succ) := by
            simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hs ⊢
            rw [hs]
    · have ih := sum_cableBlocks_two (fun i => P i.succ) (fun i => h i.succ) k₁' k₂' (Fin.succ_lt_succ_iff.mp hk) a₁ a₂
        (fun i => t i.succ)
      simp only [Fin.cons_succ, Fin.cons_zero]
      calc ∑ x : D 0, ∑ y : (∀ i : Fin N, D i.succ), ((if y k₁' = a₁ then (1 : ℂ) else 0) *
            (if y k₂' = a₂ then (1 : ℂ) else 0)) •
            (passageBlock (P 0) x (t 0) * cableBlocks (fun i => P i.succ) y fun i => t i.succ)
          = ∑ x : D 0, passageBlock (P 0) x (t 0) * ∑ y : (∀ i : Fin N, D i.succ),
              ((if y k₁' = a₁ then (1 : ℂ) else 0) * (if y k₂' = a₂ then (1 : ℂ) else 0)) •
                cableBlocks (fun i => P i.succ) y fun i => t i.succ := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Matrix.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Matrix.mul_smul]
        _ = passageBlock (P k₁'.succ) a₁ (t k₁'.succ) * passageBlock (P k₂'.succ) a₂ (t k₂'.succ) := by
            rw [ih, ← Finset.sum_mul, h 0 (t 0), Matrix.one_mul]

end CableTwo

section RightRead

variable (F : CodeFamily Bool) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The right action through the inverse passage of an indicator read through the slots**: when the cable, summed
over the labels with a given reading, is a block of the reading, the right action of the indicator of a reading is
the sum of the right multiplications by the indicators of the readings, beside the adjoint blocks. -/
theorem rightActM_of_read {N : ℕ} (sort : Fin N → Bool) (P : F.Carrier Y) {Q : Type} [Fintype Q] [DecidableEq Q]
    (π : F.Tup sort → Q) (B : Q → Q → Matrix Y Y ℂ)
    (hR : ∀ q t, ∑ b, (if π b = q then (1 : ℂ) else 0) • cableBlocks (fun i => P.pass (sort i)) b t = B q (π t))
    (q : Q) :
    rightActM (F.frameMul sort) (F.framePassage P sort)ᴴ (fun b => if π b = q then 1 else 0) =
      ∑ q', rightMulM (F.frameMul sort) (fun b => if π b = q' then 1 else 0) ⊗ₖ (B q q')ᴴ := by
  ext ⟨k₁, w⟩ ⟨k₂, w'⟩
  simp only [rightActM, of_apply, Matrix.sum_apply, kroneckerMap_apply, rightMulM, Matrix.conjTranspose_apply]
  show ∑ s, F.frameMul sort k₁ (k₂, s) * ∑ b, star (cableBlocks (fun i => P.pass (sort i)) b s w' w) *
      (if π b = q then 1 else 0) = _
  have e : ∀ s : F.Tup sort, ∑ b, star (cableBlocks (fun i => P.pass (sort i)) b s w' w) *
      (if π b = q then (1 : ℂ) else 0) = star (B q (π s) w' w) := by
    intro s
    have h := congrFun (congrFun (hR q s) w') w
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
    rw [← h, star_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  simp only [e, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (π s) (fun a' _ ha => by simp [Ne.symm ha]) (by simp)]
  simp

end RightRead


section SlotPoints

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **The frame product of the points at two slots, the earlier first**, is the indicator of both points. -/
theorem frameProd_slotPoints : ∀ {N : ℕ} (s : Fin N → σ) (k₁ k₂ : Fin N), k₁ < k₂ → ∀ (a : F.X (s k₁))
    (b : F.X (s k₂)), F.frameProd s (slotPoint F s k₁ a) (slotPoint F s k₂ b) =
      fun z => slotPoint F s k₁ a z * slotPoint F s k₂ b z
  | 0, _, k₁, _, _, _, _ => k₁.elim0
  | N + 1, s, k₁, k₂, hk, a, b => by
    rcases Fin.eq_zero_or_eq_succ k₁ with rfl | ⟨k₁', rfl⟩
    · rw [frameProd_slotPoint_zero]
      funext z
      simp only [slotPoint]
      split_ifs <;> simp
    · obtain ⟨k₂', rfl⟩ : ∃ k₂' : Fin N, k₂ = k₂'.succ := by
        rcases Fin.eq_zero_or_eq_succ k₂ with rfl | ⟨k₂', rfl⟩
        · exact absurd hk (Fin.not_lt_zero _)
        · exact ⟨k₂', rfl⟩
      have ih := frameProd_slotPoints (fun i : Fin N => s i.succ) k₁' k₂' (Fin.succ_lt_succ_iff.mp hk) a b
      show F.frameProd s (F.headConst s (slotPoint F (fun i : Fin N => s i.succ) k₁' a))
          (F.headConst s (slotPoint F (fun i : Fin N => s i.succ) k₂' b)) = _
      rw [F.frameProd_headConst, ih]
      rfl

/-- **The right multiplication by the indicator of the points at two slots** is the right multiplication by the point
at the later slot after that at the earlier slot. -/
theorem rightMulM_slotPoints {N : ℕ} (s : Fin N → σ) (k₁ k₂ : Fin N) (hk : k₁ < k₂) (a : F.X (s k₁))
    (b : F.X (s k₂)) :
    rightMulM (F.frameMul s) (fun z => slotPoint F s k₁ a z * slotPoint F s k₂ b z) =
      rightMulM (F.frameMul s) (slotPoint F s k₂ b) * rightMulM (F.frameMul s) (slotPoint F s k₁ a) := by
  rw [rightMulM_mul (F.frameMul s) (fun i a b d => F.frameMul_assoc s i a b d), ← frameProd_slotPoints F s k₁ k₂ hk]
  rfl

end SlotPoints

section PairRead

variable (F : CodeFamily Bool) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Casting a point of sort `c` to sort `false` along `c = false` equals `y` iff the point is the cast of `y` back. -/
theorem cast_eq_iff_bool {c : Bool} (h : c = false) (x : F.X c) (y : F.X false) :
    cast (congrArg F.X h) x = y ↔ x = cast (congrArg F.X h.symm) y := by
  subst h
  rfl

/-- Casting a point of sort `c` to sort `true` along `c = true` equals `y` iff the point is the cast of `y` back. -/
theorem cast_eq_iff_bool' {c : Bool} (h : c = true) (x : F.X c) (y : F.X true) :
    cast (congrArg F.X h) x = y ↔ x = cast (congrArg F.X h.symm) y := by
  subst h
  rfl

/-- A block of the passage of a carrier is invariant under recasting the sort along an equality. -/
theorem passageBlock_cast_bool {c d : Bool} (P : F.Carrier Y) (h : c = d) (y : F.X d) (x : F.X c) :
    passageBlock (P.pass c) (cast (congrArg F.X h.symm) y) x = passageBlock (P.pass d) y (cast (congrArg F.X h) x) := by
  subst h
  rfl

/-- **A pair read at two slots**: the indicator of a point of the pair is the product of the points at the two
slots. -/
theorem pairRead_eq_slots {N : ℕ} (s : Fin N → Bool) (k₁ k₂ : Fin N) (hs₁ : s k₁ = false) (hs₂ : s k₂ = true)
    (π : F.Tup s → F.X false × F.X true) (h₁ : ∀ b, (π b).1 = cast (congrArg F.X hs₁) (b k₁))
    (h₂ : ∀ b, (π b).2 = cast (congrArg F.X hs₂) (b k₂)) (q : F.X false × F.X true) (b : F.Tup s) :
    (if π b = q then (1 : ℂ) else 0) =
      slotPoint F s k₁ (cast (congrArg F.X hs₁.symm) q.1) b * slotPoint F s k₂ (cast (congrArg F.X hs₂.symm) q.2) b
          := by
  have e : π b = q ↔ b k₁ = cast (congrArg F.X hs₁.symm) q.1 ∧ b k₂ = cast (congrArg F.X hs₂.symm) q.2 := by
    rw [Prod.ext_iff, h₁, h₂, cast_eq_iff_bool F hs₁, cast_eq_iff_bool' F hs₂]
  simp only [slotPoint, e, ite_and, mul_ite, mul_one, mul_zero]
  split_ifs <;> simp_all

/-- **The cable summed over a point of a pair read at two slots** is the block of the pair. -/
theorem pairRead_cable {N : ℕ} (s : Fin N → Bool) (k₁ k₂ : Fin N) (hk : k₁ < k₂) (hs₁ : s k₁ = false)
    (hs₂ : s k₂ = true) (π : F.Tup s → F.X false × F.X true) (h₁ : ∀ b, (π b).1 = cast (congrArg F.X hs₁) (b k₁))
    (h₂ : ∀ b, (π b).2 = cast (congrArg F.X hs₂) (b k₂)) (P : F.Carrier Y) (q : F.X false × F.X true)
    (t : F.Tup s) :
    ∑ b, (if π b = q then (1 : ℂ) else 0) • cableBlocks (fun i => P.pass (s i)) b t =
      passageBlock (slotPairPass P) q (π t) := by
  simp only [pairRead_eq_slots F s k₁ k₂ hs₁ hs₂ π h₁ h₂ q, slotPoint]
  rw [sum_cableBlocks_two (fun i => P.pass (s i)) (fun i c => (P.magic (s i)).columnSum c) k₁ k₂ hk,
    passageBlock_cast_bool F P hs₁, passageBlock_cast_bool F P hs₂, ← h₁, ← h₂]
  rfl

/-- **The right action of a point of a pair read at two slots through the inverse passage.** -/
theorem rightActM_pairRead {N : ℕ} (s : Fin N → Bool) (k₁ k₂ : Fin N) (hk : k₁ < k₂) (hs₁ : s k₁ = false)
    (hs₂ : s k₂ = true) (π : F.Tup s → F.X false × F.X true) (h₁ : ∀ b, (π b).1 = cast (congrArg F.X hs₁) (b k₁))
    (h₂ : ∀ b, (π b).2 = cast (congrArg F.X hs₂) (b k₂)) (P : F.Carrier Y) (q : F.X false × F.X true) :
    rightActM (F.frameMul s) (F.framePassage P s)ᴴ (fun b => if π b = q then 1 else 0) =
      ∑ q', rightMulM (F.frameMul s) (fun b => if π b = q' then 1 else 0) ⊗ₖ
        (passageBlock (slotPairPass P) q q')ᴴ :=
  rightActM_of_read F s P π (fun q q' => passageBlock (slotPairPass P) q q')
    (pairRead_cable F s k₁ k₂ hk hs₁ hs₂ π h₁ h₂ P) q

end PairRead

section Sorts

variable (F : CodeFamily Bool) (O : OuterOpening F)

/-- In the sorts of `n` pair slots, the `j`-th pair has sorts `false` at `2j` and `true` at `2j + 1`. -/
theorem pairSlotSorts_pair : ∀ (n : ℕ) (j : Fin n),
    pairSlotSorts n ⟨2 * j, by omega⟩ = false ∧ pairSlotSorts n ⟨2 * j + 1, by omega⟩ = true
  | 0, j => j.elim0
  | n + 1, j => by
    refine Fin.cases ⟨rfl, rfl⟩ (fun j' => ?_) j
    have ih := pairSlotSorts_pair n j'
    have e1 : (⟨2 * (j'.succ : ℕ), by omega⟩ : Fin (2 * (n + 1))) = (⟨2 * j', by omega⟩ : Fin (2 * n)).succ.succ :=
      Fin.ext (by simp; omega)
    have e2 : (⟨2 * (j'.succ : ℕ) + 1, by omega⟩ : Fin (2 * (n + 1))) =
        (⟨2 * j' + 1, by omega⟩ : Fin (2 * n)).succ.succ := Fin.ext (by simp; omega)
    rw [e1, e2]
    exact ih

/-- Equality of dependent pairs over sort `false` gives equality of the second entries after a cast. -/
theorem eq_cast_of_sigma {c : Bool} (h : c = false) (x : F.X false) (y : F.X c)
    (e : (⟨false, x⟩ : Σ b, F.X b) = ⟨c, y⟩) : x = cast (congrArg F.X h) y := by
  subst h
  exact eq_of_heq (Sigma.mk.inj_iff.mp e).2

/-- Equality of dependent pairs over sort `true` gives equality of the second entries after a cast. -/
theorem eq_cast_of_sigma' {c : Bool} (h : c = true) (x : F.X true) (y : F.X c)
    (e : (⟨true, x⟩ : Σ b, F.X b) = ⟨c, y⟩) : x = cast (congrArg F.X h) y := by
  subst h
  exact eq_of_heq (Sigma.mk.inj_iff.mp e).2

end Sorts


section PairActs

variable (F : CodeFamily Bool) {Y : Type} [Fintype Y] [DecidableEq Y] (O : OuterOpening F)

/-- **The right action of a point of a pair of the adjoined frame through the inverse passage**: the right
multiplications by the points of the pair, beside the adjoint blocks of the pair passing the carrier. -/
theorem rightActM_adjoined_pairPt (P : F.Carrier Y) (n : ℕ) (jj : Fin n) (q : F.X false × F.X true) :
    rightActM (F.frameMul (adjoinedSort F O n)) (F.framePassage P (adjoinedSort F O n))ᴴ
        (fun z => if (adjoinedTupEquiv F O n z).2 jj = q then 1 else 0) =
      ∑ q', rightMulM (F.frameMul (adjoinedSort F O n))
          (fun z => if (adjoinedTupEquiv F O n z).2 jj = q' then 1 else 0) ⊗ₖ
        (passageBlock (slotPairPass P) q q')ᴴ :=
  rightActM_pairRead F (adjoinedSort F O n) ⟨O.n + 2 + 2 * jj, by omega⟩ ⟨O.n + 2 + 2 * jj + 1, by omega⟩
    (Fin.mk_lt_mk.mpr (by omega)) (adjoinedSort_pair F O n jj).1 (adjoinedSort_pair F O n jj).2
    (fun z => (adjoinedTupEquiv F O n z).2 jj)
    (fun z => eq_cast_of_sigma F (adjoinedSort_pair F O n jj).1 _ _ (adjoinedTupEquiv_pair F O n z jj).1)
    (fun z => eq_cast_of_sigma' F (adjoinedSort_pair F O n jj).2 _ _ (adjoinedTupEquiv_pair F O n z jj).2) P q

/-- The point of a pair of the frame of the pairs, read at its two slots. -/
theorem pairSlotTupEquiv_fst (n : ℕ) (x : F.Tup (pairSlotSorts n)) (j : Fin n) :
    (⟨false, (pairSlotTupEquiv F n x j).1⟩ : Σ b, F.X b) = ⟨pairSlotSorts n ⟨2 * j, by omega⟩, x ⟨2 * j, by omega⟩⟩
        := by
  have h := pairSlotTupEquiv_symm_fst F n (pairSlotTupEquiv F n x) j ⟨2 * j, by omega⟩ rfl
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

/-- The second point of the `j`-th pair of a tuple of pair slots is its entry at `2j + 1`. -/
theorem pairSlotTupEquiv_snd (n : ℕ) (x : F.Tup (pairSlotSorts n)) (j : Fin n) :
    (⟨true, (pairSlotTupEquiv F n x j).2⟩ : Σ b, F.X b) =
      ⟨pairSlotSorts n ⟨2 * j + 1, by omega⟩, x ⟨2 * j + 1, by omega⟩⟩ := by
  have h := pairSlotTupEquiv_symm_snd F n (pairSlotTupEquiv F n x) j ⟨2 * j + 1, by omega⟩ rfl
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

/-- **The right action of a point of a pair of the frame of the pairs through the inverse passage.** -/
theorem rightActM_pairs_pairPt (P : F.Carrier Y) (n : ℕ) (j : Fin n) (q : F.X false × F.X true) :
    rightActM (F.frameMul (pairSlotSorts n)) (F.framePassage P (pairSlotSorts n))ᴴ
        (fun x => if pairSlotTupEquiv F n x j = q then 1 else 0) =
      ∑ q', rightMulM (F.frameMul (pairSlotSorts n)) (fun x => if pairSlotTupEquiv F n x j = q' then 1 else 0) ⊗ₖ
        (passageBlock (slotPairPass P) q q')ᴴ :=
  rightActM_pairRead F (pairSlotSorts n) ⟨2 * j, by omega⟩ ⟨2 * j + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    (pairSlotSorts_pair n j).1 (pairSlotSorts_pair n j).2 (fun x => pairSlotTupEquiv F n x j)
    (fun x => eq_cast_of_sigma F (pairSlotSorts_pair n j).1 _ _ (pairSlotTupEquiv_fst F n x j))
    (fun x => eq_cast_of_sigma' F (pairSlotSorts_pair n j).2 _ _ (pairSlotTupEquiv_snd F n x j)) P q

/-- **The right action of a point of the frame of one pair through the inverse passage.** -/
theorem rightActM_pair_pt (P : F.Carrier Y) (q : F.X false × F.X true) :
    rightActM (F.frameMul ![false, true]) (F.framePassage P ![false, true])ᴴ
        (fun x => if pairTupEquiv' F x = q then 1 else 0) =
      ∑ q', rightMulM (F.frameMul ![false, true]) (fun x => if pairTupEquiv' F x = q' then 1 else 0) ⊗ₖ
        (passageBlock (slotPairPass P) q q')ᴴ :=
  rightActM_pairRead F ![false, true] 0 1 (by decide) rfl rfl (pairTupEquiv' F) (fun _ => rfl) (fun _ => rfl) P q

end PairActs


section PairSlots

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (O : OuterOpening F)

/-- The right multiplication by the point of an old code at a place, along an equality of the sorts. -/
theorem placeMulR_old_letter (w : List (Bool ⊕ τ)) (p : Fin w.length) {c b : Bool} (e : c = b)
    (h : w.get p = Sum.inl c) (hb : w.get p = Sum.inl b) (a : F.X b) :
    (F.toFrob.sum G M).placeMulR w p (Sum.inl c) h (pointInd (oldPoint F G M c (cast (congrArg F.X e.symm) a))) =
      (F.toFrob.sum G M).placeMulR w p (Sum.inl b) hb (pointInd (oldPoint F G M b a)) := by
  subst e
  rfl

include G M in
/-- **The right multiplication of the adjoined frame by the point at a slot of the pairs**, on the old tuples and the
pairs: the identity of the old tuple beside the right multiplication of the frame of the pairs by the point at the
slot. -/
theorem rightMulM_adjoined_pairSlot (n : ℕ) (k : Fin (O.n + 2 * n + 2)) (i : ℕ) (hi : i < 2 * n)
    (hki : (k : ℕ) = i + (O.n + 2)) (b : Bool) (hb : adjoinedSort F O n k = b) (hb' : pairSlotSorts n ⟨i, hi⟩ = b)
    (a : F.X b) (o o' : F.Tup O.sort) (f f' : Fin n → F.X false × F.X true) :
    rightMulM (F.frameMul (adjoinedSort F O n)) (slotPoint F (adjoinedSort F O n) k (cast (congrArg F.X hb.symm) a))
        ((adjoinedTupEquiv F O n).symm (o, f)) ((adjoinedTupEquiv F O n).symm (o', f')) =
      (if o = o' then 1 else 0) * rightMulM (F.frameMul (pairSlotSorts n))
        (slotPoint F (pairSlotSorts n) ⟨i, hi⟩ (cast (congrArg F.X hb'.symm) a))
        ((pairSlotTupEquiv F n).symm f) ((pairSlotTupEquiv F n).symm f') := by
  have hu : (oldWord τ O.sort).length = O.n + 2 := sortWord_length _
  have hk' : (k : ℕ) < (oldWord τ (adjoinedSort F O n)).length := by
    rw [sortWord_length]
    exact k.isLt
  have hk'' : (k : ℕ) < (oldWord τ O.sort ++ oldWord τ (pairSlotSorts n)).length := by
    rw [List.length_append, hu, sortWord_length]
    omega
  have hi' : i < (oldWord τ (pairSlotSorts n)).length := by
    rw [sortWord_length]
    exact hi
  have hj' : i + (oldWord τ O.sort).length < (oldWord τ O.sort ++ oldWord τ (pairSlotSorts n)).length := by
    rw [List.length_append, hu, sortWord_length]
    omega
  have hpi : (oldWord τ (pairSlotSorts n)).get ⟨i, hi'⟩ = Sum.inl (pairSlotSorts n ⟨i, hi⟩) :=
    sortWord_get (fun j => (Sum.inl (pairSlotSorts n j) : Bool ⊕ τ)) ⟨i, hi⟩
  have hpk : (oldWord τ (pairSlotSorts n)).get ⟨i, hi'⟩ = Sum.inl (adjoinedSort F O n k) := by
    rw [hpi, hb', hb]
  have hcj : (oldWord τ O.sort ++ oldWord τ (pairSlotSorts n)).get ⟨i + (oldWord τ O.sort).length, hj'⟩ =
      Sum.inl (adjoinedSort F O n k) := (get_append_add _ _ _ hj' hi').trans hpk
  have hc'' : (oldWord τ O.sort ++ oldWord τ (pairSlotSorts n)).get ⟨k, hk''⟩ = Sum.inl (adjoinedSort F O n k) :=
    (congrArg _ (Fin.ext (by simp only; omega))).trans hcj
  rw [rightMulM_frameMul_slotPoint F G M _ k hk' (sortWord_get _ k),
    placeMulR_congr_word _ (oldWord_adjoinedSort F O n) k hk' hk'' _ _ hc'',
    rightMulM_frameMul_slotPoint F G M _ ⟨i, hi⟩ hi' hpi]
  simp only [submatrix_apply]
  have ez := adjoinedWordEquiv_eq F G M O n ((adjoinedTupEquiv F O n).symm (o, f))
  have ez' := adjoinedWordEquiv_eq F G M O n ((adjoinedTupEquiv F O n).symm (o', f'))
  simp only [Equiv.apply_symm_apply] at ez ez'
  rw [show (Equiv.cast (congrArg (F.toFrob.sum G M).word (oldWord_adjoinedSort F O n)))
      ((tupWord F G M (adjoinedSort F O n)).symm ((adjoinedTupEquiv F O n).symm (o, f))) = _ from ez,
    show (Equiv.cast (congrArg (F.toFrob.sum G M).word (oldWord_adjoinedSort F O n)))
      ((tupWord F G M (adjoinedSort F O n)).symm ((adjoinedTupEquiv F O n).symm (o', f'))) = _ from ez',
    placeMulR_congr_place _ _ (show (⟨k, hk''⟩ : Fin (oldWord τ O.sort ++ oldWord τ (pairSlotSorts n)).length) =
      ⟨i + (oldWord τ O.sort).length, hj'⟩ from Fin.ext (by simp only; omega)) _ hc'' hcj,
    (F.toFrob.sum G M).placeMulR_append_right_apply _ _ i hi' hj' _ hpk hcj, wordProj_oldWord F G M,
    Matrix.one_apply, placeMulR_old_letter F G M _ _ hb hpk (hpi.trans (congrArg Sum.inl hb')),
    placeMulR_old_letter F G M _ _ hb' hpi (hpi.trans (congrArg Sum.inl hb'))]
  simp only [Equiv.apply_eq_iff_eq]

/-- **The right multiplication of the frame of `n` pairs by a point of the pair `j`**, on the points of the pairs. -/
def pairsRight (n : ℕ) (j : Fin n) (q : F.X false × F.X true) :
    Matrix (Fin n → F.X false × F.X true) (Fin n → F.X false × F.X true) ℂ :=
  (rightMulM (F.frameMul (pairSlotSorts n)) (fun x => if pairSlotTupEquiv F n x j = q then 1 else 0)).submatrix
    (pairSlotTupEquiv F n).symm (pairSlotTupEquiv F n).symm

/-- The right multiplication of the frame of the pairs by a point of a pair, by the points at its two slots. -/
theorem pairsRight_eq_slots (n : ℕ) (j : Fin n) (q : F.X false × F.X true) :
    pairsRight F n j q = (rightMulM (F.frameMul (pairSlotSorts n))
        (slotPoint F (pairSlotSorts n) ⟨2 * j + 1, by omega⟩ (cast (congrArg F.X (pairSlotSorts_pair n j).2.symm)
            q.2)) *
      rightMulM (F.frameMul (pairSlotSorts n))
        (slotPoint F (pairSlotSorts n) ⟨2 * j, by omega⟩ (cast (congrArg F.X (pairSlotSorts_pair n j).1.symm)
            q.1))).submatrix
      (pairSlotTupEquiv F n).symm (pairSlotTupEquiv F n).symm := by
  rw [pairsRight, ← rightMulM_slotPoints F _ _ _ (Fin.mk_lt_mk.mpr (by omega))]
  congr 2
  funext x
  exact pairRead_eq_slots F (pairSlotSorts n) ⟨2 * j, by omega⟩ ⟨2 * j + 1, by omega⟩ (pairSlotSorts_pair n j).1
    (pairSlotSorts_pair n j).2 (fun x => pairSlotTupEquiv F n x j)
    (fun x => eq_cast_of_sigma F (pairSlotSorts_pair n j).1 _ _ (pairSlotTupEquiv_fst F n x j))
    (fun x => eq_cast_of_sigma' F (pairSlotSorts_pair n j).2 _ _ (pairSlotTupEquiv_snd F n x j)) q x

include G M in
/-- **The right multiplication of the adjoined frame by a point of a pair**, on the old tuples and the pairs: the
identity of the old tuple beside the right multiplication of the frame of the pairs. -/
theorem rightMulM_adjoined_pairPt (n : ℕ) (jj : Fin n) (q : F.X false × F.X true) (o o' : F.Tup O.sort)
    (f f' : Fin n → F.X false × F.X true) :
    rightMulM (F.frameMul (adjoinedSort F O n)) (fun z => if (adjoinedTupEquiv F O n z).2 jj = q then 1 else 0)
        ((adjoinedTupEquiv F O n).symm (o, f)) ((adjoinedTupEquiv F O n).symm (o', f')) =
      (if o = o' then 1 else 0) * pairsRight F n jj q f f' := by
  have hfun : (fun z => if (adjoinedTupEquiv F O n z).2 jj = q then (1 : ℂ) else 0) = fun z =>
      slotPoint F (adjoinedSort F O n) ⟨O.n + 2 + 2 * jj, by omega⟩
          (cast (congrArg F.X (adjoinedSort_pair F O n jj).1.symm) q.1) z *
        slotPoint F (adjoinedSort F O n) ⟨O.n + 2 + 2 * jj + 1, by omega⟩
          (cast (congrArg F.X (adjoinedSort_pair F O n jj).2.symm) q.2) z := by
    funext z
    exact pairRead_eq_slots F (adjoinedSort F O n) _ _ (adjoinedSort_pair F O n jj).1 (adjoinedSort_pair F O n jj).2
      (fun z => (adjoinedTupEquiv F O n z).2 jj)
      (fun z => eq_cast_of_sigma F (adjoinedSort_pair F O n jj).1 _ _ (adjoinedTupEquiv_pair F O n z jj).1)
      (fun z => eq_cast_of_sigma' F (adjoinedSort_pair F O n jj).2 _ _ (adjoinedTupEquiv_pair F O n z jj).2) q z
  rw [hfun, rightMulM_slotPoints F _ _ _ (Fin.mk_lt_mk.mpr (by omega)), Matrix.mul_apply,
    ← (adjoinedTupEquiv F O n).symm.sum_comp, Fintype.sum_prod_type, pairsRight_eq_slots, submatrix_apply,
    Matrix.mul_apply, ← (pairSlotTupEquiv F n).symm.sum_comp]
  simp only [rightMulM_adjoined_pairSlot F G M O n ⟨O.n + 2 + 2 * jj, by omega⟩ (2 * jj) (by omega)
      (by simp only; omega) false (adjoinedSort_pair F O n jj).1 (pairSlotSorts_pair n jj).1,
    rightMulM_adjoined_pairSlot F G M O n ⟨O.n + 2 + 2 * jj + 1, by omega⟩ (2 * jj + 1) (by omega)
      (by simp only; omega) true (adjoinedSort_pair F O n jj).2 (pairSlotSorts_pair n jj).2]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mul_sum]

end PairSlots

section HeadPoints

variable (F : CodeFamily Bool)

/-- A sum against the indicator of a point collapses to the value at that point. -/
theorem sum_shape_collapse {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] (c : A) (G : A → B → ℂ) :
    ∑ a, ∑ b, G a b * (if a = c then 1 else 0) = ∑ b, G c b := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- A sum against a kernel whose row sums are the indicator of `z` collapses to the value at `z`. -/
theorem sum_shape_unit {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] (z : A) (H : A → ℂ) (K : A → B → ℂ)
    (hK : ∀ a, ∑ b, K a b = if z = a then 1 else 0) :
    ∑ b, ∑ a, H a * K a b = H z := by
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hK, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **The right multiplication by a point at the first slot**, on the points: the point crosses the later slots back
and multiplies the first slot. -/
theorem rightMul_headPoint {N : ℕ} (t : Fin (N + 1) → Bool) (Z a : F.Tup t) (c : F.X (t 0)) :
    ∑ y, F.frameMul t Z (a, y) * (if y 0 = c then 1 else 0) =
      (if a 0 = Z 0 then 1 else 0) * F.headCross t (Fin.tail Z) (Fin.tail a) (Z 0) c := by
  rw [F.sum_tup_succ t]
  by_cases h : a 0 = Z 0
  · have e : ∀ (y₀ : F.X (t 0)) (y' : F.Tup (fun i : Fin N => t i.succ)),
        F.frameMul t Z (a, Fin.cons y₀ y') * (if (Fin.cons y₀ y' : F.Tup t) 0 = c then 1 else 0) =
          (∑ x, F.headCross t x (Fin.tail a) (Z 0) y₀ *
            F.frameMul (fun i : Fin N => t i.succ) (Fin.tail Z) (x, y')) * (if y₀ = c then 1 else 0) := by
      intro y₀ y'
      rw [F.frameMul_succ]
      simp only [h, ↓reduceIte, Fin.cons_zero, Fin.tail_cons]
    refine (Finset.sum_congr rfl fun y₀ _ => Finset.sum_congr rfl fun y' _ => e y₀ y').trans ?_
    refine (sum_shape_collapse c (fun y₀ y' => ∑ x, F.headCross t x (Fin.tail a) (Z 0) y₀ *
      F.frameMul (fun i : Fin N => t i.succ) (Fin.tail Z) (x, y'))).trans ?_
    refine (sum_shape_unit (Fin.tail Z) (fun x => F.headCross t x (Fin.tail a) (Z 0) c)
      (fun x y' => F.frameMul (fun i : Fin N => t i.succ) (Fin.tail Z) (x, y'))
      (fun x => F.frame_mul_unit _ _ _)).trans ?_
    simp [h]
  · have e : ∀ (y₀ : F.X (t 0)) (y' : F.Tup (fun i : Fin N => t i.succ)), F.frameMul t Z (a, Fin.cons y₀ y') = 0 :=
      fun y₀ y' => by
        rw [F.frameMul_succ]
        simp only [h, ↓reduceIte]
    simp [e, h]

/-- **The right multiplication by the points of the first two slots**, on the points: the point at the first slot
crosses the later slots back (the second slot, then the others), the point at the second slot crosses the later slots
back, and both multiply. -/
theorem rightMul_twoHead {N : ℕ} (t : Fin (N + 2) → Bool) (Z X : F.Tup t) (c₀ : F.X (t 0))
    (c₁ : F.X (t (Fin.succ 0))) :
    ∑ y, F.frameMul t Z (X, y) * ((if y 0 = c₀ then 1 else 0) * (if y (Fin.succ 0) = c₁ then 1 else 0)) =
      (if X 0 = Z 0 then 1 else 0) * ∑ a, (passageBlock (F.cross (t (Fin.succ 0)) (t 0)) (Z (Fin.succ 0))
          (X (Fin.succ 0)) * cableBlocks (fun i => F.cross (t i.succ.succ) (t 0)) a (fun i => X i.succ.succ)) (Z 0) c₀ *
        cableBlocks (fun i => F.cross (t i.succ.succ) (t (Fin.succ 0))) (fun i => Z i.succ.succ) a (Z (Fin.succ 0))
            c₁ := by
  rw [F.sum_tup_succ t]
  by_cases h : X 0 = Z 0
  · have e : ∀ (y₀ : F.X (t 0)) (y' : F.Tup (fun i : Fin (N + 1) => t i.succ)),
        F.frameMul t Z (X, Fin.cons y₀ y') * ((if (Fin.cons y₀ y' : F.Tup t) 0 = c₀ then 1 else 0) *
          (if (Fin.cons y₀ y' : F.Tup t) (Fin.succ 0) = c₁ then 1 else 0)) =
          (∑ x, F.headCross t x (Fin.tail X) (Z 0) y₀ *
            (F.frameMul (fun i : Fin (N + 1) => t i.succ) (Fin.tail Z) (x, y') * (if y' 0 = c₁ then 1 else 0))) *
            (if y₀ = c₀ then 1 else 0) := by
      intro y₀ y'
      rw [F.frameMul_succ]
      simp only [h, ↓reduceIte, Fin.cons_zero, Fin.tail_cons, Fin.cons_succ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    refine (Finset.sum_congr rfl fun y₀ _ => Finset.sum_congr rfl fun y' _ => e y₀ y').trans ?_
    refine (sum_shape_collapse c₀ (fun y₀ y' => ∑ x, F.headCross t x (Fin.tail X) (Z 0) y₀ *
      (F.frameMul (fun i : Fin (N + 1) => t i.succ) (Fin.tail Z) (x, y') * (if y' 0 = c₁ then 1 else 0)))).trans ?_
    have hs : ∀ x : F.Tup (fun i : Fin (N + 1) => t i.succ),
        ∑ y', F.frameMul (fun i : Fin (N + 1) => t i.succ) (Fin.tail Z) (x, y') * (if y' 0 = c₁ then 1 else 0) =
          (if x 0 = Z (Fin.succ 0) then 1 else 0) *
            F.headCross (fun i : Fin (N + 1) => t i.succ) (Fin.tail (Fin.tail Z)) (Fin.tail x) (Z (Fin.succ 0)) c₁ :=
      fun x => rightMul_headPoint F _ (Fin.tail Z) x c₁
    calc ∑ y', ∑ x, F.headCross t x (Fin.tail X) (Z 0) c₀ *
          (F.frameMul (fun i : Fin (N + 1) => t i.succ) (Fin.tail Z) (x, y') * (if y' 0 = c₁ then 1 else 0))
        = ∑ x, F.headCross t x (Fin.tail X) (Z 0) c₀ * ((if x 0 = Z (Fin.succ 0) then 1 else 0) *
            F.headCross (fun i : Fin (N + 1) => t i.succ) (Fin.tail (Fin.tail Z)) (Fin.tail x) (Z (Fin.succ 0)) c₁)
                := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm.trans (congrArg _ (hs x))
      _ = ∑ x₀, ∑ a, F.headCross t (Fin.cons x₀ a) (Fin.tail X) (Z 0) c₀ *
            ((if x₀ = Z (Fin.succ 0) then 1 else 0) *
            F.headCross (fun i : Fin (N + 1) => t i.succ) (Fin.tail (Fin.tail Z)) a (Z (Fin.succ 0)) c₁) :=
          F.sum_tup_succ (fun i : Fin (N + 1) => t i.succ) _
      _ = ∑ a, F.headCross t (Fin.cons (Z (Fin.succ 0)) a) (Fin.tail X) (Z 0) c₀ *
            F.headCross (fun i : Fin (N + 1) => t i.succ) (Fin.tail (Fin.tail Z)) a (Z (Fin.succ 0)) c₁ := by
          refine Eq.trans (Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun a _ =>
            (mul_left_comm _ _ _ : _ = (if x₀ = Z (Fin.succ 0) then (1 : ℂ) else 0) * _)) ?_
          rw [Finset.sum_eq_single (Z (Fin.succ 0))
            (fun b _ hb => by simp only [hb, ↓reduceIte, zero_mul, Finset.sum_const_zero])
            (fun hz => absurd (Finset.mem_univ _) hz)]
          simp only [↓reduceIte, one_mul]
      _ = _ := by
          simp only [h, ↓reduceIte, one_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [CodeFamily.headCross, cableBlocks_succ]
          rfl
  · have e : ∀ (y₀ : F.X (t 0)) (y' : F.Tup (fun i : Fin (N + 1) => t i.succ)),
        F.frameMul t Z (X, Fin.cons y₀ y') = 0 := fun y₀ y' => by
      rw [F.frameMul_succ]
      simp only [h, ↓reduceIte]
    simp [e, h]

end HeadPoints

section SuccCable

/-- Reordering a fourfold finite sum. -/
theorem sum_perm4 {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (g : A → B → C → D → ℂ) :
    ∑ d, ∑ c, ∑ b, ∑ a, g a b c d = ∑ a, ∑ b, ∑ d, ∑ c, g a b c d :=
  calc ∑ d, ∑ c, ∑ b, ∑ a, g a b c d = ∑ d, ∑ c, ∑ a, ∑ b, g a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ c, ∑ b, g a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ c, ∑ b, g a b c d := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ d, ∑ c, g a b c d := Finset.sum_congr rfl fun _ _ =>
        (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Entrywise formula for a block of the passage of successive carriers. -/
theorem passageBlock_successiveCarrier_apply {U : Type} [Fintype U] (A : Matrix (X × U) (U × X) ℂ)
    (B : Matrix (Y × U) (U × Y) ℂ) (u u' : U) (x x' : X) (y y' : Y) :
    passageBlock (successiveCarrierPassage A B) u u' (x, y) (x', y') = ∑ m, A (x, m) (u', x') * B (y, u) (m, y') := by
  simp only [passageBlock, successiveCarrierPassage, successiveCablePassage, Matrix.conjTranspose_apply,
    Matrix.mul_apply, star_sum, star_mul', star_star]

/-- **The cable of successive carriers**: a strand of two carriers passing a cable passes it with each carrier, the
labels of the cable between the two passing in between. -/
theorem cableBlocks_successiveCarrier_apply : ∀ {N : ℕ} {D : Fin N → Type} [∀ i, Fintype (D i)]
    (A : ∀ i, Matrix (X × D i) (D i × X) ℂ) (B : ∀ i, Matrix (Y × D i) (D i × Y) ℂ) (a c : ∀ i, D i) (x x' : X)
    (y y' : Y),
    cableBlocks (fun i => successiveCarrierPassage (A i) (B i)) a c (x, y) (x', y') =
      ∑ m, cableBlocks A m c x x' * cableBlocks B a m y y'
  | 0, D, _, A, B, a, c, x, x', y, y' => by
    have hu : Unique (∀ i : Fin 0, D i) := Pi.uniqueOfIsEmpty _
    simp only [cableBlocks, List.ofFn_zero, List.prod_nil, Matrix.one_apply, Prod.mk.injEq, Fintype.sum_unique,
      mul_ite, mul_one, mul_zero, ite_and]
    by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [hx, hy]
  | N + 1, D, _, A, B, a, c, x, x', y, y' => by
    rw [cableBlocks_succ, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [passageBlock_successiveCarrier_apply, cableBlocks_successiveCarrier_apply (fun i => A i.succ)
      (fun i => B i.succ)]
    rw [← (Fin.consEquiv D).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, cableBlocks_succ, Fin.cons_zero, Fin.cons_succ, Matrix.mul_apply,
      Finset.sum_mul, Finset.mul_sum]
    refine (sum_perm4 (fun (m₀ : D 0) (m' : ∀ i : Fin N, D i.succ) (y₂ : Y) (x₂ : X) =>
      A 0 (x, m₀) (c 0, x₂) * B 0 (y, a 0) (m₀, y₂) *
        (cableBlocks (fun i => A i.succ) m' (fun i => c i.succ) x₂ x' *
          cableBlocks (fun i => B i.succ) (fun i => a i.succ) m' y₂ y'))).trans ?_
    refine Finset.sum_congr rfl fun m₀ _ => Finset.sum_congr rfl fun m' _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun x₂ _ => ?_)
    simp only [passageBlock]
    ring

end SuccCable

section PairsRec

/-- The product of the indicators of equal second and first components is the indicator of equal pairs. -/
theorem ite_prod_snd_fst {A B : Type} [DecidableEq A] [DecidableEq B] (a b : A × B) :
    (if a.2 = b.2 then (1 : ℂ) else 0) * (if a.1 = b.1 then 1 else 0) = if a = b then 1 else 0 := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  by_cases h₁ : a₁ = b₁ <;> by_cases h₂ : a₂ = b₂ <;> simp [h₁, h₂]

variable (F : CodeFamily Bool)

/-- **The right multiplication by an element constant in the first slot**, on the points: the identity of the first
slot beside the right multiplication of the later slots. -/
theorem rightMul_headConst {N : ℕ} (t : Fin (N + 1) → Bool) (Z X : F.Tup t) (v : F.Tup (fun i : Fin N => t i.succ) →
    ℂ) :
    ∑ y, F.frameMul t Z (X, y) * v (Fin.tail y) =
      (if X 0 = Z 0 then 1 else 0) * ∑ y', F.frameMul (fun i : Fin N => t i.succ) (Fin.tail Z) (Fin.tail X, y') * v
          y' := by
  rw [F.sum_tup_succ t]
  by_cases h : X 0 = Z 0
  · have e : ∀ (y₀ : F.X (t 0)) (y' : F.Tup (fun i : Fin N => t i.succ)),
        F.frameMul t Z (X, Fin.cons y₀ y') * v (Fin.tail (Fin.cons y₀ y' : F.Tup t)) =
          ∑ a, F.headCross t a (Fin.tail X) (Z 0) y₀ *
            (F.frameMul (fun i : Fin N => t i.succ) (Fin.tail Z) (a, y') * v y') := by
      intro y₀ y'
      rw [F.frameMul_succ]
      simp only [h, ↓reduceIte, Fin.cons_zero, Fin.tail_cons, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    refine (Finset.sum_congr rfl fun y₀ _ => Finset.sum_congr rfl fun y' _ => e y₀ y').trans ?_
    have hr : ∀ a, ∑ y₀, F.headCross t a (Fin.tail X) (Z 0) y₀ = if a = Fin.tail X then 1 else 0 :=
      fun a => F.headCross_rowSum t a (Fin.tail X) (Z 0)
    calc ∑ y₀, ∑ y', ∑ a, F.headCross t a (Fin.tail X) (Z 0) y₀ *
          (F.frameMul (fun i : Fin N => t i.succ) (Fin.tail Z) (a, y') * v y')
        = ∑ y', ∑ a, (∑ y₀, F.headCross t a (Fin.tail X) (Z 0) y₀) *
            (F.frameMul (fun i : Fin N => t i.succ) (Fin.tail Z) (a, y') * v y') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y' _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
      _ = _ := by
          simp only [hr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h]
  · have e : ∀ (y₀ : F.X (t 0)) (y' : F.Tup (fun i : Fin N => t i.succ)), F.frameMul t Z (X, Fin.cons y₀ y') = 0 :=
      fun y₀ y' => by
        rw [F.frameMul_succ]
        simp only [h, ↓reduceIte]
    simp [e, h]

/-- **The merge into a later pair**: the first pair unchanged, the merge into the later pairs. -/
theorem pairsRight_succ (n : ℕ) (j : Fin n) (q : F.X false × F.X true) (f f' : Fin (n + 1) → F.X false × F.X true) :
    pairsRight F (n + 1) j.succ q f f' = (if f' 0 = f 0 then 1 else 0) * pairsRight F n j q (Fin.tail f) (Fin.tail
        f') := by
  have h1 := rightMul_headConst F (N := 2 * n + 1) (pairSlotSorts (n + 1)) ((pairSlotTupEquiv F (n + 1)).symm f)
    ((pairSlotTupEquiv F (n + 1)).symm f')
    (fun y'' => if pairSlotTupEquiv F n (Fin.tail y'') j = q then (1 : ℂ) else 0)
  have h2 := rightMul_headConst F (N := 2 * n) (fun i : Fin (2 * n + 1) => pairSlotSorts (n + 1) i.succ)
    (Fin.tail ((pairSlotTupEquiv F (n + 1)).symm f)) (Fin.tail ((pairSlotTupEquiv F (n + 1)).symm f'))
    (fun y' => if pairSlotTupEquiv F n y' j = q then (1 : ℂ) else 0)
  have h3 : (if Fin.tail ((pairSlotTupEquiv F (n + 1)).symm f') 0 = Fin.tail ((pairSlotTupEquiv F (n + 1)).symm f) 0
      then (1 : ℂ) else 0) * (if ((pairSlotTupEquiv F (n + 1)).symm f') 0 = ((pairSlotTupEquiv F (n + 1)).symm f) 0
      then (1 : ℂ) else 0) = if f' 0 = f 0 then 1 else 0 := by
    exact ite_prod_snd_fst (f' 0) (f 0)
  refine h1.trans ?_
  rw [h2, ← mul_assoc, mul_comm (if _ = _ then (1 : ℂ) else 0), h3]
  rfl

/-- **The pair as a carrier**: the codes pass the slot of sort `false`, then that of sort `true`. -/
abbrev pairCarrier : F.Carrier (F.X false × F.X true) := (codeCarrier F false).tensor (codeCarrier F true)

/-- A sum over pairs against the indicator of the second component collapses that component. -/
theorem sum_shape_pair {P₁ P₂ M : Type} [Fintype P₁] [Fintype P₂] [DecidableEq P₂] [Fintype M] (c : ℂ)
    (Bv : P₁ → ℂ) (z₂ : P₂) (Cf : M → P₁ → ℂ) (Ct : M → P₂ → ℂ) :
    ∑ p : P₁ × P₂, (c * Bv p.1 * (if z₂ = p.2 then 1 else 0)) * ∑ m, Cf m p.1 * Ct m p.2 =
      c * ∑ m, (∑ p₁, Bv p₁ * Cf m p₁) * Ct m z₂ := by
  rw [Fintype.sum_prod_type]
  calc ∑ p₁, ∑ p₂, (c * Bv p₁ * (if z₂ = p₂ then 1 else 0)) * ∑ m, Cf m p₁ * Ct m p₂
      = ∑ p₁, c * Bv p₁ * ∑ m, Cf m p₁ * Ct m z₂ := by
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = c * ∑ m, (∑ p₁, Bv p₁ * Cf m p₁) * Ct m z₂ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p₁ _ => ?_
        ring

/-- The indicator of equal pairs is the product of the indicators of equal components. -/
theorem ite_pair_eq {A B : Type} [DecidableEq A] [DecidableEq B] (a q : A × B) :
    (if a = q then (1 : ℂ) else 0) = (if a.1 = q.1 then 1 else 0) * (if a.2 = q.2 then 1 else 0) := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨q₁, q₂⟩ := q
  by_cases h₁ : a₁ = q₁ <;> by_cases h₂ : a₂ = q₂ <;> simp [h₁, h₂]

/-- The right multiplication by a point of one pair, on the points. -/
theorem pairRightMul_apply (p z x : F.X false × F.X true) :
    pairRightMul F p z x = (if x.1 = z.1 then 1 else 0) * passageBlock (F.cross true false) z.2 x.2 z.1 p.1 *
      (if z.2 = p.2 then 1 else 0) := by
  have h := rightMul_twoHead F (N := 0) ![false, true] ((pairTupEquiv' F).symm z) ((pairTupEquiv' F).symm x) p.1 p.2
  refine Eq.trans (Finset.sum_congr rfl fun y _ => congrArg _ (ite_pair_eq (pairTupEquiv' F y) p)) (h.trans ?_)
  simp only [cableBlocks, List.ofFn_zero, List.prod_nil, Matrix.mul_one, Fintype.sum_unique, Matrix.one_apply,
    mul_assoc]
  rfl

/-- **The merge into the first pair**: the point passes back through the later pairs, as the pair through the pairs,
then multiplies the first pair from the right. -/
theorem pairsRight_zero (n : ℕ) (q : F.X false × F.X true) (f f' : Fin (n + 1) → F.X false × F.X true) :
    pairsRight F (n + 1) 0 q f f' = ∑ p', pairRightMul F p' (f 0) (f' 0) *
      slotPairsPass (pairCarrier F) n (p', Fin.tail f) (Fin.tail f', q) := by
  have h := rightMul_twoHead F (N := 2 * n) (pairSlotSorts (n + 1)) ((pairSlotTupEquiv F (n + 1)).symm f)
    ((pairSlotTupEquiv F (n + 1)).symm f') q.1 q.2
  have hS : ∀ p' : F.X false × F.X true, slotPairsPass (pairCarrier F) n (p', Fin.tail f) (Fin.tail f', q) =
      ∑ m, cableBlocks (fun i => F.cross (pairSlotSorts n i) false) m
          ((pairSlotTupEquiv F n).symm (Fin.tail f')) p'.1 q.1 *
        cableBlocks (fun i => F.cross (pairSlotSorts n i) true) ((pairSlotTupEquiv F n).symm (Fin.tail f)) m p'.2
            q.2 := by
    intro p'
    have e := congrFun (congrFun (slotPairsPass_block_eq_cable (pairCarrier F) n (Fin.tail f) (Fin.tail f')) p') q
    refine e.trans ?_
    exact cableBlocks_successiveCarrier_apply (fun i => F.cross (pairSlotSorts n i) false)
      (fun i => F.cross (pairSlotSorts n i) true) _ _ p'.1 q.1 p'.2 q.2
  show ∑ y, F.frameMul (pairSlotSorts (n + 1)) ((pairSlotTupEquiv F (n + 1)).symm f)
      ((pairSlotTupEquiv F (n + 1)).symm f', y) * (if pairSlotTupEquiv F (n + 1) y 0 = q then (1 : ℂ) else 0) = _
  refine Eq.trans (Finset.sum_congr rfl fun y _ => congrArg _ (ite_pair_eq (pairSlotTupEquiv F (n + 1) y 0) q))
    (h.trans ?_)
  refine Eq.trans ?_ (Finset.sum_congr rfl fun p' _ =>
    congrArg₂ (· * ·) (pairRightMul_apply F p' (f 0) (f' 0)) (hS p')).symm
  refine Eq.trans ?_ (sum_shape_pair (if (f' 0).1 = (f 0).1 then 1 else 0)
    (fun p₁ => passageBlock (F.cross true false) (f 0).2 (f' 0).2 (f 0).1 p₁) (f 0).2
    (fun m p₁ => cableBlocks (fun i => F.cross (pairSlotSorts n i) false) m
      ((pairSlotTupEquiv F n).symm (Fin.tail f')) p₁ q.1)
    (fun m p₂ => cableBlocks (fun i => F.cross (pairSlotSorts n i) true) ((pairSlotTupEquiv F n).symm (Fin.tail f))
      m p₂ q.2)).symm
  exact congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun m _ => congrArg₂ (· * ·) Matrix.mul_apply rfl)

end PairsRec

section RightPair

variable (F : CodeFamily Bool) {W : Type} [Fintype W] [DecidableEq W]

/-- The passage of the frame of one pair through a carrier is the passage of the pair, on the points. -/
theorem framePassage_pair_apply (P : F.Carrier W) (w w' : W) (t t' : F.Tup ![false, true]) :
    F.framePassage P ![false, true] (w, t) (t', w') = slotPairPass P (w, pairTupEquiv' F t) (pairTupEquiv' F t', w')
        := by
  show cableBlocks (fun i => P.pass (![false, true] i)) t t' w w' = _
  rw [cableBlocks_succ, cableBlocks_succ]
  simp only [cableBlocks, List.ofFn_zero, List.prod_nil, Matrix.mul_one]
  rfl

/-- The passage through one slot pair is the frame passage at the sorts `false, true`, read through the tuple
identification. -/
theorem slotPairPass_eq_framePassage (P : F.Carrier W) :
    slotPairPass P = (F.framePassage P ![false, true]).submatrix ((Equiv.refl W).prodCongr (pairTupEquiv' F).symm)
      ((pairTupEquiv' F).symm.prodCongr (Equiv.refl W)) := by
  ext ⟨w, r⟩ ⟨r', w'⟩
  rw [submatrix_apply, Equiv.prodCongr_apply, Equiv.prodCongr_apply, Prod.map_apply, Prod.map_apply,
    framePassage_pair_apply]
  simp only [Equiv.refl_apply, Equiv.apply_symm_apply]

/-- **The right multiplication by a point of a pair passed back through a carrier**, on the points: the right
multiplications by the points of the pair, beside the adjoint blocks of the pair passing the carrier. -/
theorem pairRight_conj_apply (P : F.Carrier W) (z : F.X false × F.X true) (p p' : F.X false × F.X true)
    (w₀ w₀' : W) :
    ((slotPairPass P)ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ pairRightMul F z) * slotPairPass P) (p, w₀) (p', w₀') =
      ∑ z', pairRightMul F z' p p' * star (passageBlock (slotPairPass P) z z' w₀' w₀) := by
  have hone : (1 : Matrix W W ℂ) ⊗ₖ pairRightMul F z =
      ((1 : Matrix W W ℂ) ⊗ₖ rightMulM (F.frameMul ![false, true])
        (fun x => if pairTupEquiv' F x = z then 1 else 0)).submatrix
        ((Equiv.refl W).prodCongr (pairTupEquiv' F).symm) ((Equiv.refl W).prodCongr (pairTupEquiv' F).symm) := by
    ext ⟨w, r⟩ ⟨w', r'⟩
    rfl
  rw [slotPairPass_eq_framePassage, hone, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    framePassage_conj_rightMulM, rightActM_pair_pt]
  simp only [submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Matrix.sum_apply,
    kroneckerMap_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun c _ => congrArg _ (by rw [slotPairPass_eq_framePassage]; rfl)

/-- The passage through `n` slot pairs is the frame passage at the sorts of `n` pair slots, read through the tuple
identification. -/
theorem slotPairsPass_eq_framePassage (P : F.Carrier W) (n : ℕ) :
    slotPairsPass P n = (F.framePassage P (pairSlotSorts n)).submatrix
      ((Equiv.refl W).prodCongr (pairSlotTupEquiv F n).symm) ((pairSlotTupEquiv F n).symm.prodCongr (Equiv.refl W))
          := by
  ext ⟨w, g⟩ ⟨g', w'⟩
  exact congrFun (congrFun (slotPairsPass_block_eq_cable P n g g') w) w'

/-- **The right multiplication of the frame of the pairs by a point of a pair, passed back through a carrier**, on the
points: the right multiplications by the points of the pair, beside the adjoint blocks of the pair passing the
carrier. -/
theorem pairsRight_conj_apply (P : F.Carrier W) (n : ℕ) (j : Fin n) (q : F.X false × F.X true)
    (f f' : Fin n → F.X false × F.X true) (w₀ w₀' : W) :
    ((slotPairsPass P n)ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ pairsRight F n j q) * slotPairsPass P n) (f, w₀) (f', w₀') =
      ∑ q', pairsRight F n j q' f f' * star (passageBlock (slotPairPass P) q q' w₀' w₀) := by
  have hone : (1 : Matrix W W ℂ) ⊗ₖ pairsRight F n j q =
      ((1 : Matrix W W ℂ) ⊗ₖ rightMulM (F.frameMul (pairSlotSorts n))
        (fun x => if pairSlotTupEquiv F n x j = q then 1 else 0)).submatrix
        ((Equiv.refl W).prodCongr (pairSlotTupEquiv F n).symm) ((Equiv.refl W).prodCongr (pairSlotTupEquiv F
            n).symm) := by
    ext ⟨w, r⟩ ⟨w', r'⟩
    rfl
  rw [slotPairsPass_eq_framePassage, hone, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    framePassage_conj_rightMulM, rightActM_pairs_pairPt]
  simp only [submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Matrix.sum_apply,
    kroneckerMap_apply, Matrix.conjTranspose_apply]
  rfl

/-- **The pair passing a tensor carrier**: it passes the second factor, then the first, on the blocks. -/
theorem slotPairPass_tensor_block {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (Pu : F.Carrier U) (Pv : F.Carrier V) (q q' : F.X false × F.X true) (a a' : U) (b b' : V) :
    passageBlock (slotPairPass (Pu.tensor Pv)) q q' (a, b) (a', b') =
      ∑ q₁, passageBlock (slotPairPass Pu) q₁ q' a a' * passageBlock (slotPairPass Pv) q q₁ b b' := by
  show (passageBlock ((Pu.tensor Pv).pass false) q.1 q'.1 * passageBlock ((Pu.tensor Pv).pass true) q.2 q'.2)
    (a, b) (a', b') = ∑ q₁ : F.X false × F.X true, (passageBlock (Pu.pass false) q₁.1 q'.1 *
      passageBlock (Pu.pass true) q₁.2 q'.2) a a' * (passageBlock (Pv.pass false) q.1 q₁.1 *
      passageBlock (Pv.pass true) q.2 q₁.2) b b'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [CodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrier_apply, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]
  refine (sum_perm4 (fun (x₁ : F.X false) (y₁ : F.X true) (m' : V) (m₀ : U) =>
    Pu.pass false (a, x₁) (q'.1, m₀) * Pv.pass false (b, q.1) (x₁, m') *
      (Pu.pass true (m₀, y₁) (q'.2, a') * Pv.pass true (m', q.2) (y₁, b')))).trans ?_
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y₁ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun m₀ _ => Finset.sum_congr rfl fun m' _ => ?_)
  simp only [passageBlock]
  ring

end RightPair

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
