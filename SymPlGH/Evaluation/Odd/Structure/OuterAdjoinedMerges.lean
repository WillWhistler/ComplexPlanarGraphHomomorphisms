module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedSectors
public import SymPlGH.Evaluation.Frames.SlotPointed

/-!
# The merges of the adjoined pairs with the old slots (Lemmas 13.19 and 15.17)

Lemma 13.19 (opened points: the merges identify the opened frame unitarily with copies of the regular
frame, one for each choice of the slots), Lemma 15.17 (the summand of equal slots; with several
independent pairs the merges are made one pair at a time).

For a code family `F` on two sorts with an outer opening `O`:

* `PositionPair O`: an old slot of sort `false` and an old slot of sort `true`, numbered among the slots of their
  sort; `pairSlots` gives the two old slots, injectively (`pairSlots_injective`) and onto the pairs of slots of these
  sorts (`exists_pairSlots`);
* `splitCable_adjoinedSort_succ`, `adjoinedSort_step`: the sorts of `p + 1` pairs are the old sorts, the sorts of one
  pair, and the sorts of `p` pairs;
* `pairStep_sortProjection_adjoined`: the copy of a position pair beside `p` pairs carries the sector of `p` pairs
  into the sector of `p + 1` pairs; `adjoint_mul_pairStep_eq_zero`: the copy of old slots of other sorts misses the
  coordinates of `p + 1` pairs;
* `stepCoord O p x`: in the coordinates, the merge of the first of `p + 1` pairs with the old slots at the position
  pair `x`, the later pairs passed; `stepCoord_adjoint_mul`, `stepCoord_sum`: when the old slots are full, the step
  merges are isometries with orthogonal ranges summing to the identity; `stepCoord_range`: the range of a step merge
  is the equality pattern of the new pair with the slots of `x` (`localizedPattern`), read in the coordinates;
* `adjoinedMergeOn O p c` (`Mg c`): the merges of `p` numbered pairs with the old slots at the position pairs `c`,
  read on the sectors; `mergeCoordOn O p c` (`m_c = ι′ᴴ Mg c ι`) in the coordinates; `mergeCoordOn_succ`: `m_c` is
  the step merge of the first pair after the merges of the later pairs; `mergeCoordOn_adjoint_mul`,
  `mergeCoordOn_sum`: the merges are isometries with orthogonal ranges summing to the identity;
* `adjoinedMerge O J e c`, `mergeCoord O J e c`: the same for a finite type `J` of pairs numbered by `e`
  (`mergeCoord_eq`, `mergeCoord_adjoint_mul`, `mergeCoord_sum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition
open scoped Kronecker

variable (F : CodeFamily Bool)

/-- **A position pair of an outer opening**: an old slot of sort `false` and an old slot of sort `true`, by their
numbers among the slots of their sort. -/
abbrev PositionPair (O : OuterOpening F) : Type := Fin (F.slotCount O.sort false) × Fin (F.slotCount O.sort true)

/-- The old slots of a position pair. -/
def pairSlots (O : OuterOpening F) (x : PositionPair F O) : Fin (O.n + 2) × Fin (O.n + 2) :=
  (F.slotAt O.sort false x.1, F.slotAt O.sort true x.2)

/-- The slots of the adjoined pairs are distinct. -/
theorem pairSlots_injective (O : OuterOpening F) : Function.Injective (pairSlots F O) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [pairSlots, Prod.mk.injEq] at h
  exact Prod.ext (CodeFamily.slotAt_injective (F := F) (sort := O.sort) false h.1)
    (CodeFamily.slotAt_injective (F := F) (sort := O.sort) true h.2)

/-- The two slots of a position pair have sorts `false` and `true`. -/
theorem pairSlots_sort (O : OuterOpening F) (x : PositionPair F O) :
    O.sort (pairSlots F O x).1 = false ∧ O.sort (pairSlots F O x).2 = true :=
  ⟨CodeFamily.sort_slotAt (F := F) (sort := O.sort) false x.1,
    CodeFamily.sort_slotAt (F := F) (sort := O.sort) true x.2⟩

/-- **The pairs of old slots of sorts `false` and `true` are the slots of the position pairs.** -/
theorem exists_pairSlots (O : OuterOpening F) {a b : Fin (O.n + 2)} (ha : O.sort a = false)
    (hb : O.sort b = true) : ∃ x, pairSlots F O x = (a, b) := by
  have pick (j : Fin (O.n + 2)) (s : Bool) (hj : O.sort j = s) : ∃ m, F.slotAt O.sort s m = j := by
    rcases h : slotSigma O.sort j with ⟨s', m⟩
    have hs : s' = s := by
      have e := congrArg Sigma.fst h
      simp only [slotSigma_fst] at e
      exact e ▸ hj
    subst hs
    refine ⟨m, ?_⟩
    change (slotSigma O.sort).symm ⟨s', m⟩ = j
    rw [← h, Equiv.symm_apply_apply]
  obtain ⟨m, hm⟩ := pick a false ha
  obtain ⟨m', hm'⟩ := pick b true hb
  exact ⟨(m, m'), Prod.ext hm hm'⟩

/-- A tuple with two entries appended, at a point. -/
theorem snoc_snoc_apply {m : ℕ} {α : Type} (u : Fin m → α) (a b : α) (k : Fin (m + 2)) :
    (Fin.snoc (Fin.snoc u a) b : Fin (m + 2) → α) k =
      if h : k.val < m then u ⟨k, h⟩ else if k.val = m then a else b := by
  refine Fin.lastCases ?_ (fun j => ?_) k
  · have h1 : ¬ ((Fin.last (m + 1)).val < m) := by simp only [Fin.val_last]; omega
    have h2 : ¬ ((Fin.last (m + 1)).val = m) := by simp only [Fin.val_last]; omega
    rw [Fin.snoc_last, dite_eq_right h1, ite_eq_right h2]
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · have h1 : ¬ ((Fin.castSucc (Fin.last m)).val < m) := by simp only [Fin.val_castSucc, Fin.val_last]; omega
      have h2 : (Fin.castSucc (Fin.last m)).val = m := by simp only [Fin.val_castSucc, Fin.val_last]
      rw [Fin.snoc_castSucc, Fin.snoc_last, dite_eq_right h1, ite_eq_left h2]
    · have h1 : (Fin.castSucc (Fin.castSucc i)).val < m := i.isLt
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, dite_eq_left h1]
      rfl

/-- **The sorts of the frame with `p` pairs at a point**: the old sort on the old slots, then alternately `false` and
`true`. -/
theorem adjoinedSort_apply (O : OuterOpening F) (p : ℕ) (k : Fin (O.n + 2 * p + 2)) :
    adjoinedSort F O p k =
      if h : k.val < O.n + 2 then O.sort ⟨k, h⟩ else decide ((k.val - (O.n + 2)) % 2 = 1) := by
  have split := splitCable_adjoinedSort F O p
  by_cases h : k.val < O.n + 2
  · rw [dite_eq_left h]
    exact congrFun (congrArg Prod.fst split) ⟨k, h⟩
  · rw [dite_eq_right h]
    have e := congrFun (congrArg Prod.snd split) ⟨k.val - (O.n + 2), by omega⟩
    have hk : (⟨O.n + 2 + (k.val - (O.n + 2)), by omega⟩ : Fin (O.n + 2 * p + 2)) = k :=
      Fin.ext (by simp only; omega)
    change adjoinedSort F O p ⟨O.n + 2 + (k.val - (O.n + 2)), by omega⟩ =
      pairSorts p ⟨k.val - (O.n + 2), by omega⟩ at e
    rw [hk] at e
    exact e

/-- **The sorts of `p + 1` pairs split** into the old sorts with the sorts of one pair, and the sorts of `p` pairs. -/
theorem splitCable_adjoinedSort_succ (O : OuterOpening F) (p : ℕ) :
    splitCable (O.n + 4) (2 * p) (O.n + 2 * p + 4) (by omega) (adjoinedSort F O (p + 1)) =
      (Fin.snoc (Fin.snoc O.sort false) true, pairSorts p) := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · change adjoinedSort F O (p + 1) ⟨i, by omega⟩ = (Fin.snoc (Fin.snoc O.sort false) true : Fin (O.n + 4) → Bool) i
    rw [adjoinedSort_apply, snoc_snoc_apply]
    by_cases h1 : i.val < O.n + 2
    · rw [dite_eq_left h1, dite_eq_left h1]
    · rw [dite_eq_right h1, dite_eq_right h1]
      by_cases h2 : i.val = O.n + 2
      · rw [ite_eq_left h2]
        exact decide_eq_false (by simp only; omega)
      · rw [ite_eq_right h2]
        exact decide_eq_true (by simp only; omega)
  · change adjoinedSort F O (p + 1) ⟨O.n + 4 + j, by omega⟩ = pairSorts p j
    rw [adjoinedSort_apply, dite_eq_right (by simp only; omega)]
    simp only [pairSorts]
    exact decide_eq_decide.mpr (by omega)

/-- **The sorts after the copy of a position pair beside `p` pairs are the sorts of `p + 1` pairs.** -/
theorem adjoinedSort_step (O : OuterOpening F) (p : ℕ) (x : PositionPair F O) :
    (splitCable (O.n + 4) (2 * p) (O.n + 2 * p + 4) (by omega)).symm
        (Fin.snoc (Fin.snoc (splitCable (O.n + 2) (2 * p) (O.n + 2 * p + 2) (by omega) (adjoinedSort F O p)).1
            ((splitCable (O.n + 2) (2 * p) (O.n + 2 * p + 2) (by omega) (adjoinedSort F O p)).1
              (pairSlots F O x).1))
          ((splitCable (O.n + 2) (2 * p) (O.n + 2 * p + 2) (by omega) (adjoinedSort F O p)).1 (pairSlots F O x).2),
        (splitCable (O.n + 2) (2 * p) (O.n + 2 * p + 2) (by omega) (adjoinedSort F O p)).2) =
      adjoinedSort F O (p + 1) := by
  rw [splitCable_adjoinedSort]
  dsimp only
  rw [(pairSlots_sort F O x).1, (pairSlots_sort F O x).2, Equiv.symm_apply_eq, splitCable_adjoinedSort_succ]

/-- **A matrix in the range of `S P`, for an idempotent `P` commuting with `S`, is fixed by `P`.** -/
theorem mul_eq_of_eq_mul_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] (P S : Matrix ι ι ℂ) (Y : Matrix ι κ ℂ)
    (idem : P * P = P) (comm : P * S = S * P) (range : Y = S * (P * Y)) : P * Y = Y := by
  rw [range, ← Matrix.mul_assoc P S, comm, Matrix.mul_assoc S P, ← Matrix.mul_assoc P P, idem]

section Merges

variable (O : OuterOpening F)

local notation "PS" => pairStep (n := O.n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural
local notation "PM" => pairMerges (n := O.n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural
local notation "Q" => Subtype.val (physicalDistinctTupleProjection (n := O.n) F.fR F.fR_square F.fR_braid
  F.fR_adjoint F.fR_fix F.fR_natural)

/-- **The copy of a position pair beside `p` pairs carries the sector of `p` pairs into the sector of `p + 1`
pairs.** -/
theorem pairStep_sortProjection_adjoined (p : ℕ) (x : PositionPair F O) :
    PS (2 * p) (pairSlots F O x).1 (pairSlots F O x).2 * F.sortProjection (adjoinedSort F O p) =
      F.sortProjection (adjoinedSort F O (p + 1)) * PS (2 * p) (pairSlots F O x).1 (pairSlots F O x).2 := by
  rw [F.pairStep_sortProjection (2 * p), adjoinedSort_step]

/-- The coordinates of the frame with `p` pairs lie in its sector. -/
theorem fusedAdjoinedIota_adjoint_sortProjection (p : ℕ) :
    (fusedAdjoinedIota F O p)ᴴ * F.sortProjection (adjoinedSort F O p) = (fusedAdjoinedIota F O p)ᴴ := by
  unfold fusedAdjoinedIota
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← F.sectorMat_range, ← Matrix.mul_assoc (F.sectorMat _)ᴴ,
    F.sectorMat_iso, Matrix.one_mul]

/-- The fused inclusion of the adjoined pairs lands in the sort projection of the adjoined sort. -/
theorem sortProjection_mul_fusedAdjoinedIota (p : ℕ) :
    F.sortProjection (adjoinedSort F O p) * fusedAdjoinedIota F O p = fusedAdjoinedIota F O p := by
  unfold fusedAdjoinedIota
  rw [← F.sectorMat_range, Matrix.mul_assoc (F.sectorMat _), ← Matrix.mul_assoc (F.sectorMat _)ᴴ,
    F.sectorMat_iso, Matrix.one_mul]

/-- The regular projection of the old wires commutes with the sort projection of the frame with `p` pairs. -/
theorem localizedRegular_sortProjection_adjoined (p : ℕ) :
    localizeMatrix (Fin.castLEEmb (by omega : O.n + 2 ≤ O.n + 2 * p + 2)) Q * F.sortProjection (adjoinedSort F O p) =
      F.sortProjection (adjoinedSort F O p) * localizeMatrix (Fin.castLEEmb (by omega : O.n + 2 ≤ O.n + 2 * p + 2)) Q :=
  localize_castLE_sortProjection F (O.n + 2) (2 * p) (O.n + 2 * p + 2) (by omega) (F.fQ O.n)
    (adjoinedSort F O p) (by rw [splitCable_adjoinedSort]; exact F.fusedRegular_sortProjection O.n O.sort)

/-- The coordinates of the frame with `p` pairs lie in the regular summand of the old wires. -/
theorem fusedAdjoinedIota_base (p : ℕ) :
    localizeMatrix (Fin.castLEEmb (by omega : O.n + 2 ≤ O.n + 2 * p + 2)) Q * fusedAdjoinedIota F O p =
      fusedAdjoinedIota F O p := by
  have idem := localizedRegular_idempotent (n := O.n) (N := O.n + 2 * p) F.fR F.fR_square F.fR_braid F.fR_adjoint
    F.fR_fix F.fR_natural (by omega)
  have range := congrArg (· * fusedAdjoinedIota F O p) (fusedAdjoinedIota_range F O p)
  simp only [Matrix.mul_assoc, fusedAdjoinedIota_iso, Matrix.mul_one] at range
  rw [F.fQ_eq_physical] at range
  exact mul_eq_of_eq_mul_mul _ _ _ idem (localizedRegular_sortProjection_adjoined F O p) range

/-- **A copy of old slots of other sorts misses the coordinates of the frame with `p + 1` pairs.** -/
theorem adjoint_mul_pairStep_eq_zero (p : ℕ) (a b : Fin (O.n + 2)) (h : ¬ (O.sort a = false ∧ O.sort b = true)) :
    (fusedAdjoinedIota F O (p + 1))ᴴ * PS (2 * p) a b = 0 := by
  rw [← fusedAdjoinedIota_adjoint_sortProjection F O (p + 1), Matrix.mul_assoc, ← Matrix.mul_one (PS (2 * p) a b),
    ← F.sum_sortProjection (L := O.n + 2 * p + 2), Matrix.mul_sum, Matrix.mul_sum, Matrix.mul_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [F.pairStep_sortProjection (2 * p) a b v, ← Matrix.mul_assoc (F.sortProjection _),
    F.sortProjection_mul_sortProjection, ite_eq_right, Matrix.zero_mul, Matrix.mul_zero]
  intro e
  have e' := congrArg (splitCable (O.n + 4) (2 * p) (O.n + 2 * p + 4) (by omega)) e
  rw [splitCable_adjoinedSort_succ, Equiv.apply_symm_apply, Prod.mk.injEq] at e'
  obtain ⟨e1, e2⟩ := Fin.snoc_injective2 e'.1
  obtain ⟨e3, e4⟩ := Fin.snoc_injective2 e1
  exact h ⟨by rw [e3]; exact e4.symm, by rw [e3]; exact e2.symm⟩

/-- **The merge of the first of `p + 1` pairs with the old slots at the position pair `x`**, the later pairs passed,
in the coordinates of the frames with `p + 1` and `p` pairs. -/
def stepCoord (p : ℕ) (x : PositionPair F O) :
    Matrix (Fin O.k × (Fin (p + 1) → F.X false × F.X true)) (Fin O.k × (Fin p → F.X false × F.X true)) ℂ :=
  (fusedAdjoinedIota F O (p + 1))ᴴ * PS (2 * p) (pairSlots F O x).1 (pairSlots F O x).2 * fusedAdjoinedIota F O p

/-- The copy of a position pair carries the coordinates of `p` pairs into those of `p + 1` pairs. -/
theorem fusedAdjoinedIota_proj_pairStep (p : ℕ) (x : PositionPair F O) :
    fusedAdjoinedIota F O (p + 1) * ((fusedAdjoinedIota F O (p + 1))ᴴ *
        (PS (2 * p) (pairSlots F O x).1 (pairSlots F O x).2 * fusedAdjoinedIota F O p)) =
      PS (2 * p) (pairSlots F O x).1 (pairSlots F O x).2 * fusedAdjoinedIota F O p := by
  have range : fusedAdjoinedIota F O (p + 1) * (fusedAdjoinedIota F O (p + 1))ᴴ =
      F.sortProjection (adjoinedSort F O (p + 1)) *
        localizeMatrix (Fin.castLEEmb (by omega : O.n + 2 ≤ O.n + 2 * p + 4)) Q :=
    fusedAdjoinedIota_range F O (p + 1)
  rw [← Matrix.mul_assoc, range, Matrix.mul_assoc, ← Matrix.mul_assoc _ (PS (2 * p) _ _),
    base_mul_pairStep F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural (2 * p), ← Matrix.mul_assoc,
    ← pairStep_sortProjection_adjoined, Matrix.mul_assoc, sortProjection_mul_fusedAdjoinedIota]

/-- The regular coordinates of `p` pairs pass the copy of a position pair into the coordinates of `p + 1` pairs. -/
theorem adjoint_pairStep_proj (p : ℕ) (x : PositionPair F O) :
    (fusedAdjoinedIota F O (p + 1))ᴴ * PS (2 * p) (pairSlots F O x).1 (pairSlots F O x).2 *
        (fusedAdjoinedIota F O p * (fusedAdjoinedIota F O p)ᴴ) =
      (fusedAdjoinedIota F O (p + 1))ᴴ * PS (2 * p) (pairSlots F O x).1 (pairSlots F O x).2 := by
  have range := fusedAdjoinedIota_range F O p
  rw [F.fQ_eq_physical] at range
  rw [range, ← localizedRegular_sortProjection_adjoined, ← Matrix.mul_assoc, Matrix.mul_assoc _ (PS (2 * p) _ _),
    pairStep_mul_base F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural (2 * p), Matrix.mul_assoc,
    pairStep_sortProjection_adjoined, ← Matrix.mul_assoc, fusedAdjoinedIota_adjoint_sortProjection]

/-- **The step merges are isometries with orthogonal ranges** (when the old slots are full). -/
theorem stepCoord_adjoint_mul (p : ℕ) (x x' : PositionPair F O) :
    (stepCoord F O p x)ᴴ * stepCoord F O p x' = if x = x' then 1 else 0 := by
  have full := F.card_pt_of_full O.sort O.full
  unfold stepCoord
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    Matrix.mul_assoc (fusedAdjoinedIota F O (p + 1))ᴴ, Matrix.mul_assoc (PS (2 * p) _ _)ᴴ,
    fusedAdjoinedIota_proj_pairStep, ← Matrix.mul_assoc (PS (2 * p) _ _)ᴴ,
    pairStep_adjoint_mul F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural full]
  by_cases e : x = x'
  · subst e
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, fusedAdjoinedIota_base, fusedAdjoinedIota_iso]
  · have e' : ¬ ((pairSlots F O x).1 = (pairSlots F O x').1 ∧ (pairSlots F O x).2 = (pairSlots F O x').2) :=
      fun h => e (pairSlots_injective F O (Prod.ext h.1 h.2))
    rw [ite_eq_right e', ite_eq_right e, Matrix.zero_mul, Matrix.mul_zero]

/-- The range projection of a step merge, read in the fused frame. -/
theorem stepCoord_mul_adjoint (p : ℕ) (x : PositionPair F O) :
    stepCoord F O p x * (stepCoord F O p x)ᴴ =
      (fusedAdjoinedIota F O (p + 1))ᴴ * (PS (2 * p) (pairSlots F O x).1 (pairSlots F O x).2 *
        (PS (2 * p) (pairSlots F O x).1 (pairSlots F O x).2)ᴴ) * fusedAdjoinedIota F O (p + 1) := by
  unfold stepCoord
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (fusedAdjoinedIota F O p), adjoint_pairStep_proj]

/-- **The ranges of the step merges sum to the identity** (when the old slots are full). -/
theorem stepCoord_sum (p : ℕ) :
    ∑ x : PositionPair F O, stepCoord F O p x * (stepCoord F O p x)ᴴ = 1 := by
  have full := F.card_pt_of_full O.sort O.full
  have base : localizeMatrix (Fin.castLEEmb (by omega : O.n + 2 ≤ O.n + 2 * p + 4)) Q *
      fusedAdjoinedIota F O (p + 1) = fusedAdjoinedIota F O (p + 1) :=
    fusedAdjoinedIota_base F O (p + 1)
  have term := stepCoord_mul_adjoint F O p
  have vanish : ∀ c ∉ Set.range (pairSlots F O),
      (fusedAdjoinedIota F O (p + 1))ᴴ * (PS (2 * p) c.1 c.2 * (PS (2 * p) c.1 c.2)ᴴ) *
        fusedAdjoinedIota F O (p + 1) = 0 := by
    intro c hc
    have hc' : ¬ (O.sort c.1 = false ∧ O.sort c.2 = true) := fun h => hc (exists_pairSlots F O h.1 h.2)
    rw [← Matrix.mul_assoc, adjoint_mul_pairStep_eq_zero F O p c.1 c.2 hc', Matrix.zero_mul, Matrix.zero_mul]
  simp only [term]
  rw [Fintype.sum_of_injective (pairSlots F O) (pairSlots_injective F O) _
      (fun c : Fin (O.n + 2) × Fin (O.n + 2) => (fusedAdjoinedIota F O (p + 1))ᴴ *
        (PS (2 * p) c.1 c.2 * (PS (2 * p) c.1 c.2)ᴴ) * fusedAdjoinedIota F O (p + 1)) vanish (fun x => rfl),
    ← Matrix.sum_mul, ← Matrix.mul_sum,
    pairStep_range_sum F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural full (2 * p), Matrix.mul_assoc,
    base, fusedAdjoinedIota_iso]

/-- **The coordinates of the old frame in the fused frame.** -/
def fusedOldIota : Matrix (Fin (O.n + 2) → F.Pt) (Fin O.k) ℂ := F.sectorMat O.sort * O.res.ι

/-- The fused inclusion of the old frame is an isometry. -/
theorem fusedOldIota_iso : (fusedOldIota F O)ᴴ * fusedOldIota F O = 1 := by
  unfold fusedOldIota
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (F.sectorMat _)ᴴ, F.sectorMat_iso,
    Matrix.one_mul, O.res.iso]

/-- **The range of the old coordinates** is the sector of the old sorts in the regular summand. -/
theorem fusedOldIota_range : fusedOldIota F O * (fusedOldIota F O)ᴴ = F.sortProjection O.sort * Q := by
  have comm := F.fusedRegular_sortProjection O.n O.sort
  rw [F.fQ_eq_physical] at comm
  unfold fusedOldIota
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc O.res.ι, O.res.range]
  unfold CodeFamily.regularProjectionOn
  simp only [← Matrix.mul_assoc]
  rw [F.sectorMat_range, Matrix.mul_assoc _ (F.sectorMat _), F.sectorMat_range]
  change F.sortProjection O.sort * Q * F.sortProjection O.sort = F.sortProjection O.sort * Q
  rw [Matrix.mul_assoc, comm, ← Matrix.mul_assoc, F.sortProjection_idem]

/-- The old coordinates lie in the regular summand. -/
theorem regular_mul_fusedOldIota : Q * fusedOldIota F O = fusedOldIota F O := by
  have idem : Q * Q = Q := congrArg Subtype.val (physicalDistinctTupleProjection_idempotent (n := O.n) F.fR
    F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural)
  have comm := F.fusedRegular_sortProjection O.n O.sort
  rw [F.fQ_eq_physical] at comm
  have range := congrArg (· * fusedOldIota F O) (fusedOldIota_range F O)
  simp only [Matrix.mul_assoc, fusedOldIota_iso, Matrix.mul_one] at range
  exact mul_eq_of_eq_mul_mul _ _ _ idem comm range

/-- The old coordinates lie in the sector of the old sorts. -/
theorem sortProjection_mul_fusedOldIota : F.sortProjection O.sort * fusedOldIota F O = fusedOldIota F O := by
  unfold fusedOldIota
  rw [← F.sectorMat_range, Matrix.mul_assoc (F.sectorMat _), ← Matrix.mul_assoc (F.sectorMat _)ᴴ,
    F.sectorMat_iso, Matrix.one_mul]

/-- **The merges of `p` numbered pairs with the old slots at the position pairs `c`** (`Mg c`;
Lemmas 13.19 and 15.17): the copies of the slots of the position pairs into the wires of the pairs,
read on the sectors. -/
def adjoinedMergeOn (p : ℕ) (c : Fin p → PositionPair F O) :
    Matrix (F.Tup (adjoinedSort F O p)) (F.Tup O.sort) ℂ :=
  (F.sectorMat (adjoinedSort F O p))ᴴ * PM p (fun j => pairSlots F O (c j)) * F.sectorMat O.sort

/-- **The merges in the coordinates** (`m_c = ι′ᴴ Mg c ι`). -/
def mergeCoordOn (p : ℕ) (c : Fin p → PositionPair F O) :
    Matrix (Fin O.k × (Fin p → F.X false × F.X true)) (Fin O.k) ℂ :=
  (adjoinedIotaOn F O p)ᴴ * adjoinedMergeOn F O p c * O.res.ι

/-- The merges in the coordinates, read in the fused frame. -/
theorem mergeCoordOn_eq (p : ℕ) (c : Fin p → PositionPair F O) :
    mergeCoordOn F O p c =
      (fusedAdjoinedIota F O p)ᴴ * PM p (fun j => pairSlots F O (c j)) * fusedOldIota F O := by
  unfold mergeCoordOn adjoinedMergeOn fusedAdjoinedIota fusedOldIota
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- **The merges of position pairs carry the sector of the old sorts into the sector of `p` pairs.** -/
theorem pairMerges_sortProjection_adjoined (p : ℕ) (c : Fin p → PositionPair F O) :
    PM p (fun j => pairSlots F O (c j)) * F.sortProjection O.sort =
      F.sortProjection (adjoinedSort F O p) * PM p (fun j => pairSlots F O (c j)) := by
  induction p with
  | zero =>
    have comm := F.fusedRegular_sortProjection O.n O.sort
    rw [F.fQ_eq_physical] at comm
    exact comm
  | succ p ih =>
    rw [pairMerges_succ, Matrix.mul_assoc, ih (fun j => c j.succ), ← Matrix.mul_assoc,
      pairStep_sortProjection_adjoined, Matrix.mul_assoc]

/-- The merges of the later pairs land in the coordinates of the frame with those pairs. -/
theorem fusedAdjoinedIota_proj_pairMerges (p : ℕ) (c : Fin p → PositionPair F O) :
    fusedAdjoinedIota F O p * ((fusedAdjoinedIota F O p)ᴴ *
        (PM p (fun j => pairSlots F O (c j)) * fusedOldIota F O)) =
      PM p (fun j => pairSlots F O (c j)) * fusedOldIota F O := by
  have range := fusedAdjoinedIota_range F O p
  rw [F.fQ_eq_physical] at range
  rw [← Matrix.mul_assoc, range, Matrix.mul_assoc, ← Matrix.mul_assoc _ (PM p _),
    base_mul_pairMerges F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural p, ← Matrix.mul_assoc,
    ← pairMerges_sortProjection_adjoined, Matrix.mul_assoc, sortProjection_mul_fusedOldIota]

/-- **The merges of `p + 1` pairs are the step merge of the first pair after the merges of the later pairs.** -/
theorem mergeCoordOn_succ (p : ℕ) (c : Fin (p + 1) → PositionPair F O) :
    mergeCoordOn F O (p + 1) c = stepCoord F O p (c 0) * mergeCoordOn F O p (fun j => c j.succ) := by
  rw [mergeCoordOn_eq, mergeCoordOn_eq, pairMerges_succ]
  unfold stepCoord
  simp only [Matrix.mul_assoc]
  rw [fusedAdjoinedIota_proj_pairMerges]

/-- The merge coordinates with no pairs are the adjoint fused inclusion with no adjoined pairs
    times the fused inclusion of the old frame. -/
theorem mergeCoordOn_zero (c : Fin 0 → PositionPair F O) :
    mergeCoordOn F O 0 c = (fusedAdjoinedIota F O 0)ᴴ * fusedOldIota F O := by
  rw [mergeCoordOn_eq, pairMerges_zero, Matrix.mul_assoc, regular_mul_fusedOldIota]

/-- With no pairs, the coordinates of the frame have the range of the old coordinates. -/
theorem fusedAdjoinedIota_zero_range :
    fusedAdjoinedIota F O 0 * (fusedAdjoinedIota F O 0)ᴴ = fusedOldIota F O * (fusedOldIota F O)ᴴ := by
  rw [fusedAdjoinedIota_range, fusedOldIota_range, localizeMatrix_castLE_self]
  rfl

/-- With no adjoined pairs, the merge coordinates are an isometry. -/
theorem mergeCoordOn_zero_adjoint_mul (c : Fin 0 → PositionPair F O) :
    (mergeCoordOn F O 0 c)ᴴ * mergeCoordOn F O 0 c = 1 := by
  rw [mergeCoordOn_zero, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (fusedAdjoinedIota F O 0), fusedAdjoinedIota_zero_range, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, fusedOldIota_iso, Matrix.one_mul, fusedOldIota_iso]

/-- With no adjoined pairs, the merge coordinates are a coisometry. -/
theorem mergeCoordOn_zero_mul_adjoint (c : Fin 0 → PositionPair F O) :
    mergeCoordOn F O 0 c * (mergeCoordOn F O 0 c)ᴴ = 1 := by
  rw [mergeCoordOn_zero, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (fusedOldIota F O), ← fusedAdjoinedIota_zero_range, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, fusedAdjoinedIota_iso, Matrix.one_mul, fusedAdjoinedIota_iso]

/-- **The merges at distinct position pairs are orthogonal isometries** (when the old slots are full). -/
theorem mergeCoordOn_adjoint_mul (p : ℕ) (c c' : Fin p → PositionPair F O) :
    (mergeCoordOn F O p c)ᴴ * mergeCoordOn F O p c' = if c = c' then 1 else 0 := by
  induction p with
  | zero =>
    rw [ite_eq_left (Subsingleton.elim c c'), Subsingleton.elim c' c, mergeCoordOn_zero_adjoint_mul]
  | succ p ih =>
    have split : c = c' ↔ c 0 = c' 0 ∧ (fun j : Fin p => c j.succ) = fun j : Fin p => c' j.succ := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        funext j
        exact Fin.cases h1 (fun j => congrFun h2 j) j
    rw [mergeCoordOn_succ, mergeCoordOn_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (stepCoord F O p (c 0))ᴴ, stepCoord_adjoint_mul]
    by_cases h0 : c 0 = c' 0
    · rw [ite_eq_left h0, Matrix.one_mul, ih]
      simp only [split, h0, true_and]
    · rw [ite_eq_right h0, Matrix.zero_mul, Matrix.mul_zero]
      simp only [split, h0, false_and, ↓reduceIte]

/-- **The ranges of the merges at all position pairs sum to the identity** (when the old slots are full). -/
theorem mergeCoordOn_sum (p : ℕ) :
    ∑ c : Fin p → PositionPair F O, mergeCoordOn F O p c * (mergeCoordOn F O p c)ᴴ = 1 := by
  induction p with
  | zero =>
    rw [Fintype.sum_unique, mergeCoordOn_zero_mul_adjoint]
  | succ p ih =>
    rw [← (Fin.consEquiv fun _ : Fin (p + 1) => PositionPair F O).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, mergeCoordOn_succ, Fin.cons_zero, Fin.cons_succ, Matrix.conjTranspose_mul]
    calc
      _ = ∑ x : PositionPair F O, stepCoord F O p x *
            (∑ c : Fin p → PositionPair F O, mergeCoordOn F O p c * (mergeCoordOn F O p c)ᴴ) *
            (stepCoord F O p x)ᴴ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Matrix.mul_assoc]
      _ = 1 := by
        simp only [ih, Matrix.mul_one]
        exact stepCoord_sum F O p

/-- **The merge of a finite type `J` of pairs with the old slots at the position pairs `c`** (`Mg c`): the pairs
numbered by `e`. -/
def adjoinedMerge (J : Type) [Fintype J] (e : J ≃ Fin (Fintype.card J)) (c : J → PositionPair F O) :
    Matrix (F.Tup (adjoinedSort F O (Fintype.card J))) (F.Tup O.sort) ℂ :=
  adjoinedMergeOn F O (Fintype.card J) (c ∘ e.symm)

/-- **The merge of the pairs `J` in the coordinates** (`m_c = ι′ᴴ Mg c ι`). -/
def mergeCoord (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin (Fintype.card J)) (c : J → PositionPair F O) :
    Matrix (Fin O.k × (J → F.X false × F.X true)) (Fin O.k) ℂ :=
  (adjoinedIota F O J e)ᴴ * adjoinedMerge F O J e c * O.res.ι

/-- The merge of the pairs `J` is the merge of the numbered pairs, reindexed. -/
theorem mergeCoord_eq (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin (Fintype.card J)) (c : J → PositionPair F O) :
    mergeCoord F O J e c = (mergeCoordOn F O (Fintype.card J) (c ∘ e.symm)).submatrix
      ((Equiv.refl (Fin O.k)).prodCongr (e.arrowCongr (Equiv.refl _))) id := by
  unfold mergeCoord mergeCoordOn adjoinedMerge
  rw [adjoinedIota_eq, Matrix.conjTranspose_submatrix]
  rfl

/-- The merge coordinates are orthonormal. -/
theorem mergeCoord_adjoint_mul (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin (Fintype.card J))
    (c c' : J → PositionPair F O) :
    (mergeCoord F O J e c)ᴴ * mergeCoord F O J e c' = if c = c' then 1 else 0 := by
  have iff : c ∘ e.symm = c' ∘ e.symm ↔ c = c' :=
    ⟨fun h => funext fun j => by simpa using congrFun h (e j), fun h => h ▸ rfl⟩
  rw [mergeCoord_eq, mergeCoord_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id, mergeCoordOn_adjoint_mul]
  simp only [iff]

/-- The merge coordinates are complete. -/
theorem mergeCoord_sum (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin (Fintype.card J)) :
    ∑ c : J → PositionPair F O, mergeCoord F O J e c * (mergeCoord F O J e c)ᴴ = 1 := by
  have reindex : ∑ c : J → PositionPair F O,
      mergeCoordOn F O (Fintype.card J) (c ∘ e.symm) *
        (mergeCoordOn F O (Fintype.card J) (c ∘ e.symm))ᴴ =
      ∑ c : Fin (Fintype.card J) → PositionPair F O,
        mergeCoordOn F O (Fintype.card J) c * (mergeCoordOn F O (Fintype.card J) c)ᴴ :=
    Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ (fun c => rfl)
  have term (c : J → PositionPair F O) : mergeCoord F O J e c * (mergeCoord F O J e c)ᴴ =
      (mergeCoordOn F O (Fintype.card J) (c ∘ e.symm) *
        (mergeCoordOn F O (Fintype.card J) (c ∘ e.symm))ᴴ).submatrix
        ((Equiv.refl (Fin O.k)).prodCongr (e.arrowCongr (Equiv.refl _)))
        ((Equiv.refl (Fin O.k)).prodCongr (e.arrowCongr (Equiv.refl _))) := by
    rw [mergeCoord_eq, Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  simp only [term]
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.submatrix_apply]
  rw [← Matrix.sum_apply, reindex, mergeCoordOn_sum, Matrix.one_apply, Matrix.one_apply]
  simp only [Equiv.apply_eq_iff_eq]

end Merges

end SymPlGH.Evaluation.Odd
