module

public import SymPlGH.Core.Physical.PhysicalLocalizedPatterns

/-!
# The two-slot copy beside spectator wires (Lemmas 13.19 and 15.17)

Section 13 (opened points: the merges identify the opened frame unitarily with copies of the regular
frame, one for each choice of the slots), Section 15 (the summand of equal slots; with several
independent pairs the merges are made one pair at a time).

On a cable of `n + w + 2` wires, the first `n + 2` carrying the regular projection `O` and `w` spectator wires after
them, the copy `V a b` of the slots `a`, `b` into two new wires placed right after the old ones, with the spectators
passed by the identity (`pairStep`):

* `splitCable`: the assignments of a cable of `a + w` wires are the pairs of assignments of the first `a` and of the
  last `w` wires;
* `withSpectators`: a matrix on the first wires beside `w` spectator wires; it is multiplicative, it commutes with
  adjoints and sums, and on square matrices it is the localization on the first wires
  (`localizeMatrix_castLE_eq`);
* `pairStep_adjoint_mul`: the copies of distinct slot pairs are orthogonal, and each copy has the localized regular
  projection as initial projection (when `C` has `n + 2` points); `pairStep_mul_base`, `base_mul_pairStep`: the
  copy lies between the localized regular projections of its source and of its target; `pairStep_range_sum`: the
  ranges of the copies sum to the localized regular projection of the target; `pairStep_range`: the range of the
  copy of `a`, `b` is the equality pattern of the new wires with `a`, `b` (`localizedPattern`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- **The assignments of a cable of `N = a + w` wires split** into the first `a` and the last `w` wires. -/
def splitCable (a w N : ℕ) (h : a + w = N) : (Fin N → C) ≃ (Fin a → C) × (Fin w → C) where
  toFun y := (fun i => y ⟨i, by omega⟩, fun j => y ⟨a + j, by omega⟩)
  invFun uv := fun k => if hk : k.val < a then uv.1 ⟨k, hk⟩ else uv.2 ⟨k.val - a, by omega⟩
  left_inv y := by
    funext k
    by_cases hk : k.val < a
    · simp [hk]
    · simp only [hk, dite_false]
      congr 1
      exact Fin.ext (show a + (k.val - a) = k.val by omega)
  right_inv uv := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp [i.isLt]
    · simp only [show ¬ (a + j.val < a) from by omega, dite_false]
      exact congrArg uv.2 (Fin.ext (show a + j.val - a = j.val by omega))

omit [Fintype C] [DecidableEq C] in
/-- The first part of a split cable is its prefix. -/
theorem splitCable_fst (a w N : ℕ) (h : a + w = N) (y : Fin N → C) :
    (splitCable a w N h y).1 = y ∘ Fin.castLEEmb (by omega : a ≤ N) := rfl

/-- **A matrix localized on the first wires reads on the first wires**, the last ones being equal. -/
theorem localizeMatrix_castLE_apply (a w N : ℕ) (h : a + w = N) (M : Matrix (Fin a → C) (Fin a → C) ℂ)
    (y y' : Fin N → C) :
    localizeMatrix (Fin.castLEEmb (by omega : a ≤ N)) M y y' =
      M (splitCable a w N h y).1 (splitCable a w N h y').1 *
        if (splitCable a w N h y).2 = (splitCable a w N h y').2 then 1 else 0 := by
  rw [localizeMatrix_apply]
  have key : EqualOffPorts (Fin.castLEEmb (by omega : a ≤ N)) y y' ↔
      (splitCable a w N h y).2 = (splitCable a w N h y').2 := by
    constructor
    · intro e
      funext j
      refine e ⟨a + j, by omega⟩ ?_
      rintro ⟨i, hi⟩
      have := congrArg Fin.val hi
      simp at this
      omega
    · intro e k hk
      have hka : ¬ k.val < a := fun hlt => hk ⟨⟨k, hlt⟩, Fin.ext rfl⟩
      have := congrFun e ⟨k.val - a, by omega⟩
      simp only [splitCable, Equiv.coe_fn_mk] at this
      convert this using 2 <;> (ext; simp; omega)
  by_cases hs : (splitCable a w N h y).2 = (splitCable a w N h y').2
  · have he := key.mpr hs
    simp only [he, hs, ↓reduceIte, mul_one]
    rfl
  · have he : ¬ EqualOffPorts (Fin.castLEEmb (by omega : a ≤ N)) y y' := fun e => hs (key.mp e)
    simp only [he, hs, ↓reduceIte, mul_zero]

/-- **A matrix beside `w` spectator wires**: `X` on the first wires, the identity on the last `w` wires. -/
def withSpectators (w : ℕ) {a b N M : ℕ} (hN : a + w = N) (hM : b + w = M)
    (X : Matrix (Fin a → C) (Fin b → C) ℂ) : Matrix (Fin N → C) (Fin M → C) ℂ :=
  (X ⊗ₖ (1 : Matrix (Fin w → C) (Fin w → C) ℂ)).submatrix (splitCable a w N hN) (splitCable b w M hM)

section Spectators

variable (w : ℕ) {a b c N M K : ℕ}

/-- Matrices beside the same spectators multiply on the first wires. -/
theorem withSpectators_mul (hN : a + w = N) (hM : b + w = M) (hK : c + w = K)
    (X : Matrix (Fin a → C) (Fin b → C) ℂ) (Y : Matrix (Fin b → C) (Fin c → C) ℂ) :
    withSpectators w hN hM X * withSpectators w hM hK Y = withSpectators w hN hK (X * Y) := by
  rw [withSpectators, withSpectators, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rfl

omit [Fintype C] in
/-- The adjoint of a matrix beside spectators is the adjoint on the first wires. -/
theorem withSpectators_conjTranspose (hN : a + w = N) (hM : b + w = M) (X : Matrix (Fin a → C) (Fin b → C) ℂ) :
    (withSpectators w hN hM X)ᴴ = withSpectators w hM hN Xᴴ := by
  rw [withSpectators, withSpectators, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

omit [Fintype C] in
/-- The zero matrix beside spectators is zero. -/
theorem withSpectators_zero (hN : a + w = N) (hM : b + w = M) :
    withSpectators w hN hM (0 : Matrix (Fin a → C) (Fin b → C) ℂ) = 0 := by
  ext y x
  simp [withSpectators]

omit [Fintype C] in
/-- Matrices beside the same spectators add on the first wires. -/
theorem withSpectators_sum (hN : a + w = N) (hM : b + w = M) {ι : Type*} (s : Finset ι)
    (X : ι → Matrix (Fin a → C) (Fin b → C) ℂ) :
    withSpectators w hN hM (∑ i ∈ s, X i) = ∑ i ∈ s, withSpectators w hN hM (X i) := by
  ext y x
  simp only [withSpectators, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- **On square matrices, the spectators are the localization on the first wires.** -/
theorem localizeMatrix_castLE_eq (h : a + w = N) (X : Matrix (Fin a → C) (Fin a → C) ℂ) :
    localizeMatrix (Fin.castLEEmb (by omega : a ≤ N)) X = withSpectators w h h X := by
  ext y y'
  rw [localizeMatrix_castLE_apply a w N h]
  simp only [withSpectators, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- A matrix localized on all the wires of its own cable is the matrix. -/
theorem localizeMatrix_castLE_self (h : a ≤ a) (X : Matrix (Fin a → C) (Fin a → C) ℂ) :
    localizeMatrix (Fin.castLEEmb h) X = X := by
  ext y y'
  rw [localizeMatrix_castLE_apply a 0 a rfl X y y', ite_eq_left (Subsingleton.elim _ _), mul_one]
  rfl

end Spectators

variable {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
  (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "O₂" => appendWireMatrix (regularExtendedBaseProjection (n := n) R square braid self fix natural)
local notation "V" => physicalRegularTwoSlotCopy (n := n) R square braid self fix natural

include self fix natural in
/-- A physical pair test beside spectators is the pair test of the same wires in the longer cable. -/
theorem withSpectators_pairTest {m N : ℕ} (w : ℕ) (h : m + 2 + w = N + 2) (x y : Fin (m + 2)) :
    withSpectators w h h (physicalCopyPairTest (n := m) R square braid x y) =
      physicalCopyPairTest (n := N) R square braid (Fin.castLEEmb (by omega) x) (Fin.castLEEmb (by omega) y) := by
  rw [← localizeMatrix_castLE_eq w h,
    physicalCopyPairTest_localize R square braid self fix natural _ (castLEEmb_consecutive (by omega))]

/-- The regular projection of the old wires, beside the two new wires and the spectators, is localized on the old
wires. -/
theorem withSpectators_twoWireBase (w : ℕ) :
    withSpectators w (by omega : n + 4 + w = n + w + 4) (by omega) O₂ =
      localizeMatrix (Fin.castLEEmb (by omega : n + 2 ≤ n + w + 4)) O := by
  rw [← localizeMatrix_castLE_eq w, appendWireMatrix_eq_localize, regularExtendedBaseProjection,
    localizeMatrix_trans, localizeMatrix_trans]
  congr 1

/-- **The copy of the slots `a`, `b` into two new wires beside `w` spectator wires**: `V a b` on the old wires, the
identity on the spectators. -/
def pairStep (w : ℕ) (a b : Fin (n + 2)) : Matrix (Fin (n + w + 4) → C) (Fin (n + w + 2) → C) ℂ :=
  withSpectators w (by omega : n + 4 + w = n + w + 4) (by omega : n + 2 + w = n + w + 2) (V a b)

/-- **The copies of distinct slot pairs are orthogonal; each has the localized regular projection as initial
projection.** -/
theorem pairStep_adjoint_mul (full : Fintype.card C = n + 2) (w : ℕ) (a b a' b' : Fin (n + 2)) :
    (pairStep R square braid self fix natural w a b)ᴴ * pairStep R square braid self fix natural w a' b' =
      if a = a' ∧ b = b' then localizeMatrix (Fin.castLEEmb (by omega : n + 2 ≤ n + w + 2)) O else 0 := by
  rw [pairStep, pairStep, withSpectators_conjTranspose, withSpectators_mul,
    physicalRegularTwoSlotCopy_adjoint_mul R square braid self fix natural full]
  split_ifs
  · exact (localizeMatrix_castLE_eq w _ _).symm
  · exact withSpectators_zero w _ _

/-- The copy is fixed by the localized regular projection of its source. -/
theorem pairStep_mul_base (w : ℕ) (a b : Fin (n + 2)) :
    pairStep R square braid self fix natural w a b * localizeMatrix (Fin.castLEEmb (by omega : n + 2 ≤ n + w + 2)) O =
      pairStep R square braid self fix natural w a b := by
  rw [localizeMatrix_castLE_eq w (by omega : n + 2 + w = n + w + 2), pairStep, withSpectators_mul,
    physicalRegularTwoSlotCopy, Matrix.mul_assoc,
    (physicalRegularSlotCopy_projections R square braid self fix natural b).2.1]

/-- The copy lies under the localized regular projection of its target. -/
theorem base_mul_pairStep (w : ℕ) (a b : Fin (n + 2)) :
    localizeMatrix (Fin.castLEEmb (by omega : n + 2 ≤ n + w + 4)) O * pairStep R square braid self fix natural w a b =
      pairStep R square braid self fix natural w a b := by
  rw [← withSpectators_twoWireBase R square braid self fix natural w, pairStep, withSpectators_mul,
    twoWireBase_mul_twoSlotCopy R square braid self fix natural]

/-- **The ranges of the copies sum to the localized regular projection of the target.** -/
theorem pairStep_range_sum (full : Fintype.card C = n + 2) (w : ℕ) :
    ∑ c : Fin (n + 2) × Fin (n + 2),
        pairStep R square braid self fix natural w c.1 c.2 * (pairStep R square braid self fix natural w c.1 c.2)ᴴ =
      localizeMatrix (Fin.castLEEmb (by omega : n + 2 ≤ n + w + 4)) O := by
  have h4 : n + 4 + w = n + w + 4 := by omega
  calc
    _ = ∑ c : Fin (n + 2) × Fin (n + 2), withSpectators w h4 h4 (V c.1 c.2 * (V c.1 c.2)ᴴ) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [pairStep, withSpectators_conjTranspose, withSpectators_mul]
    _ = withSpectators w h4 h4 (∑ c : Fin (n + 2) × Fin (n + 2), V c.1 c.2 * (V c.1 c.2)ᴴ) :=
      (withSpectators_sum w h4 h4 _ _).symm
    _ = _ := by
      rw [twoSlotCopy_range_sum R square braid self fix natural full,
        withSpectators_twoWireBase R square braid self fix natural w]

/-- **The range of the copy of `a`, `b` is the equality pattern of the two new wires with `a`, `b`.** -/
theorem pairStep_range (full : Fintype.card C = n + 2) (w : ℕ) (a b : Fin (n + 2)) :
    pairStep R square braid self fix natural w a b * (pairStep R square braid self fix natural w a b)ᴴ =
      localizedPattern (N := n + w + 2) R square braid self fix natural (by omega) a b
        ⟨n + 2, by omega⟩ ⟨n + 3, by omega⟩ := by
  have h4 : n + 4 + w = n + w + 4 := by omega
  calc
    _ = withSpectators w h4 h4 (V a b * (V a b)ᴴ) := by
      rw [pairStep, withSpectators_conjTranspose, withSpectators_mul]
    _ = withSpectators w h4 h4 O₂ *
          withSpectators w h4 h4 (physicalCopyPairTest (n := n + 2) R square braid
            (Fin.castSucc (Fin.castSucc a)) (Fin.castSucc (Fin.last (n + 2)))) *
          withSpectators w h4 h4 (physicalCopyPairTest (n := n + 2) R square braid
            (Fin.castSucc (Fin.castSucc b)) (Fin.last (n + 3))) := by
      rw [twoSlotCopy_range R square braid self fix natural full, withSpectators_mul, withSpectators_mul]
    _ = _ := by
      rw [withSpectators_twoWireBase R square braid self fix natural w,
        withSpectators_pairTest R square braid self fix natural w h4,
        withSpectators_pairTest R square braid self fix natural w h4]
      rfl

/-- **The copies of `p` slot pairs into `2 p` new wires after the old ones**: the copy of pair `0` into the two wires
next to the old ones, the copies of the later pairs passed as spectators (`pairStep`); with no pair, the regular
projection. -/
def pairMerges : (p : ℕ) → (Fin p → Fin (n + 2) × Fin (n + 2)) →
    Matrix (Fin (n + 2 * p + 2) → C) (Fin (n + 2) → C) ℂ
  | 0, _ => O
  | p + 1, c => pairStep R square braid self fix natural (2 * p) (c 0).1 (c 0).2 * pairMerges p fun j => c j.succ

/-- Performing no pair merges gives the starting operator. -/
theorem pairMerges_zero (c : Fin 0 → Fin (n + 2) × Fin (n + 2)) :
    pairMerges R square braid self fix natural 0 c = O := rfl

/-- Performing `p + 1` pair merges is the pair step for the first pair `c 0` at offset `2 * p`,
    times the `p` merges of the remaining pairs. -/
theorem pairMerges_succ (p : ℕ) (c : Fin (p + 1) → Fin (n + 2) × Fin (n + 2)) :
    pairMerges R square braid self fix natural (p + 1) c =
      pairStep R square braid self fix natural (2 * p) (c 0).1 (c 0).2 *
        pairMerges R square braid self fix natural p (fun j => c j.succ) := rfl

/-- The copies of the pairs are fixed by the regular projection of the source. -/
theorem pairMerges_mul_base (p : ℕ) (c : Fin p → Fin (n + 2) × Fin (n + 2)) :
    pairMerges R square braid self fix natural p c * O = pairMerges R square braid self fix natural p c := by
  induction p with
  | zero =>
    rw [pairMerges_zero]
    exact congrArg Subtype.val (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural)
  | succ p ih =>
    rw [pairMerges_succ, Matrix.mul_assoc, ih]

/-- The copies of the pairs lie under the localized regular projection of the target. -/
theorem base_mul_pairMerges (p : ℕ) (c : Fin p → Fin (n + 2) × Fin (n + 2)) :
    localizeMatrix (Fin.castLEEmb (by omega : n + 2 ≤ n + 2 * p + 2)) O *
        pairMerges R square braid self fix natural p c =
      pairMerges R square braid self fix natural p c := by
  cases p with
  | zero =>
    rw [localizeMatrix_castLE_self, pairMerges_zero]
    exact congrArg Subtype.val (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural)
  | succ p =>
    rw [pairMerges_succ, ← Matrix.mul_assoc, base_mul_pairStep R square braid self fix natural (2 * p)]

end SymPlGH.CopyPartition
