module

public import SymPlGH.Even.Direct.PassageTable

/-!
# Replay tables read through a field embedding

See Theorem 14.1. The letters, blocks and coupons
of the replay table are fixed with the datum (Theorem 14.1); they are computed from complex
operators (orthonormal letter coordinates, compressed passage blocks), and their entries lie in a
fixed field `K'` with a star, embedded in `ℂ` compatibly with complex conjugation (Theorem 14.1:
normalising factors such as `q^(1/2)` are read in the field). Every law of the table is a
polynomial identity in finitely many entries and their conjugates, so it holds over `K'` as soon
as it holds after an injective star-compatible embedding.

* `map_sumOver`, `map_wordBlock`: an embedding commutes with sums over assignments and with the
  blocks of whole words (Theorem 14.1).
* `MagicBlocks.of_map`, `IsNaturalState.of_map`, `IsNaturalMap.of_map`: the magic laws
  (Theorem 14.1) and the naturality of states and maps for a passage descend along an injective
  star-compatible embedding.
* `SymPlGH.Record.Direct.isHadamard_of_map`: the Hadamard laws of `H` descend the same way.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open scoped BigOperators Matrix

section Transfer

variable {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L)

/-- The entrywise image of the blocks of a passage. -/
def mapBlocks (h : Blocks K) : Blocks L := fun x j i a b => φ (h x j i a b)

/-- A ring map commutes with summing over assignments. -/
theorem map_sumOver (dim : ℕ → ℕ) (w : Word) (f : List ℕ → K) :
    φ (sumOver dim w f) = sumOver dim w (fun l => φ (f l)) := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
      simp only [sumOver, map_sum]
      exact Finset.sum_congr rfl fun i _ => ih _

/-- A ring map commutes with word blocks. -/
theorem map_wordBlock (n : ℕ) (h : Blocks K) (W : Word) (j i : ℕ) (y' y : List ℕ) :
    φ (wordBlock n h W j i y' y) = wordBlock n (mapBlocks φ h) W j i y' y := by
  induction W generalizing i y' y with
  | nil =>
      rcases y' with _ | ⟨a', y'⟩ <;> rcases y with _ | ⟨a, y⟩
      · simp only [wordBlock]
        split_ifs <;> simp
      all_goals simp [wordBlock]
  | cons x W ih =>
      rcases y' with _ | ⟨a', y'⟩ <;> rcases y with _ | ⟨a, y⟩
      · simp [wordBlock]
      · simp [wordBlock]
      · simp [wordBlock]
      · simp only [wordBlock, map_sum, map_mul, ih]
        rfl

variable {φ}

/-- Natural states transfer back along a ring map. -/
theorem IsNaturalState.of_map (inj : Function.Injective φ) {dim : ℕ → ℕ} {n : ℕ} {h : Blocks K}
    {W : Word} {t : List ℕ → K} (nat : IsNaturalState dim n (mapBlocks φ h) W (fun y => φ (t y))) :
    IsNaturalState dim n h W t := by
  intro i j hi hj y' valid
  apply inj
  have e := nat i j hi hj y' valid
  rw [map_sumOver]
  simp only [map_mul, map_wordBlock]
  rw [e]
  split_ifs <;> simp

/-- Natural maps transfer back along a ring map. -/
theorem IsNaturalMap.of_map (inj : Function.Injective φ) {dim : ℕ → ℕ} {n : ℕ} {h : Blocks K}
    {X Y : Word} {f : List ℕ → List ℕ → K}
    (nat : IsNaturalMap dim n (mapBlocks φ h) X Y (fun y x => φ (f y x))) :
    IsNaturalMap dim n h X Y f := by
  intro i j hi hj y' x vy vx
  apply inj
  have e := nat i j hi hj y' x vy vx
  rw [map_sumOver, map_sumOver]
  simp only [map_mul, map_wordBlock]
  exact e

variable [StarRing K] [StarRing L]

/-- Magic blocks transfer back along a ring map. -/
theorem MagicBlocks.of_map (inj : Function.Injective φ) (star_map : ∀ z, φ (star z) = star (φ z))
    {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ} {h : Blocks K}
    (M : MagicBlocks dim letters n (mapBlocks φ h)) : MagicBlocks dim letters n h where
  idempotent x hx j i hj hi a b ha hb := inj (by
    simpa only [mapBlocks, map_sum, map_mul] using M.idempotent x hx j i hj hi a b ha hb)
  selfAdjoint x hx j i a b := inj (by
    simpa only [mapBlocks, star_map] using M.selfAdjoint x hx j i a b)
  orthogonal x hx j k i hj hk hi ne a b ha hb := inj (by
    simpa only [mapBlocks, map_sum, map_mul, map_zero] using M.orthogonal x hx j k i hj hk hi ne a b ha hb)
  rowOrthogonal x hx j i k hj hi hk a b ha hb := inj (by
    have e := M.rowOrthogonal x hx j i k hj hi hk a b ha hb
    simp only [mapBlocks] at e
    rw [map_sum]
    simp only [map_mul]
    rw [e]
    split_ifs <;> simp)
  column x hx i hi a b ha hb := inj (by
    have e := M.column x hx i hi a b ha hb
    simp only [mapBlocks] at e
    rw [map_sum, e]
    split_ifs <;> simp)
  row x hx j hj a b ha hb := inj (by
    have e := M.row x hx j hj a b ha hb
    simp only [mapBlocks] at e
    rw [map_sum, e]
    split_ifs <;> simp)

/-- A matrix whose image is Hadamard is Hadamard. -/
theorem _root_.SymPlGH.Record.Direct.isHadamard_of_map {q : ℕ} (inj : Function.Injective φ)
    (star_map : ∀ z, φ (star z) = star (φ z)) {H : Matrix (Fin q) (Fin q) K}
    (had : (H.map φ).IsHadamard) : H.IsHadamard := by
  have mapStar : ∀ A : Matrix (Fin q) (Fin q) K, Aᴴ.map φ = (A.map φ)ᴴ := by
    intro A
    ext a b
    simp [Matrix.conjTranspose_apply, star_map]
  have injM : Function.Injective (fun A : Matrix (Fin q) (Fin q) K => A.map φ) := by
    intro A B e
    ext a b
    exact inj (congrFun (congrFun e a) b)
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · have u := had.apply_mem i j
    rw [Unitary.mem_iff] at u ⊢
    simp only [Matrix.map_apply, ← star_map, ← map_mul] at u
    exact ⟨inj (u.1.trans (map_one φ).symm), inj (u.2.trans (map_one φ).symm)⟩
  · apply injM
    simp only [Matrix.map_mul, mapStar, had.mul_conjTranspose]
    ext a b
    simp [Matrix.smul_apply, Matrix.one_apply, apply_ite φ]
  · apply injM
    simp only [Matrix.map_mul, mapStar, had.conjTranspose_mul]
    ext a b
    simp [Matrix.smul_apply, Matrix.one_apply, apply_ite φ]

end Transfer

end SymPlGH.Record.Direct
