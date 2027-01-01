module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedCentral
public import SymPlGH.Evaluation.Frames.FusedExchangeCopy

/-!
# The merges of the adjoined pairs by exchanges and COPY alone (Section 13, Lemma 15.17)

Lemma 13.19 (the merges `β_i = m(I ⊗ γ_i)` identify the opened frame unitarily with copies
of the regular frame), Section 13 (slot products, units, adjoints and permutations on the full frame are actual),
Lemma 15.17 (with several independent pairs the merges are made one pair at a time).

The merges `Mg c` of the adjoined pairs end with the regular projection of the old frame. The raw merges, made of the
coherent exchanges and the COPY of the last wire alone, agree with them on the old regular coordinates:

* `rawPairStep_exchangeCopy_adjoined`, `rawPairMerges_exchangeCopy`: the raw copy of a position pair beside `p` pairs
  carries the sorts of `p` pairs to the sorts of `p + 1` pairs, and the raw merges of `p` pairs carry the old sorts to
  the sorts of `p` pairs, both made of exchanges and COPYs;
* `rawAdjoinedMergeOn O p c`, `rawAdjoinedMerge O J e c`: the raw merges read on the sectors;
* `adjoinedMergeOn_mul_iota`, `adjoinedMerge_mul_iota`: `Mg c ι = Mg_raw c ι` on the old regular coordinates `ι`;
* `compress_conj_congr`, `mergeCoord_compress_raw`: the compression of `J′` by `m_c` is the compression to the old
  regular coordinates of the map merged by the raw merges.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition
open scoped Kronecker

/-- Two maps agreeing after `A` give the same compression by `A` of the conjugates of a matrix. -/
theorem compress_conj_congr {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] {A : Matrix κ μ ℂ}
    {B B' : Matrix ι κ ℂ} (h : B * A = B' * A) (X : Matrix ι ι ℂ) :
    Aᴴ * (Bᴴ * X * B) * A = Aᴴ * (B'ᴴ * X * B') * A := by
  have h' : Aᴴ * Bᴴ = Aᴴ * B'ᴴ := by rw [← Matrix.conjTranspose_mul, h, Matrix.conjTranspose_mul]
  calc Aᴴ * (Bᴴ * X * B) * A = Aᴴ * Bᴴ * X * (B * A) := by simp only [Matrix.mul_assoc]
    _ = Aᴴ * B'ᴴ * X * (B' * A) := by rw [h', h]
    _ = Aᴴ * (B'ᴴ * X * B') * A := by simp only [Matrix.mul_assoc]

variable (F : CodeFamily Bool) (O : OuterOpening F)

local notation "RS" => rawPairStep (n := O.n) F.fR F.fR_square F.fR_braid
local notation "RM" => rawPairMerges (n := O.n) F.fR F.fR_square F.fR_braid

/-- **The raw copy of a position pair beside `p` pairs carries the sorts of `p` pairs to the sorts of `p + 1` pairs**,
made of exchanges and COPYs. -/
theorem rawPairStep_exchangeCopy_adjoined (p : ℕ) (x : PositionPair F O) :
    F.ExchangeCopy (adjoinedSort F O p) (adjoinedSort F O (p + 1))
      (RS (2 * p) (pairSlots F O x).1 (pairSlots F O x).2) := by
  have h := F.rawPairStep_exchangeCopy (n := O.n) (2 * p) (pairSlots F O x).1 (pairSlots F O x).2
    (splitCable (O.n + 2) (2 * p) (O.n + 2 * p + 2) (by omega) (adjoinedSort F O p)).1
    (splitCable (O.n + 2) (2 * p) (O.n + 2 * p + 2) (by omega) (adjoinedSort F O p)).2
  rw [Prod.mk.eta, Equiv.symm_apply_apply, adjoinedSort_step] at h
  exact h

/-- **The raw merges of `p` pairs carry the old sorts to the sorts of `p` pairs**, made of exchanges and COPYs. -/
theorem rawPairMerges_exchangeCopy : ∀ (p : ℕ) (c : Fin p → PositionPair F O),
    F.ExchangeCopy O.sort (adjoinedSort F O p) (RM p (fun j => pairSlots F O (c j)))
  | 0, _ => by
    have e : adjoinedSort F O 0 = O.sort := by
      funext k
      rw [adjoinedSort_apply, dite_eq_left (by have := k.isLt; omega)]
    rw [e]
    exact CodeFamily.ExchangeCopy.one O.sort
  | p + 1, c => CodeFamily.ExchangeCopy.comp (rawPairMerges_exchangeCopy p fun j => c j.succ)
      (rawPairStep_exchangeCopy_adjoined F O p (c 0))

/-- **The raw merges of `p` numbered pairs with the old slots at the position pairs `c`**, read on the sectors. -/
def rawAdjoinedMergeOn (p : ℕ) (c : Fin p → PositionPair F O) : Matrix (F.Tup (adjoinedSort F O p)) (F.Tup O.sort) ℂ :=
  (F.sectorMat (adjoinedSort F O p))ᴴ * RM p (fun j => pairSlots F O (c j)) * F.sectorMat O.sort

/-- **On the old regular coordinates the merges are the raw merges**: `Mg c ι = Mg_raw c ι`, the regular projection
ending the merges fixing the old regular coordinates (`pairMerges_eq_raw`, `regular_mul_fusedOldIota`). -/
theorem adjoinedMergeOn_mul_iota (p : ℕ) (c : Fin p → PositionPair F O) :
    adjoinedMergeOn F O p c * O.res.ι = rawAdjoinedMergeOn F O p c * O.res.ι := by
  have h := regular_mul_fusedOldIota F O
  unfold fusedOldIota at h
  unfold adjoinedMergeOn rawAdjoinedMergeOn
  rw [pairMerges_eq_raw F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural]
  simp only [Matrix.mul_assoc]
  rw [h]

section Pairs

variable (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin (Fintype.card J)) {W Y : Type} [Fintype W]
    [DecidableEq W] [Fintype Y]
  [DecidableEq Y]

/-- **The raw merges of the pairs `J`** with the old slots at the position pairs `c`, the pairs numbered by
`e`. -/
def rawAdjoinedMerge (c : J → PositionPair F O) : Matrix (F.Tup (adjoinedSort F O (Fintype.card J))) (F.Tup O.sort) ℂ :=
  rawAdjoinedMergeOn F O (Fintype.card J) (c ∘ e.symm)

/-- The merge and the raw merge agree on the regular range. -/
theorem adjoinedMerge_mul_iota (c : J → PositionPair F O) :
    adjoinedMerge F O J e c * O.res.ι = rawAdjoinedMerge F O J e c * O.res.ι :=
  adjoinedMergeOn_mul_iota F O _ _

/-- **The compression of `J′` by the merge `m_c` is the compression to the old regular coordinates of the map merged
by the raw merges**: `(m_c ⊗ 1 ⊗ 1)ᴴ J′ (m_c ⊗ 1 ⊗ 1) = (ι ⊗ 1 ⊗ 1)ᴴ X_c (ι ⊗ 1 ⊗ 1)` with
`X_c = (Mg_raw c ⊗ 1 ⊗ 1)ᴴ X (Mg_raw c ⊗ 1 ⊗ 1)`, for `J′ = (ι′ᴴ ⊗ 1 ⊗ 1) X (ι′ ⊗ 1 ⊗ 1)`. -/
theorem mergeCoord_compress_raw (c : J → PositionPair F O)
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ) :
    ((mergeCoord F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ *
        (((adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * X *
          ((adjoinedIota F O J e ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) *
        ((mergeCoord F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((O.res.ι ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (((rawAdjoinedMerge F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * X *
          ((rawAdjoinedMerge F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) *
        ((O.res.ι ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have key : ((adjoinedMerge F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
      ((O.res.ι ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((rawAdjoinedMerge F O J e c ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
      ((O.res.ι ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, adjoinedMerge_mul_iota]
  have hI : (O.res.ι ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ) =
      ((O.res.ι ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
    rw [Matrix.conjTranspose_kronecker (O.res.ι ⊗ₖ (1 : Matrix W W ℂ)) (1 : Matrix Y Y ℂ), Matrix.conjTranspose_one]
  rw [mergeCoord_compress, hI]
  exact compress_conj_congr key X

end Pairs

end SymPlGH.Evaluation.Odd
