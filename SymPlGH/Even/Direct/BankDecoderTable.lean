module

public import SymPlGH.Even.Direct.DecoderLaws
public import SymPlGH.Even.Direct.PacketBlocks
public import SymPlGH.Even.Direct.Table.TableBlocks
public import SymPlGH.Even.Direct.CompressedNaturality

/-!
# The decoder of a bank current read in the coordinates of its letter

See Section 14. A current `M` of a bank carries the diagonal decoder `d_M = diag j_M : M → A_s`,
a matrix `D` from the atoms of the chart of `M` to the colours of `A_s`. Its own root square is the
diagonal column law (the block `(j, j)` of the own passage fixes the column `j` of `Dᴴ`) and its opposite
square is `S (I ⊗ D) = (D ⊗ I) U` for the opposite passage `U` and the source crossing `S`. The letter of
`M` in the table reads the atoms through a unitary `B` (the coordinates of the letter against the chart),
its blocks being `B h Bᴴ`; the decoder coupon on `[(n, true), A_s]` (the bend of `d_M` along the dual letter)
has the entry `(D Bᴴ)(i, a')` at `[a', i]`. Both squares hold for it in the state form.

* `row_mul_ownBlock`: `Σ_a D(j, a) O_(j i)(a, b) = [i = j] D(j, b)` from the diagonal column law.
* `bankDecoder_ownSquare`: the own square of the coupon (matched columns on `[(n, true)]`).
* `bankDecoder_oppositeSquare`: the opposite square of the coupon from the native square.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} {X : Type} [Fintype X] [DecidableEq X]

/-- **The rows of a diagonal decoder through the own blocks** (for Lemma 14.13): if the block `(j, j)` of a
passage with projection blocks fixes the column `j` of `Dᴴ`, then `Σ_a D(j, a) O_(j i)(a, b) = [i = j] D(j, b)`. -/
theorem row_mul_ownBlock (O : Matrix (X × Fin q) (Fin q × X) ℂ) (blocks : CheckerboardBlockProjections O)
    (D : Matrix (Fin q) X ℂ) (diag : ∀ j, passageBlock O j j *ᵥ Dᴴ.col j = Dᴴ.col j) (j i : Fin q) (b : X) :
    ∑ a, D j a * passageBlock O j i a b = if i = j then D j b else 0 := by
  have col : passageBlock O j i *ᵥ Dᴴ.col j = if i = j then Dᴴ.col j else 0 := by
    conv_lhs => rw [← diag j]
    rw [Matrix.mulVec_mulVec, blocks.rowProduct j i j]
    by_cases e : i = j
    · subst e; simp [diag]
    · simp [e]
  have herm := (blocks.hermitian j i).apply
  calc
    ∑ a, D j a * passageBlock O j i a b = star (∑ a, passageBlock O j i b a * Dᴴ.col j a) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [star_mul, ← herm a b]
      simp [Matrix.conjTranspose_apply]
    _ = star ((passageBlock O j i *ᵥ Dᴴ.col j) b) := rfl
    _ = _ := by
      rw [col]
      by_cases e : i = j
      · subst e; simp [Matrix.conjTranspose_apply]
      · simp [e]

variable {K' : Type} [Field K'] {φ : K' →+* ℂ} {S : Type} [Fintype S] {d : ℕ}

/-- The sum over the numbered coordinates of a letter is the sum over the coordinates. -/
theorem sum_fin_equiv (eX : S ≃ Fin d) (F : S → ℂ) : ∑ a : Fin d, F (eX.symm a) = ∑ s, F s :=
  Fintype.sum_equiv eX.symm _ _ fun _ => rfl

/-- **The own square of the decoder of a bank current in the table** (for Lemma 14.13), in the state
form: the columns of the coupon on the dual letter `[(n, true)]` are matched for the own passage. -/
theorem bankDecoder_ownSquare (inj : Function.Injective φ) (eX : S ≃ Fin d) (B : Matrix S X ℂ)
    (iso : Bᴴ * B = 1) (O : Matrix (X × Fin q) (Fin q × X) ℂ) (blocks : CheckerboardBlockProjections O)
    (D : Matrix (Fin q) X ℂ) (diag : ∀ j, passageBlock O j j *ᵥ Dᴴ.col j = Dᴴ.col j)
    {dim : ℕ → ℕ} (n : ℕ) (hd : dim n = d) (h : Blocks K')
    (hpass : ∀ j i u v, φ (h (n, false) j i u v) =
      natBlock (reindexPassage eX (Equiv.refl (Fin q)) (transportCodePassage B O)) j i u v)
    (mate : ∀ j i u v, h (n, true) j i u v = h (n, false) i j v u)
    (k : List ℕ → K') (hk : ∀ a' i (ha : a' < d) (hi : i < q), φ (k [a', i]) = (D * Bᴴ) ⟨i, hi⟩ (eX.symm ⟨a', ha⟩))
    (i' j : ℕ) (hi' : i' < q) (hj : j < q) (z : List ℕ) (vz : Valid dim [(n, true)] z) :
    sumOver dim [(n, true)] (fun z' => wordBlock q h [(n, true)] i' j z z' * k (z' ++ [j])) =
      if i' = j then k (z ++ [j]) else 0 := by
  obtain ⟨a, rfl, ha⟩ : ∃ a, z = [a] ∧ a < dim n := by
    rcases vz with _ | ⟨hz, rest⟩
    cases rest
    exact ⟨_, rfl, hz⟩
  rw [hd] at ha
  apply inj
  simp only [sumOver, wordBlock_single, hi', ite_true, mate, List.singleton_append, map_sum, map_mul]
  have lhs : ∀ a' : Fin (dim n), φ (h (n, false) j i' a'.val a) * φ (k [a'.val, j]) =
      (B * passageBlock O ⟨j, hj⟩ ⟨i', hi'⟩ * Bᴴ) (eX.symm ⟨a'.val, hd ▸ a'.isLt⟩) (eX.symm ⟨a, ha⟩) *
        (D * Bᴴ) ⟨j, hj⟩ (eX.symm ⟨a'.val, hd ▸ a'.isLt⟩) := by
    intro a'
    rw [hpass, natBlock_lt _ hj hi' (hd ▸ a'.isLt) ha, passageBlock_reindexPassage, transportCodePassage_block,
      hk a'.val j (hd ▸ a'.isLt) hj]
    rfl
  rw [Finset.sum_congr rfl fun a' _ => lhs a']
  have reindex : ∑ a' : Fin (dim n), (B * passageBlock O ⟨j, hj⟩ ⟨i', hi'⟩ * Bᴴ) (eX.symm ⟨a'.val, hd ▸ a'.isLt⟩)
        (eX.symm ⟨a, ha⟩) * (D * Bᴴ) ⟨j, hj⟩ (eX.symm ⟨a'.val, hd ▸ a'.isLt⟩) =
      ((D * Bᴴ) * (B * passageBlock O ⟨j, hj⟩ ⟨i', hi'⟩ * Bᴴ)) ⟨j, hj⟩ (eX.symm ⟨a, ha⟩) := by
    rw [Matrix.mul_apply]
    exact (Fintype.sum_equiv ((finCongr hd).trans eX.symm)
      (fun a' : Fin (dim n) => (B * passageBlock O ⟨j, hj⟩ ⟨i', hi'⟩ * Bᴴ) (eX.symm ⟨a'.val, hd ▸ a'.isLt⟩)
        (eX.symm ⟨a, ha⟩) * (D * Bᴴ) ⟨j, hj⟩ (eX.symm ⟨a'.val, hd ▸ a'.isLt⟩))
      (fun s => (B * passageBlock O ⟨j, hj⟩ ⟨i', hi'⟩ * Bᴴ) s (eX.symm ⟨a, ha⟩) * (D * Bᴴ) ⟨j, hj⟩ s)
      (fun _ => rfl)).trans (Finset.sum_congr rfl fun s _ => mul_comm _ _)
  rw [reindex]
  have collapse : (D * Bᴴ) * (B * passageBlock O ⟨j, hj⟩ ⟨i', hi'⟩ * Bᴴ) =
      (D * passageBlock O ⟨j, hj⟩ ⟨i', hi'⟩) * Bᴴ := by
    rw [Matrix.mul_assoc D, ← Matrix.mul_assoc Bᴴ, ← Matrix.mul_assoc Bᴴ, iso, Matrix.one_mul, Matrix.mul_assoc]
  rw [collapse, Matrix.mul_apply]
  simp only [Matrix.mul_apply, row_mul_ownBlock O blocks D diag ⟨j, hj⟩ ⟨i', hi'⟩]
  by_cases e : i' = j
  · subst e
    simp only [ite_true, hk a i' ha hj, Matrix.mul_apply]
  · have e' : (⟨i', hi'⟩ : Fin q) ≠ ⟨j, hj⟩ := fun h => e (Fin.mk.inj h)
    simp [e, e']

omit [DecidableEq X] in
/-- The native opposite square at one entry: `Σ_x S((f, c), (y, x)) D(x, b) = Σ_a D(f, a) U_(c y)(a, b)`. -/
theorem oppositeSquare_entry (U : Matrix (X × Fin q) (Fin q × X) ℂ) (Sx : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)
    (D : Matrix (Fin q) X ℂ) (square : Sx * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ D) = (D ⊗ₖ 1) * U)
    (f c y : Fin q) (b : X) :
    ∑ x, Sx (f, c) (y, x) * D x b = ∑ a, D f a * passageBlock U c y a b := by
  have l : (Sx * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ D)) (f, c) (y, b) = ∑ x, Sx (f, c) (y, x) * D x b := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have r : ((D ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * U) (f, c) (y, b) = ∑ a, D f a * passageBlock U c y a b := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, passageBlock]
  rw [← l, square]
  exact r

/-- **The opposite square of the decoder of a bank current in the table** (for Lemma 14.13), in the
state form: from the native square `S (I ⊗ D) = (D ⊗ I) U` with the source crossing `S` and the opposite
passage `U` read on the letter as `B U Bᴴ`. -/
theorem bankDecoder_oppositeSquare (inj : Function.Injective φ) (eX : S ≃ Fin d) (B : Matrix S X ℂ)
    (iso : Bᴴ * B = 1) (U : Matrix (X × Fin q) (Fin q × X) ℂ) (Sx : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)
    (D : Matrix (Fin q) X ℂ) (square : Sx * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ D) = (D ⊗ₖ 1) * U)
    {dim : ℕ → ℕ} (n : ℕ) (hd : dim n = d) (h : Blocks K')
    (hpass : ∀ j i u v, φ (h (n, false) j i u v) =
      natBlock (reindexPassage eX (Equiv.refl (Fin q)) (transportCodePassage B U)) j i u v)
    (mate : ∀ j i u v, h (n, true) j i u v = h (n, false) i j v u)
    (σ : ℕ → ℕ → ℕ → ℕ → K') (hσ : ∀ f c y x : Fin q, φ (σ f.val c.val y.val x.val) = Sx (f, c) (y, x))
    (k : List ℕ → K') (hk : ∀ a' i (ha : a' < d) (hi : i < q), φ (k [a', i]) = (D * Bᴴ) ⟨i, hi⟩ (eX.symm ⟨a', ha⟩))
    (y f c : ℕ) (hy : y < q) (hf : f < q) (hc : c < q) (z : List ℕ) (vz : Valid dim [(n, true)] z) :
    ∑ x : Fin q, σ f c y x.val * k (z ++ [x.val]) =
      sumOver dim [(n, true)] (fun z' => wordBlock q h [(n, true)] y c z z' * k (z' ++ [f])) := by
  obtain ⟨a, rfl, ha⟩ : ∃ a, z = [a] ∧ a < dim n := by
    rcases vz with _ | ⟨hz, rest⟩
    cases rest
    exact ⟨_, rfl, hz⟩
  rw [hd] at ha
  apply inj
  simp only [sumOver, wordBlock_single, hy, ite_true, mate, List.singleton_append, map_sum, map_mul]
  have rhs : ∀ a' : Fin (dim n), φ (h (n, false) c y a'.val a) * φ (k [a'.val, f]) =
      (B * passageBlock U ⟨c, hc⟩ ⟨y, hy⟩ * Bᴴ) (eX.symm ⟨a'.val, hd ▸ a'.isLt⟩) (eX.symm ⟨a, ha⟩) *
        (D * Bᴴ) ⟨f, hf⟩ (eX.symm ⟨a'.val, hd ▸ a'.isLt⟩) := by
    intro a'
    rw [hpass, natBlock_lt _ hc hy (hd ▸ a'.isLt) ha, passageBlock_reindexPassage, transportCodePassage_block,
      hk a'.val f (hd ▸ a'.isLt) hf]
    rfl
  rw [Finset.sum_congr rfl fun a' _ => rhs a']
  have reindex : ∑ a' : Fin (dim n), (B * passageBlock U ⟨c, hc⟩ ⟨y, hy⟩ * Bᴴ) (eX.symm ⟨a'.val, hd ▸ a'.isLt⟩)
        (eX.symm ⟨a, ha⟩) * (D * Bᴴ) ⟨f, hf⟩ (eX.symm ⟨a'.val, hd ▸ a'.isLt⟩) =
      ((D * Bᴴ) * (B * passageBlock U ⟨c, hc⟩ ⟨y, hy⟩ * Bᴴ)) ⟨f, hf⟩ (eX.symm ⟨a, ha⟩) := by
    rw [Matrix.mul_apply]
    exact (Fintype.sum_equiv ((finCongr hd).trans eX.symm)
      (fun a' : Fin (dim n) => (B * passageBlock U ⟨c, hc⟩ ⟨y, hy⟩ * Bᴴ) (eX.symm ⟨a'.val, hd ▸ a'.isLt⟩)
        (eX.symm ⟨a, ha⟩) * (D * Bᴴ) ⟨f, hf⟩ (eX.symm ⟨a'.val, hd ▸ a'.isLt⟩))
      (fun s => (B * passageBlock U ⟨c, hc⟩ ⟨y, hy⟩ * Bᴴ) s (eX.symm ⟨a, ha⟩) * (D * Bᴴ) ⟨f, hf⟩ s)
      (fun _ => rfl)).trans (Finset.sum_congr rfl fun s _ => mul_comm _ _)
  rw [reindex]
  have collapse : (D * Bᴴ) * (B * passageBlock U ⟨c, hc⟩ ⟨y, hy⟩ * Bᴴ) =
      (D * passageBlock U ⟨c, hc⟩ ⟨y, hy⟩) * Bᴴ := by
    rw [Matrix.mul_assoc D, ← Matrix.mul_assoc Bᴴ, ← Matrix.mul_assoc Bᴴ, iso, Matrix.one_mul, Matrix.mul_assoc]
  rw [collapse]
  have lhs : ∀ x : Fin q, φ (σ f c y x.val) * φ (k [a, x.val]) =
      Sx (⟨f, hf⟩, ⟨c, hc⟩) (⟨y, hy⟩, x) * (D * Bᴴ) x (eX.symm ⟨a, ha⟩) := by
    intro x
    rw [show φ (σ f c y x.val) = Sx (⟨f, hf⟩, ⟨c, hc⟩) (⟨y, hy⟩, x) from hσ ⟨f, hf⟩ ⟨c, hc⟩ ⟨y, hy⟩ x,
      hk a x.val ha x.isLt]
  rw [Finset.sum_congr rfl fun x _ => lhs x]
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← oppositeSquare_entry U Sx D square ⟨f, hf⟩ ⟨c, hc⟩ ⟨y, hy⟩ b, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

section UnitR

variable {K : Type} [Field K] [StarRing K] {dim : ℕ → ℕ} {h : Blocks K} {H : Matrix (Fin q) (Fin q) K}

/-- **The opposite square of the constant decoder of the shore R** (Section 14, the unit flip of `s_1^*`), in the
form of `oppositeSquareR` on the empty word: `Σ_y conj(s_1(x, y; c, f)) · 1 = Σ_w' h^[]_(x f) · 1`. -/
theorem unitDecoder_oppositeSquareR (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (x f c : ℕ) (hx : x < q) (hf : f < q)
    (hc : c < q) :
    ∑ y : Fin q, star (crossingEntry H x y.val c f) * (1 : K) =
      sumOver dim [] (fun z' => wordBlock q h [] x f [] z' * (1 : K)) := by
  simp only [mul_one, crossingEntry_sum_output hH hq x c f hx hc hf, sumOver, wordBlock]
  by_cases e : f = x
  · simp [e]
  · simp [e, Ne.symm e]

end UnitR

end SymPlGH.Record.Direct
