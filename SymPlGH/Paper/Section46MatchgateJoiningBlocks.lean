module

public import SymPlGH.Paper.Section46MatchgateJoining

/-!
# Lemma 46.9 on strings of blocks

The operations of Lemma 46.9 for functions of `N` blocks of `l` bits, read as functions of
`N l` bits (bit `j` of block `i` at `j + l i`).

* `BlockMGI F`: the function `F` of `N` blocks satisfies (27.mgi) as a function of `N l` bits.
* `BlockMGI.swap`: the cyclic shift by whole blocks, `(x, y) ↦ F(y, x)`.
* `BlockMGI.join`: the plane joining along `S` blocks,
  `(x, y) ↦ Σ_z F(x, z) G(rev z, y)`, where `rev z` reverses the order of the blocks and the
  bits inside each block.
* `BlockMGI.cast`: renaming the number of blocks along an equality.
* `BlockMGI.gammaMatrix_mem`: a function of `2K` blocks gives the matrix `A_Γ` of `(46.class)`
  at width `K l`, with `A_Γ(ξ, ξ') = Γ(ξ, rev ξ')`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.MatchgateCycles

open Finset SymPlGH.Bridge

variable {l : ℕ}

/-- The reversal of a string of `N` blocks: the blocks in the opposite order, each reversed. -/
def revBlocks {N : ℕ} (z : Fin N → Finset (Fin l)) : Fin N → Finset (Fin l) :=
  fun i => revSet l (z (Fin.rev i))

/-- A function of `N` blocks of `l` bits that satisfies (27.mgi) as a function of `N l` bits. -/
def BlockMGI {N : ℕ} (F : (Fin N → Finset (Fin l)) → ℂ) : Prop :=
  CaiFuMatchgateIdentities (fun S : Finset (Fin (N * l)) => F (blockPart S))

theorem blockMGI_iff {N : ℕ} (f : Finset (Fin (N * l)) → ℂ) :
    BlockMGI (fun x => f (blockSet N l x)) ↔ CaiFuMatchgateIdentities f := by
  unfold BlockMGI
  simp only [blockSet_blockPart]

theorem mem_blockPart_iff {N : ℕ} (S : Finset (Fin (N * l))) (i : Fin N) (j : Fin l) :
    j ∈ blockPart S i ↔ bpos i j ∈ S := by
  simp [blockPart, bpos]

theorem BlockMGI.congr {N : ℕ} {F G : (Fin N → Finset (Fin l)) → ℂ} (hF : BlockMGI F)
    (h : ∀ x, F x = G x) : BlockMGI G := by
  have e : F = G := funext h
  subst e
  exact hF

theorem BlockMGI.cast {N M : ℕ} (h : N = M) {F : (Fin N → Finset (Fin l)) → ℂ}
    (hF : BlockMGI F) :
    BlockMGI (fun x : Fin M → Finset (Fin l) => F (fun i => x (Fin.cast h i))) := by
  subst h
  simpa using hF

/-- A function of two blocks. -/
theorem blockMGI_twoBlockValue {Θ : Finset (Fin (2 * l)) → ℂ}
    (hΘ : CaiFuMatchgateIdentities Θ) :
    BlockMGI (fun x : Fin 2 → Finset (Fin l) => twoBlockValue l Θ (x 0) (x 1)) := by
  refine ((blockMGI_iff Θ).mpr hΘ).congr fun x => ?_
  rw [twoBlockValue, ← blockSet_two]
  rw [show x = ![x 0, x 1] from funext fun i => by fin_cases i <;> rfl]
  rfl

/-- The place of bit `rev j` of block `rev i` is the reversal of the place of bit `j` of
block `i`. -/
theorem rev_bpos {N : ℕ} (i : Fin N) (j : Fin l) :
    Fin.rev (bpos i j) = bpos (Fin.rev i) (Fin.rev j) := by
  apply Fin.ext
  rw [Fin.val_rev, bpos_val, bpos_val, Fin.val_rev, Fin.val_rev]
  have hi := i.isLt
  have hj := j.isLt
  have hb : (j : ℕ) + l * i + 1 ≤ N * l := by nlinarith
  apply Nat.sub_eq_of_eq_add
  zify [hb, show (j : ℕ) + 1 ≤ l by omega, show (i : ℕ) + 1 ≤ N by omega]
  ring

/-- Renaming the bits along an equality of their numbers. -/
theorem caiFu_transport {n n' : ℕ} (h : n = n') {ψ : Finset (Fin n) → ℂ}
    (hψ : CaiFuMatchgateIdentities ψ) :
    CaiFuMatchgateIdentities
      (fun S : Finset (Fin n') => ψ (S.map (finCongr h.symm).toEmbedding)) := by
  subst h
  have e : (fun S : Finset (Fin n) => ψ (S.map (finCongr rfl).toEmbedding)) = ψ := by
    funext S
    congr 1
    ext x
    simp
  rw [e]
  exact hψ

theorem cyclicShift_iterate_apply {m : ℕ} (ψ : Finset (Fin m) → ℂ) (k : ℕ)
    (T : Finset (Fin m)) :
    (cyclicShift^[k] ψ) T = ψ (univ.filter fun q : Fin m =>
      (⟨((q : ℕ) + k) % m, Nat.mod_lt _ (by have := q.isLt; omega)⟩ : Fin m) ∈ T) := by
  induction k generalizing T with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.add_zero]
    congr 1
    ext q
    simp [Nat.mod_eq_of_lt q.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', cyclicShift, ih]
    congr 1
    ext q
    simp only [mem_filter, mem_univ, true_and, Finset.mem_map_equiv, Equiv.symm_symm]
    have hq := q.isLt
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have e : finRotate (n + 1) ⟨((q : ℕ) + k) % (n + 1), Nat.mod_lt _ (by omega)⟩ =
        ⟨((q : ℕ) + (k + 1)) % (n + 1), Nat.mod_lt _ (by omega)⟩ := by
      rw [finRotate_apply]
      apply Fin.ext
      rw [Fin.val_add]
      simp only [Fin.val_one']
      rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
    rw [e]

theorem caiFu_cyclicShift_iterate {m : ℕ} {ψ : Finset (Fin m) → ℂ}
    (hψ : CaiFuMatchgateIdentities ψ) (k : ℕ) : CaiFuMatchgateIdentities (cyclicShift^[k] ψ) := by
  induction k with
  | zero => exact hψ
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact caiFu_cyclicShift ih

/-- (i) for blocks: **the cyclic shift by whole blocks**, `(y, x) ↦ F(x, y)`. -/
theorem BlockMGI.swap {A B : ℕ} {F : (Fin (A + B) → Finset (Fin l)) → ℂ} (hF : BlockMGI F) :
    BlockMGI (fun x : Fin (B + A) → Finset (Fin l) =>
      F (Fin.append (fun i => x (Fin.natAdd B i)) (fun i => x (Fin.castAdd A i)))) := by
  have h1 := caiFu_transport (show (A + B) * l = (B + A) * l by ring)
    (caiFu_cyclicShift_iterate hF (B * l))
  unfold BlockMGI
  convert h1 using 1
  funext T
  rw [cyclicShift_iterate_apply]
  beta_reduce
  congr 1
  funext i
  ext j
  refine Fin.addCases (fun i0 => ?_) (fun i1 => ?_) i
  · simp only [Fin.append_left, mem_blockPart_iff, mem_filter, mem_univ, true_and,
      Finset.mem_map_equiv]
    apply Iff.of_eq
    congr 1
    apply Fin.ext
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, bpos_val, Fin.val_castAdd,
      Fin.val_natAdd]
    have hi := i0.isLt
    have hj := j.isLt
    rw [Nat.mod_eq_of_lt (by nlinarith)]
    ring
  · simp only [Fin.append_right, mem_blockPart_iff, mem_filter, mem_univ, true_and,
      Finset.mem_map_equiv]
    apply Iff.of_eq
    congr 1
    apply Fin.ext
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, bpos_val, Fin.val_castAdd,
      Fin.val_natAdd]
    have hi := i1.isLt
    have hj := j.isLt
    rw [show (j : ℕ) + l * (A + i1) + B * l = (j + l * i1) + (A + B) * l by ring,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by nlinarith)]

/-- (ii) for blocks: **the plane joining** along `S` blocks,
`(x, y) ↦ Σ_z F(x, z) G(rev z, y)`. -/
theorem BlockMGI.join {A S B : ℕ} {F : (Fin (A + S) → Finset (Fin l)) → ℂ}
    {G : (Fin (S + B) → Finset (Fin l)) → ℂ} (hF : BlockMGI F) (hG : BlockMGI G) :
    BlockMGI (fun x : Fin (A + B) → Finset (Fin l) => ∑ z : Fin S → Finset (Fin l),
      F (Fin.append (fun i => x (Fin.castAdd B i)) z) *
        G (Fin.append (revBlocks z) (fun i => x (Fin.natAdd A i)))) := by
  have hψ := caiFu_transport (show (A + S) * l = A * l + S * l by ring) hF
  have hφ := caiFu_transport (show (S + B) * l = S * l + B * l by ring) hG
  have h2 := caiFu_transport (show A * l + B * l = (A + B) * l by ring) (caiFu_planeJoin hψ hφ)
  unfold BlockMGI
  convert h2 using 1
  funext T
  simp only [planeJoin]
  rw [← (blockStringEquiv S l).sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [blockStringEquiv, Equiv.coe_fn_mk]
  congr 2
  · funext i
    ext j
    refine Fin.addCases (fun i0 => ?_) (fun i1 => ?_) i
    · simp only [Fin.append_left, mem_blockPart_iff, Finset.mem_map_equiv]
      have e : (finCongr (show (A + S) * l = A * l + S * l by ring).symm).symm
          (bpos (Fin.castAdd S i0) j) =
          Fin.castAdd (S * l) ⟨j + l * i0, by have := i0.isLt; have := j.isLt; nlinarith⟩ :=
        Fin.ext (by simp [bpos_val])
      rw [e, castAdd_mem_appendSet]
      simp only [leftSet, mem_filter, mem_univ, true_and, Finset.mem_map_equiv]
      apply Iff.of_eq
      congr 1
    · simp only [Fin.append_right, mem_blockPart_iff, Finset.mem_map_equiv]
      have e : (finCongr (show (A + S) * l = A * l + S * l by ring).symm).symm
          (bpos (Fin.natAdd A i1) j) = Fin.natAdd (A * l) (bpos i1 j) :=
        Fin.ext (by simp [bpos_val]; ring)
      rw [e, natAdd_mem_appendSet, mem_blockSet]
  · funext i
    ext j
    refine Fin.addCases (fun i0 => ?_) (fun i1 => ?_) i
    · simp only [Fin.append_left, mem_blockPart_iff, Finset.mem_map_equiv, revBlocks]
      have e : (finCongr (show (S + B) * l = S * l + B * l by ring).symm).symm
          (bpos (Fin.castAdd B i0) j) = Fin.castAdd (B * l) (bpos i0 j) :=
        Fin.ext (by simp [bpos_val])
      rw [e, castAdd_mem_appendSet]
      simp only [mem_revSet, rev_bpos, mem_blockSet]
    · simp only [Fin.append_right, mem_blockPart_iff, Finset.mem_map_equiv]
      have e : (finCongr (show (S + B) * l = S * l + B * l by ring).symm).symm
          (bpos (Fin.natAdd S i1) j) =
          Fin.natAdd (S * l) ⟨j + l * i1, by have := i1.isLt; have := j.isLt; nlinarith⟩ :=
        Fin.ext (by simp [bpos_val]; ring)
      rw [e, natAdd_mem_appendSet]
      simp only [rightSet, mem_filter, mem_univ, true_and, Finset.mem_map_equiv]
      apply Iff.of_eq
      congr 1
      exact Fin.ext (by simp [bpos_val]; ring)

/-- **A function of `2K` blocks gives a member of the class `(46.class)`** at width `K l`:
`A_Γ(ξ, ξ') = Γ(ξ, rev ξ')`, `rev` on all `K l` bits. -/
theorem BlockMGI.gammaMatrix_mem {K : ℕ} {Γ : (Fin (K + K) → Finset (Fin l)) → ℂ}
    (hΓ : BlockMGI Γ) :
    ∃ M ∈ matchgateClass (K * l), ∀ ξ ξ' : Fin K → Finset (Fin l),
      M (blockSet K l ξ) (blockSet K l ξ') = Γ (Fin.append ξ (revBlocks ξ')) := by
  have hγ := caiFu_transport (show (K + K) * l = 2 * (K * l) by ring) hΓ
  refine ⟨gammaMatrix (K * l) _, (matchgateIdentities_iff_mem_matchgateClass _).mp hγ,
    fun ξ ξ' => ?_⟩
  rw [gammaMatrix_apply]
  congr 1
  funext i
  ext j
  refine Fin.addCases (fun i0 => ?_) (fun i1 => ?_) i
  · simp only [Fin.append_left, mem_blockPart_iff, Finset.mem_map_equiv]
    have e : (finCongr (show (K + K) * l = 2 * (K * l) by ring).symm).symm
        (bpos (Fin.castAdd K i0) j) = rowPlace (K * l) (bpos i0 j) :=
      Fin.ext (by simp [bpos_val, rowPlace_val])
    rw [e, rowPlace_mem_joinSet, mem_blockSet]
  · simp only [Fin.append_right, mem_blockPart_iff, Finset.mem_map_equiv, revBlocks,
      mem_revSet]
    have e : (finCongr (show (K + K) * l = 2 * (K * l) by ring).symm).symm
        (bpos (Fin.natAdd K i1) j) = colPlace (K * l) (bpos (Fin.rev i1) (Fin.rev j)) := by
      apply Fin.ext
      rw [colPlace_val, ← rev_bpos, Fin.val_rev]
      simp only [finCongr_symm, finCongr_apply, Fin.val_cast, bpos_val, Fin.val_natAdd]
      have hi := i1.isLt
      have hj := j.isLt
      have hb : (j : ℕ) + l * i1 + 1 ≤ K * l := by nlinarith
      zify [hb, show 1 ≤ 2 * (K * l) by nlinarith,
        show K * l - ((j : ℕ) + l * i1 + 1) ≤ 2 * (K * l) - 1 by omega]
      ring
    rw [e, colPlace_mem_joinSet, mem_blockSet]

end SymPlGH.Paper.MatchgateCycles
