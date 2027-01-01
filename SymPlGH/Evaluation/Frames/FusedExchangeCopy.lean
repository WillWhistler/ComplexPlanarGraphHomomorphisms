module

public import SymPlGH.Evaluation.Frames.FusedCopySector
public import SymPlGH.Core.Physical.PhysicalSpectatorCrossing
public import SymPlGH.Core.Physical.PhysicalRawMerges

/-!
# The fused maps made of exchanges and the COPY of the last wire (Lemma 13.19)

See Lemma 13.19 (crossings extend to words by cabling; slot products, units, adjoints and permutations on
the full frame are actual; the merges `β_i=m(I⊗γ_i)` copy slots into new wires).

For a code family `F`, `ExchangeCopy w v M` says that the fused map `M` is a product of coherent exchanges and COPYs
of the last wire, carrying the sector of the sorts `w` into the sector of the sorts `v`:

* `ExchangeCopy.sector`: such a map carries the sort projection of `w` into that of `v`;
* `sectorConj_comp`: the reading of a product between two sectors is the product of the readings through the
  intermediate sector;
* `appendWireMatrix_fρ`, `ExchangeCopy.appendWire`: an identity wire appended to such a map gives such a map, the
  appended sort kept: an appended exchange is an exchange, and an appended COPY of the last wire is the COPY of the
  last wire conjugated by exchanges (COPY naturality, `appendCopyLast_eq_exchange`);
* `ExchangeCopy.one`, `ExchangeCopy.withSpectators`: the identity, and such a map beside spectator wires;
* `rawSlotCopy_exchangeCopy`, `rawTwoSlotCopy_exchangeCopy`, `rawPairStep_exchangeCopy`: the copies of one slot and
  of two slots into new last wires, beside spectators, made of exchanges and COPYs alone (`rawSlotCopy`,
  `rawTwoSlotCopy`, `rawPairStep`), from the sorts `w` to the sorts `w` followed by the sorts of the copied slots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition Equiv
open scoped Kronecker

namespace CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **The fused maps made of the coherent exchanges and the COPY of the last wire**, carrying the sector of the sorts
`w` into the sector of the sorts `v`. -/
inductive ExchangeCopy : ∀ {a b : ℕ}, (Fin (a + 1) → σ) → (Fin (b + 1) → σ) →
    Matrix (Fin (b + 1) → F.Pt) (Fin (a + 1) → F.Pt) ℂ → Prop
  | exchange {m : ℕ} (π : Perm (Fin (m + 2))) (w v : Fin (m + 2) → σ) (hv : v = fun i => w (π⁻¹ i)) :
      ExchangeCopy w v (F.fρ m π)
  | copy {m : ℕ} (w : Fin (m + 1) → σ) (v : Fin (m + 2) → σ) (hv : v = Fin.snoc w (w (Fin.last m))) :
      ExchangeCopy w v (copyLastWireMatrix (C := F.Pt) (K := ℂ) (n := m))
  | comp {a b c : ℕ} {w : Fin (a + 1) → σ} {u : Fin (b + 1) → σ} {v : Fin (c + 1) → σ}
      {A : Matrix (Fin (c + 1) → F.Pt) (Fin (b + 1) → F.Pt) ℂ}
      {B : Matrix (Fin (b + 1) → F.Pt) (Fin (a + 1) → F.Pt) ℂ} :
      ExchangeCopy w u B → ExchangeCopy u v A → ExchangeCopy w v (A * B)

variable {F}

/-- **A map made of exchanges and COPYs carries the sector of `w` into the sector of `v`.** -/
theorem ExchangeCopy.sector {a b : ℕ} {w : Fin (a + 1) → σ} {v : Fin (b + 1) → σ}
    {M : Matrix (Fin (b + 1) → F.Pt) (Fin (a + 1) → F.Pt) ℂ} (h : F.ExchangeCopy w v M) :
    M * F.sortProjection w = F.sortProjection v * M := by
  induction h with
  | exchange π w v hv =>
    subst hv
    exact F.fusedExchange_sortProjection _ π w
  | copy w v hv =>
    subst hv
    exact F.copyLastWireMatrix_sortProjection w
  | comp _ _ ihB ihA =>
    rw [Matrix.mul_assoc, ihB, ← Matrix.mul_assoc, ihA, Matrix.mul_assoc]

variable (F)

/-- **The reading of a product between two sectors is the product of the readings through the intermediate sector**,
when the second factor carries the sector of `w` into the sector of `u`. -/
theorem sectorConj_comp {a b c : ℕ} (w : Fin a → σ) (u : Fin b → σ) (v : Fin c → σ)
    (A : Matrix (Fin c → F.Pt) (Fin b → F.Pt) ℂ) (B : Matrix (Fin b → F.Pt) (Fin a → F.Pt) ℂ)
    (hB : B * F.sortProjection w = F.sortProjection u * B) :
    (F.sectorMat v)ᴴ * (A * B) * F.sectorMat w =
      ((F.sectorMat v)ᴴ * A * F.sectorMat u) * ((F.sectorMat u)ᴴ * B * F.sectorMat w) := by
  have hΛ : F.sortProjection w * F.sectorMat w = F.sectorMat w := by
    rw [← F.sectorMat_range w, Matrix.mul_assoc, F.sectorMat_iso w, Matrix.mul_one]
  calc (F.sectorMat v)ᴴ * (A * B) * F.sectorMat w
      = (F.sectorMat v)ᴴ * A * (B * (F.sortProjection w * F.sectorMat w)) := by
        rw [hΛ]
        simp only [Matrix.mul_assoc]
    _ = (F.sectorMat v)ᴴ * A * ((F.sectorMat u * (F.sectorMat u)ᴴ) * B * F.sectorMat w) := by
        rw [← Matrix.mul_assoc B, hB, F.sectorMat_range u]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **An exchange with an identity wire appended is an exchange**, of the permutation fixing the last wire. -/
theorem appendWireMatrix_fρ (m : ℕ) (π : Perm (Fin (m + 2))) :
    appendWireMatrix (F.fρ m π) = F.fρ (m + 1) (Perm.viaEmbeddingHom Fin.castSuccEmb π) := by
  rw [appendWireMatrix_eq_localize]
  exact (physicalExchangeRepresentation_viaEmbedding F.fR F.fR_square F.fR_braid Fin.castSuccEmb (by intro i; rfl)
    π).symm

omit [Fintype σ] [DecidableEq σ] in
/-- The sorts after an exchange with an identity wire appended. -/
theorem snoc_exchange_sorts {m : ℕ} (π : Perm (Fin (m + 2))) (w : Fin (m + 2) → σ) (s : σ) :
    (Fin.snoc (fun i => w (π⁻¹ i)) s : Fin (m + 3) → σ) =
      fun i => (Fin.snoc w s : Fin (m + 3) → σ) ((Perm.viaEmbeddingHom Fin.castSuccEmb π)⁻¹ i) := by
  funext i
  rw [← map_inv]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hn : Fin.last (m + 2) ∉ Set.range (Fin.castSuccEmb : Fin (m + 2) ↪ Fin (m + 3)) := by
      rintro ⟨j, hj⟩
      exact Fin.castSucc_ne_last j hj
    rw [Fin.snoc_last, Perm.viaEmbeddingHom_apply, Perm.viaEmbedding_apply_of_notMem _ _ _ hn, Fin.snoc_last]
  · have e := Perm.viaEmbedding_apply π⁻¹ (Fin.castSuccEmb : Fin (m + 2) ↪ Fin (m + 3)) j
    rw [Fin.snoc_castSucc, Perm.viaEmbeddingHom_apply]
    change _ = (Fin.snoc w s : Fin (m + 3) → σ) ((π⁻¹.viaEmbedding Fin.castSuccEmb) (Fin.castSuccEmb j))
    rw [e]
    exact (Fin.snoc_castSucc (α := fun _ => σ) _ _ _).symm

omit [Fintype σ] [DecidableEq σ] in
/-- The sorts along the COPY of the last wire with an identity wire appended, by COPY naturality: exchange the
appended wire with the copied one, copy, and move the appended wire back across both copies. -/
theorem copy_append_sorts (m : ℕ) (w : Fin (m + 1) → σ) (s : σ) :
    (fun i : Fin (m + 3) =>
      (Fin.snoc (fun j : Fin (m + 2) =>
          (Fin.snoc w s : Fin (m + 2) → σ) ((adjacentSwap (Fin.natAdd m (0 : Fin 1)))⁻¹ j))
        ((Fin.snoc w s : Fin (m + 2) → σ) ((adjacentSwap (Fin.natAdd m (0 : Fin 1)))⁻¹ (Fin.last (m + 1)))) :
          Fin (m + 3) → σ)
        ((adjacentSwap (Fin.natAdd m (0 : Fin 2)))⁻¹ ((adjacentSwap (Fin.natAdd m (1 : Fin 2)))⁻¹ i))) =
      (Fin.snoc (Fin.snoc w (w (Fin.last m)) : Fin (m + 2) → σ) s : Fin (m + 3) → σ) := by
  have e0 : adjacentSwap (Fin.natAdd m (0 : Fin 1)) = swap (Fin.last m).castSucc (Fin.last (m + 1)) := by
    unfold adjacentSwap
    congr 1
  have e1 : adjacentSwap (Fin.natAdd m (0 : Fin 2)) =
      swap (Fin.last m).castSucc.castSucc (Fin.last (m + 1)).castSucc := by
    unfold adjacentSwap
    congr 1
  have e2 : adjacentSwap (Fin.natAdd m (1 : Fin 2)) = swap (Fin.last (m + 1)).castSucc (Fin.last (m + 2)) := by
    unfold adjacentSwap
    congr 1
  simp only [e0, e1, e2, Equiv.swap_inv]
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.snoc_castSucc, Fin.snoc_last]
  refine Fin.lastCases ?_ (fun i => ?_) i
  · have h1 : Fin.last (m + 2) ≠ (Fin.last m).castSucc.castSucc :=
      Fin.ne_of_val_ne (by simp only [Fin.val_last, Fin.val_castSucc]; omega)
    have h2 : Fin.last (m + 2) ≠ (Fin.last (m + 1)).castSucc :=
      Fin.ne_of_val_ne (by simp only [Fin.val_last, Fin.val_castSucc]; omega)
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1 h2,
      Fin.snoc_castSucc, Fin.snoc_last]
  refine Fin.lastCases ?_ (fun k => ?_) i
  · have h1 : (Fin.last m).castSucc.castSucc ≠ (Fin.last (m + 1)).castSucc :=
      Fin.ne_of_val_ne (by simp only [Fin.val_last, Fin.val_castSucc]; omega)
    have h2 : (Fin.last m).castSucc.castSucc ≠ Fin.last (m + 2) :=
      Fin.ne_of_val_ne (by simp only [Fin.val_last, Fin.val_castSucc]; omega)
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1 h2,
      Fin.snoc_castSucc]
  · have hk := k.isLt
    have h1 : k.castSucc.castSucc.castSucc ≠ (Fin.last (m + 1)).castSucc :=
      Fin.ne_of_val_ne (by simp only [Fin.val_last, Fin.val_castSucc]; omega)
    have h2 : k.castSucc.castSucc.castSucc ≠ Fin.last (m + 2) :=
      Fin.ne_of_val_ne (by simp only [Fin.val_last, Fin.val_castSucc]; omega)
    have h3 : k.castSucc.castSucc.castSucc ≠ (Fin.last m).castSucc.castSucc :=
      Fin.ne_of_val_ne (by simp only [Fin.val_last, Fin.val_castSucc]; omega)
    have h4 : k.castSucc.castSucc ≠ (Fin.last m).castSucc :=
      Fin.ne_of_val_ne (by simp only [Fin.val_last, Fin.val_castSucc]; omega)
    have h5 : k.castSucc.castSucc ≠ Fin.last (m + 1) :=
      Fin.ne_of_val_ne (by simp only [Fin.val_last, Fin.val_castSucc]; omega)
    simp only [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h1,
      Equiv.swap_apply_of_ne_of_ne h4 h5, Fin.snoc_castSucc]

variable {F}

/-- **An identity wire appended to a map made of exchanges and COPYs gives such a map**, the appended sort kept. -/
theorem ExchangeCopy.appendWire {a b : ℕ} {w : Fin (a + 1) → σ} {v : Fin (b + 1) → σ}
    {M : Matrix (Fin (b + 1) → F.Pt) (Fin (a + 1) → F.Pt) ℂ} (h : F.ExchangeCopy w v M) (s : σ) :
    F.ExchangeCopy (Fin.snoc w s : Fin (a + 2) → σ) (Fin.snoc v s : Fin (b + 2) → σ) (appendWireMatrix M) := by
  induction h with
  | exchange π w v hv =>
    subst hv
    rw [F.appendWireMatrix_fρ]
    exact ExchangeCopy.exchange _ _ _ (snoc_exchange_sorts π w s)
  | copy w v hv =>
    subst hv
    rw [appendCopyLast_eq_exchange F.fR F.fR_square F.fR_natural,
      ← physicalExchangeRepresentation_swap F.fR F.fR_square F.fR_braid,
      ← physicalExchangeRepresentation_swap F.fR F.fR_square F.fR_braid,
      ← physicalExchangeRepresentation_swap F.fR F.fR_square F.fR_braid]
    refine ExchangeCopy.comp (ExchangeCopy.exchange _ _ _ rfl) (ExchangeCopy.comp (ExchangeCopy.copy _ _ rfl)
      (ExchangeCopy.comp (ExchangeCopy.exchange _ _ _ rfl) (ExchangeCopy.exchange _ _ _ ?_)))
    exact (copy_append_sorts _ w s).symm
  | comp _ _ ihB ihA =>
    rw [appendWireMatrix_mul]
    exact ExchangeCopy.comp ihB ihA

/-- The identity is made of exchanges, the exchange of the identity permutation. -/
theorem ExchangeCopy.one {m : ℕ} (w : Fin (m + 2) → σ) : F.ExchangeCopy w w 1 := by
  have h := ExchangeCopy.exchange (F := F) (1 : Perm (Fin (m + 2))) w w (by funext i; rfl)
  rwa [map_one] at h

omit [Fintype σ] [DecidableEq σ] in
/-- The sorts of a cable with no spectator wire. -/
theorem splitCable_symm_zero {a : ℕ} (u : Fin a → σ) (t : Fin 0 → σ) (h : a + 0 = a) :
    (splitCable a 0 a h).symm (u, t) = u := by
  funext i
  simp [splitCable]

omit [Fintype σ] [DecidableEq σ] in
/-- The sorts of a cable split after `a` wires, the first spectator wire moved to the first part. -/
theorem splitCable_symm_succ {a k N : ℕ} (u : Fin a → σ) (t : Fin (k + 1) → σ) (h : a + (k + 1) = N)
    (h' : a + 1 + k = N) :
    (splitCable (a + 1) k N h').symm (Fin.snoc u (t 0), fun j => t j.succ) =
      (splitCable a (k + 1) N h).symm (u, t) := by
  funext i
  obtain ⟨i, hi⟩ := i
  simp only [splitCable, Equiv.coe_fn_symm_mk, Fin.snoc, Fin.castLT, cast_eq]
  split_ifs <;> first | omega | rfl | (congr 1; ext; simp_all; omega) | simp_all

/-- A matrix beside no spectator wire is the matrix. -/
theorem withSpectators_zero_wires {C : Type*} [Fintype C] [DecidableEq C] {a b : ℕ} (hN : a + 0 = a)
    (hM : b + 0 = b) (X : Matrix (Fin a → C) (Fin b → C) ℂ) : withSpectators 0 hN hM X = X := by
  ext y x
  simp only [withSpectators, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs with h
  · exact (mul_one _).trans rfl
  · exact (h (Subsingleton.elim _ _)).elim

/-- **A map made of exchanges and COPYs beside spectator wires is such a map**, the sorts of the spectators kept. -/
theorem ExchangeCopy.withSpectators : ∀ (k : ℕ) {a b N K : ℕ} {w : Fin (a + 1) → σ} {v : Fin (b + 1) → σ}
    {M : Matrix (Fin (b + 1) → F.Pt) (Fin (a + 1) → F.Pt) ℂ}, F.ExchangeCopy w v M →
    ∀ (hN : b + 1 + k = N + 1) (hK : a + 1 + k = K + 1) (t : Fin k → σ),
      F.ExchangeCopy ((splitCable (a + 1) k (K + 1) hK).symm (w, t))
        ((splitCable (b + 1) k (N + 1) hN).symm (v, t)) (SymPlGH.CopyPartition.withSpectators k hN hK M)
  | 0, a, b, N, K, w, v, M, h, hN, hK, t => by
    obtain rfl : N = b := by omega
    obtain rfl : K = a := by omega
    rw [withSpectators_zero_wires, splitCable_symm_zero, splitCable_symm_zero]
    exact h
  | k + 1, a, b, N, K, w, v, M, h, hN, hK, t => by
    rw [withSpectators_succ, withSpectators_one_eq_appendWireMatrix,
      ← splitCable_symm_succ w t hK (by omega), ← splitCable_symm_succ v t hN (by omega)]
    exact ExchangeCopy.withSpectators k (h.appendWire (t 0)) _ _ _

variable (F)

/-- **The raw copy of the slot `i` is made of exchanges and the COPY of the last wire**, from the sorts `w` to the
sorts `w` followed by the sort of the slot `i`. -/
theorem rawSlotCopy_exchangeCopy {n : ℕ} (w : Fin (n + 2) → σ) (i : Fin (n + 2)) :
    F.ExchangeCopy w (Fin.snoc w (w i) : Fin (n + 3) → σ) (rawSlotCopy (n := n) F.fR F.fR_square F.fR_braid i) := by
  unfold rawSlotCopy
  rw [physicalExchangeRepresentation_conjTranspose F.fR F.fR_square F.fR_braid F.fR_adjoint]
  refine ExchangeCopy.comp (ExchangeCopy.exchange _ _ _ rfl)
    (ExchangeCopy.comp (ExchangeCopy.copy _ _ rfl) (ExchangeCopy.exchange _ _ _ ?_))
  refine Eq.trans ?_ (snoc_exchange_sorts _ _ _)
  congr 1
  · funext j
    simp
  · simp

/-- **The raw copy of two slots is made of exchanges and COPYs**, from the sorts `w` to the sorts `w` followed by the
sorts of the two slots. -/
theorem rawTwoSlotCopy_exchangeCopy {n : ℕ} (w : Fin (n + 2) → σ) (a b : Fin (n + 2)) :
    F.ExchangeCopy w (Fin.snoc (Fin.snoc w (w a)) (w b) : Fin (n + 4) → σ)
      (rawTwoSlotCopy (n := n) F.fR F.fR_square F.fR_braid a b) :=
  ExchangeCopy.comp (rawSlotCopy_exchangeCopy F w b) ((rawSlotCopy_exchangeCopy F w a).appendWire (w b))

/-- **The raw copy of two slots beside `k` spectator wires is made of exchanges and COPYs**, the sorts of the
spectators kept. -/
theorem rawPairStep_exchangeCopy {n : ℕ} (k : ℕ) (a b : Fin (n + 2)) (u : Fin (n + 2) → σ) (t : Fin k → σ) :
    F.ExchangeCopy ((splitCable (n + 2) k (n + k + 2) (by omega)).symm (u, t))
      ((splitCable (n + 4) k (n + k + 4) (by omega)).symm (Fin.snoc (Fin.snoc u (u a)) (u b), t))
      (rawPairStep (n := n) F.fR F.fR_square F.fR_braid k a b) :=
  (rawTwoSlotCopy_exchangeCopy F u a b).withSpectators k (N := n + k + 3) (K := n + k + 1) (by omega) (by omega) t

end CodeFamily

end SymPlGH.Evaluation.Frames
