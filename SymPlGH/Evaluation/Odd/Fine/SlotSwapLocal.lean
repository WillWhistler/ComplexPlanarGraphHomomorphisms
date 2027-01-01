module

public import SymPlGH.Evaluation.Odd.Fine.PairReadOld
public import SymPlGH.Evaluation.Odd.Fine.SlotSwapSector
public import SymPlGH.Evaluation.Odd.Fine.PairOpenedSlots

/-!
# The exchange of two slots of one sort across slots of other sorts (Section 15)

Lemma 13.27, Section 15 (the second
slot pair of `K:= A ⊗ B` is reached from the cell by exchanges; by Theorem 15.11 the mixed passage
of the two outer codes is
the literal exchange).

When the crossings of codes of different sorts are literal, the coherent exchange of two slots `i < k` of one sort
whose slots between them all have other sorts is the self-crossing of their code placed at the two slots: the slots
between pass literally (`fρ_swap_sortProjection_local`). On the sector its entries are the identity off the two slots
and the crossing on them (`swapExchange_apply_local`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames Equiv
open scoped Kronecker

section Local

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- **The two ports `i`, `k`** of a frame. -/
def slotPairPorts {N : ℕ} (i k : Fin N) (h : i ≠ k) : Fin 2 ↪ Fin N :=
  ⟨![i, k], by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab h
    · exact absurd hab.symm h
    · rfl⟩

/-- The first port of the slot pair is `i`. -/
@[simp]
theorem slotPairPorts_zero {N : ℕ} (i k : Fin N) (h : i ≠ k) : slotPairPorts i k h 0 = i := rfl

/-- The second port of the slot pair is `k`. -/
@[simp]
theorem slotPairPorts_one {N : ℕ} (i k : Fin N) (h : i ≠ k) : slotPairPorts i k h 1 = k := rfl

/-- A slot lies in the range of the slot pair exactly when it is `i` or `k`. -/
theorem mem_range_slotPairPorts {N : ℕ} (i k : Fin N) (h : i ≠ k) (p : Fin N) :
    p ∈ Set.range (slotPairPorts i k h) ↔ p = i ∨ p = k := by
  constructor
  · rintro ⟨a, rfl⟩
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- **The crossing placed at two slots of one sort preserves the sector.** -/
theorem localize_fR_sortProjection {N : ℕ} (w : Fin N → σ) {i k : Fin N} (h : i ≠ k) (hw : w i = w k) :
    localizeMatrix (slotPairPorts i k h) F.fR * F.sortProjection w =
      F.sortProjection w * localizeMatrix (slotPairPorts i k h) F.fR := by
  ext u v
  simp only [CodeFamily.sortProjection, Matrix.mul_diagonal, Matrix.diagonal_mul, localizeMatrix_apply]
  by_cases hoff : EqualOffPorts (slotPairPorts i k h) u v
  · rw [ite_eq_left hoff]
    by_cases hR : F.fR (u ∘ slotPairPorts i k h) (v ∘ slotPairPorts i k h) = 0
    · rw [hR, zero_mul, mul_zero]
    · obtain ⟨h0, h1⟩ := F.fR_ne_zero hR
      simp only [Function.comp_apply, slotPairPorts_zero, slotPairPorts_one] at h0 h1
      have off : ∀ p, p ≠ i → p ≠ k → u p = v p := fun p hpi hpk =>
        hoff p (fun hp => ((mem_range_slotPairPorts i k h p).1 hp).elim hpi hpk)
      have hiff : (∀ p, (v p).1 = w p) ↔ (∀ p, (u p).1 = w p) := by
        constructor
        · intro hv p
          by_cases hpi : p = i
          · subst hpi; rw [← h1, hv k, hw]
          · by_cases hpk : p = k
            · subst hpk; rw [← h0, hv i, hw]
            · rw [off p hpi hpk]; exact hv p
        · intro hu p
          by_cases hpi : p = i
          · subst hpi; rw [h0, hu k, hw]
          · by_cases hpk : p = k
            · subst hpk; rw [h1, hu i, hw]
            · rw [← off p hpi hpk]; exact hu p
      rw [if_congr hiff rfl rfl, mul_comm]
  · rw [ite_eq_right hoff, zero_mul, mul_zero]

/-- **The literal permutation of the wires by an involution conjugates a placed matrix to the permuted ports.** -/
theorem wireLitPerm_conj_localize {N : ℕ} (π : Perm (Fin N)) (hπ : ∀ p, π (π p) = p) (e : Fin 2 ↪ Fin N)
    (M : Matrix (Fin 2 → F.Pt) (Fin 2 → F.Pt) ℂ) :
    wireLitPerm F π * localizeMatrix e M * wireLitPerm F π = localizeMatrix (e.trans π.toEmbedding) M := by
  have hcomp : ∀ u : Fin N → F.Pt, (u ∘ π) ∘ π = u := fun u => funext fun i => by simp [hπ i]
  ext u u'
  rw [Matrix.mul_apply, Finset.sum_eq_single (u' ∘ π)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (u ∘ π)]
    · simp only [wireLitPerm, Matrix.of_apply, hcomp, ite_true, one_mul, mul_one, localizeMatrix_apply]
      have hiff : EqualOffPorts e (u ∘ π) (u' ∘ π) ↔ EqualOffPorts (e.trans π.toEmbedding) u u' := by
        constructor
        · intro H j hj
          have hj' : π j ∉ Set.range e := fun ⟨t, ht⟩ => hj ⟨t, by
            change π (e t) = j
            rw [ht, hπ]⟩
          have := H (π j) hj'
          simpa only [Function.comp_apply, hπ] using this
        · intro H j hj
          have hj' : π j ∉ Set.range (e.trans π.toEmbedding) := fun ⟨t, ht⟩ => hj ⟨t, by
            change π (e t) = π j at ht
            exact π.injective ht⟩
          exact H (π j) hj'
      by_cases H : EqualOffPorts (e.trans π.toEmbedding) u u'
      · rw [ite_eq_left (hiff.2 H), ite_eq_left H]
        rfl
      · rw [ite_eq_right (fun h => H (hiff.1 h)), ite_eq_right H]
    · intro v _ hv
      have : ¬ u = v ∘ π := fun e => hv (by rw [e, hcomp])
      simp [wireLitPerm, this]
    · simp
  · intro v _ hv
    simp [wireLitPerm, hv]
  · simp

/-- The entries of a matrix of the fused frame read on the sector. -/
theorem sectorMat_conj_apply {N : ℕ} (w : Fin N → σ) (M : Matrix (Fin N → F.Pt) (Fin N → F.Pt) ℂ)
    (x' x : F.Tup w) :
    ((F.sectorMat w)ᴴ * M * F.sectorMat w) x' x = M (F.sectorEmb w x') (F.sectorEmb w x) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (F.sectorEmb w x)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (F.sectorEmb w x')]
    · simp [CodeFamily.sectorMat]
    · intro v _ hv
      simp [CodeFamily.sectorMat, hv]
    · simp
  · intro v _ hv
    simp [CodeFamily.sectorMat, hv]
  · simp

variable (hlit : ∀ s t, s ≠ t → ∀ a b : F.X s, passageBlock (F.cross s t) a b = if a = b then 1 else 0)
include hlit

/-- **The exchange of two slots of one sort whose slots between them have other sorts is the self-crossing placed at
the two slots**, on the sector. -/
theorem fρ_swap_sortProjection_local {m : ℕ} :
    ∀ (d : ℕ) (w : Fin (m + 2) → σ) (i k : Fin (m + 2)) (hk : (k : ℕ) = i + d + 1), w i = w k →
      (∀ p : Fin (m + 2), (i : ℕ) < p → (p : ℕ) < k → w p ≠ w i) →
      F.fρ m (swap i k) * F.sortProjection w =
        localizeMatrix (slotPairPorts i k (Fin.ne_of_val_ne (by omega))) F.fR * F.sortProjection w
  | 0, w, i, k, hk, _, _ => by
      have hK : (i : ℕ) < m + 1 := by omega
      have hc : (Fin.castSucc (⟨i, hK⟩ : Fin (m + 1)) : Fin (m + 2)) = i := Fin.ext rfl
      have hs : (Fin.succ (⟨i, hK⟩ : Fin (m + 1)) : Fin (m + 2)) = k := Fin.ext (by simp only [Fin.val_succ]; omega)
      have hsw : swap i k = adjacentSwap (⟨i, hK⟩ : Fin (m + 1)) := by rw [adjacentSwap, hc, hs]
      have hports : adjacentWirePorts (⟨i, hK⟩ : Fin (m + 1)) = slotPairPorts i k (Fin.ne_of_val_ne (by omega)) := by
        refine Function.Embedding.ext fun p => Fin.ext ?_
        fin_cases p
        · rfl
        · show (i : ℕ) + 1 = (k : ℕ)
          omega
      change physicalExchangeRepresentation F.fR F.fR_square F.fR_braid (swap i k) * _ = _
      rw [hsw, physicalExchangeRepresentation_swap, placedExchange, hports]
  | d + 1, w, i, k, hk, hw, hb => by
      have hK : i.val + d + 1 < m + 1 := by omega
      set K : Fin (m + 1) := ⟨i.val + d + 1, hK⟩ with hKdef
      set k' : Fin (m + 2) := ⟨i.val + d + 1, by omega⟩ with hk'def
      have hc : (Fin.castSucc K : Fin (m + 2)) = k' := Fin.ext rfl
      have hs : (Fin.succ K : Fin (m + 2)) = k := Fin.ext (by simp only [hKdef, Fin.val_succ]; omega)
      set a := adjacentSwap K with hadef
      have ha_i : a i = i := by
        rw [hadef, adjacentSwap, hc, hs]
        exact swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by show (i : ℕ) ≠ i + d + 1; omega))
          (Fin.ne_of_val_ne (by omega))
      have ha_k' : a k' = k := by rw [hadef, adjacentSwap, hc, hs, swap_apply_left]
      have ha_k : a k = k' := by rw [hadef, adjacentSwap, hc, hs, swap_apply_right]
      have ha_inv : a⁻¹ = a := swap_inv _ _
      have hinv : ∀ p, a (a p) = p := fun p => swap_apply_self _ _ _
      have hsw : swap i k = a * swap i k' * a := by
        have := swap_apply_apply a i k'
        rw [ha_i, ha_k', ha_inv] at this
        exact this
      have hwk' : w k' ≠ w i := hb k' (by simp [hk'def]) (by simp [hk'def]; omega)
      have hw1 : w (Fin.castSucc K) ≠ w (Fin.succ K) := by rw [hc, hs, ← hw]; exact hwk'
      have hP1 := fρ_adjacentSwap_sortProjection hlit K w hw1
      have hL := wireLitPerm_sortProjection (F := F) a w
      have hwa_i : (w ∘ a) i = w i := by simp only [Function.comp_apply, ha_i]
      have ih := fρ_swap_sortProjection_local d (w ∘ a) i k' rfl
        (by rw [hwa_i]; simp only [Function.comp_apply, ha_k']; exact hw)
        (fun p hp1 hp2 => by
          have hpk' : p ≠ k' := Fin.ne_of_val_ne (by simp [hk'def] at hp2 ⊢; omega)
          have hpk : p ≠ k := Fin.ne_of_val_ne (by simp [hk'def] at hp2; omega)
          have hap : a p = p := by
            rw [hadef, adjacentSwap, hc, hs]
            exact swap_apply_of_ne_of_ne hpk' hpk
          rw [hwa_i]
          simp only [Function.comp_apply, hap]
          exact hb p hp1 (by simp [hk'def] at hp2; omega))
      have hik' : i ≠ k' := Fin.ne_of_val_ne (by show (i : ℕ) ≠ i + d + 1; omega)
      have hC := localize_fR_sortProjection (F := F) (w ∘ a) hik'
        (by rw [hwa_i]; simp only [Function.comp_apply, ha_k']; exact hw)
      have hw2 : (w ∘ a) (Fin.castSucc K) ≠ (w ∘ a) (Fin.succ K) := by
        simp only [Function.comp_apply, hc, hs, ha_k', ha_k]
        exact Ne.symm (by rw [← hw]; exact hwk')
      have hP2 := fρ_adjacentSwap_sortProjection hlit K (w ∘ a) hw2
      have hports : (slotPairPorts i k' hik').trans a.toEmbedding =
          slotPairPorts i k (Fin.ne_of_val_ne (by omega)) := by
        ext p
        fin_cases p
        · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
          exact congrArg Fin.val ha_i
        · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
          exact congrArg Fin.val ha_k'
      have hconj := wireLitPerm_conj_localize (F := F) a hinv (slotPairPorts i k' hik') F.fR
      rw [hports] at hconj
      rw [hsw, map_mul, map_mul]
      calc F.fρ m a * F.fρ m (swap i k') * F.fρ m a * F.sortProjection w
          = F.fρ m a * (F.fρ m (swap i k') * F.sortProjection (w ∘ a)) * wireLitPerm F a := by
            rw [Matrix.mul_assoc _ (F.fρ m a), hP1, hL]
            simp only [Matrix.mul_assoc]
        _ = (F.fρ m a * F.sortProjection (w ∘ a)) * localizeMatrix (slotPairPorts i k' hik') F.fR *
              wireLitPerm F a := by
            rw [ih, hC]
            simp only [Matrix.mul_assoc]
        _ = wireLitPerm F a * localizeMatrix (slotPairPorts i k' hik') F.fR *
              (F.sortProjection (w ∘ a) * wireLitPerm F a) := by
            rw [hP2, Matrix.mul_assoc (wireLitPerm F a), ← hC]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [← hL, ← Matrix.mul_assoc, hconj]

/-- **The entries of the exchange of two slots of one sort whose slots between them have other sorts**: the identity
off the two slots and the self-crossing of their code on them. -/
theorem swapExchange_apply_local {m : ℕ} (w : Fin (m + 2) → σ) {i k : Fin (m + 2)} (hik : i < k) (hw : w i = w k)
    (hb : ∀ p : Fin (m + 2), i < p → p < k → w p ≠ w i) (x' x : F.Tup w) :
    F.swapExchange w i k x' x = if ∀ p, p ≠ i → p ≠ k → x' p = x p then
      F.fusedCross (⟨w i, x' i⟩, ⟨w k, x' k⟩) (⟨w i, x i⟩, ⟨w k, x k⟩) else 0 := by
  have hΛJ : F.sortProjection w * F.sectorMat w = F.sectorMat w := by
    rw [← F.sectorMat_range w, Matrix.mul_assoc, F.sectorMat_iso w, Matrix.mul_one]
  have hd : (k : ℕ) = i + ((k : ℕ) - i - 1) + 1 := by have := Fin.lt_def.1 hik; omega
  have hL := fρ_swap_sortProjection_local hlit ((k : ℕ) - i - 1) w i k hd hw (fun p h1 h2 => hb p h1 h2)
  have e : F.swapExchange w i k =
      (F.sectorMat w)ᴴ * localizeMatrix (slotPairPorts i k (ne_of_lt hik)) F.fR * F.sectorMat w := by
    unfold CodeFamily.swapExchange
    calc (F.sectorMat w)ᴴ * F.fρ m (swap i k) * F.sectorMat w
        = (F.sectorMat w)ᴴ * F.fρ m (swap i k) * (F.sortProjection w * F.sectorMat w) := by rw [hΛJ]
      _ = (F.sectorMat w)ᴴ * (F.fρ m (swap i k) * F.sortProjection w) * F.sectorMat w := by
          simp only [Matrix.mul_assoc]
      _ = (F.sectorMat w)ᴴ * (localizeMatrix (slotPairPorts i k (ne_of_lt hik)) F.fR * F.sortProjection w) *
            F.sectorMat w := by rw [hL]
      _ = (F.sectorMat w)ᴴ * localizeMatrix (slotPairPorts i k (ne_of_lt hik)) F.fR *
            (F.sortProjection w * F.sectorMat w) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hΛJ]
  have hiff : EqualOffPorts (slotPairPorts i k (ne_of_lt hik)) (F.sectorEmb w x') (F.sectorEmb w x) ↔
      ∀ p, p ≠ i → p ≠ k → x' p = x p := by
    constructor
    · intro H p hpi hpk
      exact (Fine.sectorEmb_eq_iff F w x' x p).1
        (H p (fun hp => ((mem_range_slotPairPorts i k _ p).1 hp).elim hpi hpk))
    · intro H p hp
      have hpi : p ≠ i := fun e => hp ((mem_range_slotPairPorts i k _ p).2 (Or.inl e))
      have hpk : p ≠ k := fun e => hp ((mem_range_slotPairPorts i k _ p).2 (Or.inr e))
      exact (Fine.sectorEmb_eq_iff F w x' x p).2 (H p hpi hpk)
  rw [e, sectorMat_conj_apply, localizeMatrix_apply]
  by_cases H : ∀ p, p ≠ i → p ≠ k → x' p = x p
  · rw [ite_eq_left (hiff.2 H), ite_eq_left H, F.fR_apply]
    rfl
  · rw [ite_eq_right (fun h => H (hiff.1 h)), ite_eq_right H]

end Local

end SymPlGH.Evaluation.Odd.Fine
