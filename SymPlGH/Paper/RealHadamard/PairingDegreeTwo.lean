module

public import SymPlGH.Paper.RealHadamard.PairingCore

/-!
# Pairing the colourings of the twinned double: the degree-two step

At a degree-two elimination at `z` with neighbours `u`, `v`: for equal neighbour
indices the pairing of the merged graph is lifted, `v` following `u`; for unequal
ones the indices at `z` are paired by the sign of the two-edge product, which has
sum zero by orthogonality (Section 49).
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}

section Steps

variable {V E : Type} [DecidableEq V]

/-- The two-edge products at `z` for the colours of `z`, the other indices of `a` kept. -/
def pairValues (H : Matrix (Fin q) (Fin q) ℤ) (side : V → Bool) (z u v : V) (a : V → Fin q) :
    Fin q → ℤ :=
  fun c => pairFactor H side z u v (Function.update a z c)

/-- The pairing at a degree-two elimination at `z`, with neighbours `u` and `v`,
from a pairing `ι'` of the merged graph: for equal neighbour indices lift `ι'`, so
that `v` follows `u` and `z` keeps its index; for unequal ones pair the indices at
`z` by `colourPairing` of the two-edge products. -/
noncomputable def degreeTwoPairing (H : Matrix (Fin q) (Fin q) ℤ) (side : V → Bool)
    {z u v : V} (hu : u ≠ z) (huv : u ≠ v)
    (ι' : ({x : V // x ≠ z ∧ x ≠ v} → Fin q) → {x : V // x ≠ z ∧ x ≠ v} → Fin q)
    (a : V → Fin q) : V → Fin q :=
  if a u = a v then mergeLift hu huv (ι' fun x => a x.1) (a z)
  else Function.update a z (colourPairing (pairValues H side z u v a) (a z))

section Lemmas

variable (H) (side : V → Bool) {z u v : V} (hu : u ≠ z) (huv : u ≠ v)
  (ι' : ({x : V // x ≠ z ∧ x ≠ v} → Fin q) → {x : V // x ≠ z ∧ x ≠ v} → Fin q)

theorem degreeTwoPairing_of_eq (a : V → Fin q) (ha : a u = a v) :
    degreeTwoPairing H side hu huv ι' a = mergeLift hu huv (ι' fun x => a x.1) (a z) :=
  ite_eq_left ha

theorem degreeTwoPairing_of_ne (a : V → Fin q) (ha : a u ≠ a v) :
    degreeTwoPairing H side hu huv ι' a =
      Function.update a z (colourPairing (pairValues H side z u v a) (a z)) :=
  ite_eq_right ha

theorem pairValues_update (a : V → Fin q) (c : Fin q) :
    pairValues H side z u v (Function.update a z c) = pairValues H side z u v a := by
  funext d
  simp only [pairValues, Function.update_idem]

theorem pairValues_self (a : V → Fin q) :
    pairValues H side z u v a (a z) = pairFactor H side z u v a := by
  simp only [pairValues, Function.update_eq_self]

end Lemmas

variable [Fintype E] [DecidableEq E]

/-- The pairing at a degree-two elimination: for unequal neighbour indices pair the
indices at `z`; for equal ones lift the pairing of the merged graph, so that `v`
follows `u`. -/
theorem IsClusterPairing.degreeTwo (hH : IsRealHadamard H) {G : MultiGraph V E}
    {side : V → Bool} (hside : G.ProperSide side) {z u v : V} {e₁ e₂ : E}
    (h₁ : Joins G e₁ z u) (h₂ : Joins G e₂ z v)
    (hinc : ∀ e, (G.src e = z ∨ G.dst e = z) → e = e₁ ∨ e = e₂)
    (hu : u ≠ z) (hv : v ≠ z) (huv : u ≠ v)
    {ι' : ({x : V // x ≠ z ∧ x ≠ v} → Fin q) → _} {n : ℕ}
    (h : IsClusterPairing (mergeAt G hinc hu huv) H (fun x => side x.1) ι' n) {m : ℕ}
    (hm : m = n * q) :
    IsClusterPairing G H side (degreeTwoPairing H side hu huv ι') m := by
  subst hm
  have hA := degreeTwoPairing_of_eq H side hu huv ι'
  have hB := degreeTwoPairing_of_ne H side hu huv ι'
  generalize degreeTwoPairing H side hu huv ι' = ι at hA hB ⊢
  have hW : ∀ a, sidedWeight G H side a =
      pairFactor H side z u v a * restWeight G H side e₁ e₂ a :=
    sidedWeight_eq_pair_mul_rest hside h₁ h₂ hu hv huv
  have hWA : ∀ a, a u = a v → sidedWeight G H side a =
      sidedWeight (mergeAt G hinc hu huv) H (fun x => side x.1) (fun x => a x.1) := by
    intro a ha
    rw [hW, pairFactor_eq_one hH a ha, one_mul, restWeight_merge hside h₁ h₂ hinc hu huv a ha]
  have hgpm : ∀ a c, pairValues H side z u v a c = 1 ∨ pairValues H side z u v a c = -1 :=
    fun a c => pairFactor_pm hH _
  -- equal neighbour indices
  have hAuv : ∀ a, a u = a v → ι a u = ι a v := fun a ha => by
    rw [hA a ha, mergeLift_u, mergeLift_v hu hv]
  have hAres : ∀ a, a u = a v → (fun x : {x : V // x ≠ z ∧ x ≠ v} => ι a x.1) =
      ι' fun x => a x.1 := fun a ha => by
    rw [hA a ha]
    exact mergeLift_restrict hu huv _ _
  have hAz : ∀ a, a u = a v → ι a z = a z := fun a ha => by
    rw [hA a ha, mergeLift_z]
  -- unequal neighbour indices
  have hBu : ∀ a, a u ≠ a v → ι a u = a u := fun a ha => by
    rw [hB a ha, Function.update_of_ne hu]
  have hBv : ∀ a, a u ≠ a v → ι a v = a v := fun a ha => by
    rw [hB a ha, Function.update_of_ne hv]
  have hBg : ∀ a, a u ≠ a v → pairValues H side z u v (ι a) = pairValues H side z u v a :=
    fun a ha => by rw [hB a ha, pairValues_update]
  have hsum : ∀ a, a u ≠ a v → ∑ c, pairValues H side z u v a c = 0 := fun a ha =>
    sum_pairFactor_update hH hu hv a ha
  have hBneg : ∀ a, a u ≠ a v → pairValues H side z u v a
      (colourPairing (pairValues H side z u v a) (a z)) = - pairValues H side z u v a (a z) :=
    fun a ha => colourPairing_neg_value _ (hgpm a) (hsum a ha) (a z)
  have hBne : ∀ a, a u ≠ a v → ι a ≠ a := by
    intro a ha he
    have h1 : ι a z = colourPairing (pairValues H side z u v a) (a z) := by
      rw [hB a ha, Function.update_self]
    have h2 := hBneg a ha
    rw [← h1, he] at h2
    rcases hgpm a (a z) with h3 | h3 <;> rw [h3] at h2 <;> norm_num at h2
  have hfixA : ∀ a, ι a = a → a u = a v := fun a ha => by
    by_contra hne
    exact hBne a hne ha
  have hfix : ∀ a, ι a = a ↔ a u = a v ∧ (ι' fun x => a x.1) = fun x => a x.1 := by
    intro a
    constructor
    · intro ha
      have hauv := hfixA a ha
      refine ⟨hauv, ?_⟩
      rw [← hAres a hauv, ha]
    · rintro ⟨hauv, hb⟩
      rw [hA a hauv, hb, mergeLift_of_eq hu huv a hauv]
  refine ⟨fun a => ?_, fun a ha => ?_, fun a ha => ?_, fun a x y hx hy => ?_, ?_⟩
  · by_cases ha : a u = a v
    · rw [hA _ (hAuv a ha), hAres a ha, hAz a ha, h.involutive, mergeLift_of_eq hu huv a ha]
    · have hb : ι a u ≠ ι a v := by rw [hBu a ha, hBv a ha]; exact ha
      rw [hB _ hb, hBg a ha, hB a ha, Function.update_self,
        colourPairing_involutive _ (hgpm a) (hsum a ha) (a z), Function.update_idem,
        Function.update_eq_self]
  · by_cases hauv : a u = a v
    · rw [hWA _ (hAuv a hauv), hWA a hauv, hAres a hauv]
      refine h.neg _ fun hb => ha ?_
      exact (hfix a).mpr ⟨hauv, hb⟩
    · have h1 : pairFactor H side z u v (ι a) =
          pairValues H side z u v a (colourPairing (pairValues H side z u v a) (a z)) := by
        rw [← pairValues_self, hBg a hauv, hB a hauv, Function.update_self]
      rw [hW, hW a, h1, hBneg a hauv, pairValues_self, hB a hauv, restWeight_update hinc,
        neg_mul]
  · rw [hWA a (hfixA a ha)]
    exact h.fixed _ ((hfix a).mp ha).2
  · by_cases hauv : a u = a v
    · have hxz : x ≠ z := fun e => hx (e ▸ hAz a hauv)
      have hyz : y ≠ z := fun e => hy (e ▸ hAz a hauv)
      have hval : ∀ (w : V) (hw : w ≠ z),
          ι a w = ι' (fun x => a x.1) (mergeVertex hu huv w hw) ∧
            a w = a (mergeVertex hu huv w hw).1 := by
        intro w hw
        refine ⟨by rw [hA a hauv, mergeLift_ne hu huv _ _ hw], ?_⟩
        have := congrFun (mergeLift_of_eq hu huv a hauv) w
        rw [mergeLift_ne hu huv _ _ hw] at this
        exact this.symm
      rw [(hval x hxz).1, (hval x hxz).2] at hx ⊢
      rw [(hval y hyz).1, (hval y hyz).2] at hy ⊢
      exact h.cluster (fun x => a x.1) _ _ hx hy
    · have hxz : x = z := by
        by_contra hne
        exact hx (by rw [hB a hauv, Function.update_of_ne hne])
      have hyz : y = z := by
        by_contra hne
        exact hy (by rw [hB a hauv, Function.update_of_ne hne])
      subst hxz hyz
      exact ⟨rfl, rfl⟩
  · have hc := card_fixed_eq_mul (ι := ι) (ι' := ι')
      (fun a (x : {x : V // x ≠ z ∧ x ≠ v}) => a x.1) (fun a => a z)
      (mergeLift hu huv) (mergeLift_restrict hu huv) (mergeLift_z hu huv)
      (fun a ha => mergeLift_of_eq hu huv a (hfixA a ha)) (fun a ha => ((hfix a).mp ha).2)
      (fun b c hb => (hfix _).mpr ⟨by rw [mergeLift_u, mergeLift_v hu hv],
        by rw [mergeLift_restrict]; exact hb⟩)
    rw [hc, h.card_fixed, Nat.card_eq_fintype_card, Fintype.card_fin]

end Steps

end SymPlGH.Paper.RealHadamard
