module

public import SymPlGH.Paper.RealHadamard.ParityStatement
public import SymPlGH.Paper.RealHadamard.ParityFacePotential
public import SymPlGH.Paper.Example.Euler

/-!
# The planar parity lemma

The planar parity lemma of Lemma 15.2 (`PlanarParity`): in a plane
bipartite multigraph with labels in `𝔽₂²` whose neighbouring labels sum to zero
at every vertex of nonzero label, the number of edges between left vertices of a
nonzero label `α` and right vertices of a nonzero label `β` is even.

For `α = β = 11` this is the rotation-system argument of `ParityLocal`, on the
computed rotation system of the numbered graph, where every cycle has a face
potential (`ParityFacePotential`). The general case follows by relabelling each
shore with a linear automorphism of `𝔽₂²` taking `α`, respectively `β`, to `11`.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

section Relabel

/-- A linear automorphism of `𝔽₂²` taking a nonzero `α` to `11`. -/
def toEleven (α : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 →+ ZMod 2 × ZMod 2 :=
  if α = (1, 0) then AddMonoidHom.mk' (fun p => (p.1, p.1 + p.2)) (by decide)
  else if α = (0, 1) then AddMonoidHom.mk' (fun p => (p.1 + p.2, p.2)) (by decide)
  else AddMonoidHom.id _

theorem toEleven_self : ∀ α : ZMod 2 × ZMod 2, α ≠ 0 → toEleven α α = (1, 1) := by
  unfold toEleven; decide

theorem toEleven_injective : ∀ α p q : ZMod 2 × ZMod 2, toEleven α p = toEleven α q → p = q := by
  unfold toEleven; decide

end Relabel

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem other_side_of_src {G : MultiGraph V E} {side : V → Bool} (hside : G.ProperSide side)
    (e : E) : side (G.dst e) = !side (G.src e) := by
  have := hside e
  cases h1 : side (G.src e) <;> cases h2 : side (G.dst e) <;> simp_all

/-- The case `α = β = 11`. -/
theorem even_labelEdgeCount_eleven {G : MultiGraph V E} (hplane : G.IsPlane) {side : V → Bool}
    (hside : G.ProperSide side) {ℓ : V → ZMod 2 × ZMod 2}
    (hℓ : ∀ v, ℓ v ≠ 0 → neighbourSum G ℓ v = 0) :
    Even (labelEdgeCount G side ℓ (1, 1) (1, 1)) := by
  classical
  have hp := mixedCode_planarValid hplane
  set K := (mixedCode G).toMultiGraph hp.1 with hK
  let L : Fin (mixedCode G).vertices → ZMod 2 × ZMod 2 := fun w => ℓ ((vnum V).symm w)
  let sK : Fin (mixedCode G).vertices → Bool := fun w => side ((vnum V).symm w)
  have hsrc : ∀ e, K.src (enum G e) = vnum V (G.src e) := mixedGraph_src G hp.1
  have hdst : ∀ e, K.dst (enum G e) = vnum V (G.dst e) := mixedGraph_dst G hp.1
  have hsK : ∀ f, sK (K.src f) ≠ sK (K.dst f) := by
    intro f
    obtain ⟨e, rfl⟩ := (enum G).surjective f
    simp only [sK, hsrc, hdst, Equiv.symm_apply_apply]
    exact hside e
  have hnbr : ∀ v, nbrSum K L (vnum V v) = neighbourSum G ℓ v := by
    intro v
    unfold nbrSum neighbourSum
    congr 1
    · refine (Fintype.sum_equiv (enum G) _ _ fun e => ?_).symm
      simp only [hsrc, hdst, L, Equiv.symm_apply_apply]
      exact if_congr (vnum V).apply_eq_iff_eq.symm rfl rfl
    · refine (Fintype.sum_equiv (enum G) _ _ fun e => ?_).symm
      simp only [hsrc, hdst, L, Equiv.symm_apply_apply]
      exact if_congr (vnum V).apply_eq_iff_eq.symm rfl rfl
  have hL : ∀ w, L w ≠ 0 → nbrSum K L w = 0 := by
    intro w hw
    obtain ⟨v, rfl⟩ := (vnum V).surjective w
    rw [hnbr]
    exact hℓ v (by simpa [L] using hw)
  have hzero := sum_phi_eq_zero hsK
    (facePotentialOf hp _ (phi_boundary hsK hL c₁ c₁))
    (facePotentialOf hp _ (phi_boundary hsK hL c₁ c₂))
    (facePotentialOf hp _ (phi_boundary hsK hL c₂ c₁))
    (facePotentialOf hp _ (phi_boundary hsK hL c₂ c₂))
  -- the summand is the indicator of an edge between two vertices labelled `11`
  have hind : ∀ f, phi K sK L c₁ c₁ f * phi K sK L c₂ c₂ f =
      if L (lft K sK f) = (1, 1) ∧ L (rgt K sK f) = (1, 1) then 1 else 0 := by
    intro f
    simp only [phi, c₁, c₂, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd]
    generalize L (lft K sK f) = x
    generalize L (rgt K sK f) = y
    revert x y; decide
  rw [Finset.sum_congr rfl fun f _ => hind f, Finset.sum_boole] at hzero
  have hcount : (Finset.univ.filter fun f =>
      L (lft K sK f) = (1, 1) ∧ L (rgt K sK f) = (1, 1)).card = labelEdgeCount G side ℓ (1, 1)
          (1, 1) := by
    unfold labelEdgeCount
    refine (Finset.card_bij (fun e _ => enum G e) ?_ ?_ ?_).symm
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      simp only [lft, rgt, sK, hsrc, hdst, Equiv.symm_apply_apply, L]
      rcases he with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · simp [h1, h2, h3]
      · have : side (G.src e) = true := by rw [other_side_of_src hside] at h1; simpa using h1
        simp [this, h2, h3]
    · intro a _ b _ h
      exact (enum G).injective h
    · intro f hf
      obtain ⟨e, rfl⟩ := (enum G).surjective f
      refine ⟨e, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      simp only [lft, rgt, sK, hsrc, hdst, Equiv.symm_apply_apply, L] at hf
      unfold JoinsLabels
      cases hs : side (G.src e)
      · simp only [hs, ↓reduceIte, Equiv.symm_apply_apply] at hf
        exact Or.inl ⟨rfl, hf⟩
      · simp only [hs, Bool.true_eq_false, ↓reduceIte, Equiv.symm_apply_apply] at hf
        right
        refine ⟨?_, hf⟩
        rw [other_side_of_src hside, hs]; rfl
  rw [hcount] at hzero
  exact (ZMod.natCast_eq_zero_iff_even).mp hzero

/-- **The planar parity lemma** (Lemma 15.2). -/
theorem planarParity : PlanarParity := by
  intro V E _ _ _ G hplane side hside ℓ hℓ α β hα hβ
  classical
  let ℓ' : V → ZMod 2 × ZMod 2 := fun v =>
    if side v = false then toEleven α (ℓ v) else toEleven β (ℓ v)
  have hmap0 : ∀ γ p, toEleven γ p = 0 → p = 0 := fun γ p h =>
    toEleven_injective γ p 0 (h.trans (map_zero _).symm)
  have hℓ' : ∀ v, ℓ' v ≠ 0 → neighbourSum G ℓ' v = 0 := by
    intro v hv
    have hv0 : ℓ v ≠ 0 := by
      intro h; apply hv; simp only [ℓ', h, map_zero, ite_self]
    have hs := hℓ v hv0
    unfold neighbourSum at hs ⊢
    -- every neighbour of `v` lies on the other shore
    have key : ∀ γ : ZMod 2 × ZMod 2, (∀ w, side w ≠ side v → ℓ' w = toEleven γ (ℓ w)) →
        (∑ e, if G.src e = v then ℓ' (G.dst e) else 0) +
            (∑ e, if G.dst e = v then ℓ' (G.src e) else 0) =
          toEleven γ ((∑ e, if G.src e = v then ℓ (G.dst e) else 0) +
            ∑ e, if G.dst e = v then ℓ (G.src e) else 0) := by
      intro γ hγ
      rw [map_add, map_sum, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs with h
        · exact hγ _ (by rw [← h]; exact (hside e).symm)
        · exact (map_zero _).symm
      · refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs with h
        · exact hγ _ (by rw [← h]; exact hside e)
        · exact (map_zero _).symm
    cases hsv : side v
    · rw [key β fun w hw => by
        have : side w = true := by rw [hsv] at hw; simpa using hw
        simp [ℓ', this], hs, map_zero]
    · rw [key α fun w hw => by
        have : side w = false := by rw [hsv] at hw; simpa using hw
        simp [ℓ', this], hs, map_zero]
  have h := even_labelEdgeCount_eleven hplane hside hℓ'
  have hcount : labelEdgeCount G side ℓ' (1, 1) (1, 1) = labelEdgeCount G side ℓ α β := by
    unfold labelEdgeCount
    refine congrArg Finset.card (Finset.filter_congr fun e _ => ?_)
    unfold JoinsLabels
    have hl : ∀ w, side w = false → (ℓ' w = (1, 1) ↔ ℓ w = α) := by
      intro w hw
      simp only [ℓ', hw, ↓reduceIte]
      rw [← toEleven_self α hα]
      exact ⟨toEleven_injective α _ _, fun h => h ▸ rfl⟩
    have hr : ∀ w, side w = true → (ℓ' w = (1, 1) ↔ ℓ w = β) := by
      intro w hw
      simp only [ℓ', hw, Bool.true_eq_false, ↓reduceIte]
      rw [← toEleven_self β hβ]
      exact ⟨toEleven_injective β _ _, fun h => h ▸ rfl⟩
    have ho := other_side_of_src hside e
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inl ⟨h1, (hl _ h1).mp h2, (hr _ (by rw [ho, h1]; rfl)).mp h3⟩
      · have : side (G.src e) = true := by rw [ho] at h1; simpa using h1
        exact Or.inr ⟨h1, (hl _ h1).mp h2, (hr _ this).mp h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inl ⟨h1, (hl _ h1).mpr h2, (hr _ (by rw [ho, h1]; rfl)).mpr h3⟩
      · have : side (G.src e) = true := by rw [ho] at h1; simpa using h1
        exact Or.inr ⟨h1, (hl _ h1).mpr h2, (hr _ this).mpr h3⟩
  rw [← hcount]
  exact h

end SymPlGH.Paper.RealHadamard
