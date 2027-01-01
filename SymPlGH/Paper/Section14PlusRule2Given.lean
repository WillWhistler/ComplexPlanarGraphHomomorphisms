module

public import SymPlGH.Paper.Section14PlusDiscFold

/-!
# Rule 2 as a member of the fold, from (14.wrap) at every tuple (proof of Lemma 14.36)

When a string wraps a disc `Δ'`, the rule is applied once for each letter and, by injectivity,
`val_Δ(z, ω) ≠ 0 ⟺ val_Δ'(z, λ_z(ω)) ≠ 0` (14.wrap), where `λ_z` is the matching of the string at `z`. The map `Ω`
of the string depends on the names of all its letters, but only its injectivity is used (Lemma 14.51). So the set
`R_{Δ,ω}` is the union, over the values `a` of `a_o` and the visible classes `𝓗`, of the intersections of
`{a_o = a}`, of `R_{Δ', rep 𝓗}` and of the set where `λ_z(ω)` lies in `𝓗` (Section 14.10, proof of Lemma 14.36,
Rule 2):

* `wrap_ne_zero_iff_of_injOn`: (14.wrap) from a map `Ω_z` injective on the values, at every tuple;
* `rule2_support_of_wrap`, `rule2Pieces_union_of_wrap`: **the set of a disc of Rule 2 is the union of its pieces**,
  from (14.wrap) at every tuple of the domain.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

section Wrap

variable {K : Type} [Field K] {Z Ω Bij Cls : Type} {V : Ω → Type} [∀ ω, AddCommGroup (V ω)] [∀ ω, Module K (V ω)]
  {N : Type} [AddCommGroup N] [Module K N]

/-- **(14.wrap) from an injective map at every tuple**: when the value of the wrap at `z` is `Ω_z` of the value of the
wrapped disc at `λ_z(ω)`, with `Ω_z` injective on a subspace containing that value, the value of the wrap does not
vanish exactly when that of the wrapped disc does not. -/
theorem wrap_ne_zero_iff_of_injOn (Om : Z → ∀ ω, V ω →ₗ[K] N) (U : Z → ∀ ω, Submodule K (V ω))
    (lam : Z → Ω → Ω) (val : Z → ∀ ω, V ω) (z : Z) (ω : Ω) (hinj : Set.InjOn (Om z (lam z ω)) (U z (lam z ω)))
    (hmem : val z (lam z ω) ∈ U z (lam z ω)) :
    Om z (lam z ω) (val z (lam z ω)) ≠ 0 ↔ val z (lam z ω) ≠ 0 := by
  constructor
  · intro h h0
    exact h (by rw [h0, map_zero])
  · intro h h0
    exact h (hinj hmem (Submodule.zero_mem _) (h0.trans (map_zero _).symm))

/-- **The support of a disc of Rule 2 from (14.wrap)** (Lemma 14.51, in the proof of Lemma 14.36): when the value of
`Δ` at `z` does not vanish exactly when the value of `Δ'` at `λ_z(ω)` does not, and the vanishing of `Δ'` depends on
the visible class of the station only, the value of `Δ` does not vanish exactly when, for the value `a` of `a_o` at
`z` and some class `𝓗`, the value of `Δ'` at the representative of `𝓗` does not vanish and `λ_z(ω)` lies in `𝓗`. -/
theorem rule2_support_of_wrap {W : Type} [Zero W] (valD : Z → W) (ao : Z → Bij) (lam : Z → Ω → Ω)
    (val : Z → ∀ ω, V ω) (cls : Ω → Cls) (rep : Cls → Ω) (hrep : ∀ H, cls (rep H) = H)
    (hvis : ∀ z ω₁ ω₂, cls ω₁ = cls ω₂ → (val z ω₁ ≠ 0 ↔ val z ω₂ ≠ 0)) (ω : Ω) (z : Z)
    (hw : valD z ≠ 0 ↔ val z (lam z ω) ≠ 0) :
    valD z ≠ 0 ↔ ∃ (a : Bij) (H : Cls), ao z = a ∧ val z (rep H) ≠ 0 ∧ cls (lam z ω) = H := by
  rw [hw]
  constructor
  · intro h
    exact ⟨ao z, cls (lam z ω), rfl, (hvis z _ _ (hrep _)).mpr h, rfl⟩
  · rintro ⟨a, H, -, hH, hcl⟩
    exact (hvis z _ _ (hcl.trans (hrep H).symm)).mpr hH

end Wrap

section Pieces

variable {n d : ℕ} {dom : (Fin n → Fin d) → Prop} {rel : ℕ → (Fin n → Fin d) → Prop}

/-- **The set `R` of a disc of Rule 2 is the union of its pieces, from (14.wrap)** (Lemma 14.51, in the proof of Lemma
14.36): when at every tuple of the domain the value of `Δ` does not vanish exactly when the value of `Δ'` at the image
`λ_z(ω)` of the station does not (the map `Ω_z` of the string at `z` being injective, whatever the names of its
letters), the vanishing of `Δ'` depending on the visible class of the station only, the member `aoIdx a` is
`{a_o = a}` on the domain, the member `rIdx 𝓗` is `R_{Δ',rep 𝓗}`, and at `a_o z = a` the member `sIdx a 𝓗` is the set
where `λ_z(ω)` lies in `𝓗`. -/
theorem rule2Pieces_union_of_wrap {K : Type} [Field K] {Ω Bij Cls : Type} [Fintype Bij] [Fintype Cls] {V : Ω → Type}
    [∀ ω, AddCommGroup (V ω)] [∀ ω, Module K (V ω)] {W : Type} [Zero W] (valD : (Fin n → Fin d) → W)
    (ao : (Fin n → Fin d) → Bij) (lam : (Fin n → Fin d) → Ω → Ω) (val : (Fin n → Fin d) → ∀ ω, V ω)
    (cls : Ω → Cls) (rep : Cls → Ω) (hrep : ∀ H, cls (rep H) = H)
    (hvis : ∀ z ω₁ ω₂, cls ω₁ = cls ω₂ → (val z ω₁ ≠ 0 ↔ val z ω₂ ≠ 0)) (ω : Ω)
    (hw : ∀ z, dom z → (valD z ≠ 0 ↔ val z (lam z ω) ≠ 0))
    (aoIdx : Bij → ℕ) (rIdx : Cls → ℕ) (sIdx : Bij → Cls → ℕ)
    (hao : ∀ a z, rel (aoIdx a) z ↔ dom z ∧ ao z = a) (hr : ∀ H z, rel (rIdx H) z ↔ dom z ∧ val z (rep H) ≠ 0)
    (hs : ∀ a H z, ao z = a → (rel (sIdx a H) z ↔ dom z ∧ cls (lam z ω) = H))
    {iR : ℕ} (hR : ∀ z, rel iR z ↔ dom z ∧ valD z ≠ 0) (z : Fin n → Fin d) :
    rel iR z ↔ dom z ∧ ∃ pc ∈ rule2Pieces aoIdx rIdx sIdx, ∀ j ∈ pc.2, rel j z := by
  rw [hR, rule2Pieces, unionPieces_iff]
  constructor
  · rintro ⟨hz, hv⟩
    obtain ⟨a, H, ha, hH, hc⟩ :=
      (rule2_support_of_wrap valD ao lam val cls rep hrep hvis ω z (hw z hz)).mp hv
    refine ⟨hz, (a, H), trivial, fun j hj => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact (hao a z).mpr ⟨hz, ha⟩
    · exact (hr H z).mpr ⟨hz, hH⟩
    · exact (hs a H z ha).mpr ⟨hz, hc⟩
  · rintro ⟨hz, ⟨a, H⟩, -, h⟩
    have ha := ((hao a z).mp (h _ (by simp))).2
    refine ⟨hz, (rule2_support_of_wrap valD ao lam val cls rep hrep hvis ω z (hw z hz)).mpr
      ⟨a, H, ha, ((hr H z).mp (h _ (by simp))).2, ((hs a H z ha).mp (h _ (by simp))).2⟩⟩

end Pieces

end SymPlGH.Paper.Section14Record
