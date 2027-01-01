module

public import SymPlGH.Paper.Witnesses.Defs
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Direct pairings along polynomial-time bijections

A direct pairing of one signed witness family gives one of any family in
polynomial-time bijection with it, sign by sign: conjugate the partner map and
compose the rank maps with the bijection.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

variable {X W W' : Type} [DecidableEq W] [DecidableEq W'] {eX : BitEncoding X}
  {eW : BitEncoding W} {eW' : BitEncoding W'} {pos neg : X → Finset W} {pos' neg' : X → Finset W'}

/-- Two signed families in sign-preserving bijection, `φ` and `ψ` inverse on the witnesses. -/
structure SignedBijection (pos neg : X → Finset W) (pos' neg' : X → Finset W')
    (φ : X × W → W') (ψ : X × W' → W) : Prop where
  map_pos : ∀ x w, w ∈ pos x → φ (x, w) ∈ pos' x
  map_neg : ∀ x w, w ∈ neg x → φ (x, w) ∈ neg' x
  back_pos : ∀ x w, w ∈ pos' x → ψ (x, w) ∈ pos x
  back_neg : ∀ x w, w ∈ neg' x → ψ (x, w) ∈ neg x
  back_map : ∀ x w, w ∈ pos x ∪ neg x → ψ (x, φ (x, w)) = w
  map_back : ∀ x w, w ∈ pos' x ∪ neg' x → φ (x, ψ (x, w)) = w

theorem SignedBijection.card_eq {φ : X × W → W'} {ψ : X × W' → W}
    (h : SignedBijection pos neg pos' neg' φ ψ) (x : X) (sgn : Bool) :
    (if sgn then pos' x else neg' x).card = (if sgn then pos x else neg x).card := by
  symm
  refine Finset.card_bij (fun w _ => φ (x, w)) ?_ ?_ ?_
  · intro w hw; cases sgn
    · exact h.map_neg x w hw
    · exact h.map_pos x w hw
  · intro a ha b hb hab
    have ha' : a ∈ pos x ∪ neg x := by cases sgn <;> simp_all
    have hb' : b ∈ pos x ∪ neg x := by cases sgn <;> simp_all
    rw [← h.back_map x a ha', ← h.back_map x b hb']
    exact congrArg (fun w => ψ (x, w)) hab
  · intro w hw
    have hw' : w ∈ pos' x ∪ neg' x := by cases sgn <;> simp_all
    refine ⟨ψ (x, w), ?_, h.map_back x w hw'⟩
    cases sgn
    · exact h.back_neg x w hw
    · exact h.back_pos x w hw

theorem SignedBijection.imbalance_eq {φ : X × W → W'} {ψ : X × W' → W}
    (h : SignedBijection pos neg pos' neg' φ ψ) (x : X) :
    imbalance (pos' x) (neg' x) = imbalance (pos x) (neg x) := by
  unfold imbalance
  have h1 := h.card_eq x true
  have h0 := h.card_eq x false
  simp only [ite_true, Bool.false_eq_true, ite_false] at h1 h0
  rw [h1, h0]

theorem SignedBijection.mem_union_back {φ : X × W → W'} {ψ : X × W' → W}
    (h : SignedBijection pos neg pos' neg' φ ψ) {x : X} {w : W'} (hw : w ∈ pos' x ∪ neg' x) :
    ψ (x, w) ∈ pos x ∪ neg x := by
  rcases Finset.mem_union.mp hw with hw | hw
  · exact Finset.mem_union_left _ (h.back_pos x w hw)
  · exact Finset.mem_union_right _ (h.back_neg x w hw)

theorem SignedBijection.mem_union_map {φ : X × W → W'} {ψ : X × W' → W}
    (h : SignedBijection pos neg pos' neg' φ ψ) {x : X} {w : W} (hw : w ∈ pos x ∪ neg x) :
    φ (x, w) ∈ pos' x ∪ neg' x := by
  rcases Finset.mem_union.mp hw with hw | hw
  · exact Finset.mem_union_left _ (h.map_pos x w hw)
  · exact Finset.mem_union_right _ (h.map_neg x w hw)

/-- **Transport of a direct pairing** along a polynomial-time signed bijection. -/
noncomputable def DirectPairing.transport (D : DirectPairing eX eW pos neg)
    (φ : X × W → W') (ψ : X × W' → W)
    (hφ : PolytimeComputable (prodBitEncoding eX eW) eW' φ)
    (hψ : PolytimeComputable (prodBitEncoding eX eW') eW ψ)
    (h : SignedBijection pos neg pos' neg' φ ψ) :
    DirectPairing eX eW' pos' neg' := by
  let Φ := Program.ofPolytime _ _ φ hφ
  let Ψ := Program.ofPolytime _ _ ψ hψ
  let Pa := Program.ofPolytime _ _ D.partner D.partner_polytime
  let Ra := Program.ofPolytime _ _ D.rank D.rank_polytime
  let Ua := Program.ofPolytime _ _ D.unrank D.unrank_polytime
  let x' := projectFirst eX eW'
  let back := x'.fanout Ψ
  let partnerP := Φ.comp (x'.fanout (Pa.comp back))
  let rankP := Ra.comp back
  let unrankP := Φ.comp ((projectFirst eX natBitEncoding).fanout Ua)
  have hpr : ∀ x w, partnerP.run (x, w) = φ (x, D.partner (x, ψ (x, w))) := fun _ _ => rfl
  have hrk : ∀ x w, rankP.run (x, w) = D.rank (x, ψ (x, w)) := fun _ _ => rfl
  have hur : ∀ x r, unrankP.run (x, r) = φ (x, D.unrank (x, r)) := fun _ _ => rfl
  have himb := h.imbalance_eq
  have hfix : ∀ x w, w ∈ pos' x ∪ neg' x →
      (partnerP.run (x, w) = w ↔ D.partner (x, ψ (x, w)) = ψ (x, w)) := by
    intro x w hw
    rw [hpr]
    have hb := h.mem_union_back hw
    constructor
    · intro e
      have := congrArg (fun v => ψ (x, v)) e
      rwa [h.back_map x _ (D.partner_mem x _ hb)] at this
    · intro e
      rw [e, h.map_back x w hw]
  exact {
    partner := partnerP.run
    rank := rankP.run
    unrank := unrankP.run
    partner_polytime := partnerP.polytime
    rank_polytime := rankP.polytime
    unrank_polytime := unrankP.polytime
    partner_mem := fun x w hw => by
      rw [hpr]; exact h.mem_union_map (D.partner_mem x _ (h.mem_union_back hw))
    partner_partner := fun x w hw => by
      have hb := h.mem_union_back hw
      have hm := D.partner_mem x _ hb
      rw [hpr, hpr, h.back_map x _ hm, D.partner_partner x _ hb, h.map_back x w hw]
    partner_pos := fun x w hw hne => by
      have hw' := Finset.mem_union_left (neg' x) hw
      have hne' : D.partner (x, ψ (x, w)) ≠ ψ (x, w) := fun e => hne ((hfix x w hw').2 e)
      rw [hpr]; exact h.map_neg x _ (D.partner_pos x _ (h.back_pos x w hw) hne')
    partner_neg := fun x w hw hne => by
      have hw' := Finset.mem_union_right (pos' x) hw
      have hne' : D.partner (x, ψ (x, w)) ≠ ψ (x, w) := fun e => hne ((hfix x w hw').2 e)
      rw [hpr]; exact h.map_pos x _ (D.partner_neg x _ (h.back_neg x w hw) hne')
    fixed_pos := fun x w hw hf => by
      rw [himb]
      exact D.fixed_pos x _ (h.back_pos x w hw) ((hfix x w (Finset.mem_union_left _ hw)).1 hf)
    fixed_neg := fun x w hw hf => by
      rw [himb]
      exact D.fixed_neg x _ (h.back_neg x w hw) ((hfix x w (Finset.mem_union_right _ hw)).1 hf)
    rank_lt := fun x w hw hf => by
      rw [hrk, himb]
      exact D.rank_lt x _ (h.mem_union_back hw) ((hfix x w hw).1 hf)
    unrank_rank := fun x w hw hf => by
      rw [hrk, hur, D.unrank_rank x _ (h.mem_union_back hw) ((hfix x w hw).1 hf), h.map_back x w hw]
    unrank_mem := fun x r hr => by
      rw [himb] at hr
      obtain ⟨h1, h2, h3⟩ := D.unrank_mem x r hr
      have hm := h.mem_union_map h1
      refine ⟨by rw [hur]; exact hm, ?_, ?_⟩
      · rw [hfix x _ (by rw [hur]; exact hm), hur, h.back_map x _ h1]; exact h2
      · rw [hrk, hur, h.back_map x _ h1]; exact h3 }

end SymPlGH.Paper.Witnesses
