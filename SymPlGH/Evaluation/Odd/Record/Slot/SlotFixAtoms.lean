module

public import SymPlGH.Evaluation.Odd.Record.PhaseMemberAlgebra
public import SymPlGH.Evaluation.Odd.Record.CentralIdem

/-!
# The slot moves fixing an atom of an algebra of central elements

Lemma 15.17 (the available supports are central and closed under products; slot arrows act
by such bijections).

* `RecordDatum.slotFix`: the subgroup of the slot moves fixing an element.
* `RecordDatum.slotAction_atom_eq`: a slot move preserving an algebra of central elements closed under products and
  fixing a nonzero element `c₁` below an atom `c₀` of it fixes `c₀`: `c₀ · α_g c₀` is a self-adjoint idempotent of
  the algebra below `c₀` and above `c₁`, hence `c₀` (`RecordDatum.prod_slotAction_atom`), and likewise for `α_g⁻¹`.
* `RecordDatum.mem_inf_slotFix_of_fix`: so the moves fixing `c₁` lie in the moves of a group preserving the algebra
  that fix `c₀`, once they lie in the group.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped Matrix

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum

variable (laws) in
/-- **The slot moves fixing an element** form a subgroup of the slot permutations. -/
def slotFix (c : R.Reg → L.K) : Subgroup R.Perms where
  carrier := {g | R.slotAction g *ᵥ c = c}
  one_mem' := by
    show R.slotAction 1 *ᵥ c = c
    rw [laws.slotAction_one, Matrix.one_mulVec]
  mul_mem' := by
    intro g h hg hh
    have hg' : R.slotAction g *ᵥ c = c := hg
    have hh' : R.slotAction h *ᵥ c = c := hh
    show R.slotAction (g * h) *ᵥ c = c
    rw [laws.slotAction_mul, ← Matrix.mulVec_mulVec, hh', hg']
  inv_mem' := by
    intro g hg
    have hg' : R.slotAction g *ᵥ c = c := hg
    show R.slotAction g⁻¹ *ᵥ c = c
    calc R.slotAction g⁻¹ *ᵥ c = R.slotAction g⁻¹ *ᵥ (R.slotAction g *ᵥ c) := by rw [hg']
      _ = c := PhaseMember.slotAction_cancel_inv laws g c

/-- A move lies in the subgroup fixing `c` exactly when it fixes `c`. -/
theorem mem_slotFix {c : R.Reg → L.K} {g : R.Perms} : g ∈ R.slotFix laws c ↔ R.slotAction g *ᵥ c = c := Iff.rfl

/-- **A slot move fixing a nonzero element below an atom keeps the atom below its image** (Lemma 15.17): for an algebra
`C` of central elements closed under products, an atom `c₀` of `C`, a nonzero `c₁ ≤ c₀` and a slot move `α_g` fixing
`c₁` with `α_g c₀ ∈ C`, the product `c₀ · α_g c₀` is a self-adjoint idempotent of `C` below `c₀` and above `c₁`,
hence `c₀`. -/
theorem prod_slotAction_atom (laws : R.Laws) {C : (R.Reg → L.K) → Prop} (hCc : ∀ z, C z → R.IsCentral z)
    (hCmul : ∀ x y, C x → C y → C (R.prod x y)) {c₀ c₁ : R.Reg → L.K} (hc₀ : C c₀) (hc₀s : R.star c₀ = c₀)
    (hc₀i : R.prod c₀ c₀ = c₀)
    (hmin : ∀ z, C z → R.star z = z → R.prod z z = z → R.prod c₀ z = z → z = 0 ∨ z = c₀)
    (hc₁ : R.prod c₀ c₁ = c₁) (hc₁0 : c₁ ≠ 0) {g : R.Perms} (hCg : C (R.slotAction g *ᵥ c₀))
    (hfix : R.slotAction g *ᵥ c₁ = c₁) : R.prod c₀ (R.slotAction g *ᵥ c₀) = c₀ := by
  have haC : R.IsCentral (R.slotAction g *ᵥ c₀) := hCc _ hCg
  have has : R.star (R.slotAction g *ᵥ c₀) = R.slotAction g *ᵥ c₀ := by
    rw [← R.slotAction_star laws, hc₀s]
  have hai : R.prod (R.slotAction g *ᵥ c₀) (R.slotAction g *ᵥ c₀) = R.slotAction g *ᵥ c₀ := by
    rw [← R.slotAction_prod laws, hc₀i]
  have hac₁ : R.prod (R.slotAction g *ᵥ c₀) c₁ = c₁ := by
    have h : R.slotAction g *ᵥ R.prod c₀ c₁ = R.slotAction g *ᵥ c₁ := by rw [hc₁]
    rwa [R.slotAction_prod laws, hfix] at h
  rcases hmin _ (hCmul _ _ hc₀ hCg)
      (by rw [star_prod laws, has, hc₀s, prod_comm_of_central haC])
      (by rw [R.prod_assoc laws, ← R.prod_assoc laws (R.slotAction g *ᵥ c₀), prod_comm_of_central haC c₀,
        R.prod_assoc laws c₀ (R.slotAction g *ᵥ c₀) (R.slotAction g *ᵥ c₀), hai, ← R.prod_assoc laws, hc₀i])
      (by rw [← R.prod_assoc laws, hc₀i]) with h | h
  · exfalso
    apply hc₁0
    have h1 : R.prod (R.prod c₀ (R.slotAction g *ᵥ c₀)) c₁ = c₁ := by rw [R.prod_assoc laws, hac₁, hc₁]
    rw [h, R.prod_zero_left'] at h1
    exact h1.symm
  · exact h

/-- **A slot move fixing a nonzero element below an atom fixes the atom** (Lemma 15.17: the slot moves permute the
atoms of an algebra they preserve): for an algebra `C` of central elements closed under products and preserved by
`α_g` and `α_g⁻¹`, an atom `c₀` of `C` and a nonzero `c₁ ≤ c₀` fixed by `α_g`, `c₀ ≤ α_g c₀` and `c₀ ≤ α_g⁻¹ c₀`, so
`α_g c₀ = c₀`. -/
theorem slotAction_atom_eq (laws : R.Laws) {C : (R.Reg → L.K) → Prop} (hCc : ∀ z, C z → R.IsCentral z)
    (hCmul : ∀ x y, C x → C y → C (R.prod x y)) {c₀ c₁ : R.Reg → L.K} (hc₀ : C c₀) (hc₀s : R.star c₀ = c₀)
    (hc₀i : R.prod c₀ c₀ = c₀)
    (hmin : ∀ z, C z → R.star z = z → R.prod z z = z → R.prod c₀ z = z → z = 0 ∨ z = c₀)
    (hc₁ : R.prod c₀ c₁ = c₁) (hc₁0 : c₁ ≠ 0) {g : R.Perms} (hCg : ∀ z, C z → C (R.slotAction g *ᵥ z))
    (hCg' : ∀ z, C z → C (R.slotAction g⁻¹ *ᵥ z)) (hfix : R.slotAction g *ᵥ c₁ = c₁) :
    R.slotAction g *ᵥ c₀ = c₀ := by
  have h1 := prod_slotAction_atom laws hCc hCmul hc₀ hc₀s hc₀i hmin hc₁ hc₁0 (hCg c₀ hc₀) hfix
  have hfix' : R.slotAction g⁻¹ *ᵥ c₁ = c₁ := by
    calc R.slotAction g⁻¹ *ᵥ c₁ = R.slotAction g⁻¹ *ᵥ (R.slotAction g *ᵥ c₁) := by rw [hfix]
      _ = c₁ := PhaseMember.slotAction_cancel_inv laws g c₁
  have h2 := prod_slotAction_atom laws hCc hCmul hc₀ hc₀s hc₀i hmin hc₁ hc₁0 (hCg' c₀ hc₀) hfix'
  have h3 : R.prod (R.slotAction g *ᵥ c₀) c₀ = R.slotAction g *ᵥ c₀ := by
    have h : R.slotAction g *ᵥ R.prod c₀ (R.slotAction g⁻¹ *ᵥ c₀) = R.slotAction g *ᵥ c₀ := by rw [h2]
    rwa [R.slotAction_prod laws, PhaseMember.slotAction_inv_cancel laws g c₀] at h
  rw [← h3, ← prod_comm_of_central (hCc _ hc₀), h1]

/-- **The moves fixing a nonzero element below an atom are moves of the group fixing the atom** (Lemma 15.17): when
the moves fixing `c₁` lie in a group `G` of slot moves preserving an algebra `C` of central elements closed under
products, they lie in the subgroup of `G` fixing the atom `c₀` of `C` above `c₁` (`slotAction_atom_eq`). -/
theorem mem_inf_slotFix_of_fix (laws : R.Laws) {C : (R.Reg → L.K) → Prop} (hCc : ∀ z, C z → R.IsCentral z)
    (hCmul : ∀ x y, C x → C y → C (R.prod x y)) {G : Subgroup R.Perms}
    (hCG : ∀ g ∈ G, ∀ z, C z → C (R.slotAction g *ᵥ z)) {c₀ c₁ : R.Reg → L.K} (hc₀ : C c₀)
    (hc₀s : R.star c₀ = c₀) (hc₀i : R.prod c₀ c₀ = c₀)
    (hmin : ∀ z, C z → R.star z = z → R.prod z z = z → R.prod c₀ z = z → z = 0 ∨ z = c₀)
    (hc₁ : R.prod c₀ c₁ = c₁) (hc₁0 : c₁ ≠ 0) (hstab : ∀ g, R.slotAction g *ᵥ c₁ = c₁ → g ∈ G) :
    ∀ g, R.slotAction g *ᵥ c₁ = c₁ → g ∈ G ⊓ R.slotFix laws c₀ := fun g hg =>
  Subgroup.mem_inf.2 ⟨hstab g hg, mem_slotFix.2 (slotAction_atom_eq laws hCc hCmul hc₀ hc₀s hc₀i hmin hc₁ hc₁0
    (hCG g (hstab g hg)) (hCG g⁻¹ (G.inv_mem (hstab g hg))) hg)⟩

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
