module

public import SymPlGH.Hardness.Sorted.CyclesRealize
public import SymPlGH.Hardness.Sorted.CyclesFrameClass

/-!
# Tied-free members are realized over atoms, mirrors, `eq3` and zero

See Section 37. A tied-free member of a
generated class (`GenPal`: atoms, their conjugate mirrors and `eq3`, closed
under scalars, juxtaposition, contraction and rotation) is realized over every
palette holding, on the left, the atoms, mirrors, `eq3` and the zero binary of
its derivation and the identity binary on the right (`GenPal.realized_atoms`).
No tied edge enters, so base access without tied edges suffices for these
members.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.Statement
open scoped ComplexConjugate

variable {e d : ℕ} {F : Type} [Field F] {cube : Fin d ≃ Cube e} {emb : F →+* ℂ}

/-- An atom, the conjugate mirror of an atom, `eq3`, or the zero binary. -/
def AtomTensor (pal : ℕ → Set (Tensor e)) (n : ℕ) (f : Tensor e) : Prop :=
  f ∈ pal n ∨ (∃ f₀ ∈ pal n, f = fun l => conj (f₀ l.reverse)) ∨ (n = 3 ∧ f = eq3) ∨
    (n = 2 ∧ f = fun _ => 0)

/-- **Tied-free members are realized over atoms, mirrors, `eq3` and zero.** -/
theorem GenPal.realized_atoms {S : Subfield ℂ} {pal : ℕ → Set (Tensor e)}
    (hS : ∀ z ∈ S, z ∈ Set.range emb) {n : ℕ} {f : Tensor e} (h : GenPal S pal n f) :
    ∃ L : List ((_ : ℕ) × Tensor e), (∀ x ∈ L, AtomTensor pal x.1 x.2) ∧
      ∀ palette : Palette F d, IdentityRight palette →
        (∀ x ∈ L, LeftHas cube emb palette x.1 x.2) → Realized cube emb palette n f := by
  induction h with
  | @atom n f hf =>
    refine ⟨[⟨n, f⟩], fun x hx => ?_, fun P _ hL => .of_leftHas (hL ⟨n, f⟩ (by simp))⟩
    rw [List.mem_singleton.mp hx]
    exact Or.inl hf
  | @atomMirror n f hf =>
    refine ⟨[⟨n, mirrorT f⟩], ?_, fun P _ hL => .of_leftHas (hL ⟨n, mirrorT f⟩ (by simp))⟩
    simp only [List.mem_singleton, forall_eq]
    exact Or.inr (Or.inl ⟨f, hf, rfl⟩)
  | equality =>
    refine ⟨[⟨3, eq3⟩], ?_, fun P _ hL => .of_leftHas (hL ⟨3, eq3⟩ (by simp))⟩
    simp only [List.mem_singleton, forall_eq]
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  | congr _ hfg ih =>
    obtain ⟨L, hB, hR⟩ := ih
    exact ⟨L, hB, fun P I hL => (hR P I hL).congr hfg⟩
  | @smul n f c hcS _ ih =>
    obtain ⟨L, hB, hR⟩ := ih
    by_cases hc : c = 0
    · subst hc
      refine ⟨⟨2, fun _ => 0⟩ :: L, ?_, fun P I hL => ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact hB x hx
      · exact Realized.zero I (.of_leftHas (hL ⟨2, fun _ => 0⟩ (by simp)))
          (hR P I fun x hx => hL x (List.mem_cons_of_mem _ hx))
    · obtain ⟨c₀, rfl⟩ := hS c hcS
      have hc₀ : c₀ ≠ 0 := fun h => hc (by rw [h, map_zero])
      exact ⟨L, hB, fun P I hL => (hR P I hL).smul c₀ hc₀⟩
  | juxt _ _ ihf ihg =>
    obtain ⟨L₁, hB₁, hR₁⟩ := ihf
    obtain ⟨L₂, hB₂, hR₂⟩ := ihg
    refine ⟨L₁ ++ L₂, fun x hx => ?_, fun P I hL => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact hB₁ x hx
      · exact hB₂ x hx
    · exact (hR₁ P I fun x hx => hL x (List.mem_append_left _ hx)).juxt
        (hR₂ P I fun x hx => hL x (List.mem_append_right _ hx))
  | contract _ ih =>
    obtain ⟨L, hB, hR⟩ := ih
    exact ⟨L, hB, fun P I hL => (hR P I hL).contract I⟩
  | rotate _ ih =>
    obtain ⟨L, hB, hR⟩ := ih
    exact ⟨L, hB, fun P I hL => (hR P I hL).rotate⟩

end SymPlGH.Hardness.Sorted.Cycles
