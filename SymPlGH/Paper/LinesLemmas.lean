module

public import SymPlGH.Paper.ConditionFIff

/-!
# Finitely many lines

Elementary facts used to compare the gadget values of `Ψ` with those of its two
parts.

* `lines_finite_image`: the images of finitely many lines under a linear map.
* `lines_finite_of_map`: finitely many lines of the images under a field
  embedding give finitely many lines.
* `lines_finite_mul`: products of values from two families on finitely many lines
  lie on finitely many lines.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open scoped BigOperators Classical

/-- The images of finitely many lines under a linear map are finitely many lines. -/
theorem lines_finite_image {K X Y : Type*} [Field K] [AddCommMonoid X] [Module K X]
    [AddCommMonoid Y] [Module K Y] (L : X →ₗ[K] Y) {S : Set X}
    (hS : ((fun x => Submodule.span K {x}) '' S).Finite) :
    ((fun y => Submodule.span K {y}) '' (L '' S)).Finite := by
  refine (hS.image (Submodule.map L)).subset ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨_, ⟨x, hx, rfl⟩, by simp [Submodule.map_span]⟩

/-- Values on lines over a subfield: if the images of the values of `S` under an
embedding `ι : K →+* K'` lie on finitely many lines over `K'`, the values of `S`
lie on finitely many lines over `K`. -/
theorem lines_finite_of_map {K K' X : Type*} [Field K] [Field K'] (ι : K →+* K') {S : Set (X → K)}
    (hS : ((fun y => Submodule.span K' {y}) '' ((fun f x => ι (f x)) '' S)).Finite) :
    ((fun f => Submodule.span K {f}) '' S).Finite := by
  let back : Submodule K' (X → K') → Submodule K (X → K) := fun L =>
    if h : ∃ f ∈ S, f ≠ 0 ∧ Submodule.span K' {fun x => ι (f x)} = L then
      Submodule.span K {h.choose} else ⊥
  refine ((hS.image back).insert ⊥).subset ?_
  rintro _ ⟨f, hf, rfl⟩
  by_cases zero : f = 0
  · left; simp [zero]
  right
  refine ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, ?_⟩
  have h : ∃ f' ∈ S, f' ≠ 0 ∧ Submodule.span K' {fun x => ι (f' x)} =
      Submodule.span K' {fun x => ι (f x)} := ⟨f, hf, zero, rfl⟩
  simp only [back, dite_eq_left h]
  obtain ⟨-, nz, he⟩ := h.choose_spec
  exact projectiveRay_eq_of_span_map_eq ι zero he

/-- **Products of values on finitely many lines.** For a bilinear map `B`, the
values `B a b` with `a` from a family on finitely many lines and `b` from another
lie on finitely many lines. -/
theorem lines_finite_mul {K X Y Z : Type*} [Field K] [AddCommMonoid X] [Module K X]
    [AddCommMonoid Y] [Module K Y] [AddCommMonoid Z] [Module K Z] (B : X →ₗ[K] Y →ₗ[K] Z)
    {S₁ : Set X} {S₂ : Set Y}
    (h₁ : ((fun x => Submodule.span K {x}) '' S₁).Finite)
    (h₂ : ((fun y => Submodule.span K {y}) '' S₂).Finite) :
    ((fun z => Submodule.span K {z}) '' {z | ∃ a ∈ S₁, ∃ b ∈ S₂, z = B a b}).Finite := by
  let rep₁ : Submodule K X → X := fun L => if h : ∃ a, Submodule.span K {a} = L then h.choose else 0
  let rep₂ : Submodule K Y → Y := fun L => if h : ∃ b, Submodule.span K {b} = L then h.choose else 0
  refine ((h₁.prod h₂).image fun L => Submodule.span K {B (rep₁ L.1) (rep₂ L.2)}).subset ?_
  rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
  refine ⟨(Submodule.span K {a}, Submodule.span K {b}), ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, ?_⟩
  have e₁ : ∃ a', Submodule.span K {a'} = Submodule.span K {a} := ⟨a, rfl⟩
  have e₂ : ∃ b', Submodule.span K {b'} = Submodule.span K {b} := ⟨b, rfl⟩
  simp only [rep₁, rep₂, dite_eq_left e₁, dite_eq_left e₂]
  set a' := e₁.choose
  set b' := e₂.choose
  have ha' : Submodule.span K {a'} = Submodule.span K {a} := e₁.choose_spec
  have hb' : Submodule.span K {b'} = Submodule.span K {b} := e₂.choose_spec
  -- each of `B a' b'` and `B a b` is a multiple of the other
  have mem (x x' : X) (y y' : Y) (hx : Submodule.span K {x'} = Submodule.span K {x})
      (hy : Submodule.span K {y'} = Submodule.span K {y}) : B x' y' ∈ Submodule.span K {B x y} := by
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp (hx ▸ Submodule.mem_span_singleton_self x')
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.mp (hy ▸ Submodule.mem_span_singleton_self y')
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  apply le_antisymm
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact mem a a' b b' ha' hb'
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact mem a' a b' b ha'.symm hb'.symm

end SymPlGH.Paper
