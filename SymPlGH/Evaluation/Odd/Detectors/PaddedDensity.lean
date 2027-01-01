module

public import SymPlGH.Evaluation.Odd.Detectors.Padded
public import SymPlGH.Evaluation.Odd.Detectors.Symmetric
public import SymPlGH.Evaluation.Odd.Detectors.DensityUnbending

/-!
# Comparison through the padded ordinary passages (Section 15)

Lemma 15.16: at the cut `p` both give, the second inverted, actual ordinary
passages `D ⊗ pY → pY ⊗ D` by the free presentations of the padding and the seed gauge; the two passages agree
on every total-zero word on `D`, so `c_(Y,X) c_(X,Y) = 1` on the part `p`; passing from `p` through `pW` and
cancelling its faithful tensoring gives the equation on the whole object, with the comparison of passages with a
common transparent state applied to the ordinary passages.

* `padded_agree`: two passages of an object through one carrier of the opened category agree when
  their readings by an injective reading of squares (Lemma 15.16) are ordinary passages related by
  Lemma 15.16, `s = (1 ⊗ U) r`, passing a common state with a left inverse literally (Lemma 15.16 on the
  ordinary spaces).
* `padded_symm`: the double crossing is the identity (Section 15) when the crossing and the inverse
  of the opposite crossing agree in this way.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Frames
open scoped Matrix ComplexOrder

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

/-! ### The density law on the padded ordinary passages from the padded densities -/

/-- On ordinary spaces a state has a scalar squared norm, nonzero when the state is. -/
theorem coord_state_norm {Z : Coord} (t : 𝟙_ Coord ⟶ Z) :
    ∃ c : ℂ, t ≫ Coord.dagger.adjoint t = c • 𝟙 _ ∧ (t ≠ 0 → c ≠ 0) := by
  refine ⟨Coord.mat (t ≫ Coord.dagger.adjoint t) PUnit.unit PUnit.unit, ?_, ?_⟩
  · ext i j
    cases i; cases j
    simp
  · intro ht hc
    apply ht
    have h0 : t ≫ Coord.dagger.adjoint t = 0 := by
      ext i j
      cases i; cases j
      simpa using hc
    have hm : (Coord.mat t)ᴴ * Coord.mat t = 0 := by
      have := congrArg Coord.mat h0
      exact this
    ext1
    exact Matrix.conjTranspose_mul_self_eq_zero.1 hm

/-- Bending by a cup with a snake is injective. -/
theorem bend_eq_zero {T Td T' : Coord} (η : 𝟙_ Coord ⟶ Td ⊗ T) (ε : T ⊗ Td ⟶ 𝟙_ Coord)
    (zig : T ◁ η ≫ (α_ T Td T).inv ≫ ε ▷ T = (ρ_ T).hom ≫ (λ_ T).inv) {g : T ⟶ T'}
    (h : η ≫ Td ◁ g = 0) : g = 0 := by
  have key : g ▷ 𝟙_ Coord = 0 ▷ 𝟙_ Coord := by
    apply eq_of_bent (X := 𝟙_ Coord) η ε zig
    have e : (λ_ (𝟙_ Coord)).inv ≫ η ▷ 𝟙_ Coord ≫ (α_ Td T (𝟙_ Coord)).hom ≫ Td ◁ (g ▷ 𝟙_ Coord) =
        (λ_ _).inv ≫ (η ≫ Td ◁ g) ▷ 𝟙_ Coord ≫ (α_ _ _ _).hom := by monoidal
    rw [e, h, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero,
      MonoidalPreadditive.zero_whiskerRight, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero,
      Limits.comp_zero, Limits.comp_zero]
  have := congrArg (fun k => (ρ_ T).inv ≫ k ≫ (ρ_ T').hom) key
  simpa using this

namespace PaddedReading

variable {ι : Type} {X : C} {obj : ι → C} {r : ∀ i, Passage d X (obj i)}
  (Pd : PaddedReading X obj r)

/-- **The density law on the padded ordinary passages** (the proof of Lemma 15.16): bend the padded
map `f⁺` by an ordinary duality of the padded carrier `Z_T` (cup `η`, cap `ε`, its cup passing the
cable of the padded passages and their genuine mate `rᵛ`) into the state `t_f = η (1 ⊗ f⁺)` of
`Z_Tᵛ ⊗ Z_T'`. If the density `t_f ⊗ t̄` and its conjugate `t̄ ⊗ t_f` pass the padded passages
literally for some nonzero state `t̄` of a further carrier (Lemma 15.16, on the ordinary
spaces), then `f` satisfies the density law: `r⁺_T' (1 ⊗ f⁺) = (f⁺ ⊗ U) r⁺_T` with `U` unitary. -/
theorem relation_of_density {i j : ι} (f : obj i ⟶ obj j) {Zd : Coord}
    (rod : Passage Coord.dagger Pd.Xo Zd) (η : 𝟙_ Coord ⟶ Zd ⊗ Pd.Z i) (ε : Pd.Z i ⊗ Zd ⟶ 𝟙_ Coord)
    (zig : Pd.Z i ◁ η ≫ (α_ _ _ _).inv ≫ ε ▷ Pd.Z i = (ρ_ _).hom ≫ (λ_ _).inv)
    (hη : PassNatural (Passage.throughUnit Pd.Xo) (rod.cable (Pd.ro i)) η)
    {Yd : Coord} (cd : Passage Coord.dagger Pd.Xo Yd) (tb : 𝟙_ Coord ⟶ Yd) (htb : tb ≠ 0)
    (hp : ((rod.cable (Pd.ro j)).cable cd).Transparent
      ((λ_ _).inv ≫ ((η ≫ Zd ◁ Pd.pad f) ⊗ₘ tb)))
    (hp' : (cd.cable (rod.cable (Pd.ro j))).Transparent
      ((λ_ _).inv ≫ (tb ⊗ₘ (η ≫ Zd ◁ Pd.pad f)))) :
    Pd.Relation f := by
  by_cases ht : η ≫ Zd ◁ Pd.pad f = 0
  · have h0 := bend_eq_zero η ε zig ht
    refine ⟨𝟙 _, by simp, ?_⟩
    rw [h0]; simp
  obtain ⟨a, ha, ha0⟩ := coord_state_norm (η ≫ Zd ◁ Pd.pad f)
  obtain ⟨b, hb, hb0⟩ := coord_state_norm tb
  obtain ⟨U, hU1, -, eU⟩ := unbend (rod.cable (Pd.ro j)) cd _ tb ha hb (ha0 ht) (hb0 htb) hp hp'
  refine ⟨U, hU1, ?_⟩
  refine law_of_bent η ε zig hη (Pd.pad f) U ?_
  rw [← eU]; simp

/-- **Ordinary dualities of the padded carriers with their genuine mates** (the proof of Lemma 15.16: the ordinary
duality of `Z_T`, unbent by the genuine mate): for every carrier a dual ordinary
space with the passage of the padded object, a cup and a cap with the snake of the carrier, the cup
passing the cable of the passages literally. -/
structure PaddedDuality where
  Zd : ι → Coord
  rod : ∀ i, Passage Coord.dagger Pd.Xo (Zd i)
  cup : ∀ i, 𝟙_ Coord ⟶ Zd i ⊗ Pd.Z i
  cap : ∀ i, Pd.Z i ⊗ Zd i ⟶ 𝟙_ Coord
  zig : ∀ i, Pd.Z i ◁ cup i ≫ (α_ _ _ _).inv ≫ cap i ▷ Pd.Z i = (ρ_ _).hom ≫ (λ_ _).inv
  cup_passes : ∀ i, PassNatural (Passage.throughUnit Pd.Xo) ((rod i).cable (Pd.ro i)) (cup i)

/-- **The padded densities pass literally** (Lemma 15.16, on the ordinary spaces of the padded ordinary passage):
for every map `f` of the class `S`, the density of the bent state `t_f = η (1 ⊗ f⁺)` of
`Z_Tᵛ ⊗ Z_T'` with a nonzero conjugate state `t̄`, and its conjugate density, pass the padded
passages literally. -/
def DensityPasses (E : Pd.PaddedDuality) (S : ∀ {i j : ι}, (obj i ⟶ obj j) → Prop) : Prop :=
  ∀ (i j : ι) (f : obj i ⟶ obj j), S f →
    ∃ (Yd : Coord) (cd : Passage Coord.dagger Pd.Xo Yd) (tb : 𝟙_ Coord ⟶ Yd), tb ≠ 0 ∧
      (((E.rod i).cable (Pd.ro j)).cable cd).Transparent
        ((λ_ _).inv ≫ ((E.cup i ≫ E.Zd i ◁ Pd.pad f) ⊗ₘ tb)) ∧
      (cd.cable ((E.rod i).cable (Pd.ro j))).Transparent
        ((λ_ _).inv ≫ (tb ⊗ₘ (E.cup i ≫ E.Zd i ◁ Pd.pad f)))

/-- **The density law for every map of the class** from the padded densities. -/
theorem relation_of_densityPasses (E : Pd.PaddedDuality) {S : ∀ {i j : ι}, (obj i ⟶ obj j) → Prop}
    (h : Pd.DensityPasses E S) {i j : ι} (f : obj i ⟶ obj j) (hf : S f) : Pd.Relation f := by
  obtain ⟨Yd, cd, tb, htb, hp, hp'⟩ := h i j f hf
  exact Pd.relation_of_density f (E.rod i) (E.cup i) (E.cap i) (E.zig i) (E.cup_passes i) cd tb htb
    hp hp'

/-- **(Lemma 15.16), the anchor rule, from the padded densities.** -/
theorem anchorRule_of_density (E : Pd.PaddedDuality) {S : ∀ {i j : ι}, (obj i ⟶ obj j) → Prop}
    (h : Pd.DensityPasses E S) {k i j : ι} {f : obj i ⟶ obj j} (hf : S f) {g : obj k ⟶ obj i}
    {h' : obj k ⟶ obj j} (anchor : g ≫ f = h') (hh0 : h' ≠ 0)
    (hg : (X ◁ g) ≫ (r i).map = (r k).map ≫ (g ▷ X))
    (hh : (X ◁ h') ≫ (r j).map = (r k).map ≫ (h' ▷ X)) :
    (X ◁ f) ≫ (r j).map = (r i).map ≫ (f ▷ X) :=
  Pd.anchorRule anchor hh0 hg hh (Pd.relation_of_densityPasses E h f hf)

end PaddedReading

end SymPlGH.Evaluation.Odd.Detectors
