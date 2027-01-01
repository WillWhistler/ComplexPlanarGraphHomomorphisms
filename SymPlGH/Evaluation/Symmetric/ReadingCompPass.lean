module

public import SymPlGH.Evaluation.Symmetric.ReadingComp
public import SymPlGH.Evaluation.Symmetric.HalfBraidingCentralHom

/-!
# Passages with a half-braiding along a composite reading

Lemma 17.16. An arrow
`ι : M → R(X)` passes a read map `c : R(X ⊗ Y) → R(Y ⊗ X)` with a half-braiding `b` of `M` when `c` moves `ι` past
the reading of `Y` as `b` moves `M`. A half-braiding `b'` of `Φ(M)` is an image of `b` at an object `U` when
`b'_(Φ U) = μ Φ(b_U) δ`; then the image of `ι` passes the image of `c` in the composite reading with `b'`
(`GeneratedReading.comp_passes`). Images of half-braidings compose along composites of monoidal functors
(`ImageBraidingAt.comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v u' v' u'' v''

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q]
variable {Q' : Type u'} [Category.{v'} Q'] [MonoidalCategory Q']

/-- **A half-braiding of the image of an object is the image of a half-braiding at an object** `U`:
`b'_(Φ U) = μ Φ(b_U) δ`. -/
def ImageBraidingAt (Φ : Q ⥤ Q') [Φ.Monoidal] {M : Q} (b : HalfBraiding M) (b' : HalfBraiding (Φ.obj M))
    (U : Q) : Prop :=
  (b'.β (Φ.obj U)).hom = μ Φ M U ≫ Φ.map (b.β U).hom ≫ δ Φ U M

namespace ImageBraidingAt

variable {Q'' : Type u''} [Category.{v''} Q''] [MonoidalCategory Q'']

/-- **Images of half-braidings compose** along a composite of monoidal functors with the composite comparisons. -/
theorem comp (Φ : Q ⥤ Q') [Φ.Monoidal] (Ψ : Q' ⥤ Q'') [Ψ.Monoidal] {M : Q} {b : HalfBraiding M}
    {b' : HalfBraiding (Φ.obj M)} {b'' : HalfBraiding (Ψ.obj (Φ.obj M))} {U : Q}
    (h : ImageBraidingAt Φ b b' U) (h' : ImageBraidingAt Ψ b' b'' (Φ.obj U)) :
    ImageBraidingAt (Φ ⋙ Ψ) b b'' U := by
  unfold ImageBraidingAt at *
  change (b''.β (Ψ.obj (Φ.obj U))).hom = _
  rw [h', h]
  simp only [Functor.comp_obj, Functor.comp_map, Functor.map_comp, Functor.LaxMonoidal.comp_μ,
    Functor.OplaxMonoidal.comp_δ, Category.assoc]

end ImageBraidingAt

namespace GeneratedReading

variable [Preadditive Q] [Linear ℂ Q] [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]
  [Preadditive Q'] [Linear ℂ Q'] [MonoidalPreadditive Q'] [MonoidalLinear ℂ Q']
  {d : MonoidalDagger Q} {L : Type} {F : Alphabet L} (R : GeneratedReading d F) (Φ : Q ⥤ Q') [Φ.Monoidal]
  [Φ.Additive] [Φ.Linear ℂ]

/-- **The image of an arrow passing a read map with a half-braiding passes the image of the map with an image of
the half-braiding** in the composite reading. -/
theorem comp_passes {M₀ : Q} {X Y : Word L} {ι : M₀ ⟶ R.w X} {c : R.w (.tensor X Y) ⟶ R.w (.tensor Y X)}
    {b : HalfBraiding M₀}
    (h : (ι ▷ R.w Y) ≫ (R.e X Y).inv ≫ c ≫ (R.e Y X).hom = (b.β (R.w Y)).hom ≫ (R.w Y ◁ ι))
    {b' : HalfBraiding (Φ.obj M₀)} (hb' : ImageBraidingAt Φ b b' (R.w Y)) :
    (Φ.map ι ▷ Φ.obj (R.w Y)) ≫ (compE R Φ X Y).inv ≫ Φ.map c ≫ (compE R Φ Y X).hom =
      (b'.β (Φ.obj (R.w Y))).hom ≫ (Φ.obj (R.w Y) ◁ Φ.map ι) := by
  have h' := congrArg Φ.map h
  simp only [Functor.map_comp] at h'
  rw [hb']
  simp only [compE, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Functor.mapIso_inv,
    Functor.mapIso_hom, Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, Category.assoc]
  rw [μ_natural_left_assoc, reassoc_of% h', δ_natural_right]

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
