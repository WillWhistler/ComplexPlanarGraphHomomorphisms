module

public import SymPlGH.Evaluation.Symmetric.FermionHalfBraiding
public import SymPlGH.Evaluation.Symmetric.ReadingTensorPoints

/-!
# The passage of the even neutral coefficients, and points through a passing inclusion

See Lemmas 17.16 and 17.27.

An even point `g : 1 → N` passing a map `c : N ⊗ Y → Y ⊗ N` literally (`GeneratedReading.PointPasses`) passes it on
the fibre over the pairs without a sign (`GeneratedReading.map_J_evenComp`): `F(c) J(g_b ⊗ z) = J(z ⊗ g_e)`. The
categorical identity behind it is `GeneratedReading.evenHom_pass`.

A point factoring through an arrow `ι : M → N` passes `c` when `ι` moves `c` with a half-braiding of `M` and the point
is central for that half-braiding (`GeneratedReading.pointPasses_comp`, `GeneratedReading.oddPointPasses_comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary (flipLabel relTensorVec RegularFermionFibre)
open scoped Matrix

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

namespace GeneratedReading

variable {d : MonoidalDagger Q} {L : Type} {F : Alphabet L} (R : GeneratedReading d F)

section Through

variable {M : Q} {X Y : Word L} {ι : M ⟶ R.w X} {c : R.w (.tensor X Y) ⟶ R.w (.tensor Y X)}
  {βM : HalfBraiding M}

end Through

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q} (Mv : FermionMove P f ε)
  {N Y : Word L} (c : F.homSpan (.tensor N Y) (.tensor Y N)) {g : 𝟙_ Q ⟶ R.w N}

/-- **The categorical passage of an even point**: the component of `g` at `x` joined with `h`, followed by the
passage, is `h` joined with the component of `g` at `y`. -/
theorem evenHom_pass (hg : R.PointPasses g (R.G c)) (x y : J₀ × Bool) (h : P.obj x ⟶ R.w Y ⊗ P.obj y) :
    (P.joinHom (LeftFermion.evenHom g x) h ≫ ((R.e N Y).inv ▷ P.obj y)) ≫ (R.G c ▷ P.obj y) =
      P.joinHom h (LeftFermion.evenHom g y) ≫ ((R.e Y N).inv ▷ P.obj y) := by
  have hg' : (g ▷ R.w Y) ≫ ((R.e N Y).inv ≫ R.G c ≫ (R.e Y N).hom) = (λ_ _).hom ≫ (ρ_ _).inv ≫ (R.w Y ◁ g) := hg
  have ew : ((R.e N Y).inv ▷ P.obj y) ≫ (R.G c ▷ P.obj y) =
      (((R.e N Y).inv ≫ R.G c ≫ (R.e Y N).hom) ▷ P.obj y) ≫ ((R.e Y N).inv ▷ P.obj y) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have core : (λ_ (P.obj x)).inv ≫ (g ▷ P.obj x) ≫ (R.w N ◁ h) ≫ (α_ _ _ _).inv ≫
      (((R.e N Y).inv ≫ R.G c ≫ (R.e Y N).hom) ▷ P.obj y) =
      h ≫ (R.w Y ◁ ((λ_ (P.obj y)).inv ≫ (g ▷ P.obj y))) ≫ (α_ _ _ _).inv := by
    rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight, hg',
      ← leftUnitor_inv_naturality_assoc]
    monoidal
  simp only [PointedLabels.joinHom, LeftFermion.evenHom, Category.assoc, ew]
  exact (reassoc_of% core) _

/-- **The passage of an even neutral coefficient on the fibre over the pairs** (Lemmas 17.16 and 17.20,
(6.6)): when the even point `g` passes `c` literally, `c` carries the tensor of the component of `g` at the label `b`
with a vector `z` of the fibre over the pairs at `(b, e)` to the tensor of `z` with the component of `g` at `e`:
`F(c) J(g_b ⊗ z) = J(z ⊗ g_e)`. -/
theorem map_J_evenComp (hg : R.PointPasses g (R.G c)) (b e : J₀) (z : (R.fermionFibre Mv).fermionIdx Y b e → ℂ) :
    (R.fermionFibre Mv).pairFibre.map c b e *ᵥ ((R.fermionFibre Mv).pairFibre.J N Y b e *ᵥ
        relTensorVec b (R.evenComp Mv g b) z) =
      (R.fermionFibre Mv).pairFibre.J Y N b e *ᵥ relTensorVec e z (R.evenComp Mv g e) := by
  set h₀ : P.obj (b, false) ⟶ R.w Y ⊗ P.obj (e, false) :=
    ((P.rowState (b, false)).vector _).symm (decode (R.basis P Y (b, false) (e, false)) fun i => z ⟨false, i⟩)
  set h₁ : P.obj (b, false) ⟶ R.w Y ⊗ P.obj (e, true) :=
    ((P.rowState (b, false)).vector _).symm (decode (R.basis P Y (b, false) (e, true)) fun i => z ⟨true, i⟩)
  have hz : z = (R.fermionFibre Mv).pairMk (R.pcv Mv h₀) (R.pcv Mv h₁) := by
    rw [show R.pcv Mv h₀ = fun i => z ⟨false, i⟩ from R.pcv_decode Mv _,
      show R.pcv Mv h₁ = fun i => z ⟨true, i⟩ from R.pcv_decode Mv _]
    exact ((R.fermionFibre Mv).pairMk_parts z).symm
  rw [hz]
  funext ⟨u, o⟩
  have hL := congrFun ((R.fermionFibre Mv).fermionMap_mulVec c b e ((R.fermionFibre Mv).fermionJ N Y b e *ᵥ
    relTensorVec b (R.evenComp Mv g b) ((R.fermionFibre Mv).pairMk (R.pcv Mv h₀) (R.pcv Mv h₁))) u) o
  have hR := congrFun ((R.fermionFibre Mv).fermionJ_mulVec' Y N b e e
    ((R.fermionFibre Mv).pairMk (R.pcv Mv h₀) (R.pcv Mv h₁)) (R.evenComp Mv g e) u) o
  change ((R.fermionFibre Mv).fermionMap c b e *ᵥ _) ⟨u, o⟩ = ((R.fermionFibre Mv).fermionJ Y N b e *ᵥ _) ⟨u, o⟩
  refine hL.trans (Eq.trans ?_ hR.symm)
  rw [(R.fermionFibre Mv).fermionJ_mulVec' N Y b b e]
  cases u
  · simp only [Fintype.sum_bool, moveBy_true_apply, moveBy_false_apply]
    rw [(R.fermionFibre Mv).moveBlock_false' e]
    simp only [evenComp,
      RegularFermionFibre.pairMk_false, RegularFermionFibre.pairMk_true, RegularFermionFibre.fun_zero,
      RegularFermionFibre.relTensorVec_zero_left, RegularFermionFibre.relTensorVec_zero_right, Matrix.mulVec_zero,
      add_zero, zero_add]
    have key : R.fibreMap P c (b, false) (e, false) *ᵥ (R.fibreJ P N Y (b, false) (e, false) *ᵥ
        relTensorVec (b, false) (R.cv (LeftFermion.evenHom (P := P) g (b, false))) (R.cv h₀)) =
        R.fibreJ P Y N (b, false) (e, false) *ᵥ relTensorVec (e, false) (R.cv h₀)
          (R.cv (LeftFermion.evenHom (P := P) g (e, false))) := by
      rw [fibreJ_cv, fibreJ_cv, fibreMap_cv, R.evenHom_pass c hg (b, false) (e, false) h₀]
    exact congrFun key o
  · simp only [Fintype.sum_bool, moveBy_true_apply, moveBy_false_apply]
    rw [(R.fermionFibre Mv).moveBlock_true' e]
    simp only [evenComp,
      RegularFermionFibre.pairMk_false, RegularFermionFibre.pairMk_true, RegularFermionFibre.fun_zero,
      RegularFermionFibre.relTensorVec_zero_left, RegularFermionFibre.relTensorVec_zero_right, Matrix.mulVec_zero,
      add_zero, zero_add]
    have key : R.fibreMap P c (b, false) (e, true) *ᵥ (R.fibreJ P N Y (b, false) (e, true) *ᵥ
        relTensorVec (b, false) (R.cv (LeftFermion.evenHom (P := P) g (b, false))) (R.cv h₁)) =
        R.fibreJ P Y N (b, false) (e, true) *ᵥ relTensorVec (e, true) (R.cv h₁)
          (R.fermionMoveMat Mv N (e, false) (e, false) *ᵥ R.cv (LeftFermion.evenHom (P := P) g (e, false))) := by
      rw [moveMat_cv, LeftFermion.moveHom_evenHom]
      change _ = R.fibreJ P Y N (b, false) (e, true) *ᵥ relTensorVec (e, true) (R.cv h₁)
        (R.cv (LeftFermion.evenHom (P := P) g (e, true)))
      rw [fibreJ_cv, fibreJ_cv, fibreMap_cv]
      exact congrArg R.cv (R.evenHom_pass c hg (b, false) (e, true) h₁)
    exact congrFun key o

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
