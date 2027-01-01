module

public import SymPlGH.Decision.Compile.Bal.OddCol.NatLetters
public import SymPlGH.Decision.Compile.Bal.OddCol.ReadTab
public import SymPlGH.Decision.Compile.Bal.OddCol.FlatJoin
public import SymPlGH.Decision.Compile.Bal.BimChart

@[expose] public section

attribute [local simp] Function.swap

/-!
# The maps of the symmetric ranges of `e` are realized by the word functor of the natural category

See Section 44. The words of the shape are named in the natural category by their moved
and widened ranges (`real_natLetter_wmap`). On moved and widened ranges the realization of the natural category is
the realization of the symmetric ranges of `e` in `T_c`, with the same tensorators and unit comparison, so the
composite tensorators of the two word functors agree on the words of the shape up to the identifications of equal
objects (`tau_swap_shape`). Hence every map of the shape carried into the balanced word category with outer letters
(`extΦ`) is the image of the moved and widened map under the word functor of the realized ranges (`natB_extΦ`).
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Structure

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### Identifications of equal objects -/

section Casts

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The tensor product of two identifications of equal bimodules is an identification. -/
theorem eqToHom_tensorHom_bim {X X' Y Y' : BimCat F} (h₁ : X = X') (h₂ : Y = Y') (h : X ⊗ Y = X' ⊗ Y') :
    eqToHom h₁ ⊗ₘ eqToHom h₂ = eqToHom h := by
  subst h₁ h₂
  simp

end Casts

/-- The tensor step of a comparison of composite tensorators: from the comparisons of the factors, the comparison of
the tensorators and the tensor product of the outer identifications. -/
theorem tensor_conj_step {C : Type*} [Category C] [MonoidalCategory C]
    {M N₁ N₂ T₁ T₂ S₁ S₂ M' L₁ L₂ U₁ U₂ : C} {m : M ⟶ N₁ ⊗ N₂} {t₁ : N₁ ⟶ T₁} {t₂ : N₂ ⟶ T₂}
    {s₁ : T₁ ⟶ S₁} {s₂ : T₂ ⟶ S₂} {e : M ⟶ M'} {mb : M' ⟶ L₁ ⊗ L₂} {b₁ : L₁ ⟶ U₁} {b₂ : L₂ ⟶ U₂}
    {e' : U₁ ⊗ U₂ ⟶ S₁ ⊗ S₂} {a₁ : N₁ ⟶ L₁} {a₂ : N₂ ⟶ L₂} {c₁ : U₁ ⟶ S₁} {c₂ : U₂ ⟶ S₂}
    (h₁ : t₁ ≫ s₁ = a₁ ≫ b₁ ≫ c₁) (h₂ : t₂ ≫ s₂ = a₂ ≫ b₂ ≫ c₂) (hμ : m ≫ (a₁ ⊗ₘ a₂) = e ≫ mb)
    (hc : c₁ ⊗ₘ c₂ = e') :
    (m ≫ (t₁ ⊗ₘ t₂)) ≫ (s₁ ⊗ₘ s₂) = e ≫ (mb ≫ (b₁ ⊗ₘ b₂)) ≫ e' := by
  rw [Category.assoc, tensorHom_comp_tensorHom, h₁, h₂, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom,
    ← Category.assoc, hμ, ← hc]
  simp only [Category.assoc]

/-- Inverting a comparison of two composites of isomorphisms up to identifications of equal objects. -/
theorem inv_of_hom_conj {C : Type*} [Category C] {A B S M M' : C} (t : A ≅ B) (s : B ≅ S) (b : M ≅ M')
    (p : A = M) (q : M' = S) (h : t.hom ≫ s.hom = eqToHom p ≫ b.hom ≫ eqToHom q) :
    s.inv ≫ t.inv = eqToHom q.symm ≫ b.inv ≫ eqToHom p.symm := by
  subst p q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  have h' : t ≪≫ s = b := Iso.ext h
  rw [← h']
  rfl

/-- **The sandwich of the comparisons**: a map conjugated by two composites of isomorphisms, each comparable up to
identifications with a third, is the conjugate of the map by the third ones, whatever identifications are composed on
either side. -/
theorem conj_sandwich {C : Type*} [Category C] {S B A A' B' S' U M N N' M' U' V V' Z Z' : C}
    {sinv : S ⟶ B} {tinv : B ⟶ A} {mid : A ⟶ A'} {thom : A' ⟶ B'} {shom : B' ⟶ S'} {Tinv : U ⟶ M}
    {gm : N ⟶ N'} {Thom : M' ⟶ U'} {bh : V ⟶ V'} {o₁ : S ⟶ Z} {o₂ : Z' ⟶ S'}
    {q₁ : S = U} {p₁ : M = A} {p₂ : A' = M'} {q₂ : U' = S'} {c₁ : A = N} {c₂ : N' = A'} {d₁ : V = U}
    {d₂ : M = N} {d₃ : N' = M'} {d₄ : U' = V'} {k₁ : S = Z} {k₂ : Z' = S'} (r₁ : Z = V) (r₂ : V' = Z')
    (hL : sinv ≫ tinv = eqToHom q₁ ≫ Tinv ≫ eqToHom p₁) (hR : thom ≫ shom = eqToHom p₂ ≫ Thom ≫ eqToHom q₂)
    (hM : mid = eqToHom c₁ ≫ gm ≫ eqToHom c₂)
    (hB : bh = eqToHom d₁ ≫ Tinv ≫ eqToHom d₂ ≫ gm ≫ eqToHom d₃ ≫ Thom ≫ eqToHom d₄)
    (ho₁ : o₁ = eqToHom k₁) (ho₂ : o₂ = eqToHom k₂) :
    sinv ≫ tinv ≫ mid ≫ thom ≫ shom = o₁ ≫ (eqToHom r₁ ≫ bh ≫ eqToHom r₂) ≫ o₂ := by
  subst hM hB ho₁ ho₂
  subst k₁ k₂ q₁ r₁ p₁ c₁ p₂ c₂ q₂ r₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hL hR ⊢
  rw [← Category.assoc sinv tinv, hL, hR]

/-- Reassociating a composite of five maps. -/
theorem comp_assoc_five {C : Type*} [Category C] {P Q R S T U : C} (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ S)
    (d : S ⟶ T) (e : T ⟶ U) : a ≫ (b ≫ c ≫ d) ≫ e = a ≫ b ≫ c ≫ d ≫ e := by
  simp only [Category.assoc]

/-! ### The composite tensorators on the words of the shape -/

section Agree

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Wc : Bool → natRanges Od) (Oc : Bool → BimCat F) (Ob : List (natRanges Od))
  (cv : ∀ b, (natReal Od G₀).obj (Wc b) ≅ Oc b)

/-- The codes of the letters of the shape. -/
abbrev shapeCode : Bool ⊕ κ → ℕ := lcode (bimE (tcSymReal Od G₀ e) R D z)

/-- **The name of a word of the shape** is its moved and widened range. -/
theorem real_natLetter_wmap : ∀ X : Word (Bool ⊕ κ),
    real (natLetter Od G₀ e R D z Wc Ob) (wmap (shapeCode Od G₀ e R D z) X) = widen (symMove e (real (gl R D) X))
  | .empty => rfl
  | .letter x => natLetter_lcode Od G₀ e R D z Wc Ob x
  | .tensor X Y => by
    show real _ (wmap _ X) ⊗ real _ (wmap _ Y) = widen (symMove e (real (gl R D) X ⊗ real (gl R D) Y))
    rw [real_natLetter_wmap X, real_natLetter_wmap Y]
    rfl

/-- The numbered letters of a word of the shape are its letters. -/
theorem real_numW_wmap (X : Word (Bool ⊕ κ)) :
    real (numW R D z) (wmap (shapeCode Od G₀ e R D z) X) = real (gl R D) X :=
  real_wmap_of (numW_bimE (tcSymReal Od G₀ e) R D z) X

/-- The realized name of a word of the shape is the realized numbered word. -/
theorem natReal_obj_wmap (X : Word (Bool ⊕ κ)) :
    ((natReal Od G₀).toWord (natLetter Od G₀ e R D z Wc Ob)).obj (wmap (shapeCode Od G₀ e R D z) X) =
      ((tcSymReal Od G₀ e).toWord (numW R D z)).obj (wmap (shapeCode Od G₀ e R D z) X) :=
  (congrArg (natReal Od G₀).obj (real_natLetter_wmap Od G₀ e R D z Wc Ob X)).trans
    (congrArg (tcSymReal Od G₀ e).obj (real_numW_wmap Od G₀ e R D z X).symm)

/-- **The tensorators of the two realizations agree on moved and widened ranges**, up to the identifications. -/
theorem natReal_μ_inv_conj {P₁ P₂ : natRanges Od} {Q₁ Q₂ : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e)}
    (h₁ : P₁ = widen (symMove e Q₁)) (h₂ : P₂ = widen (symMove e Q₂))
    (p₁ : (natReal Od G₀).obj P₁ = (tcSymReal Od G₀ e).obj Q₁)
    (p₂ : (natReal Od G₀).obj P₂ = (tcSymReal Od G₀ e).obj Q₂)
    (p : (natReal Od G₀).obj (P₁ ⊗ P₂) = (tcSymReal Od G₀ e).obj (Q₁ ⊗ Q₂)) :
    ((natReal Od G₀).μ P₁ P₂).inv ≫ (eqToHom p₁ ⊗ₘ eqToHom p₂) = eqToHom p ≫ ((tcSymReal Od G₀ e).μ Q₁ Q₂).inv := by
  subst h₁ h₂
  change ((tcSymReal Od G₀ e).μ Q₁ Q₂).inv ≫ (eqToHom (Eq.refl ((tcSymReal Od G₀ e).obj Q₁)) ⊗ₘ
    eqToHom (Eq.refl ((tcSymReal Od G₀ e).obj Q₂))) =
      eqToHom (Eq.refl ((tcSymReal Od G₀ e).obj (Q₁ ⊗ Q₂))) ≫ ((tcSymReal Od G₀ e).μ Q₁ Q₂).inv
  simp

/-- The tensorators of the realized names and of the realized numbered words of two words of the shape agree, up to
the identifications. -/
theorem natReal_μ_inv_conj_word (X Y : Word (Bool ⊕ κ))
    (p₁ : ((natReal Od G₀).toWord (natLetter Od G₀ e R D z Wc Ob)).obj (wmap (shapeCode Od G₀ e R D z) X) =
      ((tcSymReal Od G₀ e).toWord (numW R D z)).obj (wmap (shapeCode Od G₀ e R D z) X))
    (p₂ : ((natReal Od G₀).toWord (natLetter Od G₀ e R D z Wc Ob)).obj (wmap (shapeCode Od G₀ e R D z) Y) =
      ((tcSymReal Od G₀ e).toWord (numW R D z)).obj (wmap (shapeCode Od G₀ e R D z) Y))
    (p : ((natReal Od G₀).toWord (natLetter Od G₀ e R D z Wc Ob)).obj
        (wmap (shapeCode Od G₀ e R D z) (.tensor X Y)) =
      ((tcSymReal Od G₀ e).toWord (numW R D z)).obj (wmap (shapeCode Od G₀ e R D z) (.tensor X Y))) :
    (((natReal Od G₀).toWord (natLetter Od G₀ e R D z Wc Ob)).μ (wmap (shapeCode Od G₀ e R D z) X)
        (wmap (shapeCode Od G₀ e R D z) Y)).inv ≫ (eqToHom p₁ ⊗ₘ eqToHom p₂) =
      eqToHom p ≫ (((tcSymReal Od G₀ e).toWord (numW R D z)).μ (wmap (shapeCode Od G₀ e R D z) X)
        (wmap (shapeCode Od G₀ e R D z) Y)).inv :=
  natReal_μ_inv_conj Od G₀ e
    ((real_natLetter_wmap Od G₀ e R D z Wc Ob X).trans
      (congrArg (fun A => widen (symMove e A)) (real_numW_wmap Od G₀ e R D z X).symm))
    ((real_natLetter_wmap Od G₀ e R D z Wc Ob Y).trans
      (congrArg (fun A => widen (symMove e A)) (real_numW_wmap Od G₀ e R D z Y).symm)) p₁ p₂ p

/-- **At a letter of the shape the identification of the realized name with the letter is an identification of equal
objects.** -/
theorem natLetterIso_shape (x : Bool ⊕ κ)
    (h : (natReal Od G₀).obj (natLetter Od G₀ e R D z Wc Ob (shapeCode Od G₀ e R D z x)) =
      extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob) (shapeCode Od G₀ e R D z x)) :
    (natLetterIso Od G₀ e R D z Wc Oc Ob cv (shapeCode Od G₀ e R D z x)).hom = eqToHom h := by
  unfold natLetterIso
  simp only [lcode_lt_bimDims Od G₀ e R D z x, ↓reduceDIte]
  rfl

/-- The balanced products of a word of the shape agree with and without the outer letters. -/
theorem bo_shape (X : Word (Bool ⊕ κ)) :
    (real ((tcSymReal Od G₀ e).toWord (numW R D z)).letterObj (wmap (shapeCode Od G₀ e R D z) X)).bo =
      (real (cLet id (extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob)))
        (wmap (shapeCode Od G₀ e R D z) X)).bo :=
  (congrArg BalObj.bo (real_comp_wmap (W' := ((tcSymReal Od G₀ e).toWord (numW R D z)).letterObj)
      (σ := shapeCode Od G₀ e R D z) X)).symm.trans
    ((bo_ext (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob) X).symm.trans
      (congrArg BalObj.bo (real_comp_wmap (W' := cLet id (extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob)))
        (σ := shapeCode Od G₀ e R D z) X)))


/-- **The comparison of the composite tensorators at a word of the shape**: the composite tensorator of the realized
names followed by the identifications of the realized names with the letters is, up to identifications of equal
objects, the composite tensorator of the realized numbered word. -/
def TauSwap (X : Word (Bool ⊕ κ)) : Prop :=
  ∀ (p : ((natReal Od G₀).toWord (natLetter Od G₀ e R D z Wc Ob)).obj (wmap (shapeCode Od G₀ e R D z) X) =
      ((tcSymReal Od G₀ e).toWord (numW R D z)).obj (wmap (shapeCode Od G₀ e R D z) X))
    (q : (real ((tcSymReal Od G₀ e).toWord (numW R D z)).letterObj (wmap (shapeCode Od G₀ e R D z) X)).bo =
      (real (cLet id (extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob)))
        (wmap (shapeCode Od G₀ e R D z) X)).bo),
    (((natReal Od G₀).toWord (natLetter Od G₀ e R D z Wc Ob)).tau (wmap (shapeCode Od G₀ e R D z) X)).hom ≫
        (swapIso id (natLetterIso Od G₀ e R D z Wc Oc Ob cv) (wmap (shapeCode Od G₀ e R D z) X)).hom =
      eqToHom p ≫ (((tcSymReal Od G₀ e).toWord (numW R D z)).tau (wmap (shapeCode Od G₀ e R D z) X)).hom ≫
        eqToHom q

/-- The comparisons agree at the empty word. -/
theorem tauSwap_empty : TauSwap Od G₀ e R D z Wc Oc Ob cv .empty := fun p q => by
  change (natReal Od G₀).ε.inv ≫ 𝟙 _ = eqToHom p ≫ (tcSymReal Od G₀ e).ε.inv ≫ eqToHom q
  change (tcSymReal Od G₀ e).ε.inv ≫ 𝟙 _ =
    eqToHom (Eq.refl _) ≫ (tcSymReal Od G₀ e).ε.inv ≫ eqToHom (Eq.refl _)
  simp

/-- The comparisons agree at every one-letter word. -/
theorem tauSwap_letter (x : Bool ⊕ κ) : TauSwap Od G₀ e R D z Wc Oc Ob cv (.letter x) := fun p q => by
  change 𝟙 _ ≫ (natLetterIso Od G₀ e R D z Wc Oc Ob cv (shapeCode Od G₀ e R D z x)).hom =
    eqToHom p ≫ 𝟙 _ ≫ eqToHom q
  rw [natLetterIso_shape Od G₀ e R D z Wc Oc Ob cv x (p.trans q), Category.id_comp, Category.id_comp]
  exact (eqToHom_trans p q).symm

/-- Agreement of the comparisons is closed under tensor products of words. -/
theorem tauSwap_tensor {X Y : Word (Bool ⊕ κ)} (hX : TauSwap Od G₀ e R D z Wc Oc Ob cv X)
    (hY : TauSwap Od G₀ e R D z Wc Oc Ob cv Y) : TauSwap Od G₀ e R D z Wc Oc Ob cv (.tensor X Y) := fun p q =>
  tensor_conj_step (hX (natReal_obj_wmap Od G₀ e R D z Wc Ob X) (bo_shape Od G₀ e R D z Oc Ob X))
    (hY (natReal_obj_wmap Od G₀ e R D z Wc Ob Y) (bo_shape Od G₀ e R D z Oc Ob Y))
    (natReal_μ_inv_conj_word Od G₀ e R D z Wc Ob X Y (natReal_obj_wmap Od G₀ e R D z Wc Ob X)
      (natReal_obj_wmap Od G₀ e R D z Wc Ob Y) p)
    (eqToHom_tensorHom_bim (bo_shape Od G₀ e R D z Oc Ob X) (bo_shape Od G₀ e R D z Oc Ob Y) q)

/-- **The composite tensorators of the two realizations agree on the words of the shape**, up to the
identifications of equal objects: the tensorators agree on moved and widened ranges, and at a letter the
identification of the realized name with the letter is an identification of equal objects. -/
theorem tau_swap_shape : ∀ X : Word (Bool ⊕ κ), TauSwap Od G₀ e R D z Wc Oc Ob cv X
  | .empty => tauSwap_empty Od G₀ e R D z Wc Oc Ob cv
  | .letter x => tauSwap_letter Od G₀ e R D z Wc Oc Ob cv x
  | .tensor X Y => tauSwap_tensor Od G₀ e R D z Wc Oc Ob cv (tau_swap_shape X) (tau_swap_shape Y)

/-- The comparison of the inverse composite tensorators at a word of the shape. -/
theorem tau_swap_shape_inv (X : Word (Bool ⊕ κ))
    (p : ((natReal Od G₀).toWord (natLetter Od G₀ e R D z Wc Ob)).obj (wmap (shapeCode Od G₀ e R D z) X) =
      ((tcSymReal Od G₀ e).toWord (numW R D z)).obj (wmap (shapeCode Od G₀ e R D z) X))
    (q : (real ((tcSymReal Od G₀ e).toWord (numW R D z)).letterObj (wmap (shapeCode Od G₀ e R D z) X)).bo =
      (real (cLet id (extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob)))
        (wmap (shapeCode Od G₀ e R D z) X)).bo) :
    (swapIso id (natLetterIso Od G₀ e R D z Wc Oc Ob cv) (wmap (shapeCode Od G₀ e R D z) X)).inv ≫
        (((natReal Od G₀).toWord (natLetter Od G₀ e R D z Wc Ob)).tau (wmap (shapeCode Od G₀ e R D z) X)).inv =
      eqToHom q.symm ≫ (((tcSymReal Od G₀ e).toWord (numW R D z)).tau (wmap (shapeCode Od G₀ e R D z) X)).inv ≫
        eqToHom p.symm :=
  inv_of_hom_conj (((natReal Od G₀).toWord (natLetter Od G₀ e R D z Wc Ob)).tau (wmap (shapeCode Od G₀ e R D z) X))
    (swapIso id (natLetterIso Od G₀ e R D z Wc Oc Ob cv) (wmap (shapeCode Od G₀ e R D z) X))
    (((tcSymReal Od G₀ e).toWord (numW R D z)).tau (wmap (shapeCode Od G₀ e R D z) X)) p q
    (tau_swap_shape Od G₀ e R D z Wc Oc Ob cv X p q)

end Agree

/-! ### Word functors between identified words -/

section WordMaps

universe u' v'

variable {K' : Type u'} [Category.{v'} K'] [MonoidalCategory K'] [Preadditive K'] [Linear ℂ K']
  [MonoidalPreadditive K'] [MonoidalLinear ℂ K'] {dK : MonoidalDagger K'}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (Gk : BimFunctor dK F)

/-- **The word functor of a realization with letter isomorphisms**, read through the composite tensorators. -/
theorem natΦ_map_word (Λ : ℕ → K') {A : ℕ → BimCat F} (vs : ∀ n, Gk.obj (Λ n) ≅ A n)
    (hv : UnitaryIsos (A₀ := fun n => Gk.obj (Λ n)) vs) {X Y : Word ℕ} (f : real Λ X ⟶ real Λ Y) :
    BalObj.hom ((natΦ Gk Λ vs hv).map f) = (swapIso id vs X).inv ≫ ((Gk.toWord Λ).tau X).inv ≫
      (Gk.toWord Λ).map f ≫ ((Gk.toWord Λ).tau Y).hom ≫ (swapIso id vs Y).hom :=
  (natΦ_map Gk Λ vs hv f).trans (comp_assoc_five _ _ _ _ _)

/-- **The realization of a map conjugated by identifications of words with objects.** -/
theorem toWord_map_conj {L : Type} (V : L → K') {W W' : Word L} {P P' : K'} (hW : real V W = P)
    (hW' : real V W' = P') (f₁ : P ⟶ P') :
    (Gk.toWord V).map (eqToHom hW ≫ f₁ ≫ eqToHom hW'.symm) =
      eqToHom (congrArg Gk.obj hW : (Gk.toWord V).obj W = Gk.obj P) ≫ Gk.map f₁ ≫
        eqToHom (congrArg Gk.obj hW' : (Gk.toWord V).obj W' = Gk.obj P').symm := by
  change Gk.map (eqToHom hW ≫ f₁ ≫ eqToHom hW'.symm) = _
  simp only [BimFunctor.map_comp, bimMap_eqToHom]

/-- **A map of the balanced word category is realized when it is the image of a map between the words of its
letters**, up to identifications of equal words. -/
theorem natB_of_eq (Λ : ℕ → K') {A : ℕ → BimCat F} (vs : ∀ n, Gk.obj (Λ n) ≅ A n)
    (hv : UnitaryIsos (A₀ := fun n => Gk.obj (Λ n)) vs) {X₁ Y₁ : BalObj A} {W W' : Word ℕ} (hX : X₁.word = W)
    (hY : Y₁.word = W') (φ : X₁ ⟶ Y₁) (f : real Λ W ⟶ real Λ W') (k₁ : real (cLet id A) W = X₁)
    (k₂ : Y₁ = real (cLet id A) W') (h : (natΦ Gk Λ vs hv).map f = eqToHom k₁ ≫ φ ≫ eqToHom k₂) :
    NatB Gk Λ vs hv φ := by
  obtain ⟨w₁⟩ := X₁
  obtain ⟨w₂⟩ := Y₁
  change w₁ = W at hX
  change w₂ = W' at hY
  subst hX hY
  exact ⟨f, h⟩

end WordMaps

/-! ### The word functor of the balanced shape between identified words -/

section BimShape

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) (z : C)

/-- **The word functor of the balanced shape** is the realization conjugated by the composite tensorators of the
numbered words, between the identified words. -/
theorem bimΦ_map_shape {X Y : Word (Bool ⊕ κ)} (f : real (gl R D) X ⟶ real (gl R D) Y) :
    BalObj.hom ((bimΦ G R D z).map f) =
      eqToHom (congrArg BalObj.bo (bimP_eq G R D z X)) ≫
        ((G.toWord (numW R D z)).tau (wmap (lcode (bimE G R D z)) X)).inv ≫
        eqToHom (congrArg G.obj (bimQ_eq G R D z X) :
          (G.toWord (numW R D z)).obj (wmap (lcode (bimE G R D z)) X) = G.obj (real (gl R D) X)) ≫ G.map f ≫
        eqToHom (congrArg G.obj (bimQ_eq G R D z Y).symm :
          G.obj (real (gl R D) Y) = (G.toWord (numW R D z)).obj (wmap (lcode (bimE G R D z)) Y)) ≫
        ((G.toWord (numW R D z)).tau (wmap (lcode (bimE G R D z)) Y)).hom ≫
        eqToHom (congrArg BalObj.bo (bimP_eq G R D z Y).symm) := by
  change BalObj.hom (eqToHom (bimP_eq G R D z X)) ≫ ((bimTau G R D z X).inv ≫
      G.map (eqToHom (bimQ_eq G R D z X) ≫ f ≫ eqToHom (bimQ_eq G R D z Y).symm) ≫
      (bimTau G R D z Y).hom) ≫ BalObj.hom (eqToHom (bimP_eq G R D z Y).symm) = _
  rw [G.map_comp, G.map_comp, balObj_hom_eqToHom, balObj_hom_eqToHom, bimMap_eqToHom, bimMap_eqToHom]
  simp only [Category.assoc]
  rfl

end BimShape

/-! ### The maps of the shape are realized -/

section Realized

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Wc : Bool → natRanges Od) (Oc : Bool → BimCat F) (Ob : List (natRanges Od))
  (cv : ∀ b, (natReal Od G₀).obj (Wc b) ≅ Oc b)

set_option maxHeartbeats 400000 in
/-- **The word functor of the realized ranges carries the moved and widened maps of the shape to the maps of the
shape** in the balanced word category with outer letters, between the identified words. -/
theorem natExtΦ_map_shape (hcv : ∀ b, adj (cv b).hom = (cv b).inv) {X Y : Word (Bool ⊕ κ)}
    (g : real (gl R D) X ⟶ real (gl R D) Y)
    (h₁ : real (cLet id (extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob))) (wmap (shapeCode Od G₀ e R D z) X) =
      real (balW (extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob)) (bimE (tcSymReal Od G₀ e) R D z)) X)
    (h₂ : real (balW (extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob)) (bimE (tcSymReal Od G₀ e) R D z)) Y =
      real (cLet id (extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob))) (wmap (shapeCode Od G₀ e R D z) Y)) :
    (natExtΦ Od G₀ e R D z Wc Oc Ob cv hcv).map (X := wmap (shapeCode Od G₀ e R D z) X)
        (Y := wmap (shapeCode Od G₀ e R D z) Y)
        (eqToHom (real_natLetter_wmap Od G₀ e R D z Wc Ob X) ≫ widenMap (symMoveMap e g) ≫
          eqToHom (real_natLetter_wmap Od G₀ e R D z Wc Ob Y).symm) =
      eqToHom h₁ ≫ (extΦ (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob)).map g ≫ eqToHom h₂ :=
  (natΦ_map_word (natReal Od G₀) (natLetter Od G₀ e R D z Wc Ob) (natLetterIso Od G₀ e R D z Wc Oc Ob cv)
    (natLetterIso_unitary Od G₀ e R D z Wc Oc Ob cv hcv) _).trans
  (conj_sandwich (bo_ext (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob) X)
    (bo_ext (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob) Y).symm
    (tau_swap_shape_inv Od G₀ e R D z Wc Oc Ob cv X (natReal_obj_wmap Od G₀ e R D z Wc Ob X)
      (bo_shape Od G₀ e R D z Oc Ob X))
    (tau_swap_shape Od G₀ e R D z Wc Oc Ob cv Y (natReal_obj_wmap Od G₀ e R D z Wc Ob Y)
      (bo_shape Od G₀ e R D z Oc Ob Y))
    (toWord_map_conj (natReal Od G₀) (natLetter Od G₀ e R D z Wc Ob) (real_natLetter_wmap Od G₀ e R D z Wc Ob X)
      (real_natLetter_wmap Od G₀ e R D z Wc Ob Y) (widenMap (symMoveMap e g)))
    (bimΦ_map_shape (tcSymReal Od G₀ e) R D z g)
    (balObj_hom_eqToHom h₁) (balObj_hom_eqToHom h₂))

/-- The word of a word of the shape in the balanced data with outer letters is its relabelled word. -/
theorem word_real_extGl (X : Word (Bool ⊕ κ)) :
    (real (gl (extR (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob))
      (extD (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob))) X).word = wmap (shapeCode Od G₀ e R D z) X :=
  (congrArg BalObj.word (real_extGl (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob) X)).trans
    (word_real_balW (bimE (tcSymReal Od G₀ e) R D z) X)

/-- The word of the relabelled letters of a word of the shape is its word of the shape. -/
theorem cLet_wmap_balW (X : Word (Bool ⊕ κ)) :
    real (cLet id (extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob))) (wmap (shapeCode Od G₀ e R D z) X) =
      real (balW (extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob)) (bimE (tcSymReal Od G₀ e) R D z)) X :=
  (real_cLet _).trans (congrArg BalObj.mk (word_real_balW (bimE (tcSymReal Od G₀ e) R D z) X).symm)

variable {Od G₀} in
/-- **Every map of the symmetric ranges of `e` in `T_c` between words of the shape, carried into the balanced word
category with outer letters, is realized by the word functor of the realized ranges of the natural category**
(Section 44): the image of its moved and widened map. -/
theorem natB_extΦ (hcv : ∀ b, adj (cv b).hom = (cv b).inv) {X Y : Word (Bool ⊕ κ)}
    (g : real (gl R D) X ⟶ real (gl R D) Y) :
    NatB (natReal Od G₀) (natLetter Od G₀ e R D z Wc Ob) (natLetterIso Od G₀ e R D z Wc Oc Ob cv)
      (natLetterIso_unitary Od G₀ e R D z Wc Oc Ob cv hcv)
      (extCast (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob)
        ((extΦ (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob)).map g)) := by
  refine natB_of_eq _ _ _ _ (word_real_extGl Od G₀ e R D z Oc Ob X) (word_real_extGl Od G₀ e R D z Oc Ob Y) _
    (eqToHom (real_natLetter_wmap Od G₀ e R D z Wc Ob X) ≫ widenMap (symMoveMap e g) ≫
      eqToHom (real_natLetter_wmap Od G₀ e R D z Wc Ob Y).symm)
    ((cLet_wmap_balW Od G₀ e R D z Oc Ob X).trans
      (real_extGl (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob) X).symm)
    ((real_extGl (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob) Y).trans
      (cLet_wmap_balW Od G₀ e R D z Oc Ob Y).symm) ?_
  refine (natExtΦ_map_shape Od G₀ e R D z Wc Oc Ob cv hcv g (cLet_wmap_balW Od G₀ e R D z Oc Ob X)
    (cLet_wmap_balW Od G₀ e R D z Oc Ob Y).symm).trans ?_
  simp only [extCast, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

end Realized

end SymPlGH.Decision.Compile.Bal.OddCol
