module

public import SymPlGH.Evaluation.Odd.Fine.FlatCupClosures
public import SymPlGH.Decision.Spaces.Pair.UnitAction

/-!
# Equal closures of a standard Frobenius cup on the corner of a central projection (Section 15)

The proof of Lemma 15.17 (the two positive closures agree by the block trace calculation; with `W` the matrix of
the Frobenius cup in orthonormal coordinates, symmetry of the cup says exactly that the counit is tracial; both
traces of a morphism are endomorphisms of the unit, scalars on the component, so they agree).

For a special dagger Frobenius algebra `(m, η)` on a bimodule `V` over the reference `K`, read flat as the one letter
of a balanced word category (`oneLetter`, Fine/FlatCupClosures):

* `FlatStandard`: **the flat unit is standard**, the image `η(1_K)` of the unit of the reference has squared norm the
  number of coordinates of `V`;
* `cut_closureLeft`, `cut_closureRight`: in any monoidal category, the cut of a closure by a closed arrow `o` is the
  closure of `o g`, when `o` acts equally on both sides of the object;
* `refOne_corner_ne_zero`: a nonzero self-adjoint idempotent closed arrow of the bimodules reads as a nonzero number
  against `1_K`, its squared norm there;
* `cornerClosures_eq_of_flatStandard`: **for a standard flat unit and a nonzero central projection `o` acting equally
  on both sides of `V`, if the two closures of an arrow `g` on the cup, cut by `o`, are `c • o` and `c' • o`, then
  `c = c'`**: the cut moves into the arrow, the two flat closures of `o g` against `1_K` agree because the flat cup
  is symmetric (`flatCup_symm`, `quadratic_kron_symm`), and `o` reads as a nonzero number against `1_K`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair.BalObj SymPlGH.CopyPartition
open scoped Kronecker ComplexOrder

/-! ### Cuts of closures in a monoidal category -/

section Cuts

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- A closed arrow before a cup is its action after the cup. -/
theorem closed_comp_cup {Y : C} (o : 𝟙_ C ⟶ 𝟙_ C) (w : 𝟙_ C ⟶ Y) : o ≫ w = w ≫ lact o Y := by
  have h := lact_natural o w
  rwa [lact_unit] at h

/-- **The cut of the left closure is the left closure of the cut arrow**, for a closed arrow acting equally on both
sides of the object. -/
theorem cut_closureLeft {V Y : C} (w : 𝟙_ C ⟶ V ⊗ V) (w' : V ⊗ V ⟶ Y) {o : 𝟙_ C ⟶ 𝟙_ C}
    (hV : lact o V = ract o V) (g : V ⟶ V) :
    o ≫ w ≫ (V ◁ g) ≫ w' = w ≫ (V ◁ (lact o V ≫ g)) ≫ w' := by
  have h2 : lact o (V ⊗ V) = V ◁ lact o V := by
    rw [lact_tensor, whiskerLeft_lact, hV]
  rw [← Category.assoc, closed_comp_cup, Category.assoc, h2, ← MonoidalCategory.whiskerLeft_comp_assoc]

/-- **The cut of the right closure is the right closure of the cut arrow.** -/
theorem cut_closureRight {V Y : C} (w : 𝟙_ C ⟶ V ⊗ V) (w' : V ⊗ V ⟶ Y) (o : 𝟙_ C ⟶ 𝟙_ C) (g : V ⟶ V) :
    o ≫ w ≫ (g ▷ V) ≫ w' = w ≫ ((lact o V ≫ g) ▷ V) ≫ w' := by
  rw [← Category.assoc, closed_comp_cup, Category.assoc, lact_tensor, ← MonoidalCategory.comp_whiskerRight_assoc]

end Cuts

/-! ### The flat closures on the corner of a central projection -/

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- A bimodule as the one letter of a balanced word category. -/
abbrev oneLetter (V : BimCat F) : Unit → BimCat F := fun _ => V

/-- The flat reading of an arrow between the empty word and itself is its matrix. -/
theorem bflat_oneLetter_unit {V : BimCat F} (z : 𝟙_ (BalObj (oneLetter V)) ⟶ 𝟙_ (BalObj (oneLetter V))) :
    bflat z = mat (BalObj.hom z) := by
  show (1 : Matrix (Fin F.k) (Fin F.k) ℂ) * mat (BalObj.hom z) * (1 : Matrix (Fin F.k) (Fin F.k) ℂ)ᴴ = _
  rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- The flat reading of a point of the letter is its matrix. -/
theorem bflat_oneLetter_point {V : BimCat F} (z : 𝟙_ (BalObj (oneLetter V)) ⟶ letterObj (oneLetter V) ()) :
    bflat z = mat (BalObj.hom z) := by
  show (1 : Matrix V.bim.ι V.bim.ι ℂ) * mat (BalObj.hom z) * (1 : Matrix (Fin F.k) (Fin F.k) ℂ)ᴴ = _
  rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- **A nonzero self-adjoint idempotent closed arrow of the bimodules reads as a nonzero number against `1_K`**: the
number is the squared norm of its image of `1_K`, and an arrow of the regular bimodule vanishing on `1_K` vanishes. -/
theorem refOne_corner_ne_zero {o : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)} (hidem : o ≫ o = o)
    (hsa : (bimMonoidalDagger (F := F)).adjoint o = o) (ho : o ≠ 0) :
    ((refOne F)ᴴ * mat o * refOne F) () () ≠ 0 := by
  intro h0
  apply ho
  have e1 : mat o * mat o = mat o := congrArg mat hidem
  have e2 : (mat o)ᴴ = mat o := congrArg mat hsa
  have hm : mat o = (mat o)ᴴ * mat o := by rw [e2, e1]
  have hvv : (mat o * refOne F)ᴴ * (mat o * refOne F) = 0 := by
    ext i j
    have e : ((mat o * refOne F)ᴴ * (mat o * refOne F)) () () = ((refOne F)ᴴ * mat o * refOne F) () () := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (mat o)ᴴ, ← hm, Matrix.mul_assoc]
    cases i
    cases j
    rw [e, h0]
    rfl
  have hv0 : mat o * refOne F = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hvv
  apply mat_injective
  ext r j
  have hcol : mat o * refCoords F (F.b j) = 0 := by
    have hl : mat o * (unitObj F).bim.left (F.b j) = (unitObj F).bim.left (F.b j) * mat o := o.left_comm (F.b j)
    rw [← FlatFrobeniusData.left_refOne (F := F) (F.b j), ← Matrix.mul_assoc, hl, Matrix.mul_assoc, hv0,
      Matrix.mul_zero]
  have hent : (mat o * refCoords F (F.b j)) r () = mat o r j := by
    simp only [Matrix.mul_apply, refCoords, Matrix.of_apply, F.orthonormal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← hent, hcol]
  rfl

/-- **The two closures of a standard cup cut by a central projection agree when they are multiples of it**
(Lemma 15.17, read in the flat coordinates of the bimodule against `1_K`): for a special dagger
Frobenius algebra on `V` with a standard flat unit, a nonzero self-adjoint idempotent closed arrow `o` acting equally
on both sides of `V`, and an arrow `g` of `V`, if the left and right closures of `g` on the cup `η m^*`, cut by `o`,
are `c • o` and `c' • o`, then `c = c'`. -/
theorem cornerClosures_eq_of_flatStandard {V : BimCat F} (mul : V ⊗ V ⟶ V) (unit : 𝟙_ (BimCat F) ⟶ V)
    (hassoc : (mul ▷ V) ≫ mul = (α_ V V V).hom ≫ (V ◁ mul) ≫ mul)
    (hunitL : (λ_ V).inv ≫ (unit ▷ V) ≫ mul = 𝟙 V)
    (hunitR : (ρ_ V).inv ≫ (V ◁ unit) ≫ mul = 𝟙 V)
    (hsp : (bimMonoidalDagger (F := F)).adjoint mul ≫ mul = 𝟙 V)
    (hfrob : (V ◁ (bimMonoidalDagger (F := F)).adjoint mul) ≫ (α_ V V V).inv ≫ (mul ▷ V) =
      mul ≫ (bimMonoidalDagger (F := F)).adjoint mul)
    (hstd : FlatStandard unit) {o : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)} (hidem : o ≫ o = o)
    (hsa : (bimMonoidalDagger (F := F)).adjoint o = o) (ho : o ≠ 0) (hV : lact o V = ract o V) (g : V ⟶ V)
    {c c' : ℂ}
    (hc : o ≫ (unit ≫ (bimMonoidalDagger (F := F)).adjoint mul) ≫ (V ◁ g) ≫
      (bimMonoidalDagger (F := F)).adjoint (unit ≫ (bimMonoidalDagger (F := F)).adjoint mul) = c • o)
    (hc' : o ≫ (unit ≫ (bimMonoidalDagger (F := F)).adjoint mul) ≫ (g ▷ V) ≫
      (bimMonoidalDagger (F := F)).adjoint (unit ≫ (bimMonoidalDagger (F := F)).adjoint mul) = c' • o) :
    c = c' := by
  -- the algebra as a letter of the balanced word category over one letter
  let mulB : letterObj (oneLetter V) () ⊗ letterObj (oneLetter V) () ⟶ letterObj (oneLetter V) () := mul
  let unitB : 𝟙_ (BalObj (oneLetter V)) ⟶ letterObj (oneLetter V) () := unit
  have laws : SpecialDaggerFrobeniusMatrix (bflat mulB) (bflat unitB * refOne F) 1 :=
    (FlatFrobeniusData.ofLaws mulB unitB hassoc hunitL hunitR hsp hfrob).specialDaggerFrobenius
  have hstd' : ((bflat unitB * refOne F)ᴴ * (bflat unitB * refOne F)) () () =
      Fintype.card (oneLetter V ()).bim.ι := by
    rw [bflat_oneLetter_point]
    exact hstd
  have hsym := flatCup_symm laws hstd'
  -- the two flat closures of the cut arrow agree
  let gB : letterObj (oneLetter V) () ⟶ letterObj (oneLetter V) () := (lact o V ≫ g : V ⟶ V)
  have hL : (refOne F)ᴴ * mat ((unit ≫ (bimMonoidalDagger (F := F)).adjoint mul) ≫ (V ◁ (lact o V ≫ g)) ≫
      (bimMonoidalDagger (F := F)).adjoint (unit ≫ (bimMonoidalDagger (F := F)).adjoint mul)) * refOne F =
      ((bflat mulB)ᴴ * (bflat unitB * refOne F))ᴴ * ((1 : Matrix V.bim.ι V.bim.ι ℂ) ⊗ₖ bflat gB) *
        ((bflat mulB)ᴴ * (bflat unitB * refOne F)) := by
    have h := refOne_closureLeft mulB unitB gB
    rw [bflat_oneLetter_unit] at h
    exact h
  have hR : (refOne F)ᴴ * mat ((unit ≫ (bimMonoidalDagger (F := F)).adjoint mul) ≫ ((lact o V ≫ g) ▷ V) ≫
      (bimMonoidalDagger (F := F)).adjoint (unit ≫ (bimMonoidalDagger (F := F)).adjoint mul)) * refOne F =
      ((bflat mulB)ᴴ * (bflat unitB * refOne F))ᴴ * (bflat gB ⊗ₖ (1 : Matrix V.bim.ι V.bim.ι ℂ)) *
        ((bflat mulB)ᴴ * (bflat unitB * refOne F)) := by
    have h := refOne_closureRight mulB unitB gB
    rw [bflat_oneLetter_unit] at h
    exact h
  have hq := quadratic_kron_symm ((bflat mulB)ᴴ * (bflat unitB * refOne F)) hsym (bflat gB)
  have eL := cut_closureLeft (unit ≫ (bimMonoidalDagger (F := F)).adjoint mul)
    ((bimMonoidalDagger (F := F)).adjoint (unit ≫ (bimMonoidalDagger (F := F)).adjoint mul)) hV g
  have eR := cut_closureRight (unit ≫ (bimMonoidalDagger (F := F)).adjoint mul)
    ((bimMonoidalDagger (F := F)).adjoint (unit ≫ (bimMonoidalDagger (F := F)).adjoint mul)) o g
  have key : ((refOne F)ᴴ * mat (c • o) * refOne F) () () = ((refOne F)ᴴ * mat (c' • o) * refOne F) () () := by
    rw [← hc, ← hc', eL, eR, hL, hR, hq]
  have hsm : ∀ s : ℂ, ((refOne F)ᴴ * mat (s • o) * refOne F) () () = s * ((refOne F)ᴴ * mat o * refOne F) () () := by
    intro s
    change ((refOne F)ᴴ * (s • mat o) * refOne F) () () = _
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  rw [hsm, hsm] at key
  exact mul_right_cancel₀ (refOne_corner_ne_zero hidem hsa ho) key

end SymPlGH.Evaluation.Odd.Fine
