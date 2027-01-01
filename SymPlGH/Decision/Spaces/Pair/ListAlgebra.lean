module

public import SymPlGH.Decision.Spaces.Pair.ListCoords
public import SymPlGH.Evaluation.Symmetric.FrobeniusTrace

/-!
# The algebra of a letter on the full range of its word

See Lemma 43.6 (the central letters and the ranges of their words) and Lemma 13.19 (in the symmetric
calculus each product is commutative since `RΔ = Δ`. The cup is symmetric), and Lemma 15.17 (the
fibre reads the symmetry as the super flip).

For a realization `L` of the lists of letters (`ListRealization`):

* the tensor product of two maps of lists is read on the concatenations (`ListRealization.tens`), and its lift is the
  tensor product of the lifts between the identifications `cT` (`lift_tens`, `whiskerRight_cT`, `whiskerLeft_cT`);
  the crossing of two lists (`ListRealization.cross`), the cabled half-braidings read on the concatenations, lifts to
  the symmetry of the ranges (`lift_cross`);
* a product `μ : [a] ++ [a] → [a]` and a unit `η : [] → [a]` of a letter give a product and a unit on the full range
  of the word of the letter (`rangeMul`, `rangeUnit`); associativity, the unit laws, specialness, the Frobenius law and
  braided commutativity pass to the range (`rangeMul_assoc`, `rangeUnit_left`, `rangeUnit_right`, `rangeMul_special`,
  `rangeMul_frob`, `rangeMul_comm`);
* the Frobenius cup of a braided commutative product is exchanged by the symmetry
  (`frobeniusCup_braiding_of_comm`);
* in a unitary super fibre the crossing of two letters is read as the super flip between the coordinates of the
  letters (`ListRealization.psi_cross`, `ListRealization.Phi_cross`), and the coordinates of a one-letter word are
  those of the letter (`ListRealization.Wword_single`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents Matrix
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Evaluation.Symmetric OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Detectors.Retracts (wordRange)
open scoped Kronecker

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

/-! ### Symmetric Frobenius cups -/

section Closure

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [Linear ℂ S]
  [MonoidalPreadditive S] [MonoidalLinear ℂ S] (e : MonoidalDagger S)

/-- **The Frobenius cup of a braided commutative product is exchanged by the symmetry.** -/
theorem frobeniusCup_braiding_of_comm (hu : ∀ X Y : S, e.adjoint (β_ X Y).hom = (β_ X Y).inv) {X : S}
    {m : X ⊗ X ⟶ X} (η : 𝟙_ S ⟶ X) (hc : (β_ X X).hom ≫ m = m) :
    frobeniusCup e m η ≫ (β_ X X).hom = frobeniusCup e m η := by
  have hm : e.adjoint m ≫ (β_ X X).hom = e.adjoint m := by
    have h := congrArg e.adjoint hc
    rw [e.adjoint_comp, hu] at h
    calc e.adjoint m ≫ (β_ X X).hom = (e.adjoint m ≫ (β_ X X).inv) ≫ (β_ X X).hom := by rw [h]
      _ = e.adjoint m := by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [frobeniusCup, Category.assoc, hm]

end Closure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {D : Λ → C} {d : MonoidalDagger C}

namespace ListRealization

variable (L : ListRealization D)

/-! ### Tensor products and crossings of maps of lists -/

/-- **The tensor product of maps of lists**, read on the concatenations. -/
def tens {U V U' V' : List Λ} (f : L.obj U ⟶ L.obj V) (g : L.obj U' ⟶ L.obj V') :
    L.obj (U ++ U') ⟶ L.obj (V ++ V') :=
  eqToHom (L.obj_append U U').symm ≫ (f ⊗ₘ g) ≫ eqToHom (L.obj_append V V')

/-- The object of a concatenation is the tensor product of the readings of the two words. -/
theorem obj_append_eq (U W : List Λ) : L.obj (U ++ W) = real D (treeOf U) ⊗ real D (treeOf W) :=
  (L.real_treeOf (U ++ W)).symm.trans (L.real_tensor_treeOf U W).symm

variable (Z : CentralLetters D d)

/-- **The crossing of two lists**: the cabled half-braidings of the word of the first past the reading of the
second, read on the concatenations. -/
def cross (U W : List Λ) : L.obj (U ++ W) ⟶ L.obj (W ++ U) :=
  eqToHom (L.obj_append_eq U W) ≫ Z.crossing (treeOf U) (real D (treeOf W)) ≫ eqToHom (L.obj_append_eq W U).symm

/-- The lift of a tensor of list maps is the tensor of the lifts conjugated by the tensor
    identifications. -/
theorem lift_tens {U V U' V' : List Λ} (f : L.obj U ⟶ L.obj V) (g : L.obj U' ⟶ L.obj V') :
    L.lift Z (L.tens f g) = L.cTinv Z U U' ≫ (L.lift Z f ⊗ₘ L.lift Z g) ≫ L.cT Z V V' :=
  L.lift_tensor Z f g

/-- The list comparison is natural for right whiskering. -/
theorem whiskerRight_cT {U V : List Λ} (f : L.obj U ⟶ L.obj V) (W : List Λ) :
    (L.lift Z f ▷ wordRange Z (treeOf W)) ≫ L.cT Z V W = L.cT Z U W ≫ L.lift Z (L.tens f (𝟙 (L.obj W))) := by
  rw [lift_tens, L.lift_id Z, MonoidalCategory.tensorHom_id, ← Category.assoc, cT_cTinv, Category.id_comp]

/-- The list comparison is natural for left whiskering. -/
theorem whiskerLeft_cT (W : List Λ) {U V : List Λ} (f : L.obj U ⟶ L.obj V) :
    (wordRange Z (treeOf W) ◁ L.lift Z f) ≫ L.cT Z W V = L.cT Z W U ≫ L.lift Z (L.tens (𝟙 (L.obj W)) f) := by
  rw [lift_tens, L.lift_id Z, MonoidalCategory.id_tensorHom, ← Category.assoc, cT_cTinv, Category.id_comp]

/-- **The crossing of two lists lifts to the symmetry of the ranges.** -/
theorem lift_cross (U W : List Λ) :
    L.lift Z (L.cross Z U W) =
      L.cTinv Z U W ≫ (β_ (wordRange Z (treeOf U)) (wordRange Z (treeOf W))).hom ≫ L.cT Z W U := by
  apply ext_und
  show eqToHom (L.real_treeOf (U ++ W)) ≫ (eqToHom (L.obj_append_eq U W) ≫
      Z.crossing (treeOf U) (real D (treeOf W)) ≫ eqToHom (L.obj_append_eq W U).symm) ≫
        eqToHom (L.real_treeOf (W ++ U)).symm =
    eqToHom (L.real_tensor_treeOf U W).symm ≫ ((𝟙 _ ⊗ₘ 𝟙 _) ≫ Z.crossing (treeOf U) (real D (treeOf W))) ≫
      eqToHom (L.real_tensor_treeOf W U)
  rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- **The identification for the empty word on the right of a letter is the right unitor**, when the right unitors
are identifications of equal objects. -/
theorem cT_single_nil (hρ : ∀ X : C, ∃ h : X ⊗ 𝟙_ C = X, (ρ_ X).hom = eqToHom h) (a : Λ) :
    L.cT Z [a] [] = (ρ_ (wordRange Z (treeOf [a]))).hom := by
  apply ext_und
  obtain ⟨h, e⟩ := hρ (real D (treeOf [a]))
  show eqToHom (L.real_tensor_treeOf [a] []) = (𝟙 _ ⊗ₘ 𝟙 _) ≫ (ρ_ (real D (treeOf [a]))).hom
  rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, e]
  rfl

/-! ### The algebra of a letter on the full range of its word -/

section LetterAlgebra

variable {a : Λ}

/-- **The product of a letter algebra** on the full range of the word of the letter. -/
def rangeMul (mul : L.obj ([a] ++ [a]) ⟶ L.obj [a]) :
    wordRange Z (treeOf [a]) ⊗ wordRange Z (treeOf [a]) ⟶ wordRange Z (treeOf [a]) :=
  L.cT Z [a] [a] ≫ L.lift Z mul

/-- **The unit of a letter algebra** on the full range of the word of the letter. -/
def rangeUnit (unit : L.obj [] ⟶ L.obj [a]) : 𝟙_ (CentralRanges Z) ⟶ wordRange Z (treeOf [a]) :=
  L.lift Z unit

variable {mul : L.obj ([a] ++ [a]) ⟶ L.obj [a]} {unit : L.obj [] ⟶ L.obj [a]}

/-- **Associativity on the range.** -/
theorem rangeMul_assoc (h : L.tens mul (𝟙 (L.obj [a])) ≫ mul = L.tens (𝟙 (L.obj [a])) mul ≫ mul) :
    (L.rangeMul Z mul ▷ wordRange Z (treeOf [a])) ≫ L.rangeMul Z mul =
      (α_ _ _ _).hom ≫ (wordRange Z (treeOf [a]) ◁ L.rangeMul Z mul) ≫ L.rangeMul Z mul := by
  have hl := L.whiskerRight_cT Z mul [a]
  have hr := L.whiskerLeft_cT Z [a] mul
  have hc := L.assoc_cT Z a [a] [a]
  unfold rangeMul
  rw [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
    ← Category.assoc (L.lift Z mul ▷ _), hl, Category.assoc, ← L.lift_comp, ← Category.assoc (_ ◁ L.lift Z mul), hr,
    Category.assoc, ← L.lift_comp, h, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [Category.assoc]
  exact hc.symm

/-- **The left unit law on the range.** -/
theorem rangeUnit_left (h : L.tens unit (𝟙 (L.obj [a])) ≫ mul = 𝟙 _) :
    (λ_ (wordRange Z (treeOf [a]))).inv ≫ (L.rangeUnit Z unit ▷ wordRange Z (treeOf [a])) ≫ L.rangeMul Z mul =
      𝟙 _ := by
  have hm : L.lift Z (L.tens unit (𝟙 (L.obj [a]))) ≫ L.lift Z mul = 𝟙 _ := by
    rw [← L.lift_comp, h, L.lift_id]
  have key : (L.lift Z unit ▷ wordRange Z (treeOf [a])) ≫ L.cT Z [a] [a] ≫ L.lift Z mul = L.cT Z [] [a] := by
    rw [← Category.assoc, L.whiskerRight_cT, Category.assoc, hm, Category.comp_id]
  have key' : (L.rangeUnit Z unit ▷ wordRange Z (treeOf [a])) ≫ L.rangeMul Z mul =
      (λ_ (wordRange Z (treeOf [a]))).hom := key.trans (L.cT_nil_left Z [a])
  rw [key', Iso.inv_hom_id]

/-- **The right unit law on the range**, when the right unitors are identifications of equal objects. -/
theorem rangeUnit_right (hρ : ∀ X : C, ∃ h : X ⊗ 𝟙_ C = X, (ρ_ X).hom = eqToHom h)
    (h : L.tens (𝟙 (L.obj [a])) unit ≫ mul = 𝟙 _) :
    (ρ_ (wordRange Z (treeOf [a]))).inv ≫ (wordRange Z (treeOf [a]) ◁ L.rangeUnit Z unit) ≫ L.rangeMul Z mul =
      𝟙 _ := by
  have hm : L.lift Z (L.tens (𝟙 (L.obj [a])) unit) ≫ L.lift Z mul = 𝟙 _ := by
    rw [← L.lift_comp, h, L.lift_id]
  have key : (wordRange Z (treeOf [a]) ◁ L.lift Z unit) ≫ L.cT Z [a] [a] ≫ L.lift Z mul = L.cT Z [a] [] := by
    rw [← Category.assoc, L.whiskerLeft_cT, Category.assoc, hm, Category.comp_id]
  have key' : (wordRange Z (treeOf [a]) ◁ L.rangeUnit Z unit) ≫ L.rangeMul Z mul =
      (ρ_ (wordRange Z (treeOf [a]))).hom := key.trans (L.cT_single_nil Z hρ a)
  rw [key', Iso.inv_hom_id]

/-- **Specialness on the range.** -/
theorem rangeMul_special (h : d.adjoint mul ≫ mul = 𝟙 _) :
    (DaggerKaroubi.monoidalDagger (centralDagger Z)).adjoint (L.rangeMul Z mul) ≫ L.rangeMul Z mul = 𝟙 _ := by
  unfold rangeMul
  rw [(DaggerKaroubi.monoidalDagger (centralDagger Z)).adjoint_comp, L.adjoint_cT, ← L.lift_adjoint, Category.assoc,
    ← Category.assoc (L.cTinv Z [a] [a]), cTinv_cT, Category.id_comp, ← L.lift_comp, h, L.lift_id]

/-- **The Frobenius law on the range.** -/
theorem rangeMul_frob
    (h : L.tens (𝟙 (L.obj [a])) (d.adjoint mul) ≫ L.tens (U := [a] ++ [a]) (U' := [a]) mul (𝟙 (L.obj [a])) =
      mul ≫ d.adjoint mul) :
    (wordRange Z (treeOf [a]) ◁ (DaggerKaroubi.monoidalDagger (centralDagger Z)).adjoint (L.rangeMul Z mul)) ≫
        (α_ _ _ _).inv ≫ (L.rangeMul Z mul ▷ wordRange Z (treeOf [a])) =
      L.rangeMul Z mul ≫ (DaggerKaroubi.monoidalDagger (centralDagger Z)).adjoint (L.rangeMul Z mul) := by
  have hadj : (DaggerKaroubi.monoidalDagger (centralDagger Z)).adjoint (L.rangeMul Z mul) =
      L.lift Z (d.adjoint mul) ≫ L.cTinv Z [a] [a] := by
    unfold rangeMul
    rw [(DaggerKaroubi.monoidalDagger (centralDagger Z)).adjoint_comp, L.adjoint_cT, ← L.lift_adjoint]
  have hc := L.assoc_cT Z a [a] [a]
  have hmid : (wordRange Z (treeOf [a]) ◁ L.cTinv Z [a] [a]) ≫ (α_ _ _ _).inv ≫
      (L.cT Z [a] [a] ▷ wordRange Z (treeOf [a])) = L.cT Z [a] ([a] ++ [a]) ≫ L.cTinv Z ([a] ++ [a]) [a] := by
    calc (wordRange Z (treeOf [a]) ◁ L.cTinv Z [a] [a]) ≫ (α_ _ _ _).inv ≫
          (L.cT Z [a] [a] ▷ wordRange Z (treeOf [a]))
        = (wordRange Z (treeOf [a]) ◁ L.cTinv Z [a] [a]) ≫ (α_ _ _ _).inv ≫
            ((L.cT Z [a] [a] ▷ wordRange Z (treeOf [a])) ≫ L.cT Z ([a] ++ [a]) [a]) ≫
              L.cTinv Z ([a] ++ [a]) [a] := by
          rw [Category.assoc (L.cT Z [a] [a] ▷ wordRange Z (treeOf [a])), cT_cTinv, Category.comp_id]
      _ = (wordRange Z (treeOf [a]) ◁ (L.cTinv Z [a] [a] ≫ L.cT Z [a] [a])) ≫ L.cT Z [a] ([a] ++ [a]) ≫
            L.cTinv Z ([a] ++ [a]) [a] := by
          rw [← hc]
          simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp]
      _ = L.cT Z [a] ([a] ++ [a]) ≫ L.cTinv Z ([a] ++ [a]) [a] := by
          rw [cTinv_cT, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hl : (wordRange Z (treeOf [a]) ◁ L.lift Z (d.adjoint mul)) ≫ L.cT Z [a] ([a] ++ [a]) =
      L.cT Z [a] [a] ≫ L.lift Z (L.tens (𝟙 (L.obj [a])) (d.adjoint mul)) := L.whiskerLeft_cT Z [a] (d.adjoint mul)
  have hr : L.cTinv Z ([a] ++ [a]) [a] ≫ (L.lift Z mul ▷ wordRange Z (treeOf [a])) =
      L.lift Z (L.tens (U := [a] ++ [a]) (U' := [a]) mul (𝟙 (L.obj [a]))) ≫ L.cTinv Z [a] [a] := by
    calc L.cTinv Z ([a] ++ [a]) [a] ≫ (L.lift Z mul ▷ wordRange Z (treeOf [a]))
        = L.cTinv Z ([a] ++ [a]) [a] ≫ ((L.lift Z mul ▷ wordRange Z (treeOf [a])) ≫ L.cT Z [a] [a]) ≫
            L.cTinv Z [a] [a] := by
          rw [Category.assoc (L.lift Z mul ▷ wordRange Z (treeOf [a])), cT_cTinv, Category.comp_id]
      _ = L.lift Z (L.tens (U := [a] ++ [a]) (U' := [a]) mul (𝟙 (L.obj [a]))) ≫ L.cTinv Z [a] [a] := by
          rw [L.whiskerRight_cT]
          simp only [Category.assoc]
          rw [← Category.assoc (L.cTinv Z ([a] ++ [a]) [a]), cTinv_cT, Category.id_comp]
  have hm : L.lift Z (L.tens (𝟙 (L.obj [a])) (d.adjoint mul)) ≫
      L.lift Z (L.tens (U := [a] ++ [a]) (U' := [a]) mul (𝟙 (L.obj [a]))) =
        L.lift Z mul ≫ L.lift Z (d.adjoint mul) := by
    rw [← L.lift_comp, h, L.lift_comp]
  rw [hadj]
  calc (wordRange Z (treeOf [a]) ◁ (L.lift Z (d.adjoint mul) ≫ L.cTinv Z [a] [a])) ≫ (α_ _ _ _).inv ≫
        (L.rangeMul Z mul ▷ wordRange Z (treeOf [a]))
      = (wordRange Z (treeOf [a]) ◁ L.lift Z (d.adjoint mul)) ≫
          ((wordRange Z (treeOf [a]) ◁ L.cTinv Z [a] [a]) ≫ (α_ _ _ _).inv ≫
            (L.cT Z [a] [a] ▷ wordRange Z (treeOf [a]))) ≫ (L.lift Z mul ▷ wordRange Z (treeOf [a])) := by
        rw [rangeMul, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight]
        simp only [Category.assoc]
    _ = ((wordRange Z (treeOf [a]) ◁ L.lift Z (d.adjoint mul)) ≫ L.cT Z [a] ([a] ++ [a])) ≫
          L.cTinv Z ([a] ++ [a]) [a] ≫ (L.lift Z mul ▷ wordRange Z (treeOf [a])) := by
        rw [hmid]
        simp only [Category.assoc]
    _ = L.cT Z [a] [a] ≫ (L.lift Z (L.tens (𝟙 (L.obj [a])) (d.adjoint mul)) ≫
          L.lift Z (L.tens (U := [a] ++ [a]) (U' := [a]) mul (𝟙 (L.obj [a])))) ≫ L.cTinv Z [a] [a] := by
        rw [hl, hr]
        simp only [Category.assoc]
    _ = L.rangeMul Z mul ≫ L.lift Z (d.adjoint mul) ≫ L.cTinv Z [a] [a] := by
        rw [hm, rangeMul]
        simp only [Category.assoc]

/-- **Braided commutativity on the range.** -/
theorem rangeMul_comm (h : L.cross Z [a] [a] ≫ mul = mul) :
    (β_ (wordRange Z (treeOf [a])) (wordRange Z (treeOf [a]))).hom ≫ L.rangeMul Z mul = L.rangeMul Z mul := by
  have e : L.lift Z (L.cross Z [a] [a]) ≫ L.lift Z mul = L.lift Z mul := by rw [← L.lift_comp, h]
  rw [L.lift_cross] at e
  unfold rangeMul
  calc (β_ _ _).hom ≫ L.cT Z [a] [a] ≫ L.lift Z mul
      = L.cT Z [a] [a] ≫ (L.cTinv Z [a] [a] ≫ (β_ _ _).hom ≫ L.cT Z [a] [a]) ≫ L.lift Z mul := by
        simp only [Category.assoc]
        rw [← Category.assoc (L.cT Z [a] [a]) (L.cTinv Z [a] [a]), cT_cTinv, Category.id_comp]
    _ = L.cT Z [a] [a] ≫ L.lift Z mul := by rw [e]

end LetterAlgebra

/-! ### The crossing of two letters in coordinates -/

section Reading

variable {Z} (ω : UnitarySuperFibre (CentralRanges Z) (DaggerKaroubi.monoidalDagger (centralDagger Z)))

/-- **The reading of the crossing of two letters** is the super flip conjugated by the identifications. -/
theorem psi_cross (a c : Λ) :
    L.psi ω (L.cross Z [a] [c]) = L.Kmat ω [c] [a] *
      superFlipFin (ω.γ (wordRange Z (treeOf [a]))) (ω.γ (wordRange Z (treeOf [c]))) * (L.Kmat ω [a] [c])ᴴ := by
  rw [psi, lift_cross, ω.map_comp, ω.map_comp, ← adjoint_cT, ω.map_adjoint]
  have hb : ω.map (β_ (wordRange Z (treeOf [a])) (wordRange Z (treeOf [c]))).hom =
      ω.J (wordRange Z (treeOf [c])) (wordRange Z (treeOf [a])) *
        superFlipFin (ω.γ (wordRange Z (treeOf [a]))) (ω.γ (wordRange Z (treeOf [c]))) *
          (ω.J (wordRange Z (treeOf [a])) (wordRange Z (treeOf [c])))ᴴ := by
    rw [← ω.braiding, Matrix.mul_assoc, (ω.j_unitary _ _).2, Matrix.mul_one]
  rw [hb]
  unfold Kmat
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The tensor matrix of a one-letter list and the empty list is a permutation matrix. -/
theorem Kmat_single_nil (hρ : ∀ X : C, ∃ h : X ⊗ 𝟙_ C = X, (ρ_ X).hom = eqToHom h) (a : Λ) :
    L.Kmat ω [a] [] = ofEquiv ((Equiv.prodCongr (Equiv.refl _) (finCongr (nn_nil ω))).trans
      (Equiv.prodUnique (Fin (nn ω [a])) (Fin 1))) := by
  rw [Kmat, L.cT_single_nil Z hρ]
  exact ω.j_unitRight (wordRange Z (treeOf [a]))

variable {S : Λ → Type} [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)] (K : WordCoordinates S)
  {Wa : ∀ a : Λ, Matrix (S a) (Fin (nn ω [a])) ℂ}

/-- **The coordinates of a one-letter word** are those of the letter. -/
theorem Wword_single (hρ : ∀ X : C, ∃ h : X ⊗ 𝟙_ C = X, (ρ_ X).hom = eqToHom h) (a : Λ) :
    L.Wword ω K Wa [a] = (Wa a).submatrix (fun w => (K.cons a [] w).1) id := by
  change (Wa a ⊗ₖ L.Wword ω K Wa []).submatrix (K.cons a []) id * (L.Kmat ω [a] [])ᴴ = _
  rw [L.Kmat_single_nil ω hρ, ofEquiv_adj, mul_ofEquiv]
  ext w j
  simp [Wword, Wnil]

/-- **The coordinate reading of the crossing of two letters** is the super flip between the coordinates of the
letters. -/
theorem Phi_cross (a c : Λ) :
    L.Phi ω K Wa (L.cross Z [a] [c]) =
      (Wa c ⊗ₖ L.Wword ω K Wa [a]).submatrix (K.cons c [a]) id *
        superFlipFin (ω.γ (wordRange Z (treeOf [a]))) (ω.γ (wordRange Z (treeOf [c]))) *
          ((Wa a ⊗ₖ L.Wword ω K Wa [c]).submatrix (K.cons a [c]) id)ᴴ := by
  have hc : L.Wword ω K Wa ([c] ++ [a]) =
      (Wa c ⊗ₖ L.Wword ω K Wa [a]).submatrix (K.cons c [a]) id * (L.Kmat ω [c] [a])ᴴ := rfl
  have ha : L.Wword ω K Wa ([a] ++ [c]) =
      (Wa a ⊗ₖ L.Wword ω K Wa [c]).submatrix (K.cons a [c]) id * (L.Kmat ω [a] [c])ᴴ := rfl
  have k1 := (L.Kmat_unitary ω [c] [a]).1
  have k2 := (L.Kmat_unitary ω [a] [c]).1
  rw [Phi, psi_cross, hc, ha, conjTranspose_mul, conjTranspose_conjTranspose]
  calc (Wa c ⊗ₖ L.Wword ω K Wa [a]).submatrix (K.cons c [a]) id * (L.Kmat ω [c] [a])ᴴ *
        (L.Kmat ω [c] [a] * superFlipFin (ω.γ (wordRange Z (treeOf [a]))) (ω.γ (wordRange Z (treeOf [c]))) *
          (L.Kmat ω [a] [c])ᴴ) * (L.Kmat ω [a] [c] * ((Wa a ⊗ₖ L.Wword ω K Wa [c]).submatrix (K.cons a [c]) id)ᴴ)
      = (Wa c ⊗ₖ L.Wword ω K Wa [a]).submatrix (K.cons c [a]) id * ((L.Kmat ω [c] [a])ᴴ * L.Kmat ω [c] [a]) *
          superFlipFin (ω.γ (wordRange Z (treeOf [a]))) (ω.γ (wordRange Z (treeOf [c]))) *
            ((L.Kmat ω [a] [c])ᴴ * L.Kmat ω [a] [c]) *
              ((Wa a ⊗ₖ L.Wword ω K Wa [c]).submatrix (K.cons a [c]) id)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [k1, k2, Matrix.mul_one, Matrix.mul_one]

end Reading

end ListRealization

end SymPlGH.Decision.Spaces.Pair
