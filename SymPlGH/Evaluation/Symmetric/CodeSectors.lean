module

public import SymPlGH.Evaluation.Symmetric.GradeAssembly
public import SymPlGH.Evaluation.Symmetric.CodeData

/-!
# The sectors of the literal code category are neutral

See Lemmas 17.6 and 17.16 (the code lies in total grade one).

In the literal words of the code category the bend of the copairing `μ† ∘ η` with the ordinary cap
reads the identity matrix from the conjugate letter to the code letter (`read_barToCode`), so the
two letters are isomorphic (`codeBarIso`). Every object is a retract of the word of its idempotent, a
word is the tensor product of its letters, and the central functor is monoidal; so all code
sectors are neutral for the total-grade projectors once the code is (`sector_neutral`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.CompactOpening SymPlGH.ComplexDagger
open OrderedCoordinateMatrix
open scoped Matrix Kronecker

variable {n : ℕ} {x₀ : Fin n}

local notation "CA" => ordinary n (CodeGen n) (codeGenRead x₀)

/-- The coordinate product of the code letter in the literal words. -/
def codeMulObj : (⟨.letter true⟩ ⊗ ⟨.letter true⟩ : Obj CA) ⟶ ⟨.letter true⟩ :=
  Obj.ofMem _ ((ordinary n (CodeGen n) (codeGenRead x₀)).read_mem (.gen (Std.given CodeGen.mul)))

/-- The unit of the code letter in the literal words. -/
def codeUnitObj : 𝟙_ (Obj CA) ⟶ ⟨.letter true⟩ :=
  Obj.ofMem _ ((ordinary n (CodeGen n) (codeGenRead x₀)).read_mem (.gen (Std.given CodeGen.unit)))

/-- The ordinary cap of the code letter with its conjugate. -/
def codeEvObj : (⟨.letter true⟩ ⊗ ⟨.letter false⟩ : Obj CA) ⟶ 𝟙_ (Obj CA) :=
  Obj.ofMem _ ((ordinary n (CodeGen n) (codeGenRead x₀)).read_mem (.gen (Std.ev false)))

/-- The bend of the copairing `μ† ∘ η` carries the conjugate letter to the code letter. -/
def barToCode : (⟨.letter false⟩ : Obj CA) ⟶ ⟨.letter true⟩ :=
  (λ_ _).inv ≫ ((codeUnitObj ≫ Obj.adjoint codeMulObj) ▷ _) ≫ (α_ _ _ _).hom ≫
    (_ ◁ codeEvObj) ≫ (ρ_ _).hom

/-- The reading of the map from the bar word to the code word is the identity. -/
theorem read_barToCode : Obj.read (barToCode (x₀ := x₀)) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have e : Obj.read (barToCode (x₀ := x₀)) =
      ofEquiv (Equiv.prodUnique (Fin n) Unit) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
          (Matrix.of fun (_ : Unit) (p : Fin n × Fin n) => if p.1 = p.2 then (1 : ℂ) else 0)) *
        ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) *
        (((Matrix.of fun (i : Fin n) (p : Fin n × Fin n) => if p.1 = i ∧ p.2 = i then (1 : ℂ) else 0)ᴴ *
            (Matrix.of fun (_ : Fin n) (_ : Unit) => (1 : ℂ))) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        ofEquiv (Equiv.uniqueProd (Fin n) Unit).symm := by
    simp only [barToCode, Obj.read_comp, Obj.read_leftUnitor_inv]
    rfl
  rw [e]
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb])
    (fun h => absurd (Finset.mem_univ i) h)]
  by_cases h : i = j
  · subst h
    simp [Finset.filter_eq]
  · have hc : (Finset.univ.filter fun x : Fin n => i = x ∧ j = x) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x _ hx => h (hx.1.trans hx.2.symm)
    simp [h, hc]

/-- A literal word as an object of the literal code category. -/
def codeWordObject (W : Word Bool) : CodeCategory n x₀ :=
  ⟨(toKaroubi _).obj ⟨W⟩, (Obj.complexDagger _).adjoint_id _⟩

/-- A literal map between two words as a map of the literal code category. -/
def codeWordMap {X Y : Word Bool} (f : (⟨X⟩ : Obj CA) ⟶ ⟨Y⟩) :
    codeWordObject (x₀ := x₀) X ⟶ codeWordObject Y :=
  ObjectProperty.homMk ((toKaroubi _).map f)

/-- The code word map preserves composition. -/
theorem codeWordMap_comp {X Y Z : Word Bool} (f : (⟨X⟩ : Obj CA) ⟶ ⟨Y⟩) (g : (⟨Y⟩ : Obj CA) ⟶ ⟨Z⟩) :
    codeWordMap (f ≫ g) = codeWordMap f ≫ codeWordMap g := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  rfl

/-- The code word map preserves identities. -/
theorem codeWordMap_id (X : Word Bool) : codeWordMap (𝟙 (⟨X⟩ : Obj CA)) = 𝟙 (codeWordObject (x₀ := x₀) X) := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  rfl

/-- The bar-to-code map followed by its adjoint is the identity. -/
theorem barToCode_adjoint : barToCode (x₀ := x₀) ≫ Obj.adjoint barToCode = 𝟙 _ := by
  apply Obj.read_injective
  rw [Obj.read_comp, Obj.read_adjoint, read_barToCode]
  have h : (1 : Matrix (Fin n) (Fin n) ℂ)ᴴ * (1 : Matrix (Fin n) (Fin n) ℂ) =
      (1 : Matrix (Fin n) (Fin n) ℂ) := by simp
  exact h

/-- The adjoint of the bar-to-code map followed by the map is the identity. -/
theorem adjoint_barToCode : Obj.adjoint (barToCode (x₀ := x₀)) ≫ barToCode = 𝟙 _ := by
  apply Obj.read_injective
  rw [Obj.read_comp, Obj.read_adjoint, read_barToCode]
  have h : (1 : Matrix (Fin n) (Fin n) ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ)ᴴ =
      (1 : Matrix (Fin n) (Fin n) ℂ) := by simp
  exact h

/-- The conjugate letter is isomorphic to the code letter in the literal code category. -/
def codeBarIso : codeWordObject (x₀ := x₀) (.letter false) ≅ codeWordObject (.letter true) where
  hom := codeWordMap barToCode
  inv := codeWordMap (Obj.adjoint barToCode)
  hom_inv_id := (codeWordMap_comp _ _).symm.trans
    ((congrArg codeWordMap barToCode_adjoint).trans (codeWordMap_id _))
  inv_hom_id := (codeWordMap_comp _ _).symm.trans
    ((congrArg codeWordMap adjoint_barToCode).trans (codeWordMap_id _))

/-- A tensor product of words is the tensor product of the word objects. -/
def codeWordTensorIso (X Y : Word Bool) :
    codeWordObject (x₀ := x₀) (.tensor X Y) ≅ codeWordObject X ⊗ codeWordObject Y where
  hom := ObjectProperty.homMk ⟨𝟙 _, by
    change 𝟙 _ ≫ 𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = 𝟙 _
    rw [id_tensorHom_id, Category.id_comp, Category.id_comp]⟩
  inv := ObjectProperty.homMk ⟨𝟙 _, by
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    rw [id_tensorHom_id, Category.id_comp, Category.id_comp]⟩
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    exact Category.id_comp _
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ⊗ₘ 𝟙 _
    rw [id_tensorHom_id, Category.id_comp]

/-- The empty word is the unit. -/
def codeWordEmptyIso : codeWordObject (x₀ := x₀) .empty ≅ 𝟙_ (CodeCategory n x₀) := Iso.refl _

/-- Every object of the literal code category is a retract of the word of its idempotent:
the inclusion. -/
def toCodeWord (A : CodeCategory n x₀) : A ⟶ codeWordObject A.obj.X.word :=
  ObjectProperty.homMk ⟨A.obj.p, by
    change A.obj.p ≫ A.obj.p ≫ 𝟙 _ = A.obj.p
    rw [Category.comp_id, A.obj.idem]⟩

/-- The projection of the word of the idempotent onto the object. -/
def fromCodeWord (A : CodeCategory n x₀) : codeWordObject A.obj.X.word ⟶ A :=
  ObjectProperty.homMk ⟨A.obj.p, by
    change 𝟙 _ ≫ A.obj.p ≫ A.obj.p = A.obj.p
    rw [Category.id_comp, A.obj.idem]⟩

/-- The map to the code word followed by the map back is the identity. -/
theorem toCodeWord_fromCodeWord (A : CodeCategory n x₀) :
    toCodeWord A ≫ fromCodeWord A = 𝟙 A :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ A.obj.idem)

namespace CodeRealization

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (R : CodeRealization Φ Kin n x₀)

open CodeOpeningData SymPlGH.Tensor.Opening

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear

variable {χ : R.toData.ComponentDatum}

attribute [local instance] component_congruence

attribute [local instance] component_whisker_stable componentPreadditive componentLinear componentMonoidal component_monoidal_preadditive component_monoidal_linear

/-- **The code sectors are neutral** once the code is: every object of the literal code category
is a retract of a word in the code letter and its conjugate, the conjugate letter is isomorphic
to the code letter, and the central functor is monoidal. -/
theorem sector_neutral {Γ : Type} [CommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (P : Γ → (R.toData.wQ χ (.letter ()) ⟶ R.toData.wQ χ (.letter ())))
    (hP : ∀ a, (R.toData.componentDagger χ).adjoint (P a) = P a)
    (hgen : ∀ {X Y : Word Unit} (g : F₁.Gen X Y), GradeNatural (R.toData.eQ χ) P
      (R.toData.genQ χ (Obj.ofMem (X := ⟨X⟩) (Y := ⟨Y⟩) (F₁.read g) (F₁.read_mem (.gen g)))))
    (hcode : RangeNeutral P (codeRange Φ Kin)) (A : CodeCategory n x₀) (b : Γ) :
    rangeGrade P ((centralImage R.toData.J).obj A) b = if b = 1 then 𝟙 _ else 0 := by
  have hword : ∀ W : Word Bool, RangeNeutral P ((centralImage R.toData.J).obj (codeWordObject W)) := by
    intro W
    induction W with
    | empty =>
      exact rangeNeutral_iso P hP hgen ((centralImage R.toData.J).mapIso codeWordEmptyIso ≪≫
        (Functor.Monoidal.εIso _).symm) (rangeNeutral_unit P)
    | letter c =>
      cases c
      · exact rangeNeutral_iso P hP hgen ((centralImage R.toData.J).mapIso codeBarIso ≪≫ R.codeIso) hcode
      · exact rangeNeutral_iso P hP hgen R.codeIso hcode
    | tensor X Y hX hY =>
      exact rangeNeutral_iso P hP hgen ((centralImage R.toData.J).mapIso (codeWordTensorIso X Y) ≪≫
        (Functor.Monoidal.μIso _ _ _).symm) (rangeNeutral_tensor P hX hY)
  exact rangeNeutral_retract P hP hgen ((centralImage R.toData.J).map (toCodeWord A))
    ((centralImage R.toData.J).map (fromCodeWord A))
    (((centralImage R.toData.J).map_comp _ _).symm.trans
      ((congrArg (centralImage R.toData.J).map (toCodeWord_fromCodeWord A)).trans
        ((centralImage R.toData.J).map_id _))) (hword _) b

end CodeRealization

end SymPlGH.Evaluation.Symmetric
