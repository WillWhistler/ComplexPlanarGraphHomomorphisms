module

public import SymPlGH.Evaluation.Symmetric.ReadingCollapse
public import SymPlGH.Evaluation.Symmetric.OpenedPointsCentral

/-!
# The ranges of a reading through a typed realization, inside the realized words

See Lemma 17.16 and Section 17. For a reading
`R` of an alphabet `B` in a self-adjoint projection completion and a typed realization of `A` in `B`, the reading of
`A` in the same completion (`GeneratedReading.ofRealizationIn`) puts every word `X` on the range of the read projection
`p_X` of its chart inside the reading of its realized word. The range comes with its inclusion and its projection
(`rangeIncl`, `rangeOut`): the projection followed by the inclusion is `p_X`, the inclusion followed by the projection
the identity. Through them:

* a generated map of `A` reads as its chart compression read between the realized words (`ofRealizationIn_G_eq`), and
  the tensor comparisons are those of the realized words (`ofRealizationIn_e_hom`, `ofRealizationIn_e_inv`);
* a point of a realized word lying in the range is a point of the range (`rangePoint`); orthonormal points summing to
  `p_X` are complete orthonormal opened points of the range (`GeneratedReading.rangeOpenedPoints`);
* the read compression of the compression of a generated map of `B` is that map between the read projections
  (`readExpand_compress`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd (TypedRealization)
open scoped Matrix

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

namespace GeneratedReading

variable {d : MonoidalDagger Q} {L M : Type} {A : Alphabet L} {B : Alphabet M}
  (T : TypedRealization A B) (real : T.ExpandsGenerated) (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) B)

/-- **The inclusion of the range of a word** into the reading of its realized word. -/
def rangeIncl (X : Word L) : (R.ofRealizationIn T real).w X ⟶ R.w (T.realize X) :=
  ObjectProperty.homMk ⟨(R.readProj T X).hom.f, by
    show (R.readProj T X).hom.f ≫ (R.readProj T X).hom.f ≫ (R.w (T.realize X)).obj.p = (R.readProj T X).hom.f
    rw [Karoubi.comp_p]
    exact congrArg (fun g => g.hom.f) (R.readProj_idem T X)⟩

/-- **The projection of the reading of a realized word onto the range of the word.** -/
def rangeOut (X : Word L) : R.w (T.realize X) ⟶ (R.ofRealizationIn T real).w X :=
  ObjectProperty.homMk ⟨(R.readProj T X).hom.f, by
    show (R.w (T.realize X)).obj.p ≫ (R.readProj T X).hom.f ≫ (R.readProj T X).hom.f = (R.readProj T X).hom.f
    rw [← Category.assoc, Karoubi.p_comp]
    exact congrArg (fun g => g.hom.f) (R.readProj_idem T X)⟩

/-- The range inclusion followed by the range outclusion is the identity. -/
theorem rangeIncl_out (X : Word L) : R.rangeIncl T real X ≫ R.rangeOut T real X = 𝟙 _ :=
  DaggerKaroubi.underlying_injective _ (congrArg (fun g => g.hom.f) (R.readProj_idem T X))

/-- The range outclusion followed by the inclusion is the read projection. -/
theorem rangeOut_incl (X : Word L) : R.rangeOut T real X ≫ R.rangeIncl T real X = R.readProj T X :=
  DaggerKaroubi.underlying_injective _ (congrArg (fun g => g.hom.f) (R.readProj_idem T X))

/-- The range inclusion absorbs the read projection. -/
theorem rangeIncl_readProj (X : Word L) : R.rangeIncl T real X ≫ R.readProj T X = R.rangeIncl T real X := by
  rw [← rangeOut_incl T real R X, ← Category.assoc, rangeIncl_out, Category.id_comp]

/-- The adjoint of the range inclusion is the range outclusion. -/
theorem adjoint_rangeIncl (X : Word L) :
    (DaggerKaroubi.monoidalDagger d).adjoint (R.rangeIncl T real X) = R.rangeOut T real X :=
  DaggerKaroubi.underlying_injective _ (congrArg (fun g => g.hom.f) (R.readProj_adjoint T X))

/-- The adjoint of the range outclusion is the range inclusion. -/
theorem adjoint_rangeOut (X : Word L) :
    (DaggerKaroubi.monoidalDagger d).adjoint (R.rangeOut T real X) = R.rangeIncl T real X :=
  DaggerKaroubi.underlying_injective _ (congrArg (fun g => g.hom.f) (R.readProj_adjoint T X))

/-- **The read compression of the compression of a generated map** of `B` between the realized words is the reading
of the map between the read projections. -/
theorem readExpand_compress {X Y : Word L} (f : A.homSpan X Y) (g : B.homSpan (T.realize X) (T.realize Y))
    (h : f.1 = (T.chart Y)ᴴ * g.1 * T.chart X) :
    R.readExpand T real f = R.readProj T X ≫ R.G g ≫ R.readProj T Y := by
  rw [← R.G_comp, ← R.G_comp]
  apply R.G_congr
  dsimp only [TypedRealization.chartExpand, TypedRealization.rangeProj]
  rw [h]
  simp only [Matrix.mul_assoc]

/-- **A generated map read in the ranges** is its chart compression read between the realized words, between the
inclusion and the projection. -/
theorem ofRealizationIn_G_eq {X Y : Word L} (f : A.homSpan X Y) :
    (R.ofRealizationIn T real).G f = R.rangeIncl T real X ≫ R.readExpand T real f ≫ R.rangeOut T real Y := by
  apply DaggerKaroubi.underlying_injective
  change (R.readExpand T real f).hom.f =
    (R.readProj T X).hom.f ≫ (R.readExpand T real f).hom.f ≫ (R.readProj T Y).hom.f
  conv_lhs => rw [← R.readProj_expand T real f, ← R.readExpand_proj T real f]
  rfl

/-- The tensor comparison of the reading at the realized word of a tensor word. -/
abbrev eRealize (X Y : Word L) : R.w (T.realize (.tensor X Y)) ≅ R.w (T.realize X) ⊗ R.w (T.realize Y) :=
  R.e (T.realize X) (T.realize Y)

/-- **The tensor comparison of the ranges** is that of the realized words, between the inclusions and the
projections. -/
theorem ofRealizationIn_e_inv (X Y : Word L) :
    ((R.ofRealizationIn T real).e X Y).inv =
      (R.rangeIncl T real X ⊗ₘ R.rangeIncl T real Y) ≫ (R.eRealize T X Y).inv ≫
        R.rangeOut T real (.tensor X Y) := by
  apply DaggerKaroubi.underlying_injective
  change ((R.readProj T X).hom.f ⊗ₘ (R.readProj T Y).hom.f) ≫
      (((R.readProj T X).hom.f ⊗ₘ (R.readProj T Y).hom.f) ≫ (R.e (T.realize X) (T.realize Y)).inv.hom.f) =
    ((R.readProj T X).hom.f ⊗ₘ (R.readProj T Y).hom.f) ≫ (R.e (T.realize X) (T.realize Y)).inv.hom.f ≫
      (R.readProj T (.tensor X Y)).hom.f
  have h : (R.e (T.realize X) (T.realize Y)).inv.hom.f ≫ (R.readProj T (.tensor X Y)).hom.f =
      ((R.readProj T X).hom.f ⊗ₘ (R.readProj T Y).hom.f) ≫ (R.e (T.realize X) (T.realize Y)).inv.hom.f :=
    congrArg (fun g => g.hom.f) (R.e_inv_readProj T X Y)
  rw [h]
  rfl

/-- The tensorator of the range reading is the range inclusion of the tensor word, then the
    realized tensorator, then the tensor of the range outclusions. -/
theorem ofRealizationIn_e_hom (X Y : Word L) :
    ((R.ofRealizationIn T real).e X Y).hom =
      R.rangeIncl T real (.tensor X Y) ≫ (R.eRealize T X Y).hom ≫
        (R.rangeOut T real X ⊗ₘ R.rangeOut T real Y) := by
  apply DaggerKaroubi.underlying_injective
  change ((R.readProj T (.tensor X Y)).hom.f ≫ (R.e (T.realize X) (T.realize Y)).hom.hom.f) ≫
      ((R.readProj T X).hom.f ⊗ₘ (R.readProj T Y).hom.f) =
    (R.readProj T (.tensor X Y)).hom.f ≫ (R.e (T.realize X) (T.realize Y)).hom.hom.f ≫
      ((R.readProj T X).hom.f ⊗ₘ (R.readProj T Y).hom.f)
  exact Category.assoc _ _ _

/-- **A point of a realized word in the range of its projection**, as a point of the range. -/
def rangePoint (X : Word L) (q : 𝟙_ _ ⟶ R.w (T.realize X)) : 𝟙_ _ ⟶ (R.ofRealizationIn T real).w X :=
  q ≫ R.rangeOut T real X

/-- A point fixed by the read projection, viewed in the range and included, is the point. -/
theorem rangePoint_incl (X : Word L) {q : 𝟙_ _ ⟶ R.w (T.realize X)} (hq : q ≫ R.readProj T X = q) :
    R.rangePoint T real X q ≫ R.rangeIncl T real X = q := by
  unfold rangePoint
  rw [Category.assoc, rangeOut_incl, hq]

/-- The pairing of two range points is the pairing of the underlying points. -/
theorem rangePoint_comp_adjoint (X : Word L) {q q' : 𝟙_ _ ⟶ R.w (T.realize X)} (hq : q ≫ R.readProj T X = q) :
    R.rangePoint T real X q ≫ (DaggerKaroubi.monoidalDagger d).adjoint (R.rangePoint T real X q') =
      q ≫ (DaggerKaroubi.monoidalDagger d).adjoint q' := by
  unfold rangePoint
  rw [(DaggerKaroubi.monoidalDagger d).adjoint_comp, adjoint_rangeOut, Category.assoc,
    ← Category.assoc (R.rangeOut T real X), rangeOut_incl, ← Category.assoc, hq]

/-- The adjoint pairing of two range points is computed on the underlying points. -/
theorem adjoint_rangePoint_comp (X : Word L) (q q' : 𝟙_ _ ⟶ R.w (T.realize X)) :
    (DaggerKaroubi.monoidalDagger d).adjoint (R.rangePoint T real X q) ≫ R.rangePoint T real X q' =
      R.rangeIncl T real X ≫ ((DaggerKaroubi.monoidalDagger d).adjoint q ≫ q') ≫ R.rangeOut T real X := by
  unfold rangePoint
  rw [(DaggerKaroubi.monoidalDagger d).adjoint_comp, adjoint_rangeOut]
  simp only [Category.assoc]

section RangeOpenedPoints

variable [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

/-- **Orthonormal points of a realized word summing to its range projection are complete orthonormal opened points of
the range.** -/
def rangeOpenedPoints (X : Word L) {n : ℕ} (q : Fin n → (𝟙_ _ ⟶ R.w (T.realize X)))
    (hq : ∀ i, q i ≫ R.readProj T X = q i)
    (orth : ∀ i j, q j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (q i) = if i = j then 𝟙 _ else 0)
    (sum : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (q i) ≫ q i = R.readProj T X) :
    OpenedPoints (DaggerKaroubi.monoidalDagger d) ((R.ofRealizationIn T real).w X) n where
  pt i := R.rangePoint T real X (q i)
  orth i j := by rw [rangePoint_comp_adjoint T real R X (hq j), orth]
  complete := by
    simp only [adjoint_rangePoint_comp]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, sum, ← rangeOut_incl T real R X]
    simp only [Category.assoc]
    rw [reassoc_of% (rangeIncl_out T real R X), rangeIncl_out]

/-- The `i`-th opened point of the range reading is the range point of `q i`. -/
theorem rangeOpenedPoints_pt (X : Word L) {n : ℕ} (q : Fin n → (𝟙_ _ ⟶ R.w (T.realize X)))
    (hq : ∀ i, q i ≫ R.readProj T X = q i)
    (orth : ∀ i j, q j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (q i) = if i = j then 𝟙 _ else 0)
    (sum : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (q i) ≫ q i = R.readProj T X) (i : Fin n) :
    (R.rangeOpenedPoints T real X q hq orth sum).pt i = R.rangePoint T real X (q i) :=
  rfl

end RangeOpenedPoints

/-- **A literal passage of a point of a realized word is a literal passage of the point of the range**: for a
generated map `f` of `A` from `X ⊗ Y` to `Y ⊗ X` whose chart compression the point passes literally on the range of
`Y`. -/
theorem rangePoint_pass {X Y : Word L} {q : 𝟙_ _ ⟶ R.w (T.realize X)} (hq : q ≫ R.readProj T X = q)
    (f : A.homSpan (.tensor X Y) (.tensor Y X))
    (h : (q ▷ R.w (T.realize Y)) ≫ (R.e (T.realize X) (T.realize Y)).inv ≫ R.readExpand T real f ≫
        (R.e (T.realize Y) (T.realize X)).hom =
      (λ_ _).hom ≫ R.readProj T Y ≫ (ρ_ _).inv ≫ (R.w (T.realize Y) ◁ q)) :
    (R.rangePoint T real X q ▷ (R.ofRealizationIn T real).w Y) ≫ ((R.ofRealizationIn T real).e X Y).inv ≫
        (R.ofRealizationIn T real).G f ≫ ((R.ofRealizationIn T real).e Y X).hom =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ ((R.ofRealizationIn T real).w Y ◁ R.rangePoint T real X q) := by
  have h' : (q ▷ R.w (T.realize Y)) ≫ (R.eRealize T X Y).inv ≫ R.readExpand T real f ≫ (R.eRealize T Y X).hom =
      (λ_ _).hom ≫ R.readProj T Y ≫ (ρ_ _).inv ≫ (R.w (T.realize Y) ◁ q) := h
  rw [ofRealizationIn_e_inv, ofRealizationIn_G_eq, ofRealizationIn_e_hom]
  have hp : R.rangeOut T real (.tensor X Y) ≫ R.rangeIncl T real (.tensor X Y) ≫ R.readExpand T real f ≫
      R.rangeOut T real (.tensor Y X) ≫ R.rangeIncl T real (.tensor Y X) = R.readExpand T real f := by
    rw [reassoc_of% (rangeOut_incl T real R (.tensor X Y)), rangeOut_incl, reassoc_of% (R.readProj_expand T real f),
      R.readExpand_proj]
  have h1 : (R.rangePoint T real X q ▷ (R.ofRealizationIn T real).w Y) ≫
      (R.rangeIncl T real X ⊗ₘ R.rangeIncl T real Y) = (𝟙_ _ ◁ R.rangeIncl T real Y) ≫ (q ▷ R.w (T.realize Y)) := by
    rw [MonoidalCategory.tensorHom_def, ← comp_whiskerRight_assoc, rangePoint_incl T real R X hq,
      ← whisker_exchange]
  have h2 : (R.rangeIncl T real Y ▷ R.w (T.realize X)) ≫ (R.rangeOut T real Y ⊗ₘ R.rangeOut T real X) =
      (R.ofRealizationIn T real).w Y ◁ R.rangeOut T real X := by
    rw [MonoidalCategory.tensorHom_def, ← comp_whiskerRight_assoc, rangeIncl_out, id_whiskerRight,
      Category.id_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hp, reassoc_of% h1, reassoc_of% h', leftUnitor_naturality_assoc,
    reassoc_of% (rangeIncl_readProj T real R Y), rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, h2]
  unfold rangePoint
  rw [MonoidalCategory.whiskerLeft_comp]

/-- **The unit comparison of the ranges** is that of the empty word, followed by the projection. -/
theorem ofRealizationIn_e₀_inv :
    (R.ofRealizationIn T real).e₀.inv = R.e₀.inv ≫ R.rangeOut T real .empty := by
  apply DaggerKaroubi.underlying_injective
  change (𝟙_ (DaggerKaroubi d.toComplexDagger)).obj.p ≫ ((𝟙_ (DaggerKaroubi d.toComplexDagger)).obj.p ≫
      R.e₀.inv.hom.f) = R.e₀.inv.hom.f ≫ (R.readProj T .empty).hom.f
  rw [R.readProj_empty]
  change 𝟙 _ ≫ (𝟙 _ ≫ R.e₀.inv.hom.f) = R.e₀.inv.hom.f ≫ (R.w .empty).obj.p
  rw [Category.id_comp, Category.id_comp, Karoubi.comp_p]

/-- **A copy of a point of a realized word is a copy of the point of the range.** -/
theorem rangePoint_copy {X : Word L} {q : 𝟙_ _ ⟶ R.w (T.realize X)} (hq : q ≫ R.readProj T X = q)
    (f : A.homSpan X (.tensor X X))
    (h : q ≫ R.readExpand T real f = (λ_ _).inv ≫ (q ⊗ₘ q) ≫ (R.eRealize T X X).inv) :
    R.rangePoint T real X q ≫ (R.ofRealizationIn T real).G f =
      (λ_ _).inv ≫ (R.rangePoint T real X q ⊗ₘ R.rangePoint T real X q) ≫
        ((R.ofRealizationIn T real).e X X).inv := by
  rw [ofRealizationIn_G_eq, ofRealizationIn_e_inv, ← Category.assoc, rangePoint_incl T real R X hq, reassoc_of% h,
    tensorHom_comp_tensorHom_assoc, rangePoint_incl T real R X hq]

/-- **A counit reading a point of a realized word as one reads the point of the range as one.** -/
theorem rangePoint_counit {X : Word L} {q : 𝟙_ _ ⟶ R.w (T.realize X)} (hq : q ≫ R.readProj T X = q)
    (f : A.homSpan X .empty) (h : q ≫ R.readExpand T real f = R.e₀.inv) :
    R.rangePoint T real X q ≫ (R.ofRealizationIn T real).G f = (R.ofRealizationIn T real).e₀.inv := by
  rw [ofRealizationIn_G_eq, ofRealizationIn_e₀_inv, ← Category.assoc, rangePoint_incl T real R X hq,
    reassoc_of% h]
  rfl

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
