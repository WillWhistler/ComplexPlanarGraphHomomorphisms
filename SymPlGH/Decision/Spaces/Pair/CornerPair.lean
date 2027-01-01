module

public import SymPlGH.Decision.Spaces.Pair.FrobeniusDual
public import SymPlGH.Decision.Spaces.Pair.CompressE
public import SymPlGH.Decision.Spaces.Pair.GradePair

/-!
# The pair data of a graded self-dual letter in a corner

Section 43 (the pair criterion of Lemma 43.6 is applied in detector form over the entire pointed
regular frame. With `P=F(A)`, `Z_P` is the range of `1_K ⊗ P_zero` in `F(AA)`, using the
free product comparisons; the map `J = 1_K ⊗ √s (P_zero ⊗ 1)(1 ⊗ μ^*)` is isometric in the
physical grade coordinates of Section 17), Lemma 43.6 (computing the pair data, on a
connected component of the unit, joining two simple units when there is a nonzero object between
them. This restriction is monoidal), Section 44.

* `cmp₂`: the compression to the corner of a unit projection `o` of a map between products of two
  ranges; when the second factor of the source and of the target has equal left and right actions
  of `o`, the compression of an isometry is an isometry (`cmp₂_isometry`), and of a unitary a unitary
  (`cmp₂_unitary`).
* `cornerPairData`: pair data in the self-adjoint ranges whose letters `P` have equal left and right
  actions of `o`, and whose central letters too, compress to pair data in the corner.
* `gradedCornerPairData`: a special dagger Frobenius algebra `A` resolved by grade projections in a finite
  abelian group with the graded coisometry law, a range `Z` of its grade-zero pairs with a unitary
  half-braiding with `A`, and equal actions of `o` on both sides of `A` and of `Z`, give the pair data of
  the compressed letter `cmp o A` with the compressed `Z`; the compressed `A` is self-dual by its
  Frobenius pairing (`cornerFrobeniusPairing`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words
open SymPlGH.IdempotentCompletion SymPlGH.Tensor.Symmetry SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [ho : Fact (UnitProj d o)]

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

local notation "dK" => DaggerKaroubi.monoidalDagger d

/-! ### Compressing maps between products of two ranges -/

/-- The tensor of two compressed inclusions is an isometry. -/
theorem cmpι_tensor_iso (X Y : TargetRanges d) :
    (cmpι o X ⊗ₘ cmpι o Y) ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o X ⊗ₘ cmpι o Y) = 𝟙 _ := by
  rw [DaggerKaroubi.adjoint_tensor, tensorHom_comp_tensorHom, cmpι_iso, cmpι_iso, id_tensorHom_id]

/-- For central `Y`, the tensor of the corner inclusions of `X` and `Y` has the corner projection
    of `X ⊗ Y` as range projection. -/
theorem cmpι_tensor_proj (X : TargetRanges d) {Y : TargetRanges d}
    (hY : lact (unitK d o) Y = ract (unitK d o) Y) :
    (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o X ⊗ₘ cmpι o Y) ≫ (cmpι o X ⊗ₘ cmpι o Y) =
      cproj o (X ⊗ Y) := by
  rw [DaggerKaroubi.adjoint_tensor, tensorHom_comp_tensorHom, cmpι_proj, cmpι_proj,
    cproj_tensor_of_central _ hY]

/-- The tensor of two compressed inclusions is fixed by the corner projection when the second range
    is central. -/
theorem cmpι_tensor_cproj (X : TargetRanges d) {Y : TargetRanges d}
    (hY : lact (unitK d o) Y = ract (unitK d o) Y) :
    (cmpι o X ⊗ₘ cmpι o Y) ≫ cproj o (X ⊗ Y) = cmpι o X ⊗ₘ cmpι o Y := by
  rw [← cmpι_tensor_proj X hY, ← Category.assoc, cmpι_tensor_iso, Category.id_comp]

variable (o) in
/-- The compression of a map between products of two ranges. -/
def cmp₂ {X Y Z W : TargetRanges d} (f : X ⊗ Y ⟶ Z ⊗ W) : cmp o X ⊗ cmp o Y ⟶ cmp o Z ⊗ cmp o W :=
  ObjectProperty.homMk ((cmpι o X ⊗ₘ cmpι o Y) ≫ f ≫
    (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Z ⊗ₘ cmpι o W))

/-- Compressing a two-letter map commutes with adjoints. -/
theorem cmp₂_adjoint {X Y Z W : TargetRanges d} (f : X ⊗ Y ⟶ Z ⊗ W) :
    (Corner.dagger (d := d) (o := o)).adjoint (cmp₂ o f) =
      cmp₂ o ((DaggerKaroubi.monoidalDagger d).adjoint f) := by
  apply ObjectProperty.hom_ext
  change (DaggerKaroubi.monoidalDagger d).adjoint ((cmpι o X ⊗ₘ cmpι o Y) ≫ f ≫
    (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Z ⊗ₘ cmpι o W)) = _
  rw [(DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_comp,
    (DaggerKaroubi.monoidalDagger d).adjoint_adjoint, Category.assoc]
  rfl

/-- **The compression of an isometry is an isometry** when the second factors have equal left and
right actions of `o`. -/
theorem cmp₂_isometry {X Y Z W : TargetRanges d} {f : X ⊗ Y ⟶ Z ⊗ W}
    (hY : lact (unitK d o) Y = ract (unitK d o) Y) (hW : lact (unitK d o) W = ract (unitK d o) W)
    (hf : IsIsometry (DaggerKaroubi.monoidalDagger d) f) :
    IsIsometry (Corner.dagger (d := d) (o := o)) (cmp₂ o f) := by
  unfold IsIsometry
  rw [cmp₂_adjoint]
  apply ObjectProperty.hom_ext
  change ((cmpι o X ⊗ₘ cmpι o Y) ≫ f ≫
      (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Z ⊗ₘ cmpι o W)) ≫
    ((cmpι o Z ⊗ₘ cmpι o W) ≫ (DaggerKaroubi.monoidalDagger d).adjoint f ≫
      (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o X ⊗ₘ cmpι o Y)) = 𝟙 _
  simp only [Category.assoc]
  rw [← Category.assoc (DaggerKaroubi.monoidalDagger d |>.adjoint (cmpι o Z ⊗ₘ cmpι o W)),
    cmpι_tensor_proj Z hW, ← Category.assoc f, ← cproj_natural, Category.assoc,
    ← Category.assoc (cmpι o X ⊗ₘ cmpι o Y), cmpι_tensor_cproj X hY,
    ← Category.assoc f, hf, Category.id_comp, cmpι_tensor_iso]

/-- **The compression of a unitary is a unitary** when all second factors have equal left and right
actions of `o`. -/
theorem cmp₂_unitary {X Y Z W : TargetRanges d} {f : X ⊗ Y ⟶ Z ⊗ W}
    (hY : lact (unitK d o) Y = ract (unitK d o) Y) (hW : lact (unitK d o) W = ract (unitK d o) W)
    (hf : IsUnitary (DaggerKaroubi.monoidalDagger d) f) :
    IsUnitary (Corner.dagger (d := d) (o := o)) (cmp₂ o f) := by
  refine ⟨cmp₂_isometry hY hW hf.1, ?_⟩
  have h2 : IsIsometry (DaggerKaroubi.monoidalDagger d) ((DaggerKaroubi.monoidalDagger d).adjoint f) := by
    unfold IsIsometry
    rw [(DaggerKaroubi.monoidalDagger d).adjoint_adjoint]
    exact hf.2
  have := cmp₂_isometry (o := o) hW hY h2
  unfold IsIsometry at this
  rw [← cmp₂_adjoint, (Corner.dagger (d := d) (o := o)).adjoint_adjoint] at this
  exact this

/-! ### Pair data in the corner -/

/-- **Pair data compress to the corner** (Lemma 43.6: on a connected component of the unit, joining two simple
units when there is a nonzero object between them, the restriction is monoidal): if `o` acts equally on both
sides of every letter `P` and every central letter, pair data in the self-adjoint ranges give pair data of the
compressed letters. -/
theorem cornerPairData {Ltr : Type} {Pc Zc : Ltr → TargetRanges d}
    (h : PairData (DaggerKaroubi.monoidalDagger d) Pc Zc)
    (hP : ∀ p, lact (unitK d o) (Pc p) = ract (unitK d o) (Pc p))
    (hZ : ∀ z, lact (unitK d o) (Zc z) = ract (unitK d o) (Zc z)) :
    PairData (Corner.dagger (d := d) (o := o)) (fun p => cmp o (Pc p)) (fun p => cmp o (Zc p)) where
  J p := by
    obtain ⟨j, hj⟩ := h.J p
    exact ⟨cmp₂ o j, cmp₂_isometry (hP p) (hP p) hj⟩
  swap p q := by
    obtain ⟨s, hs⟩ := h.swap p q
    exact ⟨cmp₂ o s, cmp₂_unitary (hP q) (hP p) hs⟩
  half z p := by
    obtain ⟨t, ht⟩ := h.half z p
    exact ⟨cmp₂ o t, cmp₂_unitary (hP p) (hZ z) ht⟩

/-! ### Maps between ranges of identities -/

/-- Full maps are additive. -/
theorem fullMap_add {A B : TargetRanges d} (hA : A.obj.p = 𝟙 _) (hB : B.obj.p = 𝟙 _)
    (f g : A.obj.X ⟶ B.obj.X) : fullMap hA hB (f + g) = fullMap hA hB f + fullMap hA hB g := rfl

/-- The full map of zero is zero. -/
theorem fullMap_zero {A B : TargetRanges d} (hA : A.obj.p = 𝟙 _) (hB : B.obj.p = 𝟙 _) :
    fullMap hA hB (0 : A.obj.X ⟶ B.obj.X) = 0 := rfl

/-- Full maps commute with finite sums. -/
theorem fullMap_sum {A B : TargetRanges d} (hA : A.obj.p = 𝟙 _) (hB : B.obj.p = 𝟙 _) {ι : Type*}
    (s : Finset ι) (f : ι → (A.obj.X ⟶ B.obj.X)) :
    fullMap hA hB (∑ i ∈ s, f i) = ∑ i ∈ s, fullMap hA hB (f i) :=
  map_sum (⟨⟨fullMap hA hB, fullMap_zero hA hB⟩, fullMap_add hA hB⟩ :
    (A.obj.X ⟶ B.obj.X) →+ (A ⟶ B)) f s

/-- The full map of the identity is the identity. -/
theorem fullMap_id {A : TargetRanges d} (hA : A.obj.p = 𝟙 _) : fullMap hA hA (𝟙 _) = 𝟙 A := by
  apply DaggerKaroubi.underlying_injective
  change 𝟙 _ = A.obj.p
  rw [hA]

/-! ### A graded Frobenius letter -/

section Graded

variable (A : FrobeniusAlgebra d) {Γ : Type} [AddCommGroup Γ] [Fintype Γ]

omit [AddCommGroup Γ] [Fintype Γ] in
/-- The projection of the included object is the identity. -/
theorem incl_p (X : C) : (incl d X).obj.p = 𝟙 _ := rfl

/-- The grade projections of `A` in the self-adjoint ranges. -/
def inclGrades (p : Γ → (A.obj ⟶ A.obj)) (a : Γ) : incl d A.obj ⟶ incl d A.obj :=
  fullMap (incl_p A.obj) (incl_p A.obj) (p a)

/-- The product of `A` in the self-adjoint ranges. -/
def inclMul : incl d A.obj ⊗ incl d A.obj ⟶ incl d A.obj :=
  fullMap (incl_tensor_p _ _) (incl_p A.obj) A.mul

/-- **The pair data of a graded Frobenius letter in a corner** (Section 43 with Lemma 43.6): grade
projections of `A` in a finite abelian group with the graded coisometry law, an isometry `ι` from a
range `Z` onto the grade-zero pairs, a unitary half-braiding of `Z` with `A`, and equal left and right
actions of `o` on `A` and on `Z` give the pair data of `cmp o A` with `cmp o Z` in the corner. -/
theorem gradedCornerPairData (p : Γ → (A.obj ⟶ A.obj))
    (idem : ∀ a, p a ≫ p a = p a) (selfAdj : ∀ a, d.adjoint (p a) = p a)
    (orth : ∀ a b, a ≠ b → p a ≫ p b = 0) (total : ∑ a, p a = 𝟙 A.obj)
    (coiso : ∀ c e, d.adjoint A.mul ≫ (p c ⊗ₘ p e) ≫ A.mul = ((Fintype.card Γ : ℂ)⁻¹) • p (c + e))
    {Z : TargetRanges d} (ι : Z ⟶ incl d A.obj ⊗ incl d A.obj)
    (iso : ι ≫ (DaggerKaroubi.monoidalDagger d).adjoint ι = 𝟙 Z)
    (range : (DaggerKaroubi.monoidalDagger d).adjoint ι ≫ ι = gradeZeroPairs (inclGrades A p))
    (hb : Z ⊗ incl d A.obj ⟶ incl d A.obj ⊗ Z) (hhb : IsUnitary (DaggerKaroubi.monoidalDagger d) hb)
    (hA : lact (unitK d o) (incl d A.obj) = ract (unitK d o) (incl d A.obj))
    (hZ : lact (unitK d o) Z = ract (unitK d o) Z) :
    PairData (Ltr := Unit) (Corner.dagger (d := d) (o := o)) (fun _ => cmp o (incl d A.obj))
      (fun _ => cmp o Z) := by
  refine cornerPairData (Pc := fun _ => incl d A.obj) (Zc := fun _ => Z) ?_ (fun _ => hA) (fun _ => hZ)
  refine pairData_of_grades (DaggerKaroubi.monoidalDagger d) (inclGrades A p) (inclMul A)
    (fun a => ?_) (fun a => ?_) (fun a b hab => ?_) ?_ (fun c e => ?_) ι iso range hb hhb
  · apply DaggerKaroubi.underlying_injective
    change p a ≫ p a = p a
    exact idem a
  · apply DaggerKaroubi.underlying_injective
    change d.adjoint (p a) = p a
    exact selfAdj a
  · apply DaggerKaroubi.underlying_injective
    change p a ≫ p b = 0
    exact orth a b hab
  · exact (fullMap_sum (incl_p A.obj) (incl_p A.obj) Finset.univ p).symm.trans
      ((congrArg (fullMap (incl_p A.obj) (incl_p A.obj)) total).trans (fullMap_id _))
  · apply DaggerKaroubi.underlying_injective
    change d.adjoint A.mul ≫ (p c ⊗ₘ p e) ≫ A.mul = ((Fintype.card Γ : ℂ)⁻¹) • p (c + e)
    exact coiso c e

end Graded

end SymPlGH.Decision.Spaces.Pair
