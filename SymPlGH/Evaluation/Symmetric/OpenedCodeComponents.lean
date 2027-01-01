module

public import SymPlGH.Evaluation.Symmetric.PinPoint
public import SymPlGH.Evaluation.Symmetric.ReadingFibreMor
public import SymPlGH.Evaluation.Symmetric.ReadingRangeMaps
public import SymPlGH.Evaluation.Symmetric.ReadingTensorPoints
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreRoute

@[expose] public section

attribute [local simp] Function.swap

/-!
# The components of a reader at the opened points are the fibres of its pins

Lemma 17.27 (a tag specifies a full opened point and is pinned in the fibre, and a pin need not be a map of
the original palette; a reader is a single controlled tensor with columns given by these operators, its
constant chosen so that capping by the code counit gives the identity) and Lemma 17.16.

In the regular fibre of a reading whose code letter carries opened points, the component of a reader along an opened
point is the fibre of the reader pinned at the point (`codeCompOf_openedCodeFibre`): the pairing of the fibre of the
reader with a joined opened point is the fibre of the pin (`pinned_pairing`). The fibre of morphisms is multiplicative,
additive and reads adjoints as conjugate transposes, so every identity between the pins gives the same identity between
the components: idempotent, orthogonal or self-adjoint pins give idempotent, orthogonal or self-adjoint components, and
pins summing to the identity give components summing to one.

Two computations of pins follow.

* A reader of the ranges of a typed realization, pinned at the points of a range, is its expansion pinned at the points
  of the realized word, between the inclusion and the projection of the range (`rangeOpenedPoints_pinned`).
* A reader followed by a reader of the same word, with the two code legs grouped, pinned at a tensor of two points is
  the first pin followed by the second (`pin_comp_tensor_assoc`, `pin_diag_tensorPoint`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open scoped Matrix Kronecker InnerProductSpace

universe u v

section Pins

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] (d : MonoidalDagger Q)

/-- **A reader followed by a reader of the same object, with the two code legs grouped, pinned at a tensor of two
points**, is the first pin followed by the second. -/
theorem pin_comp_tensor_assoc {K₁ K₂ W : Q} (m : W ⟶ K₁ ⊗ W) (n : W ⟶ K₂ ⊗ W) (p : 𝟙_ Q ⟶ K₁)
    (q : 𝟙_ Q ⟶ K₂) :
    pin d (m ≫ (K₁ ◁ n) ≫ (α_ K₁ K₂ W).inv) (OpenedPoints.tensorPt p q) = pin d m p ≫ pin d n q := by
  unfold pin
  rw [OpenedPoints.adjoint_tensorPt, MonoidalCategory.tensorHom_def]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← leftUnitor_naturality_assoc n, ← whisker_exchange_assoc]
  congr 2
  monoidal

/-- Pinning is linear in the reader. -/
theorem pin_smul {K W : Q} (c : ℂ) (m : W ⟶ K ⊗ W) (p : 𝟙_ Q ⟶ K) : pin d (c • m) p = c • pin d m p := by
  unfold pin
  rw [Linear.smul_comp]

/-- **A reader pinned at a point fixed by the adjoint of a map of the code leg** is the pin of the reader followed by
the map. -/
theorem pin_comp_fixed {K W : Q} (m : W ⟶ K ⊗ W) (P : K ⟶ K) (p : 𝟙_ Q ⟶ K) (hp : p ≫ d.adjoint P = p) :
    pin d (m ≫ (P ▷ W)) p = pin d m p := by
  conv_rhs => rw [← hp]
  rw [pin_comp_point, d.adjoint_adjoint]

end Pins

namespace GeneratedReading

section Fibre

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]

variable {d : MonoidalDagger Q} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (P : PointedLabels d Lab)
  {ι : Type} {F : Alphabet (Option ι)} (R : GeneratedReading d F) {D : ℕ}
  (O : OpenedPoints d (R.w (.letter none)) D)

/-- **The pairing of the fibre of a reader with a joined opened point is the fibre of the reader pinned at the
point.** -/
theorem pinned_pairing {y : ι} (rd : F.homSpan (.letter (some y)) (.tensor (.letter none) (.letter (some y))))
    (t : Fin D) (a c : Lab) (v w : P.Idx a (R.w (.letter (some y)) ⊗ P.obj c) → ℂ) :
    ∑ k, star ((R.fibreJ P _ _ a c *ᵥ Ordinary.relTensorVec
      (I₁ := fun m => P.Idx a (R.w (.letter none) ⊗ P.obj m))
      (I₂ := fun m => P.Idx m (R.w (.letter (some y)) ⊗ P.obj c)) a (R.pointVec P O a t) w) k) *
        (R.fibreMap P rd a c *ᵥ v) k =
      ∑ k, star (w k) * (R.fibreMor P (R.pinned O rd t) a c *ᵥ v) k := by
  unfold fibreMor
  rw [R.fibreJ_mulVec, R.fibreMap_mulVec, R.decode_pointVec, sum_star_coord, basisMat_mulVec]
  conv_rhs => rw [← coord_decode (R.basis P (.letter (some y)) a c) w]
  rw [sum_star_coord]
  obtain ⟨vm, hv⟩ := ((P.rowState a).vector _).surjective (decode (R.basis P (.letter (some y)) a c) v)
  obtain ⟨wm, hw⟩ := ((P.rowState a).vector _).surjective (decode (R.basis P (.letter (some y)) a c) w)
  rw [← hv, ← hw, OpenedPoints.pvec, R.joinV_apply, ComplexDagger.RowState.right_vector,
    ComplexDagger.RowState.inner_vector, ComplexDagger.RowState.right_vector, ComplexDagger.RowState.inner_vector]
  congr 1
  have he : d.adjoint (R.e (.letter none) (.letter (some y))).inv = (R.e (.letter none) (.letter (some y))).hom := by
    rw [← R.e_unitary, d.adjoint_adjoint]
  rw [d.adjoint_comp, d.adjoint_whiskerRight, he, Category.assoc, ← comp_whiskerRight_assoc, P.adjoint_join_point]
  unfold pinned
  simp only [Category.assoc]

omit [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] in
/-- Pairing with a coordinate vector reads an entry of a matrix. -/
theorem sum_star_single_mulVec {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (k x : n) :
    ∑ k₁, star ((Pi.single k (1 : ℂ) : n → ℂ) k₁) * (M *ᵥ (Pi.single x 1 : n → ℂ)) k₁ = M k x := by
  rw [Finset.sum_eq_single k (fun b _ hb => by rw [Pi.single_eq_of_ne hb, star_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ k) h), Pi.single_eq_same, star_one, one_mul, Matrix.mulVec_single_one]
  rfl

variable {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (PP : Ordinary.PlainPalette (R.regularFibre P) line neutral evenSort reader)

/-- The component of a vector along an opened point is its pairing with the joined opened point. -/
theorem codeComp_openedCodeFibre {y : ι} (a c : Lab) (t : Fin D)
    (u : P.Idx a (R.w (.tensor (.letter none) (.letter (some y))) ⊗ P.obj c) → ℂ)
    (k : P.Idx a (R.w (.letter (some y)) ⊗ P.obj c)) :
    codeComp (R.openedCodeFibre P O PP) a c t u k =
      ∑ k', star ((R.fibreJ P _ _ a c *ᵥ Ordinary.relTensorVec
        (I₁ := fun m => P.Idx a (R.w (.letter none) ⊗ P.obj m))
        (I₂ := fun m => P.Idx m (R.w (.letter (some y)) ⊗ P.obj c)) a (R.pointVec P O a t)
          (Pi.single k 1)) k') * u k' := by
  simp only [codeComp, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Finset.mul_sum, star_sum, star_mul',
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [Fintype.sum_sigma, Finset.sum_eq_single a]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_eq_single k]
    · simp only [Ordinary.relTensorVec, dite_true, Pi.single_eq_same, mul_one]
      change star (R.pointVec P O a t k₁) * (star (R.fibreJ P _ _ a c k' ⟨a, (k₁, k)⟩) * u k') = _
      ring
    · intro k'' _ hk''
      simp only [Ordinary.relTensorVec, dite_true, Pi.single_eq_of_ne hk'', mul_zero, star_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ k) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [Ordinary.relTensorVec, hb, ↓reduceDIte, mul_zero, star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- **The components of a reader along the opened points are the fibres of the reader pinned at the points.** -/
theorem codeCompOf_openedCodeFibre {y : ι}
    (rd : F.homSpan (.letter (some y)) (.tensor (.letter none) (.letter (some y)))) (a c : Lab) (t : Fin D) :
    codeCompOf (R.openedCodeFibre P O PP) rd a c t = R.fibreMor P (R.pinned O rd t) a c := by
  ext k x
  have h1 := congrFun (codeCompOf_mulVec (C := R.openedCodeFibre P O PP) rd a c t (Pi.single x 1)) k
  rw [Matrix.mulVec_single_one] at h1
  change codeCompOf (R.openedCodeFibre P O PP) rd a c t k x = _ at h1
  rw [h1]
  refine (codeComp_openedCodeFibre P R O PP a c t _ k).trans ?_
  change ∑ k', star ((R.fibreJ P _ _ a c *ᵥ Ordinary.relTensorVec
        (I₁ := fun m => P.Idx a (R.w (.letter none) ⊗ P.obj m))
        (I₂ := fun m => P.Idx m (R.w (.letter (some y)) ⊗ P.obj c)) a (R.pointVec P O a t)
          (Pi.single k 1)) k') * (R.fibreMap P rd a c *ᵥ Pi.single x 1) k' = _
  rw [pinned_pairing]
  exact sum_star_single_mulVec _ k x

variable {y : ι} (rd : F.homSpan (.letter (some y)) (.tensor (.letter none) (.letter (some y))))

/-- **Pins summing to the identity give components summing to one.** -/
theorem codeCompOf_openedCodeFibre_sum (h : ∑ t, R.pinned O rd t = 𝟙 _) (a c : Lab) :
    ∑ t, codeCompOf (R.openedCodeFibre P O PP) rd a c t = 1 := by
  simp only [codeCompOf_openedCodeFibre]
  exact (R.fibreMor_sum P Finset.univ (fun t => R.pinned O rd t) a c).symm.trans
    ((congrArg (fun f => R.fibreMor P f a c) h).trans (R.fibreMor_id P _ a c))

/-- **A pin commuting with a morphism gives a component commuting with its fibre.** -/
theorem codeCompOf_openedCodeFibre_comm (t : Fin D) (f : R.w (.letter (some y)) ⟶ R.w (.letter (some y)))
    (h : R.pinned O rd t ≫ f = f ≫ R.pinned O rd t) (a c : Lab)
    (Mf : Matrix (PP.toLabelled.Idx (.letter (some y)) a c) (PP.toLabelled.Idx (.letter (some y)) a c) ℂ)
    (hMf : Mf = R.fibreMor P f a c) :
    codeCompOf (R.openedCodeFibre P O PP) rd a c t * Mf = Mf * codeCompOf (R.openedCodeFibre P O PP) rd a c t := by
  rw [hMf, codeCompOf_openedCodeFibre]
  exact (R.fibreMor_comp P f _ a c).symm.trans ((congrArg (fun g => R.fibreMor P g a c) h.symm).trans
    (R.fibreMor_comp P _ f a c))

end Fibre

section Diagrams

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
variable {L : Type} {F : Alphabet L} (R : GeneratedReading d F)
  {Gen : Word L → Word L → Type} (read : ∀ {X Y : Word L}, Gen X Y → F.homSpan X Y)

/-- **The reading of a diagram followed by a diagram of the same word, the two code legs grouped**, through the tensor
comparisons. -/
theorem diag_comp_tensor_assoc {W K₁ K₂ : Word L} (f : Diagram Gen W (.tensor K₁ W))
    (g : Diagram Gen W (.tensor K₂ W)) :
    R.diag read (.comp f (.comp (.tensor (.id K₁) g) (.adjoint (.assoc K₁ K₂ W)))) ≫
        (R.e (.tensor K₁ K₂) W).hom ≫ ((R.e K₁ K₂).hom ▷ R.w W) =
      (R.diag read f ≫ (R.e K₁ W).hom) ≫ (R.w K₁ ◁ (R.diag read g ≫ (R.e K₂ W).hom)) ≫
        (α_ (R.w K₁) (R.w K₂) (R.w W)).inv := by
  rw [diag_comp, diag_comp, diag_assoc_adjoint]
  simp only [diag, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    ← comp_whiskerRight, id_whiskerRight]
  rw [MonoidalCategory.id_tensorHom, ← MonoidalCategory.whiskerLeft_comp_assoc]

/-- **A diagram followed by a diagram of the same word, the two code legs grouped, pinned at a tensor point**, is the
pin of the first followed by the pin of the second. -/
theorem pin_diag_tensorPoint {W K₁ K₂ : Word L} (f : Diagram Gen W (.tensor K₁ W))
    (g : Diagram Gen W (.tensor K₂ W)) (p : 𝟙_ Q ⟶ R.w K₁) (q : 𝟙_ Q ⟶ R.w K₂) :
    pin d (R.diag read (.comp f (.comp (.tensor (.id K₁) g) (.adjoint (.assoc K₁ K₂ W)))) ≫
        (R.e (.tensor K₁ K₂) W).hom) (R.tensorPoint p q) =
      pin d (R.diag read f ≫ (R.e K₁ W).hom) p ≫ pin d (R.diag read g ≫ (R.e K₂ W).hom) q := by
  rw [tensorPoint, pin_comp_point, adjoint_e_inv, Category.assoc, diag_comp_tensor_assoc]
  exact pin_comp_tensor_assoc d _ _ p q

end Diagrams

section Ranges

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion Idempotents
open SymPlGH.Evaluation.Odd (TypedRealization)

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger Q} {ι M : Type} {A : Alphabet (Option ι)} {B : Alphabet M}
  (T : TypedRealization A B) (real : T.ExpandsGenerated) (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) B)
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

/-- **A reader of the ranges pinned at the points of the range of the code letter** is its expansion pinned at the
points of the realized word, between the inclusion and the projection of the range of its letter. -/
theorem rangeOpenedPoints_pinned {y : ι} (rd : A.homSpan (.letter (some y)) (.tensor (.letter none) (.letter (some y))))
    {n : ℕ} (q : Fin n → (𝟙_ _ ⟶ R.w (T.realize (.letter none))))
    (hq : ∀ i, q i ≫ R.readProj T (.letter none) = q i)
    (orth : ∀ i j, q j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (q i) = if i = j then 𝟙 _ else 0)
    (sum : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (q i) ≫ q i = R.readProj T (.letter none)) (v : Fin n) :
    (R.ofRealizationIn T real).pinned (R.rangeOpenedPoints T real (.letter none) q hq orth sum) rd v =
      R.rangeIncl T real (.letter (some y)) ≫
        pin (DaggerKaroubi.monoidalDagger d)
          (R.readExpand T real rd ≫ (R.eRealize T (.letter none) (.letter (some y))).hom) (q v) ≫
        R.rangeOut T real (.letter (some y)) := by
  have hq' : R.readProj T (.letter none) ≫ (DaggerKaroubi.monoidalDagger d).adjoint (q v) =
      (DaggerKaroubi.monoidalDagger d).adjoint (q v) := by
    conv_lhs => rw [← R.readProj_adjoint T (.letter none)]
    rw [← (DaggerKaroubi.monoidalDagger d).adjoint_comp, hq]
  rw [pinned_eq_pin, ofRealizationIn_G_eq, ofRealizationIn_e_hom, rangeOpenedPoints_pt]
  unfold pin rangePoint
  rw [(DaggerKaroubi.monoidalDagger d).adjoint_comp, adjoint_rangeOut]
  simp only [Category.assoc]
  rw [reassoc_of% (R.rangeOut_incl T real (.tensor (.letter none) (.letter (some y)))),
    reassoc_of% (R.readExpand_proj T real rd)]
  rw [MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, reassoc_of% (R.rangeOut_incl T real (.letter none)), hq', whisker_exchange_assoc,
    leftUnitor_naturality]

end Ranges

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
