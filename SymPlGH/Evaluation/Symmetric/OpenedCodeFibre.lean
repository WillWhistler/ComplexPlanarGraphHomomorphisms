module

public import SymPlGH.Evaluation.Symmetric.LabelRegularFibre
public import SymPlGH.Evaluation.Ordinary.FermionicPalette
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreCodeCoord
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Center

/-!
# The opened points of the code in the regular fibre

See Theorem 13.16 and Lemmas 17.16, 17.19 and 17.27.

Let `R` be a reading of the generated maps of a typed alphabet with a code letter `κ = none` in a
pointed dagger category, and let the code object `w κ` carry opened points
`p_i : 𝟙 → w κ` that are orthonormal (`p_j ≫ p_i† = [i = j]`) and complete (`Σ p_i† ≫ p_i = 1`,
Theorem 13.16: the opened points form a basis of the fibre of the code). In the regular fibre of Lemma 17.16:

* the fibre of the code letter vanishes between distinct labels and at a label `a` has the
  orthonormal basis of the vectors `λ⁻¹ ≫ (p_i ▷ a)` (`GeneratedReading.openedCodeFibre`);
* if the code is central, with a half-braiding `c_(K,Y)` for which the opened points are central,
  `(p ▷ Y) ≫ c_(K,Y) = λ ≫ ρ⁻¹ ≫ (Y ◁ p)` (`CentralPoints`), and the reading sends the passage of the
  code past a letter `y` and past the code to this half-braiding, these passages are literal at the
  opened points (`GeneratedReading.crossKY_literal`, `GeneratedReading.crossKK_literal`,
  `PointedLabels.join_point_half`). In a braided category the braiding is such a half-braiding
  (`OpenedPoints.central`).

* if COPY and the counit of the code read as the grouplike copy and counit of the opened points
  (`p_i ≫ COPY = p_i ⊗ p_i`, `p_i ≫ ε = 1`), they are literal at the opened points
  (`GeneratedReading.copy_literal`, `GeneratedReading.counit_literal`).

`codeFibreLiteral_plain` is the resulting fact for the labelled super fibre of every palette package
on this regular fibre.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open scoped Matrix Kronecker InnerProductSpace

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

namespace PointedLabels

variable {d : MonoidalDagger Q} {Lab : Type} (P : PointedLabels d Lab)

/-- The vector of a point `p : 𝟙 → K` at a label `a`: `λ⁻¹ ≫ (p ▷ a) : a → K ⊗ a`. -/
abbrev pointHom {K : Q} (p : 𝟙_ Q ⟶ K) (a : Lab) : P.obj a ⟶ K ⊗ P.obj a :=
  (λ_ (P.obj a)).inv ≫ (p ▷ P.obj a)

/-- **Joining a central point and passing it by the half-braiding is joining it on the other side**:
if the point `p : 𝟙 → K` is central for the half-braiding `h` of `K` with `Y`, that is
`(p ▷ Y) ≫ h = λ ≫ ρ⁻¹ ≫ (Y ◁ p)`, then `join(p_a, u) ≫ (h ▷ c) = join(u, p_c)`. -/
theorem join_point_half {K Y : Q} (p : 𝟙_ Q ⟶ K) (h : K ⊗ Y ⟶ Y ⊗ K)
    (hp : (p ▷ Y) ≫ h = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ p)) {a c : Lab} (u : P.obj a ⟶ Y ⊗ P.obj c) :
    P.joinHom (P.pointHom p a) u ≫ (h ▷ P.obj c) = P.joinHom u (P.pointHom p c) := by
  unfold joinHom pointHom
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight, hp, associator_inv_naturality_middle]
  simp only [comp_whiskerRight]
  congr 1
  simp only [← Category.assoc]
  congr 1
  monoidal

/-- In a braided category every arrow out of the unit is central for the braiding. -/
theorem point_braiding [BraidedCategory Q] {K : Q} (p : 𝟙_ Q ⟶ K) (Y : Q) :
    (p ▷ Y) ≫ (β_ K Y).hom = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ p) := by
  rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left, Category.assoc]

end PointedLabels

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]

/-- **Opened points of the code object** (Theorem 13.16): arrows `p_i : 𝟙 → K` that are orthonormal,
`p_j ≫ p_i† = [i = j]`, and complete, `Σ_i p_i† ≫ p_i = 1_K`. -/
structure OpenedPoints (d : MonoidalDagger Q) (K : Q) (D : ℕ) where
  /-- The opened points. -/
  pt : Fin D → (𝟙_ Q ⟶ K)
  /-- The opened points are orthonormal. -/
  orth : ∀ i j, pt j ≫ d.adjoint (pt i) = if i = j then 𝟙 _ else 0
  /-- The opened points are complete. -/
  complete : ∑ i, d.adjoint (pt i) ≫ pt i = 𝟙 K

namespace OpenedPoints

variable {d : MonoidalDagger Q} {K : Q} {D : ℕ} (O : OpenedPoints d K D) {Lab : Type}
  (P : PointedLabels d Lab)

/-- The adjoint of the inverse left unitor is the left unitor. -/
theorem adjoint_leftUnitor_inv (X : Q) : d.adjoint (λ_ X).inv = (λ_ X).hom := by
  rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]

/-- The vector of the opened point `i` at the label `a`. -/
def pvec (a : Lab) (i : Fin D) : P.Vec a (K ⊗ P.obj a) :=
  (P.rowState a).vector _ (P.pointHom (O.pt i) a)

/-- The opened point vectors at a label are orthonormal by their inner products. -/
theorem pvec_inner (a : Lab) (i j : Fin D) :
    inner ℂ (O.pvec P a i) (O.pvec P a j) = if i = j then 1 else 0 := by
  rw [pvec, pvec, ComplexDagger.RowState.inner_vector]
  change P.coeff a _ = _
  have h : P.pointHom (O.pt j) a ≫ d.adjoint (P.pointHom (O.pt i) a) =
      (if i = j then (1 : ℂ) else 0) • 𝟙 (P.obj a) := by
    rw [PointedLabels.pointHom, PointedLabels.pointHom, d.adjoint_comp, d.adjoint_whiskerRight,
      adjoint_leftUnitor_inv, Category.assoc, ← comp_whiskerRight_assoc, O.orth]
    split_ifs
    · rw [id_whiskerRight, Category.id_comp, Iso.inv_hom_id, one_smul]
    · rw [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero, zero_smul]
  rw [h]
  exact P.coeff_eq a rfl

/-- The opened point vectors at a label are orthonormal. -/
theorem pvec_orthonormal (a : Lab) : Orthonormal ℂ (O.pvec P a) := by
  rw [orthonormal_iff_ite]
  exact O.pvec_inner P a

/-- **Every arrow from a label into `K ⊗ b` is a combination of the opened points**, and is zero
when the labels differ. -/
theorem hom_eq_sum (a b : Lab) (f : P.obj a ⟶ K ⊗ P.obj b) :
    f = ∑ i, (f ≫ (d.adjoint (O.pt i) ▷ P.obj b)) ≫ (O.pt i ▷ P.obj b) := by
  calc f = f ≫ (𝟙 K ▷ P.obj b) := by rw [id_whiskerRight, Category.comp_id]
    _ = _ := by
      rw [← O.complete, CategoryTheory.sum_whiskerRight, Preadditive.comp_sum]
      simp only [comp_whiskerRight, Category.assoc]

include O in
/-- Every vector from a label to the code tensor a different label is zero. -/
theorem vec_eq_zero_of_ne {a b : Lab} (hab : a ≠ b) (x : P.Vec a (K ⊗ P.obj b)) : x = 0 := by
  obtain ⟨f, rfl⟩ := ((P.rowState a).vector _).surjective x
  rw [OpenedPoints.hom_eq_sum O P a b f]
  simp only [P.unit_fibre_off hab, Limits.zero_comp, Finset.sum_const_zero, map_zero]

/-- The opened point vectors at a label span the diagonal Hom space. -/
theorem pvec_span (a : Lab) : ⊤ ≤ Submodule.span ℂ (Set.range (O.pvec P a)) := by
  intro x _
  obtain ⟨f, rfl⟩ := ((P.rowState a).vector _).surjective x
  rw [OpenedPoints.hom_eq_sum O P a a f, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [P.unit_fibre_diag (f ≫ (d.adjoint (O.pt i) ▷ P.obj a)), Linear.smul_comp, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

include O in
/-- The orthonormal basis of the opened points at a label. -/
def pbasis (a : Lab) : OrthonormalBasis (Fin D) ℂ (P.Vec a (K ⊗ P.obj a)) :=
  OrthonormalBasis.mk (O.pvec_orthonormal P a) (O.pvec_span P a)

include O in
/-- The diagonal Hom space at a label has dimension the number of opened points. -/
theorem finrank_diag (a : Lab) : Module.finrank ℂ (P.Vec a (K ⊗ P.obj a)) = D := by
  rw [← finrank_euclideanSpace_fin (𝕜 := ℂ) (n := D)]
  exact (OpenedPoints.pbasis O P a).repr.toLinearEquiv.finrank_eq

include O in
/-- The fibre of the code between distinct labels is zero. -/
theorem finrank_off {a b : Lab} (hab : a ≠ b) : Module.finrank ℂ (P.Vec a (K ⊗ P.obj b)) = 0 := by
  have : Subsingleton (P.Vec a (K ⊗ P.obj b)) :=
    ⟨fun x y => by rw [OpenedPoints.vec_eq_zero_of_ne O P hab x, OpenedPoints.vec_eq_zero_of_ne O P hab y]⟩
  exact Module.finrank_zero_of_subsingleton

end OpenedPoints

/-- **The opened points of a central code** (Section 17 and Theorem 17.5): orthonormal complete opened points of
`K`, a half-braiding of `K` with every object, natural in the object, and the opened points central
for it. -/
structure CentralPoints (d : MonoidalDagger Q) (K : Q) (D : ℕ) extends OpenedPoints d K D where
  /-- The half-braiding of the code. -/
  half : ∀ Y : Q, K ⊗ Y ≅ Y ⊗ K
  /-- The half-braiding is natural. -/
  half_natural : ∀ {Y Y' : Q} (f : Y ⟶ Y'), (K ◁ f) ≫ (half Y').hom = (half Y).hom ≫ (f ▷ K)
  /-- The opened points are central. -/
  pt_central : ∀ (i : Fin D) (Y : Q), (pt i ▷ Y) ≫ (half Y).hom = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ pt i)

/-- In a braided category, opened points are central for the braiding. -/
def OpenedPoints.central [BraidedCategory Q] {d : MonoidalDagger Q} {K : Q} {D : ℕ}
    (O : OpenedPoints d K D) : CentralPoints d K D where
  toOpenedPoints := O
  half Y := β_ K Y
  half_natural f := BraidedCategory.braiding_naturality_right K f
  pt_central i Y := PointedLabels.point_braiding (O.pt i) Y

/-! ## The opened points in the regular fibre of a reading -/

namespace GeneratedReading

variable {d : MonoidalDagger Q} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (P : PointedLabels d Lab)
  {ι : Type} {F : Alphabet (Option ι)} (R : GeneratedReading d F) {D : ℕ}
  (O : OpenedPoints d (R.w (.letter none)) D)

/-- The coordinates of the opened point `i` at the label `a` in the regular fibre. -/
def pointVec (a : Lab) (i : Fin D) : P.Idx a (R.w (.letter none) ⊗ P.obj a) → ℂ :=
  coord (R.basis P (.letter none) a a) (O.pvec P a i)

/-- Decoding the point vectors of the code at a label gives the opened point vectors. -/
theorem decode_pointVec (a : Lab) (i : Fin D) :
    decode (R.basis P (.letter none) a a) (R.pointVec P O a i) = O.pvec P a i :=
  decode_coord _ _

/-- The point vectors at a label are orthonormal. -/
theorem pointVec_orthonormal (a : Lab) (i j : Fin D) :
    ∑ k, star (R.pointVec P O a i k) * R.pointVec P O a j k = if i = j then 1 else 0 := by
  rw [← O.pvec_inner P a i j, ← (R.basis P (.letter none) a a).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [pointVec, coord]
  rw [← inner_conj_symm (O.pvec P a i)]
  rfl

/-- **The code letter in the regular fibre** (Theorem 13.16): neutral, with the opened points as an
orthonormal basis of the diagonal fibre, in every labelled super fibre of a palette package on the
regular fibre. -/
def openedCodeFibre {line neutral evenSort : Option ι → Prop}
    {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
    (PP : Ordinary.PlainPalette (R.regularFibre P) line neutral evenSort reader) :
    CodeFibre PP.toLabelled D where
  neutral a b hab := by
    change IsEmpty (Fin (Module.finrank ℂ (P.Vec a (R.w (.letter none) ⊗ P.obj b))))
    rw [O.finrank_off P hab]
    infer_instance
  pv a i := R.pointVec P O a i
  pv_orthonormal a i j := R.pointVec_orthonormal P O a i j
  pv_card a := by
    change Fintype.card (Fin (Module.finrank ℂ (P.Vec a (R.w (.letter none) ⊗ P.obj a)))) = D
    rw [Fintype.card_fin, O.finrank_diag P a]

variable {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (PP : Ordinary.PlainPalette (R.regularFibre P) line neutral evenSort reader)

/-- **The passage of the code past a letter read as the half-braiding is literal at the opened points.** -/
theorem crossKY_literal (Z : CentralPoints d (R.w (.letter none)) D) (y : ι)
    (g : F.homSpan (.tensor (.letter none) (.letter (some y))) (.tensor (.letter (some y)) (.letter none)))
    (hg : R.G g = (R.e (.letter none) (.letter (some y))).hom ≫
      (Z.half (R.w (.letter (some y)))).hom ≫ (R.e (.letter (some y)) (.letter none)).inv) :
    CrossKYLiteral (R.openedCodeFibre P Z.toOpenedPoints PP) y g := by
  intro a c i
  change ∀ v : P.Idx a (R.w (.letter (some y)) ⊗ P.obj c) → ℂ,
    R.fibreMap P g a c *ᵥ (R.fibreJ P _ _ a c *ᵥ Ordinary.relTensorVec
      (I₁ := fun m => P.Idx a (R.w (.letter none) ⊗ P.obj m))
      (I₂ := fun m => P.Idx m (R.w (.letter (some y)) ⊗ P.obj c)) a (R.pointVec P Z.toOpenedPoints a i) v) =
    R.fibreJ P _ _ a c *ᵥ Ordinary.relTensorVec
      (I₁ := fun m => P.Idx a (R.w (.letter (some y)) ⊗ P.obj m))
      (I₂ := fun m => P.Idx m (R.w (.letter none) ⊗ P.obj c)) c v (R.pointVec P Z.toOpenedPoints c i)
  intro v
  rw [R.fibreJ_mulVec, R.fibreMap_mulVec, decode_coord, R.fibreJ_mulVec, R.decode_pointVec,
    R.decode_pointVec]
  congr 1
  obtain ⟨u, hu⟩ := ((P.rowState a).vector _).surjective (decode (R.basis P (.letter (some y)) a c) v)
  rw [← hu, OpenedPoints.pvec, OpenedPoints.pvec, R.joinV_apply, R.joinV_apply,
    ComplexDagger.RowState.right_vector, hg, Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id_assoc,
    comp_whiskerRight, ← Category.assoc, P.join_point_half _ _ (Z.pt_central i _)]

/-- **The passage of the code past the code read as the half-braiding is literal at the opened points.** -/
theorem crossKK_literal (Z : CentralPoints d (R.w (.letter none)) D)
    (g : F.homSpan (.tensor (.letter none) (.letter none)) (.tensor (.letter none) (.letter none)))
    (hg : R.G g = (R.e (.letter none) (.letter none)).hom ≫
      (Z.half (R.w (.letter none))).hom ≫ (R.e (.letter none) (.letter none)).inv) :
    CrossKKLiteral (R.openedCodeFibre P Z.toOpenedPoints PP) g := by
  intro a i j
  change R.fibreMap P g a a *ᵥ (R.fibreJ P _ _ a a *ᵥ Ordinary.relTensorVec
      (I₁ := fun m => P.Idx a (R.w (.letter none) ⊗ P.obj m))
      (I₂ := fun m => P.Idx m (R.w (.letter none) ⊗ P.obj a)) a (R.pointVec P Z.toOpenedPoints a i) (R.pointVec P Z.toOpenedPoints a j)) =
    R.fibreJ P _ _ a a *ᵥ Ordinary.relTensorVec
      (I₁ := fun m => P.Idx a (R.w (.letter none) ⊗ P.obj m))
      (I₂ := fun m => P.Idx m (R.w (.letter none) ⊗ P.obj a)) a (R.pointVec P Z.toOpenedPoints a j) (R.pointVec P Z.toOpenedPoints a i)
  rw [R.fibreJ_mulVec, R.fibreMap_mulVec, decode_coord, R.fibreJ_mulVec, R.decode_pointVec,
    R.decode_pointVec]
  congr 1
  rw [OpenedPoints.pvec, OpenedPoints.pvec, R.joinV_apply, R.joinV_apply,
    ComplexDagger.RowState.right_vector, hg, Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id_assoc,
    comp_whiskerRight, ← Category.assoc, P.join_point_half _ _ (Z.pt_central i _)]

/-- **COPY of the code read as the grouplike copy of the opened points is literal at them.** -/
theorem copy_literal (copy : F.homSpan (.letter none) (.tensor (.letter none) (.letter none)))
    (hcopy : ∀ i, O.pt i ≫ R.G copy = (λ_ (𝟙_ Q)).inv ≫ (O.pt i ⊗ₘ O.pt i) ≫
      (R.e (.letter none) (.letter none)).inv) :
    CopyLiteral (R.openedCodeFibre P O PP) copy := by
  intro a i
  change R.fibreMap P copy a a *ᵥ R.pointVec P O a i =
    R.fibreJ P _ _ a a *ᵥ Ordinary.relTensorVec
      (I₁ := fun m => P.Idx a (R.w (.letter none) ⊗ P.obj m))
      (I₂ := fun m => P.Idx m (R.w (.letter none) ⊗ P.obj a)) a (R.pointVec P O a i) (R.pointVec P O a i)
  rw [R.fibreJ_mulVec, R.fibreMap_mulVec, R.decode_pointVec]
  congr 1
  rw [OpenedPoints.pvec, R.joinV_apply, ComplexDagger.RowState.right_vector]
  congr 1
  rw [PointedLabels.pointHom, Category.assoc, ← comp_whiskerRight, hcopy]
  unfold PointedLabels.joinHom
  have key : (O.pt i ▷ P.obj a) ≫ (R.w (.letter none) ◁ (λ_ (P.obj a)).inv) =
      (𝟙_ Q ◁ (λ_ (P.obj a)).inv) ≫ (O.pt i ▷ (𝟙_ Q ⊗ P.obj a)) := (whisker_exchange _ _).symm
  rw [tensorHom_def]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% key]
  monoidal

/-- **The counit of the code read as the counit of the opened points is one at each.** -/
theorem counit_literal (counit : F.homSpan (.letter none) .empty)
    (hcounit : ∀ i, O.pt i ≫ R.G counit = R.e₀.inv) :
    CounitLiteral (R.openedCodeFibre P O PP) counit := by
  intro a i
  change R.fibreMap P counit a a *ᵥ R.pointVec P O a i = Pi.single (R.unitPt P a) 1
  rw [R.fibreMap_mulVec, R.decode_pointVec, ← coord_decode (R.basis P .empty a a) (Pi.single _ 1),
    R.decode_unitPt]
  congr 1
  rw [OpenedPoints.pvec, ComplexDagger.RowState.right_vector, PointedLabels.pointHom, Category.assoc,
    ← comp_whiskerRight, hcounit]
  rfl

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
