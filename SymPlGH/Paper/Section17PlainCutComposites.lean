module

public import SymPlGH.Evaluation.Symmetric.FermionNeutralFrame
public import SymPlGH.Evaluation.Symmetric.CentreCopyPoints
public import SymPlGH.Paper.Section17ClosuresAsTraces
public import SymPlGH.Paper.Section17CoordsMatrices
public import SymPlGH.Paper.Section17AdjointParity

/-!
# The composites of points on the regular fibre of a reading with any labels

In the plain case of Lemma 17.16(b) the kernel of the grading is trivial, the grading of the labels is trivial and the
wire `𝒜₀` is read through orthonormal points `u_n : 𝟙 → N` of the strand. On the regular fibre of a reading over any
pointed labels the component of a point `g : 𝟙 → N` at a label `a` is the coordinate vector of
`λ⁻¹ ≫ (g ▷ a) : a → N ⊗ a` (`ptComp`), and the component of a coordinate vector `x` of a finite `*`-algebra `A` is
the component of the point `Σ_n s x_n u_n` (`plainComp`, linear in `x`: `plainCompLin`).

* `leftMul_ptComp`: the product of two components is the component of the product of the points;
  `leftMul_plainComp`: the components carry the product of `A` to the product of the fibre when the points multiply
  with the coordinates of `A`.
* `dot_ptComp`, `dot_plainComp`: the components of orthonormal points are orthonormal, so the inner product of the
  components of `x` and `y` is `|s|² ⟨x, y⟩`.
* `unitVec_eq_ptComp`, `plainComp_unit`: the unit vector is the component of the read unit.
* `map_ptComp`: a generated map acts on a component by composition; `plainComp_vac`: the components lie in the range of
  the fibre of a map fixing the points; `plainComp_onto_vacRange`: the components are onto the range of the fibre of a
  map read as the projection onto the points.
* `map_J_ptComp`: a map passed literally by a point exchanges the tensor of its component with any vector;
  `closeRight_passage_plainComp`: the passage of the strand through itself, closed on the right by a standard cup, is
  the identity on the components (the trivial parity).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.PlainCut

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary (relTensorVec RegularFibre CupStandard)
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.GeneratedReading
open SymPlGH.Algebra.SuperStar
open scoped InnerProductSpace ComplexOrder

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (P : PointedLabels d Lab)
  {L : Type} {F : Alphabet L} (R : GeneratedReading d F)

section Coord

/-- **The coordinates of an arrow of a fibre** in the orthonormal basis of the regular fibre. -/
def plainCv {W : Word L} {a c : Lab} (h : P.obj a ⟶ R.w W ⊗ P.obj c) : P.Idx a (R.w W ⊗ P.obj c) → ℂ :=
  coord (R.basis P W a c) ((P.rowState a).vector _ h)

theorem decode_plainCv {W : Word L} {a c : Lab} (h : P.obj a ⟶ R.w W ⊗ P.obj c) :
    decode (R.basis P W a c) (plainCv P R h) = (P.rowState a).vector _ h := decode_coord _ _

theorem plainCv_decode {W : Word L} {a c : Lab} (x : P.Idx a (R.w W ⊗ P.obj c) → ℂ) :
    plainCv P R (((P.rowState a).vector _).symm (decode (R.basis P W a c) x)) = x := by
  unfold plainCv
  rw [LinearEquiv.apply_symm_apply, coord_decode]

theorem plainCv_injective {W : Word L} {a c : Lab} {h h' : P.obj a ⟶ R.w W ⊗ P.obj c}
    (e : plainCv P R h = plainCv P R h') : h = h' := by
  have e' := congrArg (decode (R.basis P W a c)) e
  rw [decode_plainCv, decode_plainCv] at e'
  exact ((P.rowState a).vector _).injective e'

theorem plainCv_add {W : Word L} {a c : Lab} (h h' : P.obj a ⟶ R.w W ⊗ P.obj c) :
    plainCv P R (h + h') = plainCv P R h + plainCv P R h' := by
  funext i
  simp [plainCv, coord, inner_add_right]

theorem plainCv_smul {W : Word L} {a c : Lab} (t : ℂ) (h : P.obj a ⟶ R.w W ⊗ P.obj c) :
    plainCv P R (t • h) = t • plainCv P R h := by
  funext i
  simp [plainCv, coord, inner_smul_right]

theorem plainCv_zero {W : Word L} {a c : Lab} : plainCv P R (0 : P.obj a ⟶ R.w W ⊗ P.obj c) = 0 := by
  simpa using plainCv_smul P R (0 : ℂ) (0 : P.obj a ⟶ R.w W ⊗ P.obj c)

theorem plainCv_sum {W : Word L} {a c : Lab} {κ : Type} (s : Finset κ) (h : κ → (P.obj a ⟶ R.w W ⊗ P.obj c)) :
    plainCv P R (∑ k ∈ s, h k) = ∑ k ∈ s, plainCv P R (h k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [plainCv_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, plainCv_add, ih]

/-- **The inner product of coordinates is the scalar of the arrows.** -/
theorem dot_plainCv {W : Word L} {a c : Lab} (h h' : P.obj a ⟶ R.w W ⊗ P.obj c) :
    star (plainCv P R h) ⬝ᵥ plainCv P R h' = P.coeff a (h' ≫ d.adjoint h) := by
  have e := (R.basis P W a c).sum_inner_mul_inner ((P.rowState a).vector _ h) ((P.rowState a).vector _ h')
  rw [ComplexDagger.RowState.inner_vector] at e
  refine Eq.trans ?_ e
  simp only [dotProduct, plainCv, coord, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_conj_symm, starRingEnd_apply, star_star]

/-- The fibre map acts on coordinate vectors as composition. -/
theorem fibreMap_plainCv {X Y : Word L} (g : F.homSpan X Y) {a c : Lab} (h : P.obj a ⟶ R.w X ⊗ P.obj c) :
    R.fibreMap P g a c *ᵥ plainCv P R h = plainCv P R (h ≫ (R.G g ▷ P.obj c)) := by
  rw [fibreMap_mulVec, decode_plainCv]
  rfl

/-- The tensor isometry acts on coordinate vectors as the tensor composite. -/
theorem fibreJ_plainCv (X Y : Word L) {a b c : Lab} (h : P.obj a ⟶ R.w X ⊗ P.obj b)
    (h' : P.obj b ⟶ R.w Y ⊗ P.obj c) :
    R.fibreJ P X Y a c *ᵥ relTensorVec b (plainCv P R h) (plainCv P R h') =
      plainCv P R (P.joinHom h h' ≫ ((R.e X Y).inv ▷ P.obj c)) := by
  rw [fibreJ_mulVec, decode_plainCv, decode_plainCv, joinV_apply]
  rfl

/-- The standard basis vector at the unit point is the coordinate vector of the unitor. -/
theorem unitPt_eq_plainCv (x : Lab) :
    (Pi.single (R.unitPt P x) 1 : P.Idx x (R.w .empty ⊗ P.obj x) → ℂ) =
      plainCv P R ((λ_ (P.obj x)).inv ≫ (R.e₀.inv ▷ P.obj x)) := by
  unfold plainCv
  rw [show (P.rowState x).vector _ ((λ_ (P.obj x)).inv ≫ (R.e₀.inv ▷ P.obj x)) = R.unitVecW P x from rfl,
    ← R.decode_unitPt P x, coord_decode]

end Coord

section Components

/-- **The arrow of a point at a label**: `λ⁻¹ ≫ (g ▷ a) : a → N ⊗ a`. -/
def ptHom {W : Q} (g : 𝟙_ Q ⟶ W) (x : Lab) : P.obj x ⟶ W ⊗ P.obj x := (λ_ (P.obj x)).inv ≫ (g ▷ P.obj x)

variable {N : Word L}

/-- **The component of a point** at a label, a vector of the regular fibre of `N` at `(a, a)`. -/
def ptComp (g : 𝟙_ Q ⟶ R.w N) (a : Lab) : (R.regularFibre P).Idx N a a → ℂ := plainCv P R (ptHom P g a)

theorem ptHom_add {W : Q} (g g' : 𝟙_ Q ⟶ W) (x : Lab) : ptHom P (g + g') x = ptHom P g x + ptHom P g' x := by
  simp [ptHom, MonoidalPreadditive.add_whiskerRight]

theorem ptHom_smul {W : Q} (t : ℂ) (g : 𝟙_ Q ⟶ W) (x : Lab) : ptHom P (t • g) x = t • ptHom P g x := by
  simp [ptHom, MonoidalLinear.smul_whiskerRight]

theorem ptComp_add (g g' : 𝟙_ Q ⟶ R.w N) (a : Lab) : ptComp P R (g + g') a = ptComp P R g a + ptComp P R g' a := by
  unfold ptComp
  rw [ptHom_add, plainCv_add]
  rfl

theorem ptComp_smul (t : ℂ) (g : 𝟙_ Q ⟶ R.w N) (a : Lab) : ptComp P R (t • g) a = t • ptComp P R g a := by
  unfold ptComp
  rw [ptHom_smul, plainCv_smul]
  rfl

theorem ptComp_sum (a : Lab) {κ : Type} (s : Finset κ) (x : κ → ℂ) (g : κ → (𝟙_ Q ⟶ R.w N)) :
    ptComp P R (∑ k ∈ s, x k • g k) a = ∑ k ∈ s, x k • ptComp P R (g k) a := by
  unfold ptComp ptHom
  rw [sum_whiskerRight, Preadditive.comp_sum]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul]
  rw [plainCv_sum]
  simp only [plainCv_smul]
  rfl

/-- The join of two point arrows, followed by a multiplication, is the arrow of the product of the points. -/
theorem joinHom_ptHom {W : Q} (m : W ⊗ W ⟶ W) (g g' : 𝟙_ Q ⟶ W) (x : Lab) :
    P.joinHom (ptHom P g x) (ptHom P g' x) ≫ (m ▷ P.obj x) = ptHom P ((λ_ (𝟙_ Q)).inv ≫ (g ⊗ₘ g') ≫ m) x := by
  simp only [PointedLabels.joinHom, ptHom, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    MonoidalCategory.tensorHom_def]
  monoidal

/-- **The product of two components is the component of the product of the points.** -/
theorem leftMul_ptComp (μ : F.homSpan (.tensor N N) N) (g g' : 𝟙_ Q ⟶ R.w N) (a : Lab) :
    (R.regularFibre P).leftMul μ (ptComp P R g a) a (ptComp P R g' a) =
      ptComp P R ((λ_ (𝟙_ Q)).inv ≫ (g ⊗ₘ g') ≫ R.pointMul μ) a := by
  unfold ptComp
  change R.fibreMap P μ _ _ *ᵥ (R.fibreJ P N N _ _ *ᵥ relTensorVec _ (plainCv P R _) (plainCv P R _)) = _
  rw [fibreJ_plainCv, fibreMap_plainCv, Category.assoc, ← comp_whiskerRight, joinHom_ptHom]

/-- **A generated map acts on a component by composition.** -/
theorem map_ptComp (f : F.homSpan N N) (g : 𝟙_ Q ⟶ R.w N) (a : Lab) :
    (R.regularFibre P).map f a a *ᵥ ptComp P R g a = ptComp P R (g ≫ R.G f) a := by
  unfold ptComp
  change R.fibreMap P f a a *ᵥ plainCv P R _ = _
  rw [fibreMap_plainCv]
  unfold ptHom
  rw [Category.assoc, ← comp_whiskerRight]

/-- The point arrows of two points pair through the adjoint as the points do. -/
theorem ptHom_comp_adjoint (g g' : 𝟙_ Q ⟶ R.w N) (x : Lab) :
    ptHom P g' x ≫ d.adjoint (ptHom P g x) = (λ_ (P.obj x)).inv ≫ ((g' ≫ d.adjoint g) ▷ P.obj x) ≫ (λ_ (P.obj x)).hom := by
  simp only [ptHom, d.adjoint_comp, d.adjoint_whiskerRight, comp_whiskerRight, Category.assoc]
  rw [show d.adjoint (λ_ (P.obj x)).inv = (λ_ (P.obj x)).hom by rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]]

/-- **The components of two points pair with the scalar of the points.** -/
theorem dot_ptComp (g g' : 𝟙_ Q ⟶ R.w N) (a : Lab) {t : ℂ} (h : g' ≫ d.adjoint g = t • 𝟙 _) :
    star (ptComp P R g a) ⬝ᵥ ptComp P R g' a = t := by
  unfold ptComp
  refine (dot_plainCv P R _ _).trans ?_
  rw [ptHom_comp_adjoint, h]
  simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id]
  exact P.coeff_eq _ rfl

/-- **The unit vector is the component of the read unit.** -/
theorem unitVec_eq_ptComp (η : F.homSpan .empty N) (a : Lab) :
    (R.regularFibre P).unitVec η a = ptComp P R (R.e₀.inv ≫ R.G η) a := by
  change R.fibreMap P η a a *ᵥ (Pi.single (R.unitPt P a) 1) = _
  rw [unitPt_eq_plainCv, fibreMap_plainCv, ptComp, ptHom, comp_whiskerRight, Category.assoc]

/-- An arrow into the unit fibre followed by a point is its coefficient times the point arrow. -/
theorem ptHom_coeff {x : Lab} (y : P.obj x ⟶ 𝟙_ Q ⊗ P.obj x) (g : 𝟙_ Q ⟶ R.w N) :
    y ≫ (g ▷ P.obj x) = P.coeff x (y ≫ (λ_ _).hom) • ptHom P g x := by
  conv_lhs => rw [P.unit_fibre_diag y]
  rw [Linear.smul_comp]
  rfl

variable {k : ℕ} (u : Fin k → (𝟙_ Q ⟶ R.w N))

/-- **The components of points resolving a projection span the range of its fibre.** -/
theorem ptComp_span (f : F.homSpan N N) (hf : R.G f = pointsProj d u) (a : Lab)
    (v : (R.regularFibre P).Idx N a a → ℂ) (hv : (R.regularFibre P).map f a a *ᵥ v = v) :
    ∃ c : Fin k → ℂ, v = ptComp P R (coordPt u c) a := by
  set h : P.obj a ⟶ R.w N ⊗ P.obj a := ((P.rowState a).vector _).symm (decode (R.basis P N a a) v)
  have hvh : v = plainCv P R h := (plainCv_decode P R v).symm
  have hfix : h ≫ (pointsProj d u ▷ P.obj a) = h := by
    refine plainCv_injective P R ?_
    rw [← hf, ← fibreMap_plainCv, ← hvh]
    exact hv
  refine ⟨fun i => P.coeff a ((h ≫ (d.adjoint (u i) ▷ P.obj a)) ≫ (λ_ _).hom), ?_⟩
  rw [coordPt_apply, ptComp_sum, hvh]
  conv_lhs => rw [← hfix]
  rw [pointsProj, sum_whiskerRight, Preadditive.comp_sum, plainCv_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comp_whiskerRight, ← Category.assoc, ptHom_coeff, plainCv_smul]
  rfl

end Components

section Coordinates

variable {N : Word L} {A : FinSuperStarAlgebra} (u : Fin A.N → (𝟙_ Q ⟶ R.w N)) (s : ℂ)

/-- **The component of a coordinate vector** at a label: the component of the point `Σ_n s x_n u_n`. -/
def plainComp (x : Fin A.N → ℂ) (a : Lab) : (R.regularFibre P).Idx N a a → ℂ := ptComp P R (coordPt u (s • x)) a

/-- **The component map at a label**, linear in the coordinates. -/
def plainCompLin (a : Lab) : (Fin A.N → ℂ) →ₗ[ℂ] ((R.regularFibre P).Idx N a a → ℂ) where
  toFun x := plainComp P R u s x a
  map_add' x y := by simp only [plainComp, smul_add, map_add, ptComp_add]
  map_smul' t x := by simp only [plainComp, smul_comm s t x, map_smul, ptComp_smul, RingHom.id_apply]

theorem plainCompLin_apply (a : Lab) (x : Fin A.N → ℂ) : plainCompLin P R u s a x = plainComp P R u s x a := rfl

variable {u s}

/-- **The components carry the product of the coordinate algebra to the product of the fibre**, when the points
multiply with the coordinates of `A`. -/
theorem leftMul_plainComp (μ : F.homSpan (.tensor N N) N)
    (hprod : ∀ x y, (λ_ (𝟙_ Q)).inv ≫ (coordPt u (s • x) ⊗ₘ coordPt u (s • y)) ≫ R.pointMul μ =
      coordPt u (s • A.mul x y)) (x y : Fin A.N → ℂ) (a : Lab) :
    (R.regularFibre P).leftMul μ (plainComp P R u s x a) a (plainComp P R u s y a) = plainComp P R u s (A.mul x y) a := by
  unfold plainComp
  rw [leftMul_ptComp, hprod]

/-- **The components of orthonormal points are orthogonal**, with the inner product `|s|² ⟨x, y⟩`. -/
theorem dot_plainComp (horth : ∀ i j, u j ≫ d.adjoint (u i) = if i = j then 𝟙 _ else 0) (x y : Fin A.N → ℂ) (a : Lab) :
    star (plainComp P R u s x a) ⬝ᵥ plainComp P R u s y a = (star s * s) * FinSuperStarAlgebra.inner x y := by
  unfold plainComp
  refine dot_ptComp P R _ _ a ?_
  rw [coordPt_comp_adjoint_coordPt horth]
  congr 1
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, FinSuperStarAlgebra.inner]
  ring

/-- **The component of the unit coordinates is the unit vector**, when the read unit has the coordinates `s A.u`. -/
theorem plainComp_unit (η : F.homSpan .empty N) (hη : R.e₀.inv ≫ R.G η = coordPt u (s • A.u)) (a : Lab) :
    plainComp P R u s A.u a = (R.regularFibre P).unitVec η a := by
  rw [unitVec_eq_ptComp, hη]
  rfl

/-- **The components lie in the range of the fibre of a map fixing the points.** -/
theorem plainComp_vac (f : F.homSpan N N) (hu : ∀ i, u i ≫ R.G f = u i) (x : Fin A.N → ℂ) (a : Lab) :
    (R.regularFibre P).map f a a *ᵥ plainComp P R u s x a = plainComp P R u s x a := by
  unfold plainComp
  rw [map_ptComp, coordPt_apply, Preadditive.sum_comp]
  simp only [Linear.smul_comp, hu]

/-- **The components are onto the range of the fibre of a map read as the projection onto the points.** -/
theorem plainComp_onto_vacRange (hs : s ≠ 0) (f : F.homSpan N N) (hf : R.G f = pointsProj d u) (a : Lab)
    (v : (R.regularFibre P).Idx N a a → ℂ) (hv : (R.regularFibre P).map f a a *ᵥ v = v) :
    ∃ x : Fin A.N → ℂ, v = plainComp P R u s x a := by
  obtain ⟨c, rfl⟩ := ptComp_span P R u f hf a v hv
  refine ⟨s⁻¹ • c, ?_⟩
  unfold plainComp
  rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- **The component map is injective** on orthonormal points with `s ≠ 0`. -/
theorem plainComp_injective (horth : ∀ i j, u j ≫ d.adjoint (u i) = if i = j then 𝟙 _ else 0) (hs : s ≠ 0)
    (a : Lab) (x : Fin A.N → ℂ) (h0 : plainComp P R u s x a = 0) : x = 0 := by
  have e := dot_plainComp P R (u := u) (s := s) horth x x a
  rw [h0, star_zero, zero_dotProduct] at e
  have hss : star s * s ≠ 0 := mul_ne_zero (star_ne_zero.mpr hs) hs
  have hxx : FinSuperStarAlgebra.inner x x = 0 := by
    rcases mul_eq_zero.mp e.symm with h | h
    · exact absurd h hss
    · exact h
  exact dotProduct_star_self_eq_zero.mp hxx

end Coordinates

section Passage

variable {N Y : Word L}

/-- **The categorical passage of a point**: the arrow of `g` at `x` joined with `h`, followed by the passage, is `h`
joined with the arrow of `g` at `y`. -/
theorem ptHom_pass (c : F.homSpan (.tensor N Y) (.tensor Y N)) {g : 𝟙_ Q ⟶ R.w N} (hg : R.PointPasses g (R.G c))
    (x y : Lab) (h : P.obj x ⟶ R.w Y ⊗ P.obj y) :
    (P.joinHom (ptHom P g x) h ≫ ((R.e N Y).inv ▷ P.obj y)) ≫ (R.G c ▷ P.obj y) =
      P.joinHom h (ptHom P g y) ≫ ((R.e Y N).inv ▷ P.obj y) := by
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
  simp only [PointedLabels.joinHom, ptHom, Category.assoc, ew]
  exact (reassoc_of% core) _

/-- **The passage of a point on the fibre**: when `g` passes `c` literally, `F(c) J(g_b ⊗ z) = J(z ⊗ g_e)`. -/
theorem map_J_ptComp (c : F.homSpan (.tensor N Y) (.tensor Y N)) {g : 𝟙_ Q ⟶ R.w N} (hg : R.PointPasses g (R.G c))
    (b e : Lab) (z : (R.regularFibre P).Idx Y b e → ℂ) :
    (R.regularFibre P).map c b e *ᵥ ((R.regularFibre P).J N Y b e *ᵥ relTensorVec b (ptComp P R g b) z) =
      (R.regularFibre P).J Y N b e *ᵥ relTensorVec e z (ptComp P R g e) := by
  set h : P.obj b ⟶ R.w Y ⊗ P.obj e := ((P.rowState b).vector _).symm (decode (R.basis P Y b e) z)
  have hz : z = plainCv P R h := (plainCv_decode P R z).symm
  rw [hz]
  change R.fibreMap P c b e *ᵥ (R.fibreJ P N Y b e *ᵥ relTensorVec b (plainCv P R _) (plainCv P R h)) =
    R.fibreJ P Y N b e *ᵥ relTensorVec e (plainCv P R h) (plainCv P R _)
  rw [fibreJ_plainCv, fibreJ_plainCv, fibreMap_plainCv, ptHom_pass P R c hg b e h]

variable {A : FinSuperStarAlgebra} {u : Fin A.N → (𝟙_ Q ⟶ R.w N)} {s : ℂ}

/-- **The passage of the components**: when the points pass `c` literally, `F(c) J(ξ_b ⊗ z) = J(z ⊗ ξ_e)` for the
component `ξ` of every coordinate vector. -/
theorem map_J_plainComp (c : F.homSpan (.tensor N Y) (.tensor Y N)) (hu : ∀ i, R.PointPasses (u i) (R.G c))
    (x : Fin A.N → ℂ) (b e : Lab) (z : (R.regularFibre P).Idx Y b e → ℂ) :
    (R.regularFibre P).map c b e *ᵥ ((R.regularFibre P).J N Y b e *ᵥ relTensorVec b (plainComp P R u s x b) z) =
      (R.regularFibre P).J Y N b e *ᵥ relTensorVec e z (plainComp P R u s x e) := by
  unfold plainComp
  rw [coordPt_apply, ptComp_sum, ptComp_sum, SymPlGH.Paper.CoordsMatrices.relTensorVec_sum_smul_left, Matrix.mulVec_sum,
    Matrix.mulVec_sum, SymPlGH.Paper.CoordsMatrices.relTensorVec_sum_smul_right, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, map_J_ptComp P R c (hu k) b e z]

/-- **The closed passage is the identity on the components** (Lemma 17.18 (i) with the trivial parity): when the
points pass the passage `c` of the strand through itself literally and the cup `ω` is standard, the coordinates of
`closeRight ω c` at `b` fix the component of every coordinate vector. -/
theorem closeRight_passage_plainComp {Nb : Word L} (c : F.homSpan (.tensor N N) (.tensor N N))
    (hu : ∀ i, R.PointPasses (u i) (R.G c)) (ω : F.homSpan .empty (.tensor N Nb))
    (hω : CupStandard (R.regularFibre P) ω) (b : Lab) (x : Fin A.N → ℂ) :
    (R.regularFibre P).map (SymPlGH.Paper.Section17.closeRight ω c) b b *ᵥ plainComp P R u s x b =
      plainComp P R u s x b := by
  have pass : ∀ e (z : (R.regularFibre P).Idx N b e → ℂ),
      (((R.regularFibre P).J N N b e)ᴴ * (R.regularFibre P).map c b e * (R.regularFibre P).J N N b e) *ᵥ
          relTensorVec (I₁ := fun m => (R.regularFibre P).Idx N b m) (I₂ := fun m => (R.regularFibre P).Idx N m e) b
            (plainComp P R u s x b) z =
        relTensorVec (I₁ := fun m => (R.regularFibre P).Idx N b m) (I₂ := fun m => (R.regularFibre P).Idx N m e) e z
          (plainComp P R u s x e) := by
    intro e z
    have h := map_J_plainComp P R (s := s) c hu x b e z
    have h2 := congrArg (fun w => ((R.regularFibre P).J N N b e)ᴴ *ᵥ w) h
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    refine h2.trans ?_
    rw [Matrix.mulVec_mulVec, ((R.regularFibre P).j_unitary N N b e).1, Matrix.one_mulVec]
  funext i'
  have entry : ∀ i, (R.regularFibre P).map (SymPlGH.Paper.Section17.closeRight ω c) b b i' i =
      ∑ e, ∑ k : (R.regularFibre P).Idx N b e,
        (((R.regularFibre P).J N N b e)ᴴ * (R.regularFibre P).map c b e * (R.regularFibre P).J N N b e)
          ⟨b, (i', k)⟩ ⟨b, (i, k)⟩ :=
    fun i => SymPlGH.Paper.Section17.CupStandard.map_closeRight (R.regularFibre P) hω c b b i' i
  rw [SymPlGH.Paper.Section17Steps.mulVec_apply_sum]
  refine (Finset.sum_congr rfl (fun i _ => congrArg (fun t => t * plainComp P R u s x b i) (entry i))).trans ?_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have each : ∀ e, ∑ i, ∑ k : (R.regularFibre P).Idx N b e,
      (((R.regularFibre P).J N N b e)ᴴ * (R.regularFibre P).map c b e * (R.regularFibre P).J N N b e)
        ⟨b, (i', k)⟩ ⟨b, (i, k)⟩ * plainComp P R u s x b i =
      ∑ k : (R.regularFibre P).Idx N b e,
        (relTensorVec (I₁ := fun m => (R.regularFibre P).Idx N b m) (I₂ := fun m => (R.regularFibre P).Idx N m e) e
          (Pi.single k 1) (plainComp P R u s x e)) ⟨b, (i', k)⟩ := by
    intro e
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← pass e, SymPlGH.Paper.Section17Steps.mulVec_relTensorVec_single]
  simp_rw [each]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single i']
    · simp [relTensorVec]
    · intro k _ hk
      simp [relTensorVec, Pi.single_apply, Ne.symm hk]
    · simp
  · intro e _ he
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [relTensorVec, dite_eq_right_iff]
    exact fun h => absurd h (Ne.symm he)
  · simp

end Passage

end SymPlGH.Paper.PlainCut
