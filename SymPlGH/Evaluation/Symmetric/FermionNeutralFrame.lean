module

public import SymPlGH.Evaluation.Symmetric.FermionNeutralComponents
public import SymPlGH.Evaluation.Ordinary.FermionPairParts
public import SymPlGH.Evaluation.Ordinary.NeutralFrame

/-!
# The neutral fibre of the fermionic fibre is `N_cat` at every label

See Lemma 17.16: `N^+ = 1^(+m)` and `N^- = f^(+m')` in `Z(C_2)`, the even part of `F'(N)_(b,b)` is `Hom(b, N^+ ⊗ b) =
k^m` and its odd part is `Hom(b, N^- ⊗ f ⊗ b) = k^(m')`, `a ↦ a_b` is a bijection of each graded part, and `(a c)_b =
F'(μ) J(a_b ⊗ c_b)`.

Read a word `N` with a product `μ` in a pointed dagger category with a fermion acting on the labels from both sides
(`LeftFermion`). Let `u_i : 𝟙 → N` and `v_j : f → N` be orthonormal even and odd points whose projections resolve the
fibres of `N` at the labels `(b, b)` (Lemma 17.16: `N⁺ = 1^m`, `N⁻ = f^{m'}`). The components of the points at a
label (`evenComp`, `oddComp`) are an orthonormal basis of the fibre over the pairs at `(b, b)`, the even points on the
exponent `0` and the odd points on the exponent `1` (`comp_orthonormal`, `comp_span`). The product of two components
is the component of the product of the points (`leftMul_evenComp_evenComp`, …, `leftMul_oddComp_oddComp`, through
`ε⁻¹` for two odd points), the unit vector is the component of the unit (`unitVec_eq_evenComp`), and the parity is
`(-1)^s` on the exponent `s`. So when the products and the unit of the points are combinations of the points with
scalar coefficients (the centre morphisms `1 → N` and `f → N` of `N_cat`), the components are a neutral frame of the
fibre over the pairs (`neutralFrame`): the fibres of `N` at all labels are one superalgebra `N_cat`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary (flipLabel relTensorVec RegularFermionFibre RegularFibre)
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix InnerProductSpace

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}

namespace GeneratedReading

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q}
  (Mv : FermionMove P f ε) {L : Type} {F : Alphabet L} (R : GeneratedReading d F)

section Coord

/-- **The coordinates of an arrow of a fibre** in the orthonormal basis of the regular fibre. -/
def cv {W : Word L} {a c : J₀ × Bool} (h : P.obj a ⟶ R.w W ⊗ P.obj c) : P.Idx a (R.w W ⊗ P.obj c) → ℂ :=
  coord (R.basis P W a c) ((P.rowState a).vector _ h)

/-- The coordinates of an arrow of a fibre as a vector of the fibre with the move of the fermion. -/
def pcv {W : Word L} {a c : J₀ × Bool} (h : P.obj a ⟶ R.w W ⊗ P.obj c) : (R.fermionFibre Mv).Idx W a c → ℂ := R.cv h

/-- Decoding the coordinate vector of `h` gives the row-state vector of `h`. -/
theorem decode_cv {W : Word L} {a c : J₀ × Bool} (h : P.obj a ⟶ R.w W ⊗ P.obj c) :
    decode (R.basis P W a c) (R.cv h) = (P.rowState a).vector _ h := decode_coord _ _

/-- The coordinate vector of the arrow decoded from `x` is `x`. -/
theorem cv_decode {W : Word L} {a c : J₀ × Bool} (x : P.Idx a (R.w W ⊗ P.obj c) → ℂ) :
    R.cv (((P.rowState a).vector _).symm (decode (R.basis P W a c) x)) = x := by
  unfold cv
  rw [LinearEquiv.apply_symm_apply, coord_decode]

/-- The coordinate vector of a sum of arrows is the sum of the coordinate vectors. -/
theorem cv_add {W : Word L} {a c : J₀ × Bool} (h h' : P.obj a ⟶ R.w W ⊗ P.obj c) :
    R.cv (h + h') = R.cv h + R.cv h' := by
  funext i
  simp [cv, coord, inner_add_right]

/-- The coordinate vector is homogeneous. -/
theorem cv_smul {W : Word L} {a c : J₀ × Bool} (t : ℂ) (h : P.obj a ⟶ R.w W ⊗ P.obj c) :
    R.cv (t • h) = t • R.cv h := by
  funext i
  simp [cv, coord, inner_smul_right]

/-- The coordinate vector of zero is zero. -/
theorem cv_zero {W : Word L} {a c : J₀ × Bool} : R.cv (0 : P.obj a ⟶ R.w W ⊗ P.obj c) = 0 := by
  simpa using R.cv_smul (P := P) (0 : ℂ) (0 : P.obj a ⟶ R.w W ⊗ P.obj c)

/-- The coordinate vector of a finite sum of arrows is the sum of the coordinate vectors. -/
theorem cv_sum {W : Word L} {a c : J₀ × Bool} {κ : Type} (s : Finset κ) (h : κ → (P.obj a ⟶ R.w W ⊗ P.obj c)) :
    R.cv (∑ k ∈ s, h k) = ∑ k ∈ s, R.cv (h k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cv_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, cv_add, ih]

/-- **The inner product of coordinates is the scalar of the arrows.** -/
theorem dot_cv {W : Word L} {a c : J₀ × Bool} (h h' : P.obj a ⟶ R.w W ⊗ P.obj c) :
    star (R.cv h) ⬝ᵥ R.cv h' = P.coeff a (h' ≫ d.adjoint h) := by
  have e := (R.basis P W a c).sum_inner_mul_inner ((P.rowState a).vector _ h) ((P.rowState a).vector _ h')
  rw [ComplexDagger.RowState.inner_vector] at e
  refine Eq.trans ?_ e
  simp only [dotProduct, cv, coord, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_conj_symm, starRingEnd_apply, star_star]

/-- The fibre map acts on coordinate vectors as composition. -/
theorem fibreMap_cv {X Y : Word L} (g : F.homSpan X Y) {a c : J₀ × Bool} (h : P.obj a ⟶ R.w X ⊗ P.obj c) :
    R.fibreMap P g a c *ᵥ R.cv h = R.cv (h ≫ (R.G g ▷ P.obj c)) := by
  rw [fibreMap_mulVec, decode_cv]
  rfl

/-- The tensor isometry acts on coordinate vectors as the tensor composite. -/
theorem fibreJ_cv (X Y : Word L) {a b c : J₀ × Bool} (h : P.obj a ⟶ R.w X ⊗ P.obj b)
    (h' : P.obj b ⟶ R.w Y ⊗ P.obj c) :
    R.fibreJ P X Y a c *ᵥ relTensorVec b (R.cv h) (R.cv h') = R.cv (P.joinHom h h' ≫ ((R.e X Y).inv ▷ P.obj c)) := by
  rw [fibreJ_mulVec, decode_cv, decode_cv, joinV_apply]
  rfl

/-- The move matrix acts on coordinate vectors as the move. -/
theorem moveMat_cv (W : Word L) {a c : J₀ × Bool} (h : P.obj a ⟶ R.w W ⊗ P.obj c) :
    R.fermionMoveMat Mv W a c *ᵥ R.cv h = R.cv (Mv.moveHom h) := by
  rw [fermionMoveMat_mulVec, decode_cv, Mv.moveLin_vector]
  rfl

/-- The pair coordinate vector is linear. -/
theorem pcv_sum_smul {W : Word L} {a c : J₀ × Bool} {κ : Type} (s : Finset κ) (t : κ → ℂ)
    (h : κ → (P.obj a ⟶ R.w W ⊗ P.obj c)) : R.pcv Mv (∑ k ∈ s, t k • h k) = ∑ k ∈ s, t k • R.pcv Mv (h k) := by
  unfold pcv
  rw [cv_sum]
  simp only [cv_smul]
  rfl

/-- The inner product of the paired coordinate vectors of two arrows is the trace pairing of the
    arrows. -/
theorem dot_pcv {W : Word L} {a c : J₀ × Bool} (h h' : P.obj a ⟶ R.w W ⊗ P.obj c) :
    star (R.pcv Mv h) ⬝ᵥ R.pcv Mv h' = P.coeff a (h' ≫ d.adjoint h) := R.dot_cv h h'

/-- The pair coordinate vector of a decoded vector. -/
theorem pcv_decode {W : Word L} {a c : J₀ × Bool} (x : (R.fermionFibre Mv).Idx W a c → ℂ) :
    R.pcv Mv (((P.rowState a).vector _).symm (decode (R.basis P W a c) x)) = x := R.cv_decode x

end Coord

variable (Lf : LeftFermion Mv) {N : Word L}

/-- **The component of an even point** at a pair: on the exponent `0`. -/
def evenComp (g : 𝟙_ Q ⟶ R.w N) (b : J₀) : (R.fermionFibre Mv).fermionIdx N b b → ℂ :=
  (R.fermionFibre Mv).pairMk (R.pcv Mv (LeftFermion.evenHom (P := P) g (b, false))) 0

/-- **The component of an odd point** at a pair: on the exponent `1`. -/
def oddComp (q : f ⟶ R.w N) (b : J₀) : (R.fermionFibre Mv).fermionIdx N b b → ℂ :=
  (R.fermionFibre Mv).pairMk 0 (R.pcv Mv (Lf.oddHom q b))

variable (μ : F.homSpan (.tensor N N) N)

/-- The product of the points. -/
abbrev pointMul : R.w N ⊗ R.w N ⟶ R.w N := (R.e N N).inv ≫ R.G μ

/-- Left multiplication of two even components is the even component of the product of their
    points. -/
theorem leftMul_evenComp_evenComp (g g' : 𝟙_ Q ⟶ R.w N) (b : J₀) :
    (R.fermionFibre Mv).pairFibre.leftMul μ (R.evenComp Mv g b) b (R.evenComp Mv g' b) =
      R.evenComp Mv ((λ_ (𝟙_ Q)).inv ≫ (g ⊗ₘ g') ≫ R.pointMul μ) b := by
  unfold evenComp
  refine (RegularFermionFibre.pair_leftMul_ee _ μ _ _).trans ?_
  congr 1
  change R.fibreMap P μ _ _ *ᵥ (R.fibreJ P N N _ _ *ᵥ relTensorVec _ (R.cv _) (R.cv _)) = _
  rw [fibreJ_cv, fibreMap_cv, Category.assoc, ← comp_whiskerRight, LeftFermion.joinHom_evenHom_evenHom]
  rfl

/-- Left multiplication of an even by an odd component is the odd component of the product of their
    points. -/
theorem leftMul_evenComp_oddComp (g : 𝟙_ Q ⟶ R.w N) (q : f ⟶ R.w N) (b : J₀) :
    (R.fermionFibre Mv).pairFibre.leftMul μ (R.evenComp Mv g b) b (R.oddComp Mv Lf q b) =
      R.oddComp Mv Lf ((λ_ f).inv ≫ (g ⊗ₘ q) ≫ R.pointMul μ) b := by
  unfold evenComp oddComp
  refine (RegularFermionFibre.pair_leftMul_eo _ μ _ _).trans ?_
  congr 1
  change R.fibreMap P μ _ _ *ᵥ (R.fibreJ P N N _ _ *ᵥ relTensorVec _ (R.cv _) (R.cv _)) = _
  rw [fibreJ_cv, fibreMap_cv, Category.assoc, ← comp_whiskerRight, Lf.joinHom_evenHom_oddHom]
  rfl

/-- Left multiplication of an odd by an even component is the odd component of the product of their
    points. -/
theorem leftMul_oddComp_evenComp (q : f ⟶ R.w N) (g : 𝟙_ Q ⟶ R.w N) (b : J₀) :
    (R.fermionFibre Mv).pairFibre.leftMul μ (R.oddComp Mv Lf q b) b (R.evenComp Mv g b) =
      R.oddComp Mv Lf ((ρ_ f).inv ≫ (q ⊗ₘ g) ≫ R.pointMul μ) b := by
  unfold evenComp oddComp
  refine (RegularFermionFibre.pair_leftMul_oe _ μ _ _).trans ?_
  congr 1
  change R.fibreMap P μ (b, false) (b, true) *ᵥ (R.fibreJ P N N (b, false) (b, true) *ᵥ relTensorVec (b, true)
    (R.cv (Lf.oddHom q b)) (R.fermionMoveMat Mv N (b, false) (b, false) *ᵥ
      R.cv (LeftFermion.evenHom (P := P) g (b, false)))) = _
  rw [moveMat_cv, LeftFermion.moveHom_evenHom, fibreJ_cv, fibreMap_cv, Category.assoc, ← comp_whiskerRight]
  exact congrArg R.cv (Lf.joinHom_oddHom_evenHom _ q g b)

/-- Left multiplication of two odd components is the even component of their product through the
    fermion square `ε`. -/
theorem leftMul_oddComp_oddComp (q q' : f ⟶ R.w N) (b : J₀) :
    (R.fermionFibre Mv).pairFibre.leftMul μ (R.oddComp Mv Lf q b) b (R.oddComp Mv Lf q' b) =
      R.evenComp Mv (ε.inv ≫ (q ⊗ₘ q') ≫ R.pointMul μ) b := by
  unfold evenComp oddComp
  refine (RegularFermionFibre.pair_leftMul_oo _ μ _ _).trans ?_
  congr 1
  change R.fibreMap P μ (b, false) (b, false) *ᵥ (R.fibreJ P N N (b, false) (b, false) *ᵥ relTensorVec (b, true)
    (R.cv (Lf.oddHom q b)) (R.fermionMoveMat Mv N (b, false) (b, true) *ᵥ R.cv (Lf.oddHom q' b))) = _
  rw [moveMat_cv, Lf.moveHom_oddHom, fibreJ_cv, fibreMap_cv, Category.assoc, ← comp_whiskerRight]
  exact congrArg R.cv (Lf.joinHom_oddHom_oddHom _ q q' b)

section Basis

/-- The even component is linear. -/
theorem evenComp_sum (b : J₀) {κ : Type} (s : Finset κ) (x : κ → ℂ) (g : κ → (𝟙_ Q ⟶ R.w N)) :
    R.evenComp Mv (∑ k ∈ s, x k • g k) b = ∑ k ∈ s, x k • R.evenComp Mv (g k) b := by
  unfold evenComp LeftFermion.evenHom
  rw [sum_whiskerRight, Preadditive.comp_sum]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul]
  rw [pcv_sum_smul, RegularFermionFibre.pairMk_sum_smul_left]

/-- The odd component is linear. -/
theorem oddComp_sum (b : J₀) {κ : Type} (s : Finset κ) (x : κ → ℂ) (q : κ → (f ⟶ R.w N)) :
    R.oddComp Mv Lf (∑ k ∈ s, x k • q k) b = ∑ k ∈ s, x k • R.oddComp Mv Lf (q k) b := by
  unfold oddComp LeftFermion.oddHom
  rw [sum_whiskerRight, Preadditive.comp_sum]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul]
  rw [pcv_sum_smul, RegularFermionFibre.pairMk_sum_smul_right]

/-- The standard basis vector at the unit point is the coordinate vector of the unitor. -/
theorem unitPt_eq_cv (x : J₀ × Bool) :
    (Pi.single (R.unitPt P x) 1 : P.Idx x (R.w .empty ⊗ P.obj x) → ℂ) =
      R.cv ((λ_ (P.obj x)).inv ≫ (R.e₀.inv ▷ P.obj x)) := by
  unfold cv
  rw [show (P.rowState x).vector _ ((λ_ (P.obj x)).inv ≫ (R.e₀.inv ▷ P.obj x)) = R.unitVecW P x from rfl,
    ← R.decode_unitPt P x, coord_decode]

/-- **The unit vector is the component of the unit.** -/
theorem unitVec_eq_evenComp (η : F.homSpan .empty N) (b : J₀) :
    (R.fermionFibre Mv).pairFibre.unitVec η b = R.evenComp Mv (R.e₀.inv ≫ R.G η) b := by
  rw [← (R.fermionFibre Mv).pairMk_parts ((R.fermionFibre Mv).pairFibre.unitVec η b)]
  unfold evenComp
  congr 1
  · have h := (R.fermionFibre Mv).fermionMap_mulVec η b b (Pi.single ((R.fermionFibre Mv).fermionUnitPt b) 1) false
    refine h.trans ?_
    rw [(R.fermionFibre Mv).fermionUnit_false]
    change R.fibreMap P η (b, false) (b, false) *ᵥ (Pi.single (R.unitPt P (b, false)) 1) = _
    rw [unitPt_eq_cv, fibreMap_cv, LeftFermion.evenHom, comp_whiskerRight, Category.assoc]
    rfl
  · have h := (R.fermionFibre Mv).fermionMap_mulVec η b b (Pi.single ((R.fermionFibre Mv).fermionUnitPt b) 1) true
    refine h.trans ?_
    rw [(R.fermionFibre Mv).fermionUnit_true, Matrix.mulVec_zero]

/-- **The parity is `(-1)^s` on the part of exponent `s`.** -/
theorem pairPar_pairMk {W : Word L} {a c : J₀} (x₀ : (R.fermionFibre Mv).Idx W (a, false) (c, false) → ℂ)
    (x₁ : (R.fermionFibre Mv).Idx W (a, false) (c, true) → ℂ) :
    gradingOp ((R.fermionFibre Mv).pairPar W a c) *ᵥ (R.fermionFibre Mv).pairMk x₀ x₁ =
      (R.fermionFibre Mv).pairMk x₀ (-x₁) := by
  rw [RegularFermionFibre.gradingOp_pairPar]
  funext ⟨t, i⟩
  unfold RegularFermionFibre.fermionParity
  rw [RegularFermionFibre.blockDiagonal'_mulVec]
  cases t <;> simp [RegularFermionFibre.pairMk, Matrix.neg_mulVec]

/-- Even components are even. -/
theorem evenComp_grade (g : 𝟙_ Q ⟶ R.w N) (b : J₀) :
    gradingOp ((R.fermionFibre Mv).pairPar N b b) *ᵥ R.evenComp Mv g b = sgn 0 • R.evenComp Mv g b := by
  erw [evenComp, pairPar_pairMk]
  rw [neg_zero, SymPlGH.Algebra.Super.sgn_zero, one_smul]

/-- Odd components are odd. -/
theorem oddComp_grade (q : f ⟶ R.w N) (b : J₀) :
    gradingOp ((R.fermionFibre Mv).pairPar N b b) *ᵥ R.oddComp Mv Lf q b = sgn 1 • R.oddComp Mv Lf q b := by
  erw [oddComp, pairPar_pairMk]
  rw [SymPlGH.Algebra.Super.sgn_one, neg_one_smul, RegularFermionFibre.pairMk_neg_right]

/-- The even arrows of two points pair through the adjoint as the points do. -/
theorem evenHom_comp_adjoint (g g' : 𝟙_ Q ⟶ R.w N) (x : J₀ × Bool) :
    LeftFermion.evenHom (P := P) g' x ≫ d.adjoint (LeftFermion.evenHom g x) =
      (λ_ (P.obj x)).inv ≫ ((g' ≫ d.adjoint g) ▷ P.obj x) ≫ (λ_ (P.obj x)).hom := by
  simp only [LeftFermion.evenHom, d.adjoint_comp, d.adjoint_whiskerRight, comp_whiskerRight, Category.assoc]
  rw [show d.adjoint (λ_ (P.obj x)).inv = (λ_ (P.obj x)).hom by rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]]

/-- The odd arrows of two copoints pair through the adjoint as the copoints do. -/
theorem oddHom_comp_adjoint (q q' : f ⟶ R.w N) (b : J₀) :
    Lf.oddHom q' b ≫ d.adjoint (Lf.oddHom q b) =
      (Lf.l (b, true)).inv ≫ ((q' ≫ d.adjoint q) ▷ P.obj (b, true)) ≫ (Lf.l (b, true)).hom := by
  simp only [LeftFermion.oddHom, d.adjoint_comp, d.adjoint_whiskerRight, comp_whiskerRight, Category.assoc]
  rw [show d.adjoint (Lf.l (b, true)).inv = (Lf.l (b, true)).hom by rw [← Lf.unitary, d.adjoint_adjoint]]

/-- The even component vectors of two points pair with the scalar of the points. -/
theorem dot_evenComp (g g' : 𝟙_ Q ⟶ R.w N) (b : J₀) {t : ℂ} (h : g' ≫ d.adjoint g = t • 𝟙 _) :
    star (R.evenComp Mv g b) ⬝ᵥ R.evenComp Mv g' b = t := by
  rw [evenComp, evenComp, RegularFermionFibre.dot_pairMk, dot_pcv, evenHom_comp_adjoint, h]
  simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id, star_zero, dotProduct_zero, add_zero]
  exact P.coeff_eq _ rfl

/-- The odd component vectors of two arrows pair with the scalar of the arrows. -/
theorem dot_oddComp (q q' : f ⟶ R.w N) (b : J₀) {t : ℂ} (h : q' ≫ d.adjoint q = t • 𝟙 _) :
    star (R.oddComp Mv Lf q b) ⬝ᵥ R.oddComp Mv Lf q' b = t := by
  rw [oddComp, oddComp, RegularFermionFibre.dot_pairMk, dot_pcv, oddHom_comp_adjoint, h]
  simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id, star_zero, zero_dotProduct, zero_add]
  exact P.coeff_eq _ rfl

/-- An even and an odd component vector are orthogonal. -/
theorem dot_evenComp_oddComp (g : 𝟙_ Q ⟶ R.w N) (q : f ⟶ R.w N) (b : J₀) :
    star (R.evenComp Mv g b) ⬝ᵥ R.oddComp Mv Lf q b = 0 := by
  rw [evenComp, oddComp, RegularFermionFibre.dot_pairMk]
  simp

/-- An odd and an even component vector are orthogonal. -/
theorem dot_oddComp_evenComp (q : f ⟶ R.w N) (g : 𝟙_ Q ⟶ R.w N) (b : J₀) :
    star (R.oddComp Mv Lf q b) ⬝ᵥ R.evenComp Mv g b = 0 := by
  rw [evenComp, oddComp, RegularFermionFibre.dot_pairMk]
  simp

/-- An arrow `y` followed by the even arrow of `g` is the coefficient of `y` times the even
    component of `g`. -/
theorem evenHom_coeff {x : J₀ × Bool} (y : P.obj x ⟶ 𝟙_ Q ⊗ P.obj x) (g : 𝟙_ Q ⟶ R.w N) :
    y ≫ (g ▷ P.obj x) = P.coeff x (y ≫ (λ_ _).hom) • LeftFermion.evenHom g x := by
  conv_lhs => rw [P.unit_fibre_diag y]
  rw [Linear.smul_comp]
  rfl

/-- An arrow `y` followed by the odd arrow of `q` is the coefficient of `y` times the odd component
    of `q`. -/
theorem oddHom_coeff {b : J₀} (y : P.obj (b, false) ⟶ f ⊗ P.obj (b, true)) (q : f ⟶ R.w N) :
    y ≫ (q ▷ P.obj (b, true)) = P.coeff (b, false) (y ≫ (Lf.l (b, true)).hom) • Lf.oddHom q b := by
  conv_lhs => rw [show y = (y ≫ (Lf.l (b, true)).hom) ≫ (Lf.l (b, true)).inv by simp,
    P.coeff_spec (b, false) (y ≫ (Lf.l (b, true)).hom)]
  simp [LeftFermion.oddHom]

variable {m m' : ℕ} (u : Fin m → (𝟙_ Q ⟶ R.w N)) (w : Fin m' → (f ⟶ R.w N))

/-- **The components resolve the fibre at `(b, b)`** when the projections of the points resolve the fibres of `N`
at the labels of the pair. -/
theorem comp_span
    (htot : ∀ (b : J₀) (s : Bool) (h : P.obj (b, false) ⟶ R.w N ⊗ P.obj (b, s)),
      h ≫ ((∑ i, d.adjoint (u i) ≫ u i + ∑ j, d.adjoint (w j) ≫ w j) ▷ P.obj (b, s)) = h)
    (b : J₀) (x : (R.fermionFibre Mv).fermionIdx N b b → ℂ) :
    ∃ (c : Fin m → ℂ) (c' : Fin m' → ℂ),
      x = ∑ i, c i • R.evenComp Mv (u i) b + ∑ j, c' j • R.oddComp Mv Lf (w j) b := by
  set h₀ : P.obj (b, false) ⟶ R.w N ⊗ P.obj (b, false) :=
    ((P.rowState (b, false)).vector _).symm (decode (R.basis P N (b, false) (b, false)) fun i => x ⟨false, i⟩)
  set h₁ : P.obj (b, false) ⟶ R.w N ⊗ P.obj (b, true) :=
    ((P.rowState (b, false)).vector _).symm (decode (R.basis P N (b, false) (b, true)) fun i => x ⟨true, i⟩)
  have hx : x = (R.fermionFibre Mv).pairMk (R.pcv Mv h₀) 0 + (R.fermionFibre Mv).pairMk 0 (R.pcv Mv h₁) := by
    rw [← (R.fermionFibre Mv).pairMk_add, add_zero, zero_add,
      show R.pcv Mv h₀ = fun i => x ⟨false, i⟩ from R.pcv_decode Mv _,
      show R.pcv Mv h₁ = fun i => x ⟨true, i⟩ from R.pcv_decode Mv _]
    exact ((R.fermionFibre Mv).pairMk_parts x).symm
  have ne : ∀ s : Bool, (b, s) ≠ flipLabel (b, s) := fun s h => by
    cases s <;> simp [flipLabel] at h
  -- the even part
  have e₀ : ∀ j, h₀ ≫ (d.adjoint (w j) ▷ P.obj (b, false)) = 0 := fun j => by
    have h0 := P.off (ne false) (h₀ ≫ (d.adjoint (w j) ▷ P.obj (b, false)) ≫ (Lf.l (b, false)).hom)
    simpa using congrArg (· ≫ (Lf.l (b, false)).inv) h0
  have d₀ : h₀ = ∑ i, P.coeff (b, false) ((h₀ ≫ (d.adjoint (u i) ▷ P.obj (b, false))) ≫ (λ_ _).hom) •
      LeftFermion.evenHom (u i) (b, false) := by
    conv_lhs => rw [← htot b false h₀]
    rw [MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add, sum_whiskerRight, sum_whiskerRight,
      Preadditive.comp_sum, Preadditive.comp_sum]
    have z : ∑ j, h₀ ≫ (d.adjoint (w j) ≫ w j) ▷ P.obj (b, false) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [comp_whiskerRight, ← Category.assoc, e₀, Limits.zero_comp]
    rw [z, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [comp_whiskerRight, ← Category.assoc, evenHom_coeff]
  -- the odd part
  have e₁ : ∀ i, h₁ ≫ (d.adjoint (u i) ▷ P.obj (b, true)) = 0 := fun i =>
    P.unit_fibre_off (fun h => by simp at h) _
  have d₁ : h₁ = ∑ j, P.coeff (b, false) ((h₁ ≫ (d.adjoint (w j) ▷ P.obj (b, true))) ≫ (Lf.l (b, true)).hom) •
      Lf.oddHom (w j) b := by
    conv_lhs => rw [← htot b true h₁]
    rw [MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add, sum_whiskerRight, sum_whiskerRight,
      Preadditive.comp_sum, Preadditive.comp_sum]
    have z : ∑ i, h₁ ≫ (d.adjoint (u i) ≫ u i) ▷ P.obj (b, true) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [comp_whiskerRight, ← Category.assoc, e₁, Limits.zero_comp]
    rw [z, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [comp_whiskerRight, ← Category.assoc, oddHom_coeff]
  refine ⟨fun i => P.coeff (b, false) ((h₀ ≫ (d.adjoint (u i) ▷ P.obj (b, false))) ≫ (λ_ _).hom),
    fun j => P.coeff (b, false) ((h₁ ≫ (d.adjoint (w j) ▷ P.obj (b, true))) ≫ (Lf.l (b, true)).hom), ?_⟩
  rw [hx]
  congr 1
  · conv_lhs => rw [d₀]
    rw [pcv_sum_smul, RegularFermionFibre.pairMk_sum_smul_left]
    rfl
  · conv_lhs => rw [d₁]
    rw [pcv_sum_smul, RegularFermionFibre.pairMk_sum_smul_right]
    rfl

variable {u w}

/-- **The components of orthonormal points are orthonormal.** -/
theorem comp_orthonormal (hu : ∀ i i', u i' ≫ d.adjoint (u i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hw : ∀ j j', w j' ≫ d.adjoint (w j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 _) (b : J₀)
    (k k' : Fin m ⊕ Fin m') :
    star (Sum.elim (fun i => R.evenComp Mv (u i) b) (fun j => R.oddComp Mv Lf (w j) b) k) ⬝ᵥ
        Sum.elim (fun i => R.evenComp Mv (u i) b) (fun j => R.oddComp Mv Lf (w j) b) k' =
      if k = k' then 1 else 0 := by
  rcases k with i | j <;> rcases k' with i' | j'
  · simp only [Sum.elim_inl, Sum.inl.injEq]
    exact R.dot_evenComp Mv _ _ b (hu i i')
  · simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false]
    exact R.dot_evenComp_oddComp Mv Lf _ _ b
  · simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false]
    exact R.dot_oddComp_evenComp Mv Lf _ _ b
  · simp only [Sum.elim_inr, Sum.inr.injEq]
    exact R.dot_oddComp Mv Lf _ _ b (hw j j')

end Basis

section Frame

variable {m m' : ℕ}

/-- The structure constants of `N_cat` on the even and odd points, by the parities of the factors. -/
def frameM (Mee : Fin m → Fin m → Fin m → ℂ) (Meo : Fin m → Fin m' → Fin m' → ℂ) (Moe : Fin m' → Fin m → Fin m' → ℂ)
    (Moo : Fin m' → Fin m' → Fin m → ℂ) : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ
  | .inl i, .inl j, .inl k => Mee i j k
  | .inl i, .inr j, .inr k => Meo i j k
  | .inr i, .inl j, .inr k => Moe i j k
  | .inr i, .inr j, .inl k => Moo i j k
  | .inl _, .inl _, .inr _ => 0
  | .inl _, .inr _, .inl _ => 0
  | .inr _, .inl _, .inl _ => 0
  | .inr _, .inr _, .inr _ => 0

variable (u : Fin m → (𝟙_ Q ⟶ R.w N)) (w : Fin m' → (f ⟶ R.w N)) (η : F.homSpan .empty N)
  (hu : ∀ i i', u i' ≫ d.adjoint (u i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
  (hw : ∀ j j', w j' ≫ d.adjoint (w j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 _)
  (htot : ∀ (b : J₀) (s : Bool) (h : P.obj (b, false) ⟶ R.w N ⊗ P.obj (b, s)),
    h ≫ ((∑ i, d.adjoint (u i) ≫ u i + ∑ j, d.adjoint (w j) ≫ w j) ▷ P.obj (b, s)) = h)
  {Mee : Fin m → Fin m → Fin m → ℂ} {Meo : Fin m → Fin m' → Fin m' → ℂ} {Moe : Fin m' → Fin m → Fin m' → ℂ}
  {Moo : Fin m' → Fin m' → Fin m → ℂ} {e : Fin m → ℂ}
  (hee : ∀ i j, (λ_ (𝟙_ Q)).inv ≫ (u i ⊗ₘ u j) ≫ R.pointMul μ = ∑ k, Mee i j k • u k)
  (heo : ∀ i j, (λ_ f).inv ≫ (u i ⊗ₘ w j) ≫ R.pointMul μ = ∑ k, Meo i j k • w k)
  (hoe : ∀ i j, (ρ_ f).inv ≫ (w i ⊗ₘ u j) ≫ R.pointMul μ = ∑ k, Moe i j k • w k)
  (hoo : ∀ i j, ε.inv ≫ (w i ⊗ₘ w j) ≫ R.pointMul μ = ∑ k, Moo i j k • u k)
  (hη : R.e₀.inv ≫ R.G η = ∑ k, e k • u k)

end Frame


end GeneratedReading

end SymPlGH.Evaluation.Symmetric
