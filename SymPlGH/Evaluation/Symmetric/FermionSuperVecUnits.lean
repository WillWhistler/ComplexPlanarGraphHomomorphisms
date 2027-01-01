module

public import SymPlGH.Evaluation.Symmetric.FermionSuperCompLinear
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreNeutralChartBij
public import SymPlGH.Evaluation.Symmetric.FermionQueerStarRange

/-!
# Matrix-unit vectors of the neutral fibre over the pairs from super points

See Lemmas 17.16 and 17.27 (type M: homogeneous matrix units, and the balanced blocks of the fermionic case have odd
units; `a ↦ a_b` is an isomorphism of superalgebras with involution from `N_cat` onto the fibre).

The stars of a vector of a fibre through the cup of a unital product are the stars by the coproduct of the unit
(`RegularFibre.starL_cupVec`, `RegularFibre.starR_cupVec`). At super points the components of coordinate vectors carry
the right multiplication and the right star of the coordinate algebra to those of the fibre over the pairs
(`rightMulMat_superComp_conjTranspose`, `fibreStarR_superComp`), as they carry the product, the left star, the unit
and the parity (`leftMul_superComp`, `fibreStar_superComp`, `superComp_unit`, `superComp_gradingOp`). So the components
of matrix units of the blocks of the coordinate algebra, homogeneous of the degrees `π_l(p) + π_l(q)` of a parity
pattern of each block, are homogeneous matrix-unit vectors of the neutral fibre over the pairs
(`vecUnits_superComp`, `superComp_units_par`) whose charts are bijective (`unitChart_superComp_bijective`): the
inputs `hx`, `hxpar`, `hbij` of the units of type M at the fermionic cut.

On the range of a projection resolved by the points (Lemma 17.16 on `N`, the vacuum range of Section 17), the
same components are matrix-unit vectors when the range keeps both stars of the components
(`vecUnits_superComp_range`; the right star by `fibreStarR_superComp_range`, through
`RegularFibre.mulVec_fibreStarR_of_comm`), and their chart is injective with image the range
(`unitChart_superComp_range`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.RegularFibre

open Matrix SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open scoped Kronecker

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {N : Word L} (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N)

/-- The cup vector at a label is the adjoint multiplication matrix applied to the unit vector. -/
theorem cupVec_eq_unitCoprod (a : Lab) :
    R.cupVec μ η a = (R.map μ a a)ᴴ *ᵥ (R.map η a a *ᵥ Pi.single (R.unitPt a) 1) := by
  show R.map (cupOf μ η) a a *ᵥ Pi.single (R.unitPt a) 1 = _
  have e : cupOf μ η = ⟨(⟨μ.1ᴴ, F.adjoint_mem μ.2⟩ : F.homSpan (N) (.tensor N N)).1 * η.1,
      F.comp_mem η.2 (F.adjoint_mem μ.2)⟩ := rfl
  rw [e, R.map_comp η ⟨μ.1ᴴ, F.adjoint_mem μ.2⟩, R.map_adjoint, mulVec_mulVec]

/-- **The left star through the cup of a unital product is the star by the coproduct of the unit.** -/
theorem starL_cupVec {a : Lab} (x : R.Idx N a a → ℂ) : R.starL (R.cupVec μ η) x = R.fibreStar μ η x := by
  funext j
  simp only [starL, cupHat, fibreStar, unitCoprod, cupVec_eq_unitCoprod]

/-- **The right star through the cup of a unital product is the right star by the coproduct of the unit.** -/
theorem starR_cupVec {b : Lab} (x : R.Idx N b b → ℂ) : R.starR (R.cupVec μ η) x = R.fibreStarR μ η x := by
  funext i
  simp only [starR, cupHat, fibreStarR, unitCoprod, cupVec_eq_unitCoprod]

variable {μ η} in
/-- **The right multiplication of the unit vector is the vector** for a left unital product. -/
theorem rightMulMat_mulVec_unit (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) =
    ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit)) {b : Lab} (y : R.Idx N b b → ℂ) :
    R.rightMulMat μ y b *ᵥ R.unitVec η b = y := by
  rw [rightMulMat_mulVec]
  exact R.leftMul_unit μ η hηL b b y

variable {μ η} in
/-- **A self-adjoint matrix fixing the unit and commuting with the right multiplication by a vector fixes its right
star.** -/
theorem mulVec_fibreStarR_of_comm
    (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
    (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
    (hFR : μ.1ᴴ * μ.1 = (μ.1 ⊗ₖ (1 : Mat F.dim N N)) *
      ((ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)))ᴴ * ((1 : Mat F.dim N N) ⊗ₖ μ.1ᴴ)))
    {b : Lab} (v : R.Idx N b b → ℂ) (T : Matrix (R.Idx N b b) (R.Idx N b b) ℂ) (hT : Tᴴ = T)
    (hTη : T *ᵥ R.unitVec η b = R.unitVec η b) (hTR : T * R.rightMulMat μ v b = R.rightMulMat μ v b * T) :
    T *ᵥ R.fibreStarR μ η v = R.fibreStarR μ η v := by
  have hs : R.fibreStarR μ η v = (R.rightMulMat μ v b)ᴴ *ᵥ R.unitVec η b := by
    rw [R.rightMulMat_conjTranspose_star μ η μ hηR hFR v b, R.rightMulMat_mulVec_unit hηL]
  have hc : T * (R.rightMulMat μ v b)ᴴ = (R.rightMulMat μ v b)ᴴ * T := by
    have h := congrArg Matrix.conjTranspose hTR
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hT] at h
    exact h.symm
  rw [hs, Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, hTη]

end SymPlGH.Evaluation.Ordinary.RegularFibre

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open scoped Kronecker ComplexOrder
open SymPlGH.Evaluation.Ordinary (flipLabel relTensorVec RegularFermionFibre RegularFibre)
open SymPlGH.Evaluation.Ordinary.TypedRecord (BlockAlg)
open SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.Super (sgn gradingOp)

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}

namespace GeneratedReading

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q}
  (Mv : FermionMove P f ε) {L : Type} {F : Alphabet L} (R : GeneratedReading d F) (Lf : LeftFermion Mv)
  {N : Word L} {m m' : ℕ} {U : Fin m → (𝟙_ Q ⟶ R.w N)} {V : Fin m' → (f ⟶ R.w N)}
  (hu : ∀ i i', U i' ≫ d.adjoint (U i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
  (hw : ∀ j j', V j' ≫ d.adjoint (V j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 _)
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)
  (μ : F.homSpan (.tensor N N) N) {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ}
  (hee : ∀ i j, (λ_ (𝟙_ Q)).inv ≫ (U i ⊗ₘ U j) ≫ R.pointMul μ = ∑ k, M (.inl i) (.inl j) (.inl k) • U k)
  (heo : ∀ i j, (λ_ f).inv ≫ (U i ⊗ₘ V j) ≫ R.pointMul μ = ∑ k, M (.inl i) (.inr j) (.inr k) • V k)
  (hoe : ∀ i j, (ρ_ f).inv ≫ (V i ⊗ₘ U j) ≫ R.pointMul μ = ∑ k, M (.inr i) (.inl j) (.inr k) • V k)
  (hoo : ∀ i j, ε.inv ≫ (V i ⊗ₘ V j) ≫ R.pointMul μ = ∑ k, M (.inr i) (.inr j) (.inl k) • U k)
  (hshape : ∀ a b k, M a b k ≠ 0 → ptPar a + ptPar b = ptPar k)
  (hmulA : ∀ x y k, A.mul x y (eqv k) = ∑ a, ∑ b, s * M a b k * x (eqv a) * y (eqv b))
  (htot : ∀ (b : J₀) (t : Bool) (h : P.obj (b, false) ⟶ R.w N ⊗ P.obj (b, t)),
    h ≫ ((∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (V j) ≫ V j) ▷ P.obj (b, t)) = h)

set_option hygiene false in
local notation "Rp" => (R.fermionFibre Mv).pairFibre

/-- **The components of homogeneous matrix units are homogeneous** of the degrees of their indices. -/
theorem superComp_units_par
    (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (ptPar k) * x (eqv k)) {r B : ℕ} {par : Fin r → Fin B → ZMod 2}
    {c : Fin r → Fin B → Fin B → Fin A.N → ℂ}
    (hγc : ∀ l p q, A.γ *ᵥ c l p q = (sgn (par l p) * sgn (par l q)) • c l p q) (l : Fin r) (p q : Fin B) (b : J₀) :
    gradingOp ((R.fermionFibre Mv).pairPar N b b) *ᵥ R.superComp Mv Lf U V eqv s (c l p q) b =
      sgn (par l p + par l q) • R.superComp Mv Lf U V eqv s (c l p q) b := by
  rw [R.superComp_gradingOp Mv Lf U V eqv s hγ, hγc, SymPlGH.Algebra.Super.sgn_add,
    ← R.superCompLin_apply Mv Lf U V eqv s, map_smul, R.superCompLin_apply Mv Lf U V eqv s]

/-! ## The range of a projection resolved by the points -/

include hu hw hee heo hoe hoo hshape hmulA in
/-- **The right star of the fibre is the star of the coordinate algebra on the range of a projection** resolved by
orthonormal points (Lemma 17.16 on `N`), when the range contains the right star of the component. -/
theorem fibreStarR_superComp_range (hs : s ≠ 0) (η : F.homSpan .empty N)
    (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
    (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
    (hFR : μ.1ᴴ * μ.1 = (μ.1 ⊗ₖ (1 : Mat F.dim N N)) *
      ((ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)))ᴴ * ((1 : Mat F.dim N N) ⊗ₖ μ.1ᴴ)))
    {e : Fin m ⊕ Fin m' → ℂ} (hη : R.e₀.inv ≫ R.G η = ∑ k, e (.inl k) • U k) (he : ∀ j, e (.inr j) = 0)
    (hue : ∀ k, A.u (eqv k) = s⁻¹ * e k) (pr : R.w N ⟶ R.w N)
    (hres : ∀ (b : J₀) (t : Bool) (h : P.obj (b, false) ⟶ R.w N ⊗ P.obj (b, t)), h ≫ (pr ▷ P.obj (b, t)) = h →
      h ≫ ((∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (V j) ≫ V j) ▷ P.obj (b, t)) = h)
    (hU : ∀ i, U i ≫ pr = U i) (hV : ∀ j, V j ≫ pr = V j) (x : Fin A.N → ℂ) (b : J₀)
    (hstar : (R.fermionFibre Mv).liftPair (fun a c => R.fibreMor P pr a c) b b *ᵥ
        (Rp).fibreStarR μ η (R.superComp Mv Lf U V eqv s x b) = (Rp).fibreStarR μ η (R.superComp Mv Lf U V eqv s x b)) :
    (Rp).fibreStarR μ η (R.superComp Mv Lf U V eqv s x b) = R.superComp Mv Lf U V eqv s (A.sstar x) b := by
  set w₁ := (Rp).fibreStarR μ η (R.superComp Mv Lf U V eqv s x b) with hw₁
  set w₂ := R.superComp Mv Lf U V eqv s (A.sstar x) b with hw₂
  have hin : FinSuperStarAlgebra.inner (A.mul A.u (A.sstar x)) = FinSuperStarAlgebra.inner (A.sstar x) := by
    rw [FinSuperStarAlgebra.one_mul']
  have hdot : ∀ z : Fin A.N → ℂ, star w₁ ⬝ᵥ R.superComp Mv Lf U V eqv s z b =
      star w₂ ⬝ᵥ R.superComp Mv Lf U V eqv s z b := fun z => by
    have hs₁ : w₁ = ((Rp).rightMulMat μ (R.superComp Mv Lf U V eqv s x b) b)ᴴ *ᵥ (Rp).unitVec η b := by
      rw [hw₁, (Rp).rightMulMat_conjTranspose_star μ η μ hηR hFR _ b, (Rp).rightMulMat_mulVec_unit hηL]
    have hi := FinSuperStarAlgebra.inner_mul_right' A.u (A.sstar x) z
    rw [FinSuperStarAlgebra.sstar_sstar, hin] at hi
    have hR : (Rp).rightMul μ (R.superComp Mv Lf U V eqv s x b) b (R.superComp Mv Lf U V eqv s z b) =
        R.superComp Mv Lf U V eqv s (A.mul z x) b :=
      leftMul_superComp Mv R Lf μ U V hee heo hoe hoo hshape eqv s hmulA z x b
    rw [hs₁, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      RegularFibre.rightMulMat_mulVec, hR,
      ← R.superComp_unit Mv Lf U V eqv s hs η hη he hue b, R.dot_superComp Mv Lf hu hw eqv s,
      hw₂, R.dot_superComp Mv Lf hu hw eqv s, hi]
  have hr₁ : (R.fermionFibre Mv).liftPair (fun a c => R.fibreMor P pr a c) b b *ᵥ (w₁ - w₂) = w₁ - w₂ := by
    rw [Matrix.mulVec_sub, hstar, hw₂, R.superComp_fix Mv Lf U V eqv s pr hU hV]
  obtain ⟨z, hz⟩ := R.exists_superComp_range Mv Lf U V eqv s hs pr hres b (w₁ - w₂) hr₁
  have h0 : star (w₁ - w₂) ⬝ᵥ (w₁ - w₂) = 0 := by
    rw [star_sub, sub_dotProduct, hz, hdot z, sub_self]
  exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp h0)

include hu hw hee heo hoe hoo hshape hmulA in
/-- **Matrix units of the coordinate algebra give matrix-unit vectors of the neutral fibre over the pairs on the range
of a projection** resolved by the points (Lemmas 17.16 and 17.27, on `N`), when the range keeps both stars of the
components. -/
theorem vecUnits_superComp_range (hs : s ≠ 0) (η : F.homSpan .empty N)
    (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
    (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
    (hF : μ.1ᴴ * μ.1 = ((1 : Mat F.dim N N) ⊗ₖ μ.1) *
      (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)) * (μ.1ᴴ ⊗ₖ (1 : Mat F.dim N N))))
    (hFR : μ.1ᴴ * μ.1 = (μ.1 ⊗ₖ (1 : Mat F.dim N N)) *
      ((ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)))ᴴ * ((1 : Mat F.dim N N) ⊗ₖ μ.1ᴴ)))
    {e : Fin m ⊕ Fin m' → ℂ} (hη : R.e₀.inv ≫ R.G η = ∑ k, e (.inl k) • U k) (he : ∀ j, e (.inr j) = 0)
    (hue : ∀ k, A.u (eqv k) = s⁻¹ * e k) (pr : R.w N ⟶ R.w N)
    (hres : ∀ (b : J₀) (t : Bool) (h : P.obj (b, false) ⟶ R.w N ⊗ P.obj (b, t)), h ≫ (pr ▷ P.obj (b, t)) = h →
      h ≫ ((∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (V j) ≫ V j) ▷ P.obj (b, t)) = h)
    (hU : ∀ i, U i ≫ pr = U i) (hV : ∀ j, V j ≫ pr = V j)
    (hstarL : ∀ (x : Fin A.N → ℂ) (b : J₀), (R.fermionFibre Mv).liftPair (fun a c => R.fibreMor P pr a c) b b *ᵥ
        (Rp).fibreStar μ η (R.superComp Mv Lf U V eqv s x b) = (Rp).fibreStar μ η (R.superComp Mv Lf U V eqv s x b))
    (hstarR : ∀ (x : Fin A.N → ℂ) (b : J₀), (R.fermionFibre Mv).liftPair (fun a c => R.fibreMor P pr a c) b b *ᵥ
        (Rp).fibreStarR μ η (R.superComp Mv Lf U V eqv s x b) = (Rp).fibreStarR μ η (R.superComp Mv Lf U V eqv s x b))
    {r B : ℕ} {c : Fin r → Fin B → Fin B → Fin A.N → ℂ} (hc : FinSuperStarAlgebra.StarMatrixUnits A c) :
    RegularFibre.VecUnits ((Rp).mulFam μ) ((Rp).cupVec μ η) ((Rp).unitVec η)
      (fun l p q b => R.superComp Mv Lf U V eqv s (c l p q) b) where
  mul b i p q i' p' q' := by
    show (Rp).leftMul μ (R.superComp Mv Lf U V eqv s (c i p q) b) b (R.superComp Mv Lf U V eqv s (c i' p' q') b) = _
    rw [leftMul_superComp Mv R Lf μ U V hee heo hoe hoo hshape eqv s hmulA, hc.mul]
    split_ifs
    · rfl
    · exact (R.superCompLin Mv Lf U V eqv s b).map_zero
  starL b i p q := by
    rw [RegularFibre.starL_cupVec, R.fibreStar_superComp_range Mv Lf hu hw eqv s μ hee heo hoe hoo hshape hmulA hs η
      hηL hηR hF hη he hue pr hres hU hV _ b (hstarL _ b), hc.star]
  starR b i p q := by
    rw [RegularFibre.starR_cupVec, R.fibreStarR_superComp_range Mv Lf hu hw eqv s μ hee heo hoe hoo hshape hmulA hs
      η hηL hηR hFR hη he hue pr hres hU hV _ b (hstarR _ b), hc.star]
  sum b := by
    have h : ∑ i, ∑ p, R.superComp Mv Lf U V eqv s (c i p p) b =
        R.superCompLin Mv Lf U V eqv s b (∑ i, ∑ p, c i p p) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      rfl
    rw [h, hc.sum, R.superCompLin_apply Mv Lf U V eqv s]
    exact superComp_unit (Mv := Mv) (R := R) (Lf := Lf) (U := U) (V := V) (eqv := eqv) (s := s) hs η hη he hue b

include hu hw in
/-- **The chart of the components of matrix units of all blocks is injective with image the range of a projection**
resolved by the points (Lemma 17.16 on `N`), when the blocks of the coordinate algebra have the dimension `B²`
and the components are matrix-unit vectors. -/
theorem unitChart_superComp_range (hs : s ≠ 0) (pr : R.w N ⟶ R.w N)
    (hres : ∀ (b : J₀) (t : Bool) (h : P.obj (b, false) ⟶ R.w N ⊗ P.obj (b, t)), h ≫ (pr ▷ P.obj (b, t)) = h →
      h ≫ ((∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (V j) ≫ V j) ▷ P.obj (b, t)) = h)
    (hU : ∀ i, U i ≫ pr = U i) (hV : ∀ j, V j ≫ pr = V j) {η : F.homSpan .empty N} (Z : A.EvenBlocks) {B : ℕ}
    (hk : ∀ l, Z.k l = B ^ 2) {c : Fin Z.r → Fin B → Fin B → Fin A.N → ℂ}
    (hx : RegularFibre.VecUnits ((Rp).mulFam μ) ((Rp).cupVec μ η) ((Rp).unitVec η)
      (fun l p q b => R.superComp Mv Lf U V eqv s (c l p q) b))
    (hdiag : ∀ l, ∑ p, c l p p = Z.z l) (b : J₀) :
    Function.Injective ((Rp).unitChart (fun l p q b => R.superComp Mv Lf U V eqv s (c l p q) b) b) ∧
      ∀ v : (Rp).Idx N b b → ℂ, (R.fermionFibre Mv).liftPair (fun a c => R.fibreMor P pr a c) b b *ᵥ v = v ↔
        ∃ X, (Rp).unitChart (fun l p q b => R.superComp Mv Lf U V eqv s (c l p q) b) b X = v := by
  let φ : BlockAlg (Fin Z.r) B →ₗ[ℂ] (Fin A.N → ℂ) :=
    { toFun := fun X => ∑ i, ∑ p, ∑ q, X i p q • c i p q
      map_add' := fun X Y => by
        simp only [Pi.add_apply, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a X => by
        simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  have hφ : ∀ X, (Rp).unitChart (fun l p q b => R.superComp Mv Lf U V eqv s (c l p q) b) b X =
      R.superCompLin Mv Lf U V eqv s b (φ X) := fun X => by
    rw [RegularFibre.unitChart_apply]
    show _ = R.superCompLin Mv Lf U V eqv s b (∑ i, ∑ p, ∑ q, X i p q • c i p q)
    simp only [map_sum, map_smul]
    rfl
  have hinjC : Function.Injective (R.superCompLin Mv Lf U V eqv s b) := fun x y hxy => by
    have h0 : R.superComp Mv Lf U V eqv s (x - y) b = 0 := by
      rw [← R.superCompLin_apply Mv Lf U V eqv s, map_sub, sub_eq_zero]
      exact hxy
    exact sub_eq_zero.mp (R.superComp_eq_zero Mv Lf eqv s hu hw hs (x - y) b h0)
  have hz : ∀ i, ∑ p, R.superComp Mv Lf U V eqv s (c i p p) b ≠ 0 := fun i h0 => by
    have h1 : R.superCompLin Mv Lf U V eqv s b (Z.z i) = 0 := by
      rw [← hdiag i, map_sum]
      exact h0
    exact Z.ne i (hinjC (h1.trans (map_zero _).symm))
  have hinj := (Rp).unitChart_injective hx b ((Rp).vecUnits_ne_zero hx b hz)
  have hinjφ : Function.Injective φ := fun X Y h => hinj (by rw [hφ, hφ, h])
  have hN : A.N = Z.r * B ^ 2 := by
    rw [Z.N_eq_sum_k, Finset.sum_congr rfl fun l _ => hk l, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hdim : Module.finrank ℂ (BlockAlg (Fin Z.r) B) = Module.finrank ℂ (Fin A.N → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hN, Module.finrank_pi_fintype]
    simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
    ring
  have hsurjφ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinjφ
  refine ⟨hinj, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · obtain ⟨y, rfl⟩ := R.exists_superComp_range Mv Lf U V eqv s hs pr hres b v hv
    obtain ⟨X, hX⟩ := hsurjφ y
    exact ⟨X, by rw [hφ, hX, R.superCompLin_apply Mv Lf U V eqv s]⟩
  · rintro ⟨X, rfl⟩
    rw [hφ, R.superCompLin_apply Mv Lf U V eqv s]
    exact R.superComp_fix Mv Lf U V eqv s pr hU hV _ b

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
