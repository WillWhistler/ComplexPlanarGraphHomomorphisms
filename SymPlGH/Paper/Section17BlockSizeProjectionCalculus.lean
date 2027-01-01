module

public import SymPlGH.Paper.Section17BlockSizeProjection
public import SymPlGH.Paper.Section17CoordsMatrices
public import SymPlGH.Evaluation.Symmetric.FermionQueerStar
public import SymPlGH.Evaluation.Symmetric.FermionSuperCompLinear
public import SymPlGH.Evaluation.Symmetric.FermionPairFixed
public import SymPlGH.Evaluation.Ordinary.FibreActFaith

/-!
# Lemma 17.19, the projection `Π` as a map of the scalar calculus

In the coordinates of Lemma 17.16 the wire `𝒜₀` is a word `N` whose coordinate space between the face
labels `b` and `b` is read through orthonormal even and odd points `U`, `V` resolving the projection
`Pr` of `N` (`Σ U†U + Σ V†V = Pr`), with the component map `x ↦ x_b` (`superComp`) of the coordinate
superalgebra `A` of the points. The composite

  `Π̂ = |s|² · Pr ∘ μ ∘ (μ ⊗ 1) ∘ α⁻¹ ∘ (1 ⊗ c) ∘ α ∘ (κ ⊗ 1) ∘ λ⁻¹`,  `κ = (Pr ⊗ Pr) ∘ μ† ∘ η`

of the product `μ`, the unit `η`, the passage `c` of `N` through itself and the structural maps is a
map of the scalar calculus (`projHat`). Its coordinates at a face label `b` are the separability
operator of `A`, the projection `Π` of Lemma 17.19 (`projHat_superComp`): the cup `κ` has as
coordinates the cup `μ† u` of `A` (`cupKappa_mulVec`, read through `dot_superComp`), and the
passage is the signed exchange (`passage_superComp`). Between two different face labels its
coordinates are zero (`projHat_off`). The product restricted to the range of `Π` is the map
`μ ∘ (Π̂ ⊗ Π̂)` of the calculus (`prodHat_superComp`).

`blockSize_projection_calculus`: the last sentence of Lemma 17.19 in full.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.BlockSizeCalculus

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix Word
open SymPlGH.Evaluation.Ordinary (flipLabel relTensorVec RegularFermionFibre RegularFibre)
open SymPlGH.Evaluation.Ordinary.RegularFermionFibre (relTensorVec_sum_left relTensorVec_smul_left
  relTensorVec_zero_left ofEquiv_unitary)
open SymPlGH.Evaluation.Symmetric
open SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.Super (sgn gradingOp)
open SymPlGH.Paper.CoordsMatrices (passage_superComp)
open scoped Kronecker

/-! ## The maps of the composite -/

section Maps

variable {L : Type} {F : Alphabet L}

/-- The identity of a word as a generated map. -/
def idS (X : Word L) : F.homSpan X X := ⟨1, F.one_mem X⟩

/-- The composite `g ∘ f` of two generated maps. -/
def compS {X Y Z : Word L} (f : F.homSpan X Y) (g : F.homSpan Y Z) : F.homSpan X Z :=
  ⟨g.1 * f.1, F.comp_mem f.2 g.2⟩

/-- The tensor product `f ⊗ g` of two generated maps. -/
def tensorS {X X' Y Y' : Word L} (f : F.homSpan X X') (g : F.homSpan Y Y') :
    F.homSpan (.tensor X Y) (.tensor X' Y') :=
  ⟨f.1 ⊗ₖ g.1, F.tensor_mem f.2 g.2⟩

/-- The adjoint `f†` of a generated map. -/
def adjS {X Y : Word L} (f : F.homSpan X Y) : F.homSpan Y X := ⟨f.1ᴴ, F.adjoint_mem f.2⟩

/-- The left unitor `λ : 1 ⊗ X → X`. -/
def unitLS (X : Word L) : F.homSpan (.tensor .empty X) X :=
  ⟨ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit), F.read_mem (.unitL X)⟩

/-- The inverse `λ⁻¹ : X → 1 ⊗ X` of the left unitor. -/
def unitLInvS (X : Word L) : F.homSpan X (.tensor .empty X) := adjS (unitLS X)

/-- The associator `α : (X ⊗ Y) ⊗ Z → X ⊗ (Y ⊗ Z)`. -/
def assocS (X Y Z : Word L) : F.homSpan (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z)) :=
  ⟨ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)), F.read_mem (.assoc X Y Z)⟩

/-- The inverse `α⁻¹` of the associator. -/
def assocInvS (X Y Z : Word L) : F.homSpan (.tensor X (.tensor Y Z)) (.tensor (.tensor X Y) Z) :=
  ⟨(ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)))ᴴ,
    F.adjoint_mem (F.read_mem (.assoc X Y Z))⟩

variable {N : Word L}

/-- **The cup `κ = (Pr ⊗ Pr) ∘ μ† ∘ η`** of the wire in the range of `Pr`. -/
def cupKappa (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N) (Pr : F.homSpan N N) :
    F.homSpan .empty (.tensor N N) :=
  compS (compS η (adjS μ)) (tensorS Pr Pr)

/-- **The projection `Π̂ = |s|² · Pr ∘ μ ∘ (μ ⊗ 1) ∘ α⁻¹ ∘ (1 ⊗ c) ∘ α ∘ (κ ⊗ 1) ∘ λ⁻¹`** as a map of the
scalar calculus. -/
def projHat (s : ℂ) (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N) (Pr : F.homSpan N N)
    (c : F.homSpan (.tensor N N) (.tensor N N)) : F.homSpan N N :=
  (star s * s) • compS (compS (compS (compS (compS (compS (compS (unitLInvS N)
    (tensorS (cupKappa μ η Pr) (idS N))) (assocS N N N)) (tensorS (idS N) c)) (assocInvS N N N))
    (tensorS μ (idS N))) μ) Pr

/-- **The product restricted to the range of `Π`**, `μ ∘ (Π̂ ⊗ Π̂)`, as a map of the scalar calculus. -/
def prodHat (s : ℂ) (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N) (Pr : F.homSpan N N)
    (c : F.homSpan (.tensor N N) (.tensor N N)) : F.homSpan (.tensor N N) N :=
  compS (tensorS (projHat s μ η Pr c) (projHat s μ η Pr c)) μ

end Maps

/-! ## The coordinates of the structural maps in a regular fibre -/

section Fibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

theorem map_compS {X Y Z : Word L} (f : F.homSpan X Y) (g : F.homSpan Y Z) (a b : Lab) :
    R.map (compS f g) a b = R.map g a b * R.map f a b :=
  R.map_comp f g a b

theorem map_smulS {X Y : Word L} (r : ℂ) (f : F.homSpan X Y) (a b : Lab) :
    R.map (r • f) a b = r • R.map f a b :=
  R.map_smul r f a b

theorem map_idS (X : Word L) (a b : Lab) : R.map (idS X) a b = 1 :=
  R.map_one X a b

theorem map_adjS {X Y : Word L} (f : F.homSpan X Y) (a b : Lab) : R.map (adjS f) a b = (R.map f a b)ᴴ :=
  R.map_adjoint f a b

theorem map_tensorS_J {X X' Y Y' : Word L} (f : F.homSpan X X') (g : F.homSpan Y Y') (a c b : Lab)
    (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) :
    R.map (tensorS f g) a c *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
      R.J X' Y' a c *ᵥ relTensorVec b (R.map f a b *ᵥ x) (R.map g b c *ᵥ y) :=
  R.j_natural f g a c b x y

/-- **The coordinates of `λ⁻¹`**: `x ↦ J(1_a ⊗ x)`. -/
theorem map_unitLInvS (X : Word L) (a c : Lab) (x : R.Idx X a c → ℂ) :
    R.map (unitLInvS X) a c *ᵥ x = R.J .empty X a c *ᵥ relTensorVec a (Pi.single (R.unitPt a) 1) x := by
  have h : R.map (unitLS X) a c *ᵥ (R.J .empty X a c *ᵥ relTensorVec a (Pi.single (R.unitPt a) 1) x) = x :=
    R.J_unitL X a c x
  have e : R.map (unitLInvS X) a c * R.map (unitLS X) a c = 1 :=
    R.map_adjoint_mul_map (unitLS X) (ofEquiv_unitary _).1 a c
  conv_lhs => rw [← h]
  rw [mulVec_mulVec, e, one_mulVec]

/-- **The coordinates of `α`** on joined vectors. -/
theorem map_assocS (X Y Z : Word L) (a b c d : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ)
    (z : R.Idx Z c d → ℂ) :
    R.map (assocS X Y Z) a d *ᵥ
      (R.J (.tensor X Y) Z a d *ᵥ relTensorVec c (R.J X Y a c *ᵥ relTensorVec b x y) z) =
      R.J X (.tensor Y Z) a d *ᵥ relTensorVec b x (R.J Y Z b d *ᵥ relTensorVec c y z) :=
  R.J_assoc X Y Z a b c d x y z

/-- **The coordinates of `α⁻¹`** on joined vectors. -/
theorem map_assocInvS (X Y Z : Word L) (a b c d : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ)
    (z : R.Idx Z c d → ℂ) :
    R.map (assocInvS X Y Z) a d *ᵥ
      (R.J X (.tensor Y Z) a d *ᵥ relTensorVec b x (R.J Y Z b d *ᵥ relTensorVec c y z)) =
      R.J (.tensor X Y) Z a d *ᵥ relTensorVec c (R.J X Y a c *ᵥ relTensorVec b x y) z := by
  have e : R.map (assocInvS X Y Z) a d * R.map (assocS X Y Z) a d = 1 :=
    R.map_adjoint_mul_map (assocS X Y Z) (ofEquiv_unitary _).1 a d
  rw [← map_assocS R X Y Z a b c d x y z, mulVec_mulVec, e, one_mulVec]

/-- A vector on the pairs through the middle labels is its pairing with the joined unit vectors. -/
theorem apply_eq_star_relTensorVec_dot {I₁ I₂ : Lab → Type} [∀ c, Fintype (I₁ c)] [∀ c, Fintype (I₂ c)]
    [∀ c, DecidableEq (I₁ c)] [∀ c, DecidableEq (I₂ c)] (w : (Σ c, I₁ c × I₂ c) → ℂ) (c : Lab) (i : I₁ c)
    (j : I₂ c) :
    w ⟨c, (i, j)⟩ = star (relTensorVec c (Pi.single i 1) (Pi.single j 1)) ⬝ᵥ w := by
  have hs : relTensorVec (I₁ := I₁) (I₂ := I₂) c (Pi.single i 1) (Pi.single j 1) =
      Pi.single (⟨c, (i, j)⟩ : Σ c, I₁ c × I₂ c) 1 := by
    funext ⟨c', i', j'⟩
    by_cases h : c' = c
    · subst h
      simp only [relTensorVec, ↓reduceDIte]
      by_cases hi : i' = i
      · by_cases hj : j' = j
        · subst hi hj
          simp
        · simp [Pi.single_apply, hj]
      · simp [Pi.single_apply, hi]
    · simp only [relTensorVec, h, ↓reduceDIte]
      have h' : ¬ (⟨c', (i', j')⟩ : Σ c, I₁ c × I₂ c) = ⟨c, (i, j)⟩ :=
        fun e => h (Sigma.mk.inj_iff.mp e).1
      rw [Pi.single_apply]
      simp only [h', ↓reduceIte]
  rw [hs]
  simp [dotProduct, Pi.single_apply]

/-- Two vectors on the pairs through the middle labels with the same pairings with the joined unit
vectors are equal. -/
theorem ext_star_relTensorVec_dot {I₁ I₂ : Lab → Type} [∀ c, Fintype (I₁ c)] [∀ c, Fintype (I₂ c)]
    [∀ c, DecidableEq (I₁ c)] [∀ c, DecidableEq (I₂ c)] (w w' : (Σ c, I₁ c × I₂ c) → ℂ)
    (h : ∀ c i j, star (relTensorVec c (Pi.single i 1) (Pi.single j 1)) ⬝ᵥ w =
      star (relTensorVec c (Pi.single i 1) (Pi.single j 1)) ⬝ᵥ w') : w = w' := by
  funext ⟨c, (i, j)⟩
  rw [apply_eq_star_relTensorVec_dot w c i j, apply_eq_star_relTensorVec_dot w' c i j]
  exact h c i j

theorem star_dot_conjTranspose_mulVec {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℂ) (v : n → ℂ)
    (w : m → ℂ) : star v ⬝ᵥ (Mᴴ *ᵥ w) = star (M *ᵥ v) ⬝ᵥ w := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]

theorem leftMul_zero_left {N A : Word L} (μ : F.homSpan (.tensor N A) A) {a m : Lab} (b : Lab)
    (v : R.Idx A m b → ℂ) : R.leftMul μ (0 : R.Idx N a m → ℂ) b v = 0 := by
  simp only [RegularFibre.leftMul, relTensorVec_zero_left, mulVec_zero]

end Fibre

/-! ## The separability operator from the cup and the signed exchange -/

namespace Algebra

open FinSuperStarAlgebra

variable {A : FinSuperStarAlgebra}

theorem star_coord_single_dot (j : Fin A.N) (v : Fin A.N → ℂ) :
    star (Pi.single j (1 : ℂ) : Fin A.N → ℂ) ⬝ᵥ v = v j := by
  simp [dotProduct, Pi.single_apply]

theorem inner_coord_single (x : Fin A.N → ℂ) (a : Fin A.N) :
    FinSuperStarAlgebra.inner x (Pi.single a 1) = star (x a) := by
  simp [FinSuperStarAlgebra.inner_def, dotProduct, Pi.single_apply]

/-- **The pairing of a product with the unit is read on the cup**:
`⟨x y, u⟩ = Σ_(a,b) cup(a,b) x̄_a ȳ_b`. -/
theorem inner_mul_unit_eq_cup (x y : Fin A.N → ℂ) :
    FinSuperStarAlgebra.inner (A.mul x y) A.u =
      ∑ a, ∑ b, A.cupVec (a, b) * star (x a) * star (y b) := by
  rw [FinSuperStarAlgebra.inner_eq_τ, FinSuperStarAlgebra.mul_one', FinSuperStarAlgebra.sstar_mul]
  conv_lhs => rw [vec_eq_sum_single x, vec_eq_sum_single y]
  simp only [FinSuperStarAlgebra.sstar_sum, FinSuperStarAlgebra.sstar_smul, FinSuperStarAlgebra.sum_mul,
    FinSuperStarAlgebra.mul_sum, FinSuperStarAlgebra.smul_mul, FinSuperStarAlgebra.mul_smul,
    FinSuperStarAlgebra.τ_sum, FinSuperStarAlgebra.τ_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [FinSuperStarAlgebra.τ_form, FinSuperStarAlgebra.inner_def, star_coord_single_dot]
  simp only [cupVec]
  ring

variable {par : Fin A.N → Bool} (hγ : A.γ = Matrix.diagonal fun k => if par k then -1 else 1)
include hγ

theorem parity_single (k : Fin A.N) :
    A.γ *ᵥ Pi.single k 1 = if par k then -Pi.single k 1 else Pi.single k 1 := by
  rw [hγ]
  funext i
  rw [Matrix.mulVec_diagonal]
  by_cases h : i = k
  · subst h; split_ifs <;> simp
  · split_ifs <;> simp [h]

theorem signed_eq_sum (b : Fin A.N) (z : Fin A.N → ℂ) :
    (if par b then A.γ *ᵥ z else z) =
      ∑ c, (FinSuperStarAlgebra.exchSgn par b c * z c) • (Pi.single c 1 : Fin A.N → ℂ) := by
  funext k
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · cases hb : par b <;> cases hk : par k <;>
      simp [hb, hk, FinSuperStarAlgebra.exchSgn, FinSuperStarAlgebra.γ_apply hγ]
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

/-- **The composite of the cup, the signed exchange and the two products is the separability operator**:
`Σ_(a,b) cup(a,b) (e_a (±z)) e_b = sep z`, with the sign of the exchange of `e_b` and `z`. -/
theorem sum_cup_mul_eq_sep (z : Fin A.N → ℂ) :
    ∑ a, ∑ b, A.cupVec (a, b) • A.mul (A.mul (Pi.single a 1) (if par b then A.γ *ᵥ z else z))
      (Pi.single b 1) = A.sep *ᵥ z := by
  rw [← FinSuperStarAlgebra.sepComposite_eq_sep hγ, FinSuperStarAlgebra.sepComposite_mulVec_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [signed_eq_sum hγ, FinSuperStarAlgebra.mul_sum, FinSuperStarAlgebra.sum_mul,
    FinSuperStarAlgebra.mul_smul, FinSuperStarAlgebra.smul_mul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  ring

end Algebra

/-! ## The coordinates of `Π̂` in a reading -/

section Reading

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q}
  (Mv : FermionMove P f ε) {L : Type} {F : Alphabet L} (R : GeneratedReading d F)

set_option hygiene false in
local notation "RF" => (R.fermionFibre Mv).pairFibre

/-- **The coordinates of the projection resolved by the points vanish between different face labels**. -/
theorem pairFibre_map_off_zero (Lf : LeftFermion Mv) {N : Word L} {m m' : ℕ} (U : Fin m → (𝟙_ Q ⟶ R.w N))
    (V : Fin m' → (f ⟶ R.w N)) (Pr : F.homSpan N N)
    (hsum : ∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (V j) ≫ V j = R.G Pr) {a b : J₀} (hab : a ≠ b) :
    (RF).map Pr a b = 0 := by
  rw [RegularFermionFibre.pairFibre_map]
  have h0 : ∀ t : Bool, (R.fermionFibre Mv).map Pr (a, false) (b, t) = 0 := fun t => by
    show R.fibreMor P (R.G Pr) (a, false) (b, t) = 0
    funext i j
    change inner ℂ (R.basis P N (a, false) (b, t) i)
      ((P.rowState (a, false)).right (R.G Pr ▷ P.obj (b, t)) (R.basis P N (a, false) (b, t) j)) = 0
    obtain ⟨h, hh⟩ := ((P.rowState (a, false)).vector _).surjective (R.basis P N (a, false) (b, t) j)
    have ne : (a, false) ≠ (b, t) := fun e => hab (congrArg Prod.fst e)
    have ne' : (a, false) ≠ flipLabel (b, t) := fun e => hab (congrArg Prod.fst e)
    have hU0 : ∀ i, h ≫ (d.adjoint (U i) ▷ P.obj (b, t)) = 0 := fun i => P.unit_fibre_off ne _
    have hV0 : ∀ j, h ≫ (d.adjoint (V j) ▷ P.obj (b, t)) = 0 := fun j => by
      have h0 := P.off ne' (h ≫ (d.adjoint (V j) ▷ P.obj (b, t)) ≫ (Lf.l (b, t)).hom)
      simpa using congrArg (· ≫ (Lf.l (b, t)).inv) h0
    have hz : h ≫ (R.G Pr ▷ P.obj (b, t)) = 0 := by
      rw [← hsum, MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add, sum_whiskerRight,
        sum_whiskerRight, Preadditive.comp_sum, Preadditive.comp_sum]
      have z1 : ∑ i, h ≫ (d.adjoint (U i) ≫ U i) ▷ P.obj (b, t) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [comp_whiskerRight, ← Category.assoc, hU0, Limits.zero_comp]
      have z2 : ∑ j, h ≫ (d.adjoint (V j) ≫ V j) ▷ P.obj (b, t) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [comp_whiskerRight, ← Category.assoc, hV0, Limits.zero_comp]
      rw [z1, z2, add_zero]
    rw [← hh, ComplexDagger.RowState.right_vector, hz, map_zero, inner_zero_right]
  simp only [h0]
  ext ⟨s, x⟩ ⟨s', y⟩
  by_cases hs : s = s'
  · subst hs; simp [blockDiagonal'_apply_eq]
  · simp [blockDiagonal'_apply_ne _ _ _ hs]

/-- The parity of a coordinate: odd on the odd points. -/
def coordPar {m m' : ℕ} {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (k : Fin A.N) : Bool :=
  (eqv.symm k).isRight

/-- **The parity of the coordinate superalgebra is the diagonal sign of the points.** -/
theorem γ_eq_diagonal {m m' : ℕ} {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N)
    (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (GeneratedReading.ptPar k) * x (eqv k)) :
    A.γ = Matrix.diagonal fun k => if coordPar eqv k then -1 else 1 := by
  ext i j
  obtain ⟨k, rfl⟩ := eqv.surjective i
  have h := hγ (Pi.single j 1) k
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at h
  rw [h, Matrix.diagonal_apply, coordPar, Equiv.symm_apply_apply]
  rcases k with k | k
  · by_cases hij : eqv (.inl k) = j <;> simp [hij, GeneratedReading.ptPar, sgn]
  · by_cases hij : eqv (.inr k) = j <;> simp [hij, GeneratedReading.ptPar, sgn]

variable (B : FermionBraiding d f ε) {N : Word L} {m m' : ℕ} (U : Fin m → (𝟙_ Q ⟶ R.w N))
  (V : Fin m' → (f ⟶ R.w N)) {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)
  (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N) (Pr : F.homSpan N N)
  (c : F.homSpan (.tensor N N) (.tensor N N))
  {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}

set_option hygiene false in
local notation "sC" => R.superComp Mv (B.leftFermion Mv) U V eqv s

variable (hu : ∀ i i', U i' ≫ d.adjoint (U i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
  (hw : ∀ j j', V j' ≫ d.adjoint (V j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 _)
  (hee : ∀ i j, (λ_ (𝟙_ Q)).inv ≫ (U i ⊗ₘ U j) ≫ R.pointMul μ = ∑ k, M (.inl i) (.inl j) (.inl k) • U k)
  (heo : ∀ i j, (λ_ f).inv ≫ (U i ⊗ₘ V j) ≫ R.pointMul μ = ∑ k, M (.inl i) (.inr j) (.inr k) • V k)
  (hoe : ∀ i j, (ρ_ f).inv ≫ (V i ⊗ₘ U j) ≫ R.pointMul μ = ∑ k, M (.inr i) (.inl j) (.inr k) • V k)
  (hoo : ∀ i j, ε.inv ≫ (V i ⊗ₘ V j) ≫ R.pointMul μ = ∑ k, M (.inr i) (.inr j) (.inl k) • U k)
  (hshape : ∀ a b k, M a b k ≠ 0 → GeneratedReading.ptPar a + GeneratedReading.ptPar b = GeneratedReading.ptPar k)
  (hmulA : ∀ x y k, A.mul x y (eqv k) = ∑ a, ∑ b, s * M a b k * x (eqv a) * y (eqv b))
  (htot : ∀ (b : J₀) (t : Bool) (h : P.obj (b, false) ⟶ R.w N ⊗ P.obj (b, t)),
    h ≫ ((∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (V j) ≫ V j) ▷ P.obj (b, t)) = h)
  (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (GeneratedReading.ptPar k) * x (eqv k))
  (hs : s ≠ 0)
  (hη : R.e₀.inv ≫ R.G η = ∑ k, e (.inl k) • U k) (he : ∀ j, e (.inr j) = 0)
  (hue : ∀ k, A.u (eqv k) = s⁻¹ * e k)
  (hsum : ∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (V j) ≫ V j = R.G Pr)
  (hU : ∀ i, R.PointPasses (U i) (R.G c)) (hV : ∀ j, R.OddPointPasses B.toHalfBraiding (V j) (R.G c))

include htot hsum in
/-- The projection resolved by the points is the identity at a face label. -/
theorem map_Pr_diag (b : J₀) : (RF).map Pr b b = 1 :=
  R.pairFibre_map_eq_one Mv Pr b fun t h => by rw [← hsum]; exact htot b t h

include hu hw hee heo hoe hoo hshape hmulA htot hs hη he hue hsum in
/-- **The coordinates of the cup `κ`** at a face label `b` are the cup `μ† u` of the coordinate
superalgebra, read on the components of the coordinate vectors, up to `|s|⁻²`. -/
theorem cupKappa_mulVec (b : J₀) :
    (RF).map (cupKappa μ η Pr) b b *ᵥ Pi.single ((RF).unitPt b) 1 =
      (RF).J N N b b *ᵥ ((star s * s)⁻¹ • ∑ a, ∑ a', A.cupVec (a, a') •
        relTensorVec (I₁ := fun k => (RF).Idx N b k) (I₂ := fun k => (RF).Idx N k b) b (sC (Pi.single a 1) b) (sC (Pi.single a' 1) b)) := by
  have hss : star s * s ≠ 0 := mul_ne_zero (star_ne_zero.mpr hs) hs
  set K := ((RF).J N N b b)ᴴ *ᵥ ((RF).map (cupKappa μ η Pr) b b *ᵥ Pi.single ((RF).unitPt b) 1) with hK
  have hJK : (RF).map (cupKappa μ η Pr) b b *ᵥ Pi.single ((RF).unitPt b) 1 = (RF).J N N b b *ᵥ K := by
    rw [hK, mulVec_mulVec, ((RF).j_unitary N N b b).2, one_mulVec]
  rw [hJK]
  congr 1
  -- the pairing of `K` with joined vectors
  have pair : ∀ (c' : J₀) (X : (RF).Idx N b c' → ℂ) (Y : (RF).Idx N c' b → ℂ),
      star (relTensorVec c' X Y) ⬝ᵥ K =
        star ((RF).leftMul μ (((RF).map Pr b c')ᴴ *ᵥ X) b (((RF).map Pr c' b)ᴴ *ᵥ Y)) ⬝ᵥ (RF).unitVec η b := by
    intro c' X Y
    have hκ : (RF).map (cupKappa μ η Pr) b b =
        (RF).map (tensorS Pr Pr) b b * (((RF).map μ b b)ᴴ * (RF).map η b b) := by
      rw [cupKappa, map_compS, map_compS, map_adjS]
    have hT : ((RF).map (tensorS Pr Pr) b b)ᴴ = (RF).map (tensorS (adjS Pr) (adjS Pr)) b b := by
      rw [← map_adjS]
      congr 1
      exact Subtype.ext (Matrix.conjTranspose_kronecker _ _)
    rw [hK, star_dot_conjTranspose_mulVec, hκ, ← mulVec_mulVec, ← conjTranspose_conjTranspose
      ((RF).map (tensorS Pr Pr) b b), star_dot_conjTranspose_mulVec, hT, map_tensorS_J, map_adjS, map_adjS,
      ← mulVec_mulVec, star_dot_conjTranspose_mulVec]
    rfl
  refine ext_star_relTensorVec_dot _ _ fun c' i j => ?_
  rw [pair]
  by_cases hc : c' = b
  · subst hc
    rw [map_Pr_diag Mv R U V Pr htot hsum, conjTranspose_one, one_mulVec, one_mulVec]
    obtain ⟨x, hx⟩ := R.exists_superComp Mv (B.leftFermion Mv) U V eqv s hs htot c' (Pi.single i 1)
    obtain ⟨y, hy⟩ := R.exists_superComp Mv (B.leftFermion Mv) U V eqv s hs htot c' (Pi.single j 1)
    rw [hx, hy, R.leftMul_superComp Mv (B.leftFermion Mv) μ U V hee heo hoe hoo hshape eqv s hmulA,
      ← R.superComp_unit Mv (B.leftFermion Mv) U V eqv s hs η hη he hue c',
      R.dot_superComp Mv (B.leftFermion Mv) hu hw eqv s, Algebra.inner_mul_unit_eq_cup]
    simp only [dotProduct_smul, dotProduct_sum, RegularFibre.relTensorVec_dot_self,
      R.dot_superComp Mv (B.leftFermion Mv) hu hw eqv s, Algebra.inner_coord_single, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    field_simp
  · have h0 : (RF).map Pr b c' = 0 :=
      pairFibre_map_off_zero Mv R (B.leftFermion Mv) U V Pr hsum (Ne.symm hc)
    rw [h0, conjTranspose_zero, zero_mulVec, leftMul_zero_left, star_zero, zero_dotProduct]
    simp only [dotProduct_smul, dotProduct_sum, RegularFibre.relTensorVec_dot_ne (Ne.symm hc), smul_zero,
      Finset.sum_const_zero]

include hu hw hee heo hoe hoo hshape hmulA htot hγ hs hη he hue hsum hU hV in
/-- **The coordinates of `Π̂` are the projection `Π`** of Lemma 17.19: at every face label `b`, `Π̂`
sends the component of a coordinate vector `z` to the component of `sep z`. -/
theorem projHat_superComp (b : J₀) (z : Fin A.N → ℂ) :
    (RF).map (projHat s μ η Pr c) b b *ᵥ sC z b = sC (A.sep *ᵥ z) b := by
  have hγd := γ_eq_diagonal eqv hγ
  have hss : star s * s ≠ 0 := mul_ne_zero (star_ne_zero.mpr hs) hs
  have key : ∀ a a', (RF).map Pr b b *ᵥ ((RF).map μ b b *ᵥ ((RF).map (tensorS μ (idS N)) b b *ᵥ
      ((RF).map (assocInvS N N N) b b *ᵥ ((RF).map (tensorS (idS N) c) b b *ᵥ ((RF).map (assocS N N N) b b *ᵥ
        ((RF).J (.tensor N N) N b b *ᵥ relTensorVec (I₁ := fun k => (RF).Idx (.tensor N N) b k)
          (I₂ := fun k => (RF).Idx N k b) b ((RF).J N N b b *ᵥ
          relTensorVec (I₁ := fun k => (RF).Idx N b k) (I₂ := fun k => (RF).Idx N k b) b (sC (Pi.single a 1) b) (sC (Pi.single a' 1) b)) (sC z b))))))) =
      sC (A.mul (A.mul (Pi.single a 1) (if coordPar eqv a' then A.γ *ᵥ z else z)) (Pi.single a' 1)) b := by
    intro a a'
    have hg : (if coordPar eqv a' then gradingOp ((R.fermionFibre Mv).pairPar N b b) else 1) *ᵥ sC z b =
        sC (if coordPar eqv a' then A.γ *ᵥ z else z) b := by
      split_ifs
      · exact R.superComp_gradingOp Mv (B.leftFermion Mv) U V eqv s hγ z b
      · exact one_mulVec _
    have l1 := R.leftMul_superComp Mv (B.leftFermion Mv) μ U V hee heo hoe hoo hshape eqv s hmulA
      (Pi.single a 1) (if coordPar eqv a' then A.γ *ᵥ z else z) b
    have l2 := R.leftMul_superComp Mv (B.leftFermion Mv) μ U V hee heo hoe hoo hshape eqv s hmulA
      (A.mul (Pi.single a 1) (if coordPar eqv a' then A.γ *ᵥ z else z)) (Pi.single a' 1) b
    rw [RegularFibre.leftMul] at l1 l2
    rw [map_assocS, map_tensorS_J, map_idS, one_mulVec,
      passage_superComp Mv R B c U V eqv s hU hV hγ (Pi.single a' 1) (coordPar eqv a')
        (Algebra.parity_single hγd a') b b (sC z b), hg,
      map_assocInvS, map_tensorS_J, map_idS, one_mulVec, l1, l2, map_Pr_diag Mv R U V Pr htot hsum,
      one_mulVec]
  rw [projHat, map_smulS, Matrix.smul_mulVec]
  rw [map_compS, map_compS, map_compS, map_compS, map_compS, map_compS, map_compS]
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec]
  rw [map_unitLInvS, map_tensorS_J, map_idS, one_mulVec,
    cupKappa_mulVec Mv R B U V eqv s μ η Pr hu hw hee heo hoe hoo hshape hmulA htot hs hη he hue hsum b]
  simp (config := { proj := false }) only [Matrix.mulVec_smul, Matrix.mulVec_sum, relTensorVec_smul_left, relTensorVec_sum_left, key]
  rw [smul_smul, mul_inv_cancel₀ hss, one_smul, ← Algebra.sum_cup_mul_eq_sep hγd z]
  simp (config := { proj := false }) only [← R.superCompLin_apply Mv (B.leftFermion Mv) U V eqv s, map_sum, map_smul]

include B hsum in
/-- **The coordinates of `Π̂` vanish between different face labels.** -/
theorem projHat_off {a b : J₀} (hab : a ≠ b) : (RF).map (projHat s μ η Pr c) a b = 0 := by
  rw [projHat, map_smulS, map_compS, pairFibre_map_off_zero Mv R (B.leftFermion Mv) U V Pr hsum hab,
    zero_mul, smul_zero]

include hu hw hee heo hoe hoo hshape hmulA htot hγ hs hη he hue hsum hU hV in
/-- **The coordinates of the product restricted to the range of `Π`**: `μ ∘ (Π̂ ⊗ Π̂)` sends the joined
components of `x` and `y` to the component of `(sep x) (sep y)`. -/
theorem prodHat_superComp (b : J₀) (x y : Fin A.N → ℂ) :
    (RF).map (prodHat s μ η Pr c) b b *ᵥ ((RF).J N N b b *ᵥ relTensorVec (I₁ := fun k => (RF).Idx N b k) (I₂ := fun k => (RF).Idx N k b) b (sC x b) (sC y b)) =
      sC (A.mul (A.sep *ᵥ x) (A.sep *ᵥ y)) b := by
  have l := R.leftMul_superComp Mv (B.leftFermion Mv) μ U V hee heo hoe hoo hshape eqv s hmulA
    (A.sep *ᵥ x) (A.sep *ᵥ y) b
  rw [RegularFibre.leftMul] at l
  rw [prodHat, map_compS, ← mulVec_mulVec, map_tensorS_J,
    projHat_superComp Mv R B U V eqv s μ η Pr c hu hw hee heo hoe hoo hshape hmulA htot hγ hs hη he hue hsum
      hU hV b x,
    projHat_superComp Mv R B U V eqv s μ η Pr c hu hw hee heo hoe hoo hshape hmulA htot hγ hs hη he hue hsum
      hU hV b y, l]

include hu hw hee heo hoe hoo hshape hmulA htot hγ hs hη he hue hsum hU hV in
/-- **Lemma 17.19, the last sentence**: the orthogonal projection `Π` of `𝒜₀` onto the span of the units
of its summands is a map of the scalar calculus of grade zero, and so is the product of `𝒜₀` restricted
to its range.

In the coordinates read through orthonormal super points `U`, `V` resolving the projection `Pr` of the
wire `N`, with the product `μ`, the unit `η` and the passage `c` of `N` through itself, and for a
special coordinate superalgebra `A` with its block units `Z`: the separability operator `sep` of `A`
is the orthogonal projection onto the span of the block units; the map `projHat` of the calculus has
at every face label the coordinates `sep` and between different face labels the coordinates zero;
the product of two elements of the range lies in the range; and the map `prodHat = μ ∘ (Π̂ ⊗ Π̂)` of
the calculus has the coordinates of the product restricted to the range. -/
theorem blockSize_projection_calculus (hsp : A.m * A.mᴴ = 1) (Z : A.EvenBlocks) :
    (LinearMap.IsProj (Submodule.span ℂ (Set.range Z.z)) (Matrix.toLin' A.sep) ∧ A.sepᴴ = A.sep) ∧
    (∀ b z, (RF).map (projHat s μ η Pr c) b b *ᵥ sC z b = sC (A.sep *ᵥ z) b) ∧
    (∀ a b, a ≠ b → (RF).map (projHat s μ η Pr c) a b = 0) ∧
    (∀ x y, A.sep *ᵥ A.mul (A.sep *ᵥ x) (A.sep *ᵥ y) = A.mul (A.sep *ᵥ x) (A.sep *ᵥ y)) ∧
    (∀ b x y, (RF).map (prodHat s μ η Pr c) b b *ᵥ ((RF).J N N b b *ᵥ relTensorVec (I₁ := fun k => (RF).Idx N b k) (I₂ := fun k => (RF).Idx N k b) b (sC x b) (sC y b)) =
      sC (A.mul (A.sep *ᵥ x) (A.sep *ᵥ y)) b) := by
  have hP := Z.isProj_sep hsp
  refine ⟨⟨hP, FinSuperStarAlgebra.sep_conjTranspose⟩, fun b z => ?_, fun a b hab => ?_, fun x y => ?_,
    fun b x y => ?_⟩
  · exact projHat_superComp Mv R B U V eqv s μ η Pr c hu hw hee heo hoe hoo hshape hmulA htot hγ hs hη he hue
      hsum hU hV b z
  · exact projHat_off Mv R B U V s μ η Pr c hsum hab
  · have hx : A.sep *ᵥ x ∈ Submodule.span ℂ (Set.range Z.z) := by
      rw [← Matrix.toLin'_apply]; exact hP.map_mem x
    have hy : A.sep *ᵥ y ∈ Submodule.span ℂ (Set.range Z.z) := by
      rw [← Matrix.toLin'_apply]; exact hP.map_mem y
    rw [← Matrix.toLin'_apply]
    exact hP.map_id _ (FinSuperStarAlgebra.mul_mem_span_blocks Z hx hy)
  · exact prodHat_superComp Mv R B U V eqv s μ η Pr c hu hw hee heo hoe hoo hshape hmulA htot hγ hs hη he hue
      hsum hU hV b x y

end Reading

end SymPlGH.Paper.BlockSizeCalculus
