module

public import SymPlGH.Paper.Section17PlainCutComposites
public import SymPlGH.Paper.Section17AdjointAtCut
public import SymPlGH.Paper.Section17BlockSizeRange
public import SymPlGH.Paper.Section17CoordInner

/-!
# Lemmas 17.18 and 17.19 in the plain case, on the regular fibre of a reading

In the plain case of Lemma 17.16(b) the kernel of the grading is trivial: the wire `𝒜₀` is read through orthonormal
points `u_n` of the strand `N` resolving its vacuum `Q₀` (`R(Q₀) = Σ u_n† u_n`), and the coordinate algebra `A` of
the points has the trivial parity. At every face label `a` the coordinate space `𝒜₀^a` is the range of the fibre of
`Q₀` at `(a, a)` on the regular fibre of the reading, and `x ↦ x_a` (`plainComp`) carries `A` onto it.

* `adjoint_of_zero_algebra_plain`: Lemma 17.18: (i) the parity is trivial, and it is the closed passage of the strand
  through itself, a map of the scalar calculus; (ii)–(iv) on `𝒜₀^a` with the product, the unit and the inner product
  of the coordinates.
* `block_size_plain`: Lemma 17.19: the summands of `A`, all of one size `K`, are matrix algebras
  (`exists_typedDiagonalUnits`) with the inner product `n Tr(x* y)` (`matrixSummands_coordInner`), and the projection
  `Π` onto the span of the units of the summands is a map of the scalar calculus, as is the product restricted to its
  range (`projHat_plainComp`, `projHat_off_plain`, `prodHat_plainComp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.PlainCut

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix Word
open SymPlGH.Evaluation.Ordinary (relTensorVec RegularFibre CupStandard)
open SymPlGH.Evaluation.Ordinary.RegularFermionFibre (relTensorVec_sum_left relTensorVec_smul_left
  relTensorVec_zero_left)
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.GeneratedReading
open SymPlGH.Algebra.SuperStar
open SymPlGH.Paper.BlockSizeCalculus
open scoped Kronecker

universe u v

section Reading

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (P : PointedLabels d Lab)
  {L : Type} {F : Alphabet L} (R : GeneratedReading d F)

set_option hygiene false in
local notation "RF" => R.regularFibre P

variable {N : Word L} {A : FinSuperStarAlgebra} {u : Fin A.N → (𝟙_ Q ⟶ R.w N)} {s : ℂ}
  (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N) (Pr : F.homSpan N N)
  (c : F.homSpan (.tensor N N) (.tensor N N))

set_option hygiene false in
local notation "pc" => plainComp P R u s

variable (horth : ∀ i j, u j ≫ d.adjoint (u i) = if i = j then 𝟙 _ else 0)
  (hPr : R.G Pr = pointsProj d u)
  (hprod : ∀ x y, (λ_ (𝟙_ Q)).inv ≫ (coordPt u (s • x) ⊗ₘ coordPt u (s • y)) ≫ R.pointMul μ =
    coordPt u (s • A.mul x y))
  (hη : R.e₀.inv ≫ R.G η = coordPt u (s • A.u)) (hs : s ≠ 0)
  (hU : ∀ i, R.PointPasses (u i) (R.G c)) (hγ : A.γ = 1)

include hPr in
/-- The fibre of a map read as the projection onto the points is self-adjoint. -/
theorem map_conjTranspose_of_points (a b : Lab) : ((RF).map Pr a b)ᴴ = (RF).map Pr a b := by
  rw [← (RF).map_adjoint]
  change R.fibreMap P _ a b = R.fibreMap P Pr a b
  unfold GeneratedReading.fibreMap
  rw [R.G_adjoint, hPr, pointsProj_adjoint]

include horth hPr in
/-- The fibre of a map read as the projection onto orthonormal points is idempotent. -/
theorem map_idem_of_points (a b : Lab) : (RF).map Pr a b * (RF).map Pr a b = (RF).map Pr a b := by
  rw [← (RF).map_comp]
  change R.fibreMap P _ a b = R.fibreMap P Pr a b
  unfold GeneratedReading.fibreMap
  rw [R.G_comp, hPr, pointsProj_idem horth]

include hPr in
/-- **The fibre of the projection onto the points vanishes between different labels.** -/
theorem map_off_zero {b c : Lab} (hbc : b ≠ c) : (RF).map Pr b c = 0 := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [Matrix.zero_mulVec]
  set h : P.obj b ⟶ R.w N ⊗ P.obj c := ((P.rowState b).vector _).symm (decode (R.basis P N b c) (Pi.single j 1))
  have hv : (Pi.single j 1 : (RF).Idx N b c → ℂ) = plainCv P R h := (plainCv_decode P R _).symm
  rw [hv]
  change R.fibreMap P Pr b c *ᵥ plainCv P R h = 0
  rw [fibreMap_plainCv, hPr, pointsProj, sum_whiskerRight, Preadditive.comp_sum, plainCv_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [comp_whiskerRight, ← Category.assoc, P.unit_fibre_off hbc (h ≫ _), Limits.zero_comp, plainCv_zero]

include horth hPr in
/-- The points are fixed by a map read as the projection onto them. -/
theorem point_comp_of_points (i : Fin A.N) : u i ≫ R.G Pr = u i := by
  rw [hPr]
  exact point_comp_pointsProj horth i

/-! ## Lemma 17.18 -/

include horth hPr hprod hη hs hU in
/-- **Lemma 17.18 in the plain case.** Let the wire `𝒜₀` of grade zero be read through orthonormal points `u` of the
strand `N` resolving its vacuum `Pr` (`R(Pr) = Σ u† u`), with the coordinate algebra `A` of the points carrying the
product `μ` and the unit `η` (the coordinates `s x`), the points passing the passage `c` of the strand through itself
literally, and a standard cup `ω` of the strand. At every face label `a`, on the coordinate space `𝒜₀^a` (the range of
the fibre of `Pr` at `(a, a)`) with the product `∇`, the unit `u` and the inner product of the coordinates:
(i) the parity is trivial, and it is the coordinates of the map of the calculus `closeRight ω c`, the passage of the
strand through itself closed on the right by the cup; (ii) the cup `∇^* u` is unchanged when its two factors are
exchanged without a sign, and `⟨u, x y⟩ = ⟨u, y x⟩`; (iii) `x†` (the image of the cup under `⟨x, ·⟩` on its first
factor) is also its image on the second factor, and the left and the right multiplication by `x` have as adjoints the
left and the right multiplication by `x†`; (iv) `x ↦ x†` is an involution of `𝒜₀^a` that reverses products,
`⟨x, y⟩ = ⟨u, x† y⟩`, and `y ↦ ⟨u, y⟩` is positive on `x† x` for `x ≠ 0`. -/
theorem adjoint_of_zero_algebra_plain {Nb : Word L} (ω : F.homSpan .empty (.tensor N Nb))
    (hω : CupStandard (RF) ω) (a : Lab) :
    SymPlGH.Paper.Section17AdjointCut.AdjointClauses (RF) μ η a ((RF).map Pr a a) ∧
      ∀ v : (RF).Idx N a a → ℂ, (RF).map Pr a a *ᵥ v = v →
        (RF).map (SymPlGH.Paper.Section17.closeRight ω c) a a *ᵥ v = v := by
  refine ⟨SymPlGH.Paper.Section17AdjointCut.adjoint_on_range (RF) μ η ((RF).map Pr a a)
    (map_conjTranspose_of_points P R Pr hPr a a) (map_idem_of_points P R Pr horth hPr a a) (plainCompLin P R u s a)
    (fun x => plainComp_vac P R Pr (point_comp_of_points R Pr horth hPr) x a)
    (fun v hv => plainComp_onto_vacRange P R hs Pr hPr a v hv)
    (fun x y => leftMul_plainComp P R μ hprod x y a) (plainComp_unit P R η hη a)
    (fun x y => dot_plainComp P R horth x y a), fun v hv => ?_⟩
  obtain ⟨x, rfl⟩ := plainComp_onto_vacRange P R hs Pr hPr a v hv
  exact closeRight_passage_plainComp P R c hU ω hω a x

/-! ## Lemma 17.19 -/

include horth hPr hprod hη hs in
/-- **The coordinates of the cup `κ`** at a face label `b` are the cup `μ† u` of the coordinate algebra, read on the
components of the coordinate vectors, up to `|s|⁻²`. -/
theorem cupKappa_mulVec_plain (b : Lab) :
    (RF).map (cupKappa μ η Pr) b b *ᵥ Pi.single ((RF).unitPt b) 1 =
      (RF).J N N b b *ᵥ ((star s * s)⁻¹ • ∑ a, ∑ a', A.cupVec (a, a') •
        relTensorVec (I₁ := fun k => (RF).Idx N b k) (I₂ := fun k => (RF).Idx N k b) b
          (pc (Pi.single a 1) b) (pc (Pi.single a' 1) b)) := by
  have hPa := map_conjTranspose_of_points P R Pr hPr
  have hPP := map_idem_of_points P R Pr horth hPr
  have hfix : ∀ b x, (RF).map Pr b b *ᵥ pc x b = pc x b :=
    fun b x => plainComp_vac P R Pr (point_comp_of_points R Pr horth hPr) x b
  have honto : ∀ b v, (RF).map Pr b b *ᵥ v = v → ∃ x, v = pc x b :=
    fun b v hv => plainComp_onto_vacRange P R hs Pr hPr b v hv
  have hss : star s * s ≠ 0 := mul_ne_zero (star_ne_zero.mpr hs) hs
  set K := ((RF).J N N b b)ᴴ *ᵥ ((RF).map (cupKappa μ η Pr) b b *ᵥ Pi.single ((RF).unitPt b) 1) with hK
  have hJK : (RF).map (cupKappa μ η Pr) b b *ᵥ Pi.single ((RF).unitPt b) 1 = (RF).J N N b b *ᵥ K := by
    rw [hK, mulVec_mulVec, ((RF).j_unitary N N b b).2, one_mulVec]
  rw [hJK]
  congr 1
  have pair : ∀ (c' : Lab) (X : (RF).Idx N b c' → ℂ) (Y : (RF).Idx N c' b → ℂ),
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
    rw [hPa c']
    obtain ⟨x, hx⟩ := honto c' ((RF).map Pr c' c' *ᵥ Pi.single i 1) (by rw [mulVec_mulVec, hPP])
    obtain ⟨y, hy⟩ := honto c' ((RF).map Pr c' c' *ᵥ Pi.single j 1) (by rw [mulVec_mulVec, hPP])
    have self (v w : (RF).Idx N c' c' → ℂ) :
        star ((RF).map Pr c' c' *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ ((RF).map Pr c' c' *ᵥ w) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hPa]
    have hX : ∀ z, star (Pi.single i 1 : (RF).Idx N c' c' → ℂ) ⬝ᵥ pc z c' = star (pc x c') ⬝ᵥ pc z c' :=
      fun z => by rw [← hfix c' z, ← self, hx, hfix]
    have hY : ∀ z, star (Pi.single j 1 : (RF).Idx N c' c' → ℂ) ⬝ᵥ pc z c' = star (pc y c') ⬝ᵥ pc z c' :=
      fun z => by rw [← hfix c' z, ← self, hy, hfix]
    rw [hx, hy, leftMul_plainComp P R μ hprod, ← plainComp_unit P R η hη c', dot_plainComp P R horth,
      Algebra.inner_mul_unit_eq_cup]
    simp only [dotProduct_smul, dotProduct_sum, RegularFibre.relTensorVec_dot_self, hX, hY,
      dot_plainComp P R horth, Algebra.inner_coord_single, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    field_simp
  · have h0 : (RF).map Pr b c' = 0 := map_off_zero P R Pr hPr (Ne.symm hc)
    rw [h0, conjTranspose_zero, zero_mulVec, leftMul_zero_left, star_zero, zero_dotProduct]
    simp only [dotProduct_smul, dotProduct_sum, RegularFibre.relTensorVec_dot_ne (Ne.symm hc), smul_zero,
      Finset.sum_const_zero]

include hγ in
/-- The trivial parity in diagonal form. -/
theorem γ_eq_diagonal_false : A.γ = Matrix.diagonal fun k => if (fun _ : Fin A.N => false) k then -1 else 1 := by
  rw [hγ]
  ext i j
  simp [Matrix.diagonal, Matrix.one_apply]

include hγ in
/-- **The composite of the cup, the exchange and the two products is the separability operator**, at the trivial
parity. -/
theorem sum_cup_mul_eq_sep_plain (z : Fin A.N → ℂ) :
    ∑ a, ∑ b, A.cupVec (a, b) • A.mul (A.mul (Pi.single a 1) z) (Pi.single b 1) = A.sep *ᵥ z := by
  have h := Algebra.sum_cup_mul_eq_sep (γ_eq_diagonal_false hγ) z
  simpa using h

include horth hPr hprod hη hs hU hγ in
/-- **The coordinates of `Π̂` are the projection `Π`** of Lemma 17.19: at every face label `b`, `Π̂` sends the
component of a coordinate vector `z` to the component of `sep z`. -/
theorem projHat_plainComp (b : Lab) (z : Fin A.N → ℂ) :
    (RF).map (projHat s μ η Pr c) b b *ᵥ pc z b = pc (A.sep *ᵥ z) b := by
  have hss : star s * s ≠ 0 := mul_ne_zero (star_ne_zero.mpr hs) hs
  have hfix : ∀ b x, (RF).map Pr b b *ᵥ pc x b = pc x b :=
    fun b x => plainComp_vac P R Pr (point_comp_of_points R Pr horth hPr) x b
  have key : ∀ a a', (RF).map Pr b b *ᵥ ((RF).map μ b b *ᵥ ((RF).map (tensorS μ (idS N)) b b *ᵥ
      ((RF).map (assocInvS N N N) b b *ᵥ ((RF).map (tensorS (idS N) c) b b *ᵥ ((RF).map (assocS N N N) b b *ᵥ
        ((RF).J (.tensor N N) N b b *ᵥ relTensorVec (I₁ := fun k => (RF).Idx (.tensor N N) b k)
          (I₂ := fun k => (RF).Idx N k b) b ((RF).J N N b b *ᵥ
          relTensorVec (I₁ := fun k => (RF).Idx N b k) (I₂ := fun k => (RF).Idx N k b) b (pc (Pi.single a 1) b)
            (pc (Pi.single a' 1) b)) (pc z b))))))) =
      pc (A.mul (A.mul (Pi.single a 1) z) (Pi.single a' 1)) b := by
    intro a a'
    have l1 := leftMul_plainComp P R μ hprod (Pi.single a 1) z b
    have l2 := leftMul_plainComp P R μ hprod (A.mul (Pi.single a 1) z) (Pi.single a' 1) b
    rw [RegularFibre.leftMul] at l1 l2
    rw [map_assocS, map_tensorS_J, map_idS, one_mulVec, map_J_plainComp P R c hU (Pi.single a' 1) b b (pc z b),
      map_assocInvS, map_tensorS_J, map_idS, one_mulVec, l1, l2, hfix b _]
  rw [projHat, map_smulS, Matrix.smul_mulVec]
  rw [map_compS, map_compS, map_compS, map_compS, map_compS, map_compS, map_compS]
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec]
  rw [map_unitLInvS, map_tensorS_J, map_idS, one_mulVec, cupKappa_mulVec_plain P R μ η Pr horth hPr hprod hη hs b]
  simp (config := { proj := false }) only [Matrix.mulVec_smul, Matrix.mulVec_sum, relTensorVec_smul_left,
    relTensorVec_sum_left, key]
  rw [smul_smul, mul_inv_cancel₀ hss, one_smul, ← sum_cup_mul_eq_sep_plain hγ z]
  simp (config := { proj := false }) only [← plainCompLin_apply P R u s, map_sum, map_smul]

include hPr in
/-- **The coordinates of `Π̂` vanish between different face labels.** -/
theorem projHat_off_plain {a b : Lab} (hab : a ≠ b) : (RF).map (projHat s μ η Pr c) a b = 0 := by
  rw [projHat, map_smulS, map_compS, map_off_zero P R Pr hPr hab, zero_mul, smul_zero]

include horth hPr hprod hη hs hU hγ in
/-- **The coordinates of the product restricted to the range of `Π`**: `μ ∘ (Π̂ ⊗ Π̂)` sends the joined components of
`x` and `y` to the component of `(sep x) (sep y)`. -/
theorem prodHat_plainComp (b : Lab) (x y : Fin A.N → ℂ) :
    (RF).map (prodHat s μ η Pr c) b b *ᵥ ((RF).J N N b b *ᵥ relTensorVec (I₁ := fun k => (RF).Idx N b k)
      (I₂ := fun k => (RF).Idx N k b) b (pc x b) (pc y b)) = pc (A.mul (A.sep *ᵥ x) (A.sep *ᵥ y)) b := by
  have l := leftMul_plainComp P R μ hprod (A.sep *ᵥ x) (A.sep *ᵥ y) b
  rw [RegularFibre.leftMul] at l
  rw [prodHat, map_compS, ← mulVec_mulVec, map_tensorS_J,
    projHat_plainComp P R μ η Pr c horth hPr hprod hη hs hU hγ b x,
    projHat_plainComp P R μ η Pr c horth hPr hprod hη hs hU hγ b y, l]

include horth hPr hprod hη hs hU hγ in
/-- **Lemma 17.19 in the plain case.** In the coordinates read through orthonormal points `u` resolving the vacuum
`Pr` of the strand `N`, with the product `μ`, the unit `η`, the passage `c` of `N` through itself passed by the
points literally, and the coordinate algebra `A` of the points (with the trivial parity), special, whose blocks (the
summands of `𝒜₀`) all have the dimension `K`:

* every summand is a matrix algebra with a parity given by a diagonal matrix of signs, or a Clifford summand, at the
  common size (`exists_typedDiagonalUnits`);
* the summands split into full matrix algebras `Mat_n(ℂ)` of one size `n`, on which, with `x ↦ x†` the adjoint of
  matrices, `⟨x, y⟩ = n Tr(x* y)` and `⟨u, x⟩ = n Tr(x)` (`matrixSummands_coordInner`);
* the separability operator `sep` of `A` is the orthogonal projection `Π` onto the span of the units of the summands;
  the map `projHat` of the calculus has at every face label the coordinates `sep` and between different face labels
  the coordinates zero; the product of two elements of the range lies in the range; and the map
  `prodHat = μ ∘ (Π̂ ⊗ Π̂)` of the calculus has the coordinates of the product restricted to the range. -/
theorem block_size_plain (hsp : A.m * A.mᴴ = 1) (Z : A.EvenBlocks) {K : ℕ} (hK : ∀ l, Z.k l = K) :
    (∃ (μ' B : ℕ) (U : FinSuperStarAlgebra.SuperDiagonalUnits A Z B), (μ' = 1 ∨ μ' = 2) ∧ 0 < B ∧
      (∀ l, Z.k l = μ' * B ^ 2) ∧
      (μ' = 1 → ∀ l p x, A.γ *ᵥ x = -x → A.mul (A.mul (U.y l p) x) (U.y l p) = 0) ∧
      (μ' = 2 → ∃ c : Fin A.N → ℂ, A.γ *ᵥ c = -c ∧ A.Central c ∧ A.mul c c = A.u ∧ A.sstar c = c ∧
        ∀ l p x, A.γ *ᵥ x = -x → ∃ ν : ℂ, A.mul (A.mul (U.y l p) x) (U.y l p) = ν • A.mul (U.y l p) c)) ∧
    (∃ (n : ℕ) (t sz : Fin Z.r → ℕ) (S : ∀ l, Fin (t l) → SymPlGH.Paper.Section17.MatrixSummand A (sz l)),
      (∀ l, sz l = n) ∧ (∀ l, SymPlGH.Paper.Section17.BlockType (Z.z l) (S l) K) ∧
      (∀ l, ∑ i, (S l i).unit = Z.z l) ∧ ∑ l, ∑ i, (S l i).unit = A.u ∧
      (∀ l i i', A.mul (S l i).unit (S l i').unit = if i = i' then (S l i).unit else 0) ∧
      (∀ l i (X : Matrix (Fin (sz l)) (Fin (sz l)) ℂ),
        SymPlGH.Paper.EdgeCalculus.cupDagger A ((S l i).c *ᵥ matCoords X) = (S l i).c *ᵥ matCoords Xᴴ) ∧
      (∀ l i (X Y : Matrix (Fin (sz l)) (Fin (sz l)) ℂ),
        FinSuperStarAlgebra.inner ((S l i).c *ᵥ matCoords X) ((S l i).c *ᵥ matCoords Y) = (n : ℂ) * (Xᴴ * Y).trace) ∧
      ∀ l i (X : Matrix (Fin (sz l)) (Fin (sz l)) ℂ),
        FinSuperStarAlgebra.inner A.u ((S l i).c *ᵥ matCoords X) = (n : ℂ) * X.trace) ∧
    (LinearMap.IsProj (Submodule.span ℂ (Set.range Z.z)) (Matrix.toLin' A.sep) ∧ A.sepᴴ = A.sep) ∧
    (∀ b z, (RF).map (projHat s μ η Pr c) b b *ᵥ pc z b = pc (A.sep *ᵥ z) b) ∧
    (∀ a b, a ≠ b → (RF).map (projHat s μ η Pr c) a b = 0) ∧
    (∀ x y, A.sep *ᵥ A.mul (A.sep *ᵥ x) (A.sep *ᵥ y) = A.mul (A.sep *ᵥ x) (A.sep *ᵥ y)) ∧
    (∀ b x y, (RF).map (prodHat s μ η Pr c) b b *ᵥ ((RF).J N N b b *ᵥ relTensorVec (I₁ := fun k => (RF).Idx N b k)
      (I₂ := fun k => (RF).Idx N k b) b (pc x b) (pc y b)) = pc (A.mul (A.sep *ᵥ x) (A.sep *ᵥ y)) b) := by
  have hP := Z.isProj_sep hsp
  refine ⟨FinSuperStarAlgebra.exists_typedDiagonalUnits Z hK, SymPlGH.Paper.Section17.matrixSummands_coordInner hsp Z hK,
    ⟨hP, FinSuperStarAlgebra.sep_conjTranspose⟩, fun b z => projHat_plainComp P R μ η Pr c horth hPr hprod hη hs hU hγ b z,
    fun a b hab => projHat_off_plain P R μ η Pr c hPr hab, fun x y => ?_,
    fun b x y => prodHat_plainComp P R μ η Pr c horth hPr hprod hη hs hU hγ b x y⟩
  have hx : A.sep *ᵥ x ∈ Submodule.span ℂ (Set.range Z.z) := by
    rw [← Matrix.toLin'_apply]; exact hP.map_mem x
  have hy : A.sep *ᵥ y ∈ Submodule.span ℂ (Set.range Z.z) := by
    rw [← Matrix.toLin'_apply]; exact hP.map_mem y
  rw [← Matrix.toLin'_apply]
  exact hP.map_id _ (FinSuperStarAlgebra.mul_mem_span_blocks Z hx hy)

end Reading

end SymPlGH.Paper.PlainCut
