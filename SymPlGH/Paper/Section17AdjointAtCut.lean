module

public import SymPlGH.Paper.EdgeAt
public import SymPlGH.Paper.Section17AdjointParityAtCut
/-!
# Lemma 17.18 (the adjoint of `𝒜₀`) on the coordinate space of `𝒜₀`

At a face label `a`, the coordinate space `𝒜₀^a` of the wire `𝒜₀` is the range of the vacuum projection `P` of the
fibre of the strand at `(a, a)`, with the product `∇` (`leftMul μ`), the unit `u` (`unitVec η`) and the inner product
of the coordinates. The cup of `𝒜₀` is `∇^* u` restricted to `𝒜₀^a ⊗ 𝒜₀^a`, and `x†` is its image under `⟨x, ·⟩`
on the first factor (`zeroStar`, the projection by `P` of `fibreStar`); on the second factor it is `zeroStarR`.

`adjoint_on_range`: when `𝒜₀^a` is read through a finite `*`-superalgebra `A` by a linear map `sc` onto the range
of `P` carrying the product, the unit and the inner product up to a factor, the clauses (ii)–(iv) of Lemma 17.18 hold
on `𝒜₀^a` itself. `adjoint_of_zero_algebra_cut`: the clauses at the fermionic cut, for super points of the strand;
`adjoint_of_zero_algebra_at`: all of Lemma 17.18 at every fermionic cut, with (i) from `parity_map_at_cut`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17AdjointCut

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Evaluation.Ordinary
open SymPlGH.Algebra.SuperStar
open scoped Kronecker ComplexOrder

section Fibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {N : Word L} (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N) {a : Lab}

theorem star_conjTranspose_mulVec_dot {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (b : m → ℂ)
    (z : n → ℂ) : star (Aᴴ *ᵥ b) ⬝ᵥ z = star b ⬝ᵥ (A *ᵥ z) := by
  rw [Matrix.star_mulVec, conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]

/-- The trace form of the fibre against the coproduct of the unit. -/
theorem unit_dot_leftMul (v w : R.Idx N a a → ℂ) :
    star (R.unitVec η a) ⬝ᵥ R.leftMul μ v a w =
      star (R.unitCoprod μ η a) ⬝ᵥ relTensorVec (I₁ := fun k => R.Idx N a k) (I₂ := fun k => R.Idx N k a) a v w := by
  unfold RegularFibre.leftMul RegularFibre.unitCoprod RegularFibre.unitVec
  rw [star_conjTranspose_mulVec_dot, star_conjTranspose_mulVec_dot]

/-- **`⟨x†, w⟩ = ⟨u, x w⟩`** for the image `x†` of the coproduct of the unit under `⟨x, ·⟩` on its first factor. -/
theorem star_fibreStar_dot (v w : R.Idx N a a → ℂ) :
    star (R.fibreStar μ η v) ⬝ᵥ w = star (R.unitVec η a) ⬝ᵥ R.leftMul μ v a w := by
  rw [unit_dot_leftMul]
  simp only [RegularFibre.fibreStar, dotProduct, Fintype.sum_sigma, relTensorVec, Pi.star_apply, star_sum,
    star_mul', star_star]
  rw [Finset.sum_eq_single a (fun c _ hc => by simp [hc]) (fun h => absurd (Finset.mem_univ a) h)]
  simp only [dite_true, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **`⟨x†_R, w⟩ = ⟨u, w x⟩`** for the image of the coproduct of the unit under `⟨x, ·⟩` on its second factor. -/
theorem star_fibreStarR_dot (v w : R.Idx N a a → ℂ) :
    star (R.fibreStarR μ η v) ⬝ᵥ w = star (R.unitVec η a) ⬝ᵥ R.leftMul μ w a v := by
  rw [unit_dot_leftMul]
  simp only [RegularFibre.fibreStarR, dotProduct, Fintype.sum_sigma, relTensorVec, Pi.star_apply, star_sum,
    star_mul', star_star]
  rw [Finset.sum_eq_single a (fun c _ hc => by simp [hc]) (fun h => absurd (Finset.mem_univ a) h)]
  simp only [dite_true, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **The adjoint `x†` of `𝒜₀`**: the image of the cup of `𝒜₀` (the coproduct `∇^* u` of the unit cut down to
`𝒜₀^a ⊗ 𝒜₀^a` by the projection `P` onto `𝒜₀^a`) under `⟨x, ·⟩` on its first factor. -/
def zeroStar (P : Matrix (R.Idx N a a) (R.Idx N a a) ℂ) (x : R.Idx N a a → ℂ) : R.Idx N a a → ℂ :=
  P *ᵥ R.fibreStar μ η x

/-- The image of the cup of `𝒜₀` under `⟨x, ·⟩` on its second factor. -/
def zeroStarR (P : Matrix (R.Idx N a a) (R.Idx N a a) ℂ) (x : R.Idx N a a → ℂ) : R.Idx N a a → ℂ :=
  P *ᵥ R.fibreStarR μ η x

variable (P : Matrix (R.Idx N a a) (R.Idx N a a) ℂ) (hPa : Pᴴ = P) (hPP : P * P = P)
  {A : FinSuperStarAlgebra} (sc : (Fin A.N → ℂ) →ₗ[ℂ] (R.Idx N a a → ℂ))
  (hfix : ∀ x, P *ᵥ sc x = sc x) (honto : ∀ v, P *ᵥ v = v → ∃ x, v = sc x)
  (hmul : ∀ x y, R.leftMul μ (sc x) a (sc y) = sc (A.mul x y)) (hunit : sc A.u = R.unitVec η a)
  {κ : ℂ} (hdot : ∀ x y, star (sc x) ⬝ᵥ sc y = κ * FinSuperStarAlgebra.inner x y)

include hPa hPP honto in
/-- Two vectors with the same inner products with `𝒜₀^a` have the same projection onto `𝒜₀^a`. -/
theorem proj_eq_of_dot (f g : R.Idx N a a → ℂ) (h : ∀ y, star f ⬝ᵥ sc y = star g ⬝ᵥ sc y) : P *ᵥ f = P *ᵥ g := by
  have hd : P *ᵥ (P *ᵥ (f - g)) = P *ᵥ (f - g) := by rw [Matrix.mulVec_mulVec, hPP]
  obtain ⟨x, hx⟩ := honto _ hd
  have h0 : star (P *ᵥ (f - g)) ⬝ᵥ (P *ᵥ (f - g)) = 0 := by
    have e1 := star_conjTranspose_mulVec_dot Pᴴ (f - g) (P *ᵥ (f - g))
    rw [conjTranspose_conjTranspose, hPa, hd] at e1
    rw [e1, hx, star_sub, sub_dotProduct, h, sub_self]
  rw [dotProduct_star_self_eq_zero, Matrix.mulVec_sub, sub_eq_zero] at h0
  exact h0

include hunit hdot in
theorem unit_dot_sc (z : Fin A.N → ℂ) : star (R.unitVec η a) ⬝ᵥ sc z = κ * A.τ z := by
  rw [← hunit, hdot]
  rfl

include hPa hPP hfix honto hmul hunit hdot in
/-- **`x†` of the coordinates is the star of `A`.** -/
theorem zeroStar_sc (x : Fin A.N → ℂ) : zeroStar R μ η P (sc x) = sc (A.sstar x) := by
  unfold zeroStar
  rw [← hfix (A.sstar x)]
  refine proj_eq_of_dot R P hPa hPP sc honto _ _ fun y => ?_
  rw [star_fibreStar_dot, hmul, unit_dot_sc R η sc hunit hdot, hdot, ← A.τ_form, A.sstar_sstar]

include hPa hPP hfix honto hmul hunit hdot in
/-- **`x†` on the second factor is the star of `A`.** -/
theorem zeroStarR_sc (x : Fin A.N → ℂ) : zeroStarR R μ η P (sc x) = sc (A.sstar x) := by
  unfold zeroStarR
  rw [← hfix (A.sstar x)]
  refine proj_eq_of_dot R P hPa hPP sc honto _ _ fun y => ?_
  rw [star_fibreStarR_dot, hmul, unit_dot_sc R η sc hunit hdot, hdot, ← A.τ_form, A.sstar_sstar, A.τ_mul_comm]

/-- **The clauses (ii)–(iv) of Lemma 17.18** on the range `𝒜₀^a` of `P`, with the product `∇ = leftMul μ`, the unit
`u = unitVec η`, the inner product of the coordinates and `x† = zeroStar` (see `adjoint_on_range`). -/
abbrev AdjointClauses (R : RegularFibre F Lab) (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N) (a : Lab)
    (P : Matrix (R.Idx N a a) (R.Idx N a a) ℂ) : Prop :=
    -- (ii)
    (∀ v w, P *ᵥ v = v → P *ᵥ w = w →
      star (R.J N N a a *ᵥ relTensorVec (I₁ := fun k => R.Idx N a k) (I₂ := fun k => R.Idx N k a) a v w) ⬝ᵥ
          ((R.map μ a a)ᴴ *ᵥ R.unitVec η a) =
        star (R.J N N a a *ᵥ relTensorVec (I₁ := fun k => R.Idx N a k) (I₂ := fun k => R.Idx N k a) a w v) ⬝ᵥ
          ((R.map μ a a)ᴴ *ᵥ R.unitVec η a)) ∧
    (∀ v w, P *ᵥ v = v → P *ᵥ w = w →
      star (R.unitVec η a) ⬝ᵥ R.leftMul μ v a w = star (R.unitVec η a) ⬝ᵥ R.leftMul μ w a v) ∧
    -- (iii)
    (∀ v, P *ᵥ v = v → zeroStarR R μ η P v = zeroStar R μ η P v) ∧
    (∀ v w z, P *ᵥ v = v → P *ᵥ w = w → P *ᵥ z = z →
      star (R.leftMul μ v a w) ⬝ᵥ z = star w ⬝ᵥ R.leftMul μ (zeroStar R μ η P v) a z) ∧
    (∀ v w z, P *ᵥ v = v → P *ᵥ w = w → P *ᵥ z = z →
      star (R.leftMul μ w a v) ⬝ᵥ z = star w ⬝ᵥ R.leftMul μ z a (zeroStar R μ η P v)) ∧
    -- (iv)
    (∀ v, P *ᵥ zeroStar R μ η P v = zeroStar R μ η P v) ∧
    (∀ v, P *ᵥ v = v → zeroStar R μ η P (zeroStar R μ η P v) = v) ∧
    (∀ v w, P *ᵥ v = v → P *ᵥ w = w →
      zeroStar R μ η P (R.leftMul μ v a w) = R.leftMul μ (zeroStar R μ η P w) a (zeroStar R μ η P v)) ∧
    (∀ v w, P *ᵥ v = v → P *ᵥ w = w → star v ⬝ᵥ w = star (R.unitVec η a) ⬝ᵥ R.leftMul μ (zeroStar R μ η P v) a w) ∧
    (∀ v, P *ᵥ v = v → v ≠ 0 → 0 < (star (R.unitVec η a) ⬝ᵥ R.leftMul μ (zeroStar R μ η P v) a v).re)

include hPa hPP hfix honto hmul hunit hdot in
/-- **Lemma 17.18 (ii)–(iv) on the coordinate space `𝒜₀^a`** (the range of `P`), for its product `∇`, its unit `u`,
the inner product of the coordinates and `x†` (`zeroStar`), when `𝒜₀^a` is read through a finite `*`-superalgebra:
(ii) the cup `∇^* u` is unchanged on `𝒜₀^a ⊗ 𝒜₀^a` when the two factors are exchanged without a sign, and
`⟨u, x y⟩ = ⟨u, y x⟩`; (iii) `x†` is also the image of the cup under `⟨x, ·⟩` on its second factor, and the left and
the right multiplication by `x` have as adjoints the left and the right multiplication by `x†`; (iv) `x ↦ x†` is an
involution of `𝒜₀^a` that reverses products, `⟨x, y⟩ = ⟨u, x† y⟩`, and `y ↦ ⟨u, y⟩` is positive on `x† x` for
`x ≠ 0`. -/
theorem adjoint_on_range : AdjointClauses R μ η a P := by
  have hzs := zeroStar_sc R μ η P hPa hPP sc hfix honto hmul hunit hdot
  have htr : ∀ x y, star (R.unitVec η a) ⬝ᵥ R.leftMul μ (sc x) a (sc y) =
      star (R.unitVec η a) ⬝ᵥ R.leftMul μ (sc y) a (sc x) := fun x y => by
    rw [hmul, hmul, unit_dot_sc R η sc hunit hdot, unit_dot_sc R η sc hunit hdot, A.τ_mul_comm]
  have hform : ∀ v w, P *ᵥ v = v → P *ᵥ w = w →
      star v ⬝ᵥ w = star (R.unitVec η a) ⬝ᵥ R.leftMul μ (zeroStar R μ η P v) a w := by
    intro v w hv hw
    obtain ⟨x, rfl⟩ := honto v hv
    obtain ⟨y, rfl⟩ := honto w hw
    rw [hzs, hmul, unit_dot_sc R η sc hunit hdot, hdot, A.τ_form]
  refine ⟨fun v w hv hw => ?_, fun v w hv hw => ?_, fun v hv => ?_, fun v w z hv hw hz => ?_,
    fun v w z hv hw hz => ?_, fun v => ?_, fun v hv => ?_, fun v w hv hw => ?_, hform, fun v hv hv0 => ?_⟩
  · have e : ∀ v w : R.Idx N a a → ℂ,
        star (R.J N N a a *ᵥ relTensorVec (I₁ := fun k => R.Idx N a k) (I₂ := fun k => R.Idx N k a) a v w) ⬝ᵥ
          ((R.map μ a a)ᴴ *ᵥ R.unitVec η a) = star (star (R.unitVec η a) ⬝ᵥ R.leftMul μ v a w) := fun v w => by
      rw [Matrix.star_dotProduct, star_conjTranspose_mulVec_dot]
      rfl
    rw [e, e]
    obtain ⟨x, rfl⟩ := honto v hv
    obtain ⟨y, rfl⟩ := honto w hw
    rw [htr]
  · obtain ⟨x, rfl⟩ := honto v hv
    obtain ⟨y, rfl⟩ := honto w hw
    exact htr x y
  · obtain ⟨x, rfl⟩ := honto v hv
    rw [hzs, zeroStarR_sc R μ η P hPa hPP sc hfix honto hmul hunit hdot]
  · obtain ⟨x, rfl⟩ := honto v hv
    obtain ⟨y, rfl⟩ := honto w hw
    obtain ⟨z, rfl⟩ := honto z hz
    rw [hzs, hmul, hmul, hdot, hdot, ← A.τ_form, ← A.τ_form, A.sstar_mul, A.mul_assoc']
  · obtain ⟨x, rfl⟩ := honto v hv
    obtain ⟨y, rfl⟩ := honto w hw
    obtain ⟨z, rfl⟩ := honto z hz
    rw [hzs, hmul, hmul, hdot, hdot, ← A.τ_form, ← A.τ_form, A.sstar_mul, A.mul_assoc',
      A.τ_mul_comm (A.sstar x), A.mul_assoc']
  · unfold zeroStar
    rw [Matrix.mulVec_mulVec, hPP]
  · obtain ⟨x, rfl⟩ := honto v hv
    rw [hzs, hzs, A.sstar_sstar]
  · obtain ⟨x, rfl⟩ := honto v hv
    obtain ⟨y, rfl⟩ := honto w hw
    rw [hmul, hzs, hzs, hzs, hmul, A.sstar_mul]
  · rw [← hform v v hv hv]
    have hv' : v ≠ 0 := hv0
    rw [show (star v ⬝ᵥ v).re = ∑ i, Complex.normSq (v i) by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show star (v i) * v i = ((Complex.normSq (v i) : ℝ) : ℂ) by
        rw [Complex.normSq_eq_conj_mul_self]; rfl, Complex.ofReal_re]]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv'
    exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩

end Fibre

section Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity)
open SymPlGH.Paper.EdgeMirrorCut SymPlGH.Paper.EdgeCut
open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

set_option hygiene false in
local notation "PD" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀

set_option hygiene false in
local notation "PW" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀

set_option hygiene false in
local notation "Tu" => PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀

/-- **Lemma 17.18 (ii)–(iv) at the fermionic cut**: at every face label `a`, on the coordinate space `𝒜₀^a` of the
wire `𝒜₀` (the range of the vacuum `Q₀` on the fibre of the strand at `(a, a)`), with the product and the unit of
the strand over the record field and the inner product of the coordinates. -/
abbrev AdjointZeroAt {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even))) :
    Prop :=
  ∀ a : J₀, AdjointClauses (cutFibreF pd R Mv) (mulS pd Rf) (unitS pd Rf) a (cutVacF pd R Mv Q₀ a)

/-- The range of the vacuum on the fibre of the strand is self-adjoint. -/
theorem cutVacF_conjTranspose
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (Sp : CutSuperPoints pd R ε Q₀) (a : J₀) : (cutVacF pd R Mv Q₀ a)ᴴ = cutVacF pd R Mv Q₀ a := by
  rw [cutVacF_eq_liftPair]
  refine ((cutFermionFibre pd R Mv).liftPair_conjTranspose _ a a).symm.trans ?_
  refine (cutFermionFibre pd R Mv).liftPair_congr _ _ (fun b c => ?_) a a
  refine (GeneratedReading.conjTranspose_fibreMor Pl (cutReadingB pd R) _ b c).trans ?_
  rw [Sp.points.proj_adjoint]

/-- **Lemma 17.18 (ii)–(iv) at the fermionic cut.** For super points `Sp` of the strand at the cut resolving the range
of the vacuum `Q₀` (the wire `𝒜₀`), at every face label `a` the coordinate space `𝒜₀^a` with the product `∇` and
the unit `u` of the strand and the inner product of the coordinates satisfies: (ii) the cup `∇^* u` is unchanged on
`𝒜₀^a ⊗ 𝒜₀^a` when its two factors are exchanged without a sign, and `⟨u, x y⟩ = ⟨u, y x⟩`; (iii) `x†` (the image of
the cup under `⟨x, ·⟩` on its first factor) is also its image on the second factor, and the left and the right
multiplication by `x` have as adjoints the left and the right multiplication by `x†`; (iv) `x ↦ x†` is an involution
of `𝒜₀^a` that reverses products, `⟨x, y⟩ = ⟨u, x† y⟩`, and `y ↦ ⟨u, y⟩` is positive on `x† x` for `x ≠ 0`. -/
theorem adjoint_of_zero_algebra_cut {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (Sp : CutSuperPoints pd R ε Q₀) (h₁f : ∀ g : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ fo, g = 0)
    (B : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε) : AdjointZeroAt pd R Mv Rf Q₀ := by
  intro a
  have hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have ePM := cutPointMul_eq (pd := pd) (R := R) Rf hc (cutSigIn_copy Tu Rf) (cutSigOut_copy Tu Rf)
  have hη' : (cutReadingB pd R).e₀.inv ≫ (cutReadingB pd R).G
      (cutUnitG pd Tu Rf hr (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf)) = ∑ k, Sp.e (.inl k) • Sp.U k := by
    rw [cutUnitG_read (pd := pd) (R := R) Rf hr (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf), Iso.inv_hom_id_assoc]
    exact Sp.points.unit
  set sc := (cutReadingB pd R).superCompLin Mv (B.leftFermion Mv) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s
  refine adjoint_on_range (cutFibreF pd R Mv) (mulS pd Rf) (unitS pd Rf) (cutVacF pd R Mv Q₀ a)
    (cutVacF_conjTranspose pd R Mv Q₀ Sp a) (cutVacAt_idem pd R Mv Q₀ Sp h₁f a a) (sc a)
    (fun x => cutSuperComp_vac (B.leftFermion Mv) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s Q₀
      (Sp.points.U_comp_proj h₁f) (CutSuperPoints.V_comp_strand Q₀ Sp h₁f) x a)
    (fun v hv => superComp_onto_vacRange (B.leftFermion Mv) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp)
      Sp.s Sp.hs Q₀ Sp.points.total.symm a v hv)
    (fun x y => (cutReadingB pd R).leftMul_superComp Mv (B.leftFermion Mv)
      (cutMulG pd Tu Rf hc (cutSigIn_copy Tu Rf) (cutSigOut_copy Tu Rf)) Sp.U Sp.V
      (fun i j => by rw [ePM]; exact Sp.points.ee i j) (fun i j => by rw [ePM]; exact Sp.points.eo i j)
      (fun i j => by rw [ePM]; exact Sp.points.oe i j) (fun i j => by rw [ePM]; exact Sp.points.oo i j)
      Sp.points.coeff_shape (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s
      (Sp.points.coordAlgebra_mul Sp.eqv Sp.s Sp.laws Sp.hn) x y a)
    ((cutReadingB pd R).superComp_unit Mv (B.leftFermion Mv) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp)
      Sp.s Sp.hs _ hη' Sp.points.unit_odd (Sp.points.coordAlgebra_u Sp.eqv Sp.s Sp.laws Sp.hn) a)
    (fun x y => (cutReadingB pd R).dot_superComp Mv (B.leftFermion Mv) Sp.points.orthU Sp.points.orthV
      (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s x y a)

end Cut

namespace AtCut

open SymPlGH.Paper.EdgeMirrorCut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity ZChart)
open SymPlGH.Algebra.Super (gradingOp)
open SymPlGH.Algebra.SuperStar
open SymPlGH.CopyPartition (SpecialDaggerFrobeniusMatrix)
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

open SymPlGH.Paper.EdgeCut

section Statement

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

set_option hygiene false in
local notation "PD" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "PW" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter Lf.period))
set_option hygiene false in
local notation "Tu" => PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "cbS" => (s * ((Real.sqrt Dk : ℝ) : ℂ))
set_option hygiene false in
local notation "cCS" => ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (star s)⁻¹)
set_option hygiene false in
local notation "cZS" => star (star s * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ)))
set_option hygiene false in
local notation "pdA" => cutPd Lf hdiag scale frt hr₀ hrh₀ hW₀ Z hZalg hZproj (cCS * cCS)⁻¹ sh.cCounit
  (SymPlGH.Evaluation.Ordinary.Palette.readBNorm cg cbS)
  (SymPlGH.Evaluation.Ordinary.Palette.readXNorm c cg⁻¹ cbS) (cZS * cZS * ((Zb.r : ℂ) * Zb.r))⁻¹
  (cutScaleOf sT sF)
set_option hygiene false in
local notation "AA" => hP.coordAlgebra eqv s laws hn
set_option hygiene false in
local notation "scA" => (cutReadingB (pdA) R).superCompLin Mv (Bf.leftFermion Mv)
  (fun k => Ue k ≫ cutOutEven (pdA) R _ cutL_even_eq) (fun k => Vo k ≫ cutOutEven (pdA) R _ cutL_even_eq)
  (hP.coordEquiv eqv s laws hn) s


without_info_trees
/-- **The shared data of the records at the cut, with Lemma 17.18 at its fibres**: the shared data `sh` and, at every
chart of the record code letter and every scale, the clauses (ii)–(iv) of the lemma on the coordinate space of `𝒜₀`
at every face label (`AdjointZeroAt`), and (i): on `𝒜₀^a` the parity is the coordinates of the map of the palette
`closeRight ω P_{A₀A₀}`, the passage of the strand through itself closed on the right by the cup of the strand. -/
def AdjointShared {D : ℕ} [NeZero D]
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    (hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo
      (SymPlGH.Evaluation.Ordinary.Palette.mulReadA _ _ R) (SymPlGH.Evaluation.Ordinary.Palette.unitReadA _ _ R) M eu)
    {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ}
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1)
    (hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n)
    (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks) {Dk : ℕ} (cg : ℂ) {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D} {c : ℂ} (Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε) : Type 1 :=
  (sh : FermionCutShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c)) ×
    PLift (∀ (Z : ZChart (PD) (PW)) (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
      (hZproj : Z.proj = SymPlGH.Evaluation.Ordinary.Palette.statePZ (PD) (PW)) (sT sF : ℂ),
      AdjointZeroAt (pdA) R Mv sh.Rf sh.Q₀ ∧
      -- (i) the parity of `𝒜₀` is the closed passage, a map of the palette
      ∀ (a : J₀) (v : (cutFibreF (pdA) R Mv).Idx (.letter qStrandL) a a → ℂ), cutVacF (pdA) R Mv sh.Q₀ a *ᵥ v = v →
        (fibreZ (pdA) R Mv).map (SymPlGH.Paper.Section17.closeRight (cutToZ (pdA)
            (SymPlGH.Paper.Section17.cutCupR (pdA) CompiledLetter.even)) (crossAZ (pdA) _ (cutL_eq .even))) a a *ᵥ v =
          gradingOp (((SymPlGH.Evaluation.Ordinary.Palette.stateZReading (pdA).Z R).fermionFibre Mv).pairPar
            (.letter qStrandL) a a) *ᵥ v)

without_info_trees
/-- Lemma 17.18 at the fibres of the shared data of the records at the cut. -/
def adjointShared_of {D : ℕ} [NeZero D]
    {O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D}
    {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    {hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo
      (SymPlGH.Evaluation.Ordinary.Palette.mulReadA _ _ R) (SymPlGH.Evaluation.Ordinary.Palette.unitReadA _ _ R) M eu}
    {n : ℕ} {eqv : Fin m ⊕ Fin m' ≃ Fin n} {s : ℂ}
    {laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1}
    {hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n}
    {Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks} {Dk : ℕ} {cg : ℂ} {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D} {c : ℂ} {Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε}
    (sh : FermionCutShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c))
    (hs : s ≠ 0) (h₁f : ∀ g : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ fo, g = 0)
    (hpU : SymPlGH.Evaluation.Ordinary.Palette.PointsPass R Ue)
    (hpV : ∀ (b : PLetter Lf.period) (j : Fin m'), R.OddPointPasses Bf.toHalfBraiding (Vo j)
      (R.G (SymPlGH.Evaluation.Ordinary.Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) b))) :
    AdjointShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c) :=
  ⟨sh, ⟨fun Z hZalg hZproj sT sF =>
    ⟨adjoint_of_zero_algebra_cut _ R Mv sh.Rf sh.Q₀
      (CutSuperPoints.ofStrand _ R sh.Q₀ sh.hPr hP eqv hs laws hn) h₁f Bf,
    fun a v hv => parity_map_at_cut (pdA) R Mv sh.Q₀
      (CutSuperPoints.ofStrand (pdA) R sh.Q₀ sh.hPr hP eqv hs laws hn) Bf
      (fun i => crossAZ_pointPasses (pdA) R _ cutL_even_eq (hpU _ i))
      (fun j => crossAZ_oddPointPasses (pdA) R _ cutL_even_eq _ (hpV _ j)) sh.hA a v hv⟩⟩⟩

end Statement

open Lean Meta Elab Tactic in
/-- Closes `Nonempty (AdjointShared …)` from `Nonempty (FermionCutShared …)`, `s ≠ 0` and the absence of arrows
from the unit to the fermion: applies `adjointShared_of` inside the given `Nonempty`. -/
local elab "finish_adjoint " hsh:ident hs:ident hf:ident hu:ident hv:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let gty := (← instantiateMVars (← goal.getType)).consumeMData
  unless gty.isAppOfArity ``Nonempty 1 do throwError "finish_adjoint: goal is not Nonempty: {gty}"
  let hshE := mkFVar (← getFVarId hsh)
  let nty := (← instantiateMVars (← inferType hshE)).consumeMData
  unless nty.isAppOfArity ``Nonempty 1 do throwError "finish_adjoint: not a Nonempty: {nty}"
  let α := nty.appArg!
  let mut sty := α.consumeMData
  for _ in [:12] do
    if sty.isAppOfArity ``FermionCutShared 51 then break
    sty := (mkAppN sty.getAppFn.consumeMData sty.getAppArgs).headBeta.consumeMData
  unless sty.isAppOfArity ``FermionCutShared 51 do
    throwError "finish_adjoint: unexpected head {sty.getAppFn} {sty.getAppNumArgs}"
  let a := sty.getAppArgs
  let β := gty.appArg!
  let hsE := mkFVar (← getFVarId hs)
  let hfE := mkFVar (← getFVarId hf)
  let huE := mkFVar (← getFVarId hu)
  let hvE := mkFVar (← getFVarId hv)
  let u ← getLevel α
  let v ← getLevel β
  let f ← withLocalDeclD `sh α fun sh =>
    mkLambdaFVars #[sh] (mkApp2 (mkConst ``Nonempty.intro [v]) β
      (mkAppN (mkConst ``adjointShared_of) (a ++ #[sh, hsE, hfE, huE, hvE])))
  goal.assign (ShareCommon.shareCommon' (mkAppN (mkConst ``Nonempty.elim [u]) #[α, gty, hshE, f]))
  replaceMainGoal []

section Top

attribute [local instance] SymPlGH.Evaluation.Symmetric.CodeOpeningData.OpenedGrades.group
  SymPlGH.Evaluation.Symmetric.CodeOpeningData.OpenedGrades.fintype

variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period]

set_option hygiene false in
local notation "Pd" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "Wd" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀

without_info_trees
/-- **Lemma 17.18 (ii)–(iv) at every fermionic cut.** At every presentation with a nonzero moment at an odd degree,
at every opening datum, every braided cut fermion over a neutral fermion label and every set of super points of the
neutral sector at the cut (the quantifiers of `CutFermionSharedAt`), the shared data of the records exist and, at
every chart of the record code letter and every face label `a`, the coordinate space `𝒜₀^a` with its product, its
unit and the inner product of the coordinates satisfies the clauses (ii)–(iv) of the lemma (`AdjointZeroAt`), and
its parity is the coordinates of the closed passage of the strand through itself, a map of the palette (i). -/
theorem adjoint_of_zero_algebra_at_core :
    CutFermionSharedG (Φ := liftTypedFamily Lf (Pd).hdiag (Pd).scale (Pd).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput Pd) Pd Wd
      (@AdjointShared q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _) := by
  have hpin := cutFermionSuperPinsAt_of Lf hdiag scale frt hr₀ hrh₀ hW₀
    (cutSectorVacPinAt Lf hdiag scale frt hr₀ hrh₀ hW₀)
  have hsh := cutFermionSharedAt_of Lf hdiag scale frt hr₀ hrh₀ hW₀ hpin
  intro Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc fibreAdjoint
    fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf m m' U V M e hP
    hpU hpV n eqv laws hn Zb Dk hk
  note_app hp := (hpin) Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
      fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf
      m m' U V M e hP hpU hpV n eqv laws hn
  note_app hsh' := (hsh) Kc hG char D₁ hK hr hcr hLC G hlabel hZ iR iI fin T' monodromy Ssym hS sq hfib hInc
      fibreAdjoint fibreTensor fibreUnit Kf passageUnitary hpassage hτu hA hU hT hKf N iN S squares hL fl hf cf hco Bf
      m m' U V M e hP hpU hpV n eqv laws hn Zb Dk hk
  have hs : ((Real.sqrt ((Fintype.card G.Γ : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have hpos : 0 < Fintype.card G.Γ := Fintype.card_pos
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos)).ne'
  have h₁f := hp.1
  finish_adjoint hsh' hs h₁f hpU hpV

end Top

end AtCut

end SymPlGH.Paper.Section17AdjointCut
