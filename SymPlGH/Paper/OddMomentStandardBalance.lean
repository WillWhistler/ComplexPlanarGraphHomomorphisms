module

public import SymPlGH.Paper.OddMomentEnvelopeStandard

/-!
# Spherical conjugate pairs are standard

A conjugate pair `(X̄, s, r)` of `X` gives two functionals on the endomorphisms of `X`: the left one
`W ↦ s^* (W 1_X̄) s` (`lfun`) and the right one `W ↦ r^* (1_X̄ W) r` (`rfun`). The pair is *spherical* if they agree
(`Spherical`).

* The pair of the unit is spherical, the nested pair of a tensor product of spherical pairs is spherical, and the
  dual pair of a spherical pair is spherical.
* For spherical pairs of `X` and `X'` the right and the left bending of every map `T : X ⟶ X'` agree
  (`rmate_eq_lmate`). The proof is the positivity of the modular operator: `θ = lmate⁻¹ ∘ rmate` on the maps
  `X ⟶ X'` satisfies `⟨U, θ U⟩ = ⟨U, θ⁻¹ U⟩ = ‖U^*‖²` for the inner product `⟨U, V⟩ = ω(s^*(V U^* 1) s)`, so `θ`
  and `θ⁻¹` agree, `θ² = 1`, and a positive operator with square `1` is the identity.

So the spherical pairs are a choice of standard pairs as soon as every object has one (`sphericalPairs`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace Sph

variable {X X' : C}

/-- The left functional `W ↦ s^* (W 1_X̄) s` of a conjugate pair. -/
def lfun (P : ConjugatePair d X) (W : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C := P.s ≫ W ▷ P.dual ≫ d.adjoint P.s

/-- The right functional `W ↦ r^* (1_X̄ W) r` of a conjugate pair. -/
def rfun (P : ConjugatePair d X) (W : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C := P.r ≫ P.dual ◁ W ≫ d.adjoint P.r

/-- **A spherical conjugate pair**: its left and right functionals agree. -/
def Spherical (P : ConjugatePair d X) : Prop := ∀ W : X ⟶ X, lfun P W = rfun P W

/-- **A balanced conjugate pair** for a faithful positive functional `τ` on the scalars: the left and right closed
values of every map agree under `τ`. On a wire with one part `π X π'` the two closed values are numbers times the
minimal projections `π` and `π'` of the scalars; for the functional with the value `1` at every minimal projection
this is the balance of the cups (Section 43, step *Balanced cups*), and for scalars that are the numbers it is
sphericity. -/
def SphericalAt (τ : d.toComplexDagger.RowState (𝟙_ C)) (P : ConjugatePair d X) : Prop :=
  ∀ W : X ⟶ X, τ.functional (lfun P W) = τ.functional (rfun P W)

/-- A spherical pair is balanced for every functional on the scalars. -/
theorem Spherical.sphericalAt {P : ConjugatePair d X} (hP : Spherical P) (τ : d.toComplexDagger.RowState (𝟙_ C)) :
    SphericalAt τ P := fun W => congrArg τ.functional (hP W)

/-- The left dual of `X` given by a conjugate pair: the exact pairing `(r, s^*)` of `X̄` with `X`. -/
@[instance_reducible]
def ldual (P : ConjugatePair d X) : HasLeftDual X :=
  { leftDual := P.dual, exact := P.dualPair.exactPairing }

theorem rmate_def (P : ConjugatePair d X) (P' : ConjugatePair d X') (T : X ⟶ X') :
    rmate P P' T = @rightAdjointMate C _ _ X X' P.hasRightDual P'.hasRightDual T := rfl

theorem lmate_def (P : ConjugatePair d X) (P' : ConjugatePair d X') (T : X ⟶ X') :
    lmate P P' T = @leftAdjointMate C _ _ X X' (ldual P) (ldual P') T := rfl

theorem cup_rmate (P : ConjugatePair d X) (P' : ConjugatePair d X') (T : X ⟶ X') :
    P'.s ≫ X' ◁ rmate P P' T = P.s ≫ T ▷ P.dual :=
  @coevaluation_comp_rightAdjointMate C _ _ X X' P.hasRightDual P'.hasRightDual T

theorem cap_rmate (P : ConjugatePair d X) (P' : ConjugatePair d X') (T : X ⟶ X') :
    rmate P P' T ▷ X ≫ d.adjoint P.r = P'.dual ◁ T ≫ d.adjoint P'.r :=
  @rightAdjointMate_comp_evaluation C _ _ X X' P.hasRightDual P'.hasRightDual T

theorem cup_lmate (P : ConjugatePair d X) (P' : ConjugatePair d X') (T : X ⟶ X') :
    P'.r ≫ lmate P P' T ▷ X' = P.r ≫ P.dual ◁ T :=
  @coevaluation_comp_leftAdjointMate C _ _ X X' (ldual P) (ldual P') T

theorem cap_lmate (P : ConjugatePair d X) (P' : ConjugatePair d X') (T : X ⟶ X') :
    X ◁ lmate P P' T ≫ d.adjoint P.s = T ▷ P'.dual ≫ d.adjoint P'.s :=
  @leftAdjointMate_comp_evaluation C _ _ X X' (ldual P) (ldual P') T

theorem rmate_adj_cap (P : ConjugatePair d X) (P' : ConjugatePair d X') (T : X ⟶ X') :
    X' ◁ d.adjoint (rmate P P' T) ≫ d.adjoint P'.s = d.adjoint T ▷ P.dual ≫ d.adjoint P.s := by
  have h := congrArg d.adjoint (cup_rmate P P' T)
  simpa only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight] using h

theorem rmate_adj_cup (P : ConjugatePair d X) (P' : ConjugatePair d X') (T : X ⟶ X') :
    P.r ≫ d.adjoint (rmate P P' T) ▷ X = P'.r ≫ P'.dual ◁ d.adjoint T := by
  have h := congrArg d.adjoint (cap_rmate P P' T)
  simpa only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint] using h

theorem lmate_adj_cap (P : ConjugatePair d X) (P' : ConjugatePair d X') (T : X ⟶ X') :
    d.adjoint (lmate P P' T) ▷ X' ≫ d.adjoint P'.r = P.dual ◁ d.adjoint T ≫ d.adjoint P.r := by
  have h := congrArg d.adjoint (cup_lmate P P' T)
  simpa only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight] using h

theorem lmate_adj_cup (P : ConjugatePair d X) (P' : ConjugatePair d X') (T : X ⟶ X') :
    P.s ≫ X ◁ d.adjoint (lmate P P' T) = P'.s ≫ d.adjoint T ▷ P'.dual := by
  have h := congrArg d.adjoint (cap_lmate P P' T)
  simpa only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint] using h

/-- A map out of `X` is recovered from its composite with the cup `s` by the snake. -/
theorem snake_s (P : ConjugatePair d X) {Z : C} (U : X ⟶ Z) :
    U = (λ_ X).inv ≫ (P.s ≫ U ▷ P.dual) ▷ X ≫ (α_ _ _ _).hom ≫ Z ◁ d.adjoint P.r ≫ (ρ_ Z).hom := by
  have zag := P.zag
  simp only [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc]
  rw [← whisker_exchange_assoc, reassoc_of% zag]
  simp

/-- A map out of `X` is recovered from its composite with the cup `r` by the snake. -/
theorem snake_r (P : ConjugatePair d X) {Z : C} (U : X ⟶ Z) :
    U = (ρ_ X).inv ≫ X ◁ (P.r ≫ P.dual ◁ U) ≫ (α_ _ _ _).inv ≫ d.adjoint P.s ▷ Z ≫ (λ_ Z).hom := by
  have zig : X ◁ P.r ≫ (α_ _ _ _).inv ≫ d.adjoint P.s ▷ X = (ρ_ X).hom ≫ (λ_ X).inv := P.dualPair.zig
  simp only [whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc]
  rw [whisker_exchange_assoc, reassoc_of% zig]
  simp

theorem eq_zero_of_s (P : ConjugatePair d X) {Z : C} {U : X ⟶ Z} (h : P.s ≫ U ▷ P.dual = 0) : U = 0 := by
  rw [snake_s P U, h]; simp

theorem eq_zero_of_r (P : ConjugatePair d X) {Z : C} {U : X ⟶ Z} (h : P.r ≫ P.dual ◁ U = 0) : U = 0 := by
  rw [snake_r P U, h]; simp

variable (P : ConjugatePair d X) (P' : ConjugatePair d X')

/-- The right bending as a linear map. -/
def rmL : (X ⟶ X') →ₗ[ℂ] (P'.dual ⟶ P.dual) where
  toFun := rmate P P'
  map_add' f g := by
    simp only [rmate, MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c f := by
    simp only [rmate, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, RingHom.id_apply]

/-- The left bending as a linear map. -/
def lmL : (X ⟶ X') →ₗ[ℂ] (P'.dual ⟶ P.dual) where
  toFun := lmate P P'
  map_add' f g := by
    simp only [lmate, MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c f := by
    simp only [lmate, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, RingHom.id_apply]

theorem rmate_injective : Function.Injective (rmL P P') := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro T hT
  apply eq_zero_of_s P
  rw [← cup_rmate P P' T]
  change P'.s ≫ X' ◁ rmL P P' T = 0
  rw [hT]; simp

theorem lmate_injective : Function.Injective (lmL P P') := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro T hT
  apply eq_zero_of_r P
  rw [← cup_lmate P P' T]
  change P'.r ≫ lmL P P' T ▷ X' = 0
  rw [hT]; simp

variable [fin : ∀ A B : C, FiniteDimensional ℂ (A ⟶ B)]

theorem finrank_mate : Module.finrank ℂ (X ⟶ X') = Module.finrank ℂ (P'.dual ⟶ P.dual) :=
  le_antisymm (LinearMap.finrank_le_finrank_of_injective (rmate_injective P P'))
    (LinearMap.finrank_le_finrank_of_injective (rmate_injective P'.dualPair P.dualPair))

theorem rmate_bijective : Function.Bijective (rmL P P') :=
  ⟨rmate_injective P P', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_mate P P')).1 (rmate_injective P P')⟩

theorem lmate_bijective : Function.Bijective (lmL P P') :=
  ⟨lmate_injective P P', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_mate P P')).1 (lmate_injective P P')⟩

/-! ### The modular argument -/

/-- The left functional as a linear map. -/
def lfunL (P : ConjugatePair d X) : (X ⟶ X) →ₗ[ℂ] (𝟙_ C ⟶ 𝟙_ C) where
  toFun := lfun P
  map_add' f g := by
    simp only [lfun, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c f := by
    simp only [lfun, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, RingHom.id_apply]

theorem key_a (τ : d.toComplexDagger.RowState (𝟙_ C)) (hP' : SphericalAt τ P') (hPd : SphericalAt τ P.dualPair)
    (U V : X ⟶ X') (h : lmate P P' V = rmate P P' U) :
    τ.functional (lfun P (V ≫ d.adjoint U)) = τ.functional (lfun P' (d.adjoint U ≫ U)) := by
  have e1 : lfun P (V ≫ d.adjoint U) =
      P.s ≫ X ◁ (d.adjoint (rmate P P' U) ≫ rmate P P' U) ≫ d.adjoint P.s := by
    rw [lfun, comp_whiskerRight, Category.assoc, ← rmate_adj_cap P P' U, ← whisker_exchange_assoc,
      ← cap_lmate P P' V, h, whiskerLeft_comp, Category.assoc]
  have e2 : τ.functional (P.s ≫ X ◁ (d.adjoint (rmate P P' U) ≫ rmate P P' U) ≫ d.adjoint P.s) =
      τ.functional (P.r ≫ (d.adjoint (rmate P P' U) ≫ rmate P P' U) ▷ X ≫ d.adjoint P.r) :=
    (hPd _).symm
  have e3 : P.r ≫ (d.adjoint (rmate P P' U) ≫ rmate P P' U) ▷ X ≫ d.adjoint P.r =
      rfun P' (d.adjoint U ≫ U) := by
    rw [comp_whiskerRight, Category.assoc, cap_rmate, ← Category.assoc, rmate_adj_cup, rfun,
      whiskerLeft_comp, Category.assoc, Category.assoc]
  rw [e1, e2, e3, hP']

theorem key_b (τ : d.toComplexDagger.RowState (𝟙_ C)) (hP : SphericalAt τ P) (hPd : SphericalAt τ P.dualPair)
    (U V : X ⟶ X') (h : rmate P P' V = lmate P P' U) :
    τ.functional (lfun P (V ≫ d.adjoint U)) = τ.functional (lfun P' (d.adjoint U ≫ U)) := by
  have e1 : rfun P (V ≫ d.adjoint U) =
      P.r ≫ (d.adjoint (lmate P P' U) ≫ lmate P P' U) ▷ X ≫ d.adjoint P.r := by
    rw [rfun, whiskerLeft_comp, Category.assoc, ← lmate_adj_cap P P' U, whisker_exchange_assoc,
      ← cap_rmate P P' V, h, comp_whiskerRight, Category.assoc]
  have e2 : τ.functional (P.r ≫ (d.adjoint (lmate P P' U) ≫ lmate P P' U) ▷ X ≫ d.adjoint P.r) =
      τ.functional (P.s ≫ X ◁ (d.adjoint (lmate P P' U) ≫ lmate P P' U) ≫ d.adjoint P.s) :=
    hPd _
  have e3 : P.s ≫ X ◁ (d.adjoint (lmate P P' U) ≫ lmate P P' U) ≫ d.adjoint P.s =
      lfun P' (d.adjoint U ≫ U) := by
    rw [whiskerLeft_comp, Category.assoc, cap_lmate, ← Category.assoc, lmate_adj_cup, lfun,
      comp_whiskerRight, Category.assoc, Category.assoc]
  rw [hP, e1, e2, e3]

/-- Two sesquilinear forms that agree on the diagonal agree. -/
theorem polarize {H : Type*} [AddCommGroup H] [Module ℂ H] (f g : H → H → ℂ)
    (fl : ∀ a b c, f (a + b) c = f a c + f b c) (fs : ∀ (z : ℂ) a c, f (z • a) c = starRingEnd ℂ z * f a c)
    (fr : ∀ a b c, f a (b + c) = f a b + f a c) (fs' : ∀ (z : ℂ) a c, f a (z • c) = z * f a c)
    (gl : ∀ a b c, g (a + b) c = g a c + g b c) (gs : ∀ (z : ℂ) a c, g (z • a) c = starRingEnd ℂ z * g a c)
    (gr : ∀ a b c, g a (b + c) = g a b + g a c) (gs' : ∀ (z : ℂ) a c, g a (z • c) = z * g a c)
    (h : ∀ x, f x x = g x x) (x y : H) : f x y = g x y := by
  have ef : ∀ z : ℂ, f (x + z • y) (x + z • y) =
      f x x + z * f x y + starRingEnd ℂ z * f y x + starRingEnd ℂ z * z * f y y := by
    intro z; rw [fl, fr, fr, fs, fs, fs', fs']; ring
  have eg : ∀ z : ℂ, g (x + z • y) (x + z • y) =
      g x x + z * g x y + starRingEnd ℂ z * g y x + starRingEnd ℂ z * z * g y y := by
    intro z; rw [gl, gr, gr, gs, gs, gs', gs']; ring
  have h1 := (ef 1).symm.trans ((h _).trans (eg 1))
  have h2 := (ef Complex.I).symm.trans ((h _).trans (eg Complex.I))
  rw [h x, h y] at h1 h2
  simp only [map_one, one_mul, Complex.conj_I] at h1 h2
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (h1 - Complex.I * h2) / 2 + (f x y - g x y - (f y x - g y x)) / 2 * hI

variable (τ : d.toComplexDagger.RowState (𝟙_ C))

/-- The inner product `⟨A, B⟩ = ω(s^* (B A^* 1) s)` on the maps `X ⟶ X'`. -/
def ip (A B : X ⟶ X') : ℂ := τ.functional (lfunL P (B ≫ d.adjoint A))

/-- The form `(A, B) ↦ ω(s'^* (A^* B 1) s')`. -/
def nq (A B : X ⟶ X') : ℂ := τ.functional (lfunL P' (d.adjoint A ≫ B))

theorem lfun_self {Z : C} (W : X ⟶ Z) :
    lfun P (W ≫ d.adjoint W) = (P.s ≫ W ▷ P.dual) ≫ d.adjoint (P.s ≫ W ▷ P.dual) := by
  simp only [lfun, comp_whiskerRight, d.adjoint_comp, d.adjoint_whiskerRight, Category.assoc]

/-- A vector whose state norm has nonpositive real part is zero. -/
theorem state_zero {Y : C} (w : 𝟙_ C ⟶ Y) (h : (τ.functional (w ≫ d.adjoint w)).re ≤ 0) : w = 0 := by
  apply τ.faithful _ w
  have hs : d.adjoint (w ≫ d.adjoint w) = w ≫ d.adjoint w := by
    rw [d.adjoint_comp, d.adjoint_adjoint]
  have hh := τ.hermitian (w ≫ d.adjoint w)
  rw [hs] at hh
  have him : (τ.functional (w ≫ d.adjoint w)).im = 0 := by
    have := congrArg Complex.im hh
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hre := τ.positive _ w
  apply Complex.ext
  · simp only [Complex.zero_re]; linarith
  · simpa using him

/-- **Balanced pairs bend every map the same way to the right and to the left** (Section 43, fact (iii) of the
step *Balanced cups*). -/
theorem rmate_eq_lmate_at (τ : d.toComplexDagger.RowState (𝟙_ C)) (hP : SphericalAt τ P)
    (hPd : SphericalAt τ P.dualPair) (hP' : SphericalAt τ P') (T : X ⟶ X') :
    rmate P P' T = lmate P P' T := by
  let eL := LinearEquiv.ofBijective (lmL P P') (lmate_bijective P P')
  let eR := LinearEquiv.ofBijective (rmL P P') (rmate_bijective P P')
  let θ : (X ⟶ X') →ₗ[ℂ] (X ⟶ X') := eL.symm.toLinearMap ∘ₗ rmL P P'
  let θ' : (X ⟶ X') →ₗ[ℂ] (X ⟶ X') := eR.symm.toLinearMap ∘ₗ lmL P P'
  have hθ : ∀ U, lmate P P' (θ U) = rmate P P' U := fun U => eL.apply_symm_apply (rmL P P' U)
  have hθ' : ∀ U, rmate P P' (θ' U) = lmate P P' U := fun U => eR.apply_symm_apply (lmL P P' U)
  have ipl : ∀ a b c : X ⟶ X', ip P τ (a + b) c = ip P τ a c + ip P τ b c := by
    intro a b c; simp only [ip, map_add, Preadditive.comp_add]
  have ips : ∀ (z : ℂ) (a c : X ⟶ X'), ip P τ (z • a) c = starRingEnd ℂ z * ip P τ a c := by
    intro z a c; simp only [ip, map_smulₛₗ, Linear.comp_smul, smul_eq_mul, RingHom.id_apply]
  have nql : ∀ a b c : X ⟶ X', nq P' τ (a + b) c = nq P' τ a c + nq P' τ b c := by
    intro a b c; simp only [nq, map_add, Preadditive.add_comp]
  have nqs : ∀ (z : ℂ) (a c : X ⟶ X'), nq P' τ (z • a) c = starRingEnd ℂ z * nq P' τ a c := by
    intro z a c; simp only [nq, map_smulₛₗ, Linear.smul_comp, smul_eq_mul, RingHom.id_apply]
  have nqr : ∀ a b c : X ⟶ X', nq P' τ a (b + c) = nq P' τ a b + nq P' τ a c := by
    intro a b c; simp only [nq, map_add, Preadditive.comp_add]
  have nqs' : ∀ (z : ℂ) (a c : X ⟶ X'), nq P' τ a (z • c) = z * nq P' τ a c := by
    intro z a c; simp only [nq, Linear.comp_smul, map_smul, smul_eq_mul]
  have pol : ∀ φ : (X ⟶ X') →ₗ[ℂ] (X ⟶ X'), (∀ U, ip P τ U (φ U) = nq P' τ U U) →
      ∀ U V, ip P τ U (φ V) = nq P' τ U V := by
    intro φ hφ U V
    refine polarize (fun a b => ip P τ a (φ b)) (nq P' τ) (fun a b c => ipl a b _)
      (fun z a c => ips z a _) ?_ ?_ nql nqs nqr nqs' hφ U V
    · intro a b c; simp only [ip, map_add, Preadditive.add_comp]
    · intro z a c; simp only [ip, map_smul, Linear.smul_comp, smul_eq_mul]
  have nondeg : ∀ Z : X ⟶ X', (ip P τ Z Z).re ≤ 0 → Z = 0 := by
    intro Z hZ
    apply eq_zero_of_s P
    apply state_zero τ
    change (τ.functional (lfun P (Z ≫ d.adjoint Z))).re ≤ 0 at hZ
    rwa [lfun_self] at hZ
  have hA := pol θ fun U => key_a P P' τ hP' hPd U (θ U) (hθ U)
  have hB := pol θ' fun U => key_b P P' τ hP hPd U (θ' U) (hθ' U)
  have heq : ∀ V, θ V = θ' V := by
    intro V
    have hz := nondeg (θ V - θ' V) (by
      have : ip P τ (θ V - θ' V) (θ V - θ' V) = 0 := by
        have hsub : ip P τ (θ V - θ' V) (θ V - θ' V) =
            ip P τ (θ V - θ' V) (θ V) - ip P τ (θ V - θ' V) (θ' V) := by
          simp only [ip, Preadditive.sub_comp, map_sub]
        rw [hsub, hA, hB, sub_self]
      rw [this, Complex.zero_re])
    exact sub_eq_zero.mp hz
  have hinv : ∀ U, θ (θ U) = U := by
    intro U
    rw [heq (θ U)]
    apply rmate_injective P P'
    change rmate P P' (θ' (θ U)) = rmate P P' U
    rw [hθ', hθ]
  have hfix : θ T = T := by
    set W := T - θ T with hW
    have hθW : θ W = -W := by rw [hW, map_sub, hinv, neg_sub]
    have h1 := hA W W
    rw [hθW] at h1
    have hneg : ip P τ W (-W) = -ip P τ W W := by simp only [ip, Preadditive.neg_comp, map_neg]
    rw [hneg] at h1
    have hq : 0 ≤ (nq P' τ W W).re := by
      change 0 ≤ (τ.functional (lfun P' (d.adjoint W ≫ W))).re
      have := lfun_self P' (d.adjoint W)
      rw [d.adjoint_adjoint] at this
      rw [this]; exact τ.positive _ _
    have hW0 : W = 0 := nondeg W (by
      have := congrArg Complex.re h1
      rw [Complex.neg_re] at this
      linarith)
    rw [hW] at hW0
    exact (sub_eq_zero.mp hW0).symm
  rw [← hθ T, hfix]

/-- **Spherical pairs bend every map the same way to the right and to the left.** -/
theorem rmate_eq_lmate (τ : d.toComplexDagger.RowState (𝟙_ C)) (hP : Spherical P) (hPd : Spherical P.dualPair)
    (hP' : Spherical P') (T : X ⟶ X') : rmate P P' T = lmate P P' T :=
  rmate_eq_lmate_at P P' τ (hP.sphericalAt τ) (hPd.sphericalAt τ) (hP'.sphericalAt τ) T

/-! ### Closure of the spherical pairs -/

/-- **The dual pair of a spherical pair is spherical.** -/
theorem spherical_dual {P : ConjugatePair d X} (hP : Spherical P) : Spherical P.dualPair := by
  intro S
  obtain ⟨W, rfl⟩ := (rmate_bijective P P).2 S
  change P.r ≫ rmate P P W ▷ X ≫ d.adjoint P.r = P.s ≫ X ◁ rmate P P W ≫ d.adjoint P.s
  rw [cap_rmate, ← Category.assoc P.s, cup_rmate, Category.assoc]
  exact (hP W).symm

/-- **The pair of the unit is spherical.** -/
theorem spherical_unit : Spherical (ConjugatePair.ofExactPairing (d := d) (X := 𝟙_ C) (𝟙_ C)) := by
  intro W
  change (ρ_ _).inv ≫ W ▷ 𝟙_ C ≫ d.adjoint (ρ_ _).inv =
    d.adjoint (ρ_ (𝟙_ C)).hom ≫ 𝟙_ C ◁ W ≫ d.adjoint (d.adjoint (ρ_ (𝟙_ C)).hom)
  rw [d.adjoint_adjoint, MonoidalDagger.adjoint_rightUnitor_inv, d.adjoint_rightUnitor]
  simp [unitors_equal, unitors_inv_equal]

/-- The right partial closure over `Y` of an endomorphism of `X ⊗ Y`, by the cup `s` of `Y`. -/
def eright {Y : C} (Q : ConjugatePair d Y) (W : X ⊗ Y ⟶ X ⊗ Y) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ Q.s ≫ (α_ _ _ _).inv ≫ W ▷ Q.dual ≫ (α_ _ _ _).hom ≫ X ◁ d.adjoint Q.s ≫ (ρ_ X).hom

/-- The left partial closure over `X` of an endomorphism of `X ⊗ Y`, by the cup `r` of `X`. -/
def eleft {Y : C} (P : ConjugatePair d X) (W : X ⊗ Y ⟶ X ⊗ Y) : Y ⟶ Y :=
  (λ_ Y).inv ≫ P.r ▷ Y ≫ (α_ _ _ _).hom ≫ P.dual ◁ W ≫ (α_ _ _ _).inv ≫ d.adjoint P.r ▷ Y ≫ (λ_ Y).hom

/-- The closure of an endomorphism of `X ⊗ Y` by `r` of `X` on the left and `s` of `Y` on the right. -/
def bothfun {Y : C} (P : ConjugatePair d X) (Q : ConjugatePair d Y) (W : X ⊗ Y ⟶ X ⊗ Y) : 𝟙_ C ⟶ 𝟙_ C :=
  (λ_ (𝟙_ C)).inv ≫ (P.r ⊗ₘ Q.s) ⊗≫ P.dual ◁ W ▷ Q.dual ⊗≫ (d.adjoint P.r ⊗ₘ d.adjoint Q.s) ≫
    (λ_ (𝟙_ C)).hom

theorem lfun_tensor {Y : C} (P : ConjugatePair d X) (Q : ConjugatePair d Y) (W : X ⊗ Y ⟶ X ⊗ Y) :
    lfun (P.tensorPair Q) W = lfun P (eright Q W) := by
  change nest P.s Q.s ≫ W ▷ (Q.dual ⊗ P.dual) ≫ d.adjoint (nest P.s Q.s) = lfun P (eright Q W)
  rw [adjoint_nest]
  simp only [lfun, eright]
  simp only [nest]
  monoidal

theorem rfun_tensor {Y : C} (P : ConjugatePair d X) (Q : ConjugatePair d Y) (W : X ⊗ Y ⟶ X ⊗ Y) :
    rfun (P.tensorPair Q) W = rfun Q (eleft P W) := by
  change nest Q.r P.r ≫ (Q.dual ⊗ P.dual) ◁ W ≫ d.adjoint (nest Q.r P.r) = rfun Q (eleft P W)
  rw [adjoint_nest]
  simp only [rfun, eleft]
  simp only [nest]
  monoidal

theorem rfun_eright {Y : C} (P : ConjugatePair d X) (Q : ConjugatePair d Y) (W : X ⊗ Y ⟶ X ⊗ Y) :
    rfun P (eright Q W) = bothfun P Q W := by
  rw [bothfun, tensorHom_def P.r Q.s, tensorHom_def' (d.adjoint P.r) (d.adjoint Q.s)]
  simp only [rfun, eright]
  monoidal

theorem lfun_eleft {Y : C} (P : ConjugatePair d X) (Q : ConjugatePair d Y) (W : X ⊗ Y ⟶ X ⊗ Y) :
    lfun Q (eleft P W) = bothfun P Q W := by
  rw [bothfun, tensorHom_def' P.r Q.s, tensorHom_def (d.adjoint P.r) (d.adjoint Q.s)]
  simp only [lfun, eleft]
  monoidal

/-- **The nested pair of two spherical pairs is spherical.** -/
theorem spherical_tensor {Y : C} {P : ConjugatePair d X} {Q : ConjugatePair d Y} (hP : Spherical P)
    (hQ : Spherical Q) : Spherical (P.tensorPair Q) := by
  intro W
  rw [lfun_tensor, hP, rfun_eright, ← lfun_eleft, hQ, rfun_tensor]

variable (τ : d.toComplexDagger.RowState (𝟙_ C))

/-- **The dual pair of a balanced pair is balanced** (Section 43, fact (iii)). -/
theorem sphericalAt_dual {P : ConjugatePair d X} (hP : SphericalAt τ P) : SphericalAt τ P.dualPair := by
  intro S
  obtain ⟨W, rfl⟩ := (rmate_bijective P P).2 S
  change τ.functional (P.r ≫ rmate P P W ▷ X ≫ d.adjoint P.r) =
    τ.functional (P.s ≫ X ◁ rmate P P W ≫ d.adjoint P.s)
  rw [cap_rmate, ← Category.assoc P.s, cup_rmate, Category.assoc]
  exact (hP W).symm

/-- The pair of the unit is balanced. -/
theorem sphericalAt_unit : SphericalAt τ (ConjugatePair.ofExactPairing (d := d) (X := 𝟙_ C) (𝟙_ C)) :=
  spherical_unit.sphericalAt τ

/-- **The nested pair of two balanced pairs is balanced** (Section 43, fact (ii)). -/
theorem sphericalAt_tensor {Y : C} {P : ConjugatePair d X} {Q : ConjugatePair d Y} (hP : SphericalAt τ P)
    (hQ : SphericalAt τ Q) : SphericalAt τ (P.tensorPair Q) := by
  intro W
  rw [lfun_tensor, hP, rfun_eright, ← lfun_eleft, hQ, rfun_tensor]

end Sph

variable [∀ A B : C, FiniteDimensional ℂ (A ⟶ B)]

variable (d) in
/-- **The spherical pairs are a choice of standard pairs**, in a category with finite-dimensional spaces of maps
and a faithful positive functional on the scalars, as soon as every object has a spherical pair. -/
def sphericalPairs (τ : d.toComplexDagger.RowState (𝟙_ C))
    (hex : ∀ X : C, ∃ P : ConjugatePair d X, Sph.Spherical P) : StandardPairs d where
  Std := Sph.Spherical
  exists_std := hex
  unit := Sph.spherical_unit
  tensor := Sph.spherical_tensor
  dual := Sph.spherical_dual
  balanced := fun {_ _ P P'} hP hP' T => Sph.rmate_eq_lmate P P' τ hP (Sph.spherical_dual hP) hP' T

variable (d) in
/-- **The balanced pairs are a choice of standard pairs** (Section 43, step *Balanced cups*), in a category with
finite-dimensional spaces of maps and a faithful positive functional `τ` on the scalars, as soon as every object
has a pair balanced for `τ`: they contain the pair of the unit, are closed under nested pairs and duals, and bend
every map the same way to the right and to the left. -/
def balancedPairs (τ : d.toComplexDagger.RowState (𝟙_ C))
    (hex : ∀ X : C, ∃ P : ConjugatePair d X, Sph.SphericalAt τ P) : StandardPairs d where
  Std := Sph.SphericalAt τ
  exists_std := hex
  unit := Sph.sphericalAt_unit τ
  tensor := Sph.sphericalAt_tensor τ
  dual := Sph.sphericalAt_dual τ
  balanced := fun {_ _ P P'} hP hP' T => Sph.rmate_eq_lmate_at P P' τ hP (Sph.sphericalAt_dual τ hP) hP' T

end Generic

end SymPlGH.Paper.OddMoment
