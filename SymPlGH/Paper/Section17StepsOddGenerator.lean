module

public import SymPlGH.Evaluation.Symmetric.FermionHalfBraiding
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Lemma 17.17: the space of the odd generator, and its passage

A monoidal dagger category with simple labels `S_b = P (b, 0)` over the face labels `b ∈ J₀` (the pairs), a fermion
`f` (the odd generator) with its square `ε = q₀ : f ⊗ f ≅ 1`, moves `S_ℓ ⊗ f ≅ S_{flip ℓ}` of the labels
(`FermionMove`) and a half-braiding `β` of `f` (its passage through every wire) equal to `-1` at `f`, for which `ε` is
central (`FermionBraiding`).

The coordinate space of a wire `Y` between face labels `a`, `b` (Section 17, "Face labels") is the even part
`S_a → Y ⊗ S_b` (`Coord0`) together with the odd part `S_a → (Y ⊗ f) ⊗ S_b` (`Coord1`); the coordinates of
two wires side by side are read by the map of (C2) (`J00`, `J01`, `J10`, `J11`): `t ⊗ t'` is `(1 ⊗ t') t`, followed
by the passage of the wire `f^s` of `t` through the second wire and, when both are odd, by `q₀` on the two wires `f`.
The passage of `f` through `Y` acts on the coordinates of `f ⊗ Y` by `β_Y ⊗ 1` (`passF0`, `passF1`).

* `coord0_odd_eq_zero`: **the even part of the space of `f` is zero**;
* `coord1_odd_eq_zero`, `coord1_odd_span`, `oddVec_unit`: **between two different face labels the space of `f` is
  zero; between `b` and `b` it is odd, of dimension one, spanned by the unit vector `o_b = i (q₀^* ⊗ 1)`**;
* `odd_passage_even`, `odd_passage_odd`: **(17.odd-passage)**: for `x` of parity `s` between `b` and `c`, the
  passage of `f` through `Y` sends `o_b ⊗ x` to `(-1)^s x ⊗ o_c`.

Here `q₀^* = ε⁻¹`, since `ε` is unitary at the labels (`ε_unitary_whisker`, from the moves).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Steps

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric SymPlGH.CompactOpening
open SymPlGH.Evaluation.Ordinary (flipLabel)

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]
variable {d : MonoidalDagger Q} {J₀ : Type} {Pl : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q}

/-- The simple wire of a face label. -/
abbrev Sl (Pl : PointedLabels d (J₀ × Bool)) (b : J₀) : Q := Pl.obj (b, false)

theorem whiskerLeft_neg' (X : Q) {Y Z : Q} (g : Y ⟶ Z) : X ◁ (-g) = -(X ◁ g) := by
  rw [← neg_one_smul ℂ g, MonoidalLinear.whiskerLeft_smul, neg_one_smul]

theorem neg_whiskerRight' {Y Z : Q} (g : Y ⟶ Z) (X : Q) : (-g) ▷ X = -(g ▷ X) := by
  rw [← neg_one_smul ℂ g, MonoidalLinear.smul_whiskerRight, neg_one_smul]

/-- `q₀ ⊗ 1 = 1 ⊗ q₀` on `f ⊗ f ⊗ f` (17.q0): the square of the fermion is central and its passage through itself
is `-1`. -/
theorem q0_contracts (Bf : FermionBraiding d f ε) :
    (α_ f f f).hom ≫ (f ◁ ε.hom) ≫ (ρ_ f).hom = (ε.hom ▷ f) ≫ (λ_ f).hom := by
  have h := Bf.centre f
  rw [Bf.self] at h
  simp only [whiskerLeft_neg', neg_whiskerRight', Preadditive.neg_comp,
    Preadditive.comp_neg, neg_neg, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id_assoc] at h
  rw [h, Iso.hom_inv_id_assoc]

/-! ### The square of the fermion is unitary -/

theorem label_whisker_eps (Mv : FermionMove Pl f ε) (ℓ : J₀ × Bool) :
    Pl.obj ℓ ◁ (d.adjoint ε.hom ≫ ε.hom) = 𝟙 _ := by
  obtain ⟨c, b⟩ := ℓ
  have key : ∀ {L L' : Q} (w₁ : L ⊗ f ≅ L') (w₂ : L' ⊗ f ≅ L), d.adjoint w₁.hom = w₁.inv →
      d.adjoint w₂.hom = w₂.inv →
      (w₁.hom ▷ f) ≫ w₂.hom = (α_ L f f).hom ≫ (L ◁ ε.hom) ≫ (ρ_ L).hom →
      L ◁ (d.adjoint ε.hom ≫ ε.hom) = 𝟙 _ := by
    intro L L' w₁ w₂ h₁ h₂ hsq
    have hU : d.adjoint ((w₁.hom ▷ f) ≫ w₂.hom) ≫ ((w₁.hom ▷ f) ≫ w₂.hom) = 𝟙 _ := by
      rw [d.adjoint_comp, d.adjoint_whiskerRight, h₁, h₂]
      rw [Category.assoc, ← Category.assoc (w₁.inv ▷ f), ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id,
        MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
    rw [hsq, d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_associator,
      d.adjoint_rightUnitor] at hU
    simp only [Category.assoc, Iso.inv_hom_id_assoc] at hU
    rw [MonoidalCategory.whiskerLeft_comp]
    have := congrArg (fun g => (ρ_ L).hom ≫ g ≫ (ρ_ L).inv) hU
    simpa using this
  cases b
  · exact key (Mv.w (c, false)) (Mv.w (c, true)) (Mv.unitary _) (Mv.unitary _) (Mv.square_false c)
  · exact key (Mv.w (c, true)) (Mv.w (c, false)) (Mv.unitary _) (Mv.unitary _) (Mv.square_true c)

theorem unit_scalar_eq_one (g : 𝟙_ Q ⟶ 𝟙_ Q) (hg : ∀ ℓ : J₀ × Bool, Pl.obj ℓ ◁ g = 𝟙 _) : g = 𝟙 _ := by
  have key : ∀ (L : Q) (v : L ⟶ 𝟙_ Q), L ◁ g = 𝟙 _ → v ≫ g = v := by
    intro L v hL
    have e : (L ◁ g) ≫ (v ▷ 𝟙_ Q) = (v ▷ 𝟙_ Q) ≫ (𝟙_ Q ◁ g) := MonoidalCategory.whisker_exchange v g
    rw [hL, Category.id_comp] at e
    have e2 : (v ▷ 𝟙_ Q) ≫ (λ_ (𝟙_ Q)).hom = (v ▷ 𝟙_ Q) ≫ (λ_ (𝟙_ Q)).hom ≫ g := by
      conv_lhs => rw [e]
      rw [Category.assoc, MonoidalCategory.leftUnitor_naturality]
    rw [unitors_equal, MonoidalCategory.rightUnitor_naturality_assoc, MonoidalCategory.rightUnitor_naturality]
      at e2
    exact ((cancel_epi (ρ_ L).hom).mp e2).symm
  obtain ⟨k, l, w, -, hsum⟩ := Pl.resolve (𝟙_ Q)
  calc g = (∑ i, d.adjoint (w i) ≫ w i) ≫ g := by rw [hsum, Category.id_comp]
    _ = ∑ i, d.adjoint (w i) ≫ w i := by
        rw [Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, key _ _ (hg (l i))]
    _ = 𝟙 _ := hsum

/-- **The square of the fermion is unitary**: `q₀ q₀^* = 1`, from the moves of the labels. -/
theorem eps_unitary (Mv : FermionMove Pl f ε) : d.adjoint ε.hom ≫ ε.hom = 𝟙 _ :=
  unit_scalar_eq_one (Pl := Pl) _ (label_whisker_eps Mv)

theorem eps_adjoint (Mv : FermionMove Pl f ε) : d.adjoint ε.hom = ε.inv := by
  rw [← Category.comp_id (d.adjoint ε.hom), ← ε.hom_inv_id, ← Category.assoc, eps_unitary Mv, Category.id_comp]

/-! ### The space of the odd generator -/

variable (Pl f)

/-- The even part of the coordinate space of a wire `Y` between face labels `a` and `b`: `S_a → Y ⊗ S_b`. -/
abbrev Coord0 (Y : Q) (a b : J₀) : Type v := Sl Pl a ⟶ Y ⊗ Sl Pl b

/-- The odd part of the coordinate space of `Y` between `a` and `b`: `S_a → (Y ⊗ f) ⊗ S_b`, the coordinates of
`Y ⊗ f`. -/
abbrev Coord1 (Y : Q) (a b : J₀) : Type v := Sl Pl a ⟶ (Y ⊗ f) ⊗ Sl Pl b

variable {Pl f}

variable (Pl ε) in
/-- **The vector `o_b = i (q₀^* ⊗ 1)`** of the odd part of the space of `f` between `b` and `b`. -/
def oddVec (b : J₀) : Coord1 Pl f f b b :=
  Complex.I • ((λ_ (Sl Pl b)).inv ≫ (d.adjoint ε.hom ▷ Sl Pl b))

/-- **The even part of the space of `f` is zero.** -/
theorem coord0_odd_eq_zero (Mv : FermionMove Pl f ε) (Bf : FermionBraiding d f ε) (a b : J₀)
    (u : Coord0 Pl f a b) : u = 0 := by
  have hv : u ≫ (Bf.β (Sl Pl b)).hom ≫ (Mv.w (b, false)).hom = 0 :=
    Pl.off (a := (a, false)) (b := (b, true)) (by simp) _
  have : u = (u ≫ (Bf.β (Sl Pl b)).hom ≫ (Mv.w (b, false)).hom) ≫ (Mv.w (b, false)).inv ≫
      (Bf.β (Sl Pl b)).inv := by simp
  rw [this, hv, Limits.zero_comp]

include ε in
/-- **Between two different face labels the space of `f` is zero.** -/
theorem coord1_odd_eq_zero {a b : J₀} (hab : a ≠ b) (u : Coord1 Pl f f a b) : u = 0 := by
  have hv : u ≫ (ε.hom ▷ Sl Pl b) ≫ (λ_ _).hom = 0 :=
    Pl.off (a := (a, false)) (b := (b, false)) (by simp [hab]) _
  have : u = (u ≫ (ε.hom ▷ Sl Pl b) ≫ (λ_ _).hom) ≫ (λ_ _).inv ≫ (ε.inv ▷ Sl Pl b) := by
    simp [← MonoidalCategory.comp_whiskerRight]
  rw [this, hv, Limits.zero_comp]

/-- **Between `b` and `b` the space of `f` is spanned by `o_b`.** -/
theorem coord1_odd_span (Mv : FermionMove Pl f ε) (b : J₀) (u : Coord1 Pl f f b b) :
    ∃ c : ℂ, u = c • oddVec Pl ε b := by
  obtain ⟨c, hc⟩ := Pl.scalar (b, false) (u ≫ (ε.hom ▷ Sl Pl b) ≫ (λ_ _).hom)
  refine ⟨c * (-Complex.I), ?_⟩
  have : u = (u ≫ (ε.hom ▷ Sl Pl b) ≫ (λ_ _).hom) ≫ (λ_ _).inv ≫ (ε.inv ▷ Sl Pl b) := by
    simp [← MonoidalCategory.comp_whiskerRight]
  rw [this, hc, oddVec, eps_adjoint Mv, smul_smul, mul_assoc, show -Complex.I * Complex.I = 1 by
    rw [neg_mul, Complex.I_mul_I, neg_neg], mul_one, Linear.smul_comp, Category.id_comp]

/-- **`o_b` is a unit vector**: `o_b^* o_b = 1`. -/
theorem oddVec_unit (Mv : FermionMove Pl f ε) (b : J₀) : oddVec Pl ε b ≫ d.adjoint (oddVec Pl ε b) = 𝟙 _ := by
  rw [oddVec, LinearMap.map_smulₛₗ, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_adjoint]
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul]
  have hI : Complex.I * (starRingEnd ℂ) Complex.I = 1 := by
    rw [Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg]
  rw [hI, one_smul]
  simp only [Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, eps_unitary Mv]
  have : d.adjoint (λ_ (Sl Pl b)).inv = (λ_ (Sl Pl b)).hom := by
    rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
  simp [this]

/-! ### The coordinates of two wires side by side, and the passage of `f` -/

variable (Bf : FermionBraiding d f ε)

/-- (C2) for an even `t` and an odd `t'`: `(1 ⊗ t') t`. -/
def J01 {X Y : Q} {a b c : J₀} (t : Coord0 Pl X a b) (t' : Coord1 Pl f Y b c) : Coord1 Pl f (X ⊗ Y) a c :=
  t ≫ (X ◁ t') ≫ (α_ X (Y ⊗ f) (Sl Pl c)).inv ≫ ((α_ X Y f).inv ▷ Sl Pl c)

/-- (C2) for an odd `t` and an even `t'`: `(1 ⊗ t') t` followed by the passage of the wire `f` of `t` through `Y`. -/
def J10 {X Y : Q} {a b c : J₀} (t : Coord1 Pl f X a b) (t' : Coord0 Pl Y b c) : Coord1 Pl f (X ⊗ Y) a c :=
  t ≫ ((X ⊗ f) ◁ t') ≫ (α_ (X ⊗ f) Y (Sl Pl c)).inv ≫
    (((α_ X f Y).hom ≫ (X ◁ (Bf.β Y).hom) ≫ (α_ X Y f).inv) ▷ Sl Pl c)

/-- (C2) for two odd vectors: `(1 ⊗ t') t`, the passage of the wire `f` of `t` through `Y`, and `q₀` on the two
wires `f`. -/
def J11 {X Y : Q} {a b c : J₀} (t : Coord1 Pl f X a b) (t' : Coord1 Pl f Y b c) : Coord0 Pl (X ⊗ Y) a c :=
  t ≫ ((X ⊗ f) ◁ t') ≫ (α_ (X ⊗ f) (Y ⊗ f) (Sl Pl c)).inv ≫
    (((α_ X f (Y ⊗ f)).hom ≫ (X ◁ (α_ f Y f).inv) ≫ (X ◁ ((Bf.β Y).hom ▷ f)) ≫ (X ◁ (α_ Y f f).hom) ≫
      (X ◁ (Y ◁ ε.hom)) ≫ (X ◁ (ρ_ Y).hom)) ▷ Sl Pl c)

/-- The passage of `f` through `Y` on the even coordinates of `f ⊗ Y`. -/
def passF0 {Y : Q} {b c : J₀} (u : Coord0 Pl (f ⊗ Y) b c) : Coord0 Pl (Y ⊗ f) b c :=
  u ≫ ((Bf.β Y).hom ▷ Sl Pl c)

/-- The passage of `f` through `Y` on the odd coordinates of `f ⊗ Y`. -/
def passF1 {Y : Q} {b c : J₀} (u : Coord1 Pl f (f ⊗ Y) b c) : Coord1 Pl f (Y ⊗ f) b c :=
  u ≫ (((Bf.β Y).hom ▷ f) ▷ Sl Pl c)

/-- **`q₀^*` passes every wire** (the square of the fermion is central). -/
theorem qstar_central (Y : Q) :
    (λ_ Y).inv ≫ (d.adjoint ε.hom ▷ Y) ≫ (α_ f f Y).hom ≫ (f ◁ (Bf.β Y).hom) ≫ (α_ f Y f).inv ≫
      ((Bf.β Y).hom ▷ f) = (ρ_ Y).inv ≫ (Y ◁ d.adjoint ε.hom) ≫ (α_ Y f f).inv := by
  have h := congrArg d.adjoint (Bf.centre Y)
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    d.adjoint_leftUnitor, d.adjoint_rightUnitor, Bf.unitary] at h
  have hai : ∀ (A B C : Q), d.adjoint (α_ A B C).inv = (α_ A B C).hom := fun A B C => by
    rw [← d.adjoint_associator, d.adjoint_adjoint]
  simp only [hai, Category.assoc] at h
  rw [← reassoc_of% h]
  simp

/-- **(17.odd-passage), even `x`**: for `x` even between `b` and `c`, the passage of `f` through `Y` sends `o_b ⊗ x`
to `x ⊗ o_c`. -/
theorem odd_passage_even {Y : Q} {b c : J₀} (x : Coord0 Pl Y b c) :
    passF1 Bf (J10 Bf (oddVec Pl ε b) x) = J01 x (oddVec Pl ε c) := by
  unfold passF1 J10 J01 oddVec
  simp only [Linear.smul_comp, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Category.assoc]
  congr 1
  rw [← MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.leftUnitor_inv_naturality_assoc]
  congr 1
  have hc := qstar_central Bf Y
  calc (λ_ (Y ⊗ Sl Pl c)).inv ≫ (d.adjoint ε.hom ▷ (Y ⊗ Sl Pl c)) ≫ (α_ (f ⊗ f) Y (Sl Pl c)).inv ≫
        (((α_ f f Y).hom ≫ (f ◁ (Bf.β Y).hom) ≫ (α_ f Y f).inv) ▷ Sl Pl c) ≫
          (((Bf.β Y).hom ▷ f) ▷ Sl Pl c)
      = ((λ_ Y).inv ≫ (d.adjoint ε.hom ▷ Y) ≫ (α_ f f Y).hom ≫ (f ◁ (Bf.β Y).hom) ≫ (α_ f Y f).inv ≫
          ((Bf.β Y).hom ▷ f)) ▷ Sl Pl c := by monoidal
    _ = ((ρ_ Y).inv ≫ (Y ◁ d.adjoint ε.hom) ≫ (α_ Y f f).inv) ▷ Sl Pl c := by rw [hc]
    _ = _ := by monoidal

/-- The passage of `f` through `Y ⊗ f ⊗ f` is its passage through `Y`: the two passages through `f` are `-1`. -/
theorem beta_Yff (Y : Q) :
    (Bf.β ((Y ⊗ f) ⊗ f)).hom = (α_ f (Y ⊗ f) f).inv ≫ ((α_ f Y f).inv ≫ ((Bf.β Y).hom ▷ f) ≫ (α_ Y f f).hom ≫
      (α_ Y f f).inv) ▷ f ≫ (α_ (Y ⊗ f) f f).hom ≫ (α_ (Y ⊗ f) f f).inv := by
  rw [Bf.monoidal, Bf.monoidal, Bf.self]
  simp only [whiskerLeft_neg', neg_whiskerRight', Preadditive.neg_comp, Preadditive.comp_neg, neg_neg,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, MonoidalCategory.comp_whiskerRight, Category.assoc,
    MonoidalCategory.id_whiskerRight]

/-- **(17.odd-passage), odd `x`**: for `x` odd between `b` and `c`, the passage of `f` through `Y` sends `o_b ⊗ x`
to `-(x ⊗ o_c)`. In the coordinates of Lemma 17.17, `o_b ⊗ x = i x` after the passage (the wire `f` of `x` meets
`q₀^*` passed through `Y`), while `x ⊗ o_c = -i x`, the wire `f` of `x` passing the first wire `f` of `q₀^*` with the
sign `-1` (the proof of Lemma 17.17, "The space of `f`"). -/
theorem odd_passage_odd (Mv : FermionMove Pl f ε) {Y : Q} {b c : J₀} (x : Coord1 Pl f Y b c) :
    passF0 Bf (J11 Bf (oddVec Pl ε b) x) = -(J11 Bf x (oddVec Pl ε c)) := by
  have hq := eps_unitary Mv
  -- the left side is `i x`
  have hL : passF0 Bf (J11 Bf (oddVec Pl ε b) x) = Complex.I • x := by
    unfold passF0 J11 oddVec
    simp only [Linear.smul_comp, Category.assoc]
    congr 1
    rw [← MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.leftUnitor_inv_naturality_assoc]
    conv_rhs => rw [← Category.comp_id x]
    congr 1
    have hC := Bf.naturality ((α_ Y f f).hom ≫ (Y ◁ ε.hom) ≫ (ρ_ Y).hom)
    have hc := qstar_central Bf Y
    calc (λ_ ((Y ⊗ f) ⊗ Sl Pl c)).inv ≫ (d.adjoint ε.hom ▷ ((Y ⊗ f) ⊗ Sl Pl c)) ≫
          (α_ (f ⊗ f) (Y ⊗ f) (Sl Pl c)).inv ≫
          (((α_ f f (Y ⊗ f)).hom ≫ (f ◁ (α_ f Y f).inv) ≫ (f ◁ ((Bf.β Y).hom ▷ f)) ≫ (f ◁ (α_ Y f f).hom) ≫
            (f ◁ (Y ◁ ε.hom)) ≫ (f ◁ (ρ_ Y).hom)) ▷ Sl Pl c) ≫ ((Bf.β Y).hom ▷ Sl Pl c)
        = ((λ_ (Y ⊗ f)).inv ≫ (d.adjoint ε.hom ▷ (Y ⊗ f)) ≫ (α_ f f (Y ⊗ f)).hom ≫ (f ◁ (α_ f Y f).inv) ≫
            (f ◁ ((Bf.β Y).hom ▷ f)) ≫ ((f ◁ ((α_ Y f f).hom ≫ (Y ◁ ε.hom) ≫ (ρ_ Y).hom)) ≫ (Bf.β Y).hom)) ▷
              Sl Pl c := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          monoidal
      _ = ((λ_ (Y ⊗ f)).inv ≫ (d.adjoint ε.hom ▷ (Y ⊗ f)) ≫ (α_ f f (Y ⊗ f)).hom ≫ (f ◁ (α_ f Y f).inv) ≫
            (f ◁ ((Bf.β Y).hom ▷ f)) ≫ (Bf.β ((Y ⊗ f) ⊗ f)).hom ≫
              (((α_ Y f f).hom ≫ (Y ◁ ε.hom) ≫ (ρ_ Y).hom) ▷ f)) ▷ Sl Pl c := by rw [hC]
      _ = (((λ_ Y).inv ≫ (d.adjoint ε.hom ▷ Y) ≫ (α_ f f Y).hom ≫ (f ◁ (Bf.β Y).hom) ≫ (α_ f Y f).inv ≫
            ((Bf.β Y).hom ▷ f)) ▷ f ≫ (α_ Y f f).hom ▷ f ≫ (Y ◁ ε.hom) ▷ f ≫ (ρ_ Y).hom ▷ f) ▷ Sl Pl c := by
          rw [beta_Yff]
          monoidal
      _ = ((((ρ_ Y).inv ≫ (Y ◁ (d.adjoint ε.hom ≫ ε.hom)) ≫ (ρ_ Y).hom) ▷ f) ▷ Sl Pl c) := by
          rw [hc]
          monoidal
      _ = 𝟙 _ := by rw [hq]; simp
  -- the right side is `-i x`
  have hR : J11 Bf x (oddVec Pl ε c) = -(Complex.I • x) := by
    unfold J11 oddVec
    rw [Bf.self]
    simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, neg_whiskerRight',
      whiskerLeft_neg', Preadditive.neg_comp, Preadditive.comp_neg, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc, smul_neg]
    congr 2
    conv_rhs => rw [← Category.comp_id x]
    congr 1
    calc (Y ⊗ f) ◁ ((λ_ (Sl Pl c)).inv ≫ (d.adjoint ε.hom ▷ Sl Pl c)) ≫ (α_ (Y ⊗ f) (f ⊗ f) (Sl Pl c)).inv ≫
          (((α_ Y f (f ⊗ f)).hom ≫ (Y ◁ (α_ f f f).inv) ≫ (Y ◁ (α_ f f f).hom) ≫ (Y ◁ (f ◁ ε.hom)) ≫
            (Y ◁ (ρ_ f).hom)) ▷ Sl Pl c)
        = (((ρ_ (Y ⊗ f)).inv ≫ ((Y ⊗ f) ◁ (d.adjoint ε.hom ≫ ε.hom)) ≫ (ρ_ (Y ⊗ f)).hom) ▷ Sl Pl c) := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          monoidal
      _ = 𝟙 _ := by rw [hq]; simp
  rw [hL, hR, neg_neg]

end SymPlGH.Paper.Section17Steps
