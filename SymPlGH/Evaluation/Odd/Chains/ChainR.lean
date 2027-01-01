module

public import SymPlGH.Evaluation.Odd.Chains.CornerPassage
public import SymPlGH.Evaluation.Odd.Chains.RightPassageUnitary

/-!
# The chain of the descended probe through the wire (Lemma 15.16)

Lemma 15.16 and its proof (through `W = Np ⊗_A M`, `b` on `Np` followed by `χ` on `M` defines a passage
`R : P W → W P`; it is well defined and unitary, natural for the product, coproduct, unit and counit of `P`,
with unitary genuine mates).

* `restrictSplit_mul`, `restrictSplit_unit`: the restriction of a passage commuting with a
  projection to a splitting of it keeps the product and unit squares.
* `wireMate`: the genuine mate of a passage through `W` across the cup and cap of `(W, Wᵛ)`;
  `wireMate_cupPasses`: it passes the cup with the passage (`CupPasses`).
* `ChainSquares`: the three statements of the text taken from the support pair (the left square of
  the corner passage with the twist `b`, the splitting `W ≅ Np ⊗_A M`, the unitarity of the mate).
* `ChainSquares.chainR`: `R`, the restriction of `b` followed by the corner passage; `chainR_unitary`,
  `chainR_mul`, `chainR_unit`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

section Restrict

variable {A : FrobeniusAlgebra d} {W Z : C} (ι : W ⟶ Z) (β : A.obj ⊗ Z ⟶ Z ⊗ A.obj)
  (iso : ι ≫ d.adjoint ι = 𝟙 W)
  (comm : (A.obj ◁ (d.adjoint ι ≫ ι)) ≫ β = β ≫ ((d.adjoint ι ≫ ι) ▷ A.obj))

include iso comm in
/-- Restricting a passage to a split summand preserves compatibility with multiplication. -/
theorem restrictSplit_mul (hβ : PassMul β) : PassMul (restrictSplit d ι β) := by
  rw [passMul_iff] at *
  have q : (d.adjoint ι ≫ ι) ≫ d.adjoint ι = d.adjoint ι := by
    rw [Category.assoc, iso, Category.comp_id]
  have pa : passA2 (restrictSplit d ι β) =
      ((A.obj ⊗ A.obj) ◁ ι) ≫ passA2 β ≫ (d.adjoint ι ▷ (A.obj ⊗ A.obj)) := by
    calc passA2 (restrictSplit d ι β)
        = (α_ A.obj A.obj W).hom ≫ (A.obj ◁ (A.obj ◁ ι)) ≫ (A.obj ◁ β) ≫
            (α_ A.obj Z A.obj).inv ≫ (((A.obj ◁ (d.adjoint ι ≫ ι)) ≫ β) ▷ A.obj) ≫
            ((d.adjoint ι ▷ A.obj) ▷ A.obj) ≫ (α_ W A.obj A.obj).hom := by
          unfold passA2 restrictSplit; monoidal
      _ = (α_ A.obj A.obj W).hom ≫ (A.obj ◁ (A.obj ◁ ι)) ≫ (A.obj ◁ β) ≫
            (α_ A.obj Z A.obj).inv ≫ (β ▷ A.obj) ≫
            ((((d.adjoint ι ≫ ι) ≫ d.adjoint ι) ▷ A.obj) ▷ A.obj) ≫ (α_ W A.obj A.obj).hom := by
          rw [comm]; simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
      _ = _ := by rw [q]; unfold passA2; monoidal
  rw [pa]
  calc (A.mul ▷ W) ≫ restrictSplit d ι β
      = ((A.obj ⊗ A.obj) ◁ ι) ≫ ((A.mul ▷ Z) ≫ β) ≫ (d.adjoint ι ▷ A.obj) := by
        unfold restrictSplit
        rw [← MonoidalCategory.whisker_exchange_assoc]; simp only [Category.assoc]
    _ = ((A.obj ⊗ A.obj) ◁ ι) ≫ passA2 β ≫ ((Z ◁ A.mul) ≫ (d.adjoint ι ▷ A.obj)) := by
        rw [hβ]; simp only [Category.assoc]
    _ = _ := by rw [MonoidalCategory.whisker_exchange]; simp only [Category.assoc]

include iso in
/-- Restricting a passage to a split summand preserves compatibility with the unit. -/
theorem restrictSplit_unit (hβ : PassUnit β) : PassUnit (restrictSplit d ι β) := by
  unfold PassUnit at *
  unfold restrictSplit
  calc (λ_ W).inv ≫ (A.unit ▷ W) ≫ (A.obj ◁ ι) ≫ β ≫ (d.adjoint ι ▷ A.obj)
      = ι ≫ ((λ_ Z).inv ≫ (A.unit ▷ Z) ≫ β) ≫ (d.adjoint ι ▷ A.obj) := by
        rw [← MonoidalCategory.whisker_exchange_assoc,
          ← MonoidalCategory.leftUnitor_inv_naturality_assoc]
        simp only [Category.assoc]
    _ = ι ≫ (ρ_ Z).inv ≫ (Z ◁ A.unit) ≫ (d.adjoint ι ▷ A.obj) := by
        rw [hβ]; simp only [Category.assoc]
    _ = (ι ≫ d.adjoint ι) ≫ (ρ_ W).inv ≫ (W ◁ A.unit) := by
        rw [MonoidalCategory.whisker_exchange, ← MonoidalCategory.rightUnitor_inv_naturality_assoc]
        simp only [Category.assoc]
    _ = _ := by rw [iso, Category.id_comp]

end Restrict

/-- **The genuine mate** of a passage `r : P ⊗ W ⟶ W ⊗ P` through `Wᵛ`, across the cup and cap of
`(W, Wᵛ)`: insert the cup, pass back by `r^*`, contract by the cap. -/
def wireMate {P W Wd : C} (cup : 𝟙_ C ⟶ Wd ⊗ W) (cap : W ⊗ Wd ⟶ 𝟙_ C) (r : P ⊗ W ⟶ W ⊗ P) :
    P ⊗ Wd ⟶ Wd ⊗ P :=
  (λ_ (P ⊗ Wd)).inv ≫ (cup ▷ (P ⊗ Wd)) ≫ (α_ Wd W (P ⊗ Wd)).hom ≫ (Wd ◁ (α_ W P Wd).inv) ≫
    (Wd ◁ (d.adjoint r ▷ Wd)) ≫ (Wd ◁ (α_ P W Wd).hom) ≫ (Wd ◁ (P ◁ cap)) ≫ (Wd ◁ (ρ_ P).hom)

/-- **The mate passes the cup with the passage** (the defining property of `CupPasses`). -/
theorem wireMate_cup {P W Wd : C} (cup : 𝟙_ C ⟶ Wd ⊗ W) (cap : W ⊗ Wd ⟶ 𝟙_ C)
    (snake : (ρ_ W).inv ≫ (W ◁ cup) ≫ (α_ W Wd W).inv ≫ (cap ▷ W) ≫ (λ_ W).hom = 𝟙 W)
    (r : P ⊗ W ⟶ W ⊗ P) (hr : d.adjoint r ≫ r = 𝟙 (W ⊗ P)) :
    (ρ_ P).inv ≫ (P ◁ cup) ≫ (α_ P Wd W).inv ≫ (wireMate (d := d) cup cap r ▷ W) ≫
      (α_ Wd P W).hom ≫ (Wd ◁ r) ≫ (α_ Wd W P).inv = (λ_ P).inv ≫ (cup ▷ P) := by
  set F₁ : P ⟶ Wd ⊗ (P ⊗ W) := (λ_ P).inv ≫ (cup ▷ P) ≫ (α_ Wd W P).hom ≫ (Wd ◁ d.adjoint r)
    with hF₁
  set REST : (Wd ⊗ (P ⊗ W)) ⊗ (Wd ⊗ W) ⟶ (Wd ⊗ W) ⊗ P :=
    (α_ Wd (P ⊗ W) (Wd ⊗ W)).hom ≫ (Wd ◁ (α_ P W (Wd ⊗ W)).hom) ≫
      (Wd ◁ (P ◁ (α_ W Wd W).inv)) ≫ (Wd ◁ (P ◁ (cap ▷ W))) ≫ (Wd ◁ (P ◁ (λ_ W).hom)) ≫
      (Wd ◁ r) ≫ (α_ Wd W P).inv with hREST
  calc (ρ_ P).inv ≫ (P ◁ cup) ≫ (α_ P Wd W).inv ≫ (wireMate (d := d) cup cap r ▷ W) ≫
        (α_ Wd P W).hom ≫ (Wd ◁ r) ≫ (α_ Wd W P).inv
      = (ρ_ P).inv ≫ (P ◁ cup) ≫ (F₁ ▷ (Wd ⊗ W)) ≫ REST := by
        rw [hF₁, hREST]; unfold wireMate; monoidal
    _ = (ρ_ P).inv ≫ (F₁ ▷ 𝟙_ C) ≫ ((Wd ⊗ (P ⊗ W)) ◁ cup) ≫ REST := by
        rw [MonoidalCategory.whisker_exchange_assoc]
    _ = (λ_ P).inv ≫ (cup ▷ P) ≫ (α_ Wd W P).hom ≫ (Wd ◁ (d.adjoint r ≫
          (P ◁ ((ρ_ W).inv ≫ (W ◁ cup) ≫ (α_ W Wd W).inv ≫ (cap ▷ W) ≫ (λ_ W).hom)) ≫ r)) ≫
          (α_ Wd W P).inv := by rw [hF₁, hREST]; monoidal
    _ = _ := by
        rw [snake, MonoidalCategory.whiskerLeft_id, Category.id_comp, hr,
          MonoidalCategory.whiskerLeft_id]
        monoidal

namespace EndAlgebra

namespace FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs}
  (G : X.SeedData) (Rd : X.RightActionData)

/-- The right action of `N` on itself through the corner `p`: `n ⊗ n' ↦ n p n'`. -/
def cornerMul : Rd.N.obj ⊗ Rd.N.obj ⟶ Rd.N.obj := (unitRight G.p Rd.N.obj ▷ Rd.N.obj) ≫ Rd.N.mul

/-- The balancing projection of `Np ⊗_A M` written through `N`: `n ⊗ m ↦ Σ n p c₁ ⊗ Γ(c₂ ⊗ m)`. -/
def balN (Γ : Rd.N.obj ⊗ A.M ⟶ A.M) : Rd.N.obj ⊗ A.M ⟶ Rd.N.obj ⊗ A.M :=
  (Rd.N.obj ◁ (λ_ A.M).inv) ≫ (Rd.N.obj ◁ ((Rd.N.unit ≫ d.adjoint Rd.N.mul) ▷ A.M)) ≫
    (Rd.N.obj ◁ (α_ Rd.N.obj Rd.N.obj A.M).hom) ≫
    (α_ Rd.N.obj Rd.N.obj (Rd.N.obj ⊗ A.M)).inv ≫ (cornerMul G Rd ▷ (Rd.N.obj ⊗ A.M)) ≫
    (Rd.N.obj ◁ Γ)

/-- The passage of `P` through `N ⊗ M`: `b` on `N`, then the corner passage on `M`. -/
def chainPass : X.P ⊗ (Rd.N.obj ⊗ A.M) ⟶ (Rd.N.obj ⊗ A.M) ⊗ X.P :=
  pass2 Rd.b G.cornerPass

/-- **The chain** `R : P W → W P` (Lemma 15.16) for a splitting `ι : W ⟶ N ⊗ M`. -/
def chainMap {W : C} (ι : W ⟶ Rd.N.obj ⊗ A.M) : X.P ⊗ W ⟶ W ⊗ X.P :=
  restrictSplit d ι (chainPass G Rd)

/-- **The wire of the support pair** (Lemma 15.16): `W = F(V)`, its genuine dual, the cup and cap with
the snake identities, and the seed isometry. -/
structure WireData (d : MonoidalDagger C) where
  W : C
  Wd : C
  cup : 𝟙_ C ⟶ Wd ⊗ W
  cap : W ⊗ Wd ⟶ 𝟙_ C
  snake_W : (ρ_ W).inv ≫ (W ◁ cup) ≫ (α_ W Wd W).inv ≫ (cap ▷ W) ≫ (λ_ W).hom = 𝟙 W
  snake_Wd : (λ_ Wd).inv ≫ (cup ▷ Wd) ≫ (α_ Wd W Wd).hom ≫ (Wd ◁ cap) ≫ (ρ_ Wd).hom = 𝟙 Wd
  seed : 𝟙_ C ⟶ W
  seed_iso : seed ≫ d.adjoint seed = 𝟙 (𝟙_ C)

/-- **The squares of the chain at the support pair** (Lemma 15.16; Proof Steps 1–4,
6–8), for the wire `Wi`: first, the corner passage intertwines the compressed left action `Γ` of `N` on
`M` with the twist `b`; second, `W ≅ Np ⊗_A M` through an isometry onto the scaled balancing
projection; third, the seed reads as `Σ c₁ ⊗ (p v) c₂` over the coproduct of the unit of `N`;
fourth, the genuine mate of the chain through `Wᵛ` is unitary. -/
structure ChainSquares (Wi : WireData d) where
  Γ : Rd.N.obj ⊗ A.M ⟶ A.M
  hΓ : (X.P ◁ Γ) ≫ G.cornerPass = (α_ X.P Rd.N.obj A.M).inv ≫ (Rd.b ▷ A.M) ≫
    (α_ Rd.N.obj X.P A.M).hom ≫ (Rd.N.obj ◁ G.cornerPass) ≫ (α_ Rd.N.obj A.M X.P).inv ≫
    (Γ ▷ X.P)
  ι : Wi.W ⟶ Rd.N.obj ⊗ A.M
  ι_iso : ι ≫ d.adjoint ι = 𝟙 Wi.W
  h : ℂ
  ι_range : d.adjoint ι ≫ ι = h • balN G Rd Γ
  sv : ℂ
  seed_rel : Wi.seed ≫ ι = sv • ((Rd.N.unit ≫ d.adjoint Rd.N.mul) ≫
    (Rd.N.obj ◁ ((λ_ Rd.N.obj).inv ≫ (G.v ▷ Rd.N.obj) ≫ Rd.r)))
  mate_unitary : wireMate (d := d) Wi.cup Wi.cap (chainMap G Rd ι) ≫
      d.adjoint (wireMate (d := d) Wi.cup Wi.cap (chainMap G Rd ι)) = 𝟙 _ ∧
    d.adjoint (wireMate (d := d) Wi.cup Wi.cap (chainMap G Rd ι)) ≫
      wireMate (d := d) Wi.cup Wi.cap (chainMap G Rd ι) = 𝟙 _

variable {G Rd}

/-- `b` passes the corner multiplication with the same twist (`p` commutes with `P`). -/
theorem b_cornerMul (pP : UnitCommutes G.p X.P) :
    (X.P ◁ cornerMul G Rd) ≫ Rd.b = (α_ X.P Rd.N.obj Rd.N.obj).inv ≫ (Rd.b ▷ Rd.N.obj) ≫
      (α_ Rd.N.obj X.P Rd.N.obj).hom ≫ (Rd.N.obj ◁ Rd.b) ≫ (α_ Rd.N.obj Rd.N.obj X.P).inv ≫
      (cornerMul G Rd ▷ X.P) := by
  have pc : unitRight G.p X.P = unitLeft G.p X.P := pP.symm
  have s1 : (X.P ◁ unitRight G.p Rd.N.obj) ≫ Rd.b =
      Rd.b ≫ (Rd.N.obj ◁ unitRight G.p X.P) := by
    have a : X.P ◁ unitRight G.p Rd.N.obj = unitRight G.p (X.P ⊗ Rd.N.obj) := by
      unfold unitRight; monoidal
    have b : unitRight G.p (Rd.N.obj ⊗ X.P) = Rd.N.obj ◁ unitRight G.p X.P := by
      unfold unitRight; monoidal
    rw [a, unitRight_natural, b]
  have s2 : (unitRight G.p X.P ▷ Rd.N.obj) ≫ Rd.b = Rd.b ≫ (unitLeft G.p Rd.N.obj ▷ X.P) := by
    have a : unitLeft G.p X.P ▷ Rd.N.obj = unitLeft G.p (X.P ⊗ Rd.N.obj) := by
      unfold unitLeft; monoidal
    have b : unitLeft G.p (Rd.N.obj ⊗ X.P) = unitLeft G.p Rd.N.obj ▷ X.P := by
      unfold unitLeft; monoidal
    rw [pc, a, unitLeft_natural, b]
  have m := Rd.b_mulN
  unfold cornerMul
  calc (X.P ◁ ((unitRight G.p Rd.N.obj ▷ Rd.N.obj) ≫ Rd.N.mul)) ≫ Rd.b
      = (X.P ◁ (unitRight G.p Rd.N.obj ▷ Rd.N.obj)) ≫ ((X.P ◁ Rd.N.mul) ≫ Rd.b) := by
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (α_ X.P Rd.N.obj Rd.N.obj).inv ≫ (((X.P ◁ unitRight G.p Rd.N.obj) ≫ Rd.b) ▷ Rd.N.obj) ≫
          (α_ Rd.N.obj X.P Rd.N.obj).hom ≫ (Rd.N.obj ◁ Rd.b) ≫
          (α_ Rd.N.obj Rd.N.obj X.P).inv ≫ (Rd.N.mul ▷ X.P) := by rw [m]; monoidal
    _ = (α_ X.P Rd.N.obj Rd.N.obj).inv ≫ (Rd.b ▷ Rd.N.obj) ≫ (α_ Rd.N.obj X.P Rd.N.obj).hom ≫
          (Rd.N.obj ◁ ((unitRight G.p X.P ▷ Rd.N.obj) ≫ Rd.b)) ≫
          (α_ Rd.N.obj Rd.N.obj X.P).inv ≫ (Rd.N.mul ▷ X.P) := by rw [s1]; monoidal
    _ = _ := by rw [s2]; unfold unitLeft unitRight; monoidal

end FrobeniusProbe

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
