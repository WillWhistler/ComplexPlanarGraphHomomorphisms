module

public import SymPlGH.Evaluation.Odd.Structure.Opened

/-!
# The one-shore chains at a support pair (Lemma 15.16)

See Lemma 15.16 and its proof, stated on the opened
category of `Structure/Opened.lean` (a `ℂ`-linear monoidal dagger category `C`, opened over the joint
old reference `K`, so that the tensor product is `⊗_K` and the unit object is `K`, with its class of
actual morphisms).

`ChainData d act` records what the proof of Lemma 15.16 gives at a support pair and what the proofs of
Lemmas 15.16 and 15.17 use:

* the opened wire `W = F(V)` and its genuine dual `Wᵛ = F(Vᵛ)` with actual cup and cap and the
  snake identities (Lemmas 15.16 and 13.19);
* the seed `v : K → W`, an actual isometry (Lemma 15.16);
* the positions `z^L_i`, `z^R_j`: idempotent endomorphisms of the unit, orthogonal, summing to the
  identity (Lemma 15.16);
* the descended probes `P` (left chain, Lemma 15.16) and `Q` (right chain, Lemma 15.16): special dagger
  Frobenius algebras with actual structure maps, commuting with every position (Lemma 15.16:
  `z^R_k P = P z^R_k`, `z^L_k Q = Q z^L_k`);
* the chains `R : P W → W P`, `S : Q W → W Q` and their passages through `Wᵛ` (Lemma 15.16):
  actual unitaries, natural for the product and the unit of the probe, passing the seed literally
  (Lemma 15.16: `R (I ⊗ v) = v ⊗ I`), and carrying the cup of the pair (`Wᵛ ⊗ W`) to itself (the
  genuine mates);
* whole finite type of the actual class (Lemma 15.16: FRT at every fixed boundary):
  `ActualFiniteRays act`.

`ChainCore d act` is the same datum without the two sums: The proof of Lemma 15.16 obtains the corner and passage
formulas before requiring the copied points in different slots of one sort to resolve the identity, and works
at one specified pair of slots, one slot of each sort kept last together, with one position on each side.
`ChainData` extends it by the resolutions of the identity `∑ z^L_i = 1`, `∑ z^R_j = 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **Whole finite type** (Lemma 15.16): at every boundary the nonzero actual morphisms lie on finitely
many complex lines. -/
def ActualFiniteRays {d : MonoidalDagger C} (act : ActualClass d) : Prop :=
  ∀ X Y : C, {L : Submodule ℂ (X ⟶ Y) | ∃ f ∈ act.actual, f ≠ 0 ∧ L = ℂ ∙ f}.Finite

/-- The passage of `D` through `Wᵛ ⊗ W` built from its passages through the two letters carries the
cup of the pair to itself: the passage through `Wᵛ` is the genuine mate of the passage through `W`. -/
def CupPasses {d : MonoidalDagger C} {D W Wd : C} (cup : 𝟙_ C ⟶ Wd ⊗ W)
    (r : Passage d D W) (rd : Passage d D Wd) : Prop :=
  (ρ_ D).inv ≫ (D ◁ cup) ≫ (α_ D Wd W).inv ≫ (rd.map ▷ W) ≫ (α_ Wd D W).hom ≫ (Wd ◁ r.map) ≫
      (α_ Wd W D).inv =
    (λ_ D).inv ≫ (cup ▷ D)

/-- An endomorphism `z` of the unit commutes with an object `X`: `z X = X z`. -/
def UnitCommutes (z : 𝟙_ C ⟶ 𝟙_ C) (X : C) : Prop :=
  (λ_ X).inv ≫ (z ▷ X) ≫ (λ_ X).hom = (ρ_ X).inv ≫ (X ◁ z) ≫ (ρ_ X).hom

/-- **The one-shore chains at a support pair, positions without the resolution of the identity** (Lemma 15.16,
at one specified pair of slots), on the opened category: the data of
`ChainData` except the two sums of the positions. -/
structure ChainCore (d : MonoidalDagger C) (act : ActualClass d) where
  /-- The opened wire `W = F(V)` and its genuine dual `Wᵛ = F(Vᵛ)`. -/
  W : C
  Wd : C
  cup : 𝟙_ C ⟶ Wd ⊗ W
  cap : W ⊗ Wd ⟶ 𝟙_ C
  cup_actual : cup ∈ act.actual
  cap_actual : cap ∈ act.actual
  snake_W : (ρ_ W).inv ≫ (W ◁ cup) ≫ (α_ W Wd W).inv ≫ (cap ▷ W) ≫ (λ_ W).hom = 𝟙 W
  snake_Wd : (λ_ Wd).inv ≫ (cup ▷ Wd) ≫ (α_ Wd W Wd).hom ≫ (Wd ◁ cap) ≫ (ρ_ Wd).hom = 𝟙 Wd
  /-- The seed `v : K → W` (Lemma 15.16): an actual isometry. -/
  seed : 𝟙_ C ⟶ W
  seed_actual : seed ∈ act.actual
  seed_iso : seed ≫ d.adjoint seed = 𝟙 (𝟙_ C)
  /-- The left and the right positions (Section 15). -/
  hL : ℕ
  hR : ℕ
  zL : Fin hL → (𝟙_ C ⟶ 𝟙_ C)
  zR : Fin hR → (𝟙_ C ⟶ 𝟙_ C)
  zL_idem : ∀ i j, zL i ≫ zL j = if i = j then zL i else 0
  zR_idem : ∀ i j, zR i ≫ zR j = if i = j then zR i else 0
  zL_actual : ∀ i, zL i ∈ act.actual
  zR_actual : ∀ j, zR j ∈ act.actual
  /-- The descended probes of the left and the right chain (Lemma 15.16). -/
  P : FrobeniusAlgebra d
  Q : FrobeniusAlgebra d
  P_mul_actual : P.mul ∈ act.actual
  P_unit_actual : P.unit ∈ act.actual
  Q_mul_actual : Q.mul ∈ act.actual
  Q_unit_actual : Q.unit ∈ act.actual
  P_positions : (∀ i, UnitCommutes (zL i) P.obj) ∧ ∀ j, UnitCommutes (zR j) P.obj
  Q_positions : (∀ i, UnitCommutes (zL i) Q.obj) ∧ ∀ j, UnitCommutes (zR j) Q.obj
  /-- The chains (Lemma 15.16) and their passages through the dual wire. -/
  R : Passage d P.obj W
  Rd : Passage d P.obj Wd
  S : Passage d Q.obj W
  Sd : Passage d Q.obj Wd
  R_actual : R.map ∈ act.actual
  Rd_actual : Rd.map ∈ act.actual
  S_actual : S.map ∈ act.actual
  Sd_actual : Sd.map ∈ act.actual
  R_mul : R.MulNatural P
  R_unit : R.UnitFlip P
  Rd_mul : Rd.MulNatural P
  Rd_unit : Rd.UnitFlip P
  S_mul : S.MulNatural Q
  S_unit : S.UnitFlip Q
  Sd_mul : Sd.MulNatural Q
  Sd_unit : Sd.UnitFlip Q
  /-- See Lemma 15.16: the chains pass the seed literally. -/
  R_seed : R.Transparent seed
  S_seed : S.Transparent seed
  /-- The passages through `Wᵛ` are the genuine mates. -/
  R_mate : CupPasses cup R Rd
  S_mate : CupPasses cup S Sd
  /-- See Lemma 15.16: whole finite type at every fixed boundary. -/
  finite : ActualFiniteRays act

/-- **The one-shore chains at a support pair** (Lemma 15.16), on the opened category: the core with the
positions of each shore resolving the identity (Lemma 15.16). -/
structure ChainData (d : MonoidalDagger C) (act : ActualClass d) extends ChainCore d act where
  /-- The positions of each shore resolve the identity (Section 15). -/
  zL_sum : ∑ i, zL i = 𝟙 (𝟙_ C)
  zR_sum : ∑ j, zR j = 𝟙 (𝟙_ C)

end SymPlGH.Evaluation.Odd.Chains
