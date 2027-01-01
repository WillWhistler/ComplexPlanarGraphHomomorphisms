module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftCorner
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPassages
public import SymPlGH.Evaluation.Odd.Chains.ReadWords
public import SymPlGH.Decision.Spaces.Graded.Presented
public import SymPlGH.Evaluation.Odd.Chains.BimImageRange
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.WireMates
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

/-!
# Passages of lifts read on corners, for chains on words (Lemma 15.16, on matching corners)

Lemma 15.16 (on matching corners the neutral crossing through a fine probe is the native
one, and in the host version the passage is the restriction of the S-host; the lift `X` of
`P_B B`, the range of a projection on a power `Pⁿ` of the probe, with the passages of `Pⁿ` factor after factor),
Section 15 (`eP = Pe = e calA`).

For a chain datum on the words in some letters, read in a dagger category `C`, and an inclusion `inc : A → P` of a
corner of a probe, read in `C`:

* `unitLeft_of_cut`: a central idempotent acts trivially on a cut by it;
* `cable_unit_corner`: a cabled passage read on corners keeps reading so after a further cable with the unit;
* `sideIncPow`: the powers of the inclusion, into the readings of the powers of the probe;
* `sidePow_corner`: **a passage of the probe through a word read on the corner as `ν` gives the passage of the power,
  read on the corner as the cabled `ν`**;
* `sideIncPow_iso`, `sideIncPow_range`, `sideIncPow_keep`: for the inclusion of the corner cut by a central idempotent
  `e` commuting with the probe, its powers are isometries with range the action of `e` (or the identity on the empty
  power), so every endomorphism of a power keeps their range;
* `sidePow_own_corner`: **the passage of the power, read on the projected corner of a lift, is the cabled `ν` cut by
  the corner of the projection**;
* `sideIncPow_passage_corner`: every passage of a power through a probe keeps the cut corners;
* `liftPow_corner`: **the passage of a lift through a probe read on the corners**, from its passage through a word on
  the host version of the probe and the passage of the power read on the projected corner.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Chains LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The left action of a central idempotent on a product**, when it commutes with the left factor and acts on the
right factor by itself or by the identity. -/
theorem unitLeft_tensor_corner {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ≫ e = e) {P Y : C} (hP : UnitCommutes e P) (Q : Y ⟶ Y)
    (hQ : Q = 𝟙 Y ∨ Q = unitLeft e Y) : unitLeft e P ⊗ₘ Q = unitLeft e (P ⊗ Y) := by
  rcases hQ with h | h
  · rw [h, tensorHom_id, Chains.unitLeft_whiskerRight]
  · rw [h, MonoidalCategory.tensorHom_def, ← MoritaWire.unitRight_whisker, ← Chains.unitLeft_eq_unitRight hP,
      ← comp_whiskerRight, Chains.unitLeft_idem' he, Chains.unitLeft_whiskerRight]

variable {d : MonoidalDagger C}

/-- **A central endomorphism of the unit acts trivially on a cut**: if an isometry `i : S → M` has range the action
of `e` on `M`, then `e` acts on `S` as the identity. -/
theorem unitLeft_of_cut {e : 𝟙_ C ⟶ 𝟙_ C} {S M : C} (i : S ⟶ M) (hiso : i ≫ d.adjoint i = 𝟙 S)
    (hr : d.adjoint i ≫ i = unitLeft e M) : unitLeft e S = 𝟙 S := by
  calc unitLeft e S = unitLeft e S ≫ i ≫ d.adjoint i := by rw [hiso, Category.comp_id]
    _ = i ≫ (d.adjoint i ≫ i) ≫ d.adjoint i := by
        rw [hr, ← Category.assoc, unitLeft_natural, Category.assoc]
    _ = 𝟙 S := by simp only [Category.assoc]; rw [reassoc_of% hiso, hiso]

/-- **A cabled passage read on corners keeps reading so after a further cable with the unit**, the corner of the
carrier composed with the right unitor. -/
theorem cable_unit_corner {X Z₁ Z₂ A B : C} (p : Passage d X Z₁) (q : Passage d X Z₂) (inc : A ⟶ X)
    (b : B ⟶ Z₁ ⊗ Z₂) (ν : A ⊗ B ⟶ B ⊗ A) (h : (inc ⊗ₘ b) ≫ (p.cable q).map = ν ≫ (b ⊗ₘ inc)) :
    (inc ⊗ₘ (b ≫ (Z₁ ◁ (ρ_ Z₂).inv))) ≫ (p.cable (q.cable (Passage.throughUnit X))).map =
      ν ≫ ((b ≫ (Z₁ ◁ (ρ_ Z₂).inv)) ⊗ₘ inc) := by
  have hrel := Passage.relates_cable_right p (relates_unit_right q)
  unfold Passage.Relates at hrel
  have e1 : inc ⊗ₘ (b ≫ (Z₁ ◁ (ρ_ Z₂).inv)) = (inc ⊗ₘ b) ≫ (X ◁ (Z₁ ◁ (ρ_ Z₂).inv)) := by
    rw [← MonoidalCategory.id_tensorHom X (Z₁ ◁ (ρ_ Z₂).inv), tensorHom_comp_tensorHom, Category.comp_id]
  have e2 : (b ⊗ₘ inc) ≫ ((Z₁ ◁ (ρ_ Z₂).inv) ▷ X) = (b ≫ (Z₁ ◁ (ρ_ Z₂).inv)) ⊗ₘ inc := by
    rw [← MonoidalCategory.tensorHom_id (Z₁ ◁ (ρ_ Z₂).inv) X, tensorHom_comp_tensorHom, Category.comp_id]
  rw [e1, Category.assoc, hrel, reassoc_of% h, e2]

variable {L : Type} {read : L → C} {act : ActualClass (ReadWords.dagger read d)}
  {D : ChainData (ReadWords.dagger read d) act}

set_option hygiene false in
local notation "Rl" => SymPlGH.Decision.Spaces.Words.real read

/-- **The powers of an inclusion into the probe**, into the readings of the powers of the probe. -/
def sideIncPow (s : D.ProbeSide) {A : C} (inc : A ⟶ Rl s.probe.obj) : ∀ n, cornerPow A n ⟶ Rl (s.power n)
  | 0 => 𝟙 _
  | n + 1 => inc ⊗ₘ sideIncPow s inc n

variable (s : D.ProbeSide) {A : C} (inc : A ⟶ Rl s.probe.obj)

/-- **A passage of the probe through a word read on the corner as `ν` gives the passage of the power, factor after
factor, read on the corner as the cabled `ν`** (Lemma 15.16 preamble: the passages of `Pⁿ` factor after factor). -/
theorem sidePow_corner {B : C} {T : List Bool} (b : B ⟶ Rl (D.wordObj T)) (ν : A ⊗ B ⟶ B ⊗ A)
    (h : (inc ⊗ₘ b) ≫ (D.cablePassage s.letterPassage T).map.hom = ν ≫ (b ⊗ₘ inc)) :
    ∀ n, (sideIncPow s inc n ⊗ₘ b) ≫ (TotalZeroLift.powerCable s n T).map.hom =
      cornerPassPow ν n ≫ (b ⊗ₘ sideIncPow s inc n)
  | 0 => by
    rw [congrArg InducedCategory.Hom.hom (TotalZeroLift.powerCable_zero_map s T)]
    change (𝟙 (𝟙_ C) ⊗ₘ b) ≫ (λ_ _).hom ≫ (ρ_ _).inv = ((λ_ B).hom ≫ (ρ_ B).inv) ≫ (b ⊗ₘ 𝟙 (𝟙_ C))
    rw [id_tensorHom, tensorHom_id, leftUnitor_naturality_assoc, Category.assoc, rightUnitor_inv_naturality]
  | n + 1 => by
    rw [congrArg InducedCategory.Hom.hom (TotalZeroLift.powerCable_succ_map s n T)]
    exact tensorLeftMap_corner h (sidePow_corner b ν h n)

/-- The powers of an isometry are isometries. -/
theorem sideIncPow_iso (hiso : inc ≫ d.adjoint inc = 𝟙 A) :
    ∀ n, sideIncPow s inc n ≫ d.adjoint (sideIncPow s inc n) = 𝟙 _
  | 0 => by
    change 𝟙 _ ≫ d.adjoint (𝟙 _) = 𝟙 _
    rw [adjoint_id', Category.id_comp]
  | n + 1 => by
    change (inc ⊗ₘ sideIncPow s inc n) ≫ d.adjoint (inc ⊗ₘ sideIncPow s inc n) = 𝟙 _
    rw [SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, tensorHom_comp_tensorHom, hiso, sideIncPow_iso hiso n,
      id_tensorHom_id]

/-- **The range of the powers of the inclusion of a corner cut by a central idempotent** is the action of the
idempotent, or the identity on the empty power. -/
theorem sideIncPow_range {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ≫ e = e) (hP : UnitCommutes e (Rl s.probe.obj))
    (hr : d.adjoint inc ≫ inc = unitLeft e (Rl s.probe.obj)) :
    ∀ n, d.adjoint (sideIncPow s inc n) ≫ sideIncPow s inc n = 𝟙 _ ∨
      d.adjoint (sideIncPow s inc n) ≫ sideIncPow s inc n = unitLeft e (Rl (s.power n))
  | 0 => by
    left
    change d.adjoint (𝟙 _) ≫ 𝟙 _ = 𝟙 _
    rw [adjoint_id', Category.id_comp]
  | n + 1 => by
    right
    change d.adjoint (inc ⊗ₘ sideIncPow s inc n) ≫ (inc ⊗ₘ sideIncPow s inc n) =
      unitLeft e (Rl s.probe.obj ⊗ Rl (s.power n))
    rw [SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, tensorHom_comp_tensorHom, hr]
    exact unitLeft_tensor_corner he hP _ (sideIncPow_range he hP hr n)

/-- **Every endomorphism of a power keeps the range of the powers of the inclusion of a cut corner.** -/
theorem sideIncPow_keep (hiso : inc ≫ d.adjoint inc = 𝟙 A) {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ≫ e = e)
    (hP : UnitCommutes e (Rl s.probe.obj)) (hr : d.adjoint inc ≫ inc = unitLeft e (Rl s.probe.obj)) (n : ℕ)
    (f : Rl (s.power n) ⟶ Rl (s.power n)) :
    sideIncPow s inc n ≫ f ≫ d.adjoint (sideIncPow s inc n) ≫ sideIncPow s inc n = sideIncPow s inc n ≫ f := by
  rcases sideIncPow_range s inc he hP hr n with h | h
  · rw [h, Category.comp_id]
  · rw [h, ← unitLeft_natural, ← h, ← Category.assoc, ← Category.assoc, sideIncPow_iso s inc hiso n,
      Category.id_comp]

/-- **The passage of the power, read on the projected corner of a lift, is the cabled passage cut by the corner of
the projection** (Lemma 15.16, on matching corners; the projection of the lift passes the passages of
the power). -/
theorem sidePow_own_corner (X : TotalZeroLift s) {B : C} {T : List Bool} (b : B ⟶ Rl (D.wordObj T))
    (ν : A ⊗ B ⟶ B ⊗ A) (h : (inc ⊗ₘ b) ≫ (D.cablePassage s.letterPassage T).map.hom = ν ≫ (b ⊗ₘ inc))
    (hiso : inc ≫ d.adjoint inc = 𝟙 A) {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ≫ e = e)
    (hP : UnitCommutes e (Rl s.probe.obj)) (hr : d.adjoint inc ≫ inc = unitLeft e (Rl s.probe.obj)) :
    ((sideIncPow s inc X.n ≫ (d.adjoint X.incl.hom ≫ X.incl.hom)) ⊗ₘ b) ≫
        (TotalZeroLift.powerCable s X.n T).map.hom =
      ((sideIncPow s inc X.n ≫ (d.adjoint X.incl.hom ≫ X.incl.hom) ≫ d.adjoint (sideIncPow s inc X.n)) ▷ B) ≫
        cornerPassPow ν X.n ≫ (b ⊗ₘ (sideIncPow s inc X.n ≫ (d.adjoint X.incl.hom ≫ X.incl.hom))) :=
  corner_proj_of_comm (d := d) (sideIncPow s inc X.n) b _ _ (d.adjoint X.incl.hom ≫ X.incl.hom)
    (congrArg InducedCategory.Hom.hom X.proj_idem) (sidePow_corner s inc b ν h X.n)
    (congrArg InducedCategory.Hom.hom (X.proj_comm_powerCable T))
    (sideIncPow_keep s inc hiso he hP hr X.n _)

/-- **The passage of a lift through a probe read on the corners** (Lemma 15.16, on matching corners): if the
corner `inc = incD u` of the probe passed factors through the seed gauge `u`, the passage `L` of the lift on the gauge
is its passage through a word `T` on the host version `a`, and the passage of the power reads on the projected corner
of the lift and on `incD a` as `ν` cut by the corner `Π_A` of the projection, then `L` conjugated by the inclusion of
the lift reads on the corners as `ν` cut on both sides by `Π_A`. -/
theorem liftPow_corner (X : TotalZeroLift s) (sc : D.ProbeSide) {Ac : C} (incC : Ac ⟶ Rl sc.probe.obj)
    {Dw : ReadWords.Words read}
    (incD : Ac ⟶ Rl Dw) (u : Dw ⟶ sc.probe.obj) {T : List Bool} (a : Dw ⟶ D.wordObj T)
    (Lt : X.range ⊗ sc.probe.obj ⟶ sc.probe.obj ⊗ X.range) (ν : cornerPow A X.n ⊗ Ac ⟶ Ac ⊗ cornerPow A X.n)
    (hinc : incC = incD ≫ u.hom) (ha : a ≫ (ReadWords.dagger read d).adjoint a = 𝟙 Dw)
    (hL : (X.range ◁ u) ≫ Lt = (X.range ◁ a) ≫ (X.wordPassage T).map ≫
      ((ReadWords.dagger read d).adjoint a ▷ X.range) ≫ (u ▷ X.range))
    (hR : ((sideIncPow s inc X.n ≫ (d.adjoint X.incl.hom ≫ X.incl.hom)) ⊗ₘ (incD ≫ a.hom)) ≫
        (TotalZeroLift.powerCable s X.n T).map.hom =
      ((sideIncPow s inc X.n ≫ (d.adjoint X.incl.hom ≫ X.incl.hom) ≫ d.adjoint (sideIncPow s inc X.n)) ▷ Ac) ≫ ν ≫
        ((incD ≫ a.hom) ⊗ₘ (sideIncPow s inc X.n ≫ (d.adjoint X.incl.hom ≫ X.incl.hom))))
    (hproj : sideIncPow s inc X.n ≫ (d.adjoint X.incl.hom ≫ X.incl.hom) ≫ d.adjoint (sideIncPow s inc X.n) ≫
      sideIncPow s inc X.n = sideIncPow s inc X.n ≫ (d.adjoint X.incl.hom ≫ X.incl.hom)) :
    (sideIncPow s inc X.n ⊗ₘ incC) ≫
        (((ReadWords.dagger read d).adjoint X.incl ▷ sc.probe.obj) ≫ Lt ≫ (sc.probe.obj ◁ X.incl)).hom =
      (((sideIncPow s inc X.n ≫ (d.adjoint X.incl.hom ≫ X.incl.hom) ≫ d.adjoint (sideIncPow s inc X.n)) ▷ Ac) ≫ ν ≫
        (Ac ◁ (sideIncPow s inc X.n ≫ (d.adjoint X.incl.hom ≫ X.incl.hom) ≫ d.adjoint (sideIncPow s inc X.n)))) ≫
        (incC ⊗ₘ sideIncPow s inc X.n) :=
  liftLetter_corner (d := d) X.incl.hom (sideIncPow s inc X.n) incC incD u.hom a.hom Lt.hom
    (X.wordPassage T).map.hom (TotalZeroLift.powerCable s X.n T).map.hom ν
    (congrArg InducedCategory.Hom.hom X.incl_iso) hinc (congrArg InducedCategory.Hom.hom ha)
    (congrArg InducedCategory.Hom.hom (X.liftWord_map T)) (congrArg InducedCategory.Hom.hom hL) hR hproj

end SymPlGH.Evaluation.Odd.Detectors.Alpha
