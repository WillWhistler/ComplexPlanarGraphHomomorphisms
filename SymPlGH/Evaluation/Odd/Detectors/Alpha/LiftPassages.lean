module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Family
public import SymPlGH.Evaluation.Odd.Detectors.Realization
public import SymPlGH.Evaluation.Odd.Detectors.DensityCarriers

/-!
# The passages of a total-zero lift through words (Lemma 15.16)

Lemma 15.16 (`X` is the lift of `P_B B`, the range of the projection
that `P_B` induces on the corresponding word in `P`, and `r_T` is the passage of `X` through an
independent product `T` of `W` and `Wᵛ`; every full chain passes the realized unit literally, and
so do the tensors of units on the words of these realisations and the total-zero ranges, whose
projections fix these tensors, and the dual units through the counits).

* `cable_tensorLeft_map`: passing `A ⊗ B` through `Z₁ ⊗ Z₂` factor after factor and letter after letter
  agree (the interchange of the two cablings).
* `liftWord_map`: the passage of a lift through a word is the compression, by the inclusion of the lift,
  of the passage of the power `Pⁿ` through the word.
* `lift_transparent`: a state of a word passed literally by the chain is passed literally by every lift
  of the same chain (Section 15).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure.Passage

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Detectors.LiftDagger

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

/-- **The interchange of the two cablings.** -/
theorem cable_tensorLeft_map {A B Z₁ Z₂ : C} (p₁ : Passage d A Z₁) (q₁ : Passage d B Z₁)
    (p₂ : Passage d A Z₂) (q₂ : Passage d B Z₂) :
    ((p₁.tensorLeft q₁).cable (p₂.tensorLeft q₂)).map = ((p₁.cable p₂).tensorLeft (q₁.cable q₂)).map := by
  simp only [cable, tensorLeft]
  calc _ = ((α_ A B (Z₁ ⊗ Z₂)).hom ≫ A ◁ (α_ B Z₁ Z₂).inv ≫ A ◁ (q₁.map ▷ Z₂) ≫
          A ◁ (α_ Z₁ B Z₂).hom ≫ (α_ A Z₁ (B ⊗ Z₂)).inv) ≫
        (p₁.map ▷ (B ⊗ Z₂) ≫ (Z₁ ⊗ A) ◁ q₂.map) ≫
        ((α_ Z₁ A (Z₂ ⊗ B)).hom ≫ Z₁ ◁ (α_ A Z₂ B).inv ≫ Z₁ ◁ (p₂.map ▷ B) ≫
          Z₁ ◁ (α_ Z₂ A B).hom ≫ (α_ Z₁ Z₂ (A ⊗ B)).inv) := by monoidal
    _ = ((α_ A B (Z₁ ⊗ Z₂)).hom ≫ A ◁ (α_ B Z₁ Z₂).inv ≫ A ◁ (q₁.map ▷ Z₂) ≫
          A ◁ (α_ Z₁ B Z₂).hom ≫ (α_ A Z₁ (B ⊗ Z₂)).inv) ≫
        ((A ⊗ Z₁) ◁ q₂.map ≫ p₁.map ▷ (Z₂ ⊗ B)) ≫
        ((α_ Z₁ A (Z₂ ⊗ B)).hom ≫ Z₁ ◁ (α_ A Z₂ B).inv ≫ Z₁ ◁ (p₂.map ▷ B) ≫
          Z₁ ◁ (α_ Z₂ A B).hom ≫ (α_ Z₁ Z₂ (A ⊗ B)).inv) := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- The cable of two unit passages is the unit passage. -/
theorem cable_ofUnit_map {Z₁ Z₂ : C} :
    ((ofUnit (d := d) Z₁).cable (ofUnit Z₂)).map = (ofUnit (d := d) (Z₁ ⊗ Z₂)).map :=
  SymPlGH.Evaluation.Odd.Detectors.ofUnit_cable_map ..

/-- The passage through the unit of a tensor product is the tensor of the passages through the
    unit. -/
theorem throughUnit_tensor_map {A B : C} :
    (throughUnit (d := d) (A ⊗ B)).map = ((throughUnit (d := d) A).tensorLeft (throughUnit (d := d) B)).map := by
  simp only [throughUnit, tensorLeft]
  monoidal

/-- Transparency of a passage to a state depends only on the passage map. -/
theorem transparent_congr {X Z : C} {p q : Passage d X Z} (h : p.map = q.map) {v : 𝟙_ C ⟶ Z}
    (hp : p.Transparent v) : q.Transparent v := by
  unfold Transparent at *; rw [← h]; exact hp

/-- A state passed literally by a passage of `P` is passed literally by its compression to a range. -/
theorem transparent_compress {X P Z : C} (i : X ⟶ P) (iso : i ≫ d.adjoint i = 𝟙 X)
    (p : Passage d P Z) {v : 𝟙_ C ⟶ Z} (h : p.Transparent v) :
    (ρ_ X).inv ≫ X ◁ v ≫ (i ▷ Z ≫ p.map ≫ Z ◁ d.adjoint i) = (λ_ X).inv ≫ v ▷ X := by
  unfold Transparent at h
  calc (ρ_ X).inv ≫ X ◁ v ≫ (i ▷ Z ≫ p.map ≫ Z ◁ d.adjoint i)
      = i ≫ ((ρ_ P).inv ≫ P ◁ v ≫ p.map) ≫ Z ◁ d.adjoint i := by
        simp only [Category.assoc]
        rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
    _ = (λ_ X).inv ≫ v ▷ X ≫ Z ◁ (i ≫ d.adjoint i) := by
        rw [h]; simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
    _ = _ := by rw [iso, MonoidalCategory.whiskerLeft_id, Category.comp_id]

end SymPlGH.Evaluation.Odd.Structure.Passage

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

namespace TotalZeroLift

/-- The passage of the power `Pⁿ` through a word, cabled from the letters. -/
abbrev powerCable (s : D.ProbeSide) (n : ℕ) : ∀ T, Passage d (s.power n) (D.wordObj T) :=
  D.cablePassage (fun b => s.powerPassage b n)

/-- The zeroth power cable is the unit passage. -/
theorem powerCable_zero_map (s : D.ProbeSide) :
    ∀ T, (powerCable s 0 T).map = (Passage.ofUnit (d := d) (D.wordObj T)).map
  | [] => by
    change (ρ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).inv
    rw [unitors_equal, unitors_inv_equal]
  | b :: T => by
    change (Passage.cable (Passage.ofUnit (D.letter b)) (powerCable s 0 T)).map = _
    have h := powerCable_zero_map s T
    simp only [Passage.cable] at *
    rw [h]
    exact Passage.cable_ofUnit_map

/-- The power cable of exponent `n + 1` is the cable passage tensored with the power cable of
    exponent `n`. -/
theorem powerCable_succ_map (s : D.ProbeSide) (n : ℕ) :
    ∀ T, (powerCable s (n + 1) T).map =
      ((D.cablePassage s.letterPassage T).tensorLeft (powerCable s n T)).map
  | [] => Passage.throughUnit_tensor_map
  | b :: T => by
    change ((Passage.tensorLeft (s.letterPassage b) (s.powerPassage b n)).cable
      (powerCable s (n + 1) T)).map = _
    have h := powerCable_succ_map s n T
    have e : ((Passage.tensorLeft (s.letterPassage b) (s.powerPassage b n)).cable
        (powerCable s (n + 1) T)).map =
        ((Passage.tensorLeft (s.letterPassage b) (s.powerPassage b n)).cable
          ((D.cablePassage s.letterPassage T).tensorLeft (powerCable s n T))).map := by
      simp only [Passage.cable]; rw [h]
    rw [e, Passage.cable_tensorLeft_map]
    rfl

/-- **A state passed literally by the chain through a word is passed literally by the powers.** -/
theorem powerCable_transparent (s : D.ProbeSide) {T : List Bool} {v : 𝟙_ C ⟶ D.wordObj T}
    (h : (D.cablePassage s.letterPassage T).Transparent v) :
    ∀ n, (powerCable s n T).Transparent v
  | 0 => Passage.transparent_congr (powerCable_zero_map s T).symm (transparent_ofUnit v)
  | n + 1 => Passage.transparent_congr (powerCable_succ_map s n T).symm
      (transparent_tensorLeft _ _ v h (powerCable_transparent s h n))

variable {s : D.ProbeSide} (X : TotalZeroLift s)

/-- The projection of a lift commutes with its power cable through every word. -/
theorem proj_comm_powerCable : ∀ T, (X.proj ▷ D.wordObj T) ≫ (powerCable s X.n T).map =
    (powerCable s X.n T).map ≫ (D.wordObj T ◁ X.proj)
  | [] => by
    change X.proj ▷ 𝟙_ C ≫ (ρ_ _).hom ≫ (λ_ _).inv = ((ρ_ _).hom ≫ (λ_ _).inv) ≫ 𝟙_ C ◁ X.proj
    monoidal
  | b :: T => Passage.cable_comm _ _ X.proj (X.passes b) (proj_comm_powerCable T)

/-- **The passage of a lift through a word is the compressed passage of the power.** -/
theorem liftWord_map : ∀ T, (X.wordPassage T).map =
    (X.incl ▷ D.wordObj T) ≫ (powerCable s X.n T).map ≫ (D.wordObj T ◁ d.adjoint X.incl)
  | [] => by
    change (ρ_ X.range).hom ≫ (λ_ X.range).inv =
      X.incl ▷ 𝟙_ C ≫ ((ρ_ _).hom ≫ (λ_ _).inv) ≫ 𝟙_ C ◁ d.adjoint X.incl
    calc (ρ_ X.range).hom ≫ (λ_ X.range).inv
        = (ρ_ X.range).hom ≫ (X.incl ≫ d.adjoint X.incl) ≫ (λ_ X.range).inv := by
          rw [X.incl_iso, Category.id_comp]
      _ = _ := by monoidal
  | b :: T => by
    change ((X.letterPassage b).cable (X.wordPassage T)).map = _
    have ih := liftWord_map T
    have hc := proj_comm_powerCable X T
    unfold proj at hc
    simp only [Passage.cable, TotalZeroLift.letterPassage, Passage.restrict] at *
    rw [ih]
    have ii : d.adjoint X.incl ≫ X.incl ≫ d.adjoint X.incl = d.adjoint X.incl := by
      rw [X.incl_iso, Category.comp_id]
    calc (α_ X.range (D.letter b) (D.wordObj T)).inv ≫
          (X.incl ▷ D.letter b ≫ (s.powerPassage b X.n).map ≫ D.letter b ◁ d.adjoint X.incl) ▷
            D.wordObj T ≫ (α_ (D.letter b) X.range (D.wordObj T)).hom ≫
          D.letter b ◁ (X.incl ▷ D.wordObj T ≫ (powerCable s X.n T).map ≫
            D.wordObj T ◁ d.adjoint X.incl) ≫ (α_ (D.letter b) (D.wordObj T) X.range).inv
        = X.incl ▷ (D.letter b ⊗ D.wordObj T) ≫ (α_ _ _ _).inv ≫ (s.powerPassage b X.n).map ▷ D.wordObj T ≫
            (α_ _ _ _).hom ≫ D.letter b ◁ (((d.adjoint X.incl ≫ X.incl) ▷ D.wordObj T) ≫
              (powerCable s X.n T).map) ≫ D.letter b ◁ D.wordObj T ◁ d.adjoint X.incl ≫
            (α_ _ _ _).inv := by monoidal
      _ = X.incl ▷ (D.letter b ⊗ D.wordObj T) ≫ (α_ _ _ _).inv ≫ (s.powerPassage b X.n).map ▷ D.wordObj T ≫
            (α_ _ _ _).hom ≫ D.letter b ◁ ((powerCable s X.n T).map ≫
              (D.wordObj T ◁ (d.adjoint X.incl ≫ X.incl))) ≫ D.letter b ◁ D.wordObj T ◁ d.adjoint X.incl ≫
            (α_ _ _ _).inv := by rw [hc]
      _ = X.incl ▷ (D.letter b ⊗ D.wordObj T) ≫ ((α_ _ _ _).inv ≫ (s.powerPassage b X.n).map ▷ D.wordObj T ≫
            (α_ _ _ _).hom ≫ D.letter b ◁ (powerCable s X.n T).map ≫ (α_ _ _ _).inv) ≫
            (D.letter b ⊗ D.wordObj T) ◁ (d.adjoint X.incl ≫ X.incl ≫ d.adjoint X.incl) := by monoidal
      _ = _ := by rw [ii]; rfl

/-- **(Section 15)**: a state of a word passed literally by the chain is passed literally by the lift. -/
theorem lift_transparent {T : List Bool} {v : 𝟙_ C ⟶ D.wordObj T}
    (h : (D.cablePassage s.letterPassage T).Transparent v) : (X.wordPassage T).Transparent v := by
  unfold Passage.Transparent
  rw [X.liftWord_map T]
  exact Passage.transparent_compress X.incl X.incl_iso _ (powerCable_transparent s h X.n)

/-- The power passages of a probe side are actual. -/
theorem powerPassage_actual (b : Bool) : ∀ n, (s.powerPassage b n).map ∈ act.actual
  | 0 => by
    have := act.adjoint_mem (act.rightUnitor_mem (D.letter b))
    simp only [adjoint_rightUnitor_hom] at this
    exact act.comp_mem (act.leftUnitor_mem _) this
  | n + 1 => by
    have hl : (s.letterPassage b).map ∈ act.actual := by
      cases b
      · exact s.toW_actual
      · exact s.toWd_actual
    have hi := act.adjoint_mem (act.associator_mem s.probe.obj (D.letter b) (s.power n))
    simp only [adjoint_associator_hom] at hi
    exact act.comp_mem (act.associator_mem _ _ _) (act.comp_mem
      (act.whiskerLeft_mem _ (powerPassage_actual b n)) (act.comp_mem hi
        (act.comp_mem (act.whiskerRight_mem _ hl) (act.associator_mem _ _ _))))

/-- The letter passages of a lift are actual. -/
theorem letterPassage_actual (b : Bool) : (X.letterPassage b).map ∈ act.actual :=
  act.comp_mem (act.whiskerRight_mem _ X.incl_actual) (act.comp_mem (powerPassage_actual b X.n)
    (act.whiskerLeft_mem _ (act.adjoint_mem X.incl_actual)))

end TotalZeroLift

end SymPlGH.Evaluation.Odd.Detectors
