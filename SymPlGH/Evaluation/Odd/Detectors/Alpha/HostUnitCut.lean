module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.NestedCupCut
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCode

/-!
# The realized unit of the host is the uncut unit followed by the cut of its letters (Section 15)

Lemma 15.16 (the unit of the probe goes to a positive multiple of the coevaluation of `M_b` with the unit
of `M_b M_bᵛ` inserted, and so do the tensors of units on the words of these realisations).

On a lawful family of probes realized by their units in `Wᵛ W Wᵛ W` (`ChainData.UnitRealization`), over the alphabet of
the lifts of Lemma 15.16:

* `unitPowCut`, `powCut`: the tensor power of the uncut realized units and the tensor power of the cuts of their letters
  `W`; `unitPow_powIncl`: the realized tensor of units of `Pⁿ` is the first followed by the second; `powCut_idem`,
  `powCut_actual`;
* `lstate_lincl_lift`: the realized state of a lift letter is the realized tensor of units of its power;
* `realize_liftHostUnit₀`: **the realized unscaled unit of the host** is the tensor of the uncut powers followed by
  the tensor of the cuts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

section Generic

variable {A A' E : C}

/-- Conjugating a tensor product of idempotents by an isomorphism gives an idempotent. -/
theorem conj_tensor₂_idem (e : E ≅ A ⊗ A') {c : A ⟶ A} {c' : A' ⟶ A'} (hc : c ≫ c = c) (hc' : c' ≫ c' = c') :
    (e.hom ≫ (c ⊗ₘ c') ≫ e.inv) ≫ (e.hom ≫ (c ⊗ₘ c') ≫ e.inv) = e.hom ≫ (c ⊗ₘ c') ≫ e.inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (c ⊗ₘ c'), tensorHom_comp_tensorHom, hc, hc']

/-- Conjugating a tensor product of actual maps by an actual isomorphism gives an actual map. -/
theorem conj_tensor₂_actual (e : E ≅ A ⊗ A') (he : e.hom ∈ act.actual) (he' : e.inv ∈ act.actual) {c : A ⟶ A}
    {c' : A' ⟶ A'} (hc : c ∈ act.actual) (hc' : c' ∈ act.actual) : e.hom ≫ (c ⊗ₘ c') ≫ e.inv ∈ act.actual := by
  refine act.comp_mem he (act.comp_mem ?_ he')
  rw [MonoidalCategory.tensorHom_def]
  exact act.comp_mem (act.whiskerRight_mem _ hc) (act.whiskerLeft_mem _ hc')

/-- A state followed by a map, tensored with a state followed by a map, then compared: the tensor of the states
compared, followed by the compared tensor of the maps. -/
theorem tensor_states_cut (e : E ≅ A ⊗ A') (a : 𝟙_ C ⟶ A) (a' : 𝟙_ C ⟶ A') (c : A ⟶ A) (c' : A' ⟶ A') :
    (λ_ (𝟙_ C)).inv ≫ ((a ≫ c) ⊗ₘ (a' ≫ c')) ≫ e.inv =
      ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ a') ≫ e.inv) ≫ (e.hom ≫ (c ⊗ₘ c') ≫ e.inv) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (a ⊗ₘ a'), tensorHom_comp_tensorHom]

end Generic

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (U : ∀ b, D.UnitRealization (S b))

/-- **The tensor power of the uncut realized units.** -/
def unitPowCut (b : Pk) : ∀ n, 𝟙_ C ⟶ D.wordObj (pw (U b).toReal.word n)
  | 0 => 𝟙 _
  | n + 1 => (λ_ (𝟙_ C)).inv ≫ (((U b).κ • D.nestedCup (𝟙 _)) ⊗ₘ unitPowCut b n) ≫ (D.appendIso _ _).inv

/-- **The tensor power of the cuts of the letters `W` by the position of the realized unit.** -/
def powCut (b : Pk) : ∀ n, D.wordObj (pw (U b).toReal.word n) ⟶ D.wordObj (pw (U b).toReal.word n)
  | 0 => 𝟙 _
  | n + 1 => (D.appendIso _ _).hom ≫ (D.cutPair (U b).pos ⊗ₘ powCut b n) ≫ (D.appendIso _ _).inv

/-- **The realized tensor of units of a power of a probe is the tensor power of the uncut units followed by the
tensor power of the cuts.** -/
theorem unitPow_powIncl (b : Pk) : ∀ n,
    (S b).unitPow n ≫ powIncl (fun k => (U k).toReal) b n = unitPowCut U b n ≫ powCut U b n
  | 0 => by
    change 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)
    rfl
  | n + 1 => by
    have hu : (S b).probe.unit ≫ (U b).incl = ((U b).κ • D.nestedCup (𝟙 _)) ≫ D.cutPair (U b).pos := by
      rw [(U b).unit_eq, D.nestedCup_eq_cut, Linear.smul_comp]
    change ((λ_ (𝟙_ C)).inv ≫ ((S b).probe.unit ⊗ₘ (S b).unitPow n)) ≫
        (((U b).incl ⊗ₘ powIncl (fun k => (U k).toReal) b n) ≫ (D.appendIso _ _).inv) =
      ((λ_ (𝟙_ C)).inv ≫ (((U b).κ • D.nestedCup (𝟙 _)) ⊗ₘ unitPowCut U b n) ≫ (D.appendIso _ _).inv) ≫
        ((D.appendIso _ _).hom ≫ (D.cutPair (U b).pos ⊗ₘ powCut U b n) ≫ (D.appendIso _ _).inv)
    rw [← tensor_states_cut, ← hu, ← unitPow_powIncl b n]
    simp only [Category.assoc]
    rw [← Category.assoc ((S b).probe.unit ⊗ₘ _), tensorHom_comp_tensorHom]

/-- The power cuts of idempotent positions are idempotent. -/
theorem powCut_idem (hpos : ∀ b, (U b).pos ≫ (U b).pos = (U b).pos) (b : Pk) :
    ∀ n, powCut U b n ≫ powCut U b n = powCut U b n
  | 0 => Category.id_comp _
  | n + 1 => conj_tensor₂_idem (D.appendIso _ _) (D.cutPair_idem (hpos b)) (powCut_idem hpos b n)

/-- The power cuts of actual positions are actual. -/
theorem powCut_actual (hpos : ∀ b, (U b).pos ∈ act.actual) (b : Pk) : ∀ n, powCut U b n ∈ act.actual
  | 0 => act.id_mem _
  | n + 1 => conj_tensor₂_actual (D.appendIso _ _) (D.appendIso_hom_actual _ _) (D.appendIso_inv_actual _ _)
      (D.cutPair_actual (hpos b)) (powCut_actual hpos b n)

section Host

variable (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {side : Bool → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)

include fix in
/-- **The realized state of a lift letter is the realized tensor of units of its power.** -/
theorem lstate_lincl_lift (x : Bool) :
    lstate X (.inr (.inr x)) ≫ lincl (fun k => (U k).toReal) X (.inr (.inr x)) =
      (S (side x)).unitPow (X x).n ≫ powIncl (fun k => (U k).toReal) (side x) (X x).n := by
  change ((S (side x)).unitPow (X x).n ≫ d.adjoint (X x).incl) ≫
      ((X x).incl ≫ powIncl (fun k => (U k).toReal) (side x) (X x).n) = _
  rw [Category.assoc, ← Category.assoc (d.adjoint (X x).incl), ← Category.assoc]
  exact congrArg (· ≫ _) (fix x)

variable (hut : ∀ a b, (D.probeWordPassage (S a) ((U b).toReal).word).Transparent
    ((S b).probe.unit ≫ ((U b).toReal).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (V : ∀ x, LiftVacuum X x)
  (symm : LiftSymm (fun k => (U k).toReal) X)

/-- **The realized unscaled unit of the host is the tensor of the uncut powers of the realized units followed by the
tensor of the cuts of their letters** (Section 15). -/
theorem realize_liftHostUnit₀ :
    (liftAlphabet (fun k => (U k).toReal) ru X hru fix).realize
        (liftHostUnit₀ (fun k => (U k).toReal) ru X hru fix hut law V symm).hom =
      ((λ_ (𝟙_ C)).inv ≫ (unitPowCut U (side true) (X true).n ⊗ₘ unitPowCut U (side false) (X false).n) ≫
          (D.appendIso _ _).inv) ≫
        ((D.appendIso _ _).hom ≫ (powCut U (side true) (X true).n ⊗ₘ powCut U (side false) (X false).n) ≫
          (D.appendIso _ _).inv) := by
  rw [← tensor_states_cut, ← unitPow_powIncl, ← unitPow_powIncl, ← lstate_lincl_lift U X fix,
    ← lstate_lincl_lift U X fix]
  change d.adjoint (𝟙 (𝟙_ C)) ≫ ((λ_ (𝟙_ C)).inv ≫ (((S (side true)).probe.unit ≫ d.adjoint (V true).ι) ⊗ₘ
      ((S (side false)).probe.unit ≫ d.adjoint (V false).ι))) ≫
      ((lincl (fun k => (U k).toReal) X (.inr (.inr true)) ⊗ₘ lincl (fun k => (U k).toReal) X (.inr (.inr false))) ≫
        (D.appendIso _ _).inv) = _
  rw [(V true).unit, (V false).unit, d.adjoint_id, Category.id_comp]
  simp only [Category.assoc]
  erw [← Category.assoc (_ ⊗ₘ _) (_ ⊗ₘ _), tensorHom_comp_tensorHom]
  rfl

end Host

/-! ### The uncut powers are passed literally -/

section Transparent

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]

/-- **A compared tensor of literally passed states is passed literally by the cable through the joined word.** -/
theorem transparent_append {X : C} (q : ∀ b, Passage d X (D.letter b)) {T T' : List Bool} {a : 𝟙_ C ⟶ D.wordObj T}
    {a' : 𝟙_ C ⟶ D.wordObj T'} (ha : (D.cablePassage q T).Transparent a)
    (ha' : (D.cablePassage q T').Transparent a') :
    (D.cablePassage q (T ++ T')).Transparent ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ a') ≫ (D.appendIso T T').inv) := by
  have h := (Passage.Relates.inv (D.relates_append q T T')).transparent (Passage.transparent_cable ha ha')
  simpa only [Category.assoc] using h

variable (U : ∀ b, D.UnitRealization (S b))

/-- **The tensor power of the uncut realized units is passed literally by every total-zero lift of a probe with
genuine mates** (Section 15). -/
theorem unitPowCut_transparent {s : D.ProbeSide} (hmate : CupPasses D.cup s.toW s.toWd) (Z : TotalZeroLift s)
    (b : Pk) : ∀ n, (Z.wordPassage (pw (U b).toReal.word n)).Transparent (unitPowCut U b n)
  | 0 => by
    change (Passage.throughUnit (d := d) Z.range).Transparent (𝟙 (𝟙_ C))
    unfold Passage.Transparent Passage.throughUnit
    simp
  | n + 1 => transparent_append Z.letterPassage
      (Passage.transparent_smul _ (ChainData.nestedCup_one_lift_transparent hmate Z))
      (unitPowCut_transparent hmate Z b n)

end Transparent

end SymPlGH.Evaluation.Odd.Detectors.Alpha
