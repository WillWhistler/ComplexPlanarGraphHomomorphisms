module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.NestedCup
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.HostUnitCut
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPassages
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.ChainPass
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftVacua
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedCoherence

/-!
# The pins of the points read at positions: the caps of `W Wᵛ` cut in the middle (Section 15)

Lemma 15.16 (every full chain passes the realized unit literally, by the genuine mates and the
positions of Section 15, which permit every cut `b`), Section 15 (the pins of the points of positive rank in
a word of `V` and `Vᵛ`; `End(V) = V ⊗ Vᵛ`, the left action of the positions).

On a chain datum `D`:

* `ChainData.pinCap z`: **the adjoint cap of `W Wᵛ` cut in the middle by an endomorphism `z` of the unit**, as a state
  of the word `W Wᵛ`; at a product of positions `z_c = z^L_l z^R_r` it is the pin of the point pair read at the position
  pair `c`;
* `ChainData.pinWordList zs`, `ChainData.pinCaps zs`: the word `(W Wᵛ)^n` of a list of cuts and the tensor product of
  the cut caps on it;
* `pinCap_transparent`, `pinCaps_transparent`: **every probe with genuine mates commuting with the cuts passes the cut
  caps literally**; `pinCaps_lift_transparent`: so does every total-zero lift of it;

over the realized alphabet of the lift detectors (`Detectors.Alpha`):

* `realWireState w v`: a state `v` of the realization word of a word `w` of the letters `W`, `Wᵛ`, as a state of `w`;
* `liftStrand_realWireState_transparent`: **the strand of a lift passes `realWireState w v` literally when the lift
  passes `v` literally** (the transfer of naturality along the realization, `Realized.relates_of_realize`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Detectors.Alpha

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- **The adjoint cap of `W Wᵛ` cut in the middle by `z`**, as a state of the word `W Wᵛ`. -/
def pinCap (z : 𝟙_ C ⟶ 𝟙_ C) : 𝟙_ C ⟶ D.wordObj [false, true] :=
  d.adjoint D.cap ≫ (D.W ◁ unitLeft z D.Wd) ≫ (D.W ◁ (ρ_ D.Wd).inv)

/-- The word `(W Wᵛ)^n` of a list of `n` cuts. -/
def pinWordList : List (𝟙_ C ⟶ 𝟙_ C) → List Bool
  | [] => []
  | _ :: zs => false :: true :: pinWordList zs

/-- **The tensor product of the cut caps of a list of cuts** on the word `(W Wᵛ)^n`. -/
def pinCaps : (zs : List (𝟙_ C ⟶ 𝟙_ C)) → (𝟙_ C ⟶ D.wordObj (pinWordList zs))
  | [] => 𝟙 _
  | z :: zs => (λ_ (𝟙_ C)).inv ≫ (D.pinCap z ⊗ₘ pinCaps zs) ≫ (D.appendIso [false, true] (pinWordList zs)).inv

variable {D}

/-- **A probe with genuine mates commuting with `z` passes the adjoint cap cut in the middle by `z` literally.** -/
theorem pinCap_transparent (s : D.ProbeSide) (hmate : CupPasses D.cup s.toW s.toWd) {z : 𝟙_ C ⟶ 𝟙_ C}
    (hz : UnitCommutes z s.probe.obj) :
    (D.probeWordPassage s [false, true]).Transparent (D.pinCap z) := by
  have hcap : ((s.letterPassage false).cable (s.letterPassage true)).Transparent (d.adjoint D.cap) :=
    cap_transparent_of_mate s hmate
  have hcut : (s.letterPassage true).Relates (s.letterPassage true) (unitLeft z D.Wd) :=
    relates_unitLeft (s.letterPassage true) hz
  have h1 := Passage.relates_cable_right (s.letterPassage false) hcut
  have h2 := Passage.relates_cable_right (s.letterPassage false) (relates_unit_right (s.letterPassage true))
  exact (h1.comp h2).transparent hcap

/-- **A probe with genuine mates commuting with every cut of a list passes the tensor product of the cut caps
literally.** -/
theorem pinCaps_transparent (s : D.ProbeSide) (hmate : CupPasses D.cup s.toW s.toWd) :
    ∀ (zs : List (𝟙_ C ⟶ 𝟙_ C)), (∀ z ∈ zs, UnitCommutes z s.probe.obj) →
      (D.probeWordPassage s (pinWordList zs)).Transparent (D.pinCaps zs)
  | [], _ => by
    change (Passage.throughUnit (d := d) s.probe.obj).Transparent (𝟙 (𝟙_ C))
    unfold Passage.Transparent Passage.throughUnit
    simp
  | z :: zs, hz => transparent_append s.letterPassage
      (pinCap_transparent s hmate (hz z List.mem_cons_self))
      (pinCaps_transparent s hmate zs fun z' hz' => hz z' (List.mem_cons_of_mem z hz'))

/-- **Every total-zero lift of a probe with genuine mates commuting with the cuts passes the tensor product of the cut
caps literally** (Section 15). -/
theorem pinCaps_lift_transparent {s : D.ProbeSide} (hmate : CupPasses D.cup s.toW s.toWd) (X : TotalZeroLift s)
    (zs : List (𝟙_ C ⟶ 𝟙_ C)) (hz : ∀ z ∈ zs, UnitCommutes z s.probe.obj) :
    (X.wordPassage (pinWordList zs)).Transparent (D.pinCaps zs) :=
  X.lift_transparent (pinCaps_transparent s hmate zs hz)

/-- **A product of two endomorphisms of the unit commuting with an object commutes with it**; at the positions of a
family of probe sides this gives the cut by a position pair `z^L_l z^R_r`. -/
theorem unitCommutes_pos {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] (p : Pk) (l : Fin D.hL)
    (r : Fin D.hR) : UnitCommutes (D.zL l ≫ D.zR r) (S p).probe.obj :=
  unitCommutes_comp ((FamilyLaws.positions (S := S) p).1 l) ((FamilyLaws.positions (S := S) p).2 r)

end SymPlGH.Evaluation.Odd.Chains.ChainData

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors

universe u' v'

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

/-- **A state of the realization word of a word of the letters `W`, `Wᵛ`, as a state of the word.** -/
def realWireState (w : AWords (lobj X)) (v : 𝟙_ C ⟶ D.wordObj ((liftAlphabet real ru X hru fix).rword w)) :
    𝟙_ (AWords (lobj X)) ⟶ w :=
  InducedCategory.homMk (v ≫ d.adjoint ((liftAlphabet real ru X hru fix).rincl w))

include hut law in
/-- **The strand of a lift passes a state of a word of the letters `W`, `Wᵛ` literally when the lift passes its
realization literally** (Section 15). -/
theorem liftStrand_realWireState_transparent (x : Ξ) (w : AWords (lobj X))
    (hw : AllLetters (fun l : Bool ⊕ (Pk ⊕ Ξ) => l.isLeft = true) w)
    (v : 𝟙_ C ⟶ D.wordObj ((liftAlphabet real ru X hru fix).rword w))
    (hv : ((X x).wordPassage ((liftAlphabet real ru X hru fix).rword w)).Transparent v) :
    (ρ_ (liftStrand real ru X hru fix hut law x).obj).inv ≫
        ((liftStrand real ru X hru fix hut law x).obj ◁ realWireState real ru X hru fix w v) ≫
        (liftStrand real ru X hru fix hut law x).pass w =
      (λ_ (liftStrand real ru X hru fix hut law x).obj).inv ≫
        (realWireState real ru X hru fix w v ▷ (liftStrand real ru X hru fix hut law x).obj) := by
  have hr : (liftAlphabet real ru X hru fix).realize (realWireState real ru X hru fix w v).hom = v := by
    have hp := (liftAlphabet real ru X hru fix).rproj_eq_id
      (liftAlphabet_ι_coiso_of_isLeft real ru X hru fix) w hw
    change d.adjoint (𝟙 (𝟙_ C)) ≫ (v ≫ d.adjoint ((liftAlphabet real ru X hru fix).rincl w)) ≫
      (liftAlphabet real ru X hru fix).rincl w = v
    rw [d.adjoint_id, Category.id_comp, Category.assoc]
    exact (congrArg (v ≫ ·) hp).trans (Category.comp_id v)
  have hn : WordNatural (X x).wordPassage
      ((liftAlphabet real ru X hru fix).realize (realWireState real ru X hru fix w v).hom) := by
    rw [hr]
    exact wordNatural_of_transparent (X x).letterPassage v hv
  have sq : ((liftStrand real ru X hru fix hut law x).obj ◁ realWireState real ru X hru fix w v) ≫
        (liftStrand real ru X hru fix hut law x).pass w =
      (liftStrand real ru X hru fix hut law x).pass (𝟙_ (AWords (lobj X))) ≫
        (realWireState real ru X hru fix w v ▷ (liftStrand real ru X hru fix hut law x).obj) :=
    InducedCategory.hom_ext ((liftAlphabet real ru X hru fix).relates_of_realize
      ((liftFamily real ru X hru fix hut law).rule x) (realWireState real ru X hru fix w v).hom hn)
  rw [sq, (liftStrand real ru X hru fix hut law x).unit, Category.assoc, Iso.inv_hom_id_assoc]

end SymPlGH.Evaluation.Odd.Detectors.Alpha
