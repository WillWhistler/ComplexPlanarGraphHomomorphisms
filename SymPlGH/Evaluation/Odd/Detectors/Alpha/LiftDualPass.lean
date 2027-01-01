module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftDuals
public import SymPlGH.Evaluation.Odd.Detectors.WordDensity

/-!
# The cups and caps of the lifts pass every object (Sections 44 and 15)

Section 44 (the conjugate passages and their cups and caps are the restricted
genuine mates of Lemma 15.16) and Section 15.

The cup of a lift detector `x` is passed literally by the passage of `x ⊗ x` through every word
(`liftCup_pass_word`), and so is its cap (`liftCap_pass_word`). The argument:

* the Frobenius cup and cap of the probe pass literally through the passage of `P ⊗ P` through a word in
  `W`, `Wᵛ`, by the laws (Section 15) (`frobCup_flip`);
* hence so do the nested cups and caps of the chain word `Pⁿ` through the powers of the passage
  (`wcup_flip`, `wcapPow_flip`);
* the adjoint of the inclusion of the lift intertwines the passage of the power with that of the lift
  (`ObjNatural.compress`), so the cup and cap of the lift pass the passages of the lift through words in
  `W`, `Wᵛ`;
* compressing the carriers by the realizations of the letters, and cabling over the letters of a word,
  give every word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

namespace ObjNatural

/-- The inverse of an isomorphism natural for passing objects is natural in the reverse direction. -/
theorem inv {A B Z : C} {p : Passage d A Z} {q : Passage d B Z} {f : A ⟶ B} {g : B ⟶ A}
    (fg : f ≫ g = 𝟙 A) (gf : g ≫ f = 𝟙 B) (hf : ObjNatural p q f) : ObjNatural q p g := by
  unfold ObjNatural at *
  calc g ▷ Z ≫ p.map = g ▷ Z ≫ p.map ≫ Z ◁ (f ≫ g) := by rw [fg]; simp
    _ = g ▷ Z ≫ (p.map ≫ Z ◁ f) ≫ Z ◁ g := by simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = g ▷ Z ≫ (f ▷ Z ≫ q.map) ≫ Z ◁ g := by rw [← hf]
    _ = q.map ≫ Z ◁ g := by
        rw [← Category.assoc, ← Category.assoc, ← comp_whiskerRight, gf, id_whiskerRight, Category.id_comp]

/-- A state from the unit passed through the unit carrier. -/
theorem unit_state {A : C} (g : 𝟙_ C ⟶ A ⊗ A) :
    ObjNatural (Passage.ofUnit (𝟙_ C)) ((Passage.throughUnit (d := d) A).tensorLeft (Passage.throughUnit A)) g := by
  unfold ObjNatural
  simp only [Passage.tensorLeft, Passage.throughUnit, Passage.ofUnit]
  monoidal

/-- A costate to the unit passed through the unit carrier. -/
theorem unit_costate {A : C} (g : A ⊗ A ⟶ 𝟙_ C) :
    ObjNatural ((Passage.throughUnit (d := d) A).tensorLeft (Passage.throughUnit A)) (Passage.ofUnit (𝟙_ C)) g := by
  unfold ObjNatural
  simp only [Passage.tensorLeft, Passage.throughUnit, Passage.ofUnit]
  monoidal

end ObjNatural

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Structure.Passage

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Detectors.LiftDagger

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

/-- Commutation with the range projection of `u` passes to the tensor of two passages. -/
theorem rule_tensorLeft {A B T L : C} (p : Passage d A T) (q : Passage d B T) (u : L ⟶ T)
    (rp : (A ◁ (d.adjoint u ≫ u)) ≫ p.map = p.map ≫ ((d.adjoint u ≫ u) ▷ A))
    (rq : (B ◁ (d.adjoint u ≫ u)) ≫ q.map = q.map ≫ ((d.adjoint u ≫ u) ▷ B)) :
    ((A ⊗ B) ◁ (d.adjoint u ≫ u)) ≫ (p.tensorLeft q).map =
      (p.tensorLeft q).map ≫ ((d.adjoint u ≫ u) ▷ (A ⊗ B)) := by
  simp only [tensorLeft]
  calc (A ⊗ B) ◁ (d.adjoint u ≫ u) ≫ (α_ A B T).hom ≫ A ◁ q.map ≫ (α_ A T B).inv ≫ p.map ▷ B ≫
        (α_ T A B).hom
      = (α_ A B T).hom ≫ A ◁ (B ◁ (d.adjoint u ≫ u) ≫ q.map) ≫ (α_ A T B).inv ≫ p.map ▷ B ≫
          (α_ T A B).hom := by monoidal
    _ = (α_ A B T).hom ≫ A ◁ q.map ≫ (α_ A T B).inv ≫ (A ◁ (d.adjoint u ≫ u) ≫ p.map) ▷ B ≫
          (α_ T A B).hom := by rw [rq]; monoidal
    _ = _ := by rw [rp]; monoidal

/-- The unit passage commutes with the range projection of `u`. -/
theorem rule_ofUnit {T L : C} (u : L ⟶ T) :
    (𝟙_ C ◁ (d.adjoint u ≫ u)) ≫ (ofUnit (d := d) T).map = (ofUnit (d := d) T).map ≫ ((d.adjoint u ≫ u) ▷ 𝟙_ C) := by
  simp only [ofUnit]; monoidal

/-- The unit passage restricted to the range of an isometry `u` is the unit passage. -/
theorem ofUnit_restrictCarrier_map {T L : C} (u : L ⟶ T) (iso : u ≫ d.adjoint u = 𝟙 L) :
    ((ofUnit (d := d) T).restrictCarrier u iso (rule_ofUnit u)).map = (ofUnit (d := d) L).map := by
  simp only [restrictCarrier, ofUnit, Category.assoc]
  rw [← rightUnitor_inv_naturality, leftUnitor_naturality_assoc, ← Category.assoc u, iso,
    Category.id_comp]

end SymPlGH.Evaluation.Odd.Structure.Passage

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger
  SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))

/-- The passage of the chain word `Pⁿ` through a carrier, factor after factor. -/
def wpowThrough {b : Pk} {Z : C} (c : Passage d (S b).probe.obj Z) :
    ∀ n, Passage d (aread (lobj X) (powWord (Ξ := Ξ) b n)) Z
  | 0 => Passage.ofUnit Z
  | n + 1 => c.tensorLeft (wpowThrough c n)

/-- The passage of the reversed chain word through a carrier, factor after factor. -/
def wrevThrough {b : Pk} {Z : C} (c : Passage d (S b).probe.obj Z) :
    ∀ n, Passage d (aread (lobj X) (revWord (Ξ := Ξ) b n)) Z
  | 0 => Passage.ofUnit Z
  | n + 1 => (wrevThrough c n).tensorLeft c

variable {b : Pk} {Z : C} (c : Passage d (S b).probe.obj Z)

/-- The chain cups are natural for the power passages when the probe cup is. -/
theorem wcup_flip (hc : ObjNatural (Passage.ofUnit Z) (c.tensorLeft c) (frobCup (S b).probe)) :
    ∀ n, ObjNatural (Passage.ofUnit Z) ((wpowThrough X c n).tensorLeft (wrevThrough X c n))
      (wcup (d := d) X b n).hom
  | 0 => ObjNatural.leftUnitor_inv (Passage.ofUnit Z)
  | n + 1 => by
    change ObjNatural _ _ (nestCup (frobCup (S b).probe) (wcup (d := d) X b n).hom)
    exact hc.comp ((ObjNatural.whiskerLeft c ((ObjNatural.leftUnitor_inv c).comp
      (ObjNatural.whiskerRight c (wcup_flip hc n)))).comp
      ((ObjNatural.whiskerLeft c (ObjNatural.associator _ _ c)).comp (ObjNatural.associator_inv c _ _)))

/-- The chain caps are natural for the power passages when the probe cap is. -/
theorem wcap_flip (hc : ObjNatural (c.tensorLeft c) (Passage.ofUnit Z) (frobCap (S b).probe)) :
    ∀ n, ObjNatural ((wrevThrough X c n).tensorLeft (wpowThrough X c n)) (Passage.ofUnit Z)
      (wcap (d := d) X b n).hom
  | 0 => ObjNatural.leftUnitor (Passage.ofUnit Z)
  | n + 1 => by
    change ObjNatural _ _ (nestCap (frobCap (S b).probe) (wcap (d := d) X b n).hom)
    exact (ObjNatural.associator _ c _).comp ((ObjNatural.whiskerLeft _ (ObjNatural.associator_inv c c _)).comp
      ((ObjNatural.whiskerLeft _ (ObjNatural.whiskerRight _ hc)).comp
        ((ObjNatural.whiskerLeft _ (ObjNatural.leftUnitor _)).comp (wcap_flip hc n))))

/-- The chain shifts are natural for the power passages. -/
theorem wshift_flip : ∀ n, ObjNatural ((wpowThrough X c n).tensorLeft c) (c.tensorLeft (wpowThrough X c n))
    (wshift X b n).hom.hom
  | 0 => (ObjNatural.leftUnitor c).comp (ObjNatural.rightUnitor_inv c)
  | n + 1 => (ObjNatural.associator c _ c).comp (ObjNatural.whiskerLeft c (wshift_flip n))

/-- The reversal isomorphisms are natural for the power passages. -/
theorem wrevIso_flip : ∀ n, ObjNatural (wrevThrough X c n) (wpowThrough X c n) (wrevIso X b n).hom.hom
  | 0 => ObjNatural.id _
  | n + 1 => (ObjNatural.whiskerRight c (wrevIso_flip n)).comp (wshift_flip X c n)

/-- The inverse reversal isomorphisms are natural for the power passages. -/
theorem wrevIso_flip_inv (n : ℕ) :
    ObjNatural (wpowThrough X c n) (wrevThrough X c n) (wrevIso X b n).inv.hom :=
  ObjNatural.inv (congrArg InducedCategory.Hom.hom (wrevIso X b n).hom_inv_id)
    (congrArg InducedCategory.Hom.hom (wrevIso X b n).inv_hom_id) (wrevIso_flip X c n)

/-- The powers of the chain cups are natural for the power passages when the probe cup is. -/
theorem wcupPow_flip (hc : ObjNatural (Passage.ofUnit Z) (c.tensorLeft c) (frobCup (S b).probe))
    (n : ℕ) : ObjNatural (Passage.ofUnit Z) ((wpowThrough X c n).tensorLeft (wpowThrough X c n))
      (wcupPow (d := d) X b n).hom :=
  (wcup_flip X c hc n).comp (ObjNatural.whiskerLeft _ (wrevIso_flip X c n))

/-- The powers of the chain caps are natural for the power passages when the probe cap is. -/
theorem wcapPow_flip (hc : ObjNatural (c.tensorLeft c) (Passage.ofUnit Z) (frobCap (S b).probe))
    (n : ℕ) : ObjNatural ((wpowThrough X c n).tensorLeft (wpowThrough X c n)) (Passage.ofUnit Z)
      (wcapPow (d := d) X b n).hom :=
  (ObjNatural.whiskerRight _ (wrevIso_flip_inv X c n)).comp (wcap_flip X c hc n)

/-- The power reading of the chain is natural between the power passages of the probe and of the
    chain word. -/
theorem powRead_flip : ∀ n, ObjNatural ((S b).powerThrough c n) (wpowThrough X c n) (powRead X b n)
  | 0 => ObjNatural.id _
  | n + 1 => ObjNatural.whiskerLeft c (powRead_flip n)

/-- The power cable of a probe side over `T` is the power passage through the cable passage. -/
theorem powerCable_map (s : D.ProbeSide) (T : List Bool) :
    ∀ n, (TotalZeroLift.powerCable s n T).map = (s.powerThrough (D.cablePassage s.letterPassage T) n).map
  | 0 => TotalZeroLift.powerCable_zero_map s T
  | n + 1 => (TotalZeroLift.powerCable_succ_map s n T).trans
      (tensorLeft_map_congr _ (powerCable_map s T n))

/-! ### The cups and caps of the lifts -/

/-- The laws of Section 15 for the probe of each side. -/
theorem side_laws (D : ChainData d act) : ∀ b, SideLaws (D.side b)
  | false => leftSide_laws D
  | true => rightSide_laws D

section Lifts

variable (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent
    ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

/-- The adjoint of the inclusion of a lift intertwines the passage of its chain word through a word in
`W`, `Wᵛ` with the passage of the lift. -/
theorem liftIncl_adj_flip (x : Ξ) (T : List Bool) :
    ObjNatural (wpowThrough X (D.cablePassage (S (side x)).letterPassage T) (X x).n)
      ((X x).wordPassage T) (d.adjoint (powRead X (side x) (X x).n) ≫ d.adjoint (X x).incl) :=
  (powRead_flip X _ _).adjoint.comp
    ((ObjNatural.compress (TotalZeroLift.powerCable (S (side x)) (X x).n T) (X x).incl
      (X x).incl_iso ((X x).proj_comm_powerCable T)).congr (powerCable_map _ T _)
        ((X x).liftWord_map T).symm)

/-- The lift inclusions are natural from the word passages to the power passages. -/
theorem liftIncl_flip (x : Ξ) (T : List Bool) :
    ObjNatural ((X x).wordPassage T)
      (wpowThrough X (D.cablePassage (S (side x)).letterPassage T) (X x).n)
      ((X x).incl ≫ powRead X (side x) (X x).n) := by
  have h := ((ObjNatural.compress (TotalZeroLift.powerCable (S (side x)) (X x).n T) (X x).incl
      (X x).incl_iso ((X x).proj_comm_powerCable T)).congr (powerCable_map _ T _)
        ((X x).liftWord_map T).symm).adjoint
  rw [adjoint_adjoint'] at h
  exact h.comp (powRead_flip X _ _)

/-- **The cup of a lift passes the passages of the lift through every word in `W`, `Wᵛ`.** -/
theorem liftCup_flip_word (x : Ξ) (T : List Bool) :
    ObjNatural (Passage.ofUnit (D.wordObj T)) (((X x).wordPassage T).tensorLeft ((X x).wordPassage T))
      (liftCup (d := d) X x).hom := by
  have hc := frobCup_flip (S (side x)).probe _ (word_mul (ChainData.FamilyLaws.laws (side x)) T)
    (word_unit (ChainData.FamilyLaws.laws (side x)) T)
  change ObjNatural _ _ ((wcupPow (d := d) X (side x) (X x).n).hom ≫
    (d.adjoint ((X x).incl ≫ powRead X (side x) (X x).n) ⊗ₘ
      d.adjoint ((X x).incl ≫ powRead X (side x) (X x).n)))
  rw [adjoint_comp']
  exact (wcupPow_flip X _ hc _).comp (ObjNatural.tensor (liftIncl_adj_flip X x T) (liftIncl_adj_flip X x T))

/-- **The cap of a lift passes the passages of the lift through every word in `W`, `Wᵛ`.** -/
theorem liftCap_flip_word (x : Ξ) (T : List Bool) :
    ObjNatural (((X x).wordPassage T).tensorLeft ((X x).wordPassage T)) (Passage.ofUnit (D.wordObj T))
      (liftCap (d := d) X x).hom := by
  have hc := frobCap_flip (S (side x)).probe _ (word_mul (ChainData.FamilyLaws.laws (side x)) T)
    (word_unit (ChainData.FamilyLaws.laws (side x)) T)
  change ObjNatural _ _ ((((X x).incl ≫ powRead X (side x) (X x).n) ⊗ₘ
    ((X x).incl ≫ powRead X (side x) (X x).n)) ≫ (wcapPow (d := d) X (side x) (X x).n).hom)
  exact (ObjNatural.tensor (liftIncl_flip X x T) (liftIncl_flip X x T)).comp (wcapPow_flip X _ hc _)

/-- The lift cups are natural for the letter passages. -/
theorem liftCup_flip_letter (x : Ξ) (l : Bool ⊕ (Pk ⊕ Ξ)) :
    ObjNatural (Passage.ofUnit (lobj X l))
      (((liftFamily real ru X hru fix hut law).letters x l).tensorLeft
        ((liftFamily real ru X hru fix hut law).letters x l)) (liftCup (d := d) X x).hom :=
  (ObjNatural.restrictCarrier (lincl real X l) ((liftAlphabet real ru X hru fix).ι_iso l)
    (Passage.rule_ofUnit _) (Passage.rule_tensorLeft _ _ _ ((liftFamily real ru X hru fix hut law).rule x l)
      ((liftFamily real ru X hru fix hut law).rule x l)) (liftCup_flip_word X x (lword real X l))).congr
    (Passage.ofUnit_restrictCarrier_map _ _) (Passage.restrictCarrier_tensorLeft _ _ _ _ ((liftFamily real ru X hru fix hut law).rule x l)
      ((liftFamily real ru X hru fix hut law).rule x l) _)

/-- The lift caps are natural for the letter passages. -/
theorem liftCap_flip_letter (x : Ξ) (l : Bool ⊕ (Pk ⊕ Ξ)) :
    ObjNatural (((liftFamily real ru X hru fix hut law).letters x l).tensorLeft
        ((liftFamily real ru X hru fix hut law).letters x l)) (Passage.ofUnit (lobj X l))
      (liftCap (d := d) X x).hom :=
  (ObjNatural.restrictCarrier (lincl real X l) ((liftAlphabet real ru X hru fix).ι_iso l)
    (Passage.rule_tensorLeft _ _ _ ((liftFamily real ru X hru fix hut law).rule x l)
      ((liftFamily real ru X hru fix hut law).rule x l)) (Passage.rule_ofUnit _)
      (liftCap_flip_word X x (lword real X l))).congr
    (Passage.restrictCarrier_tensorLeft _ _ _ _ ((liftFamily real ru X hru fix hut law).rule x l)
      ((liftFamily real ru X hru fix hut law).rule x l) _) (Passage.ofUnit_restrictCarrier_map _ _)

/-- **The cup of a lift passes every word of the ambient literally** (Section 44). -/
theorem liftCup_pass_word (x : Ξ) : ∀ v : FreeMonoidalCategory (Bool ⊕ (Pk ⊕ Ξ)),
    ObjNatural (Passage.ofUnit (aread (lobj X) v))
      ((((liftFamily real ru X hru fix hut law).letters x).word v).tensorLeft
        (((liftFamily real ru X hru fix hut law).letters x).word v)) (liftCup (d := d) X x).hom
  | .of l => liftCup_flip_letter X real ru hru fix hut law x l
  | .unit => ObjNatural.unit_state _
  | .tensor A B => (ObjNatural.cable (liftCup_pass_word x A) (liftCup_pass_word x B)).congr
      (ofUnit_cable_map _ _) (tensorLeft_cable_map _ _ _ _).symm

/-- **The cap of a lift passes every word of the ambient literally** (Section 44). -/
theorem liftCap_pass_word (x : Ξ) : ∀ v : FreeMonoidalCategory (Bool ⊕ (Pk ⊕ Ξ)),
    ObjNatural ((((liftFamily real ru X hru fix hut law).letters x).word v).tensorLeft
        (((liftFamily real ru X hru fix hut law).letters x).word v)) (Passage.ofUnit (aread (lobj X) v))
      (liftCap (d := d) X x).hom
  | .of l => liftCap_flip_letter X real ru hru fix hut law x l
  | .unit => ObjNatural.unit_costate _
  | .tensor A B => (ObjNatural.cable (liftCap_pass_word x A) (liftCap_pass_word x B)).congr
      (tensorLeft_cable_map _ _ _ _).symm (ofUnit_cable_map _ _)

end Lifts

end SymPlGH.Evaluation.Odd.Detectors.Alpha
