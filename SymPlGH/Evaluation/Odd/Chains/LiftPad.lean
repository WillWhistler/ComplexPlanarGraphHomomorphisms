module

public import SymPlGH.Evaluation.Odd.Chains.ChainPad
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.CupFlip
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftCrossCompress
public import SymPlGH.Evaluation.Odd.Detectors.PassNatural

/-!
# Crossings of ranges natural through the wire, and the square of a probe on a pad (Section 15)

See Lemma 15.16 and its proof: a map of words carrying the product state to the product state is natural for
every neutral detector; the passage of `X` through a physical word intertwines every other probe's passage with its
induced crossing on that probe, and may be restricted to total-zero ranges; both sides intertwine the passage
through `W`; and on a tensor product the left changes are applied from left to right.

* `objNatural_of_passNatural`: a passage `G` of `E` through `A` whose cabled passages through `A ⊗ Z` and `Z ⊗ A` are
  intertwined by the passage of `A` through `Z` is natural for the passages of `E ⊗ A` and `A ⊗ E` through `Z` (the
  converse of `passNatural_of_objNatural`);
* `objNatural_extend`: a crossing of the range of an isometry with `Q`, natural for the restricted passage of the
  range, extended by the isometry is natural for the passage of the ambient;
* `ofUnit_pad`: the passage of the unit through a pad; `padPow`, `powGauge` (`powGauge_iso`), `powChi`,
  `powerPassage_pad`: **the passage of a power `Pⁿ` of a probe through a pad**, from the pad form of the passage of the
  probe, with the tensor power of the gauge and the cabled pad factors;
* for the detector family of total-zero lifts (`Alpha.liftFamily`): `Alpha.liftLetters_inl_map`, the letter of a lift
  at a wire is the passage of the lift through the wire; `Alpha.liftLetter_objNatural`: **the passage of a lift
  through a probe is natural through the wire** (Lemma 15.16 applied to the passage of the realized probe through `W`,
  which carries the product of its unit and the seed to the product); `Alpha.liftLetterPow_objNatural`: the same
  for the passage extended to the power of the probe by the inclusion of the lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A passage natural in the passed slot is natural for the passages through the letter**: if the passage `p` of
`A` through `Z` intertwines the cabled passages of `E` through `A ⊗ Z` and `Z ⊗ A`, the passage `G` of `E` through `A`
intertwines the passages of `E ⊗ A` and `A ⊗ E` through `Z`. -/
theorem objNatural_of_passNatural {E A Z : C} (q : Passage d E Z) (p : Passage d A Z) (G : Passage d E A)
    (h : PassNatural (G.cable q) (q.cable G) p.map) :
    ObjNatural (q.tensorLeft p) (p.tensorLeft q) G.map := by
  unfold PassNatural at h
  unfold ObjNatural
  have e := congrArg (fun f => (α_ E A Z).hom ≫ f ≫ (α_ Z A E).hom) h
  simp only [Passage.cable, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc] at e
  simp only [Passage.tensorLeft, Category.assoc]
  exact e.symm

/-- **A crossing of a range natural for its restricted passage extends to the ambient**: if the crossing `L` of the
range of an isometry `i` with `Q` is natural for the restriction of the passage `Pw` of the ambient and for the passage
`S` of `Q`, then `(i^* ⊗ 1) L (1 ⊗ i)` is natural for `Pw` and `S`. -/
theorem objNatural_extend {X P' Q W : C} (Pw : Passage d P' W) (S : Passage d Q W) {i : X ⟶ P'}
    (hi : i ≫ d.adjoint i = 𝟙 X)
    (hpass : ((d.adjoint i ≫ i) ▷ W) ≫ Pw.map = Pw.map ≫ (W ◁ (d.adjoint i ≫ i)))
    {L : X ⊗ Q ⟶ Q ⊗ X} (hL : ObjNatural ((Pw.restrict i hi hpass).tensorLeft S)
      (S.tensorLeft (Pw.restrict i hi hpass)) L) :
    ObjNatural (Pw.tensorLeft S) (S.tensorLeft Pw) ((d.adjoint i ▷ Q) ≫ L ≫ (Q ◁ i)) := by
  have h1 := ObjNatural.compress Pw i hi hpass
  have h2 : ObjNatural (Pw.restrict i hi hpass) Pw i := by
    have h := h1.adjoint
    rwa [d.adjoint_adjoint] at h
  exact (ObjNatural.whiskerRight S h1).comp (hL.comp (ObjNatural.whiskerLeft S h2))

/-- **The passage of the unit through a pad**: the unitors. -/
theorem ofUnit_pad {W E : C} (j : E ⟶ W) :
    (𝟙_ C ◁ j) ≫ (Passage.ofUnit (d := d) W).map =
      (d.adjoint (𝟙 (𝟙_ C)) ▷ E) ≫ ((λ_ E).hom ≫ (ρ_ E).inv) ≫ (j ▷ 𝟙_ C) := by
  simp only [Passage.ofUnit, d.adjoint_id, id_whiskerRight, Category.id_comp, Category.assoc]
  rw [← Category.assoc, leftUnitor_naturality, Category.assoc, rightUnitor_inv_naturality]

section Powers

variable {act : ActualClass d} {D : ChainData d act} (s : D.ProbeSide) {E D₁ : C}

/-- The powers `D₁ⁿ` of an object, closed by the unit. -/
def padPow (D₁ : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => D₁ ⊗ padPow D₁ n

/-- **The gauge of the power `Pⁿ` of a probe**: the tensor power of a gauge `u : D₁ → P`. -/
def powGauge (u : D₁ ⟶ s.probe.obj) : ∀ n, padPow D₁ n ⟶ s.power n
  | 0 => 𝟙 _
  | n + 1 => u ⊗ₘ powGauge u n

/-- **The pad factor of the power `Pⁿ` of a probe**: the pad factors of the letters, cabled from left to right. -/
def powChi (χ : D₁ ⊗ E ⟶ E ⊗ s.probe.obj) : ∀ n, padPow D₁ n ⊗ E ⟶ E ⊗ s.power n
  | 0 => (λ_ E).hom ≫ (ρ_ E).inv
  | n + 1 => padPair χ (powChi χ n)

/-- Every power gauge of an isometry is an isometry. -/
theorem powGauge_iso {u : D₁ ⟶ s.probe.obj} (hu : u ≫ d.adjoint u = 𝟙 D₁) :
    ∀ n, powGauge s u n ≫ d.adjoint (powGauge s u n) = 𝟙 _
  | 0 => by
    change 𝟙 (𝟙_ C) ≫ d.adjoint (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C)
    rw [d.adjoint_id, Category.comp_id]
  | n + 1 => by
    change (u ⊗ₘ powGauge s u n) ≫ d.adjoint (u ⊗ₘ powGauge s u n) = 𝟙 (D₁ ⊗ padPow D₁ n)
    rw [SymPlGH.Tensor.Symmetry.adjoint_tensorHom', tensorHom_comp_tensorHom, hu, powGauge_iso hu n,
      id_tensorHom_id]

/-- **The passage of a power of a probe through a pad** (Lemma 15.16): from the pad form of the passage of the probe
through `W`, the passage of `Pⁿ` on the pad is the cabled pad factors after the adjoint of the gauge of the power. -/
theorem powerPassage_pad {j : E ⟶ D.W} {u : D₁ ⟶ s.probe.obj} {χ : D₁ ⊗ E ⟶ E ⊗ s.probe.obj}
    (h : (s.probe.obj ◁ j) ≫ (s.letterPassage false).map = (d.adjoint u ▷ E) ≫ χ ≫ (j ▷ s.probe.obj)) :
    ∀ n, (s.power n ◁ j) ≫ (s.powerPassage false n).map =
      (d.adjoint (powGauge s u n) ▷ E) ≫ powChi s χ n ≫ (j ▷ s.power n)
  | 0 => ofUnit_pad (d := d) j
  | n + 1 => by
    have e := tensorLeft_pad (s.letterPassage false) (s.powerPassage false n) h (powerPassage_pad h n)
    change ((s.probe.obj ⊗ s.power n) ◁ j) ≫ ((s.letterPassage false).tensorLeft (s.powerPassage false n)).map =
      (d.adjoint (u ⊗ₘ powGauge s u n) ▷ E) ≫ padPair χ (powChi s χ n) ≫ (j ▷ (s.probe.obj ⊗ s.power n))
    rw [SymPlGH.Tensor.Symmetry.adjoint_tensorHom']
    exact e

end Powers

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

/-- **The letter of a lift at a wire is the passage of the lift through the wire** (Lemma 15.16 preamble): the realized
letter of the wire is its one-letter word, read back by the right unitor. -/
theorem liftLetters_inl_map (x : Ξ) (b : Bool) :
    ((liftFamily real ru X hru fix hut law).letters x (.inl b)).map = ((X x).letterPassage b).map := by
  change ((X x).range ◁ (ρ_ (D.letter b)).inv) ≫
      (((X x).letterPassage b).cable (Passage.throughUnit (X x).range)).map ≫
      (d.adjoint (ρ_ (D.letter b)).inv ▷ (X x).range) = _
  rw [cable_throughUnit_map, adjoint_rightUnitor_inv]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.comp_id]

/-- **The passage of a lift through a probe is natural through the wire** (Lemma 15.16 with the anchor of Lemma 15.16:
the passage of a realized probe through `W` carries the product of its unit and the seed to the product, so it is
natural for every lift; Lemma 15.16): the letter of the lift `x` at the probe `c` intertwines the passages of
`X ⊗ P_c` and `P_c ⊗ X` through `W`. -/
theorem liftLetter_objNatural (x : Ξ) (c : Pk) :
    ObjNatural (((X x).letterPassage false).tensorLeft (S c).toW) ((S c).toW.tensorLeft ((X x).letterPassage false))
      ((liftFamily real ru X hru fix hut law).letters x (.inr (.inl c))).map := by
  have hg : (liftAlphabet real ru X hru fix).rstate
      (.tensor (.of (Sum.inr (Sum.inl c))) (.of (Sum.inl false))) ≫ (S c).toW.map =
      (liftAlphabet real ru X hru fix).rstate (.tensor (.of (Sum.inl false)) (.of (Sum.inr (Sum.inl c)))) := by
    have t := ChainData.FamilyLaws.seed (S := S) c
    unfold Passage.Transparent at t
    change ((λ_ (𝟙_ C)).inv ≫ ((S c).probe.unit ⊗ₘ D.seed)) ≫ (S c).toW.map =
      (λ_ (𝟙_ C)).inv ≫ (D.seed ⊗ₘ (S c).probe.unit)
    calc ((λ_ (𝟙_ C)).inv ≫ ((S c).probe.unit ⊗ₘ D.seed)) ≫ (S c).toW.map
        = (S c).probe.unit ≫ ((ρ_ _).inv ≫ (S c).probe.obj ◁ D.seed ≫ (S c).toW.map) := by
          rw [MonoidalCategory.tensorHom_def]; monoidal
      _ = (S c).probe.unit ≫ (λ_ _).inv ≫ D.seed ▷ (S c).probe.obj := by rw [t]
      _ = _ := by rw [MonoidalCategory.tensorHom_def']; monoidal
  have N := (liftFamily real ru X hru fix hut law).wordNatural_of_state
    (U := .tensor (.of (Sum.inr (Sum.inl c))) (.of (Sum.inl false)))
    (V := .tensor (.of (Sum.inl false)) (.of (Sum.inr (Sum.inl c)))) (S c).toW.map hg
    (DetectorFamily.realize_actual (S c).toW_actual) x
  unfold SymPlGH.Decision.Spaces.Pair.DetectorPassage.Natural at N
  have N' := congrArg InducedCategory.Hom.hom N
  have h : PassNatural (((liftFamily real ru X hru fix hut law).letters x (.inr (.inl c))).cable
      ((liftFamily real ru X hru fix hut law).letters x (.inl false)))
      (((liftFamily real ru X hru fix hut law).letters x (.inl false)).cable
        ((liftFamily real ru X hru fix hut law).letters x (.inr (.inl c)))) (S c).toW.map := N'
  have e := objNatural_of_passNatural ((liftFamily real ru X hru fix hut law).letters x (.inl false)) (S c).toW
    ((liftFamily real ru X hru fix hut law).letters x (.inr (.inl c))) h
  refine ObjNatural.congr ?_ ?_ e
  · simp only [Passage.tensorLeft, liftLetters_inl_map]; rfl
  · simp only [Passage.tensorLeft, liftLetters_inl_map]; rfl

/-- **The passage of a lift through a probe, extended to the power of the probe, is natural through the wire**: the
letter of the lift `x` at the probe `c`, extended by the inclusion of the lift, intertwines the passages of `Pⁿ ⊗ P_c`
and `P_c ⊗ Pⁿ` through `W`. -/
theorem liftLetterPow_objNatural (x : Ξ) (c : Pk) :
    ObjNatural (((S (side x)).powerPassage false (X x).n).tensorLeft (S c).toW)
      ((S c).toW.tensorLeft ((S (side x)).powerPassage false (X x).n))
      ((d.adjoint (X x).incl ▷ (S c).probe.obj) ≫
        ((liftFamily real ru X hru fix hut law).letters x (.inr (.inl c))).map ≫
        ((S c).probe.obj ◁ (X x).incl)) :=
  objNatural_extend _ _ (X x).incl_iso ((X x).passes false)
    (liftLetter_objNatural real ru X hru fix hut law x c)

end SymPlGH.Evaluation.Odd.Detectors.Alpha
