module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Wires
public import SymPlGH.Evaluation.Odd.Chains.ChartData

/-!
# The chart data in the natural category of the lift detectors (Section 44)

Section 44 (the inclusions of `N` and `N'` by the left actions carry their units to the
coevaluation up to normalization, and the change between the two realizations of each algebra takes the first
coevaluation to the second up to scale, so the anchor rule of Lemma 15.16 intertwines it; with the charts of
Section 15 this gives the charts of the natural category, and `z_c Y Yᵛ z_c` lies in it).

* `Realized.natural_of_anchor`, `DetectorFamily.wordNatural_of_anchor`: **(Lemma 15.16) with general
  anchors**: an actual
  map of words carrying a state passed literally to a state passed literally that has a left inverse satisfies
  (8.2.1). `DetectorFamily.transparent_of_natural`: a state satisfying (8.2.1) is passed literally.
* At the lift detectors: the coevaluations of the wires (`coevWW`) are natural for the passages and have left inverses
  (`coev_retr`); the cuts of `Y Yᵛ` by the positions (`midWW`, `outerWW`) are natural for the passages; the maps of
  the chart data, the projections onto the algebras (`piWW`), the changes of realization (`thetaWW`) and the corner
  embeddings into the product of two probes of the family (`psiWW`), are natural for the passages by Lemma 15.16,
  anchored at the coevaluations and at the units of the probes; for the maps `Ψ` the anchor is the product of
  the units cut at the corner, and Lemma 15.16 is used on the block of that position
  (`DetectorFamily.wordNatural_of_cutAnchor`).
* `amb2`: the maps with one block between products of two one-summand objects of the ambient, with their
  composition, adjoints and actions of scalars (`amb2_comp`, `amb2_adjoint`, `amb2_lact`, `amb2_ract`), and
  `natMap2`: such a map of words satisfying (8.2.1) as an arrow of the natural category.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger
  SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Pair.DetectorPassage SymPlGH.MatrixEnvelope
  SymPlGH.Decision.Spaces.Words

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

/-! ### Lemma 15.16 with general anchors -/

/-- A scalar multiple of a state passed literally is passed literally. -/
theorem Passage.transparent_smul {X Z : C} {p : Passage d X Z} {v : 𝟙_ C ⟶ Z} (c : ℂ) (h : p.Transparent v) :
    p.Transparent (c • v) := by
  unfold Passage.Transparent at h ⊢
  rw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Linear.comp_smul, h]

/-- A state passed literally, after an endomorphism of the unit acting centrally on the passing object, is passed
literally. -/
theorem Passage.transparent_unit_comp {X Z : C} {p : Passage d X Z} {v : 𝟙_ C ⟶ Z} {z : 𝟙_ C ⟶ 𝟙_ C}
    (hz : UnitCommutes z X) (h : p.Transparent v) : p.Transparent (z ≫ v) := by
  unfold Passage.Transparent at h ⊢
  have hz' : (ρ_ X).inv ≫ (X ◁ z) = (λ_ X).inv ≫ (z ▷ X) ≫ (λ_ X).hom ≫ (ρ_ X).inv := by
    have e : (λ_ X).inv ≫ (z ▷ X) ≫ (λ_ X).hom = (ρ_ X).inv ≫ (X ◁ z) ≫ (ρ_ X).hom := hz
    calc (ρ_ X).inv ≫ (X ◁ z) = ((ρ_ X).inv ≫ (X ◁ z) ≫ (ρ_ X).hom) ≫ (ρ_ X).inv := by simp
      _ = (λ_ X).inv ≫ (z ▷ X) ≫ (λ_ X).hom ≫ (ρ_ X).inv := by rw [← e]; simp only [Category.assoc]
  rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  simp only [Category.assoc]
  calc (ρ_ X).inv ≫ (X ◁ z) ≫ (X ◁ v) ≫ p.map = ((ρ_ X).inv ≫ (X ◁ z)) ≫ (X ◁ v) ≫ p.map := by
        simp only [Category.assoc]
    _ = (λ_ X).inv ≫ (z ▷ X) ≫ (λ_ X).hom ≫ ((ρ_ X).inv ≫ (X ◁ v) ≫ p.map) := by
        rw [hz']; simp only [Category.assoc]
    _ = (λ_ X).inv ≫ (z ▷ X) ≫ (v ▷ X) := by rw [h]; simp

namespace Realized

variable {D : ChainData d act} {L : Type} (A : Realized D L) {X : C} {q : ∀ b, Passage d X (D.letter b)}

/-- **(Lemma 15.16) with general anchors**: an actual map of words carrying a state passed literally by the compressed
letter passages to a state passed literally that has a left inverse is natural for the compressed passages. -/
theorem natural_of_anchor (law : AnchorLaw (D.cablePassage q)) (rule : A.Rule q)
    {U V : FreeMonoidalCategory L} (g : aread A.obj U ⟶ aread A.obj V) (actual : A.realize g ∈ act.actual)
    (s : 𝟙_ C ⟶ aread A.obj U) (t : 𝟙_ C ⟶ aread A.obj V) (hst : s ≫ g = t)
    (hs : ((A.rLetters rule).word U).Transparent s) (ht : ((A.rLetters rule).word V).Transparent t)
    (r : aread A.obj V ⟶ 𝟙_ C) (hr : t ≫ r = 𝟙 _) :
    (X ◁ g) ≫ ((A.rLetters rule).word V).map = ((A.rLetters rule).word U).map ≫ (g ▷ X) := by
  have h1 : (s ≫ A.rincl U) ≫ A.realize g = t ≫ A.rincl V := by
    unfold realize
    simp only [Category.assoc]
    rw [← Category.assoc (A.rincl U), A.rincl_iso, Category.id_comp, ← Category.assoc, hst]
  have h2 : (t ≫ A.rincl V) ≫ (d.adjoint (A.rincl V) ≫ r) = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc (A.rincl V), A.rincl_iso, Category.id_comp, hr]
  exact A.relates_of_realize rule g (law.of_retraction actual h1
    (wordNatural_of_transparent q _ ((A.relates_rincl rule U).transparent hs))
    (wordNatural_of_transparent q _ ((A.relates_rincl rule V).transparent ht)) h2)

/-- **(Lemma 15.16) on the block of a position, with general anchors**: an actual map of words supported on the block of
a position `z`, carrying a state passed literally to a state passed literally that a map carries to `z`, is natural
for the compressed passages. -/
theorem natural_of_cutAnchor (law : AnchorLaw (D.cablePassage q)) (rule : A.Rule q)
    {U V : FreeMonoidalCategory L} (g : aread A.obj U ⟶ aread A.obj V) (actual : A.realize g ∈ act.actual)
    (s : 𝟙_ C ⟶ aread A.obj U) (t : 𝟙_ C ⟶ aread A.obj V) (hst : s ≫ g = t)
    (hs : ((A.rLetters rule).word U).Transparent s) (ht : ((A.rLetters rule).word V).Transparent t)
    {z : 𝟙_ C ⟶ 𝟙_ C} (r : aread A.obj V ⟶ 𝟙_ C) (hr : t ≫ r = z) (supp : g ≫ ract z (aread A.obj V) = g) :
    (X ◁ g) ≫ ((A.rLetters rule).word V).map = ((A.rLetters rule).word U).map ≫ (g ▷ X) := by
  have h1 : (s ≫ A.rincl U) ≫ A.realize g = t ≫ A.rincl V := by
    unfold realize
    simp only [Category.assoc]
    rw [← Category.assoc (A.rincl U), A.rincl_iso, Category.id_comp, ← Category.assoc, hst]
  have h2 : (t ≫ A.rincl V) ≫ (d.adjoint (A.rincl V) ≫ r) = z := by
    rw [Category.assoc, ← Category.assoc (A.rincl V), A.rincl_iso, Category.id_comp, hr]
  have h3 : A.realize g ≫ ract z (D.wordObj (A.rword V)) = A.realize g := by
    unfold realize
    simp only [Category.assoc]
    rw [← ract_natural z (A.rincl V), ← Category.assoc g, supp]
  exact A.relates_of_realize rule g (law _ _ _ actual (s ≫ A.rincl U) (t ≫ A.rincl V) z
    (d.adjoint (A.rincl V) ≫ r) h1
    (wordNatural_of_transparent q _ ((A.relates_rincl rule U).transparent hs))
    (wordNatural_of_transparent q _ ((A.relates_rincl rule V).transparent ht)) h2 h3)

end Realized

namespace DetectorFamily

variable {D : ChainData d act} {L : Type} {A : Realized D L} (F : DetectorFamily A)

/-- **A state satisfying the naturality equation is passed literally** by the compressed letter passages. -/
theorem transparent_of_natural (y : F.Ξ) {U : FreeMonoidalCategory L} (s : 𝟙_ C ⟶ aread A.obj U)
    (hs : (aWordDetector (w := FreeMonoidalCategory.of (F.letter y)) (F.letters y)).Natural
      (InducedCategory.homMk s : (show AWords A.obj from FreeMonoidalCategory.unit) ⟶ U)) :
    ((F.letters y).word U).Transparent s := by
  apply Passage.transparent_of_relates
  exact congrArg InducedCategory.Hom.hom hs

/-- **(Lemma 15.16) with general anchors**, on words: an actual map of words carrying a state passed literally to a
state passed literally with a left inverse satisfies the naturality equation for every detector. -/
theorem wordNatural_of_anchor {U V : FreeMonoidalCategory L} (g : aread A.obj U ⟶ aread A.obj V)
    (actual : g ∈ act.actual) (s : 𝟙_ C ⟶ aread A.obj U) (t : 𝟙_ C ⟶ aread A.obj V) (hst : s ≫ g = t)
    (r : aread A.obj V ⟶ 𝟙_ C) (hr : t ≫ r = 𝟙 _) (y : F.Ξ)
    (hs : ((F.letters y).word U).Transparent s) (ht : ((F.letters y).word V).Transparent t) :
    (aWordDetector (w := FreeMonoidalCategory.of (F.letter y)) (F.letters y)).Natural
      (InducedCategory.homMk g : (show AWords A.obj from U) ⟶ V) := by
  unfold DetectorPassage.Natural
  ext
  exact A.natural_of_anchor (F.law y) (F.rule y) g (DetectorFamily.realize_actual actual) s t hst hs ht r hr

/-- **(Lemma 15.16) on the block of a position, with general anchors**, on words: an actual map of
words supported on the
block of a position `z`, carrying a state passed literally to a state passed literally that a map carries to `z`,
satisfies the naturality equation for every detector. -/
theorem wordNatural_of_cutAnchor {U V : FreeMonoidalCategory L} (g : aread A.obj U ⟶ aread A.obj V)
    (actual : g ∈ act.actual) (s : 𝟙_ C ⟶ aread A.obj U) (t : 𝟙_ C ⟶ aread A.obj V) (hst : s ≫ g = t)
    {z : 𝟙_ C ⟶ 𝟙_ C} (r : aread A.obj V ⟶ 𝟙_ C) (hr : t ≫ r = z) (supp : g ≫ ract z (aread A.obj V) = g)
    (y : F.Ξ) (hs : ((F.letters y).word U).Transparent s) (ht : ((F.letters y).word V).Transparent t) :
    (aWordDetector (w := FreeMonoidalCategory.of (F.letter y)) (F.letters y)).Natural
      (InducedCategory.homMk g : (show AWords A.obj from U) ⟶ V) := by
  unfold DetectorPassage.Natural
  ext
  exact A.natural_of_cutAnchor (F.law y) (F.rule y) g (DetectorFamily.realize_actual actual) s t hst hs ht r hr
    supp

end DetectorFamily

/-! ### Maps with one block between products of two one-summand objects -/

section Generic

variable {L : Type} {f : L → C}

local notation "E" => Mat_.embedding (AWords f)

/-- `((E).obj Y).ι` has exactly one element. -/
local instance uniqueEmbW (Y : AWords f) : Unique ((E).obj Y).ι := inferInstanceAs (Unique Unit)

/-- `(Y ⊗ Y').ι` has exactly one element. -/
local instance uniqueTensorW (Y Y' : AAmbient f) [Unique Y.ι] [Unique Y'.ι] : Unique (Y ⊗ Y').ι := by
  change Unique (Y.ι × Y'.ι)
  exact ⟨⟨(default, default)⟩, fun i => Subsingleton.elim i _⟩

/-- **A map with one block** between products of two one-summand objects of the ambient. -/
def amb2 {w₁ w₂ w₃ w₄ : AWords f} (g : w₁ ⊗ w₂ ⟶ w₃ ⊗ w₄) :
    (E).obj w₁ ⊗ (E).obj w₂ ⟶ (E).obj w₃ ⊗ (E).obj w₄ :=
  fun _ _ => g

/-- The ambient reading of two-letter maps preserves composites. -/
theorem amb2_comp {w₁ w₂ w₃ w₄ w₅ w₆ : AWords f} (g : w₁ ⊗ w₂ ⟶ w₃ ⊗ w₄) (h : w₃ ⊗ w₄ ⟶ w₅ ⊗ w₆) :
    amb2 g ≫ amb2 h = amb2 (g ≫ h) := by
  apply Mat_.hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  rw [Mat_.comp_apply, Fintype.sum_unique]
  rfl

/-- The ambient reading of two-letter maps commutes with adjoints. -/
theorem amb2_adjoint {w₁ w₂ w₃ w₄ : AWords f} (g : w₁ ⊗ w₂ ⟶ w₃ ⊗ w₄) :
    (aAmbientDagger d f).adjoint (amb2 g) = amb2 ((AWords.dagger d f).adjoint g) := by
  apply Mat_.hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  rfl

/-- The ambient reading of two-letter maps commutes with scalars. -/
theorem amb2_smul {w₁ w₂ w₃ w₄ : AWords f} (c : ℂ) (g : w₁ ⊗ w₂ ⟶ w₃ ⊗ w₄) : amb2 (c • g) = c • amb2 g := by
  apply Mat_.hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  rfl

/-- The ambient reading of two-letter maps is additive. -/
theorem amb2_add {w₁ w₂ w₃ w₄ : AWords f} (g h : w₁ ⊗ w₂ ⟶ w₃ ⊗ w₄) : amb2 (g + h) = amb2 g + amb2 h := by
  apply Mat_.hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  rfl

/-- The ambient reading of the zero map is zero. -/
theorem amb2_zero {w₁ w₂ w₃ w₄ : AWords f} : amb2 (0 : w₁ ⊗ w₂ ⟶ w₃ ⊗ w₄) = 0 := by
  apply Mat_.hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  rfl

/-- The ambient reading of two-letter maps is injective. -/
theorem amb2_injective {w₁ w₂ w₃ w₄ : AWords f} {g h : w₁ ⊗ w₂ ⟶ w₃ ⊗ w₄} (e : amb2 g = amb2 h) : g = h :=
  congrArg (fun F : (E).obj w₁ ⊗ (E).obj w₂ ⟶ (E).obj w₃ ⊗ (E).obj w₄ =>
    (F : Mat_.Hom _ _) ((), ()) ((), ())) e

/-- The product of two images of maps of words is the map with one block of their product. -/
theorem tensorHom_map {w₁ w₂ w₃ w₄ : AWords f} (g : w₁ ⟶ w₃) (h : w₂ ⟶ w₄) :
    (E).map g ⊗ₘ (E).map h = amb2 (g ⊗ₘ h) := by
  apply Mat_.hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  rfl

/-- A right whiskering of an ambient map is the ambient reading of the whiskered word map. -/
theorem whiskerRight_map {w₁ w₃ : AWords f} (g : w₁ ⟶ w₃) (w₂ : AWords f) :
    (E).map g ▷ (E).obj w₂ = amb2 (g ▷ w₂) := by
  rw [← MonoidalCategory.tensorHom_id, ← (E).map_id, tensorHom_map, MonoidalCategory.tensorHom_id]

/-- A left whiskering of an ambient map is the ambient reading of the whiskered word map. -/
theorem whiskerLeft_map (w₁ : AWords f) {w₂ w₄ : AWords f} (g : w₂ ⟶ w₄) :
    (E).obj w₁ ◁ (E).map g = amb2 (w₁ ◁ g) := by
  rw [← MonoidalCategory.id_tensorHom, ← (E).map_id, tensorHom_map, MonoidalCategory.id_tensorHom]

/-- The left action of the image of a scalar on a product of two one-summand objects. -/
theorem amb2_lact (s : 𝟙_ (AWords f) ⟶ 𝟙_ (AWords f)) (w₁ w₂ : AWords f) :
    lact ((E).map s) ((E).obj w₁ ⊗ (E).obj w₂) = amb2 (lact s (w₁ ⊗ w₂)) := by
  rw [lact_tensor, amb_lact, whiskerRight_map, ← lact_tensor]

/-- The right action of the image of a scalar on a product of two one-summand objects. -/
theorem amb2_ract (s : 𝟙_ (AWords f) ⟶ 𝟙_ (AWords f)) (w₁ w₂ : AWords f) :
    ract ((E).map s) ((E).obj w₁ ⊗ (E).obj w₂) = amb2 (ract s (w₁ ⊗ w₂)) := by
  rw [ract_tensor, amb_ract, whiskerLeft_map, ← ract_tensor]

end Generic

/-! ### The lift detectors -/

section Lift

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b))
  (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {Ξ : Type} [Fintype Ξ] [LinearOrder Ξ] {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent
    ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

local notation "E" => Mat_.embedding (AWords (lobj X))

/-- The coevaluation of the wire `Y` (`b`) as a map of words. -/
def coevWW (b : Bool) : 𝟙_ (AWords (lobj X)) ⟶ wrW X b ⊗ wrW X (!b) := InducedCategory.homMk (D.coev b)

include hru fix hut law in
/-- **The coevaluations of the wires satisfy the naturality equation** (Section 44). -/
theorem coevWW_natural (b : Bool) (y : Ξ) : (wdet real ru X hru fix hut law y).Natural (coevWW X b) := by
  cases b
  · exact natural_adjoint (capWW_natural real ru X hru fix hut law y)
  · exact cupWW_natural real ru X hru fix hut law y

variable (D) in
/-- **The coevaluations of the wires have left inverses**: the adjoint product of the wire states for `W`
(`dualSeed_retr`), the adjoint seed followed by the left inverse of the dual seed for `Wᵛ`. -/
theorem coev_retr (b : Bool) : ∃ r : D.letter b ⊗ D.letter (!b) ⟶ 𝟙_ C, D.coev b ≫ r = 𝟙 _ := by
  cases b
  · refine ⟨d.adjoint ((λ_ (𝟙_ C)).inv ≫ (D.seed ⊗ₘ dualSeed D)), ?_⟩
    have h : ((λ_ (𝟙_ C)).inv ≫ (D.seed ⊗ₘ dualSeed D)) ≫ D.cap = 𝟙 (𝟙_ C) := by
      rw [MonoidalCategory.tensorHom_def']
      simp only [Category.assoc]
      rw [← leftUnitor_inv_naturality_assoc]
      exact dualSeed_retr D
    have h' := congrArg d.adjoint h
    rw [adjoint_comp', adjoint_id'] at h'
    exact h'
  · refine ⟨D.Wd ◁ d.adjoint D.seed ≫ (ρ_ D.Wd).hom ≫ ((λ_ D.Wd).inv ≫ D.seed ▷ D.Wd ≫ D.cap), ?_⟩
    have h := dualSeed_retr D
    unfold dualSeed at h
    have h' : D.cup ≫ D.Wd ◁ d.adjoint D.seed ≫ (ρ_ D.Wd).hom ≫ (λ_ D.Wd).inv ≫ D.seed ▷ D.Wd ≫ D.cap =
        𝟙 _ := by
      simpa only [Category.assoc] using h
    exact h'

include hut in
/-- An endomorphism of the unit commuting with the probes satisfies the naturality equation as a map of words. -/
theorem scalarWW_natural (z : 𝟙_ C ⟶ 𝟙_ C) (hz : ∀ b, UnitCommutes z (S b).probe.obj) (y : Ξ) :
    (wdet real ru X hru fix hut law y).Natural
      (InducedCategory.homMk z : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X))) :=
  (natural_unit_iff (ru := ru) (X := X) (hru := hru) (fix := fix) (law := law) (real := real) (hut' := hut)
    y z).2 (liftRange_unitCommutes (X y) (hz (side y)))

/-- The left position scalars commute with the probes. -/
theorem zL_commutes (i : Fin D.hL) (b : Pk) : UnitCommutes (D.zL i) (S b).probe.obj :=
  (side_positions b).1 i

/-- The right position scalars commute with the probes. -/
theorem zR_commutes (j : Fin D.hR) (b : Pk) : UnitCommutes (D.zR j) (S b).probe.obj :=
  (side_positions b).2 j

/-- The combined position scalars commute with the probes. -/
theorem cpos_commutes (c : Fin D.hL × Fin D.hR) (b : Pk) : UnitCommutes (cpos D c) (S b).probe.obj :=
  unitCommutes_comp (zL_commutes c.1 b) (zR_commutes c.2 b)

/-- The middle cut of `Y Yᵛ` as a map of words. -/
def midWW (b : Bool) (z : 𝟙_ C ⟶ 𝟙_ C) : wrW X b ⊗ wrW X (!b) ⟶ wrW X b ⊗ wrW X (!b) :=
  InducedCategory.homMk (D.midCut b z)

/-- The outer cut of `Y Yᵛ` as a map of words. -/
def outerWW (b : Bool) (z z' : 𝟙_ C ⟶ 𝟙_ C) : wrW X b ⊗ wrW X (!b) ⟶ wrW X b ⊗ wrW X (!b) :=
  InducedCategory.homMk (D.outerCut b z z')

include hut in
/-- The lift detectors are natural for the middle cut of the wire pair. -/
theorem midWW_natural (b : Bool) (z : 𝟙_ C ⟶ 𝟙_ C) (hz : ∀ b, UnitCommutes z (S b).probe.obj) (y : Ξ) :
    (wdet real ru X hru fix hut law y).Natural (midWW X b z) := by
  have hs := scalarWW_natural real ru X hru fix hut law z hz y
  have h : (wdet real ru X hru fix hut law y).Natural (ract (InducedCategory.homMk z) (wrW X b) ▷ wrW X (!b)) :=
    natural_whiskerRight (natural_comp (natural_rightUnitor_inv _)
      (natural_comp (natural_whiskerLeft _ hs) (natural_rightUnitor _))) _
  exact h

include hut in
/-- The lift detectors are natural for the outer cut of the wire pair. -/
theorem outerWW_natural (b : Bool) (z z' : 𝟙_ C ⟶ 𝟙_ C) (hz : ∀ b, UnitCommutes z (S b).probe.obj)
    (hz' : ∀ b, UnitCommutes z' (S b).probe.obj) (y : Ξ) :
    (wdet real ru X hru fix hut law y).Natural (outerWW X b z z') := by
  have hs := scalarWW_natural real ru X hru fix hut law z hz y
  have hs' := scalarWW_natural real ru X hru fix hut law z' hz' y
  have h : (wdet real ru X hru fix hut law y).Natural
      (lact (InducedCategory.homMk z) (wrW X b ⊗ wrW X (!b)) ≫ ract (InducedCategory.homMk z') (wrW X b ⊗ wrW X (!b))) :=
    natural_comp (natural_comp (natural_leftUnitor_inv _) (natural_comp (natural_whiskerRight hs _)
      (natural_leftUnitor _))) (natural_comp (natural_rightUnitor_inv _)
      (natural_comp (natural_whiskerLeft _ hs') (natural_rightUnitor _)))
  exact h

/-- The projection onto an algebra of the charts as a map of words. -/
def piWW {ho hp : ℕ} {zo : Fin ho → (𝟙_ C ⟶ 𝟙_ C)} {zp : Fin hp → (𝟙_ C ⟶ 𝟙_ C)} (AC : D.AlgebraChart zo zp)
    (b : Bool) : wrW X b ⊗ wrW X (!b) ⟶ wrW X b ⊗ wrW X (!b) :=
  InducedCategory.homMk (AC.π b)

include hru fix hut law in
/-- **The projections onto the algebras satisfy the naturality equation** (Section 44): they fix the coevaluation. -/
theorem piWW_natural {ho hp : ℕ} {zo : Fin ho → (𝟙_ C ⟶ 𝟙_ C)} {zp : Fin hp → (𝟙_ C ⟶ 𝟙_ C)}
    (AC : D.AlgebraChart zo zp) (b : Bool) (y : Ξ) :
    (wdet real ru X hru fix hut law y).Natural (piWW X AC b) := by
  obtain ⟨r, hr⟩ := coev_retr D b
  have hc := (liftFamily real ru X hru fix hut law).transparent_of_natural y _
    (coevWW_natural real ru X hru fix hut law b y)
  exact (liftFamily real ru X hru fix hut law).wordNatural_of_anchor
    (U := .tensor (.of (Sum.inl b)) (.of (Sum.inl (!b)))) (V := .tensor (.of (Sum.inl b)) (.of (Sum.inl (!b))))
    (AC.π b) (AC.π_actual b) (D.coev b) (D.coev b) (AC.π_coev b) r hr y hc hc

/-- The change between the two realizations of an algebra of the charts as a map of words. -/
def thetaWW {ho hp : ℕ} {zo : Fin ho → (𝟙_ C ⟶ 𝟙_ C)} {zp : Fin hp → (𝟙_ C ⟶ 𝟙_ C)} (AC : D.AlgebraChart zo zp) :
    wrW X false ⊗ wrW X true ⟶ wrW X true ⊗ wrW X false :=
  InducedCategory.homMk AC.θ

include hru fix hut law in
/-- **The change of realization satisfies the naturality equation** (Section 44): it carries the
first coevaluation to the
second up to scale. -/
theorem thetaWW_natural {ho hp : ℕ} {zo : Fin ho → (𝟙_ C ⟶ 𝟙_ C)} {zp : Fin hp → (𝟙_ C ⟶ 𝟙_ C)}
    (AC : D.AlgebraChart zo zp) (y : Ξ) :
    (wdet real ru X hru fix hut law y).Natural (thetaWW X AC) := by
  obtain ⟨s, hs0, hs⟩ := AC.θ_coev
  obtain ⟨r, hr⟩ := coev_retr D true
  have hc0 := (liftFamily real ru X hru fix hut law).transparent_of_natural y _
    (coevWW_natural real ru X hru fix hut law false y)
  have hc1 := (liftFamily real ru X hru fix hut law).transparent_of_natural y _
    (coevWW_natural real ru X hru fix hut law true y)
  have hr' : (s • D.coev true) ≫ (s⁻¹ • r) = 𝟙 (𝟙_ C) := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hs0, one_smul, hr]
  exact (liftFamily real ru X hru fix hut law).wordNatural_of_anchor
    (U := .tensor (.of (Sum.inl false)) (.of (Sum.inl true))) (V := .tensor (.of (Sum.inl true)) (.of (Sum.inl false)))
    AC.θ AC.θ_actual (D.coev false) (s • D.coev true) hs (s⁻¹ • r) hr' y hc0
    (Passage.transparent_smul s hc1)

/-- A map `Ψ` into the product of two probes of the family as a map of words. -/
def psiWW (a a' : Pk) {b : Bool} (Ψ : D.letter b ⊗ D.letter (!b) ⟶ (S a).probe.obj ⊗ (S a').probe.obj) :
    wrW X b ⊗ wrW X (!b) ⟶ plW X a ⊗ plW X a' :=
  InducedCategory.homMk Ψ

include hru fix hut law in
/-- **The maps putting `z_c Y Yᵛ z_c` into the natural category are natural for every detector** (Section 44,
with Lemma 15.16 on the block of the corner): an actual map of
`Y Yᵛ` into the product of two probes of the family, supported on the corner of a cell `c` and carrying the
coevaluation to a nonzero multiple of the product of their units cut at `c`. -/
theorem psiWW_natural (a a' : Pk) {b : Bool} (Ψ : D.letter b ⊗ D.letter (!b) ⟶ (S a).probe.obj ⊗ (S a').probe.obj)
    (hΨ : Ψ ∈ act.actual) (c : Fin D.hL × Fin D.hR) (hsupp : D.outerCut b (cpos D c) (cpos D c) ≫ Ψ = Ψ)
    (hcoev : ∃ x : ℂ, x ≠ 0 ∧
      D.coev b ≫ Ψ = x • (cpos D c ≫ (λ_ (𝟙_ C)).inv ≫ ((S a).probe.unit ⊗ₘ (S a').probe.unit)))
    (y : Ξ) : (wdet real ru X hru fix hut law y).Natural (psiWW X a a' Ψ) := by
  obtain ⟨s, hs0, hs⟩ := hcoev
  have hc := (liftFamily real ru X hru fix hut law).transparent_of_natural y _
    (coevWW_natural real ru X hru fix hut law b y)
  have hu := (liftAlphabet real ru X hru fix).transparent_rstate ((liftFamily real ru X hru fix hut law).rule y)
    ((liftFamily real ru X hru fix hut law).states y)
    (.tensor (.of (Sum.inr (Sum.inl a))) (.of (Sum.inr (Sum.inl a'))))
  have hzu := Passage.transparent_unit_comp (z := cpos D c)
    (liftRange_unitCommutes (X y) (cpos_commutes c (side y))) hu
  have hP : (S a).probe.unit ≫ ru a = 𝟙 _ := hru a
  have hQ : (S a').probe.unit ≫ ru a' = 𝟙 _ := hru a'
  let r₀ : (S a).probe.obj ⊗ (S a').probe.obj ⟶ 𝟙_ C := (ru a ⊗ₘ ru a') ≫ (λ_ (𝟙_ C)).hom
  have h0 : ((λ_ (𝟙_ C)).inv ≫ ((S a).probe.unit ⊗ₘ (S a').probe.unit)) ≫ r₀ = 𝟙 (𝟙_ C) := by
    change ((λ_ (𝟙_ C)).inv ≫ ((S a).probe.unit ⊗ₘ (S a').probe.unit)) ≫ ((ru a ⊗ₘ ru a') ≫ (λ_ (𝟙_ C)).hom) =
      𝟙 (𝟙_ C)
    rw [Category.assoc, ← Category.assoc ((S a).probe.unit ⊗ₘ (S a').probe.unit), tensorHom_comp_tensorHom, hP, hQ,
      id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]
  have hr' : (s • (cpos D c ≫ (λ_ (𝟙_ C)).inv ≫ ((S a).probe.unit ⊗ₘ (S a').probe.unit))) ≫ (s⁻¹ • r₀) =
      cpos D c := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hs0, one_smul, Category.assoc, h0,
      Category.comp_id]
  have hsupp' : Ψ ≫ ract (cpos D c) ((S a).probe.obj ⊗ (S a').probe.obj) = Ψ := by
    calc Ψ ≫ ract (cpos D c) _ = (D.outerCut b (cpos D c) (cpos D c) ≫ Ψ) ≫ ract (cpos D c) _ := by rw [hsupp]
      _ = (D.outerCut b (cpos D c) (cpos D c) ≫ ract (cpos D c) _) ≫ Ψ := by
          rw [Category.assoc, Category.assoc, ract_natural]
      _ = D.outerCut b (cpos D c) (cpos D c) ≫ Ψ := by
          unfold ChainData.outerCut
          simp only [Category.assoc]
          have hcc : cpos D c ≫ cpos D c = cpos D c := by rw [cpos_mul]; simp
          rw [← Category.assoc (ract (cpos D c) _) (ract (cpos D c) _), ract_comp, hcc]
      _ = Ψ := hsupp
  exact (liftFamily real ru X hru fix hut law).wordNatural_of_cutAnchor
    (U := .tensor (.of (Sum.inl b)) (.of (Sum.inl (!b))))
    (V := .tensor (.of (Sum.inr (Sum.inl a))) (.of (Sum.inr (Sum.inl a'))))
    Ψ hΨ (D.coev b) (s • (cpos D c ≫ (λ_ (𝟙_ C)).inv ≫ ((S a).probe.unit ⊗ₘ (S a').probe.unit))) hs
    (s⁻¹ • r₀) hr' hsupp' y hc (Passage.transparent_smul s hzu)

/-! ### Arrows of the natural category between products of two letters -/

include hru fix hut law in
/-- Naturality passes from word maps to their ambient readings. -/
theorem amb2_natural {w₁ w₂ w₃ w₄ : AWords (lobj X)} {g : w₁ ⊗ w₂ ⟶ w₃ ⊗ w₄} (y : Ξ)
    (hg : (wdet real ru X hru fix hut law y).Natural g) :
    (liftXs real ru X hru fix hut law y).Natural (amb2 g) :=
  aDetector_natural_of_entries _ _ (fun _ _ => hg)

/-- **A map of words satisfying the naturality equation as an arrow of the natural category** between products of two
one-summand objects. -/
def natMap2 {w₁ w₂ w₃ w₄ : AWords (lobj X)} (g : w₁ ⊗ w₂ ⟶ w₃ ⊗ w₄)
    (hg : ∀ y, (wdet real ru X hru fix hut law y).Natural g) :
    (⟨(E).obj w₁⟩ : NaturalCat (liftXs real ru X hru fix hut law)) ⊗ ⟨(E).obj w₂⟩ ⟶
      (⟨(E).obj w₃⟩ : NaturalCat (liftXs real ru X hru fix hut law)) ⊗ ⟨(E).obj w₄⟩ :=
  ⟨amb2 g, fun y => amb2_natural real ru X hru fix hut law y (hg y)⟩

end Lift

end SymPlGH.Evaluation.Odd.Detectors.Alpha
