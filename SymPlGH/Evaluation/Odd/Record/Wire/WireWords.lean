module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastCentreRead
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Wires
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.ChainDuality
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.WordsRealization
public import SymPlGH.Decision.Spaces.Pair.TwistLines

/-!
# The chain datum on the words of the wires (Section 44)

Section 44 (the category whose objects are the products of `W` and `Wᵛ`, `K` included, and the
orthogonal ranges of projections on finite sums of them; the table of columns on the twisted lines
over the chain datum) and Lemma 15.16.

The category of the words of the table is the category of the words over the alphabet of the lift detectors
(`AWords (lobj X)`), carried into the ambient by the one-summand embedding. On it:

* `ActualClass.scaleClosure`: **the scalar closure of an actual class**, the maps that vanish or are complex
  multiples of actual maps, again an actual class, with finitely many rays when the class has
  (`scaleClosure_finite`);
* `aWordsAct_finite`: the actual maps of the words over an alphabet have finitely many rays when the actual maps have;
* `wordsPassage`: a passage of the readings of two words as a passage of the words;
* `wireWordsChainData`: **the chain datum on the words of the wires**: the letters `W`, `Wᵛ` as one-letter words,
  the cup, the cap, the seed and the positions of the chain datum, two probes of the family as one-letter words with
  their passages through the wires, for the scalar closure of the actual maps of the words;
* `wireRead`: the reading of a word of the wires as the word of the chain datum, a unitary actual map
  (`wireRead_iso`, `wireRead_adjoint_comp`, `wireRead_actual`);
* `TwistLines.toWireWords`: the twisted lines of the chain datum as twisted lines over the words of the wires, for the
  realization of the words by the readings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Structure.ActualClass

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The scalar closure of an actual class**: the maps that vanish or are complex multiples of actual maps. -/
def scaleClosure (act : ActualClass d) : ActualClass d where
  actual {X Y} := {f : X ⟶ Y | f = 0 ∨ ∃ (c : ℂ) (g : X ⟶ Y), g ∈ act.actual ∧ f = c • g}
  id_mem X := Or.inr ⟨1, 𝟙 X, act.id_mem X, (one_smul ℂ _).symm⟩
  comp_mem := by
    intro X Y Z f g hf hg
    rcases hf with rfl | ⟨a, f', hf', rfl⟩
    · exact Or.inl Limits.zero_comp
    rcases hg with rfl | ⟨b, g', hg', rfl⟩
    · exact Or.inl Limits.comp_zero
    exact Or.inr ⟨a * b, f' ≫ g', act.comp_mem hf' hg', by rw [Linear.smul_comp, Linear.comp_smul, smul_smul]⟩
  whiskerLeft_mem := by
    intro X Y Z f hf
    rcases hf with rfl | ⟨a, f', hf', rfl⟩
    · exact Or.inl MonoidalPreadditive.whiskerLeft_zero
    exact Or.inr ⟨a, X ◁ f', act.whiskerLeft_mem X hf', MonoidalLinear.whiskerLeft_smul _ _ _⟩
  whiskerRight_mem := by
    intro X Y f Z hf
    rcases hf with rfl | ⟨a, f', hf', rfl⟩
    · exact Or.inl MonoidalPreadditive.zero_whiskerRight
    exact Or.inr ⟨a, f' ▷ Z, act.whiskerRight_mem Z hf', MonoidalLinear.smul_whiskerRight _ _ _⟩
  adjoint_mem := by
    intro X Y f hf
    rcases hf with rfl | ⟨a, f', hf', rfl⟩
    · exact Or.inl (map_zero d.adjoint)
    exact Or.inr ⟨starRingEnd ℂ a, d.adjoint f', act.adjoint_mem hf', map_smulₛₗ d.adjoint a f'⟩
  associator_mem X Y Z := Or.inr ⟨1, _, act.associator_mem X Y Z, (one_smul ℂ _).symm⟩
  leftUnitor_mem X := Or.inr ⟨1, _, act.leftUnitor_mem X, (one_smul ℂ _).symm⟩
  rightUnitor_mem X := Or.inr ⟨1, _, act.rightUnitor_mem X, (one_smul ℂ _).symm⟩

variable {act : ActualClass d} {X Y : C}

/-- Actual maps are in the scale closure. -/
theorem mem_scaleClosure {f : X ⟶ Y} (hf : f ∈ act.actual) : f ∈ act.scaleClosure.actual :=
  Or.inr ⟨1, f, hf, (one_smul ℂ f).symm⟩

/-- The scale closure is closed under scalar multiplication. -/
theorem smul_mem_scaleClosure (c : ℂ) {f : X ⟶ Y} (hf : f ∈ act.actual) : c • f ∈ act.scaleClosure.actual :=
  Or.inr ⟨c, f, hf, rfl⟩

/-- Zero is in the scale closure. -/
theorem zero_mem_scaleClosure : (0 : X ⟶ Y) ∈ act.scaleClosure.actual := Or.inl rfl

/-- **The scalar closure has finitely many rays** when the actual class has: a nonzero multiple spans the ray of
the map it multiplies. -/
theorem scaleClosure_finite (h : Chains.ActualFiniteRays act) : Chains.ActualFiniteRays act.scaleClosure := by
  intro X Y
  refine (h X Y).subset ?_
  rintro L ⟨f, hf, hf0, rfl⟩
  rcases hf with rfl | ⟨c, g, hg, rfl⟩
  · exact absurd rfl hf0
  have hc : c ≠ 0 := fun hc => hf0 (by rw [hc, zero_smul])
  have hg0 : g ≠ 0 := fun hg0 => hf0 (by rw [hg0, smul_zero])
  exact ⟨g, hg, hg0, Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) g⟩

end SymPlGH.Evaluation.Odd.Structure.ActualClass

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

/-- The underlying maps of a sum of maps of words are the sum of the underlying maps. -/
theorem aWords_sum_hom {L : Type} {f : L → C} {X Y : AWords f} {ι : Type*} (s : Finset ι) (g : ι → (X ⟶ Y)) :
    (∑ i ∈ s, g i).hom = ∑ i ∈ s, (g i).hom :=
  map_sum (AddMonoidHom.mk' (fun g : X ⟶ Y => g.hom) fun _ _ => rfl) g s

/-- **The actual maps of the words over an alphabet have finitely many rays** when the actual maps have: the maps of
words are the maps of their readings. -/
theorem aWordsAct_finite {L : Type} (f : L → C) (h : ActualFiniteRays act) : ActualFiniteRays (aWordsAct act f) := by
  intro X Y
  let φ : (aread f X ⟶ aread f Y) →ₗ[ℂ] (X ⟶ Y) :=
    { toFun := InducedCategory.homMk
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ((h (aread f X) (aread f Y)).image (Submodule.map φ)).subset ?_
  rintro _ ⟨g, hg, hg0, rfl⟩
  refine ⟨ℂ ∙ g.hom, ⟨g.hom, hg, fun h0 => hg0 (InducedCategory.hom_ext h0), rfl⟩, ?_⟩
  rw [Submodule.map_span, Set.image_singleton]
  rfl

/-- **A passage of the readings of two words is a passage of the words.** -/
def wordsPassage {L : Type} {f : L → C} {A B : AWords f} (p : Passage d (aread f A) (aread f B)) :
    Passage (AWords.dagger d f) A B where
  map := InducedCategory.homMk p.map
  unitary_left := by ext; exact p.unitary_left
  unitary_right := by ext; exact p.unitary_right

section Wires

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))

/-- **The chain datum on the words of the wires** (Section 44): the letters `W`, `Wᵛ` as one-letter words, the
cup, the cap, the seed and the positions of the chain datum, and the probes of two sides `kP`, `kQ` of the family as
one-letter words with their passages through the wires, for the scalar closure of the actual maps of the words. -/
def wireWordsChainData (kP kQ : Pk) :
    ChainData (AWords.dagger d (lobj X)) (aWordsAct act (lobj X)).scaleClosure where
  W := wrW X false
  Wd := wrW X true
  cup := cupWW X
  cap := capWW X
  cup_actual := ActualClass.mem_scaleClosure D.cup_actual
  cap_actual := ActualClass.mem_scaleClosure D.cap_actual
  snake_W := by ext; exact D.snake_W
  snake_Wd := by ext; exact D.snake_Wd
  seed := seedWW X
  seed_actual := ActualClass.mem_scaleClosure D.seed_actual
  seed_iso := by ext; exact D.seed_iso
  hL := D.hL
  hR := D.hR
  zL i := InducedCategory.homMk (D.zL i)
  zR j := InducedCategory.homMk (D.zR j)
  zL_idem i j := by
    have h := D.zL_idem i j
    split_ifs at h ⊢
    · ext; exact h
    · ext; exact h
  zR_idem i j := by
    have h := D.zR_idem i j
    split_ifs at h ⊢
    · ext; exact h
    · ext; exact h
  zL_actual i := ActualClass.mem_scaleClosure (D.zL_actual i)
  zR_actual j := ActualClass.mem_scaleClosure (D.zR_actual j)
  P := wordChain (d := d) X kP
  Q := wordChain (d := d) X kQ
  P_mul_actual := ActualClass.mem_scaleClosure (ChainData.FamilyLaws.mul_actual kP)
  P_unit_actual := ActualClass.mem_scaleClosure (ChainData.FamilyLaws.unit_actual kP)
  Q_mul_actual := ActualClass.mem_scaleClosure (ChainData.FamilyLaws.mul_actual kQ)
  Q_unit_actual := ActualClass.mem_scaleClosure (ChainData.FamilyLaws.unit_actual kQ)
  P_positions := ⟨fun i => by ext; exact (ChainData.FamilyLaws.positions kP).1 i,
    fun j => by ext; exact (ChainData.FamilyLaws.positions kP).2 j⟩
  Q_positions := ⟨fun i => by ext; exact (ChainData.FamilyLaws.positions kQ).1 i,
    fun j => by ext; exact (ChainData.FamilyLaws.positions kQ).2 j⟩
  R := wordsPassage (A := plW X kP) (B := wrW X false) (S kP).toW
  Rd := wordsPassage (A := plW X kP) (B := wrW X true) (S kP).toWd
  S := wordsPassage (A := plW X kQ) (B := wrW X false) (S kQ).toW
  Sd := wordsPassage (A := plW X kQ) (B := wrW X true) (S kQ).toWd
  R_actual := ActualClass.mem_scaleClosure (S kP).toW_actual
  Rd_actual := ActualClass.mem_scaleClosure (S kP).toWd_actual
  S_actual := ActualClass.mem_scaleClosure (S kQ).toW_actual
  Sd_actual := ActualClass.mem_scaleClosure (S kQ).toWd_actual
  R_mul := by ext; exact (ChainData.FamilyLaws.laws kP).mulW
  R_unit := by ext; exact (ChainData.FamilyLaws.laws kP).unitW
  Rd_mul := by ext; exact (ChainData.FamilyLaws.laws kP).mulWd
  Rd_unit := by ext; exact (ChainData.FamilyLaws.laws kP).unitWd
  S_mul := by ext; exact (ChainData.FamilyLaws.laws kQ).mulW
  S_unit := by ext; exact (ChainData.FamilyLaws.laws kQ).unitW
  Sd_mul := by ext; exact (ChainData.FamilyLaws.laws kQ).mulWd
  Sd_unit := by ext; exact (ChainData.FamilyLaws.laws kQ).unitWd
  R_seed := by ext; exact ChainData.FamilyLaws.seed kP
  S_seed := by ext; exact ChainData.FamilyLaws.seed kQ
  R_mate := by ext; exact (ChainData.FamilyLaws.laws kP).mate
  S_mate := by ext; exact (ChainData.FamilyLaws.laws kQ).mate
  finite := ActualClass.scaleClosure_finite (aWordsAct_finite (lobj X) D.finite)
  zL_sum := by ext; rw [aWords_sum_hom]; exact D.zL_sum
  zR_sum := by ext; rw [aWords_sum_hom]; exact D.zR_sum

/-- **The reading of a word of the wires as the word of the chain datum**: the identity on each letter. -/
def wireRead (kP kQ : Pk) : ∀ w : List Bool, aread (lobj X) ((wireWordsChainData X kP kQ).wordObj w) ⟶ D.wordObj w
  | [] => 𝟙 _
  | false :: w => D.letter false ◁ wireRead kP kQ w
  | true :: w => D.letter true ◁ wireRead kP kQ w

/-- The wire reading of every word is an isometry. -/
theorem wireRead_iso (kP kQ : Pk) : ∀ w : List Bool, wireRead X kP kQ w ≫ d.adjoint (wireRead X kP kQ w) = 𝟙 _
  | [] => by
    change 𝟙 _ ≫ d.adjoint (𝟙 _) = 𝟙 _
    rw [d.adjoint_id, Category.comp_id]
  | false :: w => by
    change D.letter false ◁ wireRead X kP kQ w ≫ d.adjoint (D.letter false ◁ wireRead X kP kQ w) = 𝟙 _
    rw [d.adjoint_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp, wireRead_iso kP kQ w,
      MonoidalCategory.whiskerLeft_id]
  | true :: w => by
    change D.letter true ◁ wireRead X kP kQ w ≫ d.adjoint (D.letter true ◁ wireRead X kP kQ w) = 𝟙 _
    rw [d.adjoint_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp, wireRead_iso kP kQ w,
      MonoidalCategory.whiskerLeft_id]

/-- The wire reading of every word is a coisometry. -/
theorem wireRead_adjoint_comp (kP kQ : Pk) :
    ∀ w : List Bool, d.adjoint (wireRead X kP kQ w) ≫ wireRead X kP kQ w = 𝟙 _
  | [] => by
    change d.adjoint (𝟙 _) ≫ 𝟙 _ = 𝟙 _
    rw [d.adjoint_id, Category.comp_id]
  | false :: w => by
    change d.adjoint (D.letter false ◁ wireRead X kP kQ w) ≫ D.letter false ◁ wireRead X kP kQ w = 𝟙 _
    rw [d.adjoint_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp, wireRead_adjoint_comp kP kQ w,
      MonoidalCategory.whiskerLeft_id]
  | true :: w => by
    change d.adjoint (D.letter true ◁ wireRead X kP kQ w) ≫ D.letter true ◁ wireRead X kP kQ w = 𝟙 _
    rw [d.adjoint_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp, wireRead_adjoint_comp kP kQ w,
      MonoidalCategory.whiskerLeft_id]

/-- The wire reading of every word is actual. -/
theorem wireRead_actual (kP kQ : Pk) : ∀ w : List Bool, wireRead X kP kQ w ∈ act.actual
  | [] => act.id_mem _
  | false :: w => act.whiskerLeft_mem _ (wireRead_actual kP kQ w)
  | true :: w => act.whiskerLeft_mem _ (wireRead_actual kP kQ w)

end Wires

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Decision.Spaces.Pair.TwistLines

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x))) {G : BimFunctor d F}

/-- **The twisted lines of the chain datum as twisted lines over the words of the wires**: the same slot
automorphisms, and the same twisted unitaries of the letters, the realization of a one-letter word being the
realization of its letter. -/
abbrev toWireWords (Tl : TwistLines D G) (kP kQ : Pk) :
    TwistLines (wireWordsChainData X kP kQ) (aWordsRealization G (lobj X)) where
  Gl := Tl.Gl
  mul := Tl.mul
  aut := Tl.aut
  aut_mul := Tl.aut_mul
  twist g b := match b with
    | false => Tl.twist g false
    | true => Tl.twist g true

end SymPlGH.Decision.Spaces.Pair.TwistLines
