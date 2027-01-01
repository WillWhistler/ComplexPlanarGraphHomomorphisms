module

public import SymPlGH.Evaluation.Odd.Record.FamLiftPairTie
public import SymPlGH.Evaluation.Odd.Record.FamVacProjRule
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacFamily
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeLiftTieGrade
public import SymPlGH.Evaluation.Odd.Structure.ShorePairFamLiftSq
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Util.KernelRefl

/-!
# The passage of a vacuum lift through the squares of two probes, cut by the range of their total-zero lifts
(Lemma 15.16)

Lemma 15.16 (the crossings of the lifts are symmetric; the codes live on the word of the total-zero lifts, with
realisable mutual symmetries), Lemma 15.17 (the projection rule over the whole bank).

For chain data on words in the letters `W`, `Wᵛ`, an object `A` with passages through the letters, two probes with
realizations `ι₁`, `ι₂` and total-zero lifts `u₁`, `u₂` of their squares:

* `sqLiftIncl`, `sqRincl`, `sqProbePass`: the inclusion `j` of the two lifts into the squares of the probes, the
  realization of the squares, and the passages of the squares through the letters;
* `sqLift_tie`: **`A` is tied with the squares on the range `Π = jᴴ j`** when it is tied with the word of the lifts and
  the range projection passes by the projection rule (`wordCrossTie_cut`);
* `cross_cut_of_tie`, `sqLift_cut`: **on `Π`, the passage of `A` through the squares is the adjoint of the crossing of
  the squares through `A`**, when the passage is unitary; `sqLift_cut_sides`, `sqLift_cut_lifts`,
  `sqLift_cut_lifts_heq`: the same for probe sides and total-zero lifts of length two;
* `famLift_two`, `famGradeIncl`, `famGradeCross`: the total-zero lifts of the shores have
  length two; the inclusion of two of them into the squares of the probes (`famLiftSqIncl`); the crossing of the
  squares through a vacuum lift;
* `famGrade_word`, `famGrade_unitary`, `famGrade_cutW`: at the chain datum of a cell with the letters of all the
  shores, for the vacuum lift of a shore `k₀` and the probes of shores `k₁`, `k₂`: the passage of the strand through
  the squares is the compressed cabled passage, it is unitary, and on the range of the total-zero lifts of `k₁`, `k₂`
  it is the adjoint of the crossing of the squares through the vacuum lift (`famBothPair_tie`,
  `famVacLift_projRule`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

section GradeCut

universe u v

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- **A unitary passage tied with a crossing on a self-adjoint range is the adjoint of the crossing there**: from
`(Π ▷ A) Q W = Π ▷ A` and `W Wᴴ = 1`, `W (Π ▷ A) = Qᴴ (Π ▷ A)`. -/
theorem cross_cut_of_tie {A B : C} (W : A ⊗ B ⟶ B ⊗ A) (Q : B ⊗ A ⟶ A ⊗ B) (Pi : B ⟶ B)
    (hPi : d.adjoint Pi = Pi) (hW : W ≫ d.adjoint W = 𝟙 _) (h : (Pi ▷ A) ≫ Q ≫ W = Pi ▷ A) :
    W ≫ (Pi ▷ A) = d.adjoint Q ≫ (Pi ▷ A) := by
  have h1 : (Pi ▷ A) ≫ Q = (Pi ▷ A) ≫ d.adjoint W :=
    calc (Pi ▷ A) ≫ Q = (Pi ▷ A) ≫ Q ≫ W ≫ d.adjoint W := by rw [hW, Category.comp_id]
      _ = ((Pi ▷ A) ≫ Q ≫ W) ≫ d.adjoint W := by simp only [Category.assoc]
      _ = (Pi ▷ A) ≫ d.adjoint W := by rw [h]
  have h2 := congrArg d.adjoint h1
  simp only [adjoint_comp', adjoint_whiskerRight', adjoint_adjoint', hPi] at h2
  exact h2.symm

/-- **The inclusion of the two total-zero lifts into the squares of the two probes**, `(u₁ ⊗ u₂)` followed by the
right unitors of the squares. -/
abbrev sqLiftIncl {P₁ P₂ R₁ R₂ : C} (u₁ : R₁ ⟶ P₁ ⊗ (P₁ ⊗ 𝟙_ C)) (u₂ : R₂ ⟶ P₂ ⊗ (P₂ ⊗ 𝟙_ C)) :
    R₁ ⊗ R₂ ⟶ (P₁ ⊗ P₁) ⊗ (P₂ ⊗ P₂) :=
  (u₁ ≫ (P₁ ◁ (ρ_ P₁).hom)) ⊗ₘ (u₂ ≫ (P₂ ◁ (ρ_ P₂).hom))

/-- **The realization of the squares of two probes** from realizations of the probes. -/
abbrev sqRincl {P₁ P₂ : C} {T₁ T₂ : List Bool} (ι₁ : P₁ ⟶ D.wordObj T₁) (ι₂ : P₂ ⟶ D.wordObj T₂) :
    (P₁ ⊗ P₁) ⊗ (P₂ ⊗ P₂) ⟶ D.wordObj ((T₁ ++ T₁) ++ (T₂ ++ T₂)) :=
  (((ι₁ ⊗ₘ ι₁) ≫ D.appendInv T₁ T₁) ⊗ₘ ((ι₂ ⊗ₘ ι₂) ≫ D.appendInv T₂ T₂)) ≫ D.appendInv (T₁ ++ T₁) (T₂ ++ T₂)

/-- The passages of the squares of two probes through a letter. -/
abbrev sqProbePass {P₁ P₂ : C} (lp₁ : ∀ b, Passage d P₁ (D.letter b)) (lp₂ : ∀ b, Passage d P₂ (D.letter b))
    (b : Bool) :
    Passage d ((P₁ ⊗ P₁) ⊗ (P₂ ⊗ P₂)) (D.letter b) :=
  ((lp₁ b).tensorLeft (lp₁ b)).tensorLeft ((lp₂ b).tensorLeft (lp₂ b))

/-- **The passage through a realized word, compressed from the cabled passage, is unitary.** -/
theorem rincl_wordCross_unitary {L : Type} (A : Alpha.Realized D L) {X : C} {q : ∀ b, Passage d X (D.letter b)}
    (rule : A.Rule q) (w : FreeMonoidalCategory L) :
    wordCross D q (A.rincl w) ≫ d.adjoint (wordCross D q (A.rincl w)) = 𝟙 _ := by
  have h := ((A.rLetters rule).word w).unitary_left
  rw [A.word_map rule w] at h
  exact h

without_info_trees
variable {A P₁ P₂ R₁ R₂ : C} {p : ∀ b, Passage d A (D.letter b)} {wA : List Bool} {iA : A ⟶ D.wordObj wA}
  {T₁ T₂ : List Bool} (ι₁ : P₁ ⟶ D.wordObj T₁) (ι₂ : P₂ ⟶ D.wordObj T₂)
  (lp₁ : ∀ b, Passage d P₁ (D.letter b)) (lp₂ : ∀ b, Passage d P₂ (D.letter b))
  (u₁ : R₁ ⟶ P₁ ⊗ (P₁ ⊗ 𝟙_ C)) (u₂ : R₂ ⟶ P₂ ⊗ (P₂ ⊗ 𝟙_ C))
  (iso₁ : u₁ ≫ d.adjoint u₁ = 𝟙 R₁) (iso₂ : u₂ ≫ d.adjoint u₂ = 𝟙 R₂)
  (pp₁ : ∀ b, Passage d (P₁ ⊗ (P₁ ⊗ 𝟙_ C)) (D.letter b)) (pp₂ : ∀ b, Passage d (P₂ ⊗ (P₂ ⊗ 𝟙_ C)) (D.letter b))
  (hpp₁ : ∀ b, (pp₁ b).map = ((lp₁ b).tensorLeft ((lp₁ b).tensorLeft (Passage.ofUnit _))).map)
  (hpp₂ : ∀ b, (pp₂ b).map = ((lp₂ b).tensorLeft ((lp₂ b).tensorLeft (Passage.ofUnit _))).map)
  (comm₁ : ∀ b, ((d.adjoint u₁ ≫ u₁) ▷ D.letter b) ≫ (pp₁ b).map = (pp₁ b).map ≫ (D.letter b ◁ (d.adjoint u₁ ≫ u₁)))
  (comm₂ : ∀ b, ((d.adjoint u₂ ≫ u₂) ▷ D.letter b) ≫ (pp₂ b).map = (pp₂ b).map ≫ (D.letter b ◁ (d.adjoint u₂ ≫ u₂)))
  (r₁ : ∀ b, Passage d R₁ (D.letter b)) (r₂ : ∀ b, Passage d R₂ (D.letter b))
  (hr₁ : ∀ b, (r₁ b).map = ((pp₁ b).restrict u₁ iso₁ (comm₁ b)).map)
  (hr₂ : ∀ b, (r₂ b).map = ((pp₂ b).restrict u₂ iso₂ (comm₂ b)).map)

include hpp₁ hr₁ in
/-- The restricted passage of one probe is natural along the inclusion of its total-zero lift into the square of the
probe. -/
theorem sqLift_objNatural₁ (b : Bool) :
    ObjNatural (r₁ b) ((lp₁ b).tensorLeft (lp₁ b)) (u₁ ≫ (P₁ ◁ (ρ_ P₁).hom)) := by
  have comm' : ((d.adjoint u₁ ≫ u₁) ▷ D.letter b) ≫
      ((lp₁ b).tensorLeft ((lp₁ b).tensorLeft (Passage.ofUnit _))).map =
      ((lp₁ b).tensorLeft ((lp₁ b).tensorLeft (Passage.ofUnit _))).map ≫ (D.letter b ◁ (d.adjoint u₁ ≫ u₁)) := by
    rw [← hpp₁ b]; exact comm₁ b
  refine lift_objNatural (lp₁ b) u₁ iso₁ comm' (r₁ b) ?_
  rw [hr₁ b]
  change (u₁ ▷ D.letter b) ≫ (pp₁ b).map ≫ (D.letter b ◁ d.adjoint u₁) =
    (u₁ ▷ D.letter b) ≫ ((lp₁ b).tensorLeft ((lp₁ b).tensorLeft (Passage.ofUnit _))).map ≫
      (D.letter b ◁ d.adjoint u₁)
  rw [hpp₁ b]

include hpp₁ hpp₂ hr₁ hr₂ in
/-- The tensor of the two restricted passages is natural along the inclusion of the two total-zero lifts into the
squares of the probes. -/
theorem sqLift_objNatural (b : Bool) :
    ObjNatural ((r₁ b).tensorLeft (r₂ b)) (sqProbePass D lp₁ lp₂ b) (sqLiftIncl u₁ u₂) :=
  ObjNatural.tensor (sqLift_objNatural₁ D lp₁ u₁ iso₁ pp₁ hpp₁ comm₁ r₁ hr₁ b)
    (sqLift_objNatural₁ D lp₂ u₂ iso₂ pp₂ hpp₂ comm₂ r₂ hr₂ b)

include iso₁ iso₂ in
/-- The inclusion of the two total-zero lifts into the squares of the probes is an isometry. -/
theorem sqLiftIncl_iso : sqLiftIncl u₁ u₂ ≫ d.adjoint (sqLiftIncl u₁ u₂) = 𝟙 _ :=
  tensorBr_iso _ _ (unitorIncl_iso _ iso₁) (unitorIncl_iso _ iso₂)

/-- The range projection of the inclusion of the two total-zero lifts is self-adjoint. -/
theorem sqLiftRange_adjoint :
    d.adjoint (d.adjoint (sqLiftIncl u₁ u₂) ≫ sqLiftIncl u₁ u₂) = d.adjoint (sqLiftIncl u₁ u₂) ≫ sqLiftIncl u₁ u₂ := by
  simp only [adjoint_comp', adjoint_adjoint']

/-- **The inclusion of the two total-zero lifts followed by the realization of the squares of the probes is the
realization of the two lifts**, up to the coherence of the realization words. -/
theorem sqLiftIncl_rincl :
    sqLiftIncl u₁ u₂ ≫ sqRincl D ι₁ ι₂ =
      (((u₁ ≫ ((ι₁ ⊗ₘ ((ι₁ ⊗ₘ 𝟙 (𝟙_ C)) ≫ D.appendInv T₁ [])) ≫ D.appendInv T₁ (T₁ ++ []))) ⊗ₘ
        (u₂ ≫ ((ι₂ ⊗ₘ ((ι₂ ⊗ₘ 𝟙 (𝟙_ C)) ≫ D.appendInv T₂ [])) ≫ D.appendInv T₂ (T₂ ++ [])))) ≫
          D.appendInv (T₁ ++ (T₁ ++ [])) (T₂ ++ (T₂ ++ []))) ≫
        eqToHom (congrArg₂ (fun t t' => D.wordObj (t ++ t')) (congrArg (fun t => T₁ ++ t) (List.append_nil T₁))
          (congrArg (fun t => T₂ ++ t) (List.append_nil T₂))) :=
  tensor_rincl_eq D _ _ _ (congrArg (fun t => T₁ ++ t) (List.append_nil T₁)) (powIncl_two_eq D ι₁ u₁) _ _ _
    (congrArg (fun t => T₂ ++ t) (List.append_nil T₂)) (powIncl_two_eq D ι₂ u₂)

without_info_trees
variable (hiB : sqRincl D ι₁ ι₂ ≫ d.adjoint (sqRincl D ι₁ ι₂) = 𝟙 _) (hiBact : sqRincl D ι₁ ι₂ ∈ act.actual)
  (hu₁act : u₁ ∈ act.actual) (hu₂act : u₂ ∈ act.actual)
  (hRule : ∀ M : D.wordObj ((T₁ ++ T₁) ++ (T₂ ++ T₂)) ⟶ D.wordObj ((T₁ ++ T₁) ++ (T₂ ++ T₂)), M ∈ act.actual →
    ∀ t : ℂ, (t • M) ≫ (t • M) = t • M → WordNatural (D.cablePassage p) (t • M))
  (htie : WordCrossTie D p iA (fun b => (r₁ b).tensorLeft (r₂ b))
    (((u₁ ≫ ((ι₁ ⊗ₘ ((ι₁ ⊗ₘ 𝟙 (𝟙_ C)) ≫ D.appendInv T₁ [])) ≫ D.appendInv T₁ (T₁ ++ []))) ⊗ₘ
      (u₂ ≫ ((ι₂ ⊗ₘ ((ι₂ ⊗ₘ 𝟙 (𝟙_ C)) ≫ D.appendInv T₂ [])) ≫ D.appendInv T₂ (T₂ ++ [])))) ≫
        D.appendInv (T₁ ++ (T₁ ++ [])) (T₂ ++ (T₂ ++ []))))

include iso₁ iso₂ hiB hiBact hu₁act hu₂act hRule in
/-- **The range projection of the two total-zero lifts passes the passage of `A` through the squares of the probes**,
by the projection rule for the actual idempotent realizing it. -/
theorem sqLiftRange_rule :
    (A ◁ (d.adjoint (sqLiftIncl u₁ u₂) ≫ sqLiftIncl u₁ u₂)) ≫ wordCross D p (sqRincl D ι₁ ι₂) =
      wordCross D p (sqRincl D ι₁ ι₂) ≫ ((d.adjoint (sqLiftIncl u₁ u₂) ≫ sqLiftIncl u₁ u₂) ▷ A) := by
  have hj := sqLiftIncl_iso u₁ u₂ iso₁ iso₂
  have hjact : sqLiftIncl u₁ u₂ ∈ act.actual :=
    Alpha.actual_tensorHom act (act.comp_mem hu₁act (act.whiskerLeft_mem _ (act.rightUnitor_mem _)))
      (act.comp_mem hu₂act (act.whiskerLeft_mem _ (act.rightUnitor_mem _)))
  have hidem : (d.adjoint (sqRincl D ι₁ ι₂) ≫ (d.adjoint (sqLiftIncl u₁ u₂) ≫ sqLiftIncl u₁ u₂) ≫ sqRincl D ι₁ ι₂) ≫
      (d.adjoint (sqRincl D ι₁ ι₂) ≫ (d.adjoint (sqLiftIncl u₁ u₂) ≫ sqLiftIncl u₁ u₂) ≫ sqRincl D ι₁ ι₂) =
      d.adjoint (sqRincl D ι₁ ι₂) ≫ (d.adjoint (sqLiftIncl u₁ u₂) ≫ sqLiftIncl u₁ u₂) ≫ sqRincl D ι₁ ι₂ := by
    simp only [Category.assoc, reassoc_of% hiB, reassoc_of% hj]
  have hN := hRule _ (act.comp_mem (act.adjoint_mem hiBact)
      (act.comp_mem (act.comp_mem (act.adjoint_mem hjact) hjact) hiBact)) 1 (by rw [one_smul]; exact hidem)
  unfold WordNatural at hN
  rw [one_smul] at hN
  exact wordCross_rule_of D p (sqRincl D ι₁ ι₂) hiB _ (D.cablePassage p _) rfl hN

include hpp₁ hpp₂ hr₁ hr₂ iso₁ iso₂ hiB hiBact hu₁act hu₂act hRule htie in
/-- **The tie of `A` with the squares of two probes on the range of the two total-zero lifts**
(Section 15): `A` tied with the word of the lifts, included isometrically in the squares by a map natural for the
passages, whose range projection passes the passage of `A`. -/
theorem sqLift_tie :
    (A ◁ (d.adjoint (sqLiftIncl u₁ u₂) ≫ sqLiftIncl u₁ u₂)) ≫ wordCross D p (sqRincl D ι₁ ι₂) ≫
        wordCross D (sqProbePass D lp₁ lp₂) iA = A ◁ (d.adjoint (sqLiftIncl u₁ u₂) ≫ sqLiftIncl u₁ u₂) ∧
      ((d.adjoint (sqLiftIncl u₁ u₂) ≫ sqLiftIncl u₁ u₂) ▷ A) ≫ wordCross D (sqProbePass D lp₁ lp₂) iA ≫
        wordCross D p (sqRincl D ι₁ ι₂) = (d.adjoint (sqLiftIncl u₁ u₂) ≫ sqLiftIncl u₁ u₂) ▷ A := by
  have hj := sqLiftIncl_iso u₁ u₂ iso₁ iso₂
  have ht := wordCrossTie_of_eq D _ (congrArg (fun t => T₁ ++ t) (List.append_nil T₁))
    (congrArg (fun t => T₂ ++ t) (List.append_nil T₂)) _ (sqLiftIncl_rincl D ι₁ ι₂ u₁ u₂) htie
  exact wordCrossTie_cut D hj (sqLift_objNatural D lp₁ lp₂ u₁ u₂ iso₁ iso₂ pp₁ pp₂ hpp₁ hpp₂ comm₁ comm₂ r₁ r₂ hr₁ hr₂)
    (sqLiftRange_rule D ι₁ ι₂ u₁ u₂ iso₁ iso₂ hiB hiBact hu₁act hu₂act hRule) (adjoint_comp_idem_of_iso _ _ hj) ht

include hpp₁ hpp₂ hr₁ hr₂ iso₁ iso₂ hiB hiBact hu₁act hu₂act hRule htie in
/-- **The passage of `A` through the squares of two probes on the range of the two total-zero lifts is the adjoint of
the crossing of the squares through `A`** (Section 15), when the passage is unitary. -/
theorem sqLift_cut (hW : wordCross D p (sqRincl D ι₁ ι₂) ≫ d.adjoint (wordCross D p (sqRincl D ι₁ ι₂)) = 𝟙 _) :
    wordCross D p (sqRincl D ι₁ ι₂) ≫ ((d.adjoint (sqLiftIncl u₁ u₂) ≫ sqLiftIncl u₁ u₂) ▷ A) =
      d.adjoint (wordCross D (sqProbePass D lp₁ lp₂) iA) ≫ ((d.adjoint (sqLiftIncl u₁ u₂) ≫ sqLiftIncl u₁ u₂) ▷ A) :=
  cross_cut_of_tie _ _ _ (sqLiftRange_adjoint u₁ u₂) hW
    (sqLift_tie D ι₁ ι₂ lp₁ lp₂ u₁ u₂ iso₁ iso₂ pp₁ pp₂ hpp₁ hpp₂ comm₁ comm₂ r₁ r₂ hr₁ hr₂ hiB hiBact hu₁act hu₂act
      hRule htie).2

end GradeCut

section GradeCutSides

universe u' v'

without_info_trees
variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- `sqLift_cut` for two probe sides, their letter passages and the passages of their squares. -/
theorem sqLift_cut_sides {A : C} {p : ∀ b, Passage d A (D.letter b)} {wA : List Bool} {iA : A ⟶ D.wordObj wA}
    {T₁ T₂ : List Bool} {s₁ s₂ : D.ProbeSide} (ι₁ : s₁.probe.obj ⟶ D.wordObj T₁) (ι₂ : s₂.probe.obj ⟶ D.wordObj T₂)
    {R₁ R₂ : C} (u₁ : R₁ ⟶ s₁.probe.obj ⊗ (s₁.probe.obj ⊗ 𝟙_ C)) (u₂ : R₂ ⟶ s₂.probe.obj ⊗ (s₂.probe.obj ⊗ 𝟙_ C))
    (iso₁ : u₁ ≫ d.adjoint u₁ = 𝟙 R₁) (iso₂ : u₂ ≫ d.adjoint u₂ = 𝟙 R₂)
    (comm₁ : ∀ b, ((d.adjoint u₁ ≫ u₁) ▷ D.letter b) ≫ (s₁.powerPassage b 2).map =
      (s₁.powerPassage b 2).map ≫ (D.letter b ◁ (d.adjoint u₁ ≫ u₁)))
    (comm₂ : ∀ b, ((d.adjoint u₂ ≫ u₂) ▷ D.letter b) ≫ (s₂.powerPassage b 2).map =
      (s₂.powerPassage b 2).map ≫ (D.letter b ◁ (d.adjoint u₂ ≫ u₂)))
    (r₁ : ∀ b, Passage d R₁ (D.letter b)) (r₂ : ∀ b, Passage d R₂ (D.letter b))
    (hr₁ : ∀ b, (r₁ b).map = ((s₁.powerPassage b 2).restrict u₁ iso₁ (comm₁ b)).map)
    (hr₂ : ∀ b, (r₂ b).map = ((s₂.powerPassage b 2).restrict u₂ iso₂ (comm₂ b)).map)
    (hiB : sqRincl D ι₁ ι₂ ≫ d.adjoint (sqRincl D ι₁ ι₂) = 𝟙 _) (hiBact : sqRincl D ι₁ ι₂ ∈ act.actual)
    (hu₁act : u₁ ∈ act.actual) (hu₂act : u₂ ∈ act.actual)
    (hRule : ∀ M : D.wordObj ((T₁ ++ T₁) ++ (T₂ ++ T₂)) ⟶ D.wordObj ((T₁ ++ T₁) ++ (T₂ ++ T₂)), M ∈ act.actual →
      ∀ t : ℂ, (t • M) ≫ (t • M) = t • M → WordNatural (D.cablePassage p) (t • M))
    (htie : WordCrossTie D p iA (fun b => (r₁ b).tensorLeft (r₂ b))
      (((u₁ ≫ ((ι₁ ⊗ₘ ((ι₁ ⊗ₘ 𝟙 (𝟙_ C)) ≫ D.appendInv T₁ [])) ≫ D.appendInv T₁ (T₁ ++ []))) ⊗ₘ
        (u₂ ≫ ((ι₂ ⊗ₘ ((ι₂ ⊗ₘ 𝟙 (𝟙_ C)) ≫ D.appendInv T₂ [])) ≫ D.appendInv T₂ (T₂ ++ [])))) ≫
          D.appendInv (T₁ ++ (T₁ ++ [])) (T₂ ++ (T₂ ++ []))))
    (hW : wordCross D p (sqRincl D ι₁ ι₂) ≫ d.adjoint (wordCross D p (sqRincl D ι₁ ι₂)) = 𝟙 _) :
    wordCross D p (sqRincl D ι₁ ι₂) ≫ ((d.adjoint (sqLiftIncl u₁ u₂) ≫ sqLiftIncl u₁ u₂) ▷ A) =
      d.adjoint (wordCross D (sqProbePass D s₁.letterPassage s₂.letterPassage) iA) ≫
        ((d.adjoint (sqLiftIncl u₁ u₂) ≫ sqLiftIncl u₁ u₂) ▷ A) :=
  sqLift_cut D ι₁ ι₂ s₁.letterPassage s₂.letterPassage u₁ u₂ iso₁ iso₂ (fun b => s₁.powerPassage b 2)
    (fun b => s₂.powerPassage b 2) (fun _ => rfl) (fun _ => rfl) comm₁ comm₂ r₁ r₂ hr₁ hr₂ hiB hiBact hu₁act hu₂act
    hRule htie hW

end GradeCutSides

section GradeCutLifts

universe u'' v''

without_info_trees
variable {C : Type u''} [Category.{v''} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- **The cut for two total-zero lifts of squares of probes of a family**: `sqLift_cut` with the lifts `X₁`, `X₂` of
length two, realized by the powers of the realizations of their probes. -/
theorem sqLift_cut_lifts {A : C} {p : ∀ b, Passage d A (D.letter b)} {wA : List Bool} {iA : A ⟶ D.wordObj wA}
    {Pk : Type} {S : Pk → D.ProbeSide} (real : ∀ k, ProbeRealization D (S k)) (k₁ k₂ : Pk)
    (X₁ : TotalZeroLift (S k₁)) (X₂ : TotalZeroLift (S k₂)) (hn₁ : X₁.n = 2) (hn₂ : X₂.n = 2)
    (u₁ : X₁.range ⟶ (S k₁).probe.obj ⊗ ((S k₁).probe.obj ⊗ 𝟙_ C))
    (u₂ : X₂.range ⟶ (S k₂).probe.obj ⊗ ((S k₂).probe.obj ⊗ 𝟙_ C))
    (hu₁ : X₁.incl ≫ eqToHom (congrArg (S k₁).power hn₁) = u₁)
    (hu₂ : X₂.incl ≫ eqToHom (congrArg (S k₂).power hn₂) = u₂)
    (hiB : sqRincl D (real k₁).incl (real k₂).incl ≫ d.adjoint (sqRincl D (real k₁).incl (real k₂).incl) = 𝟙 _)
    (hiBact : sqRincl D (real k₁).incl (real k₂).incl ∈ act.actual)
    (hRule : ∀ M : D.wordObj (((real k₁).word ++ (real k₁).word) ++ ((real k₂).word ++ (real k₂).word)) ⟶
      D.wordObj (((real k₁).word ++ (real k₁).word) ++ ((real k₂).word ++ (real k₂).word)), M ∈ act.actual →
      ∀ t : ℂ, (t • M) ≫ (t • M) = t • M → WordNatural (D.cablePassage p) (t • M))
    (htie : WordCrossTie D p iA (fun b => (X₁.letterPassage b).tensorLeft (X₂.letterPassage b))
      (((X₁.incl ≫ Alpha.powIncl real k₁ X₁.n) ⊗ₘ (X₂.incl ≫ Alpha.powIncl real k₂ X₂.n)) ≫
        (D.appendIso _ _).inv))
    (hW : wordCross D p (sqRincl D (real k₁).incl (real k₂).incl) ≫
      d.adjoint (wordCross D p (sqRincl D (real k₁).incl (real k₂).incl)) = 𝟙 _) :
    wordCross D p (sqRincl D (real k₁).incl (real k₂).incl) ≫
        ((d.adjoint (sqLiftIncl u₁ u₂) ≫ sqLiftIncl u₁ u₂) ▷ A) =
      d.adjoint (wordCross D (sqProbePass D (S k₁).letterPassage (S k₂).letterPassage) iA) ≫
        ((d.adjoint (sqLiftIncl u₁ u₂) ≫ sqLiftIncl u₁ u₂) ▷ A) := by
  obtain ⟨n₁, R₁, incl₁, act₁, iso₁, passes₁⟩ := X₁
  obtain ⟨n₂, R₂, incl₂, act₂, iso₂, passes₂⟩ := X₂
  dsimp only at hn₁ hn₂ hu₁ hu₂ htie u₁ u₂ ⊢
  cases hn₁
  cases hn₂
  simp only [eqToHom_refl, Category.comp_id] at hu₁ hu₂
  subst hu₁ hu₂
  exact sqLift_cut_sides D (real k₁).incl (real k₂).incl incl₁ incl₂ iso₁ iso₂ passes₁ passes₂ _ _
    (fun _ => rfl) (fun _ => rfl) hiB hiBact act₁ act₂ hRule htie hW

/-- The inclusion of a total-zero lift of length two carried along its length is a map into the square of its probe
heterogeneously equal to the inclusion. -/
theorem incl_eqToHom_of_heq {s : D.ProbeSide} (X : TotalZeroLift s) (hn : X.n = 2)
    (u : X.range ⟶ s.probe.obj ⊗ (s.probe.obj ⊗ 𝟙_ C)) (hu : HEq X.incl u) :
    X.incl ≫ eqToHom (congrArg s.power hn) = u := by
  revert hn u hu
  obtain ⟨n, R, incl, -, -, -⟩ := X
  intro hn u hu
  dsimp only at hn hu ⊢
  revert u hu
  cases hn
  intro u hu
  simp only [eqToHom_refl, Category.comp_id]
  exact eq_of_heq hu

/-- `sqLift_cut_lifts` for inclusions `u₁`, `u₂` into the squares heterogeneously equal to the inclusions of the
lifts. -/
theorem sqLift_cut_lifts_heq {A : C} {p : ∀ b, Passage d A (D.letter b)} {wA : List Bool} {iA : A ⟶ D.wordObj wA}
    {Pk : Type} {S : Pk → D.ProbeSide} (real : ∀ k, ProbeRealization D (S k)) (k₁ k₂ : Pk)
    (X₁ : TotalZeroLift (S k₁)) (X₂ : TotalZeroLift (S k₂)) (hn₁ : X₁.n = 2) (hn₂ : X₂.n = 2)
    (u₁ : X₁.range ⟶ (S k₁).probe.obj ⊗ ((S k₁).probe.obj ⊗ 𝟙_ C))
    (u₂ : X₂.range ⟶ (S k₂).probe.obj ⊗ ((S k₂).probe.obj ⊗ 𝟙_ C))
    (hu₁ : HEq X₁.incl u₁) (hu₂ : HEq X₂.incl u₂)
    (hiB : sqRincl D (real k₁).incl (real k₂).incl ≫ d.adjoint (sqRincl D (real k₁).incl (real k₂).incl) = 𝟙 _)
    (hiBact : sqRincl D (real k₁).incl (real k₂).incl ∈ act.actual)
    (hRule : ∀ M : D.wordObj (((real k₁).word ++ (real k₁).word) ++ ((real k₂).word ++ (real k₂).word)) ⟶
      D.wordObj (((real k₁).word ++ (real k₁).word) ++ ((real k₂).word ++ (real k₂).word)), M ∈ act.actual →
      ∀ t : ℂ, (t • M) ≫ (t • M) = t • M → WordNatural (D.cablePassage p) (t • M))
    (htie : WordCrossTie D p iA (fun b => (X₁.letterPassage b).tensorLeft (X₂.letterPassage b))
      (((X₁.incl ≫ Alpha.powIncl real k₁ X₁.n) ⊗ₘ (X₂.incl ≫ Alpha.powIncl real k₂ X₂.n)) ≫
        (D.appendIso _ _).inv))
    (hW : wordCross D p (sqRincl D (real k₁).incl (real k₂).incl) ≫
      d.adjoint (wordCross D p (sqRincl D (real k₁).incl (real k₂).incl)) = 𝟙 _) :
    wordCross D p (sqRincl D (real k₁).incl (real k₂).incl) ≫
        ((d.adjoint (sqLiftIncl u₁ u₂) ≫ sqLiftIncl u₁ u₂) ▷ A) =
      d.adjoint (wordCross D (sqProbePass D (S k₁).letterPassage (S k₂).letterPassage) iA) ≫
        ((d.adjoint (sqLiftIncl u₁ u₂) ≫ sqLiftIncl u₁ u₂) ▷ A) :=
  sqLift_cut_lifts D real k₁ k₂ X₁ X₂ hn₁ hn₂ u₁ u₂ (incl_eqToHom_of_heq D X₁ hn₁ u₁ hu₁)
    (incl_eqToHom_of_heq D X₂ hn₂ u₂ hu₂) hiB hiBact hRule htie hW

end GradeCutLifts

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed

section Family

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1)
  (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
    Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

set_option hygiene false in
local macro "Fm" : term => `(M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv)

set_option hygiene false in
local macro "Act" : term => `(pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)

set_option hygiene false in
local macro "Ext" : term => `(famExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)

set_option hygiene false in
local macro "Sides" : term => `(famSides M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)

set_option hygiene false in
local macro "VacLift" : term =>
  `(famVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀)

set_option hygiene false in
local macro "UReal" : term =>
  `(famUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)

set_option hygiene false in
local macro "Lift" : term => `(M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
  (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
  (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀))

set_option hygiene false in
local macro "LiftN" : term => `(M.famLift_n d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
  (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
  (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀))

/-- The total-zero lifts of the probes of the shores have length two. -/
theorem famLift_two (k : Fin (Fm).hR ⊕ Fin (Fm).hL) : ((Lift) k).n = 2 := (LiftN) k

set_option hygiene false in
local macro "EDag" : term => `(ReadWords.dagger (ReadWords.extRead (Act) (Fm).toShores.read)
  (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))

set_option hygiene false in
local macro "VAlph" : term =>
  `(famVacAlphabet M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)

set_option hygiene false in
local macro "VFam" : term =>
  `(famVacFamily M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw h_vv c₀ lxfer)

set_option hygiene false in
local macro "GW" k₁:term:max k₂:term:max : term =>
  `(((FreeMonoidalCategory.of (Sum.inr (Sum.inl $k₁)) ⊗ FreeMonoidalCategory.of
  (Sum.inr (Sum.inl $k₁))) ⊗ (FreeMonoidalCategory.of (Sum.inr (Sum.inl $k₂)) ⊗
    FreeMonoidalCategory.of (Sum.inr (Sum.inl $k₂))) : FreeMonoidalCategory (Bool ⊕ ((Fin (Fm).hR ⊕ Fin (Fm).hL) ⊕
      (Fin (Fm).hR ⊕ Fin (Fm).hL)))))

set_option hygiene false in
local macro "SqR" k₁:term:max k₂:term:max : term => `(sqRincl (Ext) ((UReal) $k₁).toReal.incl ((UReal) $k₂).toReal.incl)

set_option hygiene false in
local macro "LSqE" k:term:max : term => `(M.famLiftSqIncl d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
  (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
  (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) $k)

/-- **The crossing of the squares of the probes of the shores `k₁`, `k₂` through the vacuum lift of `k₀`.** -/
abbrev famGradeCross (k₀ k₁ k₂ : Fin (Fm).hR ⊕ Fin (Fm).hL) :=
  wordCross (Ext) (sqProbePass (Ext) ((Sides) k₁).letterPassage ((Sides) k₂).letterPassage)
    (Detectors.Alpha.lincl (fun k => ((UReal) k).toReal) (VacLift) (.inr (.inr k₀)))

set_option hygiene false in
local macro "PiG" k₁:term:max k₂:term:max : term => `(((EDag).adjoint (sqLiftIncl (LSqE $k₁) (LSqE $k₂)) ≫
  sqLiftIncl (LSqE $k₁) (LSqE $k₂)))

include l₀ hl₀ r₀ hr₀ h_vv in
set_option maxRecDepth 2000 in
/-- The word of the vacuum lift at the square of two grades is the word crossing of the letter passage at the squared
range. -/
theorem famGrade_word (lxfer : LocalToFine D period M.X hl hr) (k₀ k₁ k₂ : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    (((VFam).letters k₀).word (GW k₁ k₂)).map = wordCross (Ext) ((VacLift) k₀).letterPassage (SqR k₁ k₂) := by
  kernel_exact Detectors.Alpha.Realized.word_map _ ((VFam).rule k₀) (GW k₁ k₂)

include l₀ hl₀ r₀ hr₀ h_vv in
set_option maxRecDepth 2000 in
/-- The word crossing of the vacuum lift through the squared range is an isometry. -/
theorem famGrade_unitary (lxfer : LocalToFine D period M.X hl hr) (k₀ k₁ k₂ : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    wordCross (Ext) ((VacLift) k₀).letterPassage (SqR k₁ k₂) ≫
      (EDag).adjoint (wordCross (Ext) ((VacLift) k₀).letterPassage (SqR k₁ k₂)) = 𝟙 _ := by
  kernel_exact rincl_wordCross_unitary (Ext) _ ((VFam).rule k₀) (GW k₁ k₂)

include l₀ hl₀ r₀ hr₀ h_vv in
set_option maxRecDepth 2000 in
set_option maxHeartbeats 420000 in
/-- The word crossing of the vacuum lift through the squared range, cut by the range of the total-zero lifts, is the
adjoint crossing through the square of the two probes cut by the same range. -/
theorem famGrade_cutW (lxfer : LocalToFine D period M.X hl hr) (k₀ k₁ k₂ : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    wordCross (Ext) ((VacLift) k₀).letterPassage (SqR k₁ k₂) ≫ ((PiG k₁ k₂) ▷ ((VacLift) k₀).range) =
      (EDag).adjoint (wordCross (Ext) (sqProbePass (Ext) ((Sides) k₁).letterPassage ((Sides) k₂).letterPassage)
        (Detectors.Alpha.lincl (fun k => ((UReal) k).toReal) (VacLift) (.inr (.inr k₀)))) ≫
        ((PiG k₁ k₂) ▷ ((VacLift) k₀).range) := by
  kernel_exact sqLift_cut_lifts_heq (Ext) (fun k => ((UReal) k).toReal) k₁ k₂ ((Lift) k₁) ((Lift) k₂)
    (famLift_two M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ k₁)
    (famLift_two M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ k₂)
    (LSqE k₁) (LSqE k₂) HEq.rfl HEq.rfl
    ((VAlph).rincl_iso (GW k₁ k₂)) ((VAlph).rincl_actual (GW k₁ k₂))
    (fun _ hM t ht => famVacLift_projRule M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw h_vv c₀ lxfer k₀ hM t ht)
    (famBothPair_tie M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
      lxfer (.inr k₀) (.inl k₁) (.inl k₂))
    (famGrade_unitary M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
      lxfer k₀ k₁ k₂)

end Family

end SymPlGH.Evaluation.Odd.Record
