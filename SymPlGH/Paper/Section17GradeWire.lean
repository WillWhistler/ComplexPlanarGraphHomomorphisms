module

public import SymPlGH.Paper.Section17AtNumbersSecondWire
public import SymPlGH.Paper.Section17ClosuresStrings
public import SymPlGH.Paper.Section17StepsClosures
public import SymPlGH.Paper.Section17StepsSlidingTheorem
public import SymPlGH.Paper.Section15StepsGrades
public import SymPlGH.Paper.Restored.CodeVacuumFlips
public import SymPlGH.Paper.Restored.CodeStrandLetter
public import SymPlGH.Evaluation.Ordinary.ClassCodeOpening

/-!
# The label wire of the grades of `H` and the colour wire

The grades of `H` (Theorem 17.5) are the atoms of the code of the class library of the lift (`codeAtomsOf`), and
the label wire `𝒢` of the grades is the code of the first opening in the basis of its copied idempotents
(`atomCopyCoordinates`), with its self-passage: a family of codes on one code (`gradeFamily`). The colour wire is
a carrier of this family (`colourCarrier`, the strand), passed by the grades; the grade map is the decomposition of
the colour wire by `𝒢` whose projections are the grade projections `P_γ` (`gradeMap`, from the reader of the atoms).
The zero grade is the vacuum atom (`zeroGrade`); every code crosses it literally (`zeroGrade_flips`, Lemma 17.6:
`k_0` passes unchanged), and `P_γ(a, a) = 1/|Γ|` (`gradeMap_diag`, Theorem 17.5(d)).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17GradeWire

open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates SymPlGH.Evaluation.Frames.CodeOpeningCoordinates.CopyCoordinates
open SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly SymPlGH.Decision.Spaces Word
open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker ComplexOrder
open SymPlGH.Evaluation.Odd.Structure

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M)

/-- The grades of `H`: the atoms of the code of the class library (Theorem 17.5). -/
abbrev liftGrades : CodeAtoms (Fin L.order) := codeAtomsOf (liftCodeModel L frt)

/-- The structural passage of the code alphabet of the grades. -/
abbrev gradePassageT : Passage (codeAlphabet (triangleDataOfLift L hdiag) (codePK (liftGrades L frt))) :=
  atomPassage (triangleDataOfLift L hdiag) (liftGrades L frt) (lift_four_passageNatural L hdiag frt)
    (lift_four_naturalLeft L hdiag frt) (codeTransportRays_of_lift L hdiag scale frt (liftCodeModel L frt))

/-- The laws of the self-passage of the label wire of the grades. -/
theorem gradeLaws :
    CodeSelfLaws (triangleDataOfLift L hdiag) (liftGrades L frt) (gradePassageT L hdiag scale frt) :=
  have := atoms_neZero (liftGrades L frt)
  atomSelfLaws (triangleDataOfLift L hdiag) (liftGrades L frt) (lift_four_passageNatural L hdiag frt)
    (lift_four_naturalLeft L hdiag frt) (codeTransportRays_of_lift L hdiag scale frt (liftCodeModel L frt))
    (endRailCoefficients_of_lift L hdiag scale frt (liftCodeModel L frt))
    (transpose_mem_code (liftCodeModel L frt))
    (code_comul (triangleDataOfLift L hdiag) (liftGrades L frt)
      (atom_selfCross_comm (triangleDataOfLift L hdiag) (liftGrades L frt) (lift_four_passageNatural L hdiag frt)
        (lift_four_naturalLeft L hdiag frt) (codeTransportRays_of_lift L hdiag scale frt (liftCodeModel L frt)))
      (selfCross_vac_left_all (atom_reader_natural (triangleDataOfLift L hdiag) (liftGrades L frt)
        (lift_four_passageNatural L hdiag frt) (lift_four_naturalLeft L hdiag frt)
        (codeTransportRays_of_lift L hdiag scale frt (liftCodeModel L frt))))
      (diagonalFiniteType_of_lift L hdiag scale frt (liftCodeModel L frt)))

/-- **The label wire `𝒢` of the grades** in the basis `k_γ` of its copied idempotents. -/
abbrev gradeCoords : CopyCoordinates (codeOpeningInput_of (triangleDataOfLift L hdiag) (liftGrades L frt)
    (gradePassageT L hdiag scale frt) (gradeLaws L hdiag scale frt)) :=
  atomCopyCoordinates (triangleDataOfLift L hdiag) (liftGrades L frt) (gradePassageT L hdiag scale frt)
    (gradeLaws L hdiag scale frt)

/-- **The family of codes of the label wire of the grades**: one code, `𝒢`, with its self-passage. -/
abbrev gradeFamily : CodeFamily Unit := (gradeCoords L hdiag scale frt).codeFamily

/-- The coordinates of the colour wire. -/
abbrev ColourIdx : Type := Index (codeAlphabet (triangleDataOfLift L hdiag) (codePK (liftGrades L frt))).dim strand

/-- **The colour wire**, a carrier of the family of the grades. -/
abbrev colourCarrier := (gradeCoords L hdiag scale frt).strandCarrier

/-- **The grade map** `γ ⊗ y ↦ P_γ y`, the decomposition of the colour wire by `𝒢`. -/
abbrev gradeMap : SymPlGH.Paper.StepsNumbering.Decomposition (gradeFamily L hdiag scale frt) ()
    (colourCarrier L hdiag scale frt) :=
  SymPlGH.Paper.Section15Steps.readerDecomposition (gradeFamily L hdiag scale frt) ()
    (atomReader (triangleDataOfLift L hdiag) (liftGrades L frt) (gradePassageT L hdiag scale frt)
      (gradeLaws L hdiag scale frt))

/-- **The zero grade**, the vacuum atom. -/
abbrev zeroGrade : (gradeFamily L hdiag scale frt).X () :=
  atomVac (triangleDataOfLift L hdiag) (liftGrades L frt) (gradePassageT L hdiag scale frt) (gradeLaws L hdiag scale frt)

/-- **The zero grade passes unchanged** (Lemma 17.6): every code crosses `k_0` literally. -/
theorem zeroGrade_flips : (gradeFamily L hdiag scale frt).PointFlips () (zeroGrade L hdiag scale frt) :=
  (gradeCoords L hdiag scale frt).selfPassage_vacuumFlips
    (atom_point_eq (triangleDataOfLift L hdiag) (liftGrades L frt) (gradePassageT L hdiag scale frt)
      (gradeLaws L hdiag scale frt))

/-- The grade projections are the atoms. -/
theorem gradeMap_Q (γ : (gradeFamily L hdiag scale frt).X ()) :
    (gradeMap L hdiag scale frt).Q (gradeFamily L hdiag scale frt) () γ =
      atomAt (triangleDataOfLift L hdiag) (liftGrades L frt) (gradePassageT L hdiag scale frt)
        (gradeLaws L hdiag scale frt) γ := by
  ext y y'
  rfl

/-- The number of grades. -/
theorem card_grades : Fintype.card ((gradeFamily L hdiag scale frt).X ()) = Fintype.card (liftGrades L frt).A := by
  show Fintype.card (Fin (gradeCoords L hdiag scale frt).k) = _
  rw [Fintype.card_fin]
  rfl

/-- **`P_γ(a, a) = 1/|Γ|`** (Theorem 17.5(d)). -/
theorem gradeMap_diag (γ : (gradeFamily L hdiag scale frt).X ()) (a : ColourIdx L hdiag frt) :
    (gradeMap L hdiag scale frt).Q (gradeFamily L hdiag scale frt) () γ a a =
      1 / (Fintype.card ((gradeFamily L hdiag scale frt).X ()) : ℂ) := by
  rw [gradeMap_Q, card_grades]
  exact (liftGrades L frt).diag_eq (classFlatInput L frt (liftCodeModel L frt)) _ a

/-- **The zero grade passes every string of colour wires unchanged**: the passage of `𝒢` through a word of colour
wires is literal at the input `k_0`. -/
theorem zeroGrade_passes_word (W : Word Unit) (y' : Index (codeAlphabet (triangleDataOfLift L hdiag)
      (codePK (liftGrades L frt))).dim W) (x : (gradeFamily L hdiag scale frt).X ())
    (y : Index (codeAlphabet (triangleDataOfLift L hdiag) (codePK (liftGrades L frt))).dim W) :
    ((gradeCoords L hdiag scale frt).wordCarrier W).pass () (y', x) (zeroGrade L hdiag scale frt, y) =
      if x = zeroGrade L hdiag scale frt ∧ y' = y then 1 else 0 := by
  have h := congrFun (congrFun ((gradeCoords L hdiag scale frt).wordPass_vacuumBlock W
    (atom_point_eq (triangleDataOfLift L hdiag) (liftGrades L frt) (gradePassageT L hdiag scale frt)
      (gradeLaws L hdiag scale frt)) x) y') y
  simp only [passageBlock] at h
  change (gradeCoords L hdiag scale frt).wordPass W (y', x) (zeroGrade L hdiag scale frt, y) = _
  rw [h]
  split_ifs with h1 h2 h2 <;> simp_all [Matrix.one_apply]
  exact h2 rfl

open SymPlGH.Paper.StepsNumbering SymPlGH.Paper.Section17Steps in
/-- **Lemma 17.10 (the zero grade keeps its number), at the grades of `H`.** With `|Γ| = n + 2` numbers, for the
zero grade `k_0` and every number `i`, the element `z_0 = ι_i(k_0)` of the algebra of numberings `𝒩` is equal to its
square; it passes every string of colour wires unchanged; it is central; and on `z_0 𝒩`,
`η ι_i(k_δ) = [δ = 0] η` for all `η` and all grades `δ`. -/
theorem zero_grade_keeps_its_number_H_core (n : ℕ) (full : Fintype.card (liftGrades L frt).A = n + 2)
    (i : Fin (n + 2)) :
    (gradeFamily L hdiag scale frt).regularProjection () n *ᵥ
        iota (gradeFamily L hdiag scale frt) () n i (zeroGrade L hdiag scale frt) =
      iota (gradeFamily L hdiag scale frt) () n i (zeroGrade L hdiag scale frt) ∧
    numProd (gradeFamily L hdiag scale frt) () n (iota (gradeFamily L hdiag scale frt) () n i
        (zeroGrade L hdiag scale frt)) (iota (gradeFamily L hdiag scale frt) () n i (zeroGrade L hdiag scale frt)) =
      iota (gradeFamily L hdiag scale frt) () n i (zeroGrade L hdiag scale frt) ∧
    (∀ (W : Word Unit) y' k y, ∑ a, projectedMatrixPassage ((gradeFamily L hdiag scale frt).regularProjection () n)
          (orderedCablePassage (((gradeCoords L hdiag scale frt).wordCarrier W).pass ()) (n + 2)) (y', k) (a, y) *
          iota (gradeFamily L hdiag scale frt) () n i (zeroGrade L hdiag scale frt) a =
        if y' = y then iota (gradeFamily L hdiag scale frt) () n i (zeroGrade L hdiag scale frt) k else 0) ∧
    (∀ w, numProd (gradeFamily L hdiag scale frt) () n
        (iota (gradeFamily L hdiag scale frt) () n i (zeroGrade L hdiag scale frt)) w =
      numProd (gradeFamily L hdiag scale frt) () n w
        (iota (gradeFamily L hdiag scale frt) () n i (zeroGrade L hdiag scale frt))) ∧
    (∀ η, numProd (gradeFamily L hdiag scale frt) () n
        (iota (gradeFamily L hdiag scale frt) () n i (zeroGrade L hdiag scale frt)) η = η →
      ∀ δ, numProd (gradeFamily L hdiag scale frt) () n η (iota (gradeFamily L hdiag scale frt) () n i δ) =
        if δ = zeroGrade L hdiag scale frt then η else 0) := by
  have full' : Fintype.card ((gradeFamily L hdiag scale frt).X ()) = n + 2 := by rw [card_grades, full]
  obtain ⟨h1, h2, h3, h4, h5⟩ := zero_grade_keeps_its_number (gradeFamily L hdiag scale frt) () n full'
    (zeroGrade L hdiag scale frt) (zeroGrade_flips L hdiag scale frt) i
  exact ⟨h1, h2, fun W => h3 ((gradeCoords L hdiag scale frt).wordCarrier W)
    (zeroGrade_passes_word L hdiag scale frt W), h4, h5⟩

/-- The vector `1` of the colour wire is fixed by the projection of the zero grade (Theorem 17.5(a)). -/
theorem gradeMap_zero_ones :
    (gradeMap L hdiag scale frt).Q (gradeFamily L hdiag scale frt) () (zeroGrade L hdiag scale frt) *ᵥ
      (fun _ => (1 : ℂ)) = fun _ => 1 := by
  rw [gradeMap_Q]
  show (liftGrades L frt).P ((Fintype.equivFin (liftGrades L frt).A).symm (Fintype.equivFin (liftGrades L frt).A
    (liftGrades L frt).vac)) *ᵥ _ = _
  rw [Equiv.symm_apply_apply]
  exact (liftGrades L frt).unit

open SymPlGH.Paper.StepsNumbering SymPlGH.Paper.Section17Steps SymPlGH.Paper.StepsNumbers in
/-- **Lemma 17.11 (the projections at the numbers), at the grades of `H`.** With `|Γ| = n + 2` numbers, the grade
map of the colour wire and the projections at the numbers `P̂_γ = Theta γ`, on strings `P̂^{(r)}_γ = thetaStr k r γ`:

* (i) the `P̂_γ` are projections, pairwise orthogonal, with sum `1`, commuting with both actions; on a string of
  colour wires the `P̂^{(r)}_γ` are projections, pairwise orthogonal with sum `1` at every wire, and commute with one
  another and with both actions;
* (ii) on `z_0 𝒩` (for the number `i₀` of the zero grade), `P̂_{i₀} = 1 ⊗ P_0` and
  `P̂_γ (η ⊗ 1) = [γ = i₀] η ⊗ 1`;
* (iii) eq. (17.second-wire), with the entries `P^𝒢_{δ'δ}` of the passage of the grades;
* (iv) eq. (17.diagonals): `(1 ⊗ e_a^*) P̂_γ (η ⊗ e_a) = η/|Γ|` and
  `(1 ⊗ (e_a ⊗ e_a)^*) P̂^{(1)}_γ P̂^{(2)}_{γ'} (η ⊗ e_a ⊗ e_a) = η/|Γ|²`. -/
theorem projections_at_numbers_H_core (n : ℕ) (full : Fintype.card (liftGrades L frt).A = n + 2) :
    (((∀ i, CommutesBoth (gradeFamily L hdiag scale frt) () n ((colourCarrier L hdiag scale frt).pass ())
          ((colourCarrier L hdiag scale frt).pass ()) (Theta (gradeFamily L hdiag scale frt) () n
            (gradeMap L hdiag scale frt) i)) ∧
      (∀ i, (Theta (gradeFamily L hdiag scale frt) () n (gradeMap L hdiag scale frt) i)ᴴ =
        Theta (gradeFamily L hdiag scale frt) () n (gradeMap L hdiag scale frt) i) ∧
      (∀ i j, Theta (gradeFamily L hdiag scale frt) () n (gradeMap L hdiag scale frt) i *
          Theta (gradeFamily L hdiag scale frt) () n (gradeMap L hdiag scale frt) j =
        if i = j then Theta (gradeFamily L hdiag scale frt) () n (gradeMap L hdiag scale frt) i else 0) ∧
      ∑ i, Theta (gradeFamily L hdiag scale frt) () n (gradeMap L hdiag scale frt) i =
        (gradeFamily L hdiag scale frt).regularProjection () n ⊗ₖ (1 : Matrix (ColourIdx L hdiag frt) (ColourIdx L hdiag frt) ℂ)) ∧
     (∀ k r, r < k → ∀ i, CommutesBoth (gradeFamily L hdiag scale frt) () n
        ((strCarrier (gradeFamily L hdiag scale frt) (fun _ => colourCarrier L hdiag scale frt) k).pass ())
        ((strCarrier (gradeFamily L hdiag scale frt) (fun _ => colourCarrier L hdiag scale frt) k).pass ())
        (thetaStr (gradeFamily L hdiag scale frt) () n (fun _ => colourCarrier L hdiag scale frt)
          (fun _ => gradeMap L hdiag scale frt) k r i)) ∧
     (∀ k r, r < k →
        (∀ i, (thetaStr (gradeFamily L hdiag scale frt) () n (fun _ => colourCarrier L hdiag scale frt)
            (fun _ => gradeMap L hdiag scale frt) k r i)ᴴ =
          thetaStr (gradeFamily L hdiag scale frt) () n (fun _ => colourCarrier L hdiag scale frt)
            (fun _ => gradeMap L hdiag scale frt) k r i) ∧
        (∀ i i', thetaStr (gradeFamily L hdiag scale frt) () n (fun _ => colourCarrier L hdiag scale frt)
              (fun _ => gradeMap L hdiag scale frt) k r i *
            thetaStr (gradeFamily L hdiag scale frt) () n (fun _ => colourCarrier L hdiag scale frt)
              (fun _ => gradeMap L hdiag scale frt) k r i' =
          if i = i' then thetaStr (gradeFamily L hdiag scale frt) () n (fun _ => colourCarrier L hdiag scale frt)
            (fun _ => gradeMap L hdiag scale frt) k r i else 0) ∧
        ∑ i, thetaStr (gradeFamily L hdiag scale frt) () n (fun _ => colourCarrier L hdiag scale frt)
            (fun _ => gradeMap L hdiag scale frt) k r i =
          (gradeFamily L hdiag scale frt).regularProjection () n ⊗ₖ
            (1 : Matrix (Str (ColourIdx L hdiag frt) k) (Str (ColourIdx L hdiag frt) k) ℂ)) ∧
     (∀ k r r', r < r' → r' < k → ∀ i i',
        thetaStr (gradeFamily L hdiag scale frt) () n (fun _ => colourCarrier L hdiag scale frt)
            (fun _ => gradeMap L hdiag scale frt) k r i *
          thetaStr (gradeFamily L hdiag scale frt) () n (fun _ => colourCarrier L hdiag scale frt)
            (fun _ => gradeMap L hdiag scale frt) k r' i' =
        thetaStr (gradeFamily L hdiag scale frt) () n (fun _ => colourCarrier L hdiag scale frt)
            (fun _ => gradeMap L hdiag scale frt) k r' i' *
          thetaStr (gradeFamily L hdiag scale frt) () n (fun _ => colourCarrier L hdiag scale frt)
            (fun _ => gradeMap L hdiag scale frt) k r i)) ∧
    (∀ (i₀ : Fin (n + 2)) (η : (Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) → ℂ),
      InN (gradeFamily L hdiag scale frt) () n η →
      prod (gradeFamily L hdiag scale frt) () n
          (iota (gradeFamily L hdiag scale frt) () n i₀ (zeroGrade L hdiag scale frt)) η = η →
        (∀ v : ColourIdx L hdiag frt → ℂ, Theta (gradeFamily L hdiag scale frt) () n (gradeMap L hdiag scale frt) i₀ *ᵥ
            (fun q => η q.1 * v q.2) =
          fun q => η q.1 * ((gradeMap L hdiag scale frt).Q (gradeFamily L hdiag scale frt) ()
            (zeroGrade L hdiag scale frt) *ᵥ v) q.2) ∧
        ∀ γ, Theta (gradeFamily L hdiag scale frt) () n (gradeMap L hdiag scale frt) γ *ᵥ (fun q => η q.1) =
          if γ = i₀ then (fun q => η q.1) else (0 : (Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) × ColourIdx L hdiag frt → ℂ)) ∧
    (∀ (γ : Fin (n + 2)) (η : (Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) → ℂ),
      InN (gradeFamily L hdiag scale frt) () n η → ∀ y y' : ColourIdx L hdiag frt → ℂ,
      thetaAfter (gradeFamily L hdiag scale frt) () n (colourCarrier L hdiag scale frt) (gradeMap L hdiag scale frt)
          γ *ᵥ (fun q => η q.1.1 * y q.1.2 * y' q.2) =
        ∑ δ, ∑ δ', fun q : ((Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) × ColourIdx L hdiag frt) × ColourIdx L hdiag frt =>
          prod (gradeFamily L hdiag scale frt) () n η (iota (gradeFamily L hdiag scale frt) () n γ δ) q.1.1 *
          (passageBlock ((colourCarrier L hdiag scale frt).pass ()) δ' δ *ᵥ y) q.1.2 *
          ((gradeMap L hdiag scale frt).Q (gradeFamily L hdiag scale frt) () δ' *ᵥ y') q.2) ∧
    (∀ (γ : Fin (n + 2)) (η : (Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) → ℂ),
      InN (gradeFamily L hdiag scale frt) () n η → ∀ (a : ColourIdx L hdiag frt) k,
        ∑ k', Theta (gradeFamily L hdiag scale frt) () n (gradeMap L hdiag scale frt) γ (k, a) (k', a) * η k' =
          η k / ((n + 2 : ℕ) : ℂ)) ∧
    (∀ (γ γ' : Fin (n + 2)) (η : (Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) → ℂ),
      InN (gradeFamily L hdiag scale frt) () n η → ∀ (a : ColourIdx L hdiag frt) k,
        ∑ k', ((Theta (gradeFamily L hdiag scale frt) () n (gradeMap L hdiag scale frt) γ ⊗ₖ
            (1 : Matrix (ColourIdx L hdiag frt) (ColourIdx L hdiag frt) ℂ)) *
          thetaAfter (gradeFamily L hdiag scale frt) () n (colourCarrier L hdiag scale frt)
            (gradeMap L hdiag scale frt) γ') ((k, a), a) ((k', a), a) * η k' = η k / ((n + 2 : ℕ) : ℂ) ^ 2) := by
  have full' : Fintype.card ((gradeFamily L hdiag scale frt).X ()) = n + 2 := by rw [card_grades, full]
  obtain ⟨hi, hii, hiii, hiv⟩ := projections_at_numbers_printed (gradeFamily L hdiag scale frt) () n full'
    (colourCarrier L hdiag scale frt) (gradeMap L hdiag scale frt)
  have hdg : ∀ δ a, (gradeMap L hdiag scale frt).Q (gradeFamily L hdiag scale frt) () δ a a =
      1 / ((n + 2 : ℕ) : ℂ) := by
    intro δ a
    rw [gradeMap_diag, full']
  obtain ⟨hiv1, hiv2⟩ := hiv hdg
  refine ⟨hi, fun i₀ η hη hz => ?_, hiii, hiv1, hiv2⟩
  obtain ⟨h1, h2⟩ := hii (zeroGrade L hdiag scale frt) (zeroGrade_flips L hdiag scale frt) i₀ η hη hz
  refine ⟨h1, fun γ => ?_⟩
  have := h2 (fun _ => 1) (gradeMap_zero_ones L hdiag scale frt) γ
  simpa using this

/-- **With one grade** there is nothing to adjoin (Section 17.6): the zero grade is the only grade, its projection
is the identity, `P_0 = 1`, so that the projection at the number `0` is `P̂_0 = 1`, and its diagonal entries are
`1 = 1/|Γ|`. -/
theorem one_grade (h : Fintype.card (liftGrades L frt).A = 1) :
    (∀ γ : (gradeFamily L hdiag scale frt).X (), γ = zeroGrade L hdiag scale frt) ∧
    (gradeMap L hdiag scale frt).Q (gradeFamily L hdiag scale frt) () (zeroGrade L hdiag scale frt) = 1 ∧
    ∀ a, (gradeMap L hdiag scale frt).Q (gradeFamily L hdiag scale frt) () (zeroGrade L hdiag scale frt) a a = 1 := by
  have h' : Fintype.card ((gradeFamily L hdiag scale frt).X ()) = 1 := by rw [card_grades, h]
  have uniq : ∀ γ : (gradeFamily L hdiag scale frt).X (), γ = zeroGrade L hdiag scale frt := fun γ =>
    Fintype.card_le_one_iff.mp h'.le γ _
  have hQ : (gradeMap L hdiag scale frt).Q (gradeFamily L hdiag scale frt) () (zeroGrade L hdiag scale frt) = 1 := by
    have hs := (gradeMap L hdiag scale frt).sum
    have e : ∑ γ : (gradeFamily L hdiag scale frt).X (), (gradeMap L hdiag scale frt).Q
        (gradeFamily L hdiag scale frt) () γ =
        (gradeMap L hdiag scale frt).Q (gradeFamily L hdiag scale frt) () (zeroGrade L hdiag scale frt) := by
      rw [Fintype.sum_eq_single (zeroGrade L hdiag scale frt)]
      intro γ hγ
      exact absurd (uniq γ) hγ
    rw [← e]
    exact hs
  refine ⟨uniq, hQ, fun a => ?_⟩
  rw [hQ, Matrix.one_apply_eq]

/-- **The COPY cup of the colour wire is a map of carriers**: the grades pass the cup `∑_a e_a ⊗ e_a`. -/
theorem colour_cup_hom :
    CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC (gradeFamily L hdiag scale frt))
      ((colourCarrier L hdiag scale frt).tensor (colourCarrier L hdiag scale frt))
      (SymPlGH.Evaluation.Odd.Fine.copyCupMat (ColourIdx L hdiag frt)) :=
  SymPlGH.Evaluation.Odd.Fine.hom_copyCupMat
    (atom_strandCarrier_magic (triangleDataOfLift L hdiag) (liftGrades L frt) (gradePassageT L hdiag scale frt)
      (gradeLaws L hdiag scale frt))
    (atom_strandCarrier_rowUnit (triangleDataOfLift L hdiag) (liftGrades L frt) (gradePassageT L hdiag scale frt)
      (gradeLaws L hdiag scale frt))

open SymPlGH.Paper.StepsNumbering SymPlGH.Paper.Section17Steps SymPlGH.Paper.StepsNumbers in
/-- **Lemma 17.12 (closures), at the grades of `H`.** With `|Γ| = n + 2` numbers, let `Y = X_1 ⋯ X_k` be a string
of colour wires and `X` a map of `𝒩 ⊗ Y` that commutes with both actions. Then the closure `clos(X)` is the
multiplication by a central element `ζ = clos(X) 1_𝒩`; at every base point `e`, with `s_e² = dim e𝒩`,
`ρ_e(ζ) = s_e⁻² tr(X | e𝒩 ⊗ Y)`; the closure at a base point is a positive functional on the maps that commute with
both actions, and it vanishes on `X^* X` only if `X` vanishes on `e𝒩 ⊗ Y`. -/
theorem closures_H_core (n : ℕ) (k : ℕ) :
    (∀ X : Matrix ((Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) × Str (ColourIdx L hdiag frt) k)
        ((Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) × Str (ColourIdx L hdiag frt) k) ℂ,
      CommutesBoth (gradeFamily L hdiag scale frt) () n
        ((strCarrier (gradeFamily L hdiag scale frt) (fun _ => colourCarrier L hdiag scale frt) k).pass ())
        ((strCarrier (gradeFamily L hdiag scale frt) (fun _ => colourCarrier L hdiag scale frt) k).pass ()) X →
      IsCentral (gradeFamily L hdiag scale frt) () n
        (closedValue (gradeFamily L hdiag scale frt) () n X *ᵥ (gradeFamily L hdiag scale frt).regularUnit () n) ∧
      closedValue (gradeFamily L hdiag scale frt) () n X =
        leftMulM ((gradeFamily L hdiag scale frt).regularMul () n)
          (closedValue (gradeFamily L hdiag scale frt) () n X *ᵥ (gradeFamily L hdiag scale frt).regularUnit () n) *
          (gradeFamily L hdiag scale frt).regularProjection () n ∧
      ∀ e, BasePoint (gradeFamily L hdiag scale frt) () n e →
        0 < (leftMulM ((gradeFamily L hdiag scale frt).regularMul () n) e *
          (gradeFamily L hdiag scale frt).regularProjection () n).trace ∧
        ∃ ρ : ℂ, prod (gradeFamily L hdiag scale frt) () n e
            (closedValue (gradeFamily L hdiag scale frt) () n X *ᵥ
              (gradeFamily L hdiag scale frt).regularUnit () n) = ρ • e ∧
          ρ = (X * leftAct (gradeFamily L hdiag scale frt) () n e).trace /
            (leftMulM ((gradeFamily L hdiag scale frt).regularMul () n) e *
              (gradeFamily L hdiag scale frt).regularProjection () n).trace) ∧
    (∀ T : Matrix ((Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) × Str (ColourIdx L hdiag frt) k)
        ((Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) × Str (ColourIdx L hdiag frt) k) ℂ,
      CommutesBoth (gradeFamily L hdiag scale frt) () n
        ((strCarrier (gradeFamily L hdiag scale frt) (fun _ => colourCarrier L hdiag scale frt) k).pass ())
        ((strCarrier (gradeFamily L hdiag scale frt) (fun _ => colourCarrier L hdiag scale frt) k).pass ()) T →
      T.PosSemidef →
      ∀ e, BasePoint (gradeFamily L hdiag scale frt) () n e → ∀ ρ : ℂ,
        prod (gradeFamily L hdiag scale frt) () n e
          (closedValue (gradeFamily L hdiag scale frt) () n T *ᵥ (gradeFamily L hdiag scale frt).regularUnit () n) =
          ρ • e →
        0 ≤ ρ ∧ ∀ X : Matrix ((Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) × Str (ColourIdx L hdiag frt) k)
            ((Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) × Str (ColourIdx L hdiag frt) k) ℂ,
          T = Xᴴ * X → ρ = 0 → X * leftAct (gradeFamily L hdiag scale frt) () n e = 0) :=
  closures_of_cupVec (gradeFamily L hdiag scale frt) () n _
    (cupVec_str (gradeFamily L hdiag scale frt) () n (fun _ => colourCarrier L hdiag scale frt)
      (fun _ => colour_cup_hom L hdiag scale frt) k)

end SymPlGH.Paper.Section17GradeWire
