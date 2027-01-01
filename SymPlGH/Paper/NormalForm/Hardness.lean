module

public import SymPlGH.Paper.NormalForm.HardnessWitness
public import SymPlGH.Paper.Formula.Peel
public import SymPlGH.Paper.Choices.Producers

/-!
# A block with no normal form is `#P`-hard

Theorem B. Let `P` be a complete looped
block: a zero-free symmetric matrix on at least one colour. If its problem is
not `#P`-hard, the structural reduction passes: the prime purification of Lemma 18.4 passes the class tests of
Theorem 20.2 (`m1Pass_of_notHard`), the lift at an admissible power (Section 20) is not hard either, and by the
separation and sign laws (Theorems 22.8 and 23.3) the lift has an ordinary presentation, which absorption
(Lemma 25.1) makes reduced. This is a passing run, and a passing run gives a normal form of the
block, read over the algebraic numbers (`ordinaryRunForm`). So a complete
looped block with no normal form is `#P`-hard (`hard_of_not_hasNormalForm`).
The run is a run witness of that normal form (`exists_runWitness_of_not_hard`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Assembly SymPlGH.Paper.Formula SymPlGH.Paper.Choices
open scoped BigOperators

/-- A presentation of a table carries over to an equal table, with its mode
and reduction. -/
theorem exists_ordinary_reduced_of_eq {m : ℕ} {D D' : Fin m → Fin m → ℂ} (h : D = D')
    (G : GridPresentation D) (ord : G.IsOrdinary) (red : G.Reduced) :
    ∃ G' : GridPresentation D', G'.IsOrdinary ∧ G'.Reduced := by
  subst h
  exact ⟨G, ord, red⟩

/-- The complex table of a presentation is the image of its matrix over the
algebraic numbers under the fixed embedding. -/
theorem entry_ordinary_eq {q : ℕ} (P : Presentation q) :
    (EdgeProblem.ordinary P).entry = fun x y => SymPlGH.Bridge.qbarComplexEmbedding
      (P.denotation.table x y) := rfl

/-- **A block that is not `#P`-hard has a passing run** (Theorem B): a run of the structural reduction on its complex
table whose purification passes the class tests and whose lift has a reduced ordinary
presentation. -/
theorem exists_passing_run_of_not_hard {q : ℕ} (P : Presentation q) (hq : 0 < q)
    (zeroFree : ∀ i j, P.interaction.table i j ≠ 0) (notHard : ¬ IsTuringHard P) :
    ∃ (R : OrdinaryRun (EdgeProblem.ordinary P).entry) (_ : M1Pass R.B)
      (G : GridPresentation R.lift.table), G.IsOrdinary ∧ G.Reduced := by
  obtain ⟨P', zf, sp, toSpecial, hpur⟩ := exists_ordinaryPurification P zeroFree
  have notHard' : ¬ IsTuringHard (EdgeProblem.ordinary P').member.2 := toSpecial.not_hard notHard
  have pass := m1Pass_of_notHard rectangularRank SymPlGH.Structure.Rectangular.profileNecessity
    (.ordinary P') ⟨hq, hq⟩ zf sp notHard'
  obtain ⟨k, power⟩ := exists_liftPower (EdgeProblem.ordinary P').entry hq hq zf sp
  let I : OrdinaryLift.Input q := ⟨P', hq, zf, sp, pass.2, k, power⟩
  have toLift : Transfers (.ordinary P') (.ordinary I.lift) :=
    ⟨I.fp_of_lift, ordinaryLiftReverse I⟩
  obtain ⟨G0, mode⟩ := EdgeProblem.hasPresentation_of_hasGrid
    (gridStructure _ (I.lifted pass.1) (toLift.not_hard notHard'))
  let R : OrdinaryRun (EdgeProblem.ordinary P).entry :=
    ⟨(EdgeProblem.ordinary P').entry, hpur, Choices.OrdinaryLift.liftData I⟩
  obtain ⟨G, ord, red⟩ := exists_ordinary_reduced_of_eq (Choices.OrdinaryLift.liftData_table I).symm
    G0.absorb (G0.absorb_isOrdinary mode) G0.absorb_reduced
  exact ⟨R, pass, G, ord, red⟩

/-- **The normal form of a block that is not `#P`-hard, with its run
witness.** A complete looped block whose problem is not `#P`-hard has a normal
form over the algebraic numbers, and a passing run of the structural reduction
is a run witness of it. -/
theorem exists_runWitness_of_not_hard {q : ℕ} (P : Presentation q) (hq : 0 < q)
    (zeroFree : ∀ i j, P.interaction.table i j ≠ 0) (notHard : ¬ IsTuringHard P) :
    ∃ F : NormalForm P.denotation.table, Nonempty
      (F.RunWitness SymPlGH.Bridge.qbarComplexEmbedding) := by
  obtain ⟨R, pass, G, ord, red⟩ := exists_passing_run_of_not_hard P hq zeroFree notHard
  have hA : ∀ x y, SymPlGH.Bridge.qbarComplexEmbedding (P.denotation.table x y) ≠ 0 := fun x y =>
    (map_ne_zero _).mpr ((map_ne_zero _).mpr (zeroFree x y))
  exact ⟨ordinaryRunForm (A := P.denotation.table) hA R pass.2 hq G ord red,
    ⟨ordinaryRunWitness (A := P.denotation.table) hA R pass hq G ord red⟩⟩

/-- **A block with no normal form is `#P`-hard** (Theorem B). If a zero-free symmetric matrix on at
least one colour has no
normal form over the algebraic numbers, its problem is `#P`-hard. -/
theorem hard_of_not_hasNormalForm {q : ℕ} (P : Presentation q) (hq : 0 < q)
    (zeroFree : ∀ i j, P.interaction.table i j ≠ 0) (h : ¬ HasNormalForm P.denotation.table) :
    IsTuringHard P := by
  by_contra notHard
  obtain ⟨F, -⟩ := exists_runWitness_of_not_hard P hq zeroFree notHard
  exact h ⟨F⟩

/-- A complete looped block is `#P`-hard or has a normal form. -/
theorem hard_or_hasNormalForm {q : ℕ} (P : Presentation q) (hq : 0 < q)
    (zeroFree : ∀ i j, P.interaction.table i j ≠ 0) :
    IsTuringHard P ∨ HasNormalForm P.denotation.table := by
  by_cases h : HasNormalForm P.denotation.table
  · exact Or.inr h
  · exact Or.inl (hard_of_not_hasNormalForm P hq zeroFree h)

end SymPlGH.Paper
