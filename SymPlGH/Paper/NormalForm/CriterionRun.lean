module

public import SymPlGH.Paper.NormalForm.HardnessConverse
public import SymPlGH.Paper.Statement.Lettered
public import SymPlGH.Paper.NormalForm.Hardness

/-!
# A block in normal form is in FP or `#P`-hard by the type of its Hadamard part

For a nonbipartite block in normal form, the structural reduction passes
(Sections 20 and 40, `passes_iff_hasNormalForm`): the purification passes
the class tests at every purification (`NormalForm.m1Pass_of_purification`),
the lift at an admissible power has a reduced ordinary presentation, and the
zero sheet of that presentation is a periodic lift with transfers both ways to
the block (Theorem B, Corollary 4.6 and Theorem 25.5). Its type is the type of the
Hadamard part of the form (Section 47, through a run witness). By
Theorem C the block is in FP when the Hadamard part has finite type and
`#P`-hard otherwise.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Assembly
open SymPlGH.Paper.Choices SymPlGH.FiniteType

/-- A reduced ordinary presentation carries over to an equal table, with the
type of its zero sheet. -/
theorem exists_sheet_of_eq {m : ℕ} {D D' : Fin m → Fin m → ℂ} (h : D = D') (G : GridPresentation D)
    (ord : G.IsOrdinary) (red : G.Reduced) :
    ∃ G' : GridPresentation D', G'.IsOrdinary ∧ G'.Reduced ∧
      (OrdinaryFRT (G'.ordinarySheet fun _ => false) ↔
        OrdinaryFRT (G.ordinarySheet fun _ => false)) := by
  subst h
  exact ⟨G, ord, red, Iff.rfl⟩

/-- The zero sheet of an ordinary edge has finite raw type exactly when the
sheet of its presentation at the zero word has. -/
theorem zeroSheet_frt_iff {q : ℕ} (P : Presentation q)
    (G : GridPresentation (EdgeProblem.ordinary P).entry) :
    (EdgeProblem.zeroSheet (.ordinary P) G).FRT ↔ OrdinaryFRT (G.ordinarySheet fun _ => false) := by
  change OrdinaryFRT (Matrix.of (Formula.ordinaryZeroSheet P G).interaction.table) ↔ _
  refine (ordinaryFRT_map_iff _ (Formula.ordinaryZeroSheet P
    G).field.complexEmbedding).symm.trans ?_
  exact ordinaryFRT_submatrix_iff (G.ordinarySheet fun _ => false) (Fintype.equivFin _).symm

namespace NormalForm

variable {q : ℕ}

/-- **The sheet of a block in normal form** (Theorem B, Corollary 4.6, Theorem 25.5 and Section 47): a periodic lift,
with transfers both ways to the block, whose finite type is that of the Hadamard part of the form for any admissible
multiplicities. -/
theorem exists_sheet (Q : Presentation q) (F : NormalForm Q.denotation.table) :
    ∃ (m : ℕ) (P₀ : Presentation m), (EdgeProblem.ordinary P₀).IsSheet ∧
      Transfers (.ordinary Q) (.ordinary P₀) ∧
      ∀ {n : Fin F.twins → ℕ}, F.Admissible n →
        (SymPlGH.Paper.FiniteType (F.hadamardPart n) ↔ (EdgeProblem.ordinary P₀).FRT) := by
  classical
  have hq : 0 < q := F.card_pos
  have hA : ∀ x y, Q.denotation.table x y ≠ 0 := F.entry_ne_zero
  have symm : ∀ x y, Q.denotation.table x y = Q.denotation.table y x := F.entry_symm
  have zeroFree : ∀ i j, Q.interaction.table i j ≠ 0 := fun i j h => hA i j (by
    change Q.field.intoQbar (Q.interaction.table i j) = 0
    rw [h, map_zero])
  obtain ⟨P', zf, sp, toSpecial, hpur⟩ := exists_ordinaryPurification Q zeroFree
  have pass := F.m1Pass_of_purification qbarι hpur
  obtain ⟨k, power⟩ := exists_liftPower (EdgeProblem.ordinary P').entry hq hq zf sp
  let I : OrdinaryLift.Input q := ⟨P', hq, zf, sp, pass.2, k, power⟩
  have toLift : Transfers (.ordinary P') (.ordinary I.lift) := ⟨I.fp_of_lift, ordinaryLiftReverse I⟩
  let R : OrdinaryRun fun x y => qbarι (Q.denotation.table x y) :=
    ⟨(EdgeProblem.ordinary P').entry, hpur, Choices.OrdinaryLift.liftData I⟩
  obtain ⟨-, G0, ord0, red0⟩ := (passes_iff_hasNormalForm hq hA symm R).2 ⟨F⟩
  obtain ⟨G, ord, red, hGG⟩ := exists_sheet_of_eq
    (Choices.OrdinaryLift.liftData_table I) G0 ord0 red0
  have sheet := EdgeProblem.zeroSheet_isSheet (.ordinary I.lift) G (I.lifted pass.1) ord
  have toSheet : Transfers (.ordinary I.lift) (EdgeProblem.zeroSheet (.ordinary I.lift) G) :=
    ⟨zeroSheetForward _ G (I.lifted pass.1) ord red, zeroSheetReverse _ G (I.lifted pass.1) ord red⟩
  obtain ⟨W⟩ := nonempty_runWitness hq hA symm F
  refine ⟨_, Formula.ordinaryZeroSheet I.lift G, sheet, (toSpecial.trans toLift).trans toSheet,
    fun {n} hn => ?_⟩
  rw [W.finiteType_iff hn, OrdinaryRun.ordinaryFRT_sheet_iff (image_ne_zero hA)
    (fun x y => by rw [symm x y]) hq W.run R W.pass W.presentation G0 W.ordinary ord0 W.reduced red0
    W.word (fun _ => false)]
  exact hGG.symm.trans (zeroSheet_frt_iff I.lift G).symm

/-- **A block in normal form is in FP when its Hadamard part has finite type
and `#P`-hard otherwise** (Theorem C through the sheet of the block). -/
theorem fp_and_hard (Q : Presentation q) (F : NormalForm Q.denotation.table)
    {n : Fin F.twins → ℕ} (hn : F.Admissible n) :
    (SymPlGH.Paper.FiniteType (F.hadamardPart n) → HasPolynomialTimeAlgorithm Q) ∧
      (¬ SymPlGH.Paper.FiniteType (F.hadamardPart n) → IsTuringHard Q) := by
  obtain ⟨m, P₀, sheet, tr, hT⟩ := exists_sheet Q F
  refine ⟨fun ft => tr.1 (SymPlGH.Paper.FiniteType.fp_of_sheet_frt sheet ((hT hn).1 ft)),
    fun nft => ?_⟩
  by_contra nh
  exact nft ((hT hn).2
    (SymPlGH.Hardness.Ordinary.ordinaryNecessity P₀ sheet fun hard => nh (tr.2 hard)))

/-- **The twinned Hadamard matrix of a block in normal form.** For every normal
form of a nonbipartite block there is a twinned Hadamard matrix `D`, the zero
sheet of a passing run of the structural reduction, of finite type exactly when
the Hadamard parts of the form are, such that the problem of the block is in FP
if that of `D` is and `#P`-hard if that of `D` is. -/
theorem exists_twinnedHadamard (Q : Presentation q) (F : NormalForm Q.denotation.table) :
    ∃ (m : ℕ) (D : Presentation m), SymPlGH.Paper.IsTwinnedHadamard D ∧
      (∀ {n : Fin F.twins → ℕ}, F.Admissible n →
        (SymPlGH.Paper.FiniteType (F.hadamardPart n) ↔ SymPlGH.Paper.HasFiniteType D)) ∧
      (HasPolynomialTimeAlgorithm D → HasPolynomialTimeAlgorithm Q) ∧
      (IsTuringHard D → IsTuringHard Q) := by
  obtain ⟨m, P₀, sheet, tr, hT⟩ := exists_sheet Q F
  refine ⟨m, P₀, (SymPlGH.Paper.isTwinnedHadamard_iff_isSheet P₀).2 sheet, fun {n} hn => ?_,
    tr.1, tr.2⟩
  rw [hT hn]
  exact (SymPlGH.Paper.finiteType_iff_ordinaryFRT _).symm

end NormalForm

/-- **Theorem B (3), nonbipartite blocks.** If the problem of a zero-free
symmetric block on at least one colour is not `#P`-hard, the block has a
normal form, and there is a twinned Hadamard matrix `D`, of finite type
exactly when the Hadamard parts of that normal form are, such that the problem
of the block is in FP if that of `D` is and `#P`-hard if that of `D` is. -/
theorem blockForm_three {q : ℕ} (P : Presentation q) (hq : 0 < q)
    (zeroFree : ∀ i j, P.interaction.table i j ≠ 0) (notHard : ¬ IsTuringHard P) :
    ∃ F : NormalForm P.denotation.table, ∃ (m : ℕ) (D : Presentation m),
      SymPlGH.Paper.IsTwinnedHadamard D ∧
      (∀ {n : Fin F.twins → ℕ}, F.Admissible n →
        (SymPlGH.Paper.FiniteType (F.hadamardPart n) ↔ SymPlGH.Paper.HasFiniteType D)) ∧
      (HasPolynomialTimeAlgorithm D → HasPolynomialTimeAlgorithm P) ∧
      (IsTuringHard D → IsTuringHard P) := by
  obtain ⟨F, -⟩ := exists_runWitness_of_not_hard P hq zeroFree notHard
  exact ⟨F, NormalForm.exists_twinnedHadamard P F⟩

namespace NormalForm

variable {q : ℕ}

/-- **The twinned Hadamard matrix of a block in normal form, against every
Hadamard part**: it has finite type exactly when any Hadamard part of the form
has. -/
theorem exists_twinnedHadamard_of_parts (Q : Presentation q) (F : NormalForm Q.denotation.table) :
    ∃ (m : ℕ) (D : Presentation m), SymPlGH.Paper.IsTwinnedHadamard D ∧
      (∀ (C : Type) [Fintype C] (D' : Matrix C C Qbar), F.IsHadamardPartOf D' →
        (SymPlGH.Paper.FiniteType D' ↔ SymPlGH.Paper.HasFiniteType D)) ∧
      (HasPolynomialTimeAlgorithm D → HasPolynomialTimeAlgorithm Q) ∧
      (IsTuringHard D → IsTuringHard Q) := by
  obtain ⟨m, D, tw, hT, fp, hd⟩ := exists_twinnedHadamard Q F
  obtain ⟨n, hn⟩ := F.exists_admissible
  refine ⟨m, D, tw, fun C _ D' hD' => ?_, fp, hd⟩
  rw [← hT hn]
  exact F.finiteType_iff_of_isHadamardPartOf hD' (F.isHadamardPartOf_hadamardPart hn)

end NormalForm

/-- **Theorem B (3), nonbipartite blocks, against every Hadamard part.** If the
problem of a zero-free symmetric block on at least one colour is not
`#P`-hard, the block has a normal form, and there is a twinned Hadamard matrix
`D`, of finite type exactly when the Hadamard parts of that normal form are,
such that the problem of the block is in FP if that of `D` is and `#P`-hard if
that of `D` is. -/
theorem blockForm_three_parts {q : ℕ} (P : Presentation q) (hq : 0 < q)
    (zeroFree : ∀ i j, P.interaction.table i j ≠ 0) (notHard : ¬ IsTuringHard P) :
    ∃ F : NormalForm P.denotation.table, ∃ (m : ℕ) (D : Presentation m),
      SymPlGH.Paper.IsTwinnedHadamard D ∧
      (∀ (C : Type) [Fintype C] (D' : Matrix C C Qbar), F.IsHadamardPartOf D' →
        (SymPlGH.Paper.FiniteType D' ↔ SymPlGH.Paper.HasFiniteType D)) ∧
      (HasPolynomialTimeAlgorithm D → HasPolynomialTimeAlgorithm P) ∧
      (IsTuringHard D → IsTuringHard P) := by
  obtain ⟨F, -⟩ := exists_runWitness_of_not_hard P hq zeroFree notHard
  exact ⟨F, NormalForm.exists_twinnedHadamard_of_parts P F⟩

end SymPlGH.Paper
