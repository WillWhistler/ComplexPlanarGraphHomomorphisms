module

public import SymPlGH.Assembly.Sheet
public import SymPlGH.Assembly.Collapse
public import SymPlGH.Problem.ConnectedSupportAssembly
public import SymPlGH.Problem.PresentationIndependence
public import SymPlGH.Statement.GHDecision

/-!
# The two public theorems from the frontier statements

`Frontier` lists the statements from which the dichotomy follows together
with the support assembly: structure, necessity and evaluation on both kinds
of sheet, at finite raw type. `DecisionFrontier` adds the two computable
procedures of the classifier. Each field is one result of the paper, named in
its docstring. The two theorems at the end are proofs from these
structures.
-/

@[expose] public section

namespace SymPlGH.Assembly

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Decision

/-- The statements from which the dichotomy follows: structure, necessity
and evaluation on both kinds of sheet, at finite raw type. -/
structure Frontier where
  /-- Physical finite raw type of an edge problem, Section 2. -/
  FRT : EdgeProblem → Prop
  /-- Theorem B, ordinary mode: a nonempty zero-free
  symmetric matrix is hard or has a sheet with transfers both ways. -/
  ordinaryStructure : ∀ {q : ℕ} (P : Presentation q), Nonempty (Fin q) →
    (∀ i j, P.interaction.table i j ≠ 0) →
    IsTuringHard P ∨ ∃ S : EdgeProblem, S.IsSheet ∧
      (HasPolynomialTimeAlgorithm S.member.2 → HasPolynomialTimeAlgorithm P) ∧
      (IsTuringHard S.member.2 → IsTuringHard P)
  /-- Theorem B, sorted mode: the same for a zero-free
  rectangular edge. -/
  sortedStructure : ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K),
    0 < l → 0 < r → (∀ i j, B i j ≠ 0) →
    IsTuringHard (EdgeProblem.sorted F B).member.2 ∨ ∃ S : EdgeProblem, S.IsSheet ∧
      (HasPolynomialTimeAlgorithm S.member.2 →
        HasPolynomialTimeAlgorithm (EdgeProblem.sorted F B).member.2) ∧
      (IsTuringHard S.member.2 → IsTuringHard (EdgeProblem.sorted F B).member.2)
  /-- Theorem C, for a nonbipartite block. -/
  ordinaryNecessity : ∀ {q : ℕ} (P : Presentation q), (EdgeProblem.ordinary P).IsSheet →
    ¬ IsTuringHard P → FRT (.ordinary P)
  /-- Theorem C, for a bipartite block. -/
  sortedNecessity : ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K),
    (EdgeProblem.sorted F B).IsSheet →
    ¬ IsTuringHard (EdgeProblem.sorted F B).member.2 → FRT (.sorted F B)
  /-- Corollary 16.9 and Theorem 17.1, with the typed parity evaluator. -/
  ordinaryEvaluation : ∀ {q : ℕ} (P : Presentation q), (EdgeProblem.ordinary P).IsSheet →
    FRT (.ordinary P) → HasPolynomialTimeAlgorithm P
  /-- Corollary 11.6, with the even and odd cyclic evaluators of Theorems 14.1 and 15.1. -/
  sortedEvaluation : ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K),
    (EdgeProblem.sorted F B).IsSheet → FRT (.sorted F B) →
    HasPolynomialTimeAlgorithm (EdgeProblem.sorted F B).member.2

namespace Frontier

variable (H : Frontier)

/-- For a sheet problem that fails the `FRT` condition, the membership problem is Turing hard. -/
theorem hard_of_not_frt {S : EdgeProblem} (sheet : S.IsSheet) (infinite : ¬ H.FRT S) :
    IsTuringHard S.member.2 := by
  by_contra notHard
  cases S with
  | ordinary P => exact infinite (H.ordinaryNecessity P sheet notHard)
  | sorted F B => exact infinite (H.sortedNecessity F B sheet notHard)

/-- For a sheet problem satisfying the `FRT` condition, the membership problem has a
    polynomial-time algorithm. -/
theorem fp_of_frt {S : EdgeProblem} (sheet : S.IsSheet) (finite : H.FRT S) :
    HasPolynomialTimeAlgorithm S.member.2 := by
  cases S with
  | ordinary P => exact H.ordinaryEvaluation P sheet finite
  | sorted F B => exact H.sortedEvaluation F B sheet finite

/-- The dichotomy from the frontier and the support assembly. -/
theorem dichotomy (H : Frontier) : DichotomyStatement := by
  classical
  refine ghDichotomy_of_connectedSupportBranches ?_ ?_
  · intro q P inhabited zeroFree
    rcases H.ordinaryStructure P inhabited zeroFree with hard | ⟨S, sheet, fp, hd⟩
    · exact .hard hard
    · by_cases finite : H.FRT S
      · exact .fp (fp (H.fp_of_frt sheet finite))
      · exact .hard (hd (H.hard_of_not_frt sheet finite))
  · intro l r F B leftPositive rightPositive zeroFree
    rcases H.sortedStructure F B leftPositive rightPositive zeroFree with
      hard | ⟨S, sheet, fp, hd⟩
    · exact .hard hard
    · by_cases finite : H.FRT S
      · exact .fp (fp (H.fp_of_frt sheet finite))
      · exact .hard (hd (H.hard_of_not_frt sheet finite))

end Frontier

/-- A computable test applied to every entry of a list is computable. -/
theorem computable_list_all {α : Type} [Primcodable α] {test : α → Bool}
    (ht : Computable test) : Computable fun l : List α => l.all test := by
  have step : ∀ (l : List α) (n : ℕ),
      Nat.rec (motive := fun _ => Bool) true
        (fun i acc => acc && ((l[i]?).map test).getD true) n = (l.take n).all test := by
    intro l n
    induction n with
    | zero => simp
    | succ n ih =>
        simp only [ih, List.take_add_one, List.all_append]
        cases l[n]? <;> simp
  have eq : (fun l : List α => l.all test) = fun l : List α =>
      Nat.rec (motive := fun _ => Bool) true
        (fun i acc => acc && ((l[i]?).map test).getD true) l.length := by
    funext l
    rw [step l l.length, List.take_length]
  rw [eq]
  refine Computable.nat_rec (f := fun l : List α => l.length) (g := fun _ => true)
    (h := fun l p => p.2 && ((l[p.1]?).map test).getD true)
    Computable.list_length (Computable.const true) ?_
  have entry : Computable fun p : List α × ℕ × Bool => ((p.1[p.2.1]?).map test).getD true :=
    Computable.option_getD
      (Computable.option_map
        (Computable.list_getElem?.comp Computable.fst (Computable.fst.comp Computable.snd))
        (ht.comp Computable.snd).to₂)
      (Computable.const true)
  exact (Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd) entry).to₂

/-- The two computable procedures of the classifier. -/
structure DecisionFrontier (H : Frontier) where
  /-- Finite descriptions of sheets. -/
  SheetCode : Type
  [primcodable : Primcodable SheetCode]
  /-- The edge problem described by a code. -/
  Denotes : SheetCode → EdgeProblem → Prop
  /-- The codes the test is asked about: every code output by `run` on the
  code of a matrix is admissible. -/
  Admissible : SheetCode → Prop
  /-- Sections 41, 42, 43, 44 and 45: the test for finite raw type. -/
  test : SheetCode → Bool
  test_computable : Computable test
  test_correct : ∀ c S, Admissible c → Denotes c S → S.IsSheet → (test c = true ↔ H.FRT S)
  /-- Theorem 40.1: support, lift and sheet tests on the code of
  a matrix. `none` is a structural rejection. -/
  run : MatrixCode → Option (List SheetCode)
  run_computable : Computable run
  run_reject : ∀ {q : ℕ} (P : Presentation q), run (matrixCode P) = none → IsTuringHard P
  run_sheets : ∀ {q : ℕ} (P : Presentation q) (cs : List SheetCode),
    run (matrixCode P) = some cs → (∀ c ∈ cs, Admissible c) ∧
    ∃ L : List EdgeProblem, List.Forall₂ Denotes cs L ∧ (∀ S ∈ L, S.IsSheet) ∧
      ((∀ S ∈ L, HasPolynomialTimeAlgorithm S.member.2) → HasPolynomialTimeAlgorithm P) ∧
      (∀ S ∈ L, IsTuringHard S.member.2 → IsTuringHard P)

namespace DecisionFrontier

attribute [instance] DecisionFrontier.primcodable

variable {H : Frontier} (D : DecisionFrontier H)

/-- Reject on a structural failure and otherwise test every sheet. -/
def classify (code : MatrixCode) : Bool :=
  match D.run code with
  | none => false
  | some cs => cs.all D.test

/-- The classifier is computable. -/
theorem classify_computable : Computable D.classify := by
  have eq : D.classify = fun code =>
      Option.casesOn (D.run code) false fun cs => cs.all D.test := by
    funext code
    unfold classify
    cases D.run code <;> rfl
  rw [eq]
  exact Computable.option_casesOn D.run_computable (Computable.const false)
    ((computable_list_all D.test_computable).comp Computable.snd).to₂

private theorem exists_code {Denotes : D.SheetCode → EdgeProblem → Prop}
    {cs : List D.SheetCode} {L : List EdgeProblem} (h : List.Forall₂ Denotes cs L) :
    ∀ S ∈ L, ∃ c ∈ cs, Denotes c S := by
  induction h with
  | nil => intro S hS; cases hS
  | cons head _ ih =>
      intro S hS
      rcases List.mem_cons.mp hS with rfl | tail
      · exact ⟨_, by simp, head⟩
      · obtain ⟨c, hc, den⟩ := ih S tail
        exact ⟨c, by simp [hc], den⟩

private theorem exists_problem {Denotes : D.SheetCode → EdgeProblem → Prop}
    {cs : List D.SheetCode} {L : List EdgeProblem} (h : List.Forall₂ Denotes cs L) :
    ∀ c ∈ cs, ∃ S ∈ L, Denotes c S := by
  induction h with
  | nil => intro c hc; cases hc
  | cons head _ ih =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | tail
      · exact ⟨_, by simp, head⟩
      · obtain ⟨S, hS, den⟩ := ih c tail
        exact ⟨S, by simp [hS], den⟩

/-- The classifier is sound: `true` gives a polynomial-time algorithm and `false` gives Turing
    hardness. -/
theorem classify_sound {q : ℕ} (P : Presentation q) :
    (D.classify (matrixCode P) = true → HasPolynomialTimeAlgorithm P) ∧
    (D.classify (matrixCode P) = false → IsTuringHard P) := by
  cases hr : D.run (matrixCode P) with
  | none =>
      refine ⟨fun accepted => ?_, fun _ => D.run_reject P hr⟩
      simp [classify, hr] at accepted
  | some cs =>
      obtain ⟨adm, L, denotes, sheets, fp, hd⟩ := D.run_sheets P cs hr
      constructor
      · intro accepted
        have all : cs.all D.test = true := by simpa [classify, hr] using accepted
        apply fp
        intro S hS
        obtain ⟨c, hc, den⟩ := D.exists_code denotes S hS
        exact H.fp_of_frt (sheets S hS)
          ((D.test_correct c S (adm c hc) den (sheets S hS)).mp (List.all_eq_true.mp all c hc))
      · intro rejected
        have notAll : ¬ cs.all D.test = true := by simpa [classify, hr] using rejected
        have : ∃ c ∈ cs, ¬ D.test c = true := by
          by_contra none
          exact notAll (List.all_eq_true.mpr fun c hc => by
            by_contra bad
            exact none ⟨c, hc, bad⟩)
        obtain ⟨c, hc, failed⟩ := this
        obtain ⟨S, hS, den⟩ := D.exists_problem denotes c hc
        exact hd S hS (H.hard_of_not_frt (sheets S hS)
          fun finite => failed ((D.test_correct c S (adm c hc) den (sheets S hS)).mpr finite))

/-- Decidability from the two frontiers. If the classes of the dichotomy
overlap then every problem is hard and the constant classifier serves.
Otherwise the answer of the computed classifier is forced, hence the same
on all presentations of one matrix. -/
theorem decidability {H : Frontier} (D : DecisionFrontier H) : DecidabilityStatement := by
  classical
  by_cases collapse : CountingCollapse
  · refine ⟨fun _ => false, Computable.const false, fun _ _ _ => rfl, fun q P => ⟨?_, ?_⟩⟩
    · intro h
      cases h
    · exact fun _ => hard_of_collapse P collapse
  · refine ⟨D.classify, D.classify_computable, ?_, fun q P => D.classify_sound P⟩
    intro q P Q same
    obtain ⟨hardIff, fpIff⟩ := sameDenotation_branches_iff P Q same
    have soundP := D.classify_sound P
    have soundQ := D.classify_sound Q
    cases hp : D.classify (matrixCode P) <;> cases hq : D.classify (matrixCode Q)
    · rfl
    · exact absurd (collapse_of_hard_fp P (soundP.2 hp) (fpIff.mpr (soundQ.1 hq))) collapse
    · exact absurd (collapse_of_hard_fp Q (soundQ.2 hq) (fpIff.mp (soundP.1 hp))) collapse
    · rfl

end DecisionFrontier

end SymPlGH.Assembly
