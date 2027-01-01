module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtend

/-!
# The runs of an expression with a placed cup

A cup placed on an expression `x` (the expansion of `placeCup`) is the composite of `x` with the identities on the
letters of its target before and after the cut and the cup between them (`cupStepM`). Its letters are those of `x`, the
letters of the identities and those of the cup; its joins are those of `x` and, letter by letter, a letter of the
target of `x` with the letter of the identity at its place (`runJoins_cupStep`); its target is the identities around the
cup (`runTgt_cupStep`); and it has the markers of `x` (`markers_cupStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The cup placed between the ports `A` and `B`**: the identities on `A` and `B` around the cup of `y`. -/
def cupStepM (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) : CExpr P.R.signature :=
  .tensor (Cat.idPorts ws A) (.tensor (.cup y) (Cat.idPorts ws B))

variable (W : WordProgram)

theorem runSrc_idPorts : ∀ (ps : List (ℕ × Bool)) (o : ℕ),
    runSrc W (Cat.idPorts ws ps) o = runTgt W (Cat.idPorts ws ps) o
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: ps, o => by
      simp only [idPorts, runSrc, runTgt, runSrc_idPorts (q :: ps)]

theorem runJoins_idPorts : ∀ (ps : List (ℕ × Bool)) (o : ℕ) (x y : ℕ × ℕ) (φ : Bool),
    ¬ RunJoins W (Cat.idPorts ws ps) o x y φ
  | [], _, _, _, _ => by simp [idPorts, RunJoins]
  | [_], _, _, _, _ => by simp [idPorts, RunJoins]
  | p :: q :: ps, o, x, y, φ => by
      simp only [idPorts, RunJoins, not_or]
      exact ⟨by simp [RunJoins], runJoins_idPorts (q :: ps) _ x y φ⟩

theorem leavesFrom_idPorts_tables : ∀ (ps : List (ℕ × Bool)) (o : ℕ), ∀ e ∈ leavesFrom (Cat.idPorts ws ps) o,
    ∃ w, e.2 = .identity w
  | [], o, e, he => by simp [idPorts, leavesFrom] at he; exact ⟨_, by rw [he]⟩
  | [p], o, e, he => by simp [idPorts, leavesFrom] at he; exact ⟨_, by rw [he]⟩
  | p :: q :: ps, o, e, he => by
      simp only [idPorts, leavesFrom, List.mem_append, List.mem_singleton] at he
      rcases he with rfl | he
      · exact ⟨p, rfl⟩
      · exact leavesFrom_idPorts_tables (q :: ps) _ e he

variable {Cat ws}

theorem runSrc_cupStepM (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) (o : ℕ) :
    runSrc W (Cat.cupStepM ws A y B) o = runTgt W (Cat.idPorts ws A) o ++
      runTgt W (Cat.idPorts ws B) (o + leafCount (Cat.idPorts ws A) + 1) := by
  simp [cupStepM, runSrc, runSrc_idPorts, leafCount, Nat.add_assoc]

theorem runTgt_cupStepM (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) (o : ℕ) :
    runTgt W (Cat.cupStepM ws A y B) o = runTgt W (Cat.idPorts ws A) o ++
      (lettersAt (o + leafCount (Cat.idPorts ws A)) (portWordAt W y).length false ++
        (lettersAt (o + leafCount (Cat.idPorts ws A)) (portWordAt W y).length true).reverse) ++
      runTgt W (Cat.idPorts ws B) (o + leafCount (Cat.idPorts ws A) + 1) := by
  simp [cupStepM, runTgt, leafCount, Nat.add_assoc]

theorem runJoins_cupStepM (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) (o : ℕ) (u v : ℕ × ℕ)
    (φ : Bool) : ¬ RunJoins W (Cat.cupStepM ws A y B) o u v φ := by
  simp only [cupStepM, RunJoins, not_or]
  exact ⟨runJoins_idPorts Cat ws W A o u v φ, by simp [RunJoins], runJoins_idPorts Cat ws W B _ u v φ⟩

/-- **The joins of an expression with a placed cup**: those of the expression, and a letter of its target with the
letter at its place in the source of the identities. -/
theorem runJoins_cupStep (x : CExpr P.R.signature) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool))
    (u v : ℕ × ℕ) (φ : Bool) :
    RunJoins W (.comp x (Cat.cupStepM ws A y B)) 0 u v φ ↔ RunJoins W x 0 u v φ ∨
      ∃ (k : ℕ) (a b : Bool), (runTgt W x 0)[k]? = some (u, a) ∧
        (runSrc W (Cat.cupStepM ws A y B) (leafCount x))[k]? = some (v, b) ∧ φ = (a != b) := by
  simp only [RunJoins, Nat.zero_add]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact absurd h (runJoins_cupStepM W A y B _ u v φ)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

theorem runTgt_cupStep (x : CExpr P.R.signature) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) :
    runTgt W (.comp x (Cat.cupStepM ws A y B)) 0 = runTgt W (Cat.cupStepM ws A y B) (leafCount x) := by
  simp [runTgt]

theorem leavesFrom_cupStep (x : CExpr P.R.signature) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) :
    leavesFrom (.comp x (Cat.cupStepM ws A y B)) 0 =
      leavesFrom x 0 ++ leavesFrom (Cat.cupStepM ws A y B) (leafCount x) := by
  simp [leavesFrom]

theorem leaves_cupStepM (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) (o : ℕ) :
    ∀ e ∈ leavesFrom (Cat.cupStepM ws A y B) o,
      (∃ w, e.2 = .identity w) ∨ e = (o + leafCount (Cat.idPorts ws A), .cup y) := by
  intro e he
  simp only [cupStepM, leavesFrom, List.mem_append, List.mem_singleton] at he
  rcases he with he | rfl | he
  · exact Or.inl (leavesFrom_idPorts_tables Cat ws A o e he)
  · exact Or.inr rfl
  · exact Or.inl (leavesFrom_idPorts_tables Cat ws B _ e he)

/-- **A placed cup adds no marker.** -/
theorem markers_cupStep (x : CExpr P.R.signature) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) :
    markers (.comp x (Cat.cupStepM ws A y B)) = markers x := by
  unfold markers
  rw [leavesFrom_cupStep, List.filterMap_append]
  conv_rhs => rw [← List.append_nil (List.filterMap _ (leavesFrom x 0))]
  congr 1
  rw [List.filterMap_eq_nil_iff]
  intro e he
  rcases leaves_cupStepM A y B _ e he with ⟨w, hw⟩ | rfl
  · rw [hw]
  · rfl

end PlusCatalogue

end SymPlGH.Paper.Section14Record
