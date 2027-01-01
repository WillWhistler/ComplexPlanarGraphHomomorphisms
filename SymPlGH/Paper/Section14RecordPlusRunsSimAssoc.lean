module

public import SymPlGH.Paper.Section14RecordPlusRunsSimOcc

/-!
# Simulations of expressions with the same runs and occurrences

Two expressions with the same leaves, joins, sources, targets and composites (`SameRuns`) have the same letters, runs,
occurrences and chains, so a simulation of the runs or of the occurrences of one is one of the other
(`RunSim.congr_a`, `OccSim.congr_a`). The two bracketings of a composite of three expressions have the same runs
(`sameRuns_assoc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Same

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

/-- **Two expressions with the same runs and occurrences**: the same leaves, joins, sources, targets and composites. -/
structure SameRuns (W : WordProgram) (A A' : CExpr S) : Prop where
  leaves : leavesFrom A' 0 = leavesFrom A 0
  joins : ∀ x y φ, RunJoins W A' 0 x y φ ↔ RunJoins W A 0 x y φ
  src : runSrc W A' 0 = runSrc W A 0
  tgt : runTgt W A' 0 = runTgt W A 0
  pairs : ∀ TS, TS ∈ compPairs W A' 0 ↔ TS ∈ compPairs W A 0

namespace SameRuns

variable {A A' : CExpr S} (h : SameRuns W A A')
include h

theorem joinsAt : JoinsAt W A' 0 = JoinsAt W A 0 := by
  funext x y; unfold JoinsAt; exact propext (exists_congr fun φ => h.joins x y φ)

theorem letterAt : LetterAt W A' 0 = LetterAt W A 0 := by
  funext x; unfold LetterAt; rw [h.leaves]

theorem linkedAt : LinkedAt W A' 0 = LinkedAt W A 0 := by
  unfold LinkedAt; rw [h.joinsAt]

theorem lj : LJ W A' = LJ W A := by
  funext x; unfold LJ JEnd; rw [h.letterAt, h.joinsAt]

theorem occAt : OccAt W A' = OccAt W A := by
  funext Q B; unfold OccAt; rw [h.leaves]

theorem occLetter : OccLetter W A' = OccLetter W A := by
  funext Q p x; unfold OccLetter; rw [h.leaves]

theorem chainStep : ChainStep W A' = ChainStep W A := by
  funext Q B B'; unfold ChainStep; simp only [h.leaves, h.pairs]

theorem chainLinked : ChainLinked W A' = ChainLinked W A := by
  funext Q; unfold ChainLinked; rw [h.occAt, h.chainStep]

theorem tgtN_eq (N : ℕ × ℕ → Prop) : tgtN W A' N = tgtN W A N := by
  unfold tgtN; rw [h.tgt]

theorem srcN_eq (N : ℕ × ℕ → Prop) : srcN W A' N = srcN W A N := by
  unfold srcN; rw [h.src]

end SameRuns

variable {A A' B : CExpr S} {back : ℕ × ℕ → ℕ × ℕ} {NA NB : ℕ × ℕ → Prop}

/-- **A simulation of the runs carries over to an expression with the same runs.** -/
theorem RunSim.congr_a (hS : SameRuns W A A') (h : RunSim W A B back NA NB) : RunSim W A' B back NA NB := by
  obtain ⟨a, b, c, d, e, f, g, i⟩ := h
  exact ⟨by rw [hS.joinsAt]; exact a, b, by rw [hS.letterAt]; exact c, by rw [hS.lj]; exact d,
    by rw [hS.joinsAt]; exact e, by rw [hS.linkedAt, hS.letterAt]; exact f, by rw [hS.src]; exact g,
    by rw [hS.tgt]; exact i⟩

theorem LiftC.congr_a (hS : SameRuns W A A') (h : LiftC (W := W) A B back NA NB) : LiftC (W := W) A' B back NA NB := by
  unfold LiftC at h ⊢; rw [hS.linkedAt, hS.letterAt, hS.lj]; exact h

/-- **A simulation of the occurrences carries over to an expression with the same runs.** -/
theorem OccSim.congr_a {addr : ℕ → ℕ} {GO GB : ℕ → Prop} {bB bF : ℕ → OccBlock → OccBlock} (hS : SameRuns W A A')
    (h : OccSim W A B back NA NB addr GO GB bB bF) : OccSim W A' B back NA NB addr GO GB bB bF := by
  obtain ⟨a, b, c, d, e, f, g⟩ := h
  exact ⟨by rw [hS.occLetter]; exact a, b, by rw [hS.occAt]; exact c, by rw [hS.chainLinked]; exact d,
    by rw [hS.occAt, hS.chainLinked]; exact e, by rw [hS.occAt, hS.tgtN_eq, hS.chainLinked]; exact f,
    by rw [hS.occAt, hS.srcN_eq, hS.chainLinked]; exact g⟩

theorem SameRuns.refl (A : CExpr S) : SameRuns W A A := ⟨rfl, fun _ _ _ => Iff.rfl, rfl, rfl, fun _ => Iff.rfl⟩

theorem SameRuns.symm (h : SameRuns W A A') : SameRuns W A' A :=
  ⟨h.leaves.symm, fun x y φ => (h.joins x y φ).symm, h.src.symm, h.tgt.symm, fun TS => (h.pairs TS).symm⟩

/-- **The two bracketings of a composite of three expressions have the same runs.** -/
theorem sameRuns_assoc (f g k : CExpr S) : SameRuns W (.comp (.comp f g) k) (.comp f (.comp g k)) := by
  refine ⟨?_, fun x y φ => ?_, rfl, ?_, fun TS => ?_⟩
  · simp only [leavesFrom, leafCount, Nat.zero_add, List.append_assoc, Nat.add_assoc]
  · simp only [RunJoins, leafCount, Nat.zero_add, Nat.add_assoc, runSrc, runTgt]
    generalize RunJoins W f 0 x y φ = a₁
    generalize RunJoins W g (leafCount f) x y φ = a₂
    generalize RunJoins W k (leafCount f + leafCount g) x y φ = a₃
    generalize (∃ (k_1 : ℕ) (a b : Bool), (runTgt W g (leafCount f))[k_1]? = some (x, a) ∧
      (runSrc W k (leafCount f + leafCount g))[k_1]? = some (y, b) ∧ φ = (a != b)) = a₄
    generalize (∃ (k : ℕ) (a b : Bool), (runTgt W f 0)[k]? = some (x, a) ∧ (runSrc W g (leafCount f))[k]? = some (y, b) ∧
      φ = (a != b)) = a₅
    tauto
  · simp only [runTgt, leafCount, Nat.zero_add, Nat.add_assoc]
  · simp only [compPairs, leafCount, Nat.zero_add, Nat.add_assoc, runSrc, runTgt, List.mem_cons, List.mem_append]
    tauto

end Same

end SymPlGH.Paper.Section14Record
