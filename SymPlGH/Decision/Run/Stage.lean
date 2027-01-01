module

public import SymPlGH.Decision.Run.SupportRun

/-!
# Stages of the block algorithm

Theorem 40.1 and Section 40: the treatment
of one zero-free block is the composition of three stages, the
specialization of Lemma 18.4, the class tests and integer lift of Section 20, and the search for a
labelling. Each step is a `Stage`: a computable map
between codes which, on a code of an edge satisfying the precondition, either
rejects, and then the edge is hard, or returns the code of an edge satisfying
the postcondition with transfers both ways. Stages compose
(`Stage.comp`), and a stage from zero-free inhabited blocks to sheets on the
sheet codes of `Run/SheetCode` is a `BlockAlgorithm` (`Stage.toBlockAlgorithm`).
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Assembly

/-- A computable step between codes of edge problems. -/
structure Stage (C₁ C₂ : Type) [Primcodable C₁] [Primcodable C₂]
    (D₁ : C₁ → EdgeProblem → Prop) (D₂ : C₂ → EdgeProblem → Prop)
    (Pre Post : EdgeProblem → Prop) where
  /-- The step. -/
  run : C₁ → Option C₂
  computable : Computable run
  /-- A rejection means hardness. -/
  reject : ∀ b S, D₁ b S → Pre S → run b = none → SymPlGH.GHStatement.IsTuringHard S.member.2
  /-- A success gives an edge with the postcondition and transfers both ways. -/
  step : ∀ b S, D₁ b S → Pre S → ∀ c, run b = some c →
    ∃ T : EdgeProblem, D₂ c T ∧ Post T ∧ Transfers S T

namespace Stage

variable {C₁ C₂ C₃ : Type} [Primcodable C₁] [Primcodable C₂] [Primcodable C₃]
  {D₁ : C₁ → EdgeProblem → Prop} {D₂ : C₂ → EdgeProblem → Prop} {D₃ : C₃ → EdgeProblem → Prop}
  {P₁ P₂ P₃ : EdgeProblem → Prop}

/-- Composition of two stages. -/
def comp (A : Stage C₁ C₂ D₁ D₂ P₁ P₂) (B : Stage C₂ C₃ D₂ D₃ P₂ P₃) :
    Stage C₁ C₃ D₁ D₃ P₁ P₃ where
  run b := (A.run b).bind B.run
  computable := Computable.option_bind A.computable (B.computable.comp Computable.snd)
  reject b S hb hS h := by
    cases ha : A.run b with
    | none => exact A.reject b S hb hS ha
    | some c =>
      rw [ha] at h
      obtain ⟨T, hT, hpost, htr⟩ := A.step b S hb hS c ha
      exact htr.2 (B.reject c T hT hpost h)
  step b S hb hS d h := by
    cases ha : A.run b with
    | none => rw [ha] at h; cases h
    | some c =>
      rw [ha] at h
      obtain ⟨T, hT, hpost, htr⟩ := A.step b S hb hS c ha
      obtain ⟨U, hU, hpost', htr'⟩ := B.step c T hT hpost d h
      exact ⟨U, hU, hpost', htr.trans htr'⟩

/-- A computable encoding of codes, with a code relation pulled back. -/
def precomp {C₀ : Type} [Primcodable C₀] {D₀ : C₀ → EdgeProblem → Prop}
    (f : C₀ → C₁) (hf : Computable f) (hD : ∀ b S, D₀ b S → P₁ S → D₁ (f b) S)
    (A : Stage C₁ C₂ D₁ D₂ P₁ P₂) : Stage C₀ C₂ D₀ D₂ P₁ P₂ where
  run b := A.run (f b)
  computable := A.computable.comp hf
  reject b S hb hS h := A.reject (f b) S (hD b S hb hS) hS h
  step b S hb hS c h := A.step (f b) S (hD b S hb hS) hS c h

/-- A stage from zero-free inhabited blocks to sheets is a block algorithm. -/
def toBlockAlgorithm (A : Stage SheetCode SheetCode Denotes Denotes
    (fun S => S.Inhabited ∧ S.ZeroFree) EdgeProblem.IsSheet) : BlockAlgorithm where
  run := A.run
  computable := A.computable
  reject b S hb hi hz h := A.reject b S hb ⟨hi, hz⟩ h
  sheet b S hb hi hz c h := A.step b S hb ⟨hi, hz⟩ c h

/-- **The block algorithm from the three stages** of Section 40: specialization (Lemma 18.4), class tests and
integer lift (Section 20),
and the search for a labelling. -/
def blockAlgorithmOfStages {C₁ C₂ : Type} [Primcodable C₁] [Primcodable C₂]
    {D₁ : C₁ → EdgeProblem → Prop} {D₂ : C₂ → EdgeProblem → Prop}
    (specialize : Stage SheetCode C₁ Denotes D₁ (fun S => S.Inhabited ∧ S.ZeroFree)
      (fun S => S.Inhabited ∧ S.ZeroFree ∧ S.Specialized))
    (lift : Stage C₁ C₂ D₁ D₂ (fun S => S.Inhabited ∧ S.ZeroFree ∧ S.Specialized)
      EdgeProblem.Lifted)
    (sheet : Stage C₂ SheetCode D₂ Denotes EdgeProblem.Lifted EdgeProblem.IsSheet) :
    BlockAlgorithm :=
  (specialize.comp (lift.comp sheet)).toBlockAlgorithm

end Stage

end SymPlGH.Decision.Run
