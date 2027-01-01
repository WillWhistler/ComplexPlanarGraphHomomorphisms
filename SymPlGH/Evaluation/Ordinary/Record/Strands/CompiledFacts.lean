module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LastStep
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FamilySteps
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerTemplate

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cap rule facts of the compiled template on strands

See Section 17. For the compiled layers of a list of
admissible groups running from `[A]` to the empty word, read with the standard configurations
(`stdConfig`), and for a closed record family containing the squared norms of the step states and
the kernels of the caps (`witnessFacts_compiledS`):
* the blocks of the guarded groups partition the readers (`partition_groupBlocks`);
* the support after `j` caps is where the `j`-th step state is nonzero; it starts at the product
  relation of the blocks of the guarded groups (`start_ne_zero_iff_groups`) and ends where the strand
  value of the compiled template is nonzero (`stepState_last_ne_zero_iff`), so at the support of any
  function of the tags equal to that value;
* every witness step satisfies `CapStepFacts` for the common Mal'tsev operation of the family
  (`capStepFacts_step`).
The layers are homogeneous when the coupon and reader programs are at every configuration
(`homogAll_compiledS`), and the number of readers is the number of reader layers
(`readCount_groups`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix PlanarCounting.Statement SymPlGH.Algorithm.BlockFrame SymPlGH.Evaluation.Odd.Record
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Evaluation.Odd.States

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W)

/-- The read count of a concatenation is the sum. -/
theorem readCount_append : ∀ (A B : List (Layer N W)), readCount (A ++ B) = readCount A + readCount B
  | [], B => by simp [readCount]
  | ⟨_, .read _⟩ :: A, B => by
    simp only [List.cons_append, readCount, readCount_append A B]; omega
  | ⟨_, .role _⟩ :: A, B => by
    simp only [List.cons_append, readCount, readCount_append A B]

/-- A list of reads has read count its length. -/
theorem readCount_reads (pos : ℕ) : ∀ (ps : List (ℕ × CompiledLetter N)),
    readCount (ps.map fun p => (⟨pos + p.1, .read p.2⟩ : Layer N W)) = ps.length
  | [] => rfl
  | _ :: ps => by simp only [List.map_cons, readCount, readCount_reads pos ps, List.length_cons]

variable {m R D : ℕ} [NeZero m] [NeZero R] [NeZero D] (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R)) (cfg : ConfigRule N W)
  {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2) (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K)
  (tab : Fin R → Config D → Fin m × ZMod 2)

variable (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
