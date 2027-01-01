module

public import SymPlGH.Paper.Section14PlusDiscFamilyStepsA

/-!
# The program of every node, by the kind of the node (Lemma 14.36)

The program of a node chooses, by the tag of the node (its first field), the program of its kind (`dispatchP`); where
the program of every kind prints the tokens of the symbolic parts of the nodes of that kind, the chosen program does
so at every node (`dispatchP_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run)

variable {P : PlusData} {Cat : PlusCatalogue P}

/-- The tag of the node of the input. -/
def siTagP : Program (SIn P) ℕ (sinBits P) NB := (projectFirst NB _).comp (enodeFieldsP siNode)

theorem siTagP_run (x : SIn P) : (siTagP (P := P)).run x = (ENode.fields x.1.1.2).1 := by
  simp [siTagP]

variable (br : ℕ → Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P))

/-- The choice among the programs of the tags from `k` on, `m` of them. -/
def chainP : ℕ → ℕ → Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P)
  | 0, _ => tokNoneP
  | m + 1, k => ifProgram (isNatProgram siTagP k) (br k) (chainP m (k + 1))

theorem chainP_run : ∀ (m k : ℕ) (x : SIn P), k ≤ (ENode.fields x.1.1.2).1 → (ENode.fields x.1.1.2).1 < k + m →
    (chainP br m k).run x = (br (ENode.fields x.1.1.2).1).run x
  | 0, k, x, h1, h2 => by omega
  | m + 1, k, x, h1, h2 => by
      rw [chainP, ifProgram_run, isNatProgram_run, siTagP_run]
      by_cases h : (ENode.fields x.1.1.2).1 = k
      · simp [h]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact chainP_run m (k + 1) x (by omega) (by omega)

/-- **The program of every node**: the program of the tag of the node. -/
def dispatchP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P) := chainP br 16 0

theorem fields_tag_lt (e : ENode) : (ENode.fields e).1 < 16 := by
  cases e <;> simp [ENode.fields]

theorem dispatchP_run (x : SIn P) : (dispatchP br).run x = (br (ENode.fields x.1.1.2).1).run x :=
  chainP_run br 16 0 x (Nat.zero_le _) (by have := fields_tag_lt x.1.1.2; omega)

/-- **The program of every node prints the tokens of its symbolic parts**, where the program of the tag of every
node does. -/
theorem dispatchP_spec (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (sstep : SStep P)
    (Good : SDiscCtx → ℕ → ENode → Prop)
    (h : ∀ e, StepProgSpecOn Cat legOf sstep Good (br (ENode.fields e).1) e) :
    ∀ e, StepProgSpecOn Cat legOf sstep Good (dispatchP br) e := by
  intro e c sl i hc hg
  rw [dispatchP_run]
  exact h e c sl i hc hg

end SymPlGH.Paper.Section14Record
