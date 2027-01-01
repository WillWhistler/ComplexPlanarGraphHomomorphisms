module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsRefP

/-!
# The private variable of a public variable (Section 14.10; Lemma 14.37)

The sources of the variables of the evaluation expression (a list `srcs`, `srcs[v'] = some v` when the private variable
`v'` is the kept copy of the public variable `v`, `none` at a new variable) translate a public variable to its private
copy (`Record.privVarOf`, the first private variable with that source; the public variable itself where it has no
copy): `privVarOf_spec`. The translation is a program (`privVarOfP`, `privVarOfP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run)

/-- **The private variable of a public variable**: the first private variable whose source is the public variable,
the public variable itself where it has no copy. -/
def Record.privVarOf (srcs : List (Option ℕ)) (v : ℕ) : ℕ :=
  (srcs.findIdx? fun s => s == some v).getD v

/-- **The private variable of a kept public variable has it as its source.** -/
theorem privVarOf_spec {srcs : List (Option ℕ)} {v : ℕ} (h : some v ∈ srcs) :
    srcs[Record.privVarOf srcs v]? = some (some v) := by
  unfold Record.privVarOf
  obtain ⟨i, hi⟩ : ∃ i, srcs.findIdx? (fun s => s == some v) = some i := by
    apply Option.isSome_iff_exists.mp
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨some v, h, by simp⟩
  rw [hi, Option.getD_some]
  obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
  rw [List.getElem?_eq_getElem hlt]
  simpa using hp

section Prog

variable {I : Type} {eI : BitEncoding I} (srcsP : Program I (List (Option ℕ)) eI (listBitEncoding (optionBitEncoding NB)))
  (vP : Program I ℕ eI NB)

/-- **The private variable of a public variable**, as a program. -/
def privVarOfP : Program I ℕ eI NB :=
  optCase (findIdxP srcsP (optCase (projectFirst (optionBitEncoding NB) eI) 0
      (eqNatP (entProgram NB) (vP.comp ((projectSecond _ eI).comp (projectSecond NB _))))
      (constant _ BB false))) 0 (entProgram NB) vP

@[simp] theorem privVarOfP_run (i : I) :
    (privVarOfP srcsP vP).run i = Record.privVarOf (srcsP.run i) (vP.run i) := by
  have ht : ∀ s : Option ℕ, (optCase (projectFirst (optionBitEncoding NB) eI) 0
      (eqNatP (entProgram NB) (vP.comp ((projectSecond _ eI).comp (projectSecond NB _))))
      (constant _ BB false)).run (s, i) = (s == some (vP.run i)) := by
    intro s
    rw [optCase_run]
    cases s <;> simp [constant_run, eqNatP_run]
    rename_i a
    rw [Bool.eq_iff_iff]
    constructor
    · intro h; exact beq_iff_eq.mpr (of_decide_eq_true h)
    · intro h; exact decide_eq_true (beq_iff_eq.mp h)
  unfold privVarOfP Record.privVarOf
  rw [optCase_run, findIdxP_run]
  simp only [ht]
  cases (srcsP.run i).findIdx? (fun s => s == some (vP.run i)) <;> simp [entProgram_run]

end Prog

end SymPlGH.Paper.Section14Record
