module

public import SymPlGH.Problem.Record.RecordProductFrame
public import SymPlGH.Even.Direct.Core.CoreListOps
public import SymPlGH.Evaluation.Odd.Record.TokenWalkP

/-!
# A reference tuple of the domain read off its Mal'tsev frame

Lemma 14.36, with the Mal'tsev frames of the record (Section 14).

A Mal'tsev frame of a domain lists tuples of the domain, and lists one as soon as the domain has a point. Its first
row, padded to the arity of the markers, is a reference tuple of every nonempty domain (`frameRefProgram`, `frameRef`,
`frameRefProgram_run`, `frameRef_mem`): the reference tuple of the segment of the terms (`hD0` of
`termSegment_congruent_ne`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run rangeOfProgram rangeOfProgram_run)

section Ref

variable {Context : Type} {bits : BitEncoding Context} {q : ℕ}
  (frameP : Program Context (RecordFrameCode q) bits (recordFrameCodeBits q)) (dflt : Fin q)

/-- **The reference tuple read off the frame**: the entries of its first row, at the places of the markers. -/
def frameRefProgram : Program Context (List (Fin q)) bits (listBitEncoding (finBitEncoding q)) :=
  CoreProg.mapWithProgram ((rangeOfProgram unitBitEncoding).comp ((projectFirst _ _).comp frameP))
    (getDP (projectFirst _ _) ((getDP (CoreProg.natProgram 0) (projectSecond _ _) []).comp
      (frameP.comp (projectSecond _ _))) dflt)

/-- The reference tuple at an arity. -/
def frameRef (n : ℕ) (x : Context) : Fin n → Fin q := fun i => ((frameP.run x).2.getD 0 []).getD i dflt

/-- Under `hm`, running the program `frameRefProgram frameP dflt` on `x` returns `List.ofFn (frameRef
frameP dflt n x)`. -/
theorem frameRefProgram_run {n : ℕ} (x : Context) (hm : (frameP.run x).1.length = n) :
    (frameRefProgram frameP dflt).run x = List.ofFn (frameRef frameP dflt n x) := by
  simp only [frameRefProgram, CoreProg.mapWithProgram_run, Program.comp_run, rangeOfProgram_run, projectFirst_run,
    getDP_run, projectSecond_run, CoreProg.natProgram_run, hm]
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [frameRef]

/-- **The reference tuple lies in every nonempty domain framed by the code.** -/
theorem frameRef_mem {n : ℕ} {D : (Fin n → Fin q) → Prop} (x : Context) (hf : RecordFrameFor D (frameP.run x))
    {z : Fin n → Fin q} (hz : D z) : D (frameRef frameP dflt n x) := by
  obtain ⟨w, hw⟩ := hf.frame.nonempty_of_nonempty z hz
  obtain ⟨row, rows, hc⟩ : ∃ row rows, (frameP.run x).2 = row :: rows := by
    cases h : (frameP.run x).2 with
    | nil => rw [h] at hw; simp at hw
    | cons row rows => exact ⟨row, rows, rfl⟩
  have hrow : row ∈ (frameP.run x).2 := by rw [hc]; exact List.mem_cons_self
  have hlen := hf.rowLength row hrow
  have he : List.ofFn (frameRef frameP dflt n x) = row := by
    apply List.ext_getElem (by simp [hlen])
    intro i h₁ h₂
    simp [frameRef, hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
  exact hf.frame.subset _ (by rw [he]; exact hrow)

end Ref

end SymPlGH.Record.Direct
