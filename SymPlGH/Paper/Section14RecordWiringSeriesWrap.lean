module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapLink
public import SymPlGH.Paper.Section14RecordWiringSeriesKinds

/-!
# A placed cup with its crossing sends the occurrences of the old nodes back (Lemma 14.39 (b))

A placed cup with its crossing (`Record.cupWrap`, under `Record.CupWrapHyps`) is a transfer of runs whose old nodes
are those `q` with `q + delay q` below the program; it keeps the program. So every occurrence of an old node below
`N` has an occurrence of the same letter before it, and the shared old leaves stay shared
(`Record.cupWrap_oldOccBack`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

variable {r : Record} {fa fW : ℕ} {Pre Rest Pw Mv Qw : List RItem} {c' K₀ Y : ℕ} {s : List Item × List Item}
  {pn : List ℕ} {delay : ℕ → ℕ}

/-- **A placed cup with its crossing keeps the program.** -/
theorem Record.cupWrap_program' (fa fW : ℕ) (Ra Rw : List RItem) (c' K₀ Y : ℕ) :
    (r.cupWrap fa fW Ra Rw c' K₀ Y).program = r.program := rfl

/-- **A placed cup with its crossing sends the old occurrences back** (Lemma 14.39 (b)), the nodes below `N` being
old for it. -/
theorem Record.cupWrap_oldOccBack (F : Record.WrapFacts Cat K r) (hK : K.DetachedLocal)
    (hWL : Cat.WordsListed r.program) (hOW : Cat.OldWords r.program)
    (Hy : Record.CupWrapHyps Cat K r fa fW Pre Rest Pw Mv Qw c' K₀ Y s pn delay) (hr : PlusRunInvW Cat K r)
    {N : ℕ} (hold : ∀ q < N, q + delay q < r.program.length) :
    Record.OldOccBack Cat K N r (r.cupWrap fa fW (Pre ++ Mv ++ [⟨K₀, some false, Y⟩] ++ Rest)
      (Pw ++ [⟨K₀, some true, Y⟩] ++ Qw) c' K₀ Y) := by
  obtain ⟨H, C⟩ := Record.cupWrap_data F hK hWL hOW Hy
  have O := C.cupOcc H
  exact (H.runTransfer hr (Old := fun q => q + delay q < r.program.length)
    (C.chains H O hr) (fun q hq => Hy.oldLetter q hq) (fun q hq _ => by omega)
    (fun q _ => rfl) (fun q hq => C.shared q (by omega)) (fun q hq => O.leafOcc H q (by omega) hq)).oldOccBack hold

end SymPlGH.Paper.Section14Record
