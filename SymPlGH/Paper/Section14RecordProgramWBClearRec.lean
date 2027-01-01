module

public import SymPlGH.Paper.Section14RecordProgramWBClearFlip
public import SymPlGH.Paper.Section14RecordProgramClearVertex
public import SymPlGH.Paper.Section14RecordProgramLeafWLPDarts

/-!
# The clearing of a white bigon by a machine (proof of Theorem 14.10, `Clearing`)

`wbClearRecP` computes the clearing of the white bigon at a dart (`Record.wbClearRec`) on every record of the shape of
the run (`wbClearRecP_run`): the two vertices cleared at `i` and at `F i` (`clearVertexP`), the first pass at
`L⁻¹ (R i)` and the last pass at `L⁻¹ (L⁻¹ i)` at the face of `i` (`wbPassFirstP`, `wbPassLastP`), and the crossing on
the stem of `F i` read by the passage (`flipStemP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
variable {ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)}
  (M : RotMachines ops)
variable {J : Type} {eJ : BitEncoding J} (r : Program J Record eJ recordData) (i : Program J ℕ eJ NB)

/-- **The clearing of the white bigon at the dart `i`** (`Record.wbClearRec`), by a machine. -/
def wbClearRecP : Program J Record eJ recordData :=
  let Fi := FP (graphP r) i
  let c₂ := clearVertexP (clearVertexP r i) Fi
  flipStemP (wbPassLastP M (wbPassFirstP M c₂ (lpreP r (RP (graphP r) i)) i) (lpreP r (lpreP r i)) i) Fi

/-- **The machine computes the clearing of the white bigon** on every record of the shape of the run. -/
theorem wbClearRecP_run (y : J) (h : (r.run y).graph.count ≤ (r.run y).graph.left.length + 1) :
    (wbClearRecP M r i).run y = Record.wbClearRec ops (r.run y) (i.run y) := by
  have h₁ : ((clearVertexP r i).run y).graph.count ≤ ((clearVertexP r i).run y).graph.left.length + 1 := by
    rw [clearVertexP_run r i y h, Record.clearVertex_graph]; exact h
  unfold Record.wbClearRec
  simp only [wbClearRecP, flipStemP_run, wbPassLastP_run, wbPassFirstP_run, lpreP_run r _ y h, RP_run, graphP_run,
    FP_run, clearVertexP_run _ _ y h₁, clearVertexP_run r i y h, ← linv_eq_lpre]

end SymPlGH.Paper.Section14Record
