module

public import SymPlGH.Paper.Section14RecordMoveWBClearHubNormal
public import SymPlGH.Paper.Section14RecordMoveWBClearFlip

/-!
# The clearing of a white bigon on records (proof of Theorem 14.10, `Clearing`)

The clearing of the white bigon `[d, φ d]` at the dart `i = e d` (`Record.wbClearRec`): the trees of the two vertices
cleared at `i` and at `F i`, then the pass of the deleted corner at `L⁻¹ (R i)` and the pass of the deleted corner at
`L⁻¹ (L⁻¹ i)`, each at the face of `i` (`Record.passAuto`). An empty stretch is not passed (`Record.wbPassFirst`); at
the last pass the face of `i` is then listed from `a` (`Record.wbPassLast`, `Record.relistAuto`), so that the disk is
listed `[F i, i]` in every case. A crossing by the inverse passage on the stem of `F i` is then read by the passage
(`Record.flipStem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The first pass at the face of `i`**: none for an empty stretch. -/
def wbPassFirst (r : Record) (k i : ℕ) : Record := if r.passFz k = [] then r else r.passAuto ops k i

/-- **The last pass at the face of `i`**: for an empty stretch, the face of `i` listed from `a`. -/
def wbPassLast (r : Record) (k i : ℕ) : Record :=
  if r.passFz k = [] then
    (if (r.faceGet (r.diskIdx i)).1.head? = some (r.passA k) then r
      else r.relistAuto ops (r.diskIdx i) (r.wrapJ (r.diskIdx i)))
  else r.passAuto ops k i

/-- **The clearing of the white bigon at the dart `i`** (proof of Theorem 14.10, `Clearing`): the two vertices cleared
at `i` and `F i`, the deleted corner at `L⁻¹ (R i)` passed, then the one at `L⁻¹ (L⁻¹ i)`, and the crossing on the
stem of `F i` read by the passage. -/
def wbClearRec (r : Record) (i : ℕ) : Record :=
  ((((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).wbPassLast ops
    (r.graph.Linv (r.graph.Linv i)) i).flipStem (r.graph.F i)

end Record

end SymPlGH.Paper.Section14Record
