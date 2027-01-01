module

public import SymPlGH.Paper.Section14PlusDiscKeySeatConc
public import SymPlGH.Paper.Section14PlusDiscPlaceCupAllowed

/-!
# The passage of the seats at a record from the values of its nodes (Section 14.10, Lemma 14.47)

With the values of the nodes (`ValueHyps`, at the legs of the discs), no colour legs, the laws of the maps of rotated
forms and the wires of the seams, the discs of the nodes are valid (`Record.partsAt'_letters`) and the cups placed in a
front go at allowed places (`Record.placeCup_allowed`), so the seats pass from every node to its children
(`Record.seatStepsRun_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {cands : Bool → List Letter} {r : Record}
  {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊𝐒" => rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI

/-- **The passage of the seats at a record**, from the values of its nodes and the shape of its targets. -/
theorem Record.seatStepsRun_run {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}
    (HD : ValueHyps Cat dimE K wk m (Record.discLeg Cat K r) r) (hnc : NoColourLegs Cat K r)
    (hrotL : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands) (hshape : ExprsTgtShape r.exprs) :
    SeatStepsRun Cat K r cands (Record.extC Cat K cands r) Δr (Record.discKeys' Cat K cands r 𝐊𝐒 r.rootNode) 𝐊𝐒 :=
  Record.seatStepsRun_val HD hnc hrotL hS hshape (Record.placeCup_allowed HD hnc hS)

end SymPlGH.Paper.Section14Record
