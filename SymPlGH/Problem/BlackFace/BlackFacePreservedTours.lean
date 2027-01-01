module

public import SymPlGH.Problem.BlackFace.BlackFacePreservedDarts
public import SymPlGH.Source.Map.MapOrbitPortListCyclicRow
public import SymPlGH.Source.Map.MapOrbitPortListLast

/-!
# Keeping a complete face tour through an addressed map edit

When the successor stays unchanged at every dart of a face,
the entire ordered tour stays unchanged, including its first
address and wraparound. Address retention composes across edits.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.RetainsFaceDarts

open SymPlGH.Source

variable {old middle current : MapCode}
variable {live : Set (Fin old.dartCount)}

private theorem rotate_cast {m n : ℕ} (size : m = n) (i : Fin m) :
    ((finRotate m) i).cast size = (finRotate n) (i.cast size) := by
  subst n
  rfl

/-- Composed edits keep the original indices and any successor guaranteed
at both stages. -/
theorem comp {afterFirst : Set (Fin old.dartCount)} {afterSecond : Set (Fin middle.dartCount)}
    (first : RetainsFaceDarts old middle afterFirst) (second : RetainsFaceDarts middle current afterSecond)
    (chosen : Set (Fin old.dartCount))
    (initial : ∀ d ∈ chosen, d ∈ afterFirst)
    (next : ∀ d ∈ chosen, d.castLE first.size ∈ afterSecond) :
    RetainsFaceDarts old current chosen where
  size := first.size.trans second.size
  pairing d := (second.pairing (d.castLE first.size)).trans (congrArg (Fin.castLE second.size) (first.pairing d))
  successor d hd := (second.successor (d.castLE first.size) (next d hd)).trans
    (congrArg (Fin.castLE second.size) (first.successor d (initial d hd)))

end SymPlGH.Record.RetainsFaceDarts
