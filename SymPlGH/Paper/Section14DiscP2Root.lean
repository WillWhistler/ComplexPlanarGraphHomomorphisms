module

public import SymPlGH.Paper.Section14DiscBitsRoot
public import SymPlGH.Paper.Section14DiscBitsBasic
public import SymPlGH.Paper.Section14DiscLinkedDefs

/-!
# Every turn of the expansion along the discs off the colour wires is linked to a variable (Section 14.10, Lemma 14.55)

At the disc `Δ` of the root of a closed record, a turn letter of the expansion along the discs off the colour wires
that is linked to no variable marks its run: the marking of the root part is active (`termBits` at the empty source
and target, Stage A), it is carried to an active marking of the expansion with markers of the root (`BitsIncl`, Stage
B), and such a marking is inactive (`bitRel_root_inactive`). So the turn letter is linked to a variable
(`p2_root_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **Every turn letter off the colour wires is linked to a variable** at the disc `Δ` of the root, when every such
letter linked to no variable marks the root part actively (`hact`) and the marked wires of the root part are those of the
expansion with markers of the root (`hincl`), at a closed record whose runs end at the markers (`hW`). -/
theorem p2_root_of (hW : Record.RunsArcs Cat K r) {Δ : Disc Letter (Piece P)}
    (hincl : BitsIncl Cat r.program (Disc.term (plusKinds Cat r.program) Δ) (Record.plusTagged Cat K r).2)
    (letterCup : ∀ a : Letter, OExpr P.R.signature [] [P.X.letterOf a, P.X.letterOf (dualLetter a)])
    (hact : ∀ x₁ k, (x₁, k) ∈ turnLetters P.X (Cat.plusProgram r.program) letterCup plusTabTurns
        (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ)) 0 0 →
      ¬ ColourTurnC Cat r.program (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ)) x₁ →
      ¬ VarLinked (Cat.plusProgram r.program) (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ)) x₁ →
        termBits Cat r.program (Disc.term (plusKinds Cat r.program) Δ) [] [] true) :
    ∀ x₁ k, (x₁, k) ∈ turnLetters P.X (Cat.plusProgram r.program) letterCup plusTabTurns
        (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ)) 0 0 →
      ¬ ColourTurnC Cat r.program (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ)) x₁ →
        VarLinked (Cat.plusProgram r.program) (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ)) x₁ := by
  intro x₁ k hx hc
  by_contra hv
  obtain ⟨a', hb, ha'⟩ := hincl [] [] true (hact x₁ k hx hc hv)
  have h0 := bitRel_root_inactive Cat K r hW hb
  rw [ha' rfl] at h0
  cases h0

end SymPlGH.Paper.Section14Composite
