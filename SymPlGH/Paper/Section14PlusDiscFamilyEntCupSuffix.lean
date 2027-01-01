module

public import SymPlGH.Paper.Section14PlusDiscPlaceCupAllowed
public import SymPlGH.Paper.Section14PlusDiscEntCupNode
public import SymPlGH.Paper.Section14RecordPlusRunsFaceSlots

/-! # The suffix and the inserted word at a cup placed in a front -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {r : Record} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}

theorem Record.placeCup_front_split (HD : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hS : SeamWiresExist Cat r.program cands) {i p a n : ℕ}
    (he : r.exprs[i]? = some (.placeCup p a n)) {c : List Item × List Item}
    {da : Disc Letter (Section14Composite.Piece P)}
    (hc : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c)
    (hda : (Record.partsAt' Cat leg cands K r a).disc = some da) :
    da.front (plusKinds Cat r.program) = discLetters Cat r.program c.1 ++ discLetters Cat r.program c.2 ∧
    portWordAt (Cat.plusProgram r.program) (Cat.flatAddr r.program p, false) =
      (cupBlocks Cat r.program p (Record.gapPlan Cat K r)).flatten := by
  constructor
  · obtain ⟨⟨src, tgt⟩, hxa, hs⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨hsplit, -⟩ := splitItems_spec r.program n tgt c hs
    have oka := parts_ok HD hnc a (Record.exprLegs_lt hxa) src tgt hxa
    have hR := (Record.partsAt'_rel Cat leg cands K r hS a).1
    rw [hda] at hR
    rcases orel_elim hR with ⟨h1, -⟩ | ⟨d', da₀, h1, h0, hr⟩
    · cases h1
    cases h1
    obtain ⟨-, -, f₀, -⟩ := oka.1 da₀ h0
    rw [SeamRel.front hr, f₀, hsplit, discLetters_append]
  · have hp : p < r.program.length := HD.below _ (List.mem_of_getElem? he)
    rw [portWordAt_flatAddr_false Cat r.program hp,
      cupBlocks_flatten Cat r.program HD.laws.dims.wl HD.back hp]


end SymPlGH.Paper.Section14Record
