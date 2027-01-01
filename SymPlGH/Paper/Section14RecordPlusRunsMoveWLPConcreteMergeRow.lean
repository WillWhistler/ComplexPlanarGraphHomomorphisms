module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeItems
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeCloseNode
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedExpansion
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceLabelTrace

/-!
# The steps of the merged content of the face beyond, on the expansions (Lemma 14.11, proof of Lemma 14.23)

At a well-typed record `R` with the program and the expressions of a record `s`, a node of `R` whose expansion `x`
has the target items `t` reading the items `X` of `s` (`SlotTrack`) passes through the nodes that the move for one
term writes for the content of the face beyond:

* the juxtaposition of two such nodes has the tensor of the expansions, reading the two readings one after the other
  (`wlpRow_juxt`);
* a closing at the letters of the items before the near and the far side of the crossing of a key, next to each
  other, is a closing step of the row (`wlpRow_close`);
* a rotation by the letters of a nonempty list of items at the head of the reading is a rotation step of the row
  (`wlpRow_rot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

variable {s R : Record} (hp : R.program = s.program) (hT : R.WellTyped K)

include hp in
/-- The target items of a node read the reading of `s` in `R` as in `s`. -/
theorem slotTrack_congr_prog {t : List Item} {X : List RItem} (hit : ∀ it ∈ X, R.itemWord it = s.itemWord it)
    (h : SlotTrack s t X) : SlotTrack R t X := by
  refine ⟨?_, fun it hi => hp ▸ h.prog it hi⟩
  rw [hp, h.word]
  exact List.flatMap_congr fun it hi => (hit it hi).symm

include hp in
/-- **The juxtaposition of two nodes**, on the expansions. -/
theorem wlpRow_juxt {j a b : ℕ} (he : R.exprs[j]? = some (.juxt a b)) (ha : a < j) (hb : b < j)
    {x y : CExpr P.R.signature} (hx : Record.plusAt Cat (Cat.legTag R.program) K R a = some x)
    (hy : Record.plusAt Cat (Cat.legTag R.program) K R b = some y) {ta tb : List Item}
    (hla : R.exprLegs K a = some ([], ta)) (hlb : R.exprLegs K b = some ([], tb)) :
    Record.ExpAt Cat K R j (.tensor x y) (ta ++ tb) := by
  obtain ⟨h1, h2⟩ := plusAt_juxt Cat K he ha hb hx hy hla hlb
  exact ⟨h2, h1⟩

include hp hT in
/-- **A closing step of the row**: a closing at the letters of the items `X₁`, against the node `p₀` whose string
has the length of the string of the node `p` of the crossing of the key `κ`, the near and the far side of that
crossing following `X₁` in the reading. -/
theorem wlpRow_close (hF : Cat.FlatCat) (hB : Backward s.program) {j a pos p₀ κ p : ℕ} (he : R.exprs[j]? = some (.close a pos p₀)) (ha : a < j)
    (hp₀ : p₀ < R.program.length) (hlen : (R.program.word p₀).length = (s.program.word p).length)
    (hcr : (κ, p) ∈ Record.crossingItems s)
    {x : CExpr P.R.signature} {t : List Item} (hx : Record.ExpAt Cat K R a x t) {X₁ X₂ : List RItem}
    (hpos : pos = (X₁.flatMap s.itemWord).length)
    (hab : (s.itemWord ⟨κ, some false, p⟩ ++ s.itemWord ⟨κ, some true, p⟩).length = 2 * (s.program.word p).length) :
    ∃ Ayb t', MgItemsRunL Cat s x t (X₁ ++ ⟨κ, some false, p⟩ :: ⟨κ, some true, p⟩ :: X₂) [⟨none, some Ayb, κ, p⟩]
        (.comp x (Cat.capStepM s.program Ayb.1 Ayb.2.1 Ayb.2.2)) t' (X₁ ++ X₂) ∧
      Record.ExpAt Cat K R j (.comp x (Cat.capStepM s.program Ayb.1 Ayb.2.1 Ayb.2.2)) t' ∧
      Ayb.2.1 = (Cat.flatAddr s.program p₀, true) := by
  obtain ⟨c₁, c₂, d₁, d₂, hs, hd, hw, hl', hpl⟩ := plusAt_close Cat K hT he ha hx.1 hx.2
  set Ayb : List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool) :=
    (Cat.ports s.program c₁, (Cat.flatAddr s.program p₀, true), Cat.ports s.program d₂) with hAyb
  have hp₀' : p₀ < s.program.length := hp ▸ hp₀
  have hc : CloseItems Cat s.program (X₁.flatMap s.itemWord).length t (some Ayb) (c₁ ++ d₂) := by
    refine ⟨p₀, c₁, c₂, d₁, d₂, hp₀', ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · rw [← hpos, ← hp]; exact hs
    · rw [← hp]; exact hd
    · rw [← hp]; exact hw
  have hab' : ∀ p', Ayb.2.1.1 = Cat.flatAddr s.program p' → p' < s.program.length →
      (s.itemWord ⟨κ, some false, p⟩ ++ s.itemWord ⟨κ, some true, p⟩).length = 2 * (s.program.word p').length := by
    intro p' hp' hlt
    have e : p' = p₀ := flatAddr_inj hF hB p' hlt p₀ hp₀' hp'.symm
    subst e
    rw [hab, ← hlen, hp]
  refine ⟨Ayb, c₁ ++ d₂, .close hcr hc hab' (.nil _ _ _), ⟨?_, hl'⟩, rfl⟩
  rw [hpl, hp]

include hp hT in
/-- **A rotation step of the row**: a rotation by the letters of a nonempty list of items `A` at the head of the
reading. -/
theorem wlpRow_rot {j a n : ℕ} (he : R.exprs[j]? = some (.rotate a n)) (ha : a < j)
    {x : CExpr P.R.signature} {t : List Item} (hx : Record.ExpAt Cat K R a x t) {A Y : List RItem}
    (hn : n = (A.flatMap s.itemWord).length) :
    ∃ YC t', MgItemsRunL Cat s x t (A ++ Y) [⟨some YC, none, 0, 0⟩] (Cat.rotE s.program x YC.1 YC.2) t' (Y ++ A) ∧
      Record.ExpAt Cat K R j (Cat.rotE s.program x YC.1 YC.2) t' := by
  obtain ⟨cY, cC, hsp, hl, hpl⟩ := plusAt_rotate Cat K hT he ha hx.1 hx.2
  refine ⟨(Cat.ports s.program cY, Cat.ports s.program cC), cC ++ cY, .rot ⟨cY, cC, ?_, rfl, rfl, rfl⟩ (.nil _ _ _),
    ⟨?_, hl⟩⟩
  · rw [← hn, ← hp]; exact hsp
  · rw [hpl, hp]

end SymPlGH.Paper.Section14Record
