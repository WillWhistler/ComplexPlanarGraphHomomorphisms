module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyState

/-! A uniform polynomial cap and the complete program for detached keys (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CoreProg (wordLens mapWithProgram_run inProgram_run)


variable {P : PlusData} (Cat : PlusCatalogue P) (CP : Cat.Programs)
  {Y : Type} {eY : BitEncoding Y} (ws : Program Y WordProgram eY programBits) (lens : Program Y (List ℕ) eY LNB)
  (cntP lcP : Program (Y × (RTree × ℕ)) ℕ (prodBitEncoding eY (prodBitEncoding rtreeBits NB)) NB)
  {Z : Type} {eZ : BitEncoding Z} (yZ : Program Z Y eZ eY) (tZ : Program Z RTree eZ rtreeBits)
  (aZ : Program Z DAttr eZ dattrB)

include CP in
/-- One cap works for all trees, initial attributes and records. The leaves and counter
programs need only be correct at contexts where the program is read. -/
theorem detKeysP_cap :
    ∃ C e : ℕ, ∀ (K : RecordKit) (r : Record) (i : ℕ) (s : Bool) (y : Y),
      ws.run y = r.program → lens.run y = wordLens (Cat.plusProgram r.program) →
      (∀ t c, cntP.run (y, (t, c)) = Record.dCnt Cat K r i s t c) →
      (∀ t c, lcP.run (y, (t, c)) = Record.dLc Cat K r i s t c) →
      ∀ z : Z, yZ.run z = y →
      ∀ k ≤ (tZ.run z).code.length * (r.program.length + 3),
        dstB.size ((Record.dStep Cat K r i s)^[k] ([(tZ.run z, aZ.run z)], [])) ≤
          C * ((prodBitEncoding dstB (listBitEncoding eY)).size
            ((detInitP tZ aZ).run z, (detEntriesP ws yZ tZ).run z) + 1) ^ e := by
  obtain ⟨W, hwP, mw, sw⟩ := dPoly_ws ws
  obtain ⟨B, hbP, mb, sb⟩ := dPoly_step (dStepP Cat CP ws lens cntP lcP)
  obtain ⟨C,e,hce⟩ := dPoly_bill hwP hbP
  refine ⟨C,e,?_⟩
  intro K r i s y hw hl hcnt hlc z hy k hk
  let v : DItem := (tZ.run z, aZ.run z)
  let steps := (tZ.run z).code.length * (r.program.length + 3)
  have hs : 0 < steps := by
    apply Nat.mul_pos _ (by omega)
    cases tZ.run z <;> simp [RTree.code]
  have he : (detEntriesP ws yZ tZ).run z = List.replicate steps y := by
    simp only [detEntriesP, mapWithProgram_run, inProgram_run, hy]
    rw [List.map_const', detTicksP_length, hy, hw]
  have hi : (detInitP tZ aZ).run z = ([v], []) := by simp [detInitP, constant_run, v]
  rw [he, hi]
  let m := (prodBitEncoding dstB (listBitEncoding eY)).size (([v], []), List.replicate steps y)
  let n := 4 * (m+1)
  have hc : dMass v + steps + eY.size y ≤ n := dInput_cost eY y v steps hs
  have hy' : eY.size y ≤ n := by omega
  have hw' : programBits.size r.program ≤ W n := by rw [← hw]; exact (sw y).trans (mw hy')
  have hb' : ∀ st, dstB.size (Record.dStep Cat K r i s st) ≤ B (dstB.size st + n) := by
    intro st
    rw [← dStepP_run Cat CP ws lens cntP lcP K r i s y hw hl hcnt hlc]
    exact (sb st y).trans (mb (Nat.add_le_add_left hy' _))
  change k ≤ steps at hk
  exact (dStack_state Cat K r i s W B n hw' mb hb' v (by omega) k (by omega)).trans (hce m)


end SymPlGH.Paper.Section14Composite
