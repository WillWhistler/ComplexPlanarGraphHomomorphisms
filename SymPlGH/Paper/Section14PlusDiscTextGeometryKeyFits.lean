module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyDet
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyCap

/-! Discharge the intermediate-state cap for the detached branch of the key printer. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CoreProg (wordLens mapWithProgram_run inProgram_run)


variable {P : PlusData} (Cat : PlusCatalogue P) (CP : Cat.Programs)
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData) (lensI : Program I (List ℕ) eI LNB)
  (gapP : Program I (List ℕ) eI LNB)
  (detSrcP : Program (I × ℕ) (Option (Bool × ℕ)) (prodBitEncoding eI NB) (optionBitEncoding (prodBitEncoding BB NB)))
  (cntP lcP : Program ((I × (ℕ × Bool)) × (RTree × ℕ)) ℕ
    (prodBitEncoding (prodBitEncoding eI (prodBitEncoding NB BB)) (prodBitEncoding rtreeBits NB)) NB)


include CP in
/-- The cap depends only on the programs, and is uniform across all the nodes, inputs,
sides and earlier rows. No extra hypothesis on intermediate tables is needed. -/
theorem detFits_exists :
    ∃ C e : ℕ, ∀ (K : RecordKit) (i : ℕ) (x : I),
      (lensI.run x = wordLens (Cat.plusProgram (recP.run x).program)) →
      (∀ s t c, cntP.run ((x, (i, s)), (t, c)) = Record.dCnt Cat K (recP.run x) i s t c) →
      (∀ s t c, lcP.run ((x, (i, s)), (t, c)) = Record.dLc Cat K (recP.run x) i s t c) →
      ∀ (tab : List KK) (bm : Bool) (t : RTree) (w : ℕ), DetFits Cat K recP gapP detSrcP tab bm i x C e t w := by
  obtain ⟨C,e,h⟩ := detKeysP_cap Cat CP (detWsY recP) (detLensY lensI) cntP lcP
    (kDetY detSrcP) kTreeP (kDetA gapP detSrcP)
  refine ⟨C,e,?_⟩
  intro K i x hl hc hlc tab bm t w
  let z : KJ I := (tab, ((bm, (i, .detached t w)), x))
  let s := ((kDetD detSrcP).run z).1
  have ht : (kTreeP (eI := eI)).run z = t := by
    simp [z, kTreeP, enodeFieldsP_run, ENode.fields, optionGetD_run]
  have hh := h K (recP.run x) i s (x, (i,s)) (by simp) (by simp [hl]) (hc s) (hlc s) z
    (by simp [kDetY, s, z])
  rw [ht] at hh
  exact hh


end SymPlGH.Paper.Section14Composite
