module

public import SymPlGH.Paper.Section14PlusDiscFamilyVarSim
public import SymPlGH.Paper.Section14PlusDiscNodeTyping
public import SymPlGH.Paper.Section14RecordPlusEntryFlowTables

/-! # Text and letter typing of a rotation at its actual node -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
    {cJ cR cL cLt cRt : List Item × List Item}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐱" => Record.xAt Cat K r j
local notation "𝐩𝐬" => Cat.ports r.program cJ.1
local notation "𝐫𝐬" => Cat.ports r.program cJ.2
local notation "𝐃𝐩" => dualPorts 𝐩𝐬
/-- The sides of the node, as the expansion writes them. -/
local notation "𝐆𝐬" xR:arg xL:arg => CExpr.comp (.tensor (Cat.idPorts r.program (Cat.ports r.program cR.1))
    (Cat.sideE r.program 𝐃𝐩 true cL.1 cLt.2 xL))
  (.tensor (Cat.sideE r.program 𝐃𝐩 true cR.1 cRt.2 xR) (Cat.idPorts r.program (Cat.ports r.program cLt.2)))
local notation "𝐓" xR:arg xL:arg => Cat.rotMapE r.program 𝐱 (𝐆𝐬 xR xL) (Cat.ports r.program (cR.1 ++ cL.1)) 𝐩𝐬 𝐫𝐬

theorem Record.xAt_rotMap {i o tR tL j k : ℕ} {lR lL lJ : List Item × List Item}
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.rotMap tR tL j k))
    (hR : r.exprLegs K tR = some lR) (hL : r.exprLegs K tL = some lL) (hJ : r.exprLegs K j = some lJ)
    (hcJ : splitItems r.program k lJ.2 = some cJ)
    (hcR : splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 = some cR)
    (hcL : splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 = some cL)
    (hcLt : splitItems r.program k lL.2 = some cLt) (hcRt : splitItems r.program k lR.2 = some cRt)
    (hnodes : cJ.1.all (itemIsNode r.program) = true) :
    ∃ xR xL : CExpr P.R.signature, Record.xAt Cat K r i = 𝐓 xR xL := by
  obtain ⟨t, ht, -⟩ := hw
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have ht' := ht
  rw [plusAt_eq _ _ _ _ _ hi, he'] at ht'
  simp only [PlusCatalogue.nodePlus, hR, hL, hJ, hcJ, hcR, hcL, hcLt, hcRt, hnodes,
    Option.bind_some, Option.map_some, Option.bind_eq_some_iff, Option.some.injEq] at ht'
  obtain ⟨xR, -, xL, -, xJ, hxJ, rfl⟩ := ht'
  by_cases hj : j < i
  · simp only [hj, ite_true] at hxJ
    refine ⟨xR, xL, ?_⟩
    simp [Record.xAt, ht, hxJ, PlusCatalogue.rotMapE]
  · simp [hj] at hxJ

theorem Record.xAt_letTyped {i o : ℕ} {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}
    {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {t : CExpr P.R.signature}
    (H : ValueHyps Cat dimE K wk m leg r) (hw : WrapNodeAt Cat K r i o)
    (hx : Record.xAt Cat K r i = t) : LetTyped P.X 𝐖 t := by
  obtain ⟨c, hc, -⟩ := hw
  have hi : i < r.exprs.length := by
    by_contra hi
    unfold Record.plusAt at hc
    rw [List.getD_eq_default _ _ (by rw [plusFrom_length, List.length_nil, Nat.zero_add]; omega)] at hc
    cases hc
  obtain ⟨N, ⟨e, ps, he, -⟩, -⟩ := node_den (Record.valueHyps_rleg H) i hi c hc
  have hx' : Record.xAt Cat K r i = c := by simp [Record.xAt, hc]
  rw [← hx, hx']
  exact letTyped_of_expandVars P.X 𝐖 c he


end SymPlGH.Paper.Section14Record
