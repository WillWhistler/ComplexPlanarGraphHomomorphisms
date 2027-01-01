module

public import SymPlGH.Paper.Section14PlusDiscFamilyWireChiEnds
public import SymPlGH.Paper.Section14CompositeRotationDiscSeam
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintShare
public import SymPlGH.Paper.Section14RecordPlusEntryFlowTables

/-!
# Width of the disc immediately inside a wrap of a rotation

At the second composite of the wrap the two identities on the dual word
have the same width. The other outer identity has the port's width. Removing
these widths from the target of the crossings gives the colour width, for
both a final pair of adjoints and a seam followed by any further wraps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {q : ℕ × Bool}
  {oR oL : Option (RotSide P)} {Δ : Disc Letter (Section14Composite.Piece P)}
  {X : CompressedExpansion P.R.signature}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐘" => Cat.pws ws [q]
local notation "𝐩" => rotSideColours Cat oR ++ rotSideColours Cat oL
local notation "𝐁" => flatten Cat ws (Disc.term 𝐊 Δ)
local notation "𝐀" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws 𝐘)
local notation "𝐃" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr 𝐊 𝐘))
local notation "𝐱" => flatten Cat ws (rotChi Cat ws oR oL q)
local notation "𝐄" => flatten Cat ws (Disc.term 𝐊 (rotWrap Cat ws oR oL q Δ))

/-- Only the typed junction immediately above the child is required. -/
theorem rotInLen_wrap (hW : Cat.WordsListed ws) (ht : LetTyped X 𝐖 𝐄) :
    inLen 𝐖 𝐁 = (𝐩).length := by
  have hY : Cat.Listed 𝐘 := by
    simpa only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil, PlusCatalogue.Listed]
      using PlusCatalogue.portWordAt_listed hW q
  have hD : Cat.Listed (dualStr 𝐊 𝐘) := by rwa [dualStr_eq, PlusCatalogue.listed_dual]
  have he : outLettersC X 𝐖 (.tensor 𝐱 𝐃) = inLettersC X 𝐖 (.tensor 𝐀 (.tensor 𝐁 𝐃)) :=
    ht.2.1.2.2
  have hc := (rotChi_wireEnds hW q oR oL 0).2.2
  rw [length_runTgt_out X] at hc
  have ha : (𝐘).length = (portWordAt 𝐖 q).length := by simp [PlusCatalogue.pws]
  have h := congrArg List.length he
  rw [outLettersC, inLettersC, inLettersC, bandIds_out Cat ws X _ hD, bandIds_in Cat ws X _ hD,
    bandIds_in Cat ws X _ hY, List.length_append, List.length_append, List.length_append,
    List.length_map, hc, List.length_map, ha, length_inLettersC] at h
  omega

variable {H : Type} [Group H] {ρ l : H} {outP : CExpr P.R.signature → H}
  {c : CExpr P.R.signature} {o i vb : ℕ}

/-- Supply the child width directly at the position already used for the arm move. -/
theorem rotInLen_at (hW : Cat.WordsListed ws) (hpos : PosAtL outP ρ c 𝐄 o i vb l)
    (ht : LetTyped X 𝐖 c) : inLen 𝐖 𝐁 = (𝐩).length :=
  rotInLen_wrap hW (letTyped_of_posAtL hpos ht)

theorem rotInLen_of_expandVars (hW : Cat.WordsListed ws) (hpos : PosAtL outP ρ c 𝐄 o i vb l)
    {E : Σ u v, OExpr P.R.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X 𝐖 c = some (E, ps)) : inLen 𝐖 𝐁 = (𝐩).length :=
  rotInLen_at hW hpos (letTyped_of_expandVars X 𝐖 c hE)


end SymPlGH.Paper.Section14Record
