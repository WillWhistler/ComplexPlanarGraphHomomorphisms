module

public import SymPlGH.Paper.Section14PlusDiscReaderLight
public import SymPlGH.Paper.Section14PlusDiscNodeChildBend
public import SymPlGH.Paper.Section14PlusDiscNodeStepBody
public import SymPlGH.Paper.Section14PlusDiscFamilyVarBase

/-! # Root seat and conversion of a construction seat to a disc seat -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)} {U : ℕ × ℕ → Prop}
  {Δr : Disc Letter (Section14Composite.Piece P)} {kT kD : List PlusVarKey} {envT : ℕ → List PlusVarKey}
  {envD : ℕ → KeyParts}


set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐒" => Record.ReaderSeat Cat K r leg cands ext Δr kD envD

/-- A root carrying its own keys gives the initial seat. -/
theorem Record.ReaderSeat.at_root
    (hΔ : (Record.partsAt' Cat leg cands K r r.rootNode).disc = some Δr)
    (hk : (envD r.rootNode).disc = kD) : 𝐒 r.rootNode 0 := by
  refine Or.inl ⟨[], Δr, id, 𝐄, ⟨Δr, hΔ, .self, .refl _ _, fun e he => ⟨e, he, by simp, rfl, rfl⟩⟩, ?_⟩
  intro iD vbD hp
  rw [PosAt.vb_self hp, hk]
  exact keysAt_zero

/-- The body of a disc node is the single disc. The path to its first factor
has the same leaf base, hence the same variable base, as the whole segment. -/
theorem Record.ReaderSeat.of_discParts {i o : ℕ} {Δ : Disc Letter (Section14Composite.Piece P)}
    (hs : 𝐒 i o) (hP : Record.partsAt' Cat leg cands K r i = discParts Δ)
    (hb : (Record.letterEs' Cat K r leg cands ext i o).2.1 =
      prefL [Step.tens_l] (Record.letterEs' Cat K r leg cands ext i o).1)
    (hk : (envD i).body = (envD i).disc) :
    ∃ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' ∧
      Record.DSliceDisc Cat r Δr kD envD i Pth F := by
  rcases hs with hs | ⟨Pth, Bimg, Bpost, σ, E', hl, hslice⟩ | ⟨_, _, ⟨ht, -⟩, -⟩
  · exact hs
  · have hsub := Record.dLinkBody_sub hl
    obtain ⟨F, E'', rfl, hF⟩ := Record.hconv_discParts hP hb Pth _ Bpost σ E' hl
    have ht : flatten Cat r.program (((Body.disc F .nil).append Bpost).term 𝐊) =
        .tensor (flatten Cat r.program (F.term 𝐊)) (flatten Cat r.program (Bpost.term 𝐊)) := by
      simp [Body.append, Body.term, flatten]
    obtain ⟨iB, vB, hpB⟩ := posAt_of_compressedSub hsub
    have hkB := hslice iB vB hpB
    rw [hk] at hkB
    have he : compressedBase (𝐜𝐃) (Pth ++ [Step.tens_l]) 0 = compressedBase (𝐜𝐃) Pth 0 := by
      rw [compressedBase_append_of _ _ _ _ _ hsub, ht]
      simp [compressedBase]
    refine ⟨_, _, _, _, hF, ?_⟩
    intro iD vbD hp
    rw [hp.vb_eq_of_leaf hpB he]
    exact hkB
  · rw [hP] at ht
    cases ht


end SymPlGH.Paper.Section14Record
