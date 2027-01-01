module

public import SymPlGH.Paper.Section14PlusDiscFamilyVarDisc
public import SymPlGH.Paper.Section14PlusDiscFamilyVarNode
public import SymPlGH.Paper.Section14PlusDiscRotTransReaders
public import SymPlGH.Paper.Section14RecordPlusRunsSimRotMap

/-! # A rotation with an active side cannot use the variable-free alternative -/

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


variable {D : List (ℕ × Bool)} {sR sL : Option (ℕ × ℕ)}
  {xJ G : CExpr P.R.signature} {Lw ps rs : List (ℕ × Bool)}

theorem rotMapE_vars_of_active {ws : WordProgram}
    (hG : G = layerE Cat ws D sR sL) (hn : D ≠ []) (h : sR ≠ none ∨ sL ≠ none) :
    CExpr.varKinds (Cat.rotMapE ws xJ G Lw ps rs) ≠ [] := by
  intro he
  rw [hG] at he
  have he' := congrArg List.length he
  simp only [PlusCatalogue.rotMapE, layerE, CExpr.varKinds, List.length_append, List.length_nil] at he'
  have hp : 0 < D.length := List.length_pos_iff.mpr hn
  rcases h with hr | hl
  · obtain ⟨⟨N,M⟩, rfl⟩ := Option.ne_none_iff_exists'.mp hr
    have hpos : (CExpr.varKinds (sideEO Cat ws D (some (N,M)))).length = D.length :=
      varKinds_length_sideTE Cat ws N M
    omega
  · obtain ⟨⟨N,M⟩, rfl⟩ := Option.ne_none_iff_exists'.mp hl
    have hpos : (CExpr.varKinds (sideEO Cat ws D (some (N,M)))).length = D.length :=
      varKinds_length_sideTE Cat ws N M
    omega

local notation "𝐥" => Record.discLeg Cat K r
local notation "𝐊𝐒" => rotDiscKeysS Cat r.program 𝐥 K (r.exprLegs K) seamCtrA seamCtrI
local notation "𝐤𝐩" => Record.keyPartsAt Cat K cands r 𝐊𝐒
local notation "𝐤𝐃" => Record.discKeys' Cat K cands r 𝐊𝐒 r.rootNode

theorem Record.rotMap_discSeat {i o tR tL j k : ℕ} {Δ : Disc Letter (Section14Composite.Piece P)}
    (he : r.exprs[i]? = some (.rotMap tR tL j k)) (hj : j < i)
    (hs : Record.ReaderSeat Cat K r 𝐥 cands ext Δr 𝐤𝐃 𝐤𝐩 i o ∨ CExpr.varKinds (Record.xAt Cat K r i) = [])
    (hP : Record.partsAt' Cat 𝐥 cands K r i = discParts Δ)
    (hb : (Record.letterEs' Cat K r 𝐥 cands ext i o).2.1 =
      prefL [Step.tens_l] (Record.letterEs' Cat K r 𝐥 cands ext i o).1)
    (hx : Record.xAt Cat K r i = Cat.rotMapE r.program xJ G Lw ps rs)
    (hG : G = layerE Cat r.program D sR sL) (hn : D ≠ []) (h : sR ≠ none ∨ sL ≠ none) :
    ∃ Pth F σ E', Record.DLinkDisc Cat K r 𝐥 cands ext Δr i o Pth F σ E' ∧
      Record.DSliceDisc Cat r Δr 𝐤𝐃 𝐤𝐩 i Pth F := by
  rcases hs with hs | hz
  · exact hs.of_discParts hP hb (by rw [Record.keyPartsAt_rotMap Cat K cands he hj]; rfl)
  · rw [hx] at hz
    exact absurd hz (rotMapE_vars_of_active hG hn h)


end SymPlGH.Paper.Section14Record
