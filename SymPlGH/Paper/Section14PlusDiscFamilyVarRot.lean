module

public import SymPlGH.Paper.Section14PlusDiscFamilyVarSide
public import SymPlGH.Paper.Section14PlusDiscFamilyVarNil

/-! # Unit labels at any placement of a rotated map from one reference placement -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P}
  {oR oL : Option (RotSide P)} {ss : List (Option (RotSide P) × Option (RotSide P))}
  {c₂ : List Item} {cJ cR cL cLt cRt : List Item × List Item} {dJ Gf FJ Δ : Disc Letter (Section14Composite.Piece P)} {G : CExpr P.R.signature} {j : ℕ}
  {i vb o : ℕ} {Lw : List (ℕ × Bool)} {U : ℕ × ℕ → Prop} {σ τ : ℕ → ℕ}
  {path pJ : List Step} {R' : Word}
  {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {g : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {E₀ E : List LetterEntry}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐜𝐃" => flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ)
local notation "𝐨𝐝" => compressedBase 𝐜𝐃 path 0
local notation "𝐥𝐦" => Record.letterMapD' Cat K r leg cands ext g 𝐜𝐃
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)
local notation "𝐌₀" => rotMidDisc Cat r.program oR oL ss (rotPorts Cat r.program cJ.1) dJ
local notation "𝐍" => (portLens 𝐖 (Cat.ports r.program cJ.1)).sum

local notation "𝐩𝐬" => Cat.ports r.program cJ.1
local notation "𝐪𝐬" => Section14Composite.leafPorts Cat r.program (Cat.pws r.program 𝐩𝐬)

local notation "𝐘" => WordNode.dualWord (Cat.pws r.program 𝐩𝐬)
local notation "𝐩" => (⟨.pairing, Cat.capPorts r.program 𝐪𝐬, 𝐘 ++ Cat.pws r.program 𝐩𝐬, []⟩ : Section14Composite.Piece P)
local notation "𝐝" => Disc.pairing Gf [] 𝐘 R' 𝐩
local notation "𝐝₀" => rotDisc' Cat r.program oR oL ss cJ.1 c₂ dJ


local notation "𝐒" => rotSidesEntries Cat r.program oR oL ss cJ cR cL cLt cRt o
local notation "𝐃" => dualPorts 𝐩𝐬
local notation "𝐬" x:arg => rotSidesSym Cat r.program oR oL ss cJ o x

local notation "𝐑" => sideCurs oR
local notation "𝐋" => sideCurs oL


variable {RT : RecordDatum P.L} {d : ℕ} {code : RT.Perms ↪ Fin d}
    {c f : CExpr P.R.signature} {a v : ℕ} {lm : ℕ × ℕ → ℕ × ℕ} {y : List (Fin d)}

local notation "𝐌" => (𝐅 𝐌₀)
local notation "𝐡" b:arg => ∀ e ∈ 𝐒, ∀ x y, letterAtEntry 𝐖 (𝐅 𝐝₀) extMapOne e x = some y →
  True → lm x = (b + y.1, y.2)
local notation "𝐭" w:arg => RotTopLabels code 𝐌.varKinds y w (nVars 𝐌 - nVars (𝐅 dJ))

theorem rotTopLabels_at_read {m k : ℕ}
    (hR : RotSideWordsOK Cat r.program 𝐃 𝐑) (hL : RotSideWordsOK Cat r.program 𝐃 𝐋)
    (hss : seamsOf Cat r.program leg cands j oR oL (rotPorts Cat r.program cJ.1) m k = some ss)
    (hp : PosAt c f a i v) (h : 𝐡 a)
    (hgood : 𝐑 ≠ none ∨ 𝐋 ≠ none →
      ∃ f' a' i' v', PosAt c f' a' i' v' ∧ (𝐡 a') ∧ 𝐭 v') :
    𝐭 v := by
  by_cases hn : 𝐑 ≠ none ∨ 𝐋 ≠ none
  · obtain ⟨f',a',i',v',hp',h',hl⟩ := hgood hn
    have he := rotSidesRead_varBase (cJ := cJ) hR hL hn hp hp' h h'
    rw [he]
    exact hl
  · have hr : oR = none := by cases oR <;> simp [sideCurs] at hn ⊢
    have hl : oL = none := by cases oL <;> simp [sideCurs] at hn ⊢
    subst oR oL
    exact rotTopLabels_noSides Cat r.program code dJ y v hss

end SymPlGH.Paper.Section14Record
