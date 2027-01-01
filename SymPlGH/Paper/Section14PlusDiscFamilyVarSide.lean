module

public import SymPlGH.Paper.Section14PlusDiscFamilyVarBase
public import SymPlGH.Paper.Section14PlusDiscFamilyHeadSides

/-! # The variable offset at a nonempty side is fixed by the table -/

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

theorem rotSidesEntries_nonempty (hR : RotSideWordsOK Cat r.program 𝐃 𝐑)
    (hL : RotSideWordsOK Cat r.program 𝐃 𝐋) (hne : 𝐑 ≠ none ∨ 𝐋 ≠ none) :
    ∃ e ∈ 𝐒, ∃ x y, letterAtEntry 𝐖 (𝐅 𝐝₀) extMapOne e x = some y := by
  have hs : ∀ N M, 𝐑 = some (N,M) → (portWordAt 𝐖 (Cat.leafAddr r.program (N,true),false)).length = 1 := by
    intro N M he
    rw [he] at hR
    exact hR.1
  have ht : ∀ N M, 𝐋 = some (N,M) → (portWordAt 𝐖 (Cat.leafAddr r.program (N,true),false)).length = 1 := by
    intro N M he
    rw [he] at hL
    exact hL.1
  let k : ℕ → ℕ × ℕ := fun _ => (0,0)
  have he := sidesSrc_img Cat (ws := r.program) (sIR := k) (sIL := k) hs ht
  have hlen : 0 < (runSrc 𝐖 (sidesSrcE Cat r.program 𝐑 𝐋) o).length := by
    unfold sidesSrcE
    rw [length_runSrc_idPorts_sidePortW Cat r.program
      (fun t _ => (srcWO k 𝐑 ++ srcWO k 𝐋).getD t (k 0)) _ 0, he]
    cases h₁ : 𝐑 <;> cases h₂ : 𝐋 <;> simp [srcWO, h₁, h₂] at hne ⊢
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hlen)
  have hx := runSrc_isLetter _ _ _ hz
  refine ⟨_, List.mem_append_left _ (sidePartEntries_mem (tgt := rotSidesSym Cat r.program oR oL ss cJ o)
    hx.1 hx.2.1 hx.2.2), z.1, (compressedBase (𝐅 𝐝₀) (𝐬 z.1).1 0 + (𝐬 z.1).2.1, (𝐬 z.1).2.2), ?_⟩
  rw [letterAtEntry_partL, ite_eq_left (Prod.eta z.1).symm]

theorem rotSidesRead_varBase {c f f' : CExpr P.R.signature} {a b i' v v' : ℕ}
    {lm : ℕ × ℕ → ℕ × ℕ}
    (hR : RotSideWordsOK Cat r.program 𝐃 𝐑) (hL : RotSideWordsOK Cat r.program 𝐃 𝐋)
    (hne : 𝐑 ≠ none ∨ 𝐋 ≠ none) (hp : PosAt c f a i v) (hp' : PosAt c f' b i' v')
    (h : ∀ e ∈ 𝐒, ∀ x y, letterAtEntry 𝐖 (𝐅 𝐝₀) extMapOne e x = some y → True → lm x = (a+y.1,y.2))
    (h' : ∀ e ∈ 𝐒, ∀ x y, letterAtEntry 𝐖 (𝐅 𝐝₀) extMapOne e x = some y → True → lm x = (b+y.1,y.2)) :
    v = v' := by
  obtain ⟨e,he,x,y,hy⟩ := rotSidesEntries_nonempty (o := o) (cR := cR) (cL := cL)
    (cLt := cLt) (cRt := cRt) (ss := ss) (dJ := dJ) (c₂ := c₂) hR hL hne
  exact hp.vb_eq_of_read hp' (h e he x y hy trivial) (h' e he x y hy trivial)

end SymPlGH.Paper.Section14Record
