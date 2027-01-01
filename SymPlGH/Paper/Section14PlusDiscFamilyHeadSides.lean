module

public import SymPlGH.Paper.Section14PlusDiscFamilyHeadRead
public import SymPlGH.Paper.Section14PlusDiscFamilyHeadGeom

/-! # The original images of all side entries after later insertions -/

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

theorem rotSidesRead_sync (h : DiscInnerE 𝐊 isDiscL splitAtL cutAtL 𝐝₀ E₀ 𝐝 E σ)
    (hf : FamDiscAt Δ path 𝐝) (hL : ∀ e ∈ E, UnderE path e 𝐄)
    (hv : 𝐝₀.Valid 𝐊)
    (hext : ∀ b oT tag args x y, g b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, g b o rotOneTag [p,u,v] (o,p) = some (b+u,v))
    (hn : 𝐃 ≠ []) (hss : SeamsShaped oR oL ss 𝐃.length)
    (hsub : ∀ e ∈ 𝐒, e ∈ E₀) :
    ∀ e ∈ 𝐒, ∀ x y, letterAtEntry 𝐖 (𝐅 𝐝₀) extMapOne e x = some y → U x →
      𝐥𝐦 x = (𝐨𝐝 + y.1, y.2) := by
  have hw : 𝐘.length = 𝐍 := by
    rw [portLens_sum]
    simp [WordNode.dualWord, PlusCatalogue.portsWord, PlusCatalogue.pws]
  have hu : 𝐍 ≤ 2 * 𝐘.length := by omega
  have hshape : ∀ x, PairHead 𝐊 𝐌₀ 𝐍 (𝐬 x).1 := by
    intro x
    unfold rotSidesSym rotQp
    rcases rotSidesImg_val Cat r.program (pI := rotSidesPI oR oL ss 𝐃.length)
          (sIR := rotSideSIR oR oL ss 𝐃.length) (sIL := rotSideSIL oR oL ss 𝐃.length)
          𝐃 (sideCurs oR) (sideCurs oL) o (rotSidesLeafB Cat r.program oR oL cJ o) x with
      ⟨t,u,he⟩ | ⟨m,he⟩ | ⟨m,he⟩
    · rw [he]; exact pairHead_PI Cat r.program oR oL ss cJ.1 dJ hn t u
    · rw [he]; exact pairHead_SIR Cat r.program oR oL ss cJ.1 dJ hn hss m
    · rw [he]; exact pairHead_SIL Cat r.program oR oL ss cJ.1 dJ hn hss m
  intro e he x y hy _
  have hm := hsub e he
  rcases List.mem_append.mp he with he | he
  all_goals
    obtain ⟨z, -, rfl⟩ := sidePartEntries_one he
    exact letterMapD'_head h hf hL hv hu (hshape z) hext hap hg hm hy

end SymPlGH.Paper.Section14Record
