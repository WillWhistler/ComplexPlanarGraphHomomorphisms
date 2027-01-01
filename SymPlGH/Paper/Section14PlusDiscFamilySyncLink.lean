module

public import SymPlGH.Paper.Section14PlusDiscFamilySyncLift
public import SymPlGH.Paper.Section14PlusDiscRotExt
public import SymPlGH.Paper.Section14PlusDiscFamilySyncFront

/-! # Middle child of a rotated map at its actual position -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {yT yD : List (Fin d)} {iD vbD : ℕ} {l : H}
  {oR oL : Option (RotSide P)} {ss : List (Option (RotSide P) × Option (RotSide P))}
  {c₁ c₂ : List Item} {dJ Gf FJ Δ : Disc Letter (Section14Composite.Piece P)} {J G cT : CExpr P.R.signature}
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
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐏" => Cat.idPorts r.program (Cat.ports r.program c₁)
local notation "𝐌₀" => rotMidDisc Cat r.program oR oL ss (rotPorts Cat r.program c₁) dJ
local notation "𝐌" => 𝐅 𝐌₀
local notation "𝐕" => wireBaseV 𝐌 (rotMidPath oR oL ss (rotPorts Cat r.program c₁)) vbD
local notation "𝐍" => (portLens 𝐖 (Cat.ports r.program c₁)).sum


local notation "𝐩𝐬" => Cat.ports r.program c₁
local notation "𝐪𝐬" => Section14Composite.leafPorts Cat r.program (Cat.pws r.program 𝐩𝐬)
local notation "𝐆" => 𝐅 Gf

local notation "𝐘" => WordNode.dualWord (Cat.pws r.program 𝐩𝐬)
local notation "𝐩" => (⟨.pairing, Cat.capPorts r.program 𝐪𝐬, 𝐘 ++ Cat.pws r.program 𝐩𝐬, []⟩ : Section14Composite.Piece P)
local notation "𝐝" => Disc.pairing Gf [] 𝐘 R' 𝐩
local notation "𝐝₀" => rotDisc' Cat r.program oR oL ss c₁ c₂ dJ
local notation "𝐥" => permLift (𝐨 𝐏) l

variable {j oJ vJ iJ : ℕ}
local notation "𝐜𝐓" => Record.plusD Cat K r
local notation "𝐱" => Record.xAt Cat K r j
local notation "𝐀" => (Record.letterEs' Cat K r leg cands ext j oJ).1
local notation "𝐁" => rotPorts Cat r.program c₁
local notation "𝐏₀" => rotMidPath oR oL ss 𝐁
local notation "𝐬𝐢" => tensorσ (2 * 𝐍) (2 * 𝐍) id σ

/-- The moved child has a root link at its text offset, a position at the original lift and a synchronized segment. -/
theorem rotSync_link (code : RT.Perms ↪ Fin d) (h : DiscInnerE 𝐊 isDiscL splitAtL cutAtL 𝐝₀ E₀ 𝐝 E σ)
    (hf : FamDiscAt Δ path 𝐝) (hL : ∀ e ∈ E, UnderE path e 𝐄)
    (hv : 𝐝₀.Valid 𝐊) (hd : PartsDen Cat r.program (Δ.term 𝐊))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hW : Cat.WordsListed r.program)
    (hp : PosAtL 𝐨 1 𝐜𝐃 (𝐅 𝐝) 𝐨𝐝 iD vbD l)
    (hj : (Record.partsAt' Cat leg cands K r j).disc = some dJ)
    (hsub : ∀ e ∈ prefL (rotInnerPath oR oL ss 𝐁.length) 𝐀, e ∈ E₀)
    : ∃ p F τ Ea i', FrontSync 𝐊 𝐌₀ 𝐏₀ dJ 𝐍 Gf p F ∧
      (∀ k < (dJ.front 𝐊).length, 𝐬𝐢 (𝐍 + k) = 𝐍 + τ k) ∧ DiscInsAt 𝐊 dJ F τ ∧
      Record.DLinkDisc Cat K r leg cands ext Δ j oJ (path ++ .compL :: p) F τ Ea ∧
      PosAtL 𝐨 1 𝐜𝐃 (𝐅 F) (compressedBase 𝐜𝐃 (path ++ .compL :: p) 0) i' 𝐕 𝐥 ∧
      compressedBase 𝐜𝐃 (path ++ .compL :: p) 0 = compressedBase 𝐆 p 𝐨𝐝 := by
  have hpre : ∀ e ∈ prefL 𝐏₀ 𝐀, UnderE [.compL] e E₀ := by
    intro e he
    obtain ⟨e',he',rfl⟩ := List.mem_map.mp he
    apply underE_pref
    apply hsub
    exact List.mem_map.mpr ⟨e',he',by simp [rotMidPath, rotInnerPath]⟩
  obtain ⟨G', R'', E', hp', hD, hE⟩ := DiscInnerE.pair hv hpre h
  cases hp'
  have hn : 𝐘.length = 𝐍 := by
    rw [portLens_sum]
    simp [WordNode.dualWord, PlusCatalogue.portsWord, PlusCatalogue.pws]
  rw [hn] at hD
  have hu : ∀ e ∈ 𝐀, UnderE 𝐏₀ e (prefL 𝐏₀ 𝐀) :=
    fun e he => underE_pref (List.mem_map.mpr ⟨e,he,rfl⟩)
  have h0 := frontMid_rotation Cat r.program oR oL ss dJ c₁
  obtain ⟨p,F,Ea,τ,hs,hi,he,hsig⟩ := DiscAfterE.project_sync hv.1 h0 hu (by omega) hD
  have ha : FamDiscAt 𝐝 [Step.compL] Gf := .pairing .self
  have hdG := ha.partsDen (hf.partsDen hd)
  have hpf : FamDiscAt 𝐝 (.compL :: p) F := .pairing hs.seg.fam
  have hlink : Record.DLinkDisc Cat K r leg cands ext Δ j oJ (path ++ .compL :: p) F τ Ea := by
    refine ⟨dJ, hj, hf.trans' hpf, hi.toInner.toE, ?_⟩
    intro e hem
    exact ((he e hem).trans hE).trans hL
  have hpG : PosAtL 𝐨 1 𝐜𝐃 𝐆 𝐨𝐝 (iD+1) vbD l := hp.compL
  obtain ⟨i',hpos'⟩ := rotSync_child_pos T Cat r.program oR oL hσ hW ss c₁ dJ code hact hone hs hdG hpG
  have hb : compressedBase 𝐜𝐃 (path ++ .compL :: p) 0 = compressedBase 𝐆 p 𝐨𝐝 := by
    rw [compressedBase_append_at _ (compressedSub_flatten (FamDiscAt.sub hf))]
    rfl
  rw [← hb] at hpos'
  exact ⟨p,F,τ,Ea,i',hs,hsig,hi.toInner.toE.toAt,hlink,hpos',hb⟩

end SymPlGH.Paper.Section14Record
