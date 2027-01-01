module

public import SymPlGH.Paper.Section14PlusDiscFamilyVarRot
public import SymPlGH.Paper.Section14PlusDiscFamilySurfCore
public import SymPlGH.Paper.Section14PlusDiscFamilyHeadSides
public import SymPlGH.Paper.Section14PlusDiscNodeStepRotMap
public import SymPlGH.Paper.Section14PlusDiscReaderInv

/-! # A single actual link with the right D-slice supplies labels at every rotated placement -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P}
  {oR oL : Option (Section14Composite.RotSide P)} {ss : List (Option (Section14Composite.RotSide P) × Option (Section14Composite.RotSide P))}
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
  True → 𝐥𝐦 x = (b + y.1, y.2)
local notation "𝐭" w:arg => RotTopLabels code 𝐌.varKinds y w (nVars 𝐌 - nVars (𝐅 dJ))

variable {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {act : H → RT.Perms → RT.Perms}
    {kD : List PlusVarKey} {envD : ℕ → KeyParts} {F : Disc Letter (Section14Composite.Piece P)}

local notation "𝐄₀" => (Record.letterEs' Cat K r leg cands ext j o).1
local notation "𝐨" => outPC T P.X 𝐖

theorem rotTopLabels_of_link {m k : ℕ}
    (hΔ : (Record.partsAt' Cat leg cands K r j).disc = some 𝐝₀)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvr : Δ.Valid 𝐊) (hdr : PartsDen Cat r.program (Δ.term 𝐊))
    (hext : ∀ b oT tag args x y, g b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, g b o rotOneTag [p,u,v] (o,p) = some (b+u,v))
    (hv : 𝐝₀.Valid 𝐊)
    (hn : 𝐃 ≠ []) (hshape : SeamsShaped oR oL ss 𝐃.length)
    (hsub : ∀ e ∈ 𝐒, e ∈ 𝐄₀)
    (hR : RotSideWordsOK Cat r.program 𝐃 𝐑) (hL : RotSideWordsOK Cat r.program 𝐃 𝐋)
    (hss : seamsOf Cat r.program leg cands j oR oL (rotPorts Cat r.program cJ.1) m k = some ss)
    (hp : PosAt 𝐜𝐃 f a i v) (h : 𝐡 a)
    (hgood : 𝐑 ≠ none ∨ 𝐋 ≠ none →
      ∃ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δ j o Pth F σ E' ∧
        Record.DSliceDisc Cat r Δ kD envD j Pth F)
    (htop : ∀ w, KeysAt kD w (envD j).disc → 𝐭 w) :
    𝐭 v := by
  refine rotTopLabels_at_read (cJ := cJ) (cR := cR) (cL := cL) (cLt := cLt) (cRt := cRt)
    (o := o) (dJ := dJ) (r := r) (c₂ := c₂) (lm := 𝐥𝐦) hR hL hss hp h ?_
  intro hne
  obtain ⟨Pth, F, σ, E', hlink, hslice⟩ := hgood hne
  obtain ⟨d', hΔ', hfam, hins, hEs⟩ := hlink
  rw [hΔ] at hΔ'
  cases hΔ'
  obtain ⟨G, EG, Wp, s, τ, hwr, hinner, -, hunder⟩ := DiscInsE.inner hins
  obtain ⟨Gf, R', Ea', rfl, -, -⟩ := DiscInnerE.pair (Ea := []) hv (by simp) hinner
  have hvF := hfam.valid hvr
  have hdF := hfam.partsDen hdr
  have hF := famDiscAt_compressedSub (Cat := Cat) (r := r) hfam
  obtain ⟨iF, vF, hpF⟩ := posAt_of_compressedSub hF
  obtain ⟨lF, hD⟩ := hpF.exists_posAtL (outP := 𝐨) (1 : H)
  have hk := hslice iF vF hpF
  have hbaseG : compressedBase 𝐜𝐃 (Pth ++ Wp) 0 =
      compressedBase (𝐅 F) Wp (compressedBase 𝐜𝐃 Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hF
  obtain ⟨iG, hG⟩ := EndWrap.posAtL_atV code hact hone hσ hwr hvF hdF _ _ _ _ hD
  rw [← hbaseG] at hG
  have hf : FamDiscAt Δ (Pth ++ Wp) 𝐝 := hfam.trans' hwr.fam
  have hE : ∀ e ∈ EG, UnderE (Pth ++ Wp) e 𝐄 := fun e he => (hunder e he).trans hEs
  refine ⟨_, _, _, _, hG.posAt, ?_, htop _ hk⟩
  exact rotSidesRead_sync (U := fun _ => True) (cJ := cJ) (cR := cR) (cL := cL)
    (cLt := cLt) (cRt := cRt) (o := o) (r := r) (oR := oR) (oL := oL)
    (ss := ss) (c₂ := c₂) (dJ := dJ) hinner hf hE hv hext hap hg hn hshape hsub

end SymPlGH.Paper.Section14Record
