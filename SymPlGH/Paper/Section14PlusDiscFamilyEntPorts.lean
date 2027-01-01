module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntArms
public import SymPlGH.Paper.Section14PlusDiscFamilyEntZ
public import SymPlGH.Paper.Section14PlusDiscFamilySyncPorts

/-! # Typed letters through the port half of the rotation -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {yT yD : List (Fin d)} {iD vbD : ℕ} {l : H}
  {oR oL : Option (Section14Composite.RotSide P)} {ss : List (Option (Section14Composite.RotSide P) × Option (Section14Composite.RotSide P))}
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
local notation "𝐫𝐥" => Section14Composite.leafPorts Cat r.program R'

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐐" => Cat.idPorts r.program (dualPorts (Cat.ports r.program c₁))
local notation "𝐏" => Cat.idPorts r.program (Cat.ports r.program c₁)
local notation "𝐌₀" => rotMidDisc Cat r.program oR oL ss (rotPorts Cat r.program c₁) dJ
local notation "𝐌" => 𝐅 𝐌₀
local notation "𝐉" => 𝐅 dJ
local notation "𝐕" => wireBaseV 𝐌 (rotMidPath oR oL ss (rotPorts Cat r.program c₁)) vbD
local notation "𝐍" => (portLens 𝐖 (Cat.ports r.program c₁)).sum
local notation "𝐟" => rotCupImage Cat r.program oR oL ss dJ c₁ c₂ 𝐨𝐝
local notation "𝐠" => rotLeftImage Cat r.program oR oL ss dJ c₁ c₂ 𝐨𝐝


local notation "𝐩𝐬" => Cat.ports r.program c₁
local notation "𝐫𝐬" => Cat.ports r.program c₂
local notation "𝐒" => Cat.idPorts r.program Lw
local notation "𝐔" => Cat.cupPorts r.program (dualPorts 𝐩𝐬)
local notation "𝐀" => CExpr.tensor 𝐒 𝐔
local notation "𝐁" => CExpr.tensor G 𝐏
local notation "𝐂" => CExpr.tensor 𝐐 (.tensor J 𝐏)
local notation "𝐙" => CExpr.tensor (Cat.capPorts r.program 𝐩𝐬) (Cat.idPorts r.program (𝐫𝐬 ++ 𝐩𝐬))
local notation "𝐓" => Cat.rotMapE r.program J G Lw 𝐩𝐬 𝐫𝐬
local notation "𝐪𝐬" => Section14Composite.leafPorts Cat r.program (Cat.pws r.program 𝐩𝐬)
local notation "𝐨𝐁" => o + leafCount 𝐀
local notation "𝐨𝐂" => o + leafCount 𝐀 + leafCount 𝐁
local notation "𝐨𝐙" => o + leafCount 𝐀 + leafCount 𝐁 + leafCount 𝐂
local notation "𝐯𝐂" => vb + nVars 𝐀 + nVars 𝐁
local notation "𝐬" => (runTgt 𝐖 𝐒 o).length
local notation "𝐦" => (runTgt 𝐖 J (𝐨𝐂 + leafCount 𝐐)).length
local notation "𝐆" => 𝐅 Gf
local notation "𝐃" => CExpr.comp 𝐆 (.tensor (Cat.idPorts r.program []) (.tensor (Cat.capPorts r.program 𝐪𝐬) (Cat.idPorts r.program 𝐫𝐥)))
local notation "𝐨𝐃" => 𝐨𝐝 + leafCount 𝐆 + 1
local notation "𝐬𝐢" => tensorσ (2 * 𝐍) (2 * 𝐍) id σ
local notation "𝐥𝐞" => LeafEntry T 𝐢 𝐨 P.X 𝐖 1 𝐜𝐃 0
local notation "𝐄𝐒" => Record.EntSim Cat K r leg cands ext g T 𝐢 𝐨 P.X U Δ
local notation "𝐐𝐰" => List.map P.X.letterOf (Cat.pws r.program (dualPorts 𝐩𝐬))
local notation "𝐥𝐐" => permLift (𝐨 (.tensor J 𝐏)) l

local notation "𝐑𝐄" => rotPortEntries Cat r.program oR oL ss (dualPorts 𝐩𝐬) 𝐩𝐬 𝐫𝐬 (o + leafCount 𝐒)
  (𝐨𝐁 + leafCount G) 𝐨𝐂 (𝐨𝐂 + leafCount 𝐐 + leafCount J) 𝐨𝐙 (𝐨𝐙 + leafCount (Cat.capPorts r.program 𝐩𝐬))

local notation "𝐘" => WordNode.dualWord (Cat.pws r.program 𝐩𝐬)
local notation "𝐩" => (⟨.pairing, Cat.capPorts r.program 𝐪𝐬, 𝐘 ++ Cat.pws r.program 𝐩𝐬, []⟩ : Section14Composite.Piece P)
local notation "𝐝" => Disc.pairing Gf [] 𝐘 R' 𝐩
local notation "𝐝₀" => rotDisc' Cat r.program oR oL ss c₁ c₂ dJ
local notation "𝐥" => permLift (𝐨 𝐏) l

variable {dimE : ℕ → ℕ}

theorem Record.entSim_rotPorts (code : RT.Perms ↪ Fin d)
    (h : DiscInnerE 𝐊 isDiscL splitAtL cutAtL 𝐝₀ E₀ 𝐝 E σ)
    (hf : FamDiscAt Δ path 𝐝) (hL : ∀ e ∈ E, UnderE path e 𝐄)
    (hv : 𝐝₀.Valid 𝐊) (hvΔ : Δ.Valid 𝐊) (hd : PartsDen Cat r.program (Δ.term 𝐊))
    (hext : ∀ b oT tag args x y, g b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, g b o rotOneTag [p,u,v] (o,p) = some (b+u,v))
    (hsub : ∀ e ∈ 𝐑𝐄, e ∈ E₀)
    (hp : PosAtL 𝐨 1 𝐜𝐃 (𝐅 𝐝) 𝐨𝐝 iD vbD l)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hdualL : ∀ (l : H) (x : Letter), T.lo (T.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) =
      RT.dual (T.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hpiece : PieceHyps Cat r.program dimE) (hJo : 𝐨 𝐉 = 𝐨 J)
    (hJ : 𝐄𝐒 J (𝐨𝐂 + leafCount 𝐐) 𝐥)
    (hsides : (∀ (j : ℕ) a, (T.word 𝐐𝐰 l)[j]? = some a → 𝐥𝐞 (𝐟 j) a) →
      𝐄𝐒 𝐒 o (permLift (𝐨 𝐔) l) ∧ 𝐄𝐒 G 𝐨𝐁 𝐥) : 𝐄𝐒 𝐓 o l := by
  have hn : 𝐘.length = 𝐍 := by
    rw [portLens_sum]
    simp [WordNode.dualWord, PlusCatalogue.portsWord, PlusCatalogue.pws]
  have hn' : 𝐍 ≤ 2 * 𝐘.length := by rw [hn, two_mul]; exact Nat.le_add_right _ _
  obtain ⟨hcup, hP₁, hQ, hP, hcap⟩ := rotReads_sync (U := U) h hf hL hv hn' hext hap hg hsub
  obtain ⟨hid, hr, hts⟩ := rotReads_front (U := U) h hf hL hvΔ hd hext hap hsub
  obtain ⟨G', R'', E', hp', hD, _⟩ := DiscInnerE.pair (Ea := []) hv (by simp) h
  cases hp'
  rw [hn] at hD
  have ha : FamDiscAt 𝐝 [Step.compL] Gf := .pairing .self
  have hdG := ha.partsDen (hf.partsDen hd)
  have hpG : PosAtL 𝐨 1 𝐜𝐃 𝐆 𝐨𝐝 (iD+1) vbD l := (show PosAtL 𝐨 1 𝐜𝐃 𝐃 𝐨𝐝 iD vbD l from hp).compL
  obtain ⟨ha₁,ha₂⟩ := rotEnt_arms (path := path) (Δ := Δ) c₂ code hact hone hσ hpiece.listed hv.1 hdG hD hpG hJo
  obtain ⟨hS,hG⟩ := hsides ha₁
  have hhw : Cat.pws r.program (𝐫𝐬 ++ 𝐩𝐬) = 𝐝₀.front 𝐊 := by
    simp [rotDisc', Disc.front, PlusCatalogue.pws]
  have hZ := Record.entSim_rotZ (G := Gf) (R' := R') (Y := 𝐘) (pp := 𝐩) (d := 𝐝₀) (oD := 𝐨𝐝) (l := l)
    (rs := 𝐫𝐬) (ps := 𝐩𝐬) (o := 𝐨𝐙) hσ hdualL hds h.toE.toAt
    hpiece (hf.valid hvΔ) (hf.partsDen hd) hp rfl hhw (pws_listedW Cat r.program hpiece.listed _) hcap hid
  have h₁ : ∀ j b, (T.word 𝐐𝐰 l)[j]? = some b →
      ∃ a', 𝐥𝐞 (𝐟 j) a' ∧ RT.letterSort a' = RT.letterSort b := fun j b e => ⟨b,ha₁ j b e,rfl⟩
  have hu := Record.entSim_wingCup (ps := 𝐩𝐬) (o := o + leafCount 𝐒) (l := l) (f := 𝐟) hσ hdualL hds hcup h₁
  have hp₁ := Record.entSim_wingP (ps := 𝐩𝐬) (o := 𝐨𝐁 + leafCount G) (l := l) (f := 𝐟) hσ hdualL hds hP₁ h₁
  have hp₂ := Record.entSim_wingP (ps := 𝐩𝐬) (o := 𝐨𝐂 + leafCount 𝐐 + leafCount J) (l := l) (f := 𝐟) hσ hdualL hds hP h₁
  have hq := Record.entSim_wingQ (ps := 𝐩𝐬) (o := 𝐨𝐂) (l := 𝐥𝐐) (g := 𝐠) hQ (fun j b e => ⟨b,ha₂ j b e,rfl⟩)
  exact Record.entSim_comp (Record.entSim_tensor hS hu)
    (Record.entSim_comp (Record.entSim_tensor hG hp₁)
      (Record.entSim_comp (Record.entSim_tensor hq (Record.entSim_tensor hJ hp₂)) hZ))

end SymPlGH.Paper.Section14Record
