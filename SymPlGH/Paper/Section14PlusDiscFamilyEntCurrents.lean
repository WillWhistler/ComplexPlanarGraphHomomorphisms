module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntCurParts

/-! # All current marks at their original addresses in the moved rotation -/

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


variable {tR tL j k iA vA : ℕ} {uR uL vR vL : Word}
local notation "𝐛" => rotPorts Cat r.program c₁
local notation "𝐮" => inclPre oR ++ inclPre oL ++ seamInnerSteps ss 𝐛.length
local notation "𝐚" => EntAt Cat r.program T 𝐜𝐃
local notation "𝐃𝐩" => dualPorts 𝐩𝐬
local notation "𝐫𝐝" => readTarget (𝐅 𝐝₀) 𝐨𝐝
local notation "𝐫𝐜" => fun m => 𝐫𝐝 (rotSideSIR oR oL ss 𝐃𝐩.length m)
local notation "𝐥𝐜" => fun m => 𝐫𝐝 (rotSideSIL oR oL ss 𝐃𝐩.length m)
local notation "𝐂𝐌" s:arg z:arg => ∀ N M, sideCurs s = some (N,M) → N = Cat.trF r.program 𝐃𝐩 M ∧
  Cat.bank M ∧ EntCurrMarks Cat r.program T 𝐚 z 𝐃𝐩 M 0 𝐥
local notation "𝐝𝐋" => Record.discLeg Cat K r
local notation "𝐀𝐝" => 𝐅 (adjL Cat oR oL (adjR Cat oR oL FJ))
local notation "𝐩𝐞" ps:arg => wordPerm T.σ ((Cat.pws r.program ps).map P.X.letterOf)

theorem entSide_currents (code : RT.Perms ↪ Fin d)
    (he : r.exprs[i]? = some (.rotMap tR tL j k))
    (h : EntBankLaws Cat T)
    (hσc : ∀ s b, T.σ (P.X.letterOf (Cat.colourLetter s b)) = 1)
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hW : Cat.WordsListed r.program)
    (htr : ∀ L M, Cat.trF r.program L M = Cat.trW (Cat.pws r.program L) M)
    (hR : SideSpec Cat r.program 𝐝𝐋 K i 0 3 𝐘 uR vR oR)
    (hL : SideSpec Cat r.program 𝐝𝐋 K i 1 2 𝐘 uL vL oL)
    (hr : ∀ s ∈ oR, RotInclForm Cat r.program s) (hl : ∀ s ∈ oL, RotInclForm Cat r.program s)
    (hrA : ∀ s ∈ oR, RotAdjForm Cat r.program s) (hlA : ∀ s ∈ oL, RotAdjForm Cat r.program s)
    (hne : 𝐃𝐩 ≠ [])
    (hseams : seamsOf Cat r.program 𝐝𝐋 cands i oR oL 𝐛 1 (𝐛.length - 1) = some ss)
    (hinner : DiscInnerE 𝐊 isDiscL splitAtL cutAtL 𝐝₀ E₀ 𝐝 E σ)
    (hv : 𝐝₀.Valid 𝐊) (hd : PartsDen Cat r.program (Gf.term 𝐊))
    (hp : PosAtL 𝐨 1 𝐜𝐃 (𝐅 𝐝) 𝐨𝐝 iD vbD l)
    (hA : PosAtL 𝐨 1 𝐜𝐃 𝐀𝐝 (compressedBase 𝐌 𝐮 𝐨𝐝) iA vA 𝐥) :
    (𝐂𝐌 oR 𝐫𝐜) ∧ (𝐂𝐌 oL 𝐥𝐜) := by
  have heq : 𝐛 = 𝐃𝐩 := rotPorts_eq_of_ne Cat r.program hne
  have hne' : 𝐛 ≠ [] := by rw [heq]; exact hne
  have hn : 𝐘.length = 𝐍 := by
    rw [portLens_sum]
    simp [WordNode.dualWord, PlusCatalogue.portsWord, PlusCatalogue.pws]
  obtain ⟨G', R'', E', hp', hD, _⟩ := DiscInnerE.pair (Ea := []) hv (by simp) hinner
  cases hp'
  rw [hn] at hD
  have hpG : PosAtL 𝐨 1 𝐜𝐃 𝐆 𝐨𝐝 (iD+1) vbD l := (show PosAtL 𝐨 1 𝐜𝐃 𝐃 𝐨𝐝 iD vbD l from hp).compL
  have hall : ∀ u ∈ oL, Cat.bank (sideCur u) ∧ u.incl.src = [(Cat.trF r.program 𝐃𝐩 (sideCur u),true)] ∧
      u.adj.tgt = [(sideCur u,true)] := by
    intro u hu
    change oL = some u at hu
    rw [← pws_dualPorts,hu] at hL
    exact ent_side_spec htr hL
  have ha : ∀ u ∈ oL, ∃ N, Cat.bank N ∧ u.incl.src = [(N,true)] :=
    fun u hu => ⟨_,h.trF _ (hall u hu).1,(hall u hu).2.1⟩
  have ha' : ∀ u ∈ oL, Cat.bank (sideCur u) ∧ u.adj.tgt = [(sideCur u,true)] :=
    fun u hu => ⟨(hall u hu).1,(hall u hu).2.2⟩
  constructor
  · refine entSide_marks (sI := 𝐫𝐜) h hds htr hR ?_
    intro sp ho hM h₀ hn'
    have ha₀ := entInclReadR h (h.trF (ws := r.program) 𝐃𝐩 hM) ho (hr sp ho) h₀ ha hinner hv hp
    have haₙ := entAdjReadR (c₂ := c₂) h hM ho (hrA sp ho) hn' ha' hne' hA
    rw [heq] at ha₀ haₙ
    refine ⟨ha₀,haₙ,?_⟩
    intro m hm hlt
    have hlt' : m < 𝐛.length := by rw [heq]; exact hlt
    obtain ⟨sp',hsp,hf,hs⟩ := ent_seam_spec_R he hseams hm hlt' ho
    have hi := entSeamReadR (c₂ := c₂) code hact hone hW hm hlt' hv.1 hd hD hpG
      h hσc (h.trF (ws := r.program) (𝐛.drop m) hM) hsp hf hs ho
    rw [heq] at hi
    exact hi
  · refine entSide_marks (sI := 𝐥𝐜) h hds htr hL ?_
    intro sp ho hM h₀ hn'
    have ha₀ := entInclReadL h (h.trF (ws := r.program) 𝐃𝐩 hM) ho (hl sp ho) h₀ hinner hv hp
    have haₙ := entAdjReadL (c₂ := c₂) h hM ho (hlA sp ho) hn' hne' hA
    rw [heq] at ha₀ haₙ
    refine ⟨ha₀,haₙ,?_⟩
    intro m hm hlt
    have hlt' : m < 𝐛.length := by rw [heq]; exact hlt
    obtain ⟨sp',hsp,hf,hs⟩ := ent_seam_spec_L he hseams hm hlt' ho
    have hi := entSeamReadL (c₂ := c₂) code hact hone hW hm hlt' hv.1 hd hD hpG
      h (h.trF (ws := r.program) (𝐛.drop m) hM) hsp hf hs ho
    rw [heq] at hi
    exact hi

end SymPlGH.Paper.Section14Record
