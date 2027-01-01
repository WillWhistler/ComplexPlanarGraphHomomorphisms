module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntCurrent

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

theorem entSide_marks {oS : Option (Section14Composite.RotSide P)} {sI : ℕ → ℕ × ℕ}
    {ji ja : ℕ} {u v : Word}
    (h : EntBankLaws Cat T) (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (htr : ∀ L M, Cat.trF r.program L M = Cat.trW (Cat.pws r.program L) M)
    (hs : SideSpec Cat r.program leg K i ji ja 𝐘 u v oS)
    (hreads : ∀ sp, oS = some sp → Cat.bank (sideCur sp) →
      sp.incl.src = [(Cat.trF r.program 𝐃𝐩 (sideCur sp),true)] → sp.adj.tgt = [(sideCur sp,true)] →
      𝐥𝐞 (sI 0) (T.lo l (P.X.letterOf (Cat.trF r.program 𝐃𝐩 (sideCur sp),true))) ∧
      𝐥𝐞 (sI 𝐃𝐩.length) (T.lo 𝐥 (P.X.letterOf (sideCur sp,true))) ∧
      ∀ m, 0 < m → m < 𝐃𝐩.length →
      𝐥𝐞 (sI m) (T.lo (permLift ((𝐩𝐞 (𝐃𝐩.take m))⁻¹) l)
        (P.X.letterOf (Cat.trF r.program (𝐃𝐩.drop m) (sideCur sp),true)))) : 𝐂𝐌 oS sI := by
  intro N M he
  obtain ⟨sp,ho,heq⟩ := Option.map_eq_some_iff.mp he
  rw [← pws_dualPorts, ho] at hs
  obtain ⟨hM,h₀,hn⟩ := ent_side_spec htr hs
  obtain ⟨h₁,h₂,h₃⟩ := hreads sp ho hM h₀ hn
  have e : (Cat.trF r.program 𝐃𝐩 (sideCur sp),sideCur sp) = (N,M) := by
    simpa only [h₀, List.headD_cons, sideCur] using heq
  cases e
  exact ⟨rfl,hM,entCurr_of_reads h hds hM h₁ h₂ h₃⟩

end SymPlGH.Paper.Section14Record
