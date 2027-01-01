module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotLift
public import SymPlGH.Paper.Section14PlusDiscFamilyRotArmAt
public import SymPlGH.Paper.Section14PlusDiscFamilyRotTops
public import SymPlGH.Paper.Section14PlusDiscFamilyRotInLen
public import SymPlGH.Paper.Section14PlusDiscFamilyRotKeys

/-!
# The arm move and both outer target lists of the actual rotation
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {q : ℕ × Bool}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {ρ : H} {c : CExpr P.R.signature} {yT yD : List (Fin d)} {o i vbT vbD j : ℕ} {l l' : H}
  {Δ : Disc Letter (Section14Composite.Piece P)} {J : CExpr P.R.signature}
  {oR oL : Option (RotSide P)} {c₁ : List Item} {pre suf : List (ℕ × Bool)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐫" => rotTop code act 𝐢 𝐨
local notation "𝐦" => armMove T code act 𝐢 𝐨 P.X 𝐖
local notation "𝐬" => srcMoves T code act 𝐢 𝐨 P.X 𝐖
local notation "𝐰" => WireMove T code act 𝐢 𝐨 P.X 𝐖 (plusPasses 𝐖) ρ c yD
local notation "𝐘" => Cat.pws ws [q]
local notation "𝐧" => (portWordAt 𝐖 q).length
local notation "𝐩" => rotSideColours Cat oR ++ rotSideColours Cat oL
local notation "𝐐" => Cat.idPorts ws (dualPorts (Cat.ports ws c₁))
local notation "𝐏" => Cat.idPorts ws (Cat.ports ws c₁)
local notation "𝐮" => (Cat.pws ws pre).map P.X.letterOf
local notation "𝐯" => (Cat.pws ws suf).map P.X.letterOf
local notation "𝐤" => (Cat.pws ws pre).length + j
local notation "𝐢₀" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws (𝐩))
local notation "𝐀" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws 𝐘)
local notation "𝐃" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr 𝐊 𝐘))

variable {ss : List (Option (RotSide P) × Option (RotSide P))}
    {dJ : Disc Letter (Section14Composite.Piece P)} {c₂ : List Item}

local notation "𝐁" => flatten Cat ws (Disc.term 𝐊 (rotEdgeInside Cat ws oR oL ss pre suf dJ))
local notation "𝐂" => CExpr.tensor 𝐢₀ (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws 𝐘))
local notation "𝐈" => CExpr.tensor (flatten Cat ws (rotChi Cat ws oR oL q)) 𝐃
local notation "𝐩𝐬" => rotPorts Cat ws c₁
local notation "𝐌" => flatten Cat ws (Disc.term 𝐊 (rotMidDisc Cat ws oR oL ss 𝐩𝐬 dJ))
local notation "𝐄" => flatten Cat ws (Disc.term 𝐊 (rotDisc' Cat ws oR oL ss c₁ c₂ dJ))
local notation "𝐉" => flatten Cat ws (Disc.term 𝐊 dJ)
local notation "𝐕" => wireBaseV 𝐌 (rotMidPath oR oL ss 𝐩𝐬) vbD
local notation "𝐍" => (portLens 𝐖 (Cat.ports ws c₁)).sum
local notation "𝐎" => rotEdgeBase Cat ws oR oL ss 𝐩𝐬 dJ pre o
local notation "𝐨𝐉" => rotMidChildBase Cat ws oR oL ss 𝐩𝐬 dJ o
local notation "𝐚" => 𝐎 + leafCount 𝐂 + leafCount 𝐈
local notation "𝐑" => ((𝐚) + leafCount 𝐀 + leafCount 𝐁 + (𝐧 - 1 - j),0)
local notation "𝐟" => rotCupImage Cat ws oR oL ss dJ c₁ c₂ o
local notation "𝐠" => rotLeftImage Cat ws oR oL ss dJ c₁ c₂ o

variable
    (hp : PosAtL 𝐨 ρ c 𝐄 o i vbD l)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hW : Cat.WordsListed ws) (hc : LetTyped P.X 𝐖 c)
    (hq : ∀ q ∈ 𝐩𝐬, q.1 < Cat.n1 ws)
    (hJ : 𝐨 𝐉 = 𝐨 J)
    (hl : RotTopLabels code (𝐌).varKinds yD vbD (nVars 𝐌 - nVars 𝐉))
    (ht : 𝐫 J yT (vbT + nVars 𝐐) (permLift (𝐨 𝐏) l) =
      𝐫 𝐉 yD 𝐕 (permLift (𝐨 𝐏) l))

include hp hact hone hσ hW hc hq hJ hl ht

theorem rotArms_split (hs : 𝐩𝐬 = pre ++ q :: suf) (hj : j < 𝐧) :
    𝐰 (𝐟 (𝐤)) (𝐠 (𝐤)) (𝐦 𝐐 (.tensor J 𝐏) l yT vbT (𝐤)) ∧
    𝐠 (𝐤) = ((𝐚) + j,0) ∧ 𝐰 (𝐟 (𝐤)) 𝐑 1 := by
  obtain ⟨i', hw⟩ := hp.rotLift hσ hW hs
  have hq' := hq q (by rw [hs]; simp)
  have hlen := rotInLen_at hW hw hc
  have hB := rotLift_inside_out hσ hW oR oL ss pre suf hJ
  have htop := rotTops_arm Cat ws T code act hact hone hσ hW oR oL ss dJ c₁ hs hl ht
  obtain ⟨h₁,h₂⟩ := rotArm_at hact hσ hs hq' hW hw hlen hB rfl htop hj
  obtain ⟨e₁,e₂⟩ := rotImages_split Cat ws oR oL ss dJ c₁ c₂ o hW hs j hj
  rw [e₁, e₂]
  exact ⟨h₁,rfl,h₂⟩


/-- The second-band arm and three target intervals, all from the same wrap positions. -/
theorem rotArms_inputs {m : ℕ} (hm : m = (runTgt 𝐖 𝐉 (𝐨𝐉)).length) :
    (∀ k < 𝐍, 𝐰 (𝐟 k) (𝐠 k) (𝐦 𝐐 (.tensor J 𝐏) l yT vbT k)) ∧
    (∀ j < 𝐍, ((runTgt 𝐖 𝐌 o).map Prod.fst)[j]? = some (𝐠 j)) ∧
    (∀ j z, ((runTgt 𝐖 𝐉 (𝐨𝐉))[j]?).map Prod.fst = some z →
      ((runTgt 𝐖 𝐌 o).map Prod.fst)[𝐍 + j]? = some z) ∧
    (∀ j < 𝐍, ∃ z, ((runTgt 𝐖 𝐌 o).map Prod.fst)[𝐍 + m + j]? = some z ∧
      𝐰 (𝐟 (𝐍 - 1 - j)) z 1) := by
  constructor
  · intro k hk
    obtain ⟨pre,q,suf,j,hs,hj,rfl⟩ := rotArm_position Cat ws c₁ hk
    exact (rotArms_split hp hact hone hσ hW hc hq hJ hl ht hs hj).1
  · exact rotEdge_inputs Cat ws oR oL ss dJ o c₁ hW 𝐟 𝐠 (fun a b => 𝐰 a b 1) hm
      (fun _ _ _ hs _ hj => (rotArms_split hp hact hone hσ hW hc hq hJ hl ht hs hj).2)

end SymPlGH.Paper.Section14Record
