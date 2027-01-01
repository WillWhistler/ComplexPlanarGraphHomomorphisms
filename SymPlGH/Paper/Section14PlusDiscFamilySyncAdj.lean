module

public import SymPlGH.Paper.Section14PlusDiscFamilySyncLift

/-! # The position of the adjoints together with the child they feed -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

theorem FrontSync.trans_zero {W A : Type} {K : Kinds W A} {G F J G' F' J' : Disc W A}
    {p q r s : List Step} {i : ℕ}
    (h : FrontSync K G p F i G' q F') (h' : FrontSync K F r J 0 F' s J') :
    FrontSync K G (p ++ r) J i G' (q ++ s) J' := by
  induction h with
  | self => exact h'
  | left _ _ ht ih => exact .left _ (ih h') ht
  | right _ _ _ ih => exact .right _ _ (ih h')
  | seam _ _ _ ih => exact .seam _ _ (ih h')
  | wrap _ _ _ _ ih => exact .wrap _ _ _ (ih h')
  | pad _ _ _ hb ih => exact .pad _ _ (ih h') hb

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite
open PlanarCounting.Statement (ExactFieldPresentation)
variable {P : PlusData} {RT : RecordDatum P.L} {H : Type} [Group H]
  (T : LiftedLetters RT P.R.letters H) (Cat : PlusCatalogue P) (ws : WordProgram)
  (oR oL : Option (RotSide P))

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐨" => outPC T P.X (𝐖)
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term (𝐊) δ)
local notation "𝔻" => Disc Letter (Section14Composite.Piece P)
local notation "𝐒" => Option (RotSide P) × Option (RotSide P)
local notation "𝐈" w:arg => Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)
local notation "𝐏" pre:arg => wordPerm T.σ ((Cat.pws ws pre).map P.X.letterOf)
local notation "𝐋" => wireLift (𝐨)

variable (ss : List (𝐒)) (c₁ : List Item) (dJ : 𝔻)
local notation "𝐔" => rotPorts Cat ws c₁
local notation "𝐌" => rotMidDisc Cat ws oR oL ss 𝐔 dJ
local notation "𝐉" f:arg => adjL Cat oR oL (adjR Cat oR oL f)
local notation "𝐐" => inclPre oL ++ inclPre oR
local notation "𝐏₀" => inclPre oR ++ inclPre oL ++ seamInnerSteps ss 𝐔.length
local notation "𝐍" => (portLens (𝐖) (Cat.ports ws c₁)).sum
local notation "𝐒₀" => Cat.idPorts ws (Cat.ports ws c₁)

theorem rotSync_bottom :
    FrontSeg (𝐊) 𝐌 𝐏₀ (𝐉 dJ) 𝐍 := by
  have h := (frontMid_incl Cat ws oR oL _).trans (frontMid_wraps Cat ws oR oL ss 𝐔 (𝐉 dJ))
  rw [Nat.zero_add, rot_pws_rotPorts, pws_dualPorts] at h
  rw [portLens_sum]
  simpa only [WordNode.dualWord, List.length_reverse, List.length_map,
    PlusCatalogue.pws, PlusCatalogue.portsWord] using h

theorem rotSync_adj (F : 𝔻) :
    FrontSync (𝐊) (𝐉 dJ) 𝐐 dJ 0 (𝐉 F) 𝐐 F := by
  cases oL <;> cases oR
  · exact .self _ _
  · exact .seam _ _ (.self _ _)
  · exact .seam _ _ (.self _ _)
  · exact .seam _ _ (.seam _ _ (.self _ _))

variable (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
  (hW : Cat.WordsListed ws)
include hσ hW

theorem rotLift_bottom (l : H) : 𝐋 (𝐅 𝐌) 𝐏₀ l = permLift (𝐨 𝐒₀) l := by
  rw [rotMidDisc, rotLift_incl]
  have h := rotLift_inner_wraps T Cat ws oR oL hσ hW ss 𝐔 (𝐉 dJ) [] l
  rw [List.append_nil, rot_pws_rotPorts, pws_dualPorts, rotOut_dual T P.X hσ, inv_inv] at h
  rw [show 𝐨 𝐒₀ = 𝐏 (Cat.ports ws c₁) by rw [outPC, (rot_idPorts_letters Cat ws _).2]]
  simpa only [wireLift] using h

theorem rotSync_adj_pos {d : ℕ} (code : RT.Perms ↪ Fin d) {act : H → RT.Perms → RT.Perms}
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    {G F : 𝔻} {p : List Step} {c : CExpr P.R.signature} {o i v : ℕ} {l ρ : H}
    (hs : FrontSync (𝐊) 𝐌 𝐏₀ (𝐉 dJ) 𝐍 G p (𝐉 F))
    (hd : PartsDen Cat ws (G.term (𝐊))) (hp : PosAtL (𝐨) ρ c (𝐅 G) o i v l) :
    ∃ i', PosAtL (𝐨) ρ c (𝐅 (𝐉 F)) (compressedBase (𝐅 𝐌) 𝐏₀ o) i'
      (wireBaseV (𝐅 𝐌) 𝐏₀ v) (permLift (𝐨 𝐒₀) l) := by
  obtain ⟨i',hh⟩ := hs.posAtL code hact hone hσ hd hp
  rw [rotLift_bottom T Cat ws oR oL ss c₁ dJ hσ hW] at hh
  exact ⟨i',hh⟩

end SymPlGH.Paper.Section14Record
