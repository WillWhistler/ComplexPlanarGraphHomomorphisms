module

public import SymPlGH.Paper.Section14PlusDiscFamilySyncBase
public import SymPlGH.Paper.Section14PlusDiscFamilyFrontMid
public import SymPlGH.Paper.Section14PlusDiscFamilyRotTops

/-! # Lift at the middle child after insertions -/

@[expose] public section
noncomputable section
set_option autoImplicit false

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

variable (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
  (hW : Cat.WordsListed ws)
include hσ hW

theorem rotLift_inner_wraps (ss : List (𝐒)) (D : List (ℕ × Bool)) (a : 𝔻) (p : List Step) (l : H) :
    𝐋 (𝐅 (rotWraps' Cat ws oR oL ss D a)) (seamInnerSteps ss D.length ++ p) l =
      𝐋 (𝐅 a) p (permLift ((𝐏 D)⁻¹) l) := by
  induction D generalizing ss l with
  | nil => simp [rotWraps', seamInnerSteps, PlusCatalogue.pws, permLift]
  | cons q qs ih =>
    cases qs with
    | nil => exact rotLift_wrap T Cat ws oR oL hσ hW q a p l
    | cons r rs =>
      have hp : Cat.pws ws (q :: r :: rs) = Cat.pws ws [q] ++ Cat.pws ws (r :: rs) := by
        simp [PlusCatalogue.pws]
      rw [rotWraps', List.length_cons, List.length_cons, seamInnerSteps,
        List.append_assoc, List.append_assoc,
        rotLift_wrap T Cat ws oR oL hσ hW, rotLift_seam]
      simp only [List.length_cons] at ih
      rw [ih, hp, List.map_append, wordPerm_append]
      simp [permLift, mul_assoc]

variable (ss : List (𝐒)) (c₁ : List Item) (dJ : 𝔻)
local notation "𝐔" => rotPorts Cat ws c₁
local notation "𝐌" => rotMidDisc Cat ws oR oL ss 𝐔 dJ
local notation "𝐑" => rotMidPath oR oL ss 𝐔
local notation "𝐒₀" => Cat.idPorts ws (Cat.ports ws c₁)

theorem rotLift_inner (l : H) : 𝐋 (𝐅 𝐌) 𝐑 l = permLift (𝐨 𝐒₀) l := by
  rw [rotMidDisc, rotMidPath, List.append_assoc _ _ (inclPre oR), List.append_assoc,
    rotLift_incl, rotLift_inner_wraps T Cat ws oR oL hσ hW, rot_pws_rotPorts,
    pws_dualPorts, rotOut_dual T P.X hσ, inv_inv, show 𝐨 𝐒₀ = 𝐏 (Cat.ports ws c₁) by
      rw [outPC, (rot_idPorts_letters Cat ws _).2]]
  simpa only [List.append_nil, wireLift] using
    rotLift_adj T Cat ws oR oL dJ [] (permLift (𝐏 (Cat.ports ws c₁)) l)

theorem rotSync_child_pos {d : ℕ} (code : RT.Perms ↪ Fin d) {act : H → RT.Perms → RT.Perms}
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    {G F : 𝔻} {p : List Step} {c : CExpr P.R.signature} {o i v : ℕ} {l ρ : H}
    (hs : FrontSync (𝐊) 𝐌 𝐑 dJ (portLens (𝐖) (Cat.ports ws c₁)).sum G p F)
    (hd : PartsDen Cat ws (G.term (𝐊))) (hp : PosAtL (𝐨) ρ c (𝐅 G) o i v l) :
    ∃ i', PosAtL (𝐨) ρ c (𝐅 F) (compressedBase (𝐅 G) p o) i'
      (wireBaseV (𝐅 𝐌) 𝐑 v) (permLift (𝐨 𝐒₀) l) := by
  obtain ⟨i', hh⟩ := hs.posAtL code hact hone hσ hd hp
  rw [rotLift_inner T Cat ws oR oL hσ hW] at hh
  rw [hs.base]
  exact ⟨i',hh⟩

end SymPlGH.Paper.Section14Record
