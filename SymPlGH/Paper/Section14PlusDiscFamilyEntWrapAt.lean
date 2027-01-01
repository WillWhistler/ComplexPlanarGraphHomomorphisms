module

public import SymPlGH.Paper.Section14PlusDiscFamilySyncLift
public import SymPlGH.Paper.Section14PlusDiscFamilySyncWrap

/-! # A selected wrap at its original leaf and lift after later insertions -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {Cat : PlusCatalogue P} {ws : WordProgram}
  {oR oL : Option (RotSide P)} {ss : List (Option (RotSide P) × Option (RotSide P))}
  {c₁ : List Item} {dJ G : Disc Letter (Section14Composite.Piece P)}
  {d : ℕ} (code : RT.Perms ↪ Fin d) {act : H → RT.Perms → RT.Perms}
  (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
  (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
  (hW : Cat.WordsListed ws)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐨" => outPC T P.X (𝐖)
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term (𝐊) δ)
local notation "𝐏" pre:arg => wordPerm T.σ ((Cat.pws ws pre).map P.X.letterOf)
local notation "𝐔" => rotPorts Cat ws c₁
local notation "𝐌" => rotMidDisc Cat ws oR oL ss 𝐔 dJ
local notation "𝐍" => (portLens (𝐖) (Cat.ports ws c₁)).sum

variable {π : Type} {isDisc : π → Bool}
  {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}
  {E₀ E : List (List Step × List Letter × (List Step × ℕ × π))} {σ : ℕ → ℕ}
  {pre suf : List (ℕ × Bool)} {q : ℕ × Bool}
  {c : CExpr P.R.signature} {ρ l : H} {o i v : ℕ}
  (hs : (𝐔) = pre ++ q :: suf) (hv : (𝐌).Valid (𝐊))
  (hd : PartsDen Cat ws (G.term (𝐊)))
  (hD : DiscAfterE (𝐊) isDisc splitAt cutAt (2 * 𝐍) (𝐌) E₀ G E σ)
  (hp : PosAtL (𝐨) ρ c (𝐅 G) o i v l)

include code hact hone hσ hW hs hv hd hD hp

local notation "𝐄" => rotEdgeInside Cat ws oR oL ss pre suf dJ
local notation "𝐁" => rotEdgeBase Cat ws oR oL ss 𝐔 dJ pre o
local notation "𝐀" b:arg => rotWrap Cat ws oR oL q b
local notation "𝐕" => wireBaseV (𝐅 (𝐌)) (rotEdgePath oR oL ss pre) v

theorem rotEnt_wrapAt_full :
    ∃ b i' τ, PosAtL (𝐨) ρ c (𝐅 (𝐀 b)) (𝐁) i' (𝐕) (permLift ((𝐏 pre)⁻¹) l) ∧
      DiscInsAt (𝐊) (𝐄) b τ ∧ PartsDen Cat ws ((𝐀 b).term (𝐊)) ∧ (𝐨) (𝐅 b) = (𝐨) (𝐅 (𝐄)) := by
  have hw : (Cat.pws ws (𝐔)).length = (𝐍) := by
    rw [rot_pws_rotPorts, pws_dualPorts, portLens_sum]
    simp [WordNode.dualWord, PlusCatalogue.portsWord, PlusCatalogue.pws]
  have hpre : (Cat.pws ws pre).length ≤ 2 * (𝐍) := by
    rw [hs] at hw
    simp only [PlusCatalogue.pws, List.flatMap_append, List.length_append] at hw ⊢
    omega
  obtain ⟨p,b,τ,hsync,hb,-,-⟩ :=
    hD.wrapAt hv (frontEdge_layout Cat ws oR oL ss dJ hs) hpre
  replace hsync : FrontSync (𝐊) (𝐌) (rotEdgePath oR oL ss pre) (𝐀 (𝐄))
      (Cat.pws ws pre).length G p (𝐀 b) := hsync
  obtain ⟨i',hi⟩ := hsync.posAtL code hact hone hσ hd hp
  rw [rotLift_edge T Cat ws oR oL hσ hW ss dJ hs l] at hi
  have hdb := hsync.seg.fam.partsDen hd
  have hf : FamDiscAt (𝐀 b) [.compR,.compR,.tens_r,.tens_l] b := .wrap .self
  have hb' := BendsListed.of_targets Cat (t := b.term (𝐊))
    (fun x hx => ((hf.partsDen hdb).1 x hx).2.2)
  exact ⟨b,i',τ,hi,hb,hdb,(hb.forget.agree (code := code) hact hone hσ hb').output.symm⟩

theorem rotEnt_wrapAt :
    ∃ b i' v', PosAtL (𝐨) ρ c (𝐅 (𝐀 b)) (𝐁) i' v' (permLift ((𝐏 pre)⁻¹) l) ∧
      ∃ τ, DiscInsAt (𝐊) (𝐄) b τ := by
  obtain ⟨b,i',τ,hi,hb,-,-⟩ := rotEnt_wrapAt_full code hact hone hσ hW hs hv hd hD hp
  exact ⟨b,i',_,hi,τ,hb⟩


end SymPlGH.Paper.Section14Record
