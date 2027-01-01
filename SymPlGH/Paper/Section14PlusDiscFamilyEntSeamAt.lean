module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntMarks
public import SymPlGH.Paper.Section14PlusDiscFamilyHeadSeam
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapTopInner

/-! # An intermediate seam at its original leaf and lift after later insertions -/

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
  {c : CExpr P.R.signature} {ρ l : H} {o i v : ℕ}

private theorem entSeamAfter {s : Option (RotSide P) × Option (RotSide P)}
    {a : Disc Letter (Section14Composite.Piece P)} {u : ℕ}
    (h : DiscAfterE (𝐊) isDisc splitAt cutAt u (seamDisc Cat oR oL s a) E₀ G E σ) :
    ∃ b, G = seamDisc Cat oR oL s b := by
  obtain ⟨sR,sL⟩ := s
  cases sR <;> cases sL <;>
    simp only [seamDisc, adjL, inclL, seamAdjR, seamInclR] at h ⊢
  · exact ⟨G,rfl⟩
  · obtain ⟨_,_,rfl,h₁,-⟩ := DiscAfterE.seam (Ea := []) (by simp) h
    obtain ⟨_,_,rfl,-,-⟩ := DiscAfterE.seam (Ea := []) (by simp) h₁
    exact ⟨_,rfl⟩
  · obtain ⟨_,_,rfl,h₁,-⟩ := DiscAfterE.seam (Ea := []) (by simp) h
    obtain ⟨_,_,rfl,-,-⟩ := DiscAfterE.seam (Ea := []) (by simp) h₁
    exact ⟨_,rfl⟩
  · obtain ⟨_,_,rfl,h₁,-⟩ := DiscAfterE.seam (Ea := []) (by simp) h
    obtain ⟨_,_,rfl,h₂,-⟩ := DiscAfterE.seam (Ea := []) (by simp) h₁
    obtain ⟨_,_,rfl,h₃,-⟩ := DiscAfterE.seam (Ea := []) (by simp) h₂
    obtain ⟨_,_,rfl,-,-⟩ := DiscAfterE.seam (Ea := []) (by simp) h₃
    exact ⟨_,rfl⟩

local notation "𝐐" => [Step.compR, Step.compR, Step.tens_r, Step.tens_l]

include hσ hW in
private theorem entSeamLift {pre suf : List (ℕ × Bool)} {q : ℕ × Bool}
    (hs : (𝐔) = pre ++ q :: suf) (l : H) :
    wireLift (𝐨) (𝐅 (𝐌)) (rotEdgePath oR oL ss pre ++ (𝐐)) l =
      permLift ((𝐏 (pre ++ [q]))⁻¹) l := by
  have hp := rotEdge_sub Cat ws oR oL ss hW dJ hs
  have ht := rotLift_wrap T Cat ws oR oL hσ hW q (rotEdgeInside Cat ws oR oL ss pre suf dJ) []
    (permLift ((𝐏 pre)⁻¹) l)
  simp only [List.append_nil] at ht
  rw [wireLift_append _ _ hp, rotLift_edge T Cat ws oR oL hσ hW ss dJ hs, ht]
  have he : Cat.pws ws (pre ++ [q]) = Cat.pws ws pre ++ Cat.pws ws [q] := by
    simp [PlusCatalogue.pws]
  rw [he, List.map_append, wordPerm_append]
  simp [wireLift, permLift, mul_assoc]

private theorem entSeamSplit {α : Type} {D : List α} {m : ℕ} (hm : 0 < m) (hm' : m < D.length) :
    ∃ pre q r suf, D = pre ++ q :: r :: suf ∧ pre.length = m - 1 ∧ D.take m = pre ++ [q] := by
  cases m with
  | zero => omega
  | succ m =>
    have ht : m < D.length := by omega
    have hs : D = D.take m ++ D[m] :: D[m+1] :: D.drop (m+2) := by
      rw [← List.drop_eq_getElem_cons hm', ← List.drop_eq_getElem_cons ht, List.take_append_drop]
    refine ⟨_,_,_,_,hs,by simp [Nat.min_eq_left ht.le],?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem ht]; rfl

include code hact hone hσ hW

theorem rotEnt_seamAt {m : ℕ} (hm : 0 < m) (hm' : m < (𝐔).length)
    (hv : (𝐌).Valid (𝐊)) (hd : PartsDen Cat ws (G.term (𝐊)))
    (hD : DiscAfterE (𝐊) isDisc splitAt cutAt (2 * 𝐍) (𝐌) E₀ G E σ)
    (hp : PosAtL (𝐨) ρ c (𝐅 G) o i v l) :
    ∃ b i' v', PosAtL (𝐨) ρ c (𝐅 (seamDisc Cat oR oL (ss.getD (m-1) (none,none)) b))
      (compressedBase (𝐅 (𝐌)) ((inclPre oR ++ inclPre oL ++ seamWrapSteps ss (m-1)) ++ (𝐐)) o)
      i' v' (permLift ((𝐏 ((𝐔).take m))⁻¹) l) := by
  obtain ⟨pre,q,r,suf,hs,hlen,ht⟩ := entSeamSplit hm hm'
  have hw : (Cat.pws ws (𝐔)).length = (𝐍) := by
    rw [rot_pws_rotPorts, pws_dualPorts, portLens_sum]
    simp [WordNode.dualWord, PlusCatalogue.portsWord, PlusCatalogue.pws]
  have hpre : (Cat.pws ws pre).length + (Cat.pws ws [q]).length ≤ 2 * (𝐍) := by
    rw [hs] at hw
    simp only [PlusCatalogue.pws, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append] at hw ⊢
    omega
  have h0 := (frontEdge_layout Cat ws oR oL ss dJ hs).trans (frontMid_wrap Cat ws oR oL q _)
  obtain ⟨p,B,Eb,τ,hsync,hB,-,-⟩ := DiscAfterE.project_sync (Ea0 := []) hv h0 (by simp) hpre hD
  have he : (ss.drop pre.length).headD (none,none) = ss.getD (m-1) (none,none) := by
    simp [List.headD_eq_head?_getD, List.getD_eq_getElem?_getD, hlen]
  simp only [rotEdgeInside, rotEdgeTail, he] at hB
  obtain ⟨b,rfl⟩ := entSeamAfter hB
  obtain ⟨i',hi⟩ := hsync.posAtL code hact hone hσ hd hp
  rw [entSeamLift hσ hW hs l] at hi
  rw [ht]
  simp only [rotEdgePath, hlen] at hi
  exact ⟨b,i',_,hi⟩


end SymPlGH.Paper.Section14Record
