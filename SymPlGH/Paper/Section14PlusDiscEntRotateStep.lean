module

public import SymPlGH.Paper.Section14PlusDiscEntRotate
public import SymPlGH.Paper.Section14PlusDiscRootSimSeated

/-!
# The step of the typed letters at a rotation (Section 14.10, Lemma 14.47)

The output of the node of a rotation is that of the two parts of its target, and that of its disc the same
(`Record.rotate_child`, `Record.nodeLetters_disc`), so the invariant of the typed letters of the node gives that of the
rotation at its disc (`Record.entInvDisc_rotateVal`); its parts being the pairing of the wraps alone, or none, this is
the step of a rotation (`Record.entStep_rotate`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {act : H → RT.Perms → RT.Perms} {U : ℕ × ℕ → Prop}
  {Δr : Disc Letter (Section14Composite.Piece P)} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ} {c₁ c₂ : List Item}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐱" => Record.xAt Cat K r
local notation "𝐩𝐬" => Cat.ports r.program c₁
local notation "𝐫𝐬" => Cat.ports r.program c₂
local notation "𝐔" => Cat.cupPorts r.program (dualPorts 𝐩𝐬)
local notation "𝐐" => Cat.idPorts r.program (dualPorts 𝐩𝐬)
local notation "𝐏" => Cat.idPorts r.program 𝐩𝐬
local notation "𝐙" => CExpr.tensor (Cat.capPorts r.program 𝐩𝐬) (Cat.idPorts r.program (𝐫𝐬 ++ 𝐩𝐬))

/-- **The typed letters of the images at a rotation from the values of the nodes**: as
`Record.entInvDisc_rotateDisc`, the output of the node and of its disc coming from the values of the nodes. -/
theorem Record.entInvDisc_rotateVal (code : RT.Perms ↪ Fin d) {i o a k : ℕ}
    (he : r.exprs[i]? = some (.rotate a k))
    (hc : (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = some (c₁, c₂))
    (hx : 𝐱 i = .comp 𝐔 (.comp (.tensor 𝐐 (.tensor (𝐱 a) 𝐏)) 𝐙))
    (hE : ∀ o sub, ext i o sub = Record.rotateLetterEs Cat K r i o sub)
    (hv : ∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ → Δ.Valid 𝐊)
    (hvr : Δr.Valid 𝐊) (hdr : PartsDen Cat r.program (Δr.term 𝐊))
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, extMap b o rotOneTag [p, u, v] (o, p) = some (b + u, v))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hdualL : ∀ (m : H) (y : Letter),
      T.lo (T.σ (P.X.letterOf y) * m) (P.X.letterOf (dualLetter y)) = RT.dual (T.lo m (P.X.letterOf y)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hIa : Record.EntInvDisc Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr a (o + leafCount 𝐔 + leafCount 𝐐)) :
    Record.EntInvDisc Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr i o := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨ha, la, hla, -, hch⟩ := Record.rotate_child HD hnc hrot hS hi he
  have hcA : ∃ cA, r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K a =
      some cA := by
    rcases hca : r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K a with
      _ | cA
    · have hn : r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K i =
          none := by
        rw [plusAt_eq _ _ _ _ _ hi, he']; simp [PlusCatalogue.nodePlus, ha, hca]
      have hx' := hx
      simp [Record.xAt, hn] at hx'
    · exact ⟨cA, rfl⟩
  obtain ⟨cA, hcA⟩ := hcA
  obtain ⟨-, hout, -⟩ := hch cA hcA
  have hs : splitItems r.program k la.2 = some (c₁, c₂) := by
    rw [hla] at hc; simpa using hc
  have hj : 𝐎 (𝐱 a) = wordPerm T.σ (List.map P.X.letterOf (Cat.pws r.program 𝐩𝐬 ++ Cat.pws r.program 𝐫𝐬)) := by
    simp only [outPC]; rw [hout _ hs]; rfl
  have hdaT : ∀ da, (Record.partsAt' Cat leg cands K r a).disc = some da → 𝐎 (𝐅 da) = 𝐎 (𝐱 a) := by
    intro da hda
    obtain ⟨-, lo, -⟩ := Record.nodeLetters_disc HD hnc hrot hS (by omega) hcA hda
    simp only [outPC, lo]
  exact Record.entInvDisc_rotateDisc code he hc hx hE hv hvr hdr hext hap hg hact hone hσ hdualL hds
    HD.pieces hj hdaT hIa

/-- The letter entries of the maps of rotated forms, the rotations, the closings and the detached trees. -/
local notation "𝐞" => Record.rotExtLetterEs Cat K r leg cands (rotSidesEntries Cat r.program)
  (Record.rotateLetterEs Cat K r) (Record.closeLetterEs Cat K r) (Record.detachedLetterEs Cat K r leg cands)
local notation "𝐄𝐈" => Record.EntInv Cat K r leg cands 𝐞 extMap T 𝐈 𝐎 P.X U Δr

/-- **The step of the typed letters at a rotation** `.rotate a k`, in the form of the steps of the kinds of nodes
(`Record.entStep_of_kinds`). -/
theorem Record.entStep_rotate (code : RT.Perms ↪ Fin d)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hdualL : ∀ (m : H) (y : Letter),
      T.lo (T.σ (P.X.letterOf y) * m) (P.X.letterOf (dualLetter y)) = RT.dual (T.lo m (P.X.letterOf y)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : (Record.letterEs' Cat K r leg cands 𝐞 r.rootNode 0).1.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, extMap b o rotOneTag [p, u, v] (o, p) = some (b + u, v)) :
    ∀ i o a k, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.rotate a k) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐄𝐈 a o') → 𝐄𝐈 i o := by
  intro i o a k hw he ih
  obtain ⟨ha, c₁, c₂, hc, hx⟩ := Record.xAt_rotate_c hw he
  have hi : i < r.exprs.length := (List.getElem?_eq_some_iff.mp he).1
  have hoff : Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o =
      o + leafCount (Cat.cupPorts r.program (dualPorts (Cat.ports r.program c₁))) +
        leafCount (Cat.idPorts r.program (dualPorts (Cat.ports r.program c₁))) := by
    simp [Record.childOff, hx, compressedBase]
  have hIa := ih a ha _ (Record.childAt Cat K r hw he WrapChild.rotate).2
  rw [hoff] at hIa
  have hdisc := Record.entInvDisc_rotateVal (ext := 𝐞) code he hc hx
    (fun o sub => Record.rotExtLetterEs_rotate Cat K r leg cands _ _ he o sub)
    (fun Δ hΔ => ((Record.partsAt'_letters HD hnc hrot hS hi).1 Δ hΔ).1) hvR hdR hext hap hg hact hone hσ hdualL hds
    HD hnc hrot hS hIa.1
  have hP := Record.partsAt'_rotate Cat K r leg cands he
  rw [hc] at hP
  rcases hda : (Record.envParts' Cat leg cands K r i a).disc with _ | da
  · rw [hda] at hP
    exact Record.entInv_of_none hP
  · rw [hda] at hP
    exact Record.entInv_of_discParts hP (Record.hconv_of_parts (Or.inr ⟨_, hP⟩)) hdisc

end SymPlGH.Paper.Section14Record
