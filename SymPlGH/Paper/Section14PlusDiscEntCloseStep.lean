module

public import SymPlGH.Paper.Section14PlusDiscEntClose
public import SymPlGH.Paper.Section14PlusDiscRootSimSeated

/-!
# The step of the typed letters at a closing (Section 14.10, Lemma 14.47)

A closing `.close a n p` has as parts the pairing of the disc of its node alone, or none; the invariant of its typed
letters at its disc is that of its node (`Record.entInvDisc_closeDisc`), and at its construction (C1) it is that of its
disc (`Record.entInv_of_discParts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {U : ℕ × ℕ → Prop}
  {d : ℕ} {act : H → RT.Perms → RT.Perms}
  {Δr : Disc Letter (Section14Composite.Piece P)}
  {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
/-- The letter entries of the maps of rotated forms, the rotations, the closings and the detached trees. -/
local notation "𝐞" => Record.rotExtLetterEs Cat K r leg cands (rotSidesEntries Cat r.program)
  (Record.rotateLetterEs Cat K r) (Record.closeLetterEs Cat K r) (Record.detachedLetterEs Cat K r leg cands)
local notation "𝐄𝐈" => Record.EntInv Cat K r leg cands 𝐞 extMap T 𝐈 𝐎 P.X U Δr

/-- **The step of the typed letters at a closing** `.close a n p`, in the form of the steps of the kinds of nodes
(`Record.entStep_of_kinds`). -/
theorem Record.entStep_close (code : RT.Perms ↪ Fin d)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : (Record.letterEs' Cat K r leg cands 𝐞 r.rootNode 0).1.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, extMap b o rotOneTag [p, u, v] (o, p) = some (b + u, v)) :
    ∀ i o a n p, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.close a n p) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐄𝐈 a o') → 𝐄𝐈 i o := by
  intro i o a n p hw he ih
  obtain ⟨ha, cd, hcd, hx⟩ := Record.xAt_close_cd hw he
  have hi : i < r.exprs.length := (List.getElem?_eq_some_iff.mp he).1
  have hoL : Record.childOff Cat K r i [Step.compL] o = o := by
    simp [Record.childOff, hx, compressedBase]
  have hIa := ih a ha _ (Record.childAt Cat K r hw he WrapChild.close).2
  rw [hoL] at hIa
  have hdisc := Record.entInvDisc_closeDisc (ext := 𝐞) code he hcd hx
    (fun o sub => Record.rotExtLetterEs_close Cat K r leg cands _ _ he o sub)
    (fun Δ hΔ => ((Record.partsAt'_letters HD hnc hrot hS hi).1 Δ hΔ).1) hvR hdR hext hap hg hact hone hσ HD.pieces hIa.1
  have hP := Record.partsAt'_close Cat K r leg cands he
  rw [hcd] at hP
  rcases hda : (Record.envParts' Cat leg cands K r i a).disc with _ | da
  · rw [hda] at hP
    exact Record.entInv_of_none hP
  · rw [hda] at hP
    exact Record.entInv_of_discParts hP (Record.hconv_of_parts (Or.inr ⟨_, hP⟩)) hdisc

end SymPlGH.Paper.Section14Record
