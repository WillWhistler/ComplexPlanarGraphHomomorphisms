module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetDisc
public import SymPlGH.Paper.Section14PlusDiscRotatePlaced
public import SymPlGH.Paper.Section14PlusKeyCover
public import SymPlGH.Paper.Section14PlusDiscRootSimSeated

/-! # Typed letters at the detached node of the actual disc induction -/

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
local notation "𝐋" => Record.discLeg Cat K r
local notation "𝐈" => inPC T P.X 𝐖
local notation "𝐎" => outPC T P.X 𝐖
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
local notation "𝐞" => Record.rotExtLetterEs Cat K r 𝐋 cands (rotSidesEntries Cat r.program)
  (Record.rotateLetterEs Cat K r) (Record.closeLetterEs Cat K r) (Record.detachedLetterEs Cat K r 𝐋 cands)
local notation "𝐄𝐈" => Record.EntInv Cat K r 𝐋 cands 𝐞 extMap T 𝐈 𝐎 P.X U Δr


theorem Record.entDet_ext {i t w} (he : r.exprs[i]? = some (.detached t w)) :
    ∀ o sub, 𝐞 i o sub = Record.detachedLetterEs Cat K r 𝐋 cands i o sub := by
  intro o sub
  simp only [Record.rotExtLetterEs, he]

theorem Record.entDet_leg {i t w} (he : r.exprs[i]? = some (.detached t w)) :
    ∀ j o a, rleg i j o a = 𝐋 i j o a :=
  discLeg_eq_runLeg Cat K r i (fun _ _ _ _ => by simp [List.getD, he])

theorem Record.entStep_detached (code : RT.Perms ↪ Fin d)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hdualL : ∀ (m : H) (y : Letter),
      T.lo (T.σ (P.X.letterOf y) * m) (P.X.letterOf (dualLetter y)) = RT.dual (T.lo m (P.X.letterOf y)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hσc : ∀ s b, T.σ (P.X.letterOf (Cat.colourLetter s b)) = 1)
    (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ 𝐋 r)
    (hW : Cat.WordsListed r.program)
    (hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    (hUl : ∀ x, U x → LeafLet 𝐖 (Record.plusD Cat K r) 0 x)
    (hext : ∀ base oT tag args x y, extMap base oT tag args x = some y → extCov oT tag args x)
    (hap : (Record.letterEs' Cat K r 𝐋 cands 𝐞 r.rootNode 0).1.Pairwise (CoverApart extCov))
    (hmap1 : ∀ base o args x, extMap base o rotOneTag args x = extMapOne base o rotOneTag args x) :
    ∀ i o t w, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.detached t w) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐄𝐈 a o') → 𝐄𝐈 i o := by
  intro i o t w hw he _
  have hNB := detEntBelow HD.below he
  have hleg := Record.entDet_leg (Cat := Cat) (K := K) he
  have hE := Record.entDet_ext (Cat := Cat) (K := K) (cands := cands) he
  have hinv := Record.entInvDisc_detached_of code hw he hact hone hσ hσc hdR hleg hE hext hap hmap1 hUl
    hU HD.back hNB (Record.xAt_letTyped HD hw rfl)
    (fun s j oT G => Record.detSubEnt_all code hact hone hσ hdualL hds hσc rfl rfl rfl hW hU hUl hleg
      hext hap hmap1 hdR HD.back t hNB j oT G)
  rcases hΔ : (Record.partsAt' Cat 𝐋 cands K r i).disc with _ | Δ
  · exact Record.entInv_of_none (by
      rw [Record.partsAt'_detached Cat K r 𝐋 cands he] at hΔ ⊢
      split at hΔ
      · split at hΔ
        · cases hΔ
        · rfl
      · rfl)
  have hP : Record.partsAt' Cat 𝐋 cands K r i = discParts Δ := by
    rw [Record.partsAt'_detached Cat K r 𝐋 cands he] at hΔ ⊢
    split at hΔ
    · split at hΔ
      · simp only [discParts, Option.some.injEq] at hΔ; rw [hΔ]
      · cases hΔ
    · cases hΔ
  exact Record.entInv_of_discParts hP (Record.hconv_discParts hP (Record.letterEs'_detached_body he hE)) hinv

end SymPlGH.Paper.Section14Record
