module

public import SymPlGH.Paper.Section14PlusDiscEntPlaceCupDisc
public import SymPlGH.Paper.Section14PlusDiscFamilyEntPlacedCup
public import SymPlGH.Paper.Section14PlusDiscRootSimSeated

/-!
# The step of a cup placed in a front for the typed letters of the images (Section 14.10, Lemma 14.47)

At its disc, the expansion of a cup placed in a front is that of its node, which keeps its invariant at the same disc,
followed by the identities of the two parts (`Record.entSim_placeCupFront`) and the cup, whose letters are at the
nested cups of its blocks (`Record.entSim_placeCup_new`): `Record.entInvDisc_placeCup`. Its construction (C1) is its
disc followed by nothing, and its local tensor in its port is handled by `Record.entInvPort_placeCup`; together the step
of a cup placed in a front (`Record.entStep_placeCup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {act : H → RT.Perms → RT.Perms} {U : ℕ × ℕ → Prop} {Δr : Disc Letter (Section14Composite.Piece P)}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop} {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
/-- The letter entries of the maps of rotated forms, the rotations, the closings and the detached trees. -/
local notation "𝐞" => Record.rotExtLetterEs Cat K r leg cands (rotSidesEntries Cat r.program)
  (Record.rotateLetterEs Cat K r) (Record.closeLetterEs Cat K r) (Record.detachedLetterEs Cat K r leg cands)

variable (hσ : ∀ y : Letter, T.σ (P.X.letterOf (dualLetter y)) = (T.σ (P.X.letterOf y))⁻¹)
  (hdualL : ∀ (m : H) (y : Letter),
    T.lo (T.σ (P.X.letterOf y) * m) (P.X.letterOf (dualLetter y)) = RT.dual (T.lo m (P.X.letterOf y)))
  (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
include hσ hdualL hds

/-- **The step of a cup placed in a front at its disc**: the invariant of its node at the same disc, the identities of
the two parts read at the target of the disc, and the cup at the nested cups of its blocks. -/
theorem Record.entInvDisc_placeCup (code : RT.Perms ↪ Fin d) (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands) (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1.Pairwise (CoverApart extCov))
    {i o p a n : ℕ} (he : r.exprs[i]? = some (.placeCup p a n)) (hw : WrapNodeAt Cat K r i o)
    (ih : ∀ a', a' < i → ∀ o', WrapNodeAt Cat K r a' o' →
      Record.EntInv Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr a' o') :
    Record.EntInvDisc Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr i o := by
  intro iT vbT lT hT Pth F σ E' hlink iD vbD lD hD hl
  subst hl
  obtain ⟨ha, c, hc, hx⟩ := Record.xAt_placeCup hw he
  obtain ⟨-, hwa⟩ := Record.childAt Cat K r hw he WrapChild.placeCup
  have hoL : Record.childOff Cat K r i [Step.compL] o = o := by simp [Record.childOff, hx, compressedBase]
  obtain ⟨c', da, Ea, hc', hda, hlA⟩ :=
    Record.dLink_child_placeCup_exact he hlink (Record.placeCup_allowed HD hnc hS i p a n he)
  rw [hc] at hc'; cases hc'
  have hT' := hT
  rw [hx] at hT'
  have hA2 := (ih a ha _ hwa).1 _ _ _ (hoL ▸ hT'.compL) _ _ _ _ hlA _ _ _ hD rfl
  rw [hoL] at hA2
  obtain ⟨h1, h2⟩ := Record.entSim_placeCupFront hσ HD hnc hrot hS hext hap hvR hdR he hw hc hx hlink hD
  have h3 := Record.entSim_placeCup_new (U := U) hσ hdualL hds code hact hone HD hnc hrot hS hdR hext hap he hw hc hlink hD
  rw [hx]
  exact Record.entSim_comp hA2 (Record.entSim_tensor h1 (Record.entSim_tensor h3 h2))

/-- **The step of a cup placed in a front**, at its disc, its construction (C1) and its local tensor in its port. -/
theorem Record.entStep_placeCup (code : RT.Perms ↪ Fin d) (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands) (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : (Record.letterEs' Cat K r leg cands 𝐞 r.rootNode 0).1.Pairwise (CoverApart extCov)) :
    ∀ i o p a n, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.placeCup p a n) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → Record.EntInv Cat K r leg cands 𝐞 extMap T 𝐈 𝐎 P.X U Δr a o') →
      Record.EntInv Cat K r leg cands 𝐞 extMap T 𝐈 𝐎 P.X U Δr i o := by
  intro i o p a n hw he ih
  have hdisc := Record.entInvDisc_placeCup hσ hdualL hds code hact hone HD hnc hrot hS hvR hdR hext hap he hw ih
  exact ⟨hdisc, Record.entInvBody_of_disc (Record.hconv_of_body (Record.partsAt'_placeCup_body he)
      (Record.letterEs'_placeCup_body he)) hdisc,
    Record.entInvPort_placeCup hσ hdualL hds HD hnc hrot hS hext hap he hw⟩

end SymPlGH.Paper.Section14Record
