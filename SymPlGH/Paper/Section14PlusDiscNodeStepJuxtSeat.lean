module

public import SymPlGH.Paper.Section14PlusDiscNodeStepJuxtBodyAt
public import SymPlGH.Paper.Section14PlusDiscRootSimSeated

/-!
# The steps of a juxtaposition and of a tensor product of maps along the seats (Section 14.10, Lemma 14.47)

At the letter entries of the maps of rotated forms, the rotations, the closings and the detached trees, the invariant of
a juxtaposition or of a tensor product of maps follows from the invariants of the earlier seated nodes
(`Record.seatStep_juxt`, `Record.seatStep_mtensor`): the invariants of its two nodes (`Record.childInv_seated`) give
its disc, its construction (C1) and its local tensor in its port.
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
  {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}
  {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐞" => Record.rotExtLetterEs Cat K r leg cands (rotSidesEntries Cat r.program)
  (Record.rotateLetterEs Cat K r) (Record.closeLetterEs Cat K r) (Record.detachedLetterEs Cat K r leg cands)
local notation "𝐌" => Record.letterMapD' Cat K r leg cands 𝐞 extMap 𝐜𝐃
local notation "𝐈𝐧𝐯" => Record.NodeInv Cat K r leg cands 𝐞 extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr
local notation "𝐒" => NodeSimS T code act 𝐈 𝐎 P.X (𝐖) passes 𝐌 U (Record.plusD Cat K r) 𝐜𝐃 yT yD

variable {seat : ℕ → ℕ → Prop}

local notation "𝐏𝐫𝐞" i => ∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → seat a o' → 𝐈𝐧𝐯 a o'

/-- **The step of a juxtaposition** along the seats. -/
theorem Record.seatStep_juxt
    (hseatC : ∀ i o E a p, WrapNodeAt Cat K r i o → r.exprs[i]? = some E → WrapChild E a p → seat i o →
      seat a (Record.childOff Cat K r i p o))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hassoc : ∀ (σ : ℕ → ℕ) (tT A B C : CExpr P.R.signature) (oT oD vbT vbD : ℕ) (lT lD : H),
      𝐒 σ tT (.tensor (.tensor A B) C) oT oD vbT vbD lT lD ↔ 𝐒 σ tT (.tensor A (.tensor B C)) oT oD vbT vbD lT lD)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands) :
    ∀ i o a b, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.juxt a b) → (𝐏𝐫𝐞 i) → seat i o → 𝐈𝐧𝐯 i o := by
  intro i o a b hw he ih hs
  have hIa := Record.childInv_seated hseatC hw he WrapChild.juxtL ih hs
  have hIb := Record.childInv_seated hseatC hw he WrapChild.juxtR ih hs
  exact ⟨Record.nodeInvDisc_juxt_at he hw hact hone hσ hvR hdR HD hnc hrot hS hIa.1 hIb.1,
    Record.nodeInvBody_juxt_at he hw hact hassoc hvR hdR HD hnc hrot hS
      (Record.letterEs'_body_c1 Cat K r leg cands) hIa.2.1 hIb.2.1,
    Record.nodeInvPort_juxt he⟩

/-- **The step of a tensor product of maps** along the seats. -/
theorem Record.seatStep_mtensor
    (hseatC : ∀ i o E a p, WrapNodeAt Cat K r i o → r.exprs[i]? = some E → WrapChild E a p → seat i o →
      seat a (Record.childOff Cat K r i p o))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hassoc : ∀ (σ : ℕ → ℕ) (tT A B C : CExpr P.R.signature) (oT oD vbT vbD : ℕ) (lT lD : H),
      𝐒 σ tT (.tensor (.tensor A B) C) oT oD vbT vbD lT lD ↔ 𝐒 σ tT (.tensor A (.tensor B C)) oT oD vbT vbD lT lD)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands) :
    ∀ i o a b, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.mtensor a b) → (𝐏𝐫𝐞 i) → seat i o → 𝐈𝐧𝐯 i o := by
  intro i o a b hw he ih hs
  have hIa := Record.childInv_seated hseatC hw he WrapChild.mtensorL ih hs
  have hIb := Record.childInv_seated hseatC hw he WrapChild.mtensorR ih hs
  exact ⟨Record.nodeInvDisc_mtensor_at he hw hact hone hσ hvR hdR HD hnc hrot hS hIa.1 hIb.1,
    Record.nodeInvBody_mtensor_at he hw hact hassoc hvR hdR HD hnc hrot hS
      (Record.letterEs'_body_c1 Cat K r leg cands) hIa.2.1 hIb.2.1,
    Record.nodeInvPort_mtensor_at hw he HD hnc hrot hS hIa.2.2 hIb.2.2⟩

end SymPlGH.Paper.Section14Record
