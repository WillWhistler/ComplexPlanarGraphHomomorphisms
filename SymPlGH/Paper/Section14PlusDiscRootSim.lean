module

public import SymPlGH.Paper.Section14PlusDiscRootSimSeated
public import SymPlGH.Paper.Section14PlusDiscNodeStepJuxtSeat
public import SymPlGH.Paper.Section14PlusDiscLeafIdent
public import SymPlGH.Paper.Section14PlusDiscLeafCup
public import SymPlGH.Paper.Section14PlusDiscPlaceCupAllowed
public import SymPlGH.Paper.Section14PlusDiscPlaceCupPort

/-!
# The matching of the steps of `D⁺` in the disc of the root (Section 14.10, Lemma 14.47)

The matching of the steps of `D⁺` in the written-out disc of the root (`LetterStepSimOnS`), at the letter entries of the
maps of rotated forms, the rotations, the closings and the detached trees, from the seat of the root, seats passing to
the direct children, and the steps of the kinds of nodes (`Record.letterStepSimOnS_root`).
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
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}
  {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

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
local notation "𝐌" => Record.letterMapD' Cat K r leg cands 𝐞 extMap 𝐜𝐃
local notation "𝐈𝐧𝐯" => Record.NodeInv Cat K r leg cands 𝐞 extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr

variable {seat : ℕ → ℕ → Prop}

/-- The invariants of the earlier seated nodes standing in `D⁺`. -/
local notation "𝐏𝐫𝐞" i => ∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → seat a o' → 𝐈𝐧𝐯 a o'

/-- **The matching of the steps of `D⁺` in the written-out disc of the root** at the letter entries of the maps of
rotated forms, the rotations, the closings and the detached trees: from the seat of the root, seats passing to the
direct children, the disc `Δr` of the root, the steps of a scalar times a node, an application and a cup placed in a
front given here, and the steps of the other kinds of nodes. -/
theorem Record.letterStepSimOnS_root (hshape : ExprsTgtShape r.exprs)
    (hΔ : (Record.partsAt' Cat leg cands K r r.rootNode).disc = some Δr)
    {c₀ : CExpr P.R.signature}
    (hc : r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K r.rootNode =
      some c₀)
    (hseat : seat r.rootNode 0)
    (hseatC : ∀ i o E a p, WrapNodeAt Cat K r i o → r.exprs[i]? = some E → WrapChild E a p → seat i o →
      seat a (Record.childOff Cat K r i p o))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hassoc : ∀ (σ : ℕ → ℕ) (tT A B C : CExpr P.R.signature) (oT oD vbT vbD : ℕ) (lT lD : H),
      NodeSimS T code act 𝐈 𝐎 P.X (𝐖) passes 𝐌 U (Record.plusD Cat K r) 𝐜𝐃 yT yD σ tT (.tensor (.tensor A B) C)
          oT oD vbT vbD lT lD ↔
        NodeSimS T code act 𝐈 𝐎 P.X (𝐖) passes 𝐌 U (Record.plusD Cat K r) 𝐜𝐃 yT yD σ tT (.tensor A (.tensor B C))
          oT oD vbT vbD lT lD)
    (hfixed : ∀ i o t s g, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.fixed t s g) → (𝐏𝐫𝐞 i) → seat i o →
      𝐈𝐧𝐯 i o)
    (hfixedMap : ∀ i o t s g, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.fixedMap t s g) → (𝐏𝐫𝐞 i) →
      seat i o → 𝐈𝐧𝐯 i o)
    (hAS : Section14Composite.AtomShapes Cat r.program (Δr.term 𝐊))
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : (Record.letterEs' Cat K r leg cands 𝐞 r.rootNode 0).1.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, extMap b o rotOneTag [p, u, v] (o, p) = some (b + u, v))
    (hdetached : ∀ i o t w, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.detached t w) → (𝐏𝐫𝐞 i) → seat i o →
      𝐈𝐧𝐯 i o)
    (hrotMap : ∀ i o tR tL j k, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.rotMap tR tL j k) → (𝐏𝐫𝐞 i) →
      seat i o → 𝐈𝐧𝐯 i o)
    (hent : ∀ x a, U x → LeafEntry T 𝐈 𝐎 P.X (𝐖) 1 (Record.plusD Cat K r) 0 x a →
      ∃ a', LeafEntry T 𝐈 𝐎 P.X (𝐖) 1 (𝐜𝐃) 0 (𝐌 x) a' ∧ RT.letterSort a' = RT.letterSort a) :
    LetterStepSimOnS T code act 𝐈 𝐎 P.X (𝐖) passes 1 (Record.plusD Cat K r) (𝐜𝐃) yT yD (𝐌) U := by
  have hpp : ∀ i p a n : ℕ, r.exprs[i]? = some (.placeCup p a n) → p < r.program.length :=
    fun _ _ _ _ he => HD.below _ (List.mem_of_getElem? he)
  have hpw : ∀ i a n p : ℕ, r.exprs[i]? = some (.close a n p) → p < r.program.length :=
    fun _ _ _ _ he => HD.below _ (List.mem_of_getElem? he)
  have hlenPC : ∀ i p a n : ℕ, r.exprs[i]? = some (.placeCup p a n) →
      (portWordAt (𝐖) (Cat.flatAddr r.program p, false)).length =
        (cupBlocks Cat r.program p (Record.gapPlan Cat K r)).flatten.length := fun i p a n he => by
    rw [portWordAt_flatAddr_false Cat r.program (hpp i p a n he),
      cupBlocks_flatten Cat r.program HD.laws.dims.wl HD.back (hpp i p a n he)]
  exact Record.letterStepSimOnS_of_seatedKinds (seat := seat) hshape hΔ rfl (WrapNodeAt.root hc) hseat
    hfixed hfixedMap (Record.seatStep_cup (ext := 𝐞) hext hap hact hone hσ hvR hdR HD hnc hrot hS)
    (Record.seatStep_ident (ext := 𝐞) hext hap hact hone hσ hvR hdR HD hnc hrot hS)
    (Record.seatStep_juxt hseatC hact hone hσ hassoc hvR hdR HD hnc hrot hS)
    (Record.seatStep_mtensor hseatC hact hone hσ hassoc hvR hdR HD hnc hrot hS)
    (Record.seatStep_placeCup' hseatC hact hone hσ hvR hdR hAS HD hnc hrot hS hext hap hpp
      (Record.placeCup_allowed HD hnc hS) hlenPC
      (fun _ _ _ _ _ hw he => Record.nodeInvPort_placeCup he hw hext hap hact
        (by simp [portWordAt, Cat.word_emptyAddr r.program]) (Record.placeCup_portTyping HD hnc hrot hS hw he)))
    (Record.seatStep_rotate hseatC hact hone hσ hvR hdR HD hnc hrot hS hext hap hg)
    (Record.seatStep_close hseatC hact hone hσ hvR hdR HD hnc hrot hS hpw hext hap hg)
    (Record.seatStep_apply hseatC hact hone hσ hvR hdR HD hnc hrot hS) (Record.seatStep_scalar hseatC)
    hdetached (Record.seatStep_mcomp hseatC hact hone hσ hvR hdR HD hnc hrot hS hext hap) hrotMap hent

end SymPlGH.Paper.Section14Record
