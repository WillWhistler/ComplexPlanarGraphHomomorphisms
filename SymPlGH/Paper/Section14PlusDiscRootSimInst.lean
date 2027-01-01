module

public import SymPlGH.Paper.Section14PlusDiscRootSim
public import SymPlGH.Paper.Section14PlusDiscReaderSeatK
public import SymPlGH.Paper.Section14PlusDiscKeySeatVal
public import SymPlGH.Paper.Section14PlusDiscFamilyVarBranch
public import SymPlGH.Paper.Section14PlusDiscLeafFixed
public import SymPlGH.Paper.Section14PlusDiscReaderRotMap

/-!
# The matching of the steps of `D⁺` in the disc of the root along the seats of the keys (Section 14.10, Lemma 14.47)

At the legs of the discs of the nodes (`Record.discLeg`), the passes of `D⁺` and the seats `Record.SeatK` (a seat of
the disc, or no variables, and the keys of the expansion), the seats pass to the direct children
(`Record.seatK_child`), the root is seated (`Record.seatK_root`), and the step of a map of a rotated form is
`Record.seatStep_rotMap`. This gives the matching of the steps of `D⁺` in the written-out disc of the root from the
steps of the remaining kinds (`Record.letterStepSimOnS_seatK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record} {cands : Bool → List Letter}
  {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}
  {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐥" => Record.discLeg Cat K r
local notation "𝐞" => Record.extC Cat K cands r
local notation "𝐌" => Record.letterMapD' Cat K r 𝐥 cands 𝐞 extMap 𝐜𝐃
local notation "𝐊𝐒" => rotDiscKeysS Cat r.program 𝐥 K (r.exprLegs K) seamCtrA seamCtrI
local notation "𝐤𝐃" => Record.discKeys' Cat K cands r 𝐊𝐒 r.rootNode
local notation "𝐒𝐊" => Record.SeatK Cat K r cands 𝐞 Δr 𝐤𝐃 𝐊𝐒
local notation "𝐈𝐧𝐯" => Record.NodeInv Cat K r 𝐥 cands 𝐞 extMap T code act 𝐈 𝐎 P.X (plusPasses 𝐖) U yT yD Δr
/-- The invariants of the earlier nodes standing in `D⁺` at their seats. -/
local notation "𝐏𝐫𝐞" i => ∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐒𝐊 a o' → 𝐈𝐧𝐯 a o'

/-- **The seats pass to the direct children**, from their passage at each kind of node with children. -/
theorem Record.seatK_child (hK : SeatKStepsRun Cat K r cands 𝐞 Δr 𝐤𝐃 𝐊𝐒)
    (hrm : ∀ i o tR tL a k, r.exprs[i]? = some (.rotMap tR tL a k) →
      (∃ c, r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K i = some c) →
      𝐒𝐊 i o → 𝐒𝐊 a (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)) :
    ∀ i o E a p, WrapNodeAt Cat K r i o → r.exprs[i]? = some E → WrapChild E a p → 𝐒𝐊 i o →
      𝐒𝐊 a (Record.childOff Cat K r i p o) := by
  intro i o E a p hw he hch hs
  obtain ⟨c, hc, -⟩ := hw
  cases hch with
  | juxtL => exact (hK.juxt i o _ _ he ⟨c, hc⟩ hs).1
  | juxtR => exact (hK.juxt i o _ _ he ⟨c, hc⟩ hs).2
  | mtensorL => exact (hK.mtensor i o _ _ he ⟨c, hc⟩ hs).1
  | mtensorR => exact (hK.mtensor i o _ _ he ⟨c, hc⟩ hs).2
  | mcompL => exact (hK.mcomp i o _ _ he ⟨c, hc⟩ hs).1
  | mcompR => exact (hK.mcomp i o _ _ he ⟨c, hc⟩ hs).2
  | applyL => exact (hK.apply i o _ _ he ⟨c, hc⟩ hs).1
  | applyR => exact (hK.apply i o _ _ he ⟨c, hc⟩ hs).2
  | placeCup => exact hK.placeCup i o _ _ _ he ⟨c, hc⟩ hs
  | rotate => exact hK.rotate i o _ _ he ⟨c, hc⟩ hs
  | close => exact hK.close i o _ _ _ he ⟨c, hc⟩ hs
  | scalar => exact hK.scalar i o _ _ he ⟨c, hc⟩ hs
  | bend => exact hK.bend i o _ _ he ⟨c, hc⟩ hs
  | rotMap => exact hrm i o _ _ _ _ he ⟨c, hc⟩ hs

/-- **The matching of the steps of `D⁺` in the written-out disc of the root at the seats of the keys**: at the legs of
the discs of the nodes and the passes of `D⁺`, the seats `Record.SeatK` pass to the direct children
(`Record.seatK_child`, with the seat of the map of a rotated form `hrm`), the root is seated, the step of a map of a
rotated form is `Record.seatStep_rotMap`, and the other steps are those of `Record.letterStepSimOnS_root`. -/
theorem Record.letterStepSimOnS_seatK (hshape : ExprsTgtShape r.exprs)
    (hΔ : (Record.partsAt' Cat 𝐥 cands K r r.rootNode).disc = some Δr)
    {c₀ : CExpr P.R.signature}
    (hc : r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K r.rootNode =
      some c₀)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hAS : Section14Composite.AtomShapes Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ 𝐥 r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hassoc : ∀ (σ : ℕ → ℕ) (tT A B C : CExpr P.R.signature) (oT oD vbT vbD : ℕ) (lT lD : H),
      NodeSimS T code act 𝐈 𝐎 P.X (𝐖) (plusPasses 𝐖) 𝐌 U (Record.plusD Cat K r) 𝐜𝐃 yT yD σ tT
          (.tensor (.tensor A B) C) oT oD vbT vbD lT lD ↔
        NodeSimS T code act 𝐈 𝐎 P.X (𝐖) (plusPasses 𝐖) 𝐌 U (Record.plusD Cat K r) 𝐜𝐃 yT yD σ tT
          (.tensor A (.tensor B C)) oT oD vbT vbD lT lD)
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : (Record.letterEs' Cat K r 𝐥 cands 𝐞 r.rootNode 0).1.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, extMap b o rotOneTag [p, u, v] (o, p) = some (b + u, v))
    (hlin : r.ExprsLinear) (hnil : ∀ p < r.program.length, r.program.word p ≠ [])
    (htrans : ∀ W w, ∃ x y, (K.transport W w true).src = x :: W ∧ (K.transport W w true).tgt = W ++ [y])
    (htr : ∀ (L : List (ℕ × Bool)) (M : ℕ), Cat.trF r.program L M = Cat.trW (Cat.pws r.program L) M)
    (hbank : ∀ (Y : Word) (M : ℕ), Cat.bank M → Cat.bank (Cat.trW Y M))
    (hlet : ∀ M, Cat.bank M → (M, false) ∈ Cat.letters)
    (hcD : LetTyped P.X 𝐖 𝐜𝐃)
    (htop : ∀ {i tR tL j k : ℕ} {dJ : Disc Letter (Section14Composite.Piece P)}
      {oR oL : Option (Section14Composite.RotSide P)}
      {ss : List (Option (Section14Composite.RotSide P) × Option (Section14Composite.RotSide P))}
      {c₁ c₂ : List Item}, r.exprs[i]? = some (.rotMap tR tL j k) → j < i →
      (Record.partsAt' Cat 𝐥 cands K r j).disc = some dJ →
      (Record.partsAt' Cat 𝐥 cands K r i).disc = some (rotDisc' Cat r.program oR oL ss c₁ c₂ dJ) →
      ∀ w, KeysAt 𝐤𝐃 w ((Record.keyPartsAt Cat K cands r 𝐊𝐒) i).disc →
        let M := flatten Cat r.program ((rotMidDisc Cat r.program oR oL ss (rotPorts Cat r.program c₁) dJ).term 𝐊)
        RotTopLabels code M.varKinds yD w (nVars M - nVars (flatten Cat r.program (dJ.term 𝐊))))
    (hkeyed : ∀ vT vD : ℕ, (Record.textKeys Cat K (rotTextKeys Cat r.program (r.exprLegs K)) r)[vT]? = 𝐤𝐃[vD]? →
      ((Record.textKeys Cat K (rotTextKeys Cat r.program (r.exprLegs K)) r)[vT]?).isSome → yT[vT]? = yD[vD]?)
    (hdetached : ∀ i o t w, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.detached t w) → (𝐏𝐫𝐞 i) → 𝐒𝐊 i o →
      𝐈𝐧𝐯 i o)
    (hent : ∀ x a, U x → LeafEntry T 𝐈 𝐎 P.X (𝐖) 1 (Record.plusD Cat K r) 0 x a →
      ∃ a', LeafEntry T 𝐈 𝐎 P.X (𝐖) 1 (𝐜𝐃) 0 (𝐌 x) a' ∧ RT.letterSort a' = RT.letterSort a) :
    LetterStepSimOnS T code act 𝐈 𝐎 P.X (𝐖) (plusPasses 𝐖) 1 (Record.plusD Cat K r) (𝐜𝐃) yT yD (𝐌) U := by
  have hRV := (Record.partsAt'_letters (cands := cands) HD hnc hrot hS
    (Record.lt_of_partsAt'_disc Cat _ cands K r hΔ)).1 Δr hΔ
  have hvR : Δr.Valid 𝐊 := hRV.1
  have hdR : PartsDen Cat r.program (Δr.term 𝐊) := hRV.2.1
  have hcT : LetTyped P.X 𝐖 (Record.plusD Cat K r) := Record.xAt_letTyped HD (WrapNodeAt.root hc) rfl
  have hseatC := Record.seatK_child (Δr := Δr) (Record.seatKSteps_of (Record.seatStepsRun_run HD hnc hrot hS hshape))
    (Record.seatK_rotMap HD hnc hrot hS hlin hshape hnil htrans htr)
  exact Record.letterStepSimOnS_root (seat := 𝐒𝐊) (hshape := hshape) (hΔ := hΔ) (hc := hc)
    (hseat := Record.seatK_root hΔ rfl) (hseatC := hseatC) (hact := hact) (hone := hone) (hσ := hσ) (hvR := hvR)
    (hdR := hdR) (HD := HD) (hnc := hnc) (hrot := hrot) (hS := hS) (hassoc := hassoc)
    (hfixed := Record.seatStep_fixed (ext := 𝐞) hext hap hact hone hσ hvR hdR HD hnc hrot hS hkeyed)
    (hfixedMap := Record.seatStep_fixedMap (ext := 𝐞) hext hap hact hone hσ hvR hdR HD hnc hrot hS hkeyed) (hAS := hAS)
    (hext := hext) (hap := hap) (hg := hg) (hdetached := hdetached)
    (hrotMap := Record.seatStep_rotMap (seat := 𝐒𝐊) (fun _ _ hs => hs.1) hseatC hact hone hσ hvR hdR HD hnc hrot hS
      hlin hshape hnil htrans htr hbank hlet hcT hcD hext hap hg htop)
    (hent := hent)

end SymPlGH.Paper.Section14Record
