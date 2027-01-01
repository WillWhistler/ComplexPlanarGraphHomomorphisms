module

public import SymPlGH.Paper.Section14PlusDetachedStepFinal
public import SymPlGH.Paper.Section14PlusDetachedNodePlaceL
public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetStep
public import SymPlGH.Paper.Section14PlusDiscFamilyVarText
public import SymPlGH.Paper.Section14PlusDiscKeySeatConc

/-!
# The step of the detached trees at the seats of the keys (Section 14.10, Lemma 14.47)

At the legs of the discs of the nodes, the entries `Record.extC` and the seats `Record.SeatK`, every detached tree standing
in `D⁺` at a seat has its invariant (`Record.hdetached_seatK`): the facts of the node follow from the hypotheses of the
value of `D⁺` (a backward program, the nodes of the expressions in the program, the typed letters of the expansions and
the letters of a node and of its disc, `Record.detNode_letters`), the letters of `U` and the variables at the places of the
node (`Record.detNode_placeL`), with related variables of one value and the label `1` at the variables of `two`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record} {cands : Bool → List Letter}
  {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}
  {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey} {kD : List PlusVarKey}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐱" => Record.xAt Cat K r
local notation "𝐥" => Record.discLeg Cat K r
local notation "𝐞" => Record.extC Cat K cands r
local notation "𝐤𝐓" => Record.textKeys Cat K (rotTextKeys Cat r.program (r.exprLegs K)) r
local notation "𝐒𝐊" => Record.SeatK Cat K r cands 𝐞 Δr kD rotD
local notation "𝐈𝐧𝐯" => Record.NodeInv Cat K r 𝐥 cands 𝐞 extMap T code act 𝐈 𝐎 P.X (plusPasses 𝐖) U yT yD Δr

/-- **The expansion of a node and its disc**: the target of the expansion is as long as the front of the disc, with the
same input letters and the same permutation of the outputs (`Record.nodeLetters_disc`). -/
theorem Record.detNode_letters (HD : ValueHyps Cat dimE K wk m₀ 𝐥 r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands) {i o : ℕ} {E : ENode}
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some E) :
    ∀ Δ, (Record.partsAt' Cat 𝐥 cands K r i).disc = some Δ →
      (runTgt (𝐖) (𝐱 i) o).length ≤ (Δ.front 𝐊).length ∧
      inLettersC P.X (𝐖) (𝐱 i) = inLettersC P.X (𝐖) (𝐅 Δ) ∧ 𝐎 (𝐱 i) = 𝐎 (𝐅 Δ) := by
  intro Δ hΔ
  obtain ⟨c, hc, -⟩ := hw
  obtain ⟨hin, hout, hlen⟩ := Record.nodeLetters_disc HD hnc hrot hS (List.getElem?_eq_some_iff.mp he).1 hc hΔ
  refine ⟨(hlen o).le, hin, ?_⟩
  show wordPerm T.σ _ = wordPerm T.σ _
  rw [hout]

/-- **The step of the detached trees at the seats of the keys**, in the form of the dispatchers: every detached tree
standing in `D⁺` at a seat has its invariant. -/
theorem Record.hdetached_seatK (hΔ : (Record.partsAt' Cat 𝐥 cands K r r.rootNode).disc = some Δr)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a) (hactMul : ∀ t a b, act t (a * b) = act t a * act t b)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1)
    (HD : ValueHyps Cat dimE K wk m₀ 𝐥 r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands) (hW : Cat.WordsListed r.program)
    (hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    (hUl : ∀ x, U x → LeafLet 𝐖 (Record.plusD Cat K r) 0 x)
    (hUstep : ∀ st x z, StepJoins 𝐖 (plusPasses 𝐖) (Record.plusD Cat K r) st x z → (U x ↔ U z))
    (hext : ∀ base oT tag args x y, extMap base oT tag args x = some y → extCov oT tag args x)
    (hap : (Record.letterEs' Cat K r 𝐥 cands 𝐞 r.rootNode 0).1.Pairwise (CoverApart extCov))
    (hmap1 : ∀ base o args x, extMap base o rotOneTag args x = extMapOne base o rotOneTag args x)
    (hkeyed : ∀ vT vD : ℕ, (𝐤𝐓)[vT]? = kD[vD]? → ((𝐤𝐓)[vT]?).isSome → yT[vT]? = yD[vD]?)
    (htwoL : ∀ (v : ℕ) (k : Fin P.R.signature.coupons) (s : Bool),
      (plusVarLeaves (Record.plusD Cat K r))[v]? = some (.occ k) → Cat.eqTwo s = some k →
      ∃ c, yT[v]? = some c ∧ Expr.decodePerm code c = some 1) :
    ∀ i o t w, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.detached t w) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐒𝐊 a o' → 𝐈𝐧𝐯 a o') → 𝐒𝐊 i o → 𝐈𝐧𝐯 i o := by
  have hRV := (Record.partsAt'_letters (cands := cands) HD hnc hrot hS
    (Record.lt_of_partsAt'_disc Cat _ cands K r hΔ)).1 Δr hΔ
  have hE : ∀ i t w, r.exprs[i]? = some (.detached t w) →
      ∀ o sub, 𝐞 i o sub = Record.detachedLetterEs Cat K r 𝐥 cands i o sub :=
    fun i t w he => Record.entDet_ext (Cat := Cat) (K := K) (cands := cands) he
  exact Record.hdetached_seatedP (leg := 𝐥) (ext := 𝐞) 𝐒𝐊 hact hone hactMul hσ hσc hRV.1 hRV.2.1 hW HD.back HD.below
    (fun i o hw => Record.xAt_letTyped HD hw rfl) hU hUl hUstep
    (fun i t w he => Record.entDet_leg (Cat := Cat) (K := K) he)
    (fun C hC hb => cupImg_blank_len code hact hone hσ hC hb) (blank_emptyId Cat r.program T) hext hap hmap1 hE
    (fun i o t w hw he => Record.detNode_letters HD hnc hrot hS hw he)
    (fun i o t w hw he hs => Record.detNode_placeL hact hE hext hap hmap1 hkeyed htwoL hw hs)

end SymPlGH.Paper.Section14Record
