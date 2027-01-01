module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkConds
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryStripOut
public import SymPlGH.Even.Direct.Route.RouteTermTables
public import SymPlGH.Even.Direct.Route.RouteQtTable
public import SymPlGH.Even.Direct.RouteStrip.RouteStripInputLift
public import SymPlGH.Even.Direct.RouteStrip.RouteStripWords

/-!
# The strip outputs at the condition of the walk of a private expression

At a strip table of the island cores where the condition of the walk at the nodes of the island cores holds
(`privQo`: the condition of the walk with the strip oracle values, the tables of the cores and the reading by reference
of the oracle value), the program of the strips computes the output of the typed image of the strip entry kept on its
oracle value at every input with the typed letters of the input word of the node from its left lift
(`RouteIslandC.privQo_stripOP`): the entry of the node and its slot labels from the condition of the walk
(`routeQt_table`, `routeQt_slotLabels_isSome`), the strip value and the strip word from the reading by reference, the
halves of the oracle value from the strip oracle values, and the input word of a strip read from either lift
(`RouteIslandC.word_strip_input`), by `RouteIslandC.stripOP_run_route`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL NoDupRef)

section StripOut

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  {C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)} {L : ExactFieldPresentation} [StarRing L.K]
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (C.datum f conj).Laws}
  {C₀ : EvenDatumCore K' e names dimOf} {Bm : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}
  {M : MoritaLines (C.datum f conj) laws} {rail : Letter → Bool}
  {table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo))}
  {Tr : ReplayTable L.K} {NT : NodeTables (C₀.datum f conj).signature} {states : Set MacroState}
  {Mt : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < Mt.size b} {Λ : Type} [CommGroup Λ]
  {val : Λ →* L.Kˣ} (Tb : EvenTables Mt hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ)

namespace RouteIslandC

variable (D : RouteIslandC C₀ C f conj s laws Bm M rail table₀ Tr NT states)
  (I : (routeLifted C f conj s).CouponImage (routeMat C₀ f conj))
  (couponOut : Fin (C.datum f conj).signature.coupons → (C.datum f conj).Perms → SelWord (C.datum f conj) →
    SelWord (C.datum f conj))
  (couponLetters : ∀ k g (su : SelWord (C.datum f conj)), su.letters = (C.datum f conj).signature.input k →
    (couponOut k g su).letters = (C.datum f conj).signature.output k)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
  (un : Fin (C.datum f conj).letters → Fin (C₀.datum f conj).letters)
  (hun : ∀ x, (C.datum f conj).readerCount x = readers (un x))
  (hunlo : ∀ l a, un ((routeLifted C f conj s).lo l a) = a) (KI : ℕ)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (hd₀ : ∀ a, C₀.lo (dualLetter a) = (C₀.datum f conj).dual (C₀.lo a)) (ws : WordProgram) (trLabel : ℕ) {d : ℕ}
  (hr : ∀ a, (C.datum f conj).readerCount a ≤ d) (code : (C.datum f conj).Perms ↪ Fin d)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (lo' : Letter → Fin (C.datum f conj).letters) (tl : Letter → Equiv.Perm V → Letter) (hrL : ∀ a, readers a ≤ d)
  (wp : CExpr (C₀.datum f conj).signature → List ℕ)

include couponLetters hunlo in
/-- **The program of the strips at a strip table where the condition of the walk at the nodes of the island cores
holds** (the hypothesis `hstripOT` of the data of an entry at a
tuple): under the gate law of the strips, at a frame whose input has the typed letters of the input word of the node
from its left lift, the output is `kfOutST` with the oracle value, on a base carrying the oracle tokens, the context
and the slot data, with untwisted strip entries. -/
theorem privQo_stripOP (hgm : D.GateMid I couponOut readers hreaders un hun) (hKI : D.K ≤ KI) {PT : DecoProgram}
    {DT : DecoReading (C.datum f conj)} {lens : List ℕ} {vals : List (C.datum f conj).Perms} {Ks : ℕ}
    (Or Ir : ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)
    (en : WEnvL Tb Gl (C₀.datum f conj) (Equiv.Perm V) d)
    (hctx : en.2.2.1.1.1 = (PT, lens, vals)) (hfits : EvenProg.DCtx.Fits (PT, lens, vals) DT)
    (hsl : ∀ j, en.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks DT (PT.word j)) (hks : 1 ≤ Ks)
    (htab : TabReads (routeLifted C f conj s) un PT DT en.2.1.2)
    (hturns : ∀ off, EvenProg.otAt en.2.2.2.2.1 off = (Or off).tokens) (hA1 : A 1 = 1) (hact : ∀ g, act 1 g = g)
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords (datumExpansionAt C₀.lo hd₀ rail table₀) (letterCupOf (R := C₀.datum f conj) C₀.lo hd₀) ws c)
    (hU : ∀ l us vs e', D.stripL l = true → table₀ l us vs = some e' → Expr.Untwisted (routeLifted C f conj s).σ e') :
    ∀ l a b y off (ρ : Equiv.Perm V) (σ : DecoSel (C.datum f conj) (C.datum f conj).Perms),
      SymPlGH.Paper.Section14Record.privQo D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp un Or Ir (.table l a b) y off ρ →
      D.stripL l = true → NoDupRef σ →
      SelWord.letters (DecoSel.den PT DT σ) = (routeLifted C f conj s).word ((portWordAt ws a).map C₀.lo)
        (leftLift (routeLifted C f conj s).σ ((portWordAt ws a).map C₀.lo) ρ) →
      ∀ (t p yv : ℕ) (t' : Equiv.Perm V),
        (stripOP (R₀ := C₀.datum f conj) Tb LB Gl d (routeLifted C f conj s) readers hreaders un hun KI).run
            (en, (t, p, yv, off, (ρ, 1, t'), encTyped (routeLifted C f conj s) un en.2.1.2 σ)) =
          encTyped (routeLifted C f conj s) un en.2.1.2 (kfOutST (R₀ := C₀.datum f conj) laws
            (routeLifted C f conj s) PT DT I C₀.lo table₀ couponOut l (portWordAt ws a) (portWordAt ws b) ρ
            (selTurns hr (DecoSel.den PT DT (Or off))) (Or off) σ) := by
  intro l a b y off ρ σ hq hl hσ hin t p yv t'
  obtain ⟨e₀, he₀, -⟩ := routeQt_table (routeLifted C f conj s) readers act PT DT C₀.lo hd₀ rail table₀ ws trLabel hr
    code A lo' tl hrL wp Or Ir hq.1.1
  have hU' := hU l _ _ e₀ hl he₀
  obtain ⟨j, bb, g, g', hSV, hW⟩ := (hq.2.2 (by trivial)).2 hl
  obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.mp (routeQt_slotLabels_isSome (routeLifted C f conj s) readers hreaders
    act PT DT I C₀.lo hd₀ rail table₀ ws trLabel hr code A lo' tl hrL wp hA1 hact hwp Or Ir hq.1.1 e₀ hU' he₀)
  have hSO := (hq.1.2 (by trivial)) l a b rfl hl hq.2.1.1 _ hW
  exact D.stripOP_run_route Tb LB Gl d I couponOut couponLetters readers hreaders un hun hunlo KI hgm hKI hr Or en hctx
    hfits hsl hks htab hl he₀ hU' hW t p yv off (hturns off) hSV ρ t' hSO hℓ σ hσ
    (hin.trans (D.word_strip_input hl he₀ ρ))

/-- **The output port word of a strip table where the condition of the walk at the nodes of the island cores holds
exceeds the runs of its oracle value by at most the bound of the ports** (the hypothesis
`hLWstrip` of the data of an entry at a tuple). -/
theorem privQo_stripPort {PT : DecoProgram} {DT : DecoReading (C.datum f conj)}
    (Or Ir : ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms) :
    ∀ l a b y off (ρ : Equiv.Perm V),
      SymPlGH.Paper.Section14Record.privQo D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp un Or Ir
        (.table l a b) y off ρ →
      D.stripL l = true → l ≠ trLabel → ∀ e', table₀ l (portWordAt ws a) (portWordAt ws b) = some e' →
        ∃ x z, Or off = .cat x z ∧ (portWordAt ws b).length ≤ DecoSel.len PT x + DecoSel.len PT z + D.K :=
  fun l a b _ off ρ hq hl hne e' he => D.stripPort_le_runs hl he PT DT (Or off) (fun W => (routeLifted C f conj s).word W ρ)
    (fun W => LiftedLetters.length_word _ _ _) D.tdFar D.tdDual
    (fun W hW => (hq.1.2 (by trivial)) l a b rfl hl hne W hW)

end RouteIslandC

end StripOut

end SymPlGH.Record.Direct
