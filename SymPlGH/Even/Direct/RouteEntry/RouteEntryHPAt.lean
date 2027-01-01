module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryProbeHypsS
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryProbeHypsR
public import SymPlGH.Even.Direct.RouteStrip.RouteStripRefAt
public import SymPlGH.Even.Direct.RouteStrip.RouteStripValLetters
public import SymPlGH.Even.Direct.Route.RouteKeptExpansion
public import SymPlGH.Even.Direct.Route.RouteLiftedInputs

/-!
# The hypotheses of the probe evaluator at the lifts for the keyed handles of the walk of the route

Lemma 14.37, read in the labelled frame
of Section 14.

The walk of the route reads the island cores over the expansion of the route with the leaf entries kept on the words of
the leaves, at the port bound `keyK` and with the leaf word coordinates bounded by `turnKR`, and its oracle condition
pairs a condition `Q₀` with the reading of the strips by reference (`StripRefAt`). A leaf expanding over the kept table
expands alike over the whole table (`RouteIslandC.expandVars_kept_leaf`). The hypotheses of the probe evaluator at the
lifts for the handles of the tables on the kept table (`RouteIslandC.KeptProbeHypsL`) then give those for the keyed
handles of the walk (`RouteIslandC.keptProbeHypsL_route`): the word coordinates are the reader slots
(`keptWP_table`, `keptWP_lt`), the leaves have at most `turnKR` turn slots (`wordCoordsLe_turnKR`), the admitted
labellings are unique (`keptAdmits_unique`), the permutations of the ports are those of the expansions
(`inPC_eq_wordPerm`, `inPC_congr`), and the strip hypotheses are projections of the reading by reference
(`stripRefAt_hQs`, `stripRefAt_hQd`, `hQl_of_stripVal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states) (railT : Letter → Bool)

set_option quotPrecheck false in
/-- The expansion of the route with the leaf entries kept on the words of the leaves. -/
local notation "XK" => C.routeExpansion f conj railT D.keptTable
set_option quotPrecheck false in
/-- The expansion of the route over the whole table. -/
local notation "XT" => C.routeExpansion f conj railT table
set_option quotPrecheck false in
/-- The lifted letters of the route. -/
local notation "TL" => routeLifted TD f conj s
set_option quotPrecheck false in
/-- The read cups of the letters of the route. -/
local notation "CUP" => letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))
set_option quotPrecheck false in
/-- The readers of the letters of the untyped datum. -/
local notation "RD" => (C.datum f conj).readerCount

/-- **A leaf expanding over the table with the kept leaves expands alike over the whole table.** -/
theorem expandVars_kept_leaf (ws : WordProgram) :
    ∀ c : CExpr (C.datum f conj).signature, IsLeafC c → ∀ {E : Σ u v, OExpr (C.datum f conj).signature u v}
      {ps : List ℕ}, CExpr.expandVars (XK) ws c = some (E, ps) → CExpr.expandVars (XT) ws c = some (E, ps)
  | .table l s₀ t, _, _, _, hE => D.expandVars_kept_wordNode railT ws (.table l s₀ t) trivial hE
  | .identity w, _, _, _, hE => D.expandVars_kept_wordNode railT ws (.identity w) trivial hE
  | .cup w, _, _, _, hE => D.expandVars_kept_wordNode railT ws (.cup w) trivial hE
  | .cap w, _, _, _, hE => D.expandVars_kept_wordNode railT ws (.cap w) trivial hE
  | .occ _, _, _, _, hE => hE
  | .read _, _, _, _, hE => hE
  | .select _, _, _, _, hE => hE
  | .comp _ _, h, _, _, _ => h.elim
  | .tensor _ _, h, _, _, _ => h.elim

variable {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms} (hact1 : ∀ t, act t 1 = 1)
  {hreaders : ∀ l (a : Fin (C.datum f conj).letters),
    (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = (C.datum f conj).readerCount a}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

set_option maxHeartbeats 700000 in
include hact1 in
/-- **The hypotheses of the probe evaluator at the lifts for the keyed handles of the walk of the route**
(Lemma 14.37): the hypotheses for the handles of the tables on the table with the kept leaves at the ports of at
most `keyK` letters (`KeptProbeHypsL`) give those for the keyed handles of the local maps and of the leaves, the
leaves at `turnKR` turn slots, and for the strip handle at the ports of at most `keyK` letters at the capped next
port, read with the decorated program and reading `PD`, `DT` and the letters `un ∘ DT.lo`, over the turn coordinates
of the kept expansion, the permutations of the ports of the whole expansion, and the oracle condition `Q₀` paired
with the reading of the strips by reference (`StripRefAt`), when
* the leaves other than occurrences carry the top label `1` over the whole table (`htop`), and the word nodes there
  have their labels fixed by their reader slots at the lifts (`hSF`);
* the moves of the typed references at the lifts are those of their untyped words (`hS`, `hcons`);
* the untyped letter of the dual of a decorated good letter is its dual letter (`hdual`). -/
theorem keptProbeHypsL_route (un : Fin (TD.datum f conj).letters → Fin (C.datum f conj).letters)
    (hun : ∀ x, (TD.datum f conj).readerCount x = (RD) (un x)) (PD : DecoProgram)
    (DT : DecoReading (TD.datum f conj)) {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
    (P : ProbeTables M hsize Λ val) (wt : Λ → ℕ)
    (HT : D.KeptProbeHypsL railT (RD) hact1 ML (D.keyK railT) P wt (hreaders := hreaders))
    {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d) (hr : ∀ a, (TD.datum f conj).readerCount a ≤ d)
    (hrL : ∀ a, (RD) a ≤ d) (ws : WordProgram)
    (AL : LiftSelAlg (C.datum f conj).letters (RD) (TD.datum f conj).Perms (Equiv.Perm V)
      ((TL).moveSel (RD) hreaders)) (O : ℕ → (decoAlg PD DT).Sel)
    (Q₀ : CExpr (C.datum f conj).signature → (decoAlg PD DT).Sel → Prop)
    (couponOutL : Equiv.Perm V → Fin (C.datum f conj).signature.coupons → (TD.datum f conj).Perms →
      TSel (RD) → TSel (RD))
    (couponLetters : ∀ ρ k g (tu : TSel (RD)), tu.letters = (C.datum f conj).signature.input k →
      (couponOutL ρ k g tu).letters = (C.datum f conj).signature.output k)
    (htop : ∀ c : CExpr (C.datum f conj).signature, IsLeafC c → (∀ k, c ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ},
      CExpr.expandVars (XT) ws c = some (E, ps) → ∀ (ρ : Equiv.Perm V)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (RD) E.2.2),
        (TD.datum f conj).LiftConsistentNode laws (TL).dim (TL).σ ((TL).passage laws) (routeMat C f conj) B act
          (RD) ρ E.2.2 ℓ → SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1)
    (hSF : ∀ c : CExpr (C.datum f conj).signature, IsWordNode c →
      ∀ {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ},
        CExpr.expandVars (XT) ws c = some (E, ps) →
          (TL).SlotsFixL laws (routeMat C f conj) B act (RD) code hrL E.2.2)
    (hS : (TL).ActsOnSorts (RD) hreaders act)
    (hcons : ∀ (a : ℕ) (m : (TD.datum f conj).Perms) (b : Bool), SelWord.letters (DecoSel.den PD DT (.ref a m b)) =
      (TL).word ((SelWord.letters (DecoSel.den PD DT (.ref a m b))).map un) (refLift (TL) un PD DT a b))
    (hdual : ∀ t : DecoLetter, D.good (un (DT.lo t.1)) →
      un (DT.lo (DecoLetter.dual t).1) = D.dualL (un (DT.lo t.1))) :
    ProbeHypsL code hr hrL (EvenProg.outPC (TL) (XT) ws) ws (turnCoords (XK) CUP ws) (decoAlg PD DT) (TL).σ AL P
      (isLocalC D.closeL D.localL) (isStripC D.stripL) (isLeafC D.leafL)
      (localHKL code hr hrL ws (turnCoords (XK) CUP ws) (decoAlg PD DT) P (XK) O wt
        ((TL).consTL laws (routeMat C f conj) B act (RD)) (TL).σ (fun w l => (TL).word w l)
        ((TL).lmatTL laws (routeMat C f conj) B (RD) hreaders ML))
      (stripSHKL code act (EvenProg.inPC (TL) (XT) ws) (EvenProg.outPC (TL) (XT) ws) ws (XK) AL P PD DT O (TL).σ
        D.far D.dualL (nextCapL D.nextPort (D.keyK railT)) (fun x => un (DT.lo x))
        (untypeLetter (RD) un hun) (untypeLetter (RD) un hun) (refLift (TL) un PD DT)
        (gateHL (TL) (routeMat C f conj) B (RD) hreaders ML P D.far D.dualL D.nextPort D.gate
          (D.gateLabelsL (RD) hact1) (D.keyK railT) wt)
        (idProbeHL (TL) (routeMat C f conj) B (RD) hreaders ML P wt)
        (idLHL (TL) (routeMat C f conj) B (RD) hreaders ML P (D.keyK railT) wt) (D.keyK railT))
      (leafHKL code hr hrL ws (turnCoords (XK) CUP ws) (decoAlg PD DT) P (XK) O wt
        ((TL).consTL laws (routeMat C f conj) B act (RD)) AL
        ((TL).prowTL laws (routeMat C f conj) B (RD) hreaders ML) (D.turnKR railT))
      (XK) O (fun c σ => Q₀ c σ ∧ StripRefAt ws PD (fun x => un (DT.lo x)) D.stripL D.stripOf c σ)
      (D.keyK railT) ((TL).consTL laws (routeMat C f conj) B act (RD)) ((TL).outSelL (RD) hreaders couponOutL)
      (fun w l => (TL).word w l) (fun tw l => (TL).selWord (RD) hreaders tw l)
      ((TL).prowTL laws (routeMat C f conj) B (RD) hreaders ML)
      ((TL).lmatTL laws (routeMat C f conj) B (RD) hreaders ML) :=
  D.keptProbeHypsL_keyedSplit railT (RD) hact1 ML un hun PD DT (D.keyK railT) (le_max_left _ _) P wt HT code hr
    hrL (EvenProg.inPC (TL) (XT) ws) (EvenProg.outPC (TL) (XT) ws) ws (turnCoords (XK) CUP ws) AL O
    (fun c σ => Q₀ c σ ∧ StripRefAt ws PD (fun x => un (DT.lo x)) D.stripL D.stripOf c σ) couponOutL couponLetters
    (fun c _ _ hE => (congrFun (inPC_congr ws (TL) (X := XT) (X' := XK) rfl) c).trans
      (inPC_eq_wordPerm (TL) (XK) ws c hE))
    (fun c _ _ hE => (congrFun (outPC_congr ws (TL) (X := XT) (X' := XK) rfl) c).trans
      (outPC_eq_wordPerm (TL) (XK) ws c hE))
    (fun c hc hne _ _ hE ρ ℓ hcl => htop c hc hne (D.expandVars_kept_leaf railT ws c hc hE) ρ ℓ hcl)
    (D.keptWP_lt railT ws)
    (fun l s₀ t _ ρ y off _ _ hE ℓ ℓ' h₁ h₂ => D.keptAdmits_unique railT code hr hrL ws (turnCoords (XK) CUP ws)
      (D.keptWP_wordNode railT ws) hSF (decoAlg PD DT) O _ (.table l s₀ t) hE ρ y off ℓ ℓ' h₁ h₂)
    (fun c _ ρ y off _ _ hE ℓ ℓ' h₁ h₂ => D.keptAdmits_unique railT code hr hrL ws (turnCoords (XK) CUP ws)
      (D.keptWP_wordNode railT ws) hSF (decoAlg PD DT) O _ c hE ρ y off ℓ ℓ' h₁ h₂)
    (D.turnKR railT) (fun c hc htie _ _ hE => D.wordCoordsLe_turnKR railT ws c hc htie hE)
    (fun l s₀ t e' he => D.keptWP_table railT ws l s₀ t e' he) (fun x => un (DT.lo x))
    (stripRefAt_hQs ws PD (fun x => un (DT.lo x)) D.stripL D.stripOf Q₀)
    (stripRefAt_hQd ws PD (fun x => un (DT.lo x)) D.stripL D.stripOf Q₀)
    (hQl_of_stripVal PD DT un hun ws (XK) D.stripL D.stripOf D.far D.dualL D.good D.gateLaws.far_good hdual
      (fun l s₀ t W e' hl he hW => (D.hportX_route railT l _ _ e' W hl he hW).2)
      (fun c σ => Q₀ c σ ∧ StripRefAt ws PD (fun x => un (DT.lo x)) D.stripL D.stripOf c σ)
      (fun _ _ _ _ hl hq => hq.2 hl))
    hS hcons

end RouteIslandC

end Route

end SymPlGH.Record.Direct
