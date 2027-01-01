module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryHPAt

/-!
# The hypotheses of the probe evaluator at the lifts for the island cores of the route

Lemma 14.37, read in the labelled frame of
Section 14.

The hypotheses of the probe evaluator for the keyed handles of the walk of the route (`keptProbeHypsL_route`) hold in
the form read by the island cores (`RouteIslandC.keptProbeHypsL_core`): the local test at the closing labels or the
local labels, the strip test at any labels equal to the strip labels, and the strip handle at the permutations of the
ports of the kept expansion, which are those of the whole expansion (`inPC_congr`, `outPC_congr`).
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

variable {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms} (hact1 : ∀ t, act t 1 = 1)
  {hreaders : ∀ l (a : Fin (C.datum f conj).letters),
    (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = (C.datum f conj).readerCount a}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

set_option maxHeartbeats 700000 in
include hact1 in
/-- **The hypotheses of the probe evaluator at the lifts for the island cores of the route**
(Lemma 14.37): `keptProbeHypsL_route` with the local test at the closing labels or
the local labels (the same test), the strip test at labels `stripL'` equal to the strip labels, and the strip handle
at the permutations of the ports of the kept expansion (those of the whole expansion, `inPC_congr`, `outPC_congr`). -/
theorem keptProbeHypsL_core (un : Fin (TD.datum f conj).letters → Fin (C.datum f conj).letters)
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
      un (DT.lo (DecoLetter.dual t).1) = D.dualL (un (DT.lo t.1)))
    (stripL' : ℕ → Bool) (hstL : D.stripL = stripL') :
    ProbeHypsL code hr hrL (EvenProg.outPC (TL) (XT) ws) ws (turnCoords (XK) CUP ws) (decoAlg PD DT) (TL).σ AL P
      (isLocalC D.closeL fun l => D.closeL l || D.localL l) (isStripC stripL') (isLeafC D.leafL)
      (localHKL code hr hrL ws (turnCoords (XK) CUP ws) (decoAlg PD DT) P (XK) O wt
        ((TL).consTL laws (routeMat C f conj) B act (RD)) (TL).σ (fun w l => (TL).word w l)
        ((TL).lmatTL laws (routeMat C f conj) B (RD) hreaders ML))
      (stripSHKL code act (EvenProg.inPC (TL) (XK) ws) (EvenProg.outPC (TL) (XK) ws) ws (XK) AL P PD DT O (TL).σ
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
      ((TL).lmatTL laws (routeMat C f conj) B (RD) hreaders ML) := by
  subst hstL
  have hloc : (isLocalC (S := (C.datum f conj).signature) D.closeL fun l => D.closeL l || D.localL l) =
      isLocalC D.closeL D.localL := by
    funext c
    cases c <;> simp [isLocalC, ← Bool.or_assoc]
  rw [hloc, inPC_congr ws (TL) (X := XK) (X' := XT) rfl, outPC_congr ws (TL) (X := XK) (X' := XT) rfl]
  exact D.keptProbeHypsL_route railT hact1 ML un hun PD DT P wt HT code hr hrL ws AL O Q₀ couponOutL couponLetters
    htop hSF hS hcons hdual

end RouteIslandC

end Route

end SymPlGH.Record.Direct
