module

public import SymPlGH.Even.Direct.Route.RouteMirrorLabelsFull
public import SymPlGH.Even.Direct.RouteStrip.RouteStripRowsRoute

/-!
# The rows of a word subdivision of the route over a kept table

See Lemmas 14.34, 14.32 and 14.37, read in the
labelled frame of Lemmas 13.25 and 13.27.

A table `kept` whose entries are entries of the table of the route (the kept table of the leaves) has the word nodes of
its expansion among those of the whole table (`expandVars_wordNode_kept`), so their labels are fixed by their reader
slots, and two consistent labellings of an expansion over the datum with mirrors at the kept table agreeing at the
variables and the word coordinates are equal (`RouteIslandC.labels_eq_mirror_kept`). The rows of a word subdivision
and of its child are then related by `RouteStripRows` over the expansion at the kept table
(`RouteIslandC.routeStripRows_route_kept`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

section Kept

variable {L : ExactFieldPresentation} {R : RecordDatum L} (lo : Letter → Fin R.letters)
  (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (rail : Letter → Bool)
  {table : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo))}

/-- **The word nodes of the expansion at a kept table are word nodes of the expansion at the table**, with the same
expansions, when every entry of the kept table is an entry of the table. -/
theorem expandVars_wordNode_kept (kept : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo)))
    (hkept : ∀ l u v e, kept l u v = some e → table l u v = some e) (ws : WordProgram) :
    ∀ c : CExpr R.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt lo hdual rail kept) ws c = some (E, ps) →
      CExpr.expandVars (datumExpansionAt lo hdual rail table) ws c = some (E, ps)
  | .table l s t, _, E, ps, hE => by
      show (table l (portWordAt ws s) (portWordAt ws t)).map _ = _
      have hE' : (kept l (portWordAt ws s) (portWordAt ws t)).map
          (fun e => ((⟨_, _, e⟩ : Σ u v, OExpr R.signature u v), ([] : List ℕ))) = some (E, ps) := hE
      cases hk : kept l (portWordAt ws s) (portWordAt ws t) with
      | none => rw [hk] at hE'; exact absurd hE' (by simp)
      | some e => rw [hkept l _ _ e hk]; rw [hk] at hE'; exact hE'
  | .identity _, _, _, _, hE => hE
  | .cup _, _, _, _, hE => hE
  | .cap _, _, _, _, hE => hE
  | .occ _, h, _, _, _ => h.elim
  | .read _, h, _, _, _ => h.elim
  | .select _, h, _, _, _ => h.elim
  | .comp _ _, h, _, _, _ => h.elim
  | .tensor _ _, h, _, _, _ => h.elim

end Kept

section Route

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj))
  (hU : ∀ l u v e', table l u v = some e' → Expr.Untwisted (routeLifted TD f conj s).σ e')
  (kept : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (hkept : ∀ l u v e, kept l u v = some e → table l u v = some e)

include D hU hkept in
/-- **Two labellings of an expansion of the route over the datum with mirrors at a kept table, consistent at a lift
and agreeing at the variables of the text and at the word coordinates, are equal** (Lemmas 14.34 and 14.37): as
`labels_eq_mirror_route`, the word nodes over the kept table being word nodes over the whole table
(`expandVars_wordNode_kept`). -/
theorem labels_eq_mirror_kept (hB1 : B 1 = 1)
    (act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms) (hact : ∀ g, act 1 g = g)
    (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) =
      (C.datum f conj).readerCount a)
    {tl : Letter → Equiv.Perm V → Letter} (hlo : ∀ x l, TD.lo (tl x l) = (routeLifted TD f conj s).lo l (C.lo x))
    (hmate : ∀ x, (routeLifted TD f conj s).σ (C.lo (dualLetter x)) = ((routeLifted TD f conj s).σ (C.lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) ((routeLifted TD f conj s).σ (C.lo x) * l) = dualLetter (tl x l))
    (hcup : ∀ ρ a, I.coupon ρ (datumCup (C.datum f conj) (C.lo a)) = datumCup (TD.datum f conj) (TD.lo (tl a ρ)))
    (hcap : ∀ ρ a, I.coupon ρ (datumCap (C.datum f conj) (C.lo a)) =
      datumCap (TD.datum f conj) (TD.lo (tl a (((routeLifted TD f conj s).σ (C.lo a))⁻¹ * ρ))))
    {railT : Letter → Bool} (hrailT : ∀ x l, railT (tl x l) = rail x)
    (hF : ∀ a, Forced (TD.datum f conj) laws
      (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a))
    (hFc : ∀ a, Forced (TD.datum f conj) laws
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a))
    (hcupU : ∀ w, Expr.Untwisted (routeLifted TD f conj s).σ
      (readCup C.lo (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) w))
    (hcapU : ∀ w, Expr.Untwisted (routeLifted TD f conj s).σ
      (wordCapAt C.lo (letterCapOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) rail w))
    (ws : WordProgram) {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d)
    (hr : ∀ a, (C.datum f conj).readerCount a ≤ d) (hrT : ∀ a, (TD.datum f conj).readerCount a ≤ d)
    {wp : CExpr (C.datum f conj).withMirrors.signature → List ℕ}
    (hwp : ∀ c : CExpr (C.datum f conj).withMirrors.signature, IsWordNode c →
      ∀ {E : Σ u v, OExpr (C.datum f conj).withMirrors.signature u v} {ps : List ℕ},
        CExpr.expandVars (datumExpansionAt (R := (C.datum f conj).withMirrors) C.lo
          (C.lo_dual_datum (f := f) (conj := conj)) rail (mirrorTable (R := C.datum f conj) C.lo kept)) ws c =
          some (E, ps) → wp c = readSlots E.2.2) :
    ∀ (c : CExpr (C.datum f conj).withMirrors.signature) {E : Σ u v, OExpr (C.datum f conj).withMirrors.signature u v}
      {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt (R := (C.datum f conj).withMirrors) C.lo
        (C.lo_dual_datum (f := f) (conj := conj)) rail (mirrorTable (R := C.datum f conj) C.lo kept)) ws c =
        some (E, ps) →
      ∀ (ρ : Equiv.Perm V) (ℓ ℓ' : Expr.Labels (TD.datum f conj).Perms (C.datum f conj).readerCount E.2.2)
      (y : List (Fin d)),
      (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
        ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act (C.datum f conj).readerCount ρ E.2.2 ℓ →
      (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
        ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act (C.datum f conj).readerCount ρ E.2.2 ℓ' →
      Agrees code hr E.2.2 ℓ ps y → Agrees code hr E.2.2 ℓ' ps y →
      ∀ t : List (Fin d),
      Agrees code hr E.2.2 ℓ (wordCoords ws (datumExpansionAt (R := (C.datum f conj).withMirrors) C.lo
        (C.lo_dual_datum (f := f) (conj := conj)) rail (mirrorTable (R := C.datum f conj) C.lo kept)) wp c) t →
      Agrees code hr E.2.2 ℓ' (wordCoords ws (datumExpansionAt (R := (C.datum f conj).withMirrors) C.lo
        (C.lo_dual_datum (f := f) (conj := conj)) rail (mirrorTable (R := C.datum f conj) C.lo kept)) wp c) t →
      ℓ = ℓ' :=
  LiftedLetters.labels_eq_of_wordNodesL (R₀ := (C.datum f conj).withMirrors) (T := routeLifted TD f conj s)
    (fun c hc _ _ hE => ⟨hwp c hc hE, slotsFixL_mirrorWordNodes C.lo (C.lo_dual_datum (f := f) (conj := conj))
      (C.lo_dual_datum (f := f) (conj := conj)) rail kept ws (routeLifted TD f conj s) laws (routeMat C f conj)
      (routeMatM C f conj) B act code hr (fun k => (C.datum f conj).signatureMat_embedIdx k)
      (fun c' hc' _ _ hE' => D.slotsFixL_wordNodes_route I hU hB1 act hact hreaders hlo hmate hdual hcup hcap hrailT hF
        hFc hcupU hcapU ws code hr hrT c' hc' (expandVars_wordNode_kept C.lo (C.lo_dual_datum (f := f) (conj := conj))
          rail kept hkept ws c' hc'
          hE')) c hc hE⟩)

end RouteIslandC

end Route

section RouteRows

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}
  {q : ℕ} {CL : RecordCodeLegs (TD.datum f conj) laws q}
  {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
  {hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = (C.datum f conj).readerCount a}
  {d : ℕ} {code : (TD.datum f conj).Perms ↪ Fin d} {hr : ∀ a, (C.datum f conj).readerCount a ≤ d}
  {K : LoopCaps (TD.datum f conj) laws (routeLifted TD f conj s) (routeSignatureM C f conj) (routeMatM C f conj) B}
  {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize}
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' : ℕ}
  {mv : (TD.datum f conj).Perms → Equiv.Perm V → TSel (C.datum f conj).readerCount →
    TSel (C.datum f conj).readerCount}
  {N : ℕ} {Wk : CoreWalk (TD.datum f conj) (routeSignatureM C f conj) (Equiv.Perm V) d' mv (Fin N → Fin q)}
  {Ev : CoreEval Wk M hsize Λ val}
  {ok : Equiv.Perm V → Fin M.blocks → Prop} {Dz : (Fin N → Fin q) → Prop} {op : Fin q → Fin q → Fin q → Fin q}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj))
  (hU : ∀ l u v e', table l u v = some e' → Expr.Untwisted (routeLifted TD f conj s).σ e')

  (kept : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (hkept : ∀ l u v e, kept l u v = some e → table l u v = some e)

include D hU hkept in
/-- **The rows of a word subdivision of the route and of its child over a kept table**
(Lemmas 13.25, 14.34, 14.32 and 14.37): `routeStripRows_route` over the expansion of the datum with
mirrors at a kept table, the
uniqueness of the labellings of the child from `labels_eq_mirror_kept`. -/
theorem routeStripRows_route_kept {far dualL : Fin (2 * names.length) → Fin (2 * names.length)}
    {nextPort : Fin (2 * names.length) → List (Fin (2 * names.length)) → List (Fin (2 * names.length))}
    {gate : ∀ (a : Fin (2 * names.length)) (Q : List (Fin (2 * names.length))),
      SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C f conj) Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    {couponOutL : Equiv.Perm V → Fin (routeSignatureM C f conj).coupons → (TD.datum f conj).Perms → TSel (C.datum f
      conj).readerCount →
      TSel (C.datum f conj).readerCount}
    {good : Fin (2 * names.length) → List (Fin (2 * names.length)) → Prop}
    {stripLen : CoreVisit.Of Wk → ℕ} {w : CoreVisit.Of Wk}
    {Rw : RouteVisitRows TD f conj s laws CL C B act (C.datum f conj).readerCount hreaders code hr K ML Wk Ev ok Dz
      op id w}
    {Rc : RouteVisitRows TD f conj s laws CL C B act (C.datum f conj).readerCount hreaders code hr K ML Wk Ev ok Dz
      op id
      (stripChildOf Wk w)}
    {l : ℕ} {a b w₁ w₂ : ℕ × Bool}
    {Cc : CExpr (routeSignatureM C f conj)}
    (hn : w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))
    {E : Σ u v, OExpr (routeSignatureM C f conj) u v} {ps : List ℕ}
    (hE : CExpr.expandVars (datumExpansionAt (R := (C.datum f conj).withMirrors) C.lo (C.lo_dual_datum (f := f) (conj :=
      conj)) rail
      (mirrorTable (R := C.datum f conj) C.lo kept)) Wk.ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc
        (.identity w₂)))) =
      some (E, ps))
    (hu : Rw.u = E.1) (hv : Rw.v = E.2.1) (heN : HEq Rw.eN E.2.2)
    {Ec : Σ u v, OExpr (routeSignatureM C f conj) u v} {pc : List ℕ}
    (hEc : CExpr.expandVars (datumExpansionAt (R := (C.datum f conj).withMirrors) C.lo (C.lo_dual_datum (f := f) (conj
      := conj)) rail
      (mirrorTable (R := C.datum f conj) C.lo kept)) Wk.ws Cc = some (Ec, pc))
    (hcu : Rc.u = Ec.1) (hcv : Rc.v = Ec.2.1) (hceN : HEq Rc.eN Ec.2.2)
    (W : List (Fin (2 * names.length)))
    (htab : ∀ e, ((datumExpansionAt (R := (C.datum f conj).withMirrors) C.lo (C.lo_dual_datum (f := f) (conj := conj))
      rail
      (mirrorTable (R := C.datum f conj) C.lo kept))).table l (portWordAt Wk.ws a) (portWordAt Wk.ws b) = some e →
      ∃ hv : W.map far ++ (innerPort nextPort W ((portWordAt Wk.ws a).map ((datumExpansionAt (R := (C.datum f
        conj).withMirrors) C.lo (C.lo_dual_datum (f := f) (conj := conj)) rail
      (mirrorTable (R := C.datum f conj) C.lo kept))).letterOf) ++ (W.map dualL).reverse) =
          (portWordAt Wk.ws b).map ((datumExpansionAt (R := (C.datum f conj).withMirrors) C.lo (C.lo_dual_datum (f := f)
            (conj := conj)) rail
      (mirrorTable (R := C.datum f conj) C.lo kept))).letterOf,
        e = castTarget hv (readFold (R := (C.datum f conj).withMirrors) far dualL nextPort gate W
          ((portWordAt Wk.ws a).map ((datumExpansionAt (R := (C.datum f conj).withMirrors) C.lo (C.lo_dual_datum (f :=
            f) (conj := conj)) rail
      (mirrorTable (R := C.datum f conj) C.lo kept))).letterOf)))
    (hgood : GoodWord nextPort good W ((portWordAt Wk.ws a).map ((datumExpansionAt (R := (C.datum f conj).withMirrors)
      C.lo (C.lo_dual_datum (f := f) (conj := conj)) rail
      (mirrorTable (R := C.datum f conj) C.lo kept))).letterOf))
    (hlen₁ : (portWordAt Wk.ws w₁).length = W.length) (hlen₂ : (portWordAt Wk.ws w₂).length = W.length)
    (hm : stripLen w = W.length)
    (houtP : Wk.outP (.identity w₂) = wordPerm (routeLifted TD f conj s).σ ((portWordAt Wk.ws w₂).map ((datumExpansionAt
      (R := (C.datum f conj).withMirrors) C.lo (C.lo_dual_datum (f := f) (conj := conj)) rail
      (mirrorTable (R := C.datum f conj) C.lo kept))).letterOf))
    (htv : ∀ z, Dz z → (Wk.AL z).den (w.sv z) = Rw.tv z)
    (hctv : ∀ z, Dz z → Rc.tv z = (Wk.AL z).den ((stripChildOf Wk w).sv z))
    (tuOf : (Fin N → Fin q) → TSel (C.datum f conj).readerCount) (htu : ∀ z, Dz z → (tuOf z).letters = Rw.u)
    (hgh : ∀ z, Dz z → Rw.tv z = (routeLifted TD f conj s).outSelL (C.datum f conj).readerCount hreaders couponOutL
      w.row.ρ Rw.eN
      (Rw.ℓ₀ z) (tuOf z))
    {hrL : ∀ a, (C.datum f conj).readerCount a ≤ d'} {hrT : ∀ a, (TD.datum f conj).readerCount a ≤ d'}
    {wp : CExpr (routeSignatureM C f conj) → List ℕ} {Asel : SelAlg (TD.datum f conj)}
    {O : (Fin N → Fin q) → ℕ → Asel.Sel} {Q : (Fin N → Fin q) → CExpr (routeSignatureM C f conj) → Asel.Sel → Prop}
    (hwp : ∀ c : CExpr (routeSignatureM C f conj), IsWordNode c →
      ∀ {E : Σ u v, OExpr (routeSignatureM C f conj) u v} {ps : List ℕ},
        CExpr.expandVars (datumExpansionAt (R := (C.datum f conj).withMirrors) C.lo (C.lo_dual_datum (f := f) (conj :=
          conj)) rail
      (mirrorTable (R := C.datum f conj) C.lo kept)) Wk.ws c = some (E, ps) → wp c = readSlots E.2.2)
    (hyw : ∀ z, Dz z → Agrees Wk.code hrL Rw.eN (Rw.ℓ₀ z) ps (w.row.y z))
    (hww : ∀ z, Dz z → Agrees Wk.code hrL Rw.eN (Rw.ℓ₀ z) (wordCoords Wk.ws (datumExpansionAt (R := (C.datum f
      conj).withMirrors) C.lo (C.lo_dual_datum (f := f) (conj := conj)) rail
      (mirrorTable (R := C.datum f conj) C.lo kept)) wp w.row.node)
      (oracleTurns hrT Asel (O z) w.row.node w.row.off))
    (hfit : ∀ z, Dz z → OracleFits wp Asel (O z) (Q z) w.row.node w.row.off)
    (hyc : ∀ z, Dz z → Agrees Wk.code hrL Rc.eN (Rc.ℓ₀ z) pc ((stripChildOf Wk w).row.y z))
    (hwc : ∀ z, Dz z → Agrees Wk.code hrL Rc.eN (Rc.ℓ₀ z) (wordCoords Wk.ws (datumExpansionAt (R := (C.datum f
      conj).withMirrors) C.lo (C.lo_dual_datum (f := f) (conj := conj)) rail
      (mirrorTable (R := C.datum f conj) C.lo kept)) wp (stripChildOf Wk w).row.node)
      (oracleTurns hrT Asel (O z) (stripChildOf Wk w).row.node (stripChildOf Wk w).row.off))
    (hB1 : B 1 = 1) (hact : ∀ g, act 1 g = g)
    {tl : Letter → Equiv.Perm V → Letter} (hlo : ∀ x l, TD.lo (tl x l) = (routeLifted TD f conj s).lo l (C.lo x))
    (hmate : ∀ x, (routeLifted TD f conj s).σ (C.lo (dualLetter x)) = ((routeLifted TD f conj s).σ (C.lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) ((routeLifted TD f conj s).σ (C.lo x) * l) = dualLetter (tl x l))
    (hcup : ∀ ρ a, I.coupon ρ (datumCup (C.datum f conj) (C.lo a)) = datumCup (TD.datum f conj) (TD.lo (tl a ρ)))
    (hcap : ∀ ρ a, I.coupon ρ (datumCap (C.datum f conj) (C.lo a)) =
      datumCap (TD.datum f conj) (TD.lo (tl a (((routeLifted TD f conj s).σ (C.lo a))⁻¹ * ρ))))
    {railT : Letter → Bool} (hrailT : ∀ x l, railT (tl x l) = rail x)
    (hF : ∀ a, Forced (TD.datum f conj) laws
      (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a))
    (hFc : ∀ a, Forced (TD.datum f conj) laws
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a))
    (hcupU : ∀ w, Expr.Untwisted (routeLifted TD f conj s).σ
      (readCup C.lo (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) w))
    (hcapU : ∀ w, Expr.Untwisted (routeLifted TD f conj s).σ
      (wordCapAt C.lo (letterCapOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) rail w)) :
    RouteStripRows TD f conj s laws CL C B act (C.datum f conj).readerCount hreaders code hr K ML Wk Ev ok Dz op id
      far dualL nextPort gate couponOutL good stripLen w Rw Rc :=
  routeStripRows_of_expand_turns hn hE hu hv heN hEc hcu hcv hceN W htab hgood hlen₁ hlen₂ hm houtP htv hctv tuOf htu
    hgh hwp hyw hww hfit hyc hwc fun ρ ℓ ℓ' y t h₁ h₂ a₁ a₂ b₁ b₂ =>
      D.labels_eq_mirror_kept I hU kept hkept hB1 act hact hreaders hlo hmate hdual hcup hcap hrailT hF hFc hcupU hcapU
        Wk.ws
        Wk.code hrL hrT hwp Cc hEc ρ ℓ ℓ' y h₁ h₂ a₁ a₂ t b₁ b₂

end RouteIslandC

end RouteRows

end SymPlGH.Record.Direct
