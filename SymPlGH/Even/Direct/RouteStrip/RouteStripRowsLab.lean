module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripRowsOf
public import SymPlGH.Even.Direct.RouteStrip.RouteStripLabels

/-!
# The rows of a word subdivision and of its child, with the labels of the child

See Lemmas 14.34, 14.32 and 14.37, read in the labelled frame of
Lemmas 13.25 and 13.27.

The labels of the child of a word subdivision are those inside the labels of the subdivision where the labels of both
agree with their codes and with the turns of an oracle fitting the subdivision and the consistent labellings of the
child with given codes and turns are unique (`stripChild_labels_heq`). With the shape of the expansion of the
subdivision (`strip_expand_shape`) and its right outer word (`strip_out_suffix`) this gives the rows related by
`RouteStripRows` (`routeStripRows_of_expand_turns`, from `routeStripRows_of_expand`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

section Child

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  {C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)} {L : ExactFieldPresentation} {f : ℂ → L.K}
  {conj : L.K →+* L.K} {s : Letter → Equiv.Perm R} {laws : (C.datum f conj).Laws} {q : ℕ}
  {CL : RecordCodeLegs (C.datum f conj) laws q} {C₀ : EvenDatumCore K' e names dimOf}
  {A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}
  {act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms}
  {readers : Fin (2 * names.length) → ℕ}
  {hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a}
  {d : ℕ} {code : (C.datum f conj).Perms ↪ Fin d} {hr : ∀ a, readers a ≤ d}
  {K : LoopCaps (C.datum f conj) laws (routeLifted C f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A}
  {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize}
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' : ℕ}
  {mv : (C.datum f conj).Perms → Equiv.Perm R → TSel readers → TSel readers}
  {N : ℕ} {Wk : CoreWalk (C.datum f conj) (routeSignatureM C₀ f conj) (Equiv.Perm R) d' mv (Fin N → Fin q)}
  {Ev : CoreEval Wk M hsize Λ val}
  {ok : Equiv.Perm R → Fin M.blocks → Prop} {D : (Fin N → Fin q) → Prop} {op : Fin q → Fin q → Fin q → Fin q}

/-- **The rows of a word subdivision and of its child from its expansion and the turns of an oracle fitting it**
(Lemmas 14.34, 14.32 and 14.37): the hypotheses of `routeStripRows_of_expand` with the labels of the child
inside those of the subdivision given by the codes and the turns at both visits, an oracle fitting the subdivision, the
word coordinates of the word nodes as their reader slots, and the uniqueness of the consistent labellings of the child
with given codes and turns (`stripChild_labels_heq`). -/
theorem routeStripRows_of_expand_turns {far dualL : Fin (2 * names.length) → Fin (2 * names.length)}
    {nextPort : Fin (2 * names.length) → List (Fin (2 * names.length)) → List (Fin (2 * names.length))}
    {gate : ∀ (a : Fin (2 * names.length)) (Q : List (Fin (2 * names.length))),
      SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    {couponOutL : Equiv.Perm R → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms → TSel readers →
      TSel readers}
    {good : Fin (2 * names.length) → List (Fin (2 * names.length)) → Prop}
    {stripLen : CoreVisit.Of Wk → ℕ} {w : CoreVisit.Of Wk}
    {Rw : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id w}
    {Rc : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id
      (stripChildOf Wk w)}
    {X : CompressedExpansion (routeSignatureM C₀ f conj)} {l : ℕ} {a b w₁ w₂ : ℕ × Bool}
    {Cc : CExpr (routeSignatureM C₀ f conj)}
    (hn : w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))
    {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {ps : List ℕ}
    (hE : CExpr.expandVars X Wk.ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) =
      some (E, ps))
    (hu : Rw.u = E.1) (hv : Rw.v = E.2.1) (heN : HEq Rw.eN E.2.2)
    {Ec : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {pc : List ℕ}
    (hEc : CExpr.expandVars X Wk.ws Cc = some (Ec, pc))
    (hcu : Rc.u = Ec.1) (hcv : Rc.v = Ec.2.1) (hceN : HEq Rc.eN Ec.2.2)
    (W : List (Fin (2 * names.length)))
    (htab : ∀ e, X.table l (portWordAt Wk.ws a) (portWordAt Wk.ws b) = some e →
      ∃ hv : W.map far ++ (innerPort nextPort W ((portWordAt Wk.ws a).map X.letterOf) ++ (W.map dualL).reverse) =
          (portWordAt Wk.ws b).map X.letterOf,
        e = castTarget hv (readFold (R := (C₀.datum f conj).withMirrors) far dualL nextPort gate W
          ((portWordAt Wk.ws a).map X.letterOf)))
    (hgood : GoodWord nextPort good W ((portWordAt Wk.ws a).map X.letterOf))
    (hlen₁ : (portWordAt Wk.ws w₁).length = W.length) (hlen₂ : (portWordAt Wk.ws w₂).length = W.length)
    (hm : stripLen w = W.length)
    (houtP : Wk.outP (.identity w₂) = wordPerm (routeLifted C f conj s).σ ((portWordAt Wk.ws w₂).map X.letterOf))
    (htv : ∀ z, D z → (Wk.AL z).den (w.sv z) = Rw.tv z)
    (hctv : ∀ z, D z → Rc.tv z = (Wk.AL z).den ((stripChildOf Wk w).sv z))
    (tuOf : (Fin N → Fin q) → TSel readers) (htu : ∀ z, D z → (tuOf z).letters = Rw.u)
    (hgh : ∀ z, D z → Rw.tv z = (routeLifted C f conj s).outSelL readers hreaders couponOutL w.row.ρ Rw.eN
      (Rw.ℓ₀ z) (tuOf z))
    {hrL : ∀ a, readers a ≤ d'} {hrT : ∀ a, (C.datum f conj).readerCount a ≤ d'}
    {wp : CExpr (routeSignatureM C₀ f conj) → List ℕ} {Asel : SelAlg (C.datum f conj)}
    {O : (Fin N → Fin q) → ℕ → Asel.Sel} {Q : (Fin N → Fin q) → CExpr (routeSignatureM C₀ f conj) → Asel.Sel → Prop}
    (hwp : ∀ c : CExpr (routeSignatureM C₀ f conj), IsWordNode c →
      ∀ {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {ps : List ℕ},
        CExpr.expandVars X Wk.ws c = some (E, ps) → wp c = readSlots E.2.2)
    (hyw : ∀ z, D z → Agrees Wk.code hrL Rw.eN (Rw.ℓ₀ z) ps (w.row.y z))
    (hww : ∀ z, D z → Agrees Wk.code hrL Rw.eN (Rw.ℓ₀ z) (wordCoords Wk.ws X wp w.row.node)
      (oracleTurns hrT Asel (O z) w.row.node w.row.off))
    (hfit : ∀ z, D z → OracleFits wp Asel (O z) (Q z) w.row.node w.row.off)
    (hyc : ∀ z, D z → Agrees Wk.code hrL Rc.eN (Rc.ℓ₀ z) pc ((stripChildOf Wk w).row.y z))
    (hwc : ∀ z, D z → Agrees Wk.code hrL Rc.eN (Rc.ℓ₀ z) (wordCoords Wk.ws X wp (stripChildOf Wk w).row.node)
      (oracleTurns hrT Asel (O z) (stripChildOf Wk w).row.node (stripChildOf Wk w).row.off))
    (huniq : ∀ (ρ : Equiv.Perm R) (ℓ ℓ' : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers
        Ec.2.2) (y t : List (Fin d')),
      (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim (routeLifted C f conj s).σ
        ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers ρ Ec.2.2 ℓ →
      (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim (routeLifted C f conj s).σ
        ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers ρ Ec.2.2 ℓ' →
      Agrees Wk.code hrL Ec.2.2 ℓ pc y → Agrees Wk.code hrL Ec.2.2 ℓ' pc y →
      Agrees Wk.code hrL Ec.2.2 ℓ (wordCoords Wk.ws X wp Cc) t →
      Agrees Wk.code hrL Ec.2.2 ℓ' (wordCoords Wk.ws X wp Cc) t → ℓ = ℓ') :
    RouteStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id far dualL
      nextPort gate couponOutL good stripLen w Rw Rc := by
  obtain ⟨hE1, hE21, hEc1, eC, heC, hEN⟩ := strip_expand_shape (R := (C₀.datum f conj).withMirrors) far dualL
    nextPort gate hE hEc W htab hlen₁ hlen₂
  obtain ⟨pre, hpre⟩ := strip_out_suffix hE
  have hp₂ : (portWordAt Wk.ws w₂).map X.letterOf = (W.map dualL).reverse := by
    rw [hE21, ← List.append_assoc] at hpre
    exact ((List.append_inj' hpre ((List.length_reverse ..).trans ((List.length_map ..).trans
      (hlen₂.symm.trans (List.length_map ..).symm)))).2).symm
  exact routeStripRows_of_expand hn hE hu hv heN hEc hcu hcv hceN W htab hgood hlen₁ hlen₂ hm houtP htv hctv tuOf htu
    hgh (stripChild_labels_heq hn hE hu hv heN hEc hcu hcv hceN W htab hE1 hE21 hEc1 ⟨eC, heC, hEN⟩ hp₂ houtP hwp hyw
      hww hfit hyc hwc huniq)

end Child

end SymPlGH.Record.Direct
