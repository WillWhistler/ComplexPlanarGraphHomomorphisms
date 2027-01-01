module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreStrip
public import SymPlGH.Even.Direct.RouteStrip.RouteStripChildLift
public import SymPlGH.Evaluation.Odd.Record.StripExpandShape

/-!
# The rows of a word subdivision and of its child from the expansion of the subdivision

See Lemmas 14.32 and 14.37, read in the labelled frame of
Lemmas 13.25 and 13.27.

When the strip coupon of a word subdivision reads the read gate of a word `W` (the strip entries of the table of the
route), the expansion of the subdivision is the read gate followed by the identities around the expansion of the child
(`strip_expand_shape`). The child is read at the left lift of the right outer word, the reversed dual word, and its
output is the part of the output of the subdivision after the far word. With the labels of the child those inside
the labels of the subdivision and the output of the subdivision read from an input of its port, the rows of the
subdivision and of its child are related by `RouteStripRows` (`routeStripRows_of_expand`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

section Transport

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {G : Type}
  {readers : Fin n → ℕ}

/-- **Labels transported along an equality of expressions.** -/
theorem exists_labels_heq {u v u' v' : List (Fin n)} {e : SymPlGH.Evaluation.Odd.Record.Expr S u v}
    {e' : SymPlGH.Evaluation.Odd.Record.Expr S u' v'} (hu : u = u') (hv : v = v') (h : HEq e e')
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels G readers e) :
    ∃ ℓ' : SymPlGH.Evaluation.Odd.Record.Expr.Labels G readers e', HEq ℓ ℓ' := by
  subst hu hv
  cases h
  exact ⟨ℓ, HEq.rfl⟩

variable {H : Type} [Group H] (T : LiftedLetters R n H) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers)

/-- **The output selected word along an equality of labelled expressions.** -/
theorem outSelL_heq (ρ : H) {u v u' v' : List (Fin n)} {e : SymPlGH.Evaluation.Odd.Record.Expr S u v}
    {e' : SymPlGH.Evaluation.Odd.Record.Expr S u' v'} (hu : u = u') (hv : v = v') (h : HEq e e')
    {ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms readers e}
    {ℓ' : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms readers e'} (hℓ : HEq ℓ ℓ') (tu : TSel readers) :
    T.outSelL readers hreaders couponOutL ρ e ℓ tu = T.outSelL readers hreaders couponOutL ρ e' ℓ' tu := by
  subst hu hv
  cases h
  cases hℓ
  rfl

end Transport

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

/-- **The rows of a word subdivision and of its child from its expansion** (Lemmas 14.32 and 14.37): when the
strip coupon of the subdivision reads the read gate of a word `W` of good letters at its port, the outer words have the
length of `W`, the length of the subdivision is that of `W`, the node of the rows of the subdivision and of its child
are their expansions, the output of the subdivision is read from an input of its port by the output selections at the
lifts, the labels of the child are those inside the labels of the subdivision, and the output of the right outer
identity is read at the lifts of its word, the rows are related by `RouteStripRows`. -/
theorem routeStripRows_of_expand {far dualL : Fin (2 * names.length) → Fin (2 * names.length)}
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
    (hlab : ∀ z, D z → ∀ (eC : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj)
        (innerPort nextPort W ((portWordAt Wk.ws a).map X.letterOf)) Ec.2.1)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers
        (SymPlGH.Evaluation.Odd.Record.Expr.comp
          (readFold (R := (C₀.datum f conj).withMirrors) far dualL nextPort gate W
            ((portWordAt Wk.ws a).map X.letterOf))
          (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id (W.map far))
            (SymPlGH.Evaluation.Odd.Record.Expr.tensor eC
              (SymPlGH.Evaluation.Odd.Record.Expr.id (W.map dualL).reverse))))),
      HEq Ec.2.2 eC → HEq (Rw.ℓ₀ z) ℓ → HEq (Rc.ℓ₀ z) ℓ.2.2.2.2.2.1) :
    RouteStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id far dualL
      nextPort gate couponOutL good stripLen w Rw Rc := by
  obtain ⟨hE1, hE21, hEc1, eC, heC, hEN⟩ := strip_expand_shape (R := (C₀.datum f conj).withMirrors) far dualL
    nextPort gate hE hEc W htab hlen₁ hlen₂
  -- the right outer word is the reversed dual word
  obtain ⟨pre, hpre⟩ := strip_out_suffix hE
  have hp₂ : (portWordAt Wk.ws w₂).map X.letterOf = (W.map dualL).reverse := by
    rw [hE21, ← List.append_assoc] at hpre
    exact ((List.append_inj' hpre ((List.length_reverse ..).trans ((List.length_map ..).trans
      (hlen₂.symm.trans (List.length_map ..).symm)))).2).symm
  refine ⟨W, (portWordAt Wk.ws a).map X.letterOf, Ec.2.1, eC, hu.trans hE1, hv.trans hE21, hcu.trans hEc1, hcv,
    hceN.trans heC, heN.trans hEN, ?_, hm, hgood, htv, fun z hz => ?_⟩
  · have hc : stripChildOf Wk w = CoreVisit.stripChild Wk (CoreVisit.armCR Wk w (.table l a b)
        (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) := by
      unfold stripChildOf
      rw [hn]
    rw [hc]
    simp only [CoreVisit.stripChild, CoreVisit.armCR, CoreVisit.armTL, CoreVisit.armTR, RowVisit.compR,
      RowVisit.tensorL, RowVisit.tensorR, id, permLift, houtP, hp₂, leftLift]
  · obtain ⟨ℓ, hℓ⟩ := exists_labels_heq (hu.trans hE1) (hv.trans hE21) (heN.trans hEN) (Rw.ℓ₀ z)
    refine ⟨ℓ, tuOf z, hℓ, hlab z hz eC ℓ heC hℓ, (htu z hz).trans (hu.trans hE1), ?_, ?_⟩
    · rw [hgh z hz]
      exact outSelL_heq (routeLifted C f conj s) hreaders couponOutL w.row.ρ (hu.trans hE1) (hv.trans hE21)
        (heN.trans hEN) hℓ (tuOf z)
    · have hc : stripChildOf Wk w = CoreVisit.stripChild Wk (CoreVisit.armCR Wk w (.table l a b)
          (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) := by
        unfold stripChildOf
        rw [hn]
      have h₁ : outLenC Wk.ws (CExpr.identity (S := routeSignatureM C₀ f conj) w₁) = W.length := by
        simp [outLenC, hlen₁]
      have h₂ : outLenC Wk.ws Cc = Ec.2.1.length := (outLenC_spec X Wk.ws Cc hEc).symm
      rw [hctv z hz, hc, ← htv z hz]
      simp only [CoreVisit.stripChild, CoreVisit.armCR, RowVisit.compR, CoreVisit.armTL, CoreVisit.armTR,
        (Wk.AL z).den_take, (Wk.AL z).den_drop, h₁, h₂]

end Child

end SymPlGH.Record.Direct
