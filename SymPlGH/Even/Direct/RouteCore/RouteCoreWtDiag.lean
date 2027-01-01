module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreNativeLeaf
public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtReadings

/-!
# The diagonal of a word subdivision of a core of the route as the agreement of the codes of its readers

Lemmas 14.34, 14.36 and 14.37, read in the labelled frame of
Section 14.

At a word subdivision of a core of the route, the far slot of every letter of the output moved back by the top label of
the child is the code of the reader of the far letter, and the dual slot is the code of the reader of the dual letter
(`RouteStripRows.readLabels_tuple`). So the diagonal `stripDiag` holds at a tuple of the domain exactly when, at every
letter, the codes of the two readers agree in a code list with which the labels of the node agree at given places
(`RouteStripRows.stripDiag_iff`): the input `hdg` of `coreWtKeyFacts_of_readings`. At the route the reader slots of a
word subdivision are word coordinates of its strip coupon, and the code list is the list of the turns of the oracle.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

section Diag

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
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' : ℕ} {S' : CouponSignature (2 * names.length)} {H' : Type}
  [Group H'] {mv : (C.datum f conj).Perms → H' → TSel readers → TSel readers}
  {N : ℕ} {Wk : CoreWalk (C.datum f conj) S' H' d' mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val}
  {ok : H' → Fin M.blocks → Prop} {D : (Fin N → Fin q) → Prop} {op : Fin q → Fin q → Fin q → Fin q}
  {liftOf : H' → Equiv.Perm R}

/-- **The diagonal of a word subdivision is the agreement of the codes of its readers**
(Lemmas 14.34, 14.36 and 14.37): when the labels of the node agree with a code list `yv z` at the places `ps`, and
the readers of the `k`-th far and dual letter are at the places `ps[farIdx k]` and `ps[dualIdx k]`, the diagonal
holds at a tuple of the domain exactly when at every letter the two codes agree. -/
theorem RouteStripRows.stripDiag_iff (hA : TwistLaws (C.datum f conj) A act)
    {far dualL : Fin (2 * names.length) → Fin (2 * names.length)}
    {nextPort : Fin (2 * names.length) → List (Fin (2 * names.length)) → List (Fin (2 * names.length))}
    {gate : ∀ (a : Fin (2 * names.length)) (Q : List (Fin (2 * names.length))),
      SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    {couponOutL : Equiv.Perm R → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms → TSel readers →
      TSel readers}
    {good : Fin (2 * names.length) → List (Fin (2 * names.length)) → Prop}
    {stripLen : CoreVisit.Of Wk → ℕ} {w : CoreVisit.Of Wk}
    {Rw : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf w}
    {Rc : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf
      (stripChildOf Wk w)}
    (h : RouteStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf far dualL
      nextPort gate couponOutL good stripLen w Rw Rc)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (routeSignatureM C₀ f conj).input k →
      (couponOutL ρ k g tu).letters = (routeSignatureM C₀ f conj).output k)
    (hgR : ∀ a Q, readSlots (gate a Q) = []) (hr₁ : ∀ a, readers a ≤ d') (ps : List ℕ) (farIdx dualIdx : ℕ → ℕ)
    (yv : (Fin N → Fin q) → List (Fin d')) (hy : ∀ z, D z → Agrees Wk.code hr₁ Rw.eN (Rw.ℓ₀ z) ps (yv z))
    (hi : ∀ k < stripLen w, ps[farIdx k]? = some (stripFarPos Rw.eN k))
    (hj : ∀ k < stripLen w, ps[dualIdx k]? = some (stripDualPos Rw.eN (stripLen w) k))
    (z : Fin N → Fin q) (hz : D z) :
    stripDiag s hreaders Wk liftOf stripLen w z ↔
      ∀ k < stripLen w, (yv z).getD (farIdx k) (Wk.code 1) = (yv z).getD (dualIdx k) (Wk.code 1) := by
  have per : ∀ k < stripLen w, ∃ x y, ((tyW s hreaders Wk liftOf w z).take (stripLen w))[k]? = some x ∧
      ((tyW s hreaders Wk liftOf w z).reverse.take (stripLen w))[k]? = some y ∧
      ((((CoreVisit.topOf Wk (stripChildOf Wk w) z)⁻¹ ((C.datum f conj).letterSort x.1)) x.2).val = y.2.val ↔
        (yv z).getD (farIdx k) (Wk.code 1) = (yv z).getD (dualIdx k) (Wk.code 1)) := by
    intro k hk
    obtain ⟨x, y, t, t', h₁, h₂, h₃, h₄, h₅, h₆⟩ := RouteStripRows.readLabels_tuple hA h couponLetters hgR Wk.code
      hr₁ z hz k hk ps (yv z) (hy z hz) (hi k hk) (hj k hk)
    have e₁ : (yv z).getD (farIdx k) (Wk.code 1) = t := by
      rw [List.getD_eq_getElem?_getD, h₃, Option.getD_some]
    have e₂ : (yv z).getD (dualIdx k) (Wk.code 1) = t' := by
      rw [List.getD_eq_getElem?_getD, h₄, Option.getD_some]
    refine ⟨x, y, h₁, h₂, ?_⟩
    rw [h₅, h₆, e₁, e₂]
    exact Fin.val_inj
  unfold stripDiag
  constructor
  · intro hall k hk
    obtain ⟨x, y, h₁, h₂, he⟩ := per k hk
    exact he.mp (hall (x, y) (List.mem_iff_getElem?.mpr ⟨k, List.getElem?_zip_eq_some.mpr ⟨h₁, h₂⟩⟩))
  · intro hall p hp
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨hk₁, hk₂⟩ := List.getElem?_zip_eq_some.mp hk
    have hlt : k < stripLen w := by
      have := (List.getElem?_eq_some_iff.mp hk₁).1
      rw [List.length_take] at this
      omega
    obtain ⟨x, y, h₁, h₂, he⟩ := per k hlt
    have ex : p.1 = x := Option.some.inj (hk₁.symm.trans h₁)
    have ey : p.2 = y := Option.some.inj (hk₂.symm.trans h₂)
    rw [ex, ey]
    exact he.mpr (hall k hlt)

/-- **The diagonal of a word subdivision holds where the codes of its readers are paired** (Lemmas 14.36 and 14.37):
when the labels of the node agree with a code list `yv z` at the places `ps`, the reader of the `k`-th far letter is
at the place `ps[k]`, that of the `k`-th dual letter from the outside at `ps[2m - 1 - k]` (`m` the length of the
word), and the codes of the list at `k` and `2m - 1 - k` agree, the diagonal holds. At the route the
code list is the list of the turns of
the oracle, paired at the strip gates. -/
theorem RouteStripRows.stripDiag_of_turns (hA : TwistLaws (C.datum f conj) A act)
    {far dualL : Fin (2 * names.length) → Fin (2 * names.length)}
    {nextPort : Fin (2 * names.length) → List (Fin (2 * names.length)) → List (Fin (2 * names.length))}
    {gate : ∀ (a : Fin (2 * names.length)) (Q : List (Fin (2 * names.length))),
      SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    {couponOutL : Equiv.Perm R → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms → TSel readers →
      TSel readers}
    {good : Fin (2 * names.length) → List (Fin (2 * names.length)) → Prop}
    {stripLen : CoreVisit.Of Wk → ℕ} {w : CoreVisit.Of Wk}
    {Rw : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf w}
    {Rc : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf
      (stripChildOf Wk w)}
    (h : RouteStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf far dualL
      nextPort gate couponOutL good stripLen w Rw Rc)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (routeSignatureM C₀ f conj).input k →
      (couponOutL ρ k g tu).letters = (routeSignatureM C₀ f conj).output k)
    (hgR : ∀ a Q, readSlots (gate a Q) = []) (hr₁ : ∀ a, readers a ≤ d') (ps : List ℕ)
    (yv : (Fin N → Fin q) → List (Fin d')) (hy : ∀ z, D z → Agrees Wk.code hr₁ Rw.eN (Rw.ℓ₀ z) ps (yv z))
    (hi : ∀ k < stripLen w, ps[k]? = some (stripFarPos Rw.eN k))
    (hj : ∀ k < stripLen w, ps[2 * stripLen w - 1 - k]? = some (stripDualPos Rw.eN (stripLen w) k))
    (hpair : ∀ z, D z → ∀ k < stripLen w, (yv z)[k]? = (yv z)[2 * stripLen w - 1 - k]?)
    (z : Fin N → Fin q) (hz : D z) :
    stripDiag s hreaders Wk liftOf stripLen w z := by
  refine (RouteStripRows.stripDiag_iff hA h couponLetters hgR hr₁ ps id (fun k => 2 * stripLen w - 1 - k) yv hy hi hj
    z hz).mpr fun k hk => ?_
  simp only [id, List.getD_eq_getElem?_getD, hpair z hz k hk]

end Diag

end SymPlGH.Record.Direct
