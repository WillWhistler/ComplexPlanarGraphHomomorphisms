module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripWordMap
public import SymPlGH.Evaluation.Odd.Record.WordClassesRestrict

/-!
# The image of a reached column under a word subdivision is reached at its child

See Lemmas 14.32 and 14.36 (a change of column at a tensor, a bend or a strip runs through an old word), at the lifts
of Lemmas 13.25 and 13.27.

The image of a column under the dual letters of a word subdivision is the block map of the dual suffix of its typed
output selected word (`stripColMap_eq_leftOf_drop`); that suffix is read at the left lift of the reversed dual word,
where the child sits, and its letters are line letters. A block carried by a selected word of line letters from a
reached block is reached (`LiftedLetters.Reached.append`), so the image of a reached column is reached at the lift of
the child (`RouteStripRows.stripColMap_reached`) and has a visible class of the reached pairs
(`RouteStripRows.stripColMap_classOf`): the class coverage of the word tables of the strips.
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
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' : ℕ} {S' : CouponSignature (2 * names.length)}
  {mv : (C.datum f conj).Perms → Equiv.Perm R → TSel readers → TSel readers}
  {N : ℕ} {Wk : CoreWalk (C.datum f conj) S' (Equiv.Perm R) d' mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val}
  {ok : Equiv.Perm R → Fin M.blocks → Prop} {D : (Fin N → Fin q) → Prop} {op : Fin q → Fin q → Fin q → Fin q}

/-- **The image of a reached column under a word subdivision is reached at its child** (Lemmas 14.32 and 14.36). -/
theorem RouteStripRows.stripColMap_reached {far dualL : Fin (2 * names.length) → Fin (2 * names.length)}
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
    (h : RouteStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id far dualL
      nextPort gate couponOutL good stripLen w Rw Rc)
    {col b' : Fin M.blocks} (hcol : (routeLifted C f conj s).Reached M w.row.ρ col) (z : Fin N → Fin q) (hz : D z)
    (hb : stripColMap (M := M) s hreaders Wk id stripLen w z col = some b') :
    (routeLifted C f conj s).Reached M (stripChildOf Wk w).row.ρ b' := by
  have hty := RouteStripRows.tyW_eq C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id h z hz
  have hlines := Rw.hl z hz
  simp only [id] at hlines
  obtain ⟨W, Q, Y, eC, -, hvw, -, -, -, -, hlift, hlen, -⟩ := h
  rw [stripColMap_eq_leftOf_drop, hty, length_selWord_eq, LiftedLetters.selWord_drop] at hb
  set k := (Rw.tv z).length - stripLen w with hk
  have htvl : TSel.letters (Rw.tv z) = Rw.v := Rw.htv z
  have hlenv : (Rw.tv z).length = 2 * W.length + Y.length := by
    have := congrArg List.length htvl
    simp only [TSel.letters, List.length_map] at this
    rw [this, hvw]
    simp
    omega
  have hsplit : TSel.letters ((Rw.tv z).take k) ++ TSel.letters ((Rw.tv z).drop k) = Rw.v := by
    rw [← htvl, TSel.letters, TSel.letters, TSel.letters, ← List.map_append, List.take_append_drop]
  have hdrop : TSel.letters ((Rw.tv z).drop k) = (W.map dualL).reverse := by
    have e : TSel.letters ((Rw.tv z).take k) ++ TSel.letters ((Rw.tv z).drop k) =
        (W.map far ++ Y) ++ (W.map dualL).reverse := by
      rw [hsplit, hvw, List.append_assoc]
    refine (List.append_inj' e ?_).2
    simp only [TSel.letters, List.length_map, List.length_drop, List.length_reverse]
    omega
  have hl : wordPerm (routeLifted C f conj s).σ (TSel.letters ((Rw.tv z).take k)) *
      leftLift (routeLifted C f conj s).σ Rw.v w.row.ρ =
      leftLift (routeLifted C f conj s).σ (W.map dualL).reverse w.row.ρ := by
    rw [← hsplit, hdrop]
    simp only [leftLift, wordPerm_append, mul_inv_rev]
    group
  simp only [id] at hb
  rw [hl] at hb
  have hlet := LiftedLetters.letters_selWord (routeLifted C f conj s) readers hreaders ((Rw.tv z).drop k)
    (leftLift (routeLifted C f conj s).σ (W.map dualL).reverse w.row.ρ) hdrop
  obtain ⟨pos, hpos⟩ := exists_selectedAt _ _ hlet
  have hlw : ∀ x ∈ (routeLifted C f conj s).word (W.map dualL).reverse
      (leftLift (routeLifted C f conj s).σ (W.map dualL).reverse w.row.ρ), M.isLine x := by
    intro x hx
    rw [← hlet] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    refine hlines y ?_
    rw [← List.take_append_drop k ((routeLifted C f conj s).selWord readers hreaders (Rw.tv z)
      (leftLift (routeLifted C f conj s).σ Rw.v w.row.ρ)), LiftedLetters.selWord_drop, hl]
    exact List.mem_append_right _ hy
  have hreach := LiftedLetters.Reached.append hcol _ pos hlw (by rw [hpos]; exact hb)
  have hl' : (stripChildOf Wk w).row.ρ =
      leftLift (routeLifted C f conj s).σ (W.map dualL).reverse w.row.ρ := hlift
  rw [hl']
  exact hreach


/-- **The image of a reached column under a word subdivision has a visible class of the reached pairs at its child**
(Section 12): the class coverage of the word tables of the strips. -/
theorem RouteStripRows.stripColMap_classOf (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws) {dual : Fin (2 * names.length) → Fin (2 * names.length)}
    (hL : (routeLifted C f conj s).TotalLines M dual) {far dualL : Fin (2 * names.length) → Fin (2 * names.length)}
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
    (h : RouteStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id far dualL
      nextPort gate couponOutL good stripLen w Rw Rc)
    {col b' : Fin M.blocks} (hcol : (routeLifted C f conj s).Reached M w.row.ρ col) (z : Fin N → Fin q) (hz : D z)
    (hb : stripColMap (M := M) s hreaders Wk id stripLen w z col = some b') :
    ((K.visibleReached readers hreaders M hA hT hL).classOf (stripChildOf Wk w).row.ρ b').isSome :=
  LoopCaps.visibleReached_classOf_isSome K readers hreaders M hA hT hL (h.stripColMap_reached hcol z hz hb)

end Child

end SymPlGH.Record.Direct
