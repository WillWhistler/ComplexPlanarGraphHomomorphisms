module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreNativeAll
public import SymPlGH.Evaluation.Odd.Record.LiftedStripDiag

/-!
# The word subdivisions of the cores of the route

Lemma 14.32 (at an outer right block `c` the column `T_c` is nonzero exactly when `t_b` is nonzero, `b = l^(-1)(c)`
for the block map `l` of the letter at its position, and the same holds for the whole word with its block map),
Lemma 14.37 (the enlarged disks), Lemma 14.36 (at a word subdivision, `R_(v,c)` is the union over the visible classes
`H` of `{l^(-1)(c) in H}` and `R_(t,b_H)`), read in the labelled frame of Section 14.

At a word subdivision of a core of the route the support of the row at a column is, on the diagonal of the tuples, the
support of the child at the image of the column under the dual letters of the output, and empty off the diagonal: the
premise `hstrip` of `routeCoreNative` (`routeCore_strip`), with the image of the column `stripColMap` (the forced block
under the dual selections of the output selected word of the probe evaluator, read from the outside in) and the
diagonal `stripDiag` (at every letter the slot of the far letter moved back by the top label of the child agrees with
the slot of the dual letter, the equality of the readings of the far and the dual letter).

The rows of a word subdivision and of its child are related by `RouteStripRows`: the node of the subdivision is the read
gate of its word followed by the identities of its outer words around the node of the child, the labels of the child are
those inside the labels of the subdivision, the child sits at the left lift of the reversed dual word, the output
selected word of the subdivision is read from an input selected word and carries that of the child in its middle, the
output selected word of the probe evaluator is the output selected word at the lifts, and the length of the word is
`stripLen`. The columns of the visits are those reached at their lifts (`ok`), and the line letters are total lines.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

section Defs

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)} {L : ExactFieldPresentation}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {laws : (C.datum f conj).Laws} {q : ℕ}
  {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b}
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' : ℕ} {S' : CouponSignature (2 * names.length)} {H' : Type}
  [Group H'] (s : Letter → Equiv.Perm R) {readers : Fin (2 * names.length) → ℕ}
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
  {mv : (C.datum f conj).Perms → H' → TSel readers → TSel readers}
  {N : ℕ} (Wk : CoreWalk (C.datum f conj) S' H' d' mv (Fin N → Fin q)) (liftOf : H' → Equiv.Perm R)

/-- **The typed output selected word of a visit** at a tuple: the selected word at the typed datum of the output
selected word at the lifts of the probe evaluator, read from the left lift of its letters at the typed lift of the
visit. -/
def tyW (w : CoreVisit.Of Wk) (z : Fin N → Fin q) : SelWord (C.datum f conj) :=
  (routeLifted C f conj s).selWord readers hreaders ((Wk.AL z).den (w.sv z))
    (leftLift (routeLifted C f conj s).σ (TSel.letters ((Wk.AL z).den (w.sv z))) (liftOf w.row.ρ))

/-- **The child of a word subdivision**: at a composite the child read from the tensor product around it, the visit
itself otherwise. -/
def stripChildOf (w : CoreVisit.Of Wk) : CoreVisit.Of Wk :=
  match w.row.node with
  | .comp f g => CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f g)
  | _ => w

/-- **The column of the child of a word subdivision** (Lemma 14.32: `b = l^(-1)(c)`, `l` the block map of the word): the
forced block of the column under the dual selections of the output selected word of the probe evaluator, read from the
outside in, `stripLen` the length of the word. -/
def stripColMap (stripLen : CoreVisit.Of Wk → ℕ) (w : CoreVisit.Of Wk) (z : Fin N → Fin q)
    (col : Fin M.blocks) : Option (Fin M.blocks) :=
  forcedBlock M ((tyW s hreaders Wk liftOf w z).reverse.take (stripLen w)) col

/-- **The diagonal of a word subdivision**: at every letter of the word the reading of the far letter, its slot in the
output selected word of the probe evaluator moved back by the top label of the child, agrees with the reading of the
dual letter. -/
def stripDiag (stripLen : CoreVisit.Of Wk → ℕ) (w : CoreVisit.Of Wk) (z : Fin N → Fin q) : Prop :=
  ∀ x ∈ List.zip ((tyW s hreaders Wk liftOf w z).take (stripLen w))
      ((tyW s hreaders Wk liftOf w z).reverse.take (stripLen w)),
    (((CoreVisit.topOf Wk (stripChildOf Wk w) z)⁻¹ ((C.datum f conj).letterSort x.1.1))
      x.1.2).val = x.2.2.val

/-- At a word subdivision the child read from the tensor product around it is `stripChildOf`. -/
theorem stripChildOf_comp (w : CoreVisit.Of Wk) {f₁ g₁ : SymPlGH.Record.Direct.CExpr S'}
    (hnode : w.row.node = .comp f₁ g₁) :
    stripChildOf Wk w = CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f₁ g₁) := by
  unfold stripChildOf
  rw [hnode]

/-- **The child of a reached word subdivision is reached**: the first arm of a word subdivision is its strip coupon, so
the walk enters the second arm, and the child is read from the tensor product there. -/
theorem stripChild_reached {localL stripL leafL : ℕ → Bool} {carries : Fin S'.coupons → Bool}
    {u₀ w : CoreVisit.Of Wk} (hw : CoreReached Wk leafL carries u₀ w)
    {f₁ g₁ : SymPlGH.Record.Direct.CExpr S'} (hnode : w.row.node = .comp f₁ g₁)
    (hkind : coreKind localL stripL leafL (.comp f₁ g₁) = .strip) :
    CoreReached Wk leafL carries u₀ (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f₁ g₁)) := by
  have hcond : (isLeafC leafL (.comp f₁ g₁) || occReadNode carries f₁ g₁) = false := by
    obtain ⟨l, sw, tw, w₁, C', w₂, rfl, rfl⟩ := coreKind_strip_shape (localL := localL) (stripL := stripL)
      (leafL := leafL) hkind
    simp [isLeafC, occReadNode]
  exact CoreReached.stripChild (WalkVisits.compR hw hnode hcond)

end Defs

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm R) (laws : (C.datum f conj).Laws) {q : ℕ}
  (CL : RecordCodeLegs (C.datum f conj) laws q) (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (K : LoopCaps (C.datum f conj) laws (routeLifted C f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A)
  {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' : ℕ} {S' : CouponSignature (2 * names.length)} {H' : Type}
  [Group H'] {mv : (C.datum f conj).Perms → H' → TSel readers → TSel readers}
  {N : ℕ} (Wk : CoreWalk (C.datum f conj) S' H' d' mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
  (ok : H' → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop) (op : Fin q → Fin q → Fin q → Fin q)
  (liftOf : H' → Equiv.Perm R)

/-- **The rows of a word subdivision of a core of the route and of its child** (Lemma 14.37): the node of the
subdivision is the read gate of its word `W` at the port `Q` followed by the identities of the outer words around
the node of the child; on the domain the labels of the child are those inside the labels of the subdivision, the
output selected word of the subdivision is read from an input selected word of the port and carries the output
selected word of the child after the far selections; the child sits at the left lift of the reversed dual word; the
length of the word is `stripLen`; its letters with their ports satisfy `good`; and the output selected word of the
probe evaluator is the output selected word at the lifts. -/
def RouteStripRows (far dualL : Fin (2 * names.length) → Fin (2 * names.length))
    (nextPort : Fin (2 * names.length) → List (Fin (2 * names.length)) → List (Fin (2 * names.length)))
    (gate : ∀ (a : Fin (2 * names.length)) (Q : List (Fin (2 * names.length))),
      SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) Q ([far a] ++ (nextPort a Q ++ [dualL a])))
    (couponOutL : Equiv.Perm R → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms → TSel readers →
      TSel readers)
    (good : Fin (2 * names.length) → List (Fin (2 * names.length)) → Prop)
    (stripLen : CoreVisit.Of Wk → ℕ) (w : CoreVisit.Of Wk)
    (Rw : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf w)
    (Rc : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf
      (stripChildOf Wk w)) : Prop :=
  ∃ (W Q Y : List (Fin (2 * names.length)))
    (eC : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) (innerPort nextPort W Q) Y),
    Rw.u = Q ∧ Rw.v = W.map far ++ (Y ++ (W.map dualL).reverse) ∧ Rc.u = innerPort nextPort W Q ∧ Rc.v = Y ∧
    HEq Rc.eN eC ∧
    HEq Rw.eN (SymPlGH.Evaluation.Odd.Record.Expr.comp
      (readFold (R := (C₀.datum f conj).withMirrors) far dualL nextPort gate W Q)
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id (W.map far))
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor eC
          (SymPlGH.Evaluation.Odd.Record.Expr.id (W.map dualL).reverse)))) ∧
    liftOf (stripChildOf Wk w).row.ρ =
      leftLift (routeLifted C f conj s).σ (W.map dualL).reverse (liftOf w.row.ρ) ∧
    stripLen w = W.length ∧ GoodWord nextPort good W Q ∧
    (∀ z, D z → (Wk.AL z).den (w.sv z) = Rw.tv z) ∧
    ∀ z, D z → ∃ (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers
        (SymPlGH.Evaluation.Odd.Record.Expr.comp
          (readFold (R := (C₀.datum f conj).withMirrors) far dualL nextPort gate W Q)
          (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id (W.map far))
            (SymPlGH.Evaluation.Odd.Record.Expr.tensor eC
              (SymPlGH.Evaluation.Odd.Record.Expr.id (W.map dualL).reverse)))))
      (tu : TSel readers),
      HEq (Rw.ℓ₀ z) ℓ ∧ HEq (Rc.ℓ₀ z) ℓ.2.2.2.2.2.1 ∧ tu.letters = Q ∧
      Rw.tv z = (routeLifted C f conj s).outSelL readers hreaders couponOutL (liftOf w.row.ρ)
        (SymPlGH.Evaluation.Odd.Record.Expr.comp
          (readFold (R := (C₀.datum f conj).withMirrors) far dualL nextPort gate W Q)
          (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id (W.map far))
            (SymPlGH.Evaluation.Odd.Record.Expr.tensor eC
              (SymPlGH.Evaluation.Odd.Record.Expr.id (W.map dualL).reverse)))) ℓ tu ∧
      Rc.tv z = ((Rw.tv z).drop W.length).take Y.length

/-- **The typed output selected word of a word subdivision** is the selected word at the typed datum of the output
selected word at the lifts of its rows, at the left lift of their output word. -/
theorem RouteStripRows.tyW_eq {far dualL : Fin (2 * names.length) → Fin (2 * names.length)}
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
      nextPort gate couponOutL good stripLen w Rw Rc) (z : Fin N → Fin q) (hz : D z) :
    tyW s hreaders Wk liftOf w z = (routeLifted C f conj s).selWord readers hreaders (Rw.tv z)
      (leftLift (routeLifted C f conj s).σ Rw.v (liftOf w.row.ρ)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hv, -⟩ := h
  unfold tyW
  rw [hv z hz, Rw.htv z]

/-- **The support of a word subdivision of a core of the route** (Lemmas 14.32 and 14.36): at a reached column the
row of the subdivision is nonzero exactly on the diagonal and when the row of the child at the image of the column
under the dual letters is nonzero, that image being reached at the lift of the child. -/
theorem routeStrip_entryNZ_iff (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws)
    (hR : TwistsReaders A (routeLifted C f conj s) readers hreaders)
    {dual : Fin (2 * names.length) → Fin (2 * names.length)} (hL : (routeLifted C f conj s).TotalLines M dual)
    (far dualL : Fin (2 * names.length) → Fin (2 * names.length))
    (nextPort : Fin (2 * names.length) → List (Fin (2 * names.length)) → List (Fin (2 * names.length)))
    (gate : ∀ (a : Fin (2 * names.length)) (Q : List (Fin (2 * names.length))),
      SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) Q ([far a] ++ (nextPort a Q ++ [dualL a])))
    (gl : ∀ a Q, SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers (gate a Q))
    (couponOutL : Equiv.Perm R → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms → TSel readers →
      TSel readers)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (routeSignatureM C₀ f conj).input k →
      (couponOutL ρ k g tu).letters = (routeSignatureM C₀ f conj).output k)
    (hgl : ∀ ρ a Q, (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim (routeLifted C f conj s).σ
      ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers ρ (gate a Q) (gl a Q))
    (hgate : ∀ ρ a Q ℓg, (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim
      (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers ρ
        (gate a Q) ℓg →
      (routeLifted C f conj s).unitL laws (routeMatM C₀ f conj) A readers hreaders ρ (gate a Q) ℓg =
        (routeLifted C f conj s).unitL laws (routeMatM C₀ f conj) A readers hreaders ρ (gate a Q) (gl a Q))
    (htop : ∀ ρ a Q ℓg, (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim
      (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers ρ
        (gate a Q) ℓg → SymPlGH.Evaluation.Odd.Record.Expr.top (gate a Q) ℓg = 1)
    (good : Fin (2 * names.length) → List (Fin (2 * names.length)) → Prop)
    (hB : ∀ (ρ : Equiv.Perm R) (a : Fin (2 * names.length)) (Q : List (Fin (2 * names.length))), good a Q →
      ∀ (ℓg : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers (gate a Q)),
      (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim (routeLifted C f conj s).σ
        ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers ρ (gate a Q) ℓg →
      ∀ (lin : Equiv.Perm R) (h : (C.datum f conj).Perms) (s' : Equiv.Perm R) (i : Fin (readers (far a)))
        (j : Fin (readers (dualL a))),
      (i.val = j.val → ∀ G : M.PRow,
        (∀ r o q', G ⟨(routeLifted C f conj s).word ([far a] ++ (nextPort a Q ++ [dualL a]))
          (leftLift (routeLifted C f conj s).σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ), r⟩ o q' ≠ 0 →
          ∃ σ : SelWord (C.datum f conj), r.1.1 = (routeLifted C f conj s).selWord readers hreaders [⟨far a, i⟩]
            (leftLift (routeLifted C f conj s).σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ) ++
            (σ ++ (routeLifted C f conj s).selWord readers hreaders [⟨dualL a, j⟩]
              (leftLift (routeLifted C f conj s).σ [dualL a] ρ))) →
        M.compP ((routeLifted C f conj s).word ([far a] ++ (nextPort a Q ++ [dualL a]))
          (leftLift (routeLifted C f conj s).σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ))
          (ML.lmatM ((routeLifted C f conj s).typedVal laws (routeMatM C₀ f conj) A readers hreaders lin ρ (gate a Q)
            ℓg h s')) G = 0 →
        ∀ r o q', G ⟨(routeLifted C f conj s).word ([far a] ++ (nextPort a Q ++ [dualL a]))
          (leftLift (routeLifted C f conj s).σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ), r⟩ o q' = 0) ∧
      (i.val ≠ j.val → ∀ G : M.PRow,
        (∀ r o q', G ⟨(routeLifted C f conj s).word ([far a] ++ (nextPort a Q ++ [dualL a]))
          (leftLift (routeLifted C f conj s).σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ), r⟩ o q' ≠ 0 →
          ∃ σ : SelWord (C.datum f conj), r.1.1 = (routeLifted C f conj s).selWord readers hreaders [⟨far a, i⟩]
            (leftLift (routeLifted C f conj s).σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ) ++
            (σ ++ (routeLifted C f conj s).selWord readers hreaders [⟨dualL a, j⟩]
              (leftLift (routeLifted C f conj s).σ [dualL a] ρ))) →
        M.compP ((routeLifted C f conj s).word ([far a] ++ (nextPort a Q ++ [dualL a]))
          (leftLift (routeLifted C f conj s).σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ))
          (ML.lmatM ((routeLifted C f conj s).typedVal laws (routeMatM C₀ f conj) A readers hreaders lin ρ (gate a Q)
            ℓg h s')) G = 0))
    (stripLen : CoreVisit.Of Wk → ℕ)
    (hokR : ∀ ρ' c, ok ρ' c ↔ (routeLifted C f conj s).Reached M (liftOf ρ') c)
    (w : CoreVisit.Of Wk) {f₁ g₁ : SymPlGH.Record.Direct.CExpr S'} (hnode : w.row.node = .comp f₁ g₁)
    (Rw : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf w)
    (Rc : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf
      (stripChildOf Wk w))
    (hS : RouteStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf far dualL
      nextPort gate couponOutL good stripLen w Rw Rc)
    (col : Fin M.blocks) (z : Fin N → Fin q) :
    CoreVisit.entryNZ Wk Ev ok D w col z ↔ D z ∧ stripDiag s hreaders Wk liftOf stripLen w z ∧
      ∃ b, stripColMap s hreaders Wk liftOf stripLen w z col = some b ∧
        CoreVisit.entryNZ Wk Ev ok D (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f₁ g₁)) b z := by
  rw [← stripChildOf_comp Wk w hnode, entryNZ_iff_row Wk Ev ok D w col _ (Rw.hrep col)]
  have hrowC := fun b => entryNZ_iff_row Wk Ev ok D (stripChildOf Wk w) b _ (Rc.hrep b) z
  simp only [hrowC]
  by_cases hz : D z
  swap
  · constructor
    · rintro ⟨-, hz', -⟩
      exact absurd hz' hz
    · rintro ⟨hz', -⟩
      exact absurd hz' hz
  have hty := RouteStripRows.tyW_eq (h := hS) (z := z) (hz := hz)
  obtain ⟨W, Q, Y, eC, hu, hv, hcu, hcv, heC, heN, hlift, hlen, hgood, hsvw, hlab⟩ := hS
  unfold stripDiag stripColMap
  rw [hlen, hty]
  simp only [hokR]
  rcases Rw with ⟨uw, vw, eNw, sTw, νw, hνw, tvw, htvw, ℓw, hconsw, hcommw, hreadsw, hlw, hrepw, htopw, htopcw,
    htwcw⟩
  rcases Rc with ⟨uc, vc, eNc, sTc, νc, hνc, tvc, htvc, ℓc, hconsc, hcommc, hreadsc, hlc, hrepc, htopc, htopcc,
    htwcc⟩
  dsimp only at hu hv hcu hcv heC heN hlab ⊢
  subst uw vw uc vc
  have heN' := eq_of_heq heN
  have heC' := eq_of_heq heC
  subst eNw eNc
  obtain ⟨ℓ, tu, hℓw, hℓc, htu, htvwz, htvcz⟩ := hlab z hz
  have hℓw' : ℓw z = ℓ := eq_of_heq hℓw
  have hℓc' : ℓc z = ℓ.2.2.2.2.2.1 := eq_of_heq hℓc
  rw [htopc z hz, hℓw', hℓc']
  have hcz := hconsw z hz
  rw [hℓw'] at hcz
  have key := (routeLifted C f conj s).reached_mrow_readStrip_iff (R₀ := (C₀.datum f conj).withMirrors)
    (mat := routeMatM C₀ f conj) laws ML far dualL nextPort gate gl couponOutL hA hT
    hR hL couponLetters hgl hgate htop good hB W Q hgood eC (liftOf w.row.ρ) (liftOf (stripChildOf Wk w).row.ρ)
    hlift ℓ hcz tu htu (tvw z) htvwz (htvw z) (hlw z hz)
    (leftLift (routeLifted C f conj s).σ Q (liftOf w.row.ρ) * sTw) (w.tw z) sTw
    ((routeLifted C f conj s).letters_selWord readers hreaders (tvw z) _ (htvw z)) (tvc z) htvcz
    (leftLift (routeLifted C f conj s).σ (innerPort nextPort W Q) (liftOf (stripChildOf Wk w).row.ρ) * sTc)
    ((stripChildOf Wk w).tw z) sTc
    ((routeLifted C f conj s).letters_selWord readers hreaders (tvc z) _ (htvc z)) col
  constructor
  · rintro ⟨hr, -, hX⟩
    obtain ⟨hdg, b, hb, hrb, hXC⟩ := key.mp ⟨hr, hX⟩
    exact ⟨hz, hdg, b, hb, hrb, hz, hXC⟩
  · rintro ⟨-, hdg, b, hb, hrb, -, hXC⟩
    obtain ⟨hr, hX⟩ := key.mpr ⟨hdg, b, hb, hrb, hXC⟩
    exact ⟨hr, hz, hX⟩

/-- **The identity of the word subdivisions of the cores of the route** (Lemmas 14.32 and 14.36; the premise
`hstrip` of `routeCoreNative`): at every reached word subdivision and every column the support of the row is, on the
diagonal `stripDiag`, the support of the child at the image `stripColMap` of the column, and empty off the diagonal,
when the rows of the reached visits are related to those of their children by `RouteStripRows`. -/
theorem routeCore_strip (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws)
    (hR : TwistsReaders A (routeLifted C f conj s) readers hreaders)
    {dual : Fin (2 * names.length) → Fin (2 * names.length)} (hL : (routeLifted C f conj s).TotalLines M dual)
    (far dualL : Fin (2 * names.length) → Fin (2 * names.length))
    (nextPort : Fin (2 * names.length) → List (Fin (2 * names.length)) → List (Fin (2 * names.length)))
    (gate : ∀ (a : Fin (2 * names.length)) (Q : List (Fin (2 * names.length))),
      SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) Q ([far a] ++ (nextPort a Q ++ [dualL a])))
    (gl : ∀ a Q, SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers (gate a Q))
    (couponOutL : Equiv.Perm R → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms → TSel readers →
      TSel readers)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (routeSignatureM C₀ f conj).input k →
      (couponOutL ρ k g tu).letters = (routeSignatureM C₀ f conj).output k)
    (hgl : ∀ ρ a Q, (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim (routeLifted C f conj s).σ
      ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers ρ (gate a Q) (gl a Q))
    (hgate : ∀ ρ a Q ℓg, (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim
      (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers ρ
        (gate a Q) ℓg →
      (routeLifted C f conj s).unitL laws (routeMatM C₀ f conj) A readers hreaders ρ (gate a Q) ℓg =
        (routeLifted C f conj s).unitL laws (routeMatM C₀ f conj) A readers hreaders ρ (gate a Q) (gl a Q))
    (htop : ∀ ρ a Q ℓg, (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim
      (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers ρ
        (gate a Q) ℓg → SymPlGH.Evaluation.Odd.Record.Expr.top (gate a Q) ℓg = 1)
    (good : Fin (2 * names.length) → List (Fin (2 * names.length)) → Prop)
    (hB : ∀ (ρ : Equiv.Perm R) (a : Fin (2 * names.length)) (Q : List (Fin (2 * names.length))), good a Q →
      ∀ (ℓg : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers (gate a Q)),
      (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim (routeLifted C f conj s).σ
        ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers ρ (gate a Q) ℓg →
      ∀ (lin : Equiv.Perm R) (h : (C.datum f conj).Perms) (s' : Equiv.Perm R) (i : Fin (readers (far a)))
        (j : Fin (readers (dualL a))),
      (i.val = j.val → ∀ G : M.PRow,
        (∀ r o q', G ⟨(routeLifted C f conj s).word ([far a] ++ (nextPort a Q ++ [dualL a]))
          (leftLift (routeLifted C f conj s).σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ), r⟩ o q' ≠ 0 →
          ∃ σ : SelWord (C.datum f conj), r.1.1 = (routeLifted C f conj s).selWord readers hreaders [⟨far a, i⟩]
            (leftLift (routeLifted C f conj s).σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ) ++
            (σ ++ (routeLifted C f conj s).selWord readers hreaders [⟨dualL a, j⟩]
              (leftLift (routeLifted C f conj s).σ [dualL a] ρ))) →
        M.compP ((routeLifted C f conj s).word ([far a] ++ (nextPort a Q ++ [dualL a]))
          (leftLift (routeLifted C f conj s).σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ))
          (ML.lmatM ((routeLifted C f conj s).typedVal laws (routeMatM C₀ f conj) A readers hreaders lin ρ (gate a Q)
            ℓg h s')) G = 0 →
        ∀ r o q', G ⟨(routeLifted C f conj s).word ([far a] ++ (nextPort a Q ++ [dualL a]))
          (leftLift (routeLifted C f conj s).σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ), r⟩ o q' = 0) ∧
      (i.val ≠ j.val → ∀ G : M.PRow,
        (∀ r o q', G ⟨(routeLifted C f conj s).word ([far a] ++ (nextPort a Q ++ [dualL a]))
          (leftLift (routeLifted C f conj s).σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ), r⟩ o q' ≠ 0 →
          ∃ σ : SelWord (C.datum f conj), r.1.1 = (routeLifted C f conj s).selWord readers hreaders [⟨far a, i⟩]
            (leftLift (routeLifted C f conj s).σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ) ++
            (σ ++ (routeLifted C f conj s).selWord readers hreaders [⟨dualL a, j⟩]
              (leftLift (routeLifted C f conj s).σ [dualL a] ρ))) →
        M.compP ((routeLifted C f conj s).word ([far a] ++ (nextPort a Q ++ [dualL a]))
          (leftLift (routeLifted C f conj s).σ ([far a] ++ (nextPort a Q ++ [dualL a])) ρ))
          (ML.lmatM ((routeLifted C f conj s).typedVal laws (routeMatM C₀ f conj) A readers hreaders lin ρ (gate a Q)
            ℓg h s')) G = 0))
    (stripLen : CoreVisit.Of Wk → ℕ)
    (hokR : ∀ ρ' c, ok ρ' c ↔ (routeLifted C f conj s).Reached M (liftOf ρ') c)
    {localL stripL leafL : ℕ → Bool} {carries : Fin S'.coupons → Bool} {u₀ : CoreVisit.Of Wk}
    (rows : ∀ w, CoreReachedE Wk localL stripL leafL carries u₀ w →
      RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf w)
    (hchildS : ∀ w f₁ g₁, CoreReached Wk leafL carries u₀ w → w.row.node = .comp f₁ g₁ →
      coreKind localL stripL leafL (.comp f₁ g₁) = .strip →
        CoreEntryKind localL stripL leafL (stripChildOf Wk w).row.node)
    (hshape : ∀ w f₁ g₁ (hw : CoreReachedE Wk localL stripL leafL carries u₀ w)
      (hc : CoreReachedE Wk localL stripL leafL carries u₀ (stripChildOf Wk w)), w.row.node = .comp f₁ g₁ →
      coreKind localL stripL leafL (.comp f₁ g₁) = .strip →
      RouteStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf far dualL
        nextPort gate couponOutL good stripLen w (rows w hw) (rows _ hc)) :
    ∀ w f₁ g₁, CoreReached Wk leafL carries u₀ w → w.row.node = .comp f₁ g₁ →
      coreKind localL stripL leafL (.comp f₁ g₁) = .strip → ∀ col z,
        CoreVisit.entryNZ Wk Ev ok D w col z ↔ D z ∧ stripDiag s hreaders Wk liftOf stripLen w z ∧
          ∃ b, stripColMap s hreaders Wk liftOf stripLen w z col = some b ∧
            CoreVisit.entryNZ Wk Ev ok D (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f₁ g₁)) b
              z := by
  intro w f₁ g₁ hw hnode hkind col z
  have hc : CoreReached Wk leafL carries u₀ (stripChildOf Wk w) := by
    rw [stripChildOf_comp Wk w hnode]
    exact stripChild_reached Wk hw hnode hkind
  have hwE : CoreReachedE Wk localL stripL leafL carries u₀ w :=
    ⟨hw, Or.inr (Or.inr (Or.inl (by rw [hnode]; exact hkind)))⟩
  have hcE : CoreReachedE Wk localL stripL leafL carries u₀ (stripChildOf Wk w) :=
    ⟨hc, hchildS w f₁ g₁ hw hnode hkind⟩
  exact routeStrip_entryNZ_iff C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf hA
    hT hR hL far dualL nextPort gate gl couponOutL couponLetters hgl hgate htop good hB stripLen hokR w hnode
    (rows w hwE) (rows _ hcE) (hshape w f₁ g₁ hwE hcE hnode hkind) col z

end SymPlGH.Record.Direct
