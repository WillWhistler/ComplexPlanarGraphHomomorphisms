module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripDiagTurns
public import SymPlGH.Evaluation.Odd.Record.StripTurnsSplit

/-!
# The diagonal of a word subdivision from an oracle fitting it

See Lemmas 14.32, 14.36 and 14.37, with Lemma 14.34 (the turns of the oracle at the word nodes).

The length of the word of a word subdivision is the length of its right outer word (`coreStripLen`); a word
subdivision of a core is a strip coupon of a strip label followed by the identities of the outer words around a node
(`coreKind_strip_shapeL`). Where an oracle fits a word subdivision, the labels of its node agree with the turns of the
oracle at its word coordinates, and the turns `k` and `2m - 1 - k` of its strip coupon exist and agree, the diagonal
holds (`RouteStripRows.stripDiag_of_fits`, from `stripDiag_of_coupon` and `oracleTurns_strip_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

section Shape

variable {n : ℕ} {S : CouponSignature n}

/-- **The length of the word of a word subdivision**: the length of its right outer word, `0` at every other node. -/
def coreStripLen (ws : WordProgram) : CExpr S → ℕ
  | .comp (.table _ _ _) (.tensor (.identity _) (.tensor _ (.identity w₂))) => (portWordAt ws w₂).length
  | _ => 0

/-- **A word subdivision of a core is a strip coupon of a strip label followed by the identities of the outer words
around a node.** -/
theorem coreKind_strip_shapeL {localL stripL leafL : ℕ → Bool} {f g : CExpr S}
    (hk : coreKind localL stripL leafL (.comp f g) = .strip) :
    ∃ l a b w₁ Cc w₂, f = .table l a b ∧ g = .tensor (.identity w₁) (.tensor Cc (.identity w₂)) ∧
      stripL l = true := by
  cases f with
  | table l a b =>
      simp only [coreKind] at hk
      split_ifs at hk with h₁ h₂
      unfold isStripC at h₂
      split at h₂
      · rename_i l' a' b' w₁ Cc w₂ heq
        simp only [CExpr.comp.injEq, CExpr.table.injEq] at heq
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := heq
        exact ⟨_, _, _, w₁, Cc, w₂, rfl, rfl, h₂⟩
      · exact absurd h₂ Bool.false_ne_true
  | _ =>
      simp only [coreKind] at hk
      split_ifs at hk

end Shape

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
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' : ℕ}
  {mv : (C.datum f conj).Perms → Equiv.Perm R → TSel readers → TSel readers}
  {N : ℕ} {Wk : CoreWalk (C.datum f conj) (routeSignatureM C₀ f conj) (Equiv.Perm R) d' mv (Fin N → Fin q)}
  {Ev : CoreEval Wk M hsize Λ val}
  {ok : Equiv.Perm R → Fin M.blocks → Prop} {D : (Fin N → Fin q) → Prop} {op : Fin q → Fin q → Fin q → Fin q}

/-- **The diagonal of a word subdivision from an oracle fitting it** (Lemmas 14.32, 14.36 and 14.37): when the node
of the rows is the expansion of the subdivision, the word coordinates of its strip coupon are the reader slots of the
entry, an oracle fits the subdivision at every tuple of the domain, the labels of the node agree with the turns of the
oracle at the word coordinates, and the turns `k` and `2m - 1 - k` of the strip coupon exist and agree (`m` the length
of the word), the diagonal holds on the domain. -/
theorem RouteStripRows.stripDiag_of_fits (hA : TwistLaws (C.datum f conj) A act)
    {far dualL : Fin (2 * names.length) → Fin (2 * names.length)}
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
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (routeSignatureM C₀ f conj).input k →
      (couponOutL ρ k g tu).letters = (routeSignatureM C₀ f conj).output k)
    (hgR : ∀ a Q, readSlots (gate a Q) = []) (hr₁ : ∀ a, readers a ≤ d')
    {X : CompressedExpansion (routeSignatureM C₀ f conj)} {wp : CExpr (routeSignatureM C₀ f conj) → List ℕ}
    {l : ℕ} {a b w₁ w₂ : ℕ × Bool} {Cc : CExpr (routeSignatureM C₀ f conj)}
    {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {ps : List ℕ}
    (hE : CExpr.expandVars X Wk.ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) =
      some (E, ps))
    (hu : Rw.u = E.1) (hv : Rw.v = E.2.1) (heN : HEq Rw.eN E.2.2)
    (hwpT : ∀ e, X.table l (portWordAt Wk.ws a) (portWordAt Wk.ws b) = some e → wp (.table l a b) = readSlots e)
    {R'' : RecordDatum L} (hrT : ∀ a, R''.readerCount a ≤ d') (AZ : (Fin N → Fin q) → SelAlg R'')
    (OZ : ∀ z, ℕ → (AZ z).Sel) (QZ : ∀ z, CExpr (routeSignatureM C₀ f conj) → (AZ z).Sel → Prop)
    (hfit : ∀ z, D z → OracleFits wp (AZ z) (OZ z) (QZ z)
      (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) w.row.off)
    (hy : ∀ z, D z → Agrees Wk.code hr₁ Rw.eN (Rw.ℓ₀ z)
      (wordCoords Wk.ws X wp (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))))
      (oracleTurns hrT (AZ z) (OZ z) (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))
        w.row.off))
    (hpair : ∀ z, D z → ∀ k < stripLen w, ∃ t, (selTurns hrT ((AZ z).den (OZ z w.row.off)))[k]? = some t ∧
      (selTurns hrT ((AZ z).den (OZ z w.row.off)))[2 * stripLen w - 1 - k]? = some t)
    (z : Fin N → Fin q) (hz : D z) :
    stripDiag s hreaders Wk id stripLen w z :=
  RouteStripRows.stripDiag_of_coupon hA h couponLetters hgR hr₁ hE hu hv heN hwpT
    (fun z => oracleTurns hrT (AZ z) (OZ z)
      (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) w.row.off) hy
    (fun z hz => oracleTurns_strip_split hrT (hfit z hz) (hpair z hz)) z hz

end Diag

end SymPlGH.Record.Direct
