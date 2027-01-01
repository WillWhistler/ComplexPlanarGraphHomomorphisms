module

public import SymPlGH.Even.Direct.Route.RouteSupportWalk
public import SymPlGH.Even.Direct.Route.RouteVisitLeafOut
public import SymPlGH.Even.Direct.TermCombRoot

/-!
# The reader layers of the leaves of the walk of a text of the route

Lemmas 14.36 and 14.37, read in the labelled frame of Lemmas 14.24 and 14.35.

At every leaf reached from the root of the walk of the text at a context, read on the tuples of the record through the
cast of their coordinates, the codes of the reader layers of its input selection and of the output of its handle at
that selection, typed from the left lifts of its input and output words, combine under the operation
(`routeTerm_readsCombine`, from `routeVisit_posCodeIn` and `routeVisit_posCodeLeafOut` at the walk of the text). This is
the hypothesis `hposV'` of `readsCombine_visits_recast` at the walk of the route.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity.Structured

section Walk

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws) {q : ℕ}
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  (hq : (C.datum f conj).slotWidth ≤ q) {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d)
  (hrd : ∀ a, (C.datum f conj).readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (M : MoritaLines (C.datum f conj) laws)
  (τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t)))
  (X : CompressedExpansion (C₀.datum f conj).signature) (Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj))
  (Φ : Finset (C.datum f conj).sorts) (words : List GroupWordNode) (op : Fin q → Fin q → Fin q → Fin q)
  (hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op)
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (carries : Fin (C₀.datum f conj).signature.coupons → Bool) (island : CExpr (C₀.datum f conj).signature → Bool)
  {Context : Type} (arity : Context → ℕ)
  (RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island)
  (harity : ∀ x, arity x = ∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq (RW x).e₀
    (CExpr.selectOf X (RW x).ws (RW x).hE) j)



set_option hygiene false in
/-- The cast of a context. -/
local notation "𝕔" x => routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The selection algebras at the cast tuples of a context. -/
local notation "𝔸" x => routeAL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The output handles at the cast tuples of a context. -/
local notation "ℍ" x => routeHoutL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The oracle at the cast tuples of a context. -/
local notation "𝕆" x => routeO C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝔻" x => RouteD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The root at the cast tuples of a context. -/
local notation "ℝ" x => routeWalkRoot C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
  hop couponOutL carries island arity RW harity x

variable (hpos : ∀ a, 0 < readers a) (hcount : ∀ x, 0 < (C.datum f conj).readerCount x)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (hΦall : ∀ x, (C.datum f conj).letterSort x ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)
  (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
    (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k)
  (hact1 : ∀ t, act t 1 = 1)

include hcount hτ hΦall hτΦ couponLetters hact1 in
/-- **The reader layers of the leaves of the walk of the text combine** (for Lemma 12.4): a leaf
reached from the root at the cast tuples is a leaf reached at the tuples of the text (`RowVisitsAt.exists_comap`),
whose input selection and the output of whose handle there have the letters of its input and output words at positions
whose codes combine (`routeVisit_posCodeIn`, `routeVisit_posCodeLeafOut`), read through the cast. -/
theorem routeTerm_readsCombine (S : CouponSignature (C₀.datum f conj).letters) :
    ∀ x (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q)
      (fun z => ((𝔸 x) z).Sel) d) (q' : ℕ),
      RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v q' →
        IsLeafC v.node → ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps : List ℕ},
          CExpr.expandVars X (RW x).ws v.node = some (E, ps) →
          ReadsCombine (routeLiftedU C f conj s C₀) S hreaders hpos hq op (𝔻 x) (fun z => ((𝔸 x) z).den (v.σ z)) E.1
              (leftLift (routeLiftedU C f conj s C₀).σ E.1 v.ρ) ∧
            ReadsCombine (routeLiftedU C f conj s C₀) S hreaders hpos hq op (𝔻 x)
              (fun z => ((𝔸 x) z).den ((ℍ x) z v.node (v.y z) v.off v.ρ (v.σ z))) E.2.1
              (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v.ρ) := by
  intro x v q' hv hlf E ps hE
  obtain ⟨v₁, hv₁, rfl⟩ := RowVisitsAt.exists_comap (𝕔 x) hv
  have hin := (routeVisit_posCodeIn (T := routeLiftedU C f conj s C₀) (laws := laws) (M := M)
      (mat := routeMat C₀ f conj) (A := A) (act := act) (hreaders := hreaders) (hpos := hpos) (hcount := hcount)
      (hq := hq) (code := code) (hr := hrd) (hrL := hrL) (hτ := hτ) (X := X) (ws := (RW x).ws) (wp := (RW x).wp)
      (Asel := Asel) (inProgram := (RW x).inProgram) (outP := (RW x).outP) (hinP := (RW x).hinP) (houtP := (RW x).houtP)
      (hE := (RW x).hE) (Φ := Φ) (π := (RW x).π) (hτπ := (RW x).hτπ) (hπ := (RW x).hπ) (G := (RW x).G)
      (hΦ := (RW x).hΦ) (words := words) (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop) (closed := (RW x).closed)
      (dflt := (RW x).dflt) (D := (RW x).D) (hD := (RW x).hD) (hDt := (RW x).hDt) (cz := (RW x).cz)
      (hdec := (RW x).hdec) (AL := (RW x).AL) (HoutL := (RW x).HoutL) (couponOutL := couponOutL)
      (couponLetters := couponLetters) (O := (RW x).O) (Qo := (RW x).Qo) (Q := (RW x).Q) (hQc := (RW x).hQc)
      (hQt := (RW x).hQt) (hQ1 := fun z hz ρ g y off σ h => (RW x).hQ1 z hz ρ g y off _ σ h) (hact1 := hact1)
      (hwb := (RW x).hwb) (hout := (RW x).hout) (hcoup := (RW x).hcoup) (hnat := (RW x).hnat)
      (hunt := (RW x).hunt) (off₀ := (RW x).off₀) (σ₀ := (RW x).σ₀) (hQ₀ := (RW x).hQ₀) (hden₀ := (RW x).hden₀)
      (hfit₀ := (RW x).hfit₀) (ℓ₀ := (RW x).ℓ₀) (hℓ₀ := (RW x).hℓ₀) (sv := (RW x).sv) (Wm := (RW x).Wm)
      (lit := (RW x).lit) (refOK := (RW x).refOK) (htv := (RW x).htv) (hrail := (RW x).hrail)
      (hcover := (RW x).hcover₀) (carries := carries) (island := island) (S' := S) hv₁.row_visits hE).2
  have hout := (routeVisit_posCodeLeafOut (T := routeLiftedU C f conj s C₀) (laws := laws) (M := M)
      (mat := routeMat C₀ f conj) (A := A) (act := act) (hreaders := hreaders) (hpos := hpos) (hcount := hcount)
      (hq := hq) (code := code) (hr := hrd) (hrL := hrL) (hτ := hτ) (X := X) (ws := (RW x).ws) (wp := (RW x).wp)
      (Asel := Asel) (inProgram := (RW x).inProgram) (outP := (RW x).outP) (hinP := (RW x).hinP) (houtP := (RW x).houtP)
      (hE := (RW x).hE) (Φ := Φ) (π := (RW x).π) (hτπ := (RW x).hτπ) (hπ := (RW x).hπ) (G := (RW x).G)
      (hΦ := (RW x).hΦ) (words := words) (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop) (closed := (RW x).closed)
      (dflt := (RW x).dflt) (D := (RW x).D) (hD := (RW x).hD) (hDt := (RW x).hDt) (cz := (RW x).cz)
      (hdec := (RW x).hdec) (AL := (RW x).AL) (HoutL := (RW x).HoutL) (couponOutL := couponOutL)
      (couponLetters := couponLetters) (O := (RW x).O) (Qo := (RW x).Qo) (Q := (RW x).Q) (hQc := (RW x).hQc)
      (hQt := (RW x).hQt) (hQ1 := fun z hz ρ g y off σ h => (RW x).hQ1 z hz ρ g y off _ σ h) (hact1 := hact1)
      (hwb := (RW x).hwb) (hout := (RW x).hout) (hcoup := (RW x).hcoup) (hnat := (RW x).hnat)
      (hunt := (RW x).hunt) (off₀ := (RW x).off₀) (σ₀ := (RW x).σ₀) (hQ₀ := (RW x).hQ₀) (hden₀ := (RW x).hden₀)
      (hfit₀ := (RW x).hfit₀) (ℓ₀ := (RW x).ℓ₀) (hℓ₀ := (RW x).hℓ₀) (sv := (RW x).sv) (Wm := (RW x).Wm)
      (lit := (RW x).lit) (refOK := (RW x).refOK) (htv := (RW x).htv) (hrail := (RW x).hrail)
      (hcover := (RW x).hcover₀) (carries := carries) (island := island) (S' := S) hv₁.row_visits hlf hE).2
  exact ⟨fun z₁ z₂ z₃ d₁ d₂ d₃ j => hin _ _ _ d₁ d₂ d₃ j, fun z₁ z₂ z₃ d₁ d₂ d₃ j => hout _ _ _ d₁ d₂ d₃ j⟩

end Walk

end SymPlGH.Record.Direct
