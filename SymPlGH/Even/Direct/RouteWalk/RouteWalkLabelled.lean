module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkAt

/-!
# The labellings of the nodes of the walk of a text of the route

See Lemmas 14.34 and 14.36, read in the labelled frame of Lemmas 13.25, 13.27 and 14.36.

At every node reached from the root of the walk of a text of the route, the family of consistent labellings agreeing
with the codes and the turns of the oracle restricts from the root, and its legs commute with the operation
(`RouteWalkAt.labelled`): the root is labelled (`routeRoot_labelled`), the oracle fits every node
(`rowVisits_oracleFits`), and the labellings restrict along the walk (`rowVisits_labelled`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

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


variable {C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL carries
  island}

variable (W : RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL
    carries island)
  (hcount : ∀ x, 0 < (C.datum f conj).readerCount x)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (hΦall : ∀ x, (C.datum f conj).letterSort x ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)

include hcount hτ hΦall hτΦ in
/-- **The nodes of the walk of a text of the route are labelled** (Section 12): at every node reached from the
root, a family of labellings consistent at its lift, agreeing with its codes and the turns of the oracle on the domain,
with legs commuting with the operation (`rowVisits_labelled` from `routeRoot_labelled`). -/
theorem RouteWalkAt.labelled
    (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (RouteTuples C f conj s laws C₀ hq X W.ws W.hE)
      (fun z => (W.AL z).Sel) d)
    (hv : RowVisits code act W.inProgram W.outP W.ws W.AL W.HoutL carries island W.root v) :
    v.Labelled (routeLiftedU C f conj s C₀) (routeMat C₀ f conj) A act (RecordCodeLegs.ofSlots (C.datum f conj) hq laws)
      code hrd hrL op X W.ws W.wp Asel W.O W.AL W.D := by
  have hfitv := rowVisits_oracleFits (routeLiftedU C f conj s C₀) readers hreaders act code W.ws W.wp Asel W.O W.AL
    W.D W.inProgram W.outP W.HoutL carries island W.root W.Qo W.hfit₀
  have h₀ := routeRoot_labelled (T := routeLiftedU C f conj s C₀) (laws := laws) (M := M) (mat := routeMat C₀ f conj)
    (A := A) (act := act) (hreaders := hreaders) (hcount := hcount) (hq := hq) (code := code) (hr := hrd) (hrL := hrL)
    (hτ := hτ) (X := X) (ws := W.ws) (wp := W.wp) (Asel := Asel) (outP := W.outP) (houtP := W.houtP) (hE := W.hE)
    (Φ := Φ) (π := W.π) (hτπ := W.hτπ) (hπ := W.hπ) (G := W.G) (hΦ := W.hΦ) (words := words) (hΦall := hΦall)
    (hτΦ := hτΦ) (hop := hop) (closed := W.closed) (dflt := W.dflt) (D := W.D) (hD := W.hD) (hDt := W.hDt)
    (cz := W.cz) (hdec := W.hdec) (AL := W.AL) (O := W.O) (hwb := W.hwb) (off₀ := W.off₀) (σ₀ := W.σ₀)
    (ℓ₀ := W.ℓ₀) (hℓ₀ := W.hℓ₀) (sv := W.sv) (Wm := W.Wm) (lit := W.lit) (refOK := W.refOK) (htv := W.htv)
    (hrail := W.hrail) (hcover := W.hcover₀)
  exact rowVisits_labelled (routeLiftedU C f conj s C₀) (routeMat C₀ f conj) A act
    (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) code hrd hrL op X W.ws W.wp Asel W.O W.AL W.D W.inProgram W.outP
    W.HoutL carries island W.houtP W.hwb W.root hfitv h₀ v hv

end Walk

end SymPlGH.Record.Direct
