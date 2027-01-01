module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkInst
public import SymPlGH.Even.Direct.Route.RouteFrameAll
public import SymPlGH.Even.Direct.Route.RouteTextDomainPres

/-!
# The closure of the layout and the preservation of the domain of a text of the route

See Lemmas 13.27 and 14.36: the inputs `hclosed` and
`hD` of the walk at a text of the route (`routeWalkAt`), at the slot operation of the frame of all sorts of the route
(`routeSortFrame_twistOperation_all`), under the hypotheses of `routeSortFrame_closed_all`.

* `rwHclosed`: the layout of the text is closed under the slot operation: its allowed lists at an occurrence are the
  stored lists of the permitted lists of the coupon of the occurrence at the class of its node, twisted by the twist of
  the coupon there (`routeSortFrame_closed_all`);
* `rwHD`: the domain of the text is preserved by the operation (`routeTextDomain_preserved`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)

section Facts

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws)
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  {q : ℕ} (hq : (C.datum f conj).slotWidth ≤ q)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hrd : ∀ a, (C.datum f conj).readerCount a ≤ d)
  (M : MoritaLines (C.datum f conj) laws)
  {τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t))}
  (X : CompressedExpansion (C₀.datum f conj).signature)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (P : DecoProgram) (c : CExpr (C₀.datum f conj).signature)
  {e₀ : OExpr (C₀.datum f conj).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars X (eraseDecorated P) c = some (⟨[], [], e₀⟩, ps))
  (laws₀ : (C₀.datum f conj).Laws) (hA : TwistLaws (C.datum f conj) A act)
  (hT : TwistsLetters A (routeLifted C f conj s) laws) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (hA1 : A 1 = 1) (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
  (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀)
  (hdim : ∀ a, 0 < (routeLifted C f conj s).dim a) {op : Fin q → Fin q → Fin q → Fin q}
  (hmal : SymPlGH.IsMalTsev op)
  (hop : ∀ m (F : (Fin m → Fin q) → L.K),
    F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) A act).functions m →
      PreservesRelation op (fun a => F a ≠ 0))
  (readL : Fin (2 * names.length) → Prop)
  (hTotal : ∀ l a, readL a → ∀ (i : Fin (readers a)) (b : Fin M.blocks),
    ∃ b', 0 < M.mult ((routeLifted C f conj s).lo l a) (Fin.cast (hreaders l a).symm i) b' b)
  (hread : ∀ x, ∃ l a, readL a ∧ (C.datum f conj).letterSort ((routeLifted C f conj s).lo l a) = x)

include laws₀ in
/-- **The layout of a text of the route is closed under the slot operation of the route** (Lemmas 13.27 and 14.36): its
allowed lists at an occurrence are the stored lists of the permitted lists of the coupon of the occurrence at the class
of its node, twisted by the twist of the coupon there (`routeSortFrame_closed_all`). -/
theorem rwHclosed :
    (routeSortFrame_twistOperation_all C C₀ f conj s laws A readers hreaders M hq hA hT mate hA1 hf₀ hf φ hφ H code
      hrd hdim hmal hop readL hTotal hread).Closed
      ((routeLiftedU C f conj s C₀).textLayout laws hq e₀ (CExpr.selectOf X (eraseDecorated P) hE) Finset.univ τ
        (occTwist (routeLiftedU C f conj s C₀) X (eraseDecorated P)
          (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) hE M)
        (rwPi C f conj s laws C₀ A act readers hreaders M X hτ P c hE)
        (rwPi_spec C f conj s laws C₀ A act readers hreaders M X hτ P c hE)
        (fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
        (occPermitted (routeLiftedU C f conj s C₀) X (eraseDecorated P)
          (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) hE M (routeMat C₀ f conj) A readers
          hreaders)
        (fun _ => Finset.mem_univ _) []) :=
  routeSortFrame_closed_all C C₀ f conj s laws A readers hreaders M laws₀ hq hA hT mate hA1 hf₀ hf φ hφ H code hrd hdim
    hτ hmal hop readL hTotal hread _
    (fun o => (occCoupon (routeLiftedU C f conj s C₀) X (eraseDecorated P)
        (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) hE o,
      (routeLiftedU C f conj s C₀).nodeClassAt M e₀ (CExpr.selectOf X (eraseDecorated P) hE
        ((routeLiftedU C f conj s C₀).occIdx e₀ (CExpr.selectOf X (eraseDecorated P) hE) o) : ℕ)))
    (fun _ => rfl)

include laws₀ hA hT mate hA1 hf₀ hf φ hφ H code hrd hdim hmal hop readL hTotal hread in
/-- **The domain of a text of the route is preserved by the slot operation of the route** (Lemmas 13.27 and 14.36;
`routeTextDomain_preserved`). -/
theorem rwHD : PreservesRelation op (rwD C f conj s laws C₀ A act readers hreaders hq M X hτ P c hE) :=
  routeTextDomain_preserved C C₀ f conj s laws A readers hreaders M laws₀ hq hA hT mate hA1 hf₀ hf φ hφ H code hrd
    hdim hτ hmal hop readL hTotal hread X (eraseDecorated P)
    (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) hE
    (rwPi C f conj s laws C₀ A act readers hreaders M X hτ P c hE)
    (rwPi_spec C f conj s laws C₀ A act readers hreaders M X hτ P c hE)
    (fun _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩) []

end Facts

end SymPlGH.Record.Direct
