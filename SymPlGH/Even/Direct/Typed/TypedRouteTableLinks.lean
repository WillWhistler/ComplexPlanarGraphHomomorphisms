module

public import SymPlGH.Even.Direct.Typed.TypedTableLinks
public import SymPlGH.Even.Direct.StateTransportTyped
public import SymPlGH.Even.Direct.Route.RouteTypedLinks

/-!
# The links of the typed entries of the route

Lemma 13.25 (the typed images of the entries at a right lift; the transports of
currents are untwisted); Lemmas 14.24, 14.34 and 14.37.

At every right lift the typed image of an entry of the table of the route has the origins `routeTabOrig` and the links
`routeTabSteps` of its table over the typed datum (`entryLinks_typedRouteEntry`):

* a transport entry is the transport read of a current through a word; its typed image is the transport read relative
  to the current of the typed state (`typedImage_routeRead`), which has the new current at the slot of its reader and
  the travelling letters at their inputs (`entryLinks_transportReadS`), when the typed letter transports at the letters
  of the word are natural and the letter transports keep the slots of their travelling letters;
* a strip of an island core has the links of its typed read gate (`entryLinks_typedSl`), and a leaf, on letters that
  are not rail letters, those of its typed leaf (`entryLinks_typedDl`);
* every other entry has no origin and no link.

Expressions equal across equalities of their words have the same links (`entryLinks_of_heq`), typed images
(`heq_typedImage`) and untwisted coupons (`untwisted_of_heq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Heq

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- An expression equal to another across equalities of their words has its links. -/
theorem entryLinks_of_heq {laws : R.Laws} {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
    {carries : Fin R.signature.coupons → Bool} {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    {e : OExpr R.signature u v} {e' : OExpr R.signature u' v'} (h : HEq e e') {orig : List PosSrc}
    {steps : List (PosSrc × PosSrc)} (hL : EntryLinks laws couponOut carries e' orig steps) :
    EntryLinks laws couponOut carries e orig steps := by
  subst hu hv
  obtain rfl := eq_of_heq h
  exact hL

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {T : LiftedLetters R n H}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}

/-- The typed images of two expressions equal across equalities of their words are equal across the equalities of
their typed words. -/
theorem heq_typedImage (I : T.CouponImage mat) (ρ : H) {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    {e : OExpr S u v} {e' : OExpr S u' v'} (h : HEq e e') (h₁ : Expr.Untwisted T.σ e) (h₂ : Expr.Untwisted T.σ e') :
    HEq (LiftedLetters.typedImage I ρ e h₁) (LiftedLetters.typedImage I ρ e' h₂) := by
  subst hu hv
  obtain rfl := eq_of_heq h
  rfl

/-- An expression equal to an untwisted one across equalities of their words is untwisted. -/
theorem untwisted_of_heq {σ : Fin n → H} {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    {e : OExpr S u v} {e' : OExpr S u' v'} (h : HEq e e') (h' : Expr.Untwisted σ e) : Expr.Untwisted σ e' := by
  subst hu hv
  obtain rfl := eq_of_heq h
  exact h'

end Heq

section RouteEntries

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V} {T : ReplayTable L.K} (H : RouteCoupons κ (T := T) C) {hTC : TypedCouponsOf TD s C}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC)
  (hpos : ∀ a, 0 < (TD.datum f conj).readerCount a) {laws : (TD.datum f conj).Laws}
  (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
  (readers : Fin (2 * κ.names.length) → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
  {rotIdx : Bool → Letter → Fin C.coupons}
  (rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)])
  (rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z])
  (hA : ∀ sh, T.L.strand sh ∈ κ.names)
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K} (hB1 : B 1 = 1)
  (hcupN : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCup (C.datum f conj) b))
  (hcapN : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCap (C.datum f conj) b))
  (natural : ∀ sh z, RouteLiftNatural TD C f conj s laws B (C.tableCoupon f conj (rotIdx sh z)))
  (nodup : κ.names.Nodup) (line : Fin (C.datum f conj).letters → Bool) (ℓ₀ : Fin (C.datum f conj).letters)
  (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hrail : ∀ x ∈ κ.railLetters, s x = 1)
  (hAσ : ∀ sh, (routeLifted TD f conj s).σ (C.lo (T.L.strand sh, true)) = 1) (lab : IslandShape → ℕ)
  {clU : ∀ sh ch u v (h : CouponKey.occ (lab (.cl (T.L.strand sh) 0 ch)) u v ∈ κ.keys (T := T)),
    RouteUntwisted TD C f conj s (C.tableCoupon f conj (H.idx _ h))}
  (chartAt : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (rail : Letter → Bool) (transportLabel : ℕ)
  (stripAt : Bool → (u v : Word) →
    Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (coreOf : ℕ → Option CoreKind)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀)

include hI hfT hc hreaders hA hB1 hcupN hcapN natural hcs hct hm₀ mate hrail hAσ clU in
/-- **The typed entries of the table of the route have the links of the route** (Lemmas 13.25, 14.24, 14.34 and 14.37):
at every right lift the typed image of an entry has the origins `routeTabOrig` and the
links `routeTabSteps` of its table: a transport by its typed transport read relative to the current when the letter
transports are natural at the letters of its word, a strip of an
island core by the links of its typed read gate (`entryLinks_typedSl`), a leaf by those of its typed leaf
(`entryLinks_typedDl`) when its letters are not rail letters, any other entry with no origin. -/
theorem entryLinks_typedRouteEntry (tNot : ∀ s, transportLabel ∉ T.charts s) (hco : coreOf transportLabel = none)
    (hU : ∀ l u v e', H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) rail transportLabel stripAt coreOf l u v = some e' →
      Expr.Untwisted (routeLifted TD f conj s).σ e')
    (keepsT : TransportKeepsS (typedCouponOut TD f conj hpos) (stateLo TD s) (stateCl TD s cur m₀)
      (stateTp TD H s hTC f conj cur m₀))
    {Q : Letter → Prop}
    (naturalT : ∀ x, Q x → ∀ N, (TD.datum f conj).NaturalCoupon laws (stateTp TD H s hTC f conj cur m₀ x N))
    (ws : WordProgram) (l : ℕ) (p q : ℕ × Bool)
    {e₀ : OExpr (C.datum f conj).signature ((portWordAt ws p).map C.lo) ((portWordAt ws q).map C.lo)}
    (he : H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) rail transportLabel stripAt coreOf l
      (portWordAt ws p) (portWordAt ws q) = some e₀)
    (hZ : ∀ sh, coreOf l = some (.dl sh) → ∀ y ∈ portWordAt ws q, canonLetter κ.names y ∉ κ.railLetters)
    (hcur : l = transportLabel → ∀ (Y : Word) (N : ℕ), portWordAt ws p = Y ++ [(N, false)] → cur N)
    (hQ : l = transportLabel → ∀ (Y : Word) (N : ℕ), portWordAt ws p = Y ++ [(N, false)] → ∀ y ∈ Y, Q y)
    (ρ : Equiv.Perm V) :
    EntryLinks laws (typedCouponOut TD f conj hpos) (typedCarries TD f conj H hTC)
      (LiftedLetters.typedImage I ρ e₀ (hU _ _ _ _ he))
      (routeTabOrig transportLabel coreOf ws l p q) (routeTabSteps transportLabel coreOf ws l p q) := by
  by_cases htr : l = transportLabel
  · subst htr
    obtain ⟨Y, N, hu, hv, hHE⟩ := H.routeCoreTable_transportTable rail l stripAt coreOf tNot hco _ _ e₀ he
    have hN := hcur rfl Y N hu
    have hu' : (portWordAt ws p).map C.lo = Y.map C.lo ++ [C.lo (N, false)] := by
      rw [hu, List.map_append]
      rfl
    have hv' : (portWordAt ws q).map C.lo = C.lo (trW (routeTr κ) Y N, false) :: Y.map C.lo := by
      rw [hv]
      rfl
    have hU₀ : Expr.Untwisted (routeLifted TD f conj s).σ (H.trRead f conj Y N) :=
      untwisted_of_heq hu' hv' hHE (hU _ _ _ _ he)
    have h1 := heq_typedImage I ρ hu' hv' hHE (hU _ _ _ _ he) hU₀
    have h2 := typedImage_routeRead TD H s hTC f conj hcs hct hm₀ I hI Y N hN ρ hU₀
    have hL := entryLinks_transportReadS (typedCouponOut TD f conj hpos) (typedCouponOut_letters TD f conj hpos)
      (tr := stateTr κ s cur m₀) (tin := stateTp_input TD H s hTC f conj hcs hm₀)
      (tout := stateTp_output TD H s hTC f conj hcs hct hm₀) (typedCarries TD f conj H hTC) keepsT naturalT Y
      (hQ rfl Y N hu) (typedName V N ρ)
    have hlen : (portWordAt ws p).length - 1 =
        (foldWord (stateLo TD s) (stateTr κ s cur m₀) Y (typedName V N ρ)).length := by
      rw [length_foldWord, hu, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    rw [routeTabOrig_transport rfl, routeTabSteps_transport rfl, hlen]
    refine entryLinks_of_heq ?_ ?_ (h1.trans h2) hL
    · rw [hu']
      exact word_routeFoldIn TD s f conj hcs hct Y N hN ρ
    · rw [hv']
      exact word_routeFoldOut TD s f conj hcs hct Y N hN ρ
  · have hlenq : (portWordAt ws q).length = ((routeLifted TD f conj s).word ((portWordAt ws q).map C.lo)
        (leftLift (routeLifted TD f conj s).σ ((portWordAt ws q).map C.lo) ρ)).length :=
      ((LiftedLetters.length_word _ _ _).trans (List.length_map _)).symm
    rcases hk : coreOf l with _ | k
    · rw [show routeTabOrig transportLabel coreOf ws l p q = List.replicate (portWordAt ws q).length .occOut from by
          simp [routeTabOrig, htr, hk],
        show routeTabSteps transportLabel coreOf ws l p q = [] from by simp [routeTabSteps, htr, hk]]
      exact entryLinks_replicate_occOut laws _ _ _ _ hlenq
    · cases k with
      | sl sh =>
          have he' := (H.routeCoreTable_of_some f conj nodup chartAt _ _ _ rail transportLabel stripAt coreOf hk _
            _).symm.trans he
          have hT := routeCoreTyped_of_some H nodup (rotIn := rotIn) (rotOut := rotOut) (line := line) (ℓ₀ := ℓ₀)
            (lab := lab) (I := I) (mate := mate) (hrail := hrail) (hA := hAσ) (clU := clU) (ρ := ρ) he'
          have hL := entryLinks_typedSl H (hTC := hTC) hpos rotIn rotOut hB1 hcupN hcapN natural nodup line ℓ₀ mate
            hrail hAσ hT
          have ho : routeTabOrig transportLabel coreOf ws l p q = slOrig (portWordAt ws p) (portWordAt ws q) := by
            simp [routeTabOrig, htr, hk]
          have hs : routeTabSteps transportLabel coreOf ws l p q = slSteps (portWordAt ws q) := by
            simp [routeTabSteps, htr, hk]
          rw [ho, hs]
          exact hL
      | dl sh =>
          have he' := (H.routeCoreTable_of_some f conj nodup chartAt _ _ _ rail transportLabel stripAt coreOf hk _
            _).symm.trans he
          have hT := routeCoreTyped_of_some H nodup (rotIn := rotIn) (rotOut := rotOut) (line := line) (ℓ₀ := ℓ₀)
            (lab := lab) (I := I) (mate := mate) (hrail := hrail) (hA := hAσ) (clU := clU) (ρ := ρ) he'
          have hL := entryLinks_typedDl H (hTC := hTC) hI hpos hfT hc readers hreaders rotIn rotOut hA hB1 hcupN
            hcapN natural nodup line ℓ₀ mate hrail hAσ hT (hZ sh hk)
          have ho : routeTabOrig transportLabel coreOf ws l p q = dlOrig (portWordAt ws q).length := by
            simp [routeTabOrig, htr, hk]
          have hs : routeTabSteps transportLabel coreOf ws l p q = dlSteps (portWordAt ws q).length := by
            simp [routeTabSteps, htr, hk]
          rw [ho, hs]
          exact hL
      | cl sh ch =>
          rw [show routeTabOrig transportLabel coreOf ws l p q = List.replicate (portWordAt ws q).length .occOut from by
              simp [routeTabOrig, htr, hk],
            show routeTabSteps transportLabel coreOf ws l p q = [] from by simp [routeTabSteps, htr, hk]]
          exact entryLinks_replicate_occOut laws _ _ _ _ hlenq
      | cu sh =>
          rw [show routeTabOrig transportLabel coreOf ws l p q = List.replicate (portWordAt ws q).length .occOut from by
              simp [routeTabOrig, htr, hk],
            show routeTabSteps transportLabel coreOf ws l p q = [] from by simp [routeTabSteps, htr, hk]]
          exact entryLinks_replicate_occOut laws _ _ _ _ hlenq
      | dp sh =>
          rw [show routeTabOrig transportLabel coreOf ws l p q = List.replicate (portWordAt ws q).length .occOut from by
              simp [routeTabOrig, htr, hk],
            show routeTabSteps transportLabel coreOf ws l p q = [] from by simp [routeTabSteps, htr, hk]]
          exact entryLinks_replicate_occOut laws _ _ _ _ hlenq

end RouteEntries

end SymPlGH.Record.Direct
