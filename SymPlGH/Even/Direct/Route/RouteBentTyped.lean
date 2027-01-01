module

public import SymPlGH.Even.Direct.Route.RouteMemoHandle
public import SymPlGH.Evaluation.Odd.Record.TransportProbe
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftMapSig

/-!
# The bent strips of the transports of the route and their typed images

For Lemma 14.37: a transport with its current arguments read at two bounded ends (Lemma 14.24) is a bent strip:
its inverse is written as `N ⊗ W → W ⊗ M`, the inner disk is the identity of `M` read at its end position, and the
dual of `W` is bent out; with the probe rows of the enlarged disks, read in the labelled frame of Lemma 14.24 (every
letter of a word typed at its own left lift). The lift at `P` is the lift before `L` and that at `Q` is the
lift after `L`. This uses σ_P = σ_Q = 1, and a transport between currents and a genuine cup have the
difference `1` (Lemma 14.24).

The bent strip of the transport of a current `N` through a word `Y` at the route (`routeBent`) is the nested word
subdivision of the route over the letters of `Y` read from the right: at every letter the cup of its dual beside the
running current (`routeBentCup`), then the letter transport of the route, around the identity of the current at the
end. In the signature with the mirrors of its coupon types it is the node `routeBentM`. It is untwisted when the
currents have the identity permutation (`untwisted_routeBent`).

Its typed image at the right lift `ρ` is the bent strip of the states from the state `typedName V N ρ`
(`sigma_typedImage_routeBent`): the letters read at the states (`stateLo`), the gates the cups of the duals of the
typed letters before the states (`stateLet`, `stateCup`) followed by the letter transports of the states. At a
transport entry of the route, whose port word is the typed word of `Y N` at its left lift, it is the bent strip on the
typed letters of the travelling part of the port word (`sigma_typedImage_routeBent_key`), the bent strip of the
transport node at the typed datum: the letters of a typed letter read through its untyped letter (`untypeL`), which is
the canonical letter of the letter it types (`sigma_stateNest_typed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The bent strip of the route -/

section Route

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (f : ℂ → L.K) (conj : L.K →+* L.K)

variable (C₀) in
/-- **The cup of the dual of a letter of the route** (Lemma 14.37): the genuine cup of the dual letter, from `[]` to
`[yᵛ, y]`. -/
def routeBentCup (y : Letter) : OExpr (C₀.datum f conj).signature [] [C₀.lo (dualLetter y), C₀.lo y] :=
  dualCup (R := C₀.datum f conj) C₀.lo
    (letterCupOf (R := C₀.datum f conj) C₀.lo (C₀.lo_dual_datum (f := f) (conj := conj))) y

/-- **The bent strip of the transport of the current `N` through `Y` at the route** (Lemma 14.37): the nested
word subdivision over the letters of `Y` read from the right, the gate at a letter the cup of its dual beside the
running current followed by the letter transport of the route, around the identity of the current at the end. -/
def routeBent (Y : Word) (N : ℕ) :
    SymPlGH.Evaluation.Odd.Record.Expr (C₀.datum f conj).signature [C₀.lo (N, false)]
      (PortNest.stripOut (R := C₀.datum f conj) (fun y _ => C₀.lo (dualLetter y)) (fun y _ => C₀.lo y) (routeTr κ)
        Y.reverse N [C₀.lo (innerPort (routeTr κ) Y.reverse N, false)]) :=
  trNest (R := C₀.datum f conj) (fun _ x => C₀.lo x) (fun M => C₀.lo (M, false)) (routeTr κ) (H.tp f conj)
    (fun x M => H.tp_input f conj x M) (fun x M => H.tp_output f conj x M) (fun _ => routeBentCup C₀ f conj) Y N

/-- **The bent strip of the route as a node of the signature with the mirrors of its coupon types.** -/
def routeBentM (Y : Word) (N : ℕ) :
    SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) [C₀.lo (N, false)]
      (PortNest.stripOut (R := C₀.datum f conj) (fun y _ => C₀.lo (dualLetter y)) (fun y _ => C₀.lo y) (routeTr κ)
        Y.reverse N [C₀.lo (innerPort (routeTr κ) Y.reverse N, false)]) :=
  (C₀.datum f conj).toMirrors (routeBent H f conj Y N)

end Route

/-! ## The cups of the gates at the states -/

section States

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  (s : Letter → Equiv.Perm V) (f : ℂ → L.K) (conj : L.K →+* L.K) {cur : ℕ → Prop} {m₀ : ℕ}

variable (κ) in
/-- **The typed letter of a letter before a state** (Lemma 13.25): the typed letter of its canonical letter at the lift
before the letter. -/
def stateLet (M : ℕ) (x : Letter) : Letter :=
  typedLetter s (canonLetter κ.names x) ((s (canonLetter κ.names x))⁻¹ * stateLift V M)

omit [StarRing L.K] in
/-- The letter before a state is the letter of its typed letter before the state. -/
theorem stateLo_eq_stateLet (M : ℕ) (x : Letter) : stateLo TD s M x = TD.lo (stateLet κ s M x) := rfl

omit [StarRing L.K] in
/-- **The dual of a letter at the state after it is the dual of its typed letter before the state**: the state after
the letter has the lift before the letter. -/
theorem stateLo_far (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (M : ℕ) (y : Letter) :
    stateLo TD s (stateTr κ s cur m₀ y M) (dualLetter y) = TD.lo (dualLetter (stateLet κ s M y)) := by
  have hdc : canonLetter κ.names (dualLetter y) = dualLetter (canonLetter κ.names y) := rfl
  unfold stateLo stateTr stateLet
  rw [stateLift_typedName, hdc]
  generalize canonLetter κ.names y = c
  generalize stateLift V M = l
  obtain ⟨n, o⟩ := c
  have h2 : s (n, false) = (s (n, true))⁻¹ := mate (n, true)
  cases o
  · simp [typedLetter, dualLetter]
  · simp [typedLetter, dualLetter, h2]

/-- **The cup of a gate at a state** (Lemmas 14.24 and 14.37): the genuine cup of the dual of the typed letter before
the state. -/
def stateCup (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (M : ℕ) (y : Letter) :
    OExpr (TD.datum f conj).signature [] [stateLo TD s (stateTr κ s cur m₀ y M) (dualLetter y), stateLo TD s M y] :=
  cupAtCur (stateLo TD s) (stateTr κ s cur m₀) TD.lo (stateLet κ s) (stateLo_eq_stateLet TD s)
    (stateLo_far TD s mate) (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj))) M y

end States

/-! ## The typed image of the bent strip of the route -/

section Image

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C₀ f conj)) (hI : I.coupon = routeTypedCoupon hTC)

omit [StarRing L.K] in
/-- The current after a letter at the lift before the letter is the state after the letter. -/
theorem typedName_routeTr_eq {N : ℕ} (hN : cur N) (a : Letter) (ρ : Equiv.Perm V) :
    typedName V (routeTr κ a N) ((s (canonLetter κ.names a))⁻¹ * ρ) =
      stateTr κ s cur m₀ a (typedName V N ρ) := by
  unfold stateTr
  rw [stateCur_typedName hN, stateLift_typedName]

include hcs in
omit [StarRing L.K] in
/-- **The typed word of a current at its right lift is the current at the state.** -/
theorem word_routeCur {N : ℕ} (hN : cur N) (ρ : Equiv.Perm V) :
    (routeLifted TD f conj s).word [C₀.lo (N, false)] (leftLift (routeLifted TD f conj s).σ [C₀.lo (N, false)] ρ) =
      [stateCl TD s cur m₀ (typedName V N ρ)] := by
  rw [leftLift_cons, routeLifted_σ_cur TD s f conj hcs (C₀ := C₀) hN, inv_one, one_mul, leftLift_nil]
  change [(routeLifted TD f conj s).lo ρ (C₀.lo (N, false))] = _
  rw [routeLifted_lo_cur TD s f conj (m₀ := m₀) hN]
  rfl

omit [StarRing L.K] in
/-- **The typed word of a letter at its right lift is the letter before the state.** -/
theorem word_routeLetterAt (a : Letter) (N : ℕ) (ρ : Equiv.Perm V) :
    (routeLifted TD f conj s).word [C₀.lo a] (leftLift (routeLifted TD f conj s).σ [C₀.lo a] ρ) =
      [stateLo TD s (typedName V N ρ) a] := by
  rw [leftLift_cons, leftLift_nil, routeLifted_σ_lo_canon TD f conj s C₀]
  change [(routeLifted TD f conj s).lo ((s (canonLetter κ.names a))⁻¹ * ρ) (C₀.lo a)] = _
  rw [routeLifted_lo_letter TD s f conj (C₀ := C₀) a N ρ]
  rfl

include mate in
omit [StarRing L.K] in
/-- **The typed word of the dual of a letter at the lift before the letter** is the dual letter at the state after the
letter. -/
theorem word_routeFarAt {N : ℕ} (hN : cur N) (a : Letter) (ρ : Equiv.Perm V) (l : Equiv.Perm V)
    (hl : l = (s (canonLetter κ.names a))⁻¹ * ρ) :
    (routeLifted TD f conj s).word [C₀.lo (dualLetter a)]
        (leftLift (routeLifted TD f conj s).σ [C₀.lo (dualLetter a)] l) =
      [stateLo TD s (stateTr κ s cur m₀ a (typedName V N ρ)) (dualLetter a)] := by
  have hσ : (routeLifted TD f conj s).σ (C₀.lo (dualLetter a)) = (s (canonLetter κ.names a))⁻¹ := by
    rw [routeLifted_σ_lo_dual TD f conj s C₀ mate, routeLifted_σ_lo_canon TD f conj s C₀]
  have hl' : leftLift (routeLifted TD f conj s).σ [C₀.lo (dualLetter a)] l =
      (s (canonLetter κ.names (dualLetter a)))⁻¹ * ((s (canonLetter κ.names a))⁻¹ * ρ) := by
    rw [leftLift_cons, leftLift_nil, hσ, hl, ← routeLifted_σ_lo_canon TD f conj s C₀ (dualLetter a), hσ]
  rw [hl', ← typedName_routeTr_eq (m₀ := m₀) s hN a ρ]
  change [(routeLifted TD f conj s).lo _ (C₀.lo (dualLetter a))] = _
  rw [routeLifted_lo_letter TD s f conj (C₀ := C₀) (dualLetter a) (routeTr κ a N)]
  rfl

include hcs hct in
omit [StarRing L.K] in
/-- The output of a letter transport of the route between currents starts at the lift before its letter. -/
theorem leftLift_routeLeafOut {N : ℕ} (hN : cur N) (a : Letter) (ρ : Equiv.Perm V) :
    leftLift (routeLifted TD f conj s).σ [C₀.lo (routeTr κ a N, false), C₀.lo a] ρ =
      (s (canonLetter κ.names a))⁻¹ * ρ := by
  rw [leftLift_cons, leftLift_cons, leftLift_nil, routeLifted_σ_cur TD s f conj hcs (C₀ := C₀) (hct a N hN),
    inv_one, one_mul, routeLifted_σ_lo_canon TD f conj s C₀]

include mate hI in
omit [StarRing L.K] in
/-- **The typed image of the cup of the dual of a letter of the route is the cup at the state** (Lemma 13.25): at the
right lift `ρ` it is the genuine cup of the dual of the typed letter before the state `typedName V N ρ`. -/
theorem sigma_typedImage_routeBentCup (N : ℕ) (y : Letter) {ρ' : Equiv.Perm V} (ρ : Equiv.Perm V) (hρ : ρ' = ρ)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (routeBentCup C₀ f conj y)) :
    (⟨_, _, LiftedLetters.typedImage I ρ' (routeBentCup C₀ f conj y) h⟩ :
        Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, stateCup TD s f conj (cur := cur) (m₀ := m₀) mate (typedName V N ρ) y⟩ := by
  subst ρ
  have hd₀ := C₀.lo_dual_datum (f := f) (conj := conj)
  have hd' := TD.lo_dual_datum (f := f) (conj := conj)
  have hE : (⟨_, _, routeBentCup C₀ f conj y⟩ : Σ u v, OExpr (C₀.datum f conj).signature u v) =
      ⟨_, _, letterCupOf (R := C₀.datum f conj) C₀.lo hd₀ (dualLetter y)⟩ := sigma_castTarget _ _
  have h1 := routeTypedLetter_dual TD f conj s C₀ mate y ((s (canonLetter κ.names y))⁻¹ * ρ')
  rw [routeLifted_σ_lo_canon TD f conj s C₀, mul_inv_cancel_left] at h1
  have hlet : routeTypedLetter κ.names s (dualLetter y) ρ' = dualLetter (stateLet κ s (typedName V N ρ') y) := by
    rw [h1]
    unfold stateLet
    rw [stateLift_typedName]
    rfl
  have hS : (⟨_, _, stateCup TD s f conj (cur := cur) (m₀ := m₀) mate (typedName V N ρ') y⟩ :
      Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, letterCupOf (R := TD.datum f conj) TD.lo hd' (dualLetter (stateLet κ s (typedName V N ρ') y))⟩ := by
    unfold stateCup cupAtCur
    exact sigma_castTarget _ _
  exact (sigma_typedImage_congr I ρ' hE h (untwisted_of_sigma hE h)).trans
    ((typedImage_letterCup (R₀ := C₀.datum f conj) (R := TD.datum f conj) (T := routeLifted TD f conj s)
      (lo := C₀.lo) (lo' := TD.lo) (tl := routeTypedLetter κ.names s) I hd₀ hd'
      (fun ρ a => by rw [hI]; exact routeTypedCoupon_cup_lo hTC mate ρ a)
      (dualLetter y) ρ' (untwisted_of_sigma hE h)).trans
    ((congrArg (fun x => (⟨_, _, letterCupOf (R := TD.datum f conj) TD.lo hd' x⟩ :
      Σ u v, OExpr (TD.datum f conj).signature u v)) hlet).trans hS.symm))

include hcs hct hm₀ hI in
/-- **The typed image of the letter transport of the route at a current is the letter transport at the state**
(Lemma 13.25): at the right lift `ρ`, from the state `typedName V N ρ`. -/
theorem sigma_typedImage_routeLeaf (x : Letter) (N : ℕ) (hN : cur N) (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (transportLeafS (S := (C₀.datum f conj).signature)
      (fun _ y => C₀.lo y) (fun M => C₀.lo (M, false)) (routeTr κ) (H.tp f conj) (fun y M => H.tp_input f conj y M)
      (fun y M => H.tp_output f conj y M) x N)) :
    (⟨_, _, LiftedLetters.typedImage I ρ (transportLeafS (S := (C₀.datum f conj).signature) (fun _ y => C₀.lo y)
        (fun M => C₀.lo (M, false)) (routeTr κ) (H.tp f conj) (fun y M => H.tp_input f conj y M)
        (fun y M => H.tp_output f conj y M) x N) h⟩ : Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, transportLeafS (stateLo TD s) (stateCl TD s cur m₀) (stateTr κ s cur m₀)
        (stateTp TD H s hTC f conj cur m₀) (stateTp_input TD H s hTC f conj hcs hm₀)
        (stateTp_output TD H s hTC f conj hcs hct hm₀) x (typedName V N ρ)⟩ := by
  have h0 := typedImage_routeLeaf TD H s hTC f conj hcs hct hm₀ I hI x [] N hN ρ h
  rw [List.map_nil, leftLift_nil] at h0
  have hσN := routeLifted_σ_cur TD s f conj hcs (C₀ := C₀) hN
  refine sigma_of_heq ?_ ?_ h0
  · change [(routeLifted TD f conj s).lo (leftLift (routeLifted TD f conj s).σ [C₀.lo x, C₀.lo (N, false)] ρ)
        (C₀.lo x), (routeLifted TD f conj s).lo ((routeLifted TD f conj s).σ (C₀.lo x) *
          leftLift (routeLifted TD f conj s).σ [C₀.lo x, C₀.lo (N, false)] ρ) (C₀.lo (N, false))] = _
    have hl : leftLift (routeLifted TD f conj s).σ [C₀.lo x, C₀.lo (N, false)] ρ =
        (s (canonLetter κ.names x))⁻¹ * ρ := by
      rw [leftLift_cons, leftLift_cons, leftLift_nil, hσN, inv_one, one_mul, routeLifted_σ_lo_canon TD f conj s C₀]
    rw [hl, routeLifted_σ_lo_canon TD f conj s C₀, mul_inv_cancel_left,
      routeLifted_lo_letter TD s f conj (C₀ := C₀) x N ρ, routeLifted_lo_cur TD s f conj (m₀ := m₀) hN]
    rfl
  · change [(routeLifted TD f conj s).lo (leftLift (routeLifted TD f conj s).σ
        [C₀.lo (routeTr κ x N, false), C₀.lo x] ρ) (C₀.lo (routeTr κ x N, false)),
        (routeLifted TD f conj s).lo ((routeLifted TD f conj s).σ (C₀.lo (routeTr κ x N, false)) *
          leftLift (routeLifted TD f conj s).σ [C₀.lo (routeTr κ x N, false), C₀.lo x] ρ) (C₀.lo x)] = _
    rw [leftLift_routeLeafOut TD s f conj hcs hct hN x ρ,
      routeLifted_σ_cur TD s f conj hcs (C₀ := C₀) (hct x N hN), one_mul,
      routeLifted_lo_cur TD s f conj (m₀ := m₀) (hct x N hN), routeLifted_lo_letter TD s f conj (C₀ := C₀) x N ρ,
      typedName_routeTr_eq (m₀ := m₀) s hN x ρ]
    rfl


include hcs hct hm₀ mate hI in
/-- **The typed image of a gate of the bent strip of the route is the gate at the state** (Lemmas 14.24 and 14.37):
at the right lift `ρ` of a current `N`, the gate of the states at `typedName V N ρ`. -/
theorem sigma_typedImage_routeGate (a : Letter) (N : ℕ) (hN : cur N) (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (trGate (R := C₀.datum f conj) (fun _ x => C₀.lo x)
      (fun M => C₀.lo (M, false)) (routeTr κ) (H.tp f conj) (fun x M => H.tp_input f conj x M)
      (fun x M => H.tp_output f conj x M) (fun _ => routeBentCup C₀ f conj) a N)) :
    (⟨_, _, LiftedLetters.typedImage I ρ (trGate (R := C₀.datum f conj) (fun _ x => C₀.lo x)
        (fun M => C₀.lo (M, false)) (routeTr κ) (H.tp f conj) (fun x M => H.tp_input f conj x M)
        (fun x M => H.tp_output f conj x M) (fun _ => routeBentCup C₀ f conj) a N) h⟩ :
        Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, trGate (R := TD.datum f conj) (stateLo TD s) (stateCl TD s cur m₀) (stateTr κ s cur m₀)
        (stateTp TD H s hTC f conj cur m₀) (stateTp_input TD H s hTC f conj hcs hm₀)
        (stateTp_output TD H s hTC f conj hcs hct hm₀) (stateCup TD s f conj mate) a (typedName V N ρ)⟩ := by
  have hlN : leftLift (routeLifted TD f conj s).σ [C₀.lo (N, false)] ρ = ρ := by
    rw [leftLift_cons, routeLifted_σ_cur TD s f conj hcs (C₀ := C₀) hN, inv_one, one_mul, leftLift_nil]
  refine sigma_comp ?_ ?_
  · refine (sigma_typedImage_tensor I ρ _ _ h.1).trans (sigma_tensor (u₁' := []) (v₁' :=
      [stateLo TD s (stateTr κ s cur m₀ a (typedName V N ρ)) (dualLetter a), stateLo TD s (typedName V N ρ) a])
      (u₂' := [stateCl TD s cur m₀ (typedName V N ρ)]) (v₂' := [stateCl TD s cur m₀ (typedName V N ρ)]) ?_ ?_)
    · exact sigma_typedImage_routeBentCup TD s hTC f conj (cur := cur) (m₀ := m₀) mate I hI N a ρ hlN h.1.1
    · exact sigma_id (word_routeCur TD s f conj hcs hN ρ)
  · refine (sigma_typedImage_tensor I ρ _ _ h.2).trans (sigma_tensor
      (u₁' := [stateLo TD s (stateTr κ s cur m₀ a (typedName V N ρ)) (dualLetter a)])
      (v₁' := [stateLo TD s (stateTr κ s cur m₀ a (typedName V N ρ)) (dualLetter a)])
      (u₂' := [stateLo TD s (typedName V N ρ) a, stateCl TD s cur m₀ (typedName V N ρ)])
      (v₂' := [stateCl TD s cur m₀ (stateTr κ s cur m₀ a (typedName V N ρ)), stateLo TD s (typedName V N ρ) a])
      ?_ ?_)
    · exact sigma_id (word_routeFarAt TD s f conj mate hN a ρ _ (leftLift_routeLeafOut TD s f conj hcs hct hN a ρ))
    · exact sigma_typedImage_routeLeaf TD H s hTC f conj hcs hct hm₀ I hI a N hN ρ h.2.2

include hcs hct hm₀ mate hI in
/-- **The typed image of the nested subdivision of the route** over a word read from the right (Lemmas 14.24 and 14.37):
at the right lift `ρ` of its current `N`, the nested subdivision of the states from the state
`P = typedName V N ρ`, around the identity of the inner current. -/
theorem sigma_typedImage_routeNest : ∀ (W : Word) (N : ℕ), cur N → ∀ (ρ : Equiv.Perm V) (P : ℕ),
    typedName V N ρ = P →
    ∀ (h : Expr.Untwisted (routeLifted TD f conj s).σ (PortNest.nestStrip (R := C₀.datum f conj)
      (fun y _ => C₀.lo (dualLetter y)) (fun y _ => C₀.lo y) (routeTr κ) (portW := fun M => [C₀.lo (M, false)])
      (trGate (R := C₀.datum f conj) (fun _ x => C₀.lo x) (fun M => C₀.lo (M, false)) (routeTr κ) (H.tp f conj)
        (fun x M => H.tp_input f conj x M) (fun x M => H.tp_output f conj x M) (fun _ => routeBentCup C₀ f conj))
      W N (SymPlGH.Evaluation.Odd.Record.Expr.id [C₀.lo (innerPort (routeTr κ) W N, false)]))),
    (⟨_, _, LiftedLetters.typedImage I ρ (PortNest.nestStrip (R := C₀.datum f conj)
        (fun y _ => C₀.lo (dualLetter y)) (fun y _ => C₀.lo y) (routeTr κ) (portW := fun M => [C₀.lo (M, false)])
        (trGate (R := C₀.datum f conj) (fun _ x => C₀.lo x) (fun M => C₀.lo (M, false)) (routeTr κ) (H.tp f conj)
          (fun x M => H.tp_input f conj x M) (fun x M => H.tp_output f conj x M) (fun _ => routeBentCup C₀ f conj))
        W N (SymPlGH.Evaluation.Odd.Record.Expr.id [C₀.lo (innerPort (routeTr κ) W N, false)])) h⟩ :
        Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, PortNest.nestStrip (R := TD.datum f conj)
        (fun y M => stateLo TD s (stateTr κ s cur m₀ y M) (dualLetter y)) (fun y M => stateLo TD s M y)
        (stateTr κ s cur m₀) (portW := fun M => [stateCl TD s cur m₀ M])
        (trGate (R := TD.datum f conj) (stateLo TD s) (stateCl TD s cur m₀) (stateTr κ s cur m₀)
          (stateTp TD H s hTC f conj cur m₀) (stateTp_input TD H s hTC f conj hcs hm₀)
          (stateTp_output TD H s hTC f conj hcs hct hm₀) (stateCup TD s f conj mate))
        W P (SymPlGH.Evaluation.Odd.Record.Expr.id [stateCl TD s cur m₀ (innerPort (stateTr κ s cur m₀) W P)])⟩
  | [], N, hN, ρ, P, hP, _ => by
      subst hP
      exact sigma_id (word_routeCur TD s f conj hcs hN ρ)
  | a :: W, N, hN, ρ, P, hP, h => by
      subst hP
      have hρ' : leftLift (routeLifted TD f conj s).σ [C₀.lo a] ρ = (s (canonLetter κ.names a))⁻¹ * ρ := by
        rw [leftLift_cons, leftLift_nil, routeLifted_σ_lo_canon TD f conj s C₀]
      refine sigma_comp (sigma_typedImage_routeGate TD H s hTC f conj hcs hct hm₀ mate I hI a N hN ρ h.1) ?_
      refine (sigma_typedImage_tensor I ρ _ _ h.2).trans (sigma_tensor ?_ ?_)
      · refine sigma_id (word_routeFarAt TD s f conj mate hN a ρ _ ?_)
        have hw := congrArg (fun g => g⁻¹ * ρ) (wordPerm_eq_of_untwisted _ h.2.2)
        exact hw.symm.trans (leftLift_routeLeafOut TD s f conj hcs hct hN a ρ)
      · refine (sigma_typedImage_tensor I ρ _ _ h.2.2).trans (sigma_tensor ?_ ?_)
        · exact sigma_typedImage_routeNest W (routeTr κ a N) (hct a N hN) _ _
            ((congrArg (typedName V (routeTr κ a N)) hρ').trans (typedName_routeTr_eq (m₀ := m₀) s hN a ρ))
            h.2.2.1
        · exact sigma_id (word_routeLetterAt TD s f conj a N ρ)

include hcs hct hm₀ mate hI in
/-- **The typed image of the bent strip of the route is the bent strip of the states** (Lemmas 14.24 and 14.37):
at the right lift `ρ` of the current `N`, the bent transport of the states from the state `typedName V N ρ`
through `Y`, its gates the cups `stateCup` followed by the letter transports of the states. -/
theorem sigma_typedImage_routeBent (Y : Word) (N : ℕ) (hN : cur N) (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (routeBent H f conj Y N)) :
    (⟨_, _, LiftedLetters.typedImage I ρ (routeBent H f conj Y N) h⟩ :
        Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, trNest (R := TD.datum f conj) (stateLo TD s) (stateCl TD s cur m₀) (stateTr κ s cur m₀)
        (stateTp TD H s hTC f conj cur m₀) (stateTp_input TD H s hTC f conj hcs hm₀)
        (stateTp_output TD H s hTC f conj hcs hct hm₀) (stateCup TD s f conj mate) Y (typedName V N ρ)⟩ :=
  sigma_typedImage_routeNest TD H s hTC f conj hcs hct hm₀ mate I hI Y.reverse N hN ρ _ rfl h

end Image

/-! ## The bent strip of the route is untwisted -/

section UntwistedParts

/-- **The genuine cup of the dual of a letter is untwisted** under the mate law: the permutations of a letter and of
its dual are inverse. -/
theorem untwisted_dualCup {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H]
    (τ : Fin R.letters → H) (lo' : Letter → Fin R.letters) (hdual : ∀ a, lo' (dualLetter a) = R.dual (lo' a))
    (hτ : ∀ a, τ (lo' (dualLetter a)) = (τ (lo' a))⁻¹) (y : Letter) :
    SymPlGH.Evaluation.Odd.Record.Expr.Untwisted τ (dualCup lo' (letterCupOf lo' hdual) y) := by
  unfold dualCup letterCupOf
  rw [untwisted_castTarget, untwisted_castTarget, untwisted_castSource]
  show wordPerm τ (R.signature.input (datumCup R (lo' (dualLetter y)))) =
    wordPerm τ (R.signature.output (datumCup R (lo' (dualLetter y))))
  rw [datumCup_input, datumCup_output, ← hdual]
  simp only [wordPerm_nil, wordPerm_cons, one_mul, hτ, inv_mul_cancel]

/-- **A letter transport whose two words have one permutation is untwisted.** -/
theorem untwisted_transportLeafS {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (τ : Fin n → H)
    (lo : ℕ → Letter → Fin n) (cl : ℕ → Fin n) (tr : Letter → ℕ → ℕ) (tp : Letter → ℕ → Fin S.coupons)
    (tin : ∀ x M, S.input (tp x M) = [lo M x, cl M]) (tout : ∀ x M, S.output (tp x M) = [cl (tr x M), lo M x])
    (x : Letter) (M : ℕ) (h : wordPerm τ [lo M x, cl M] = wordPerm τ [cl (tr x M), lo M x]) :
    SymPlGH.Evaluation.Odd.Record.Expr.Untwisted τ (transportLeafS lo cl tr tp tin tout x M) := by
  change SymPlGH.Evaluation.Odd.Record.Expr.Untwisted τ (castTarget (tout x M) (castSource (tin x M)
    (SymPlGH.Evaluation.Odd.Record.Expr.coupon (tp x M))))
  rw [untwisted_castTarget, untwisted_castSource]
  change wordPerm τ (S.input (tp x M)) = wordPerm τ (S.output (tp x M))
  rw [tin x M, tout x M]
  exact h

end UntwistedParts

section Untwisted

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)

include hcs hct mate in
/-- **A gate of the bent strip of the route at a current is untwisted** (Lemma 14.24): the cup of a dual letter and
the letter transport between currents have the difference `1`. -/
theorem untwisted_routeGate (a : Letter) {N : ℕ} (hN : cur N) :
    Expr.Untwisted (routeLifted TD f conj s).σ (trGate (R := C₀.datum f conj) (fun _ x => C₀.lo x)
      (fun M => C₀.lo (M, false)) (routeTr κ) (H.tp f conj) (fun x M => H.tp_input f conj x M)
      (fun x M => H.tp_output f conj x M) (fun _ => routeBentCup C₀ f conj) a N) := by
  have hk : wordPerm (routeLifted TD f conj s).σ [C₀.lo a, C₀.lo (N, false)] =
      wordPerm (routeLifted TD f conj s).σ [C₀.lo (routeTr κ a N, false), C₀.lo a] := by
    simp only [wordPerm_cons, wordPerm_nil, routeLifted_σ_cur TD s f conj hcs (C₀ := C₀) hN,
      routeLifted_σ_cur TD s f conj hcs (C₀ := C₀) (hct a N hN), one_mul, mul_one]
  exact ⟨⟨untwisted_dualCup (R := C₀.datum f conj) (routeLifted TD f conj s).σ C₀.lo
      (C₀.lo_dual_datum (f := f) (conj := conj)) (routeLifted_σ_lo_dual TD f conj s C₀ mate) a, trivial⟩,
    trivial, untwisted_transportLeafS (S := (C₀.datum f conj).signature) (routeLifted TD f conj s).σ _ _ _ _ _ _ a N
      hk⟩

include hcs hct mate in
/-- **The nested subdivision of the route over a word read from the right is untwisted** at a current. -/
theorem untwisted_routeNest : ∀ (W : Word) {N : ℕ}, cur N →
    Expr.Untwisted (routeLifted TD f conj s).σ (PortNest.nestStrip (R := C₀.datum f conj)
      (fun y _ => C₀.lo (dualLetter y)) (fun y _ => C₀.lo y) (routeTr κ) (portW := fun M => [C₀.lo (M, false)])
      (trGate (R := C₀.datum f conj) (fun _ x => C₀.lo x) (fun M => C₀.lo (M, false)) (routeTr κ) (H.tp f conj)
        (fun x M => H.tp_input f conj x M) (fun x M => H.tp_output f conj x M) (fun _ => routeBentCup C₀ f conj))
      W N (SymPlGH.Evaluation.Odd.Record.Expr.id [C₀.lo (innerPort (routeTr κ) W N, false)]))
  | [], _, _ => trivial
  | a :: W, N, hN => ⟨untwisted_routeGate TD H s f conj hcs hct mate a hN, trivial,
      untwisted_routeNest W (hct a N hN), trivial⟩

include hcs hct mate in
/-- **The bent strip of the route is untwisted** at a current Lemma 14.24. -/
theorem untwisted_routeBent (Y : Word) {N : ℕ} (hN : cur N) :
    Expr.Untwisted (routeLifted TD f conj s).σ (routeBent H f conj Y N) :=
  untwisted_routeNest TD H s f conj hcs hct mate Y.reverse hN

end Untwisted

/-! ## The bent strip on the typed letters of a transport entry -/

section Typed

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)

/-- The letter transport of the states, retyped along its words, is its coupon with its words. -/
theorem sigma_transportLeafS {n : ℕ} {S : CouponSignature n} (lo : ℕ → Letter → Fin n) (cl : ℕ → Fin n)
    (tr : Letter → ℕ → ℕ) (tp : Letter → ℕ → Fin S.coupons) (tin : ∀ x M, S.input (tp x M) = [lo M x, cl M])
    (tout : ∀ x M, S.output (tp x M) = [cl (tr x M), lo M x]) (x : Letter) (M : ℕ) :
    (⟨_, _, transportLeafS lo cl tr tp tin tout x M⟩ : Σ u v, OExpr S u v) =
      ⟨_, _, SymPlGH.Evaluation.Odd.Record.Expr.coupon (tp x M)⟩ := by
  change (⟨_, _, castTarget (tout x M) (castSource (tin x M)
    (SymPlGH.Evaluation.Odd.Record.Expr.coupon (tp x M)))⟩ : Σ u v, OExpr S u v) = _
  rw [sigma_castTarget, sigma_castSource]

include hcs hct hm₀ mate in
/-- **The gate of the states at a typed letter is the gate at the letter it types** (Lemma 13.25): when the untyped
letter of the typed letter is the canonical letter of the letter. -/
theorem sigma_stateGate_typed {yt a : Letter} (hya : untypeL yt = canonLetter κ.names a) (P : ℕ) :
    (⟨_, _, trGate (R := TD.datum f conj) (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀)
        (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
        (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCupG TD s f conj mate) yt P⟩ :
        Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, trGate (R := TD.datum f conj) (stateLo TD s) (stateCl TD s cur m₀) (stateTr κ s cur m₀)
        (stateTp TD H s hTC f conj cur m₀) (stateTp_input TD H s hTC f conj hcs hm₀)
        (stateTp_output TD H s hTC f conj hcs hct hm₀) (stateCup TD s f conj mate) a P⟩ := by
  have htr : stateTrT κ s cur m₀ yt P = stateTr κ s cur m₀ a P := by
    rw [stateTrT, hya, stateTr_canon κ s cur m₀ C₀.names_pos]
  have hfar : stateLoT TD s (stateTrT κ s cur m₀ yt P) (dualLetter yt) =
      stateLo TD s (stateTr κ s cur m₀ a P) (dualLetter a) := by
    rw [htr]
    change stateLo TD s _ (dualLetter (untypeL yt)) = _
    rw [hya, ← canonLetter_dualLetter, stateLo_canon TD s C₀.names_pos]
  have hdual : stateLoT TD s P yt = stateLo TD s P a := by
    rw [stateLoT, hya, stateLo_canon TD s C₀.names_pos]
  have hlet : stateLetT κ s P yt = stateLet κ s P a := by
    change stateLet κ s P (untypeL yt) = _
    rw [hya]
    unfold stateLet
    rw [canonLetter_idem C₀.names_pos]
  have htp : stateTpT TD H s hTC f conj cur m₀ yt P = stateTp TD H s hTC f conj cur m₀ a P := by
    rw [stateTpT, hya, stateTp_canon TD H s hTC f conj cur m₀ C₀.names_pos]
  have hcup : (⟨_, _, stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate P yt⟩ :
      Σ u v, OExpr (TD.datum f conj).signature u v) = ⟨_, _, stateCup TD s f conj (cur := cur) (m₀ := m₀) mate P a⟩ :=
    (sigma_castTarget _ _).trans ((congrArg (fun x => (⟨_, _, letterCupOf (R := TD.datum f conj) TD.lo
      (TD.lo_dual_datum (f := f) (conj := conj)) (dualLetter x)⟩ : Σ u v, OExpr (TD.datum f conj).signature u v))
      hlet).trans (sigma_castTarget _ _).symm)
  have hleaf : (⟨_, _, transportLeafS (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀)
      (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
      (stateTpT_output TD H s hTC f conj hcs hct hm₀) yt P⟩ : Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, transportLeafS (stateLo TD s) (stateCl TD s cur m₀) (stateTr κ s cur m₀)
        (stateTp TD H s hTC f conj cur m₀) (stateTp_input TD H s hTC f conj hcs hm₀)
        (stateTp_output TD H s hTC f conj hcs hct hm₀) a P⟩ :=
    (sigma_transportLeafS _ _ _ _ _ _ _ _).trans ((congrArg (fun k =>
      (⟨_, _, SymPlGH.Evaluation.Odd.Record.Expr.coupon k⟩ : Σ u v, OExpr (TD.datum f conj).signature u v)) htp).trans
      (sigma_transportLeafS _ _ _ _ _ _ _ _).symm)
  exact sigma_comp
    (sigma_tensor (u₁ := []) (u₂ := [stateCl TD s cur m₀ P]) (u₁' := []) (u₂' := [stateCl TD s cur m₀ P]) hcup
      (sigma_id rfl))
    (sigma_tensor (u₁ := [stateLoT TD s (stateTrT κ s cur m₀ yt P) (dualLetter yt)])
      (u₂ := [stateLoT TD s P yt, stateCl TD s cur m₀ P])
      (u₁' := [stateLo TD s (stateTr κ s cur m₀ a P) (dualLetter a)])
      (u₂' := [stateLo TD s P a, stateCl TD s cur m₀ P]) (sigma_id (congrArg (fun x => [x]) hfar)) hleaf)

include hcs hct hm₀ mate in
/-- **The nested subdivision of the states on typed letters is the nested subdivision on the letters they type**
(Lemma 13.25): when the untyped letters of the typed word are the canonical letters of the word. -/
theorem sigma_stateNest_typed : ∀ (Wt W : Word), Wt.map untypeL = W.map (canonLetter κ.names) → ∀ P P' : ℕ,
    P = P' →
    (⟨_, _, PortNest.nestStrip (R := TD.datum f conj)
        (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y)) (fun y M => stateLoT TD s M y)
        (stateTrT κ s cur m₀) (portW := fun M => [stateCl TD s cur m₀ M])
        (trGate (R := TD.datum f conj) (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀)
          (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
          (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCupG TD s f conj mate))
        Wt P (SymPlGH.Evaluation.Odd.Record.Expr.id [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) Wt P)])⟩ :
        Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, PortNest.nestStrip (R := TD.datum f conj)
        (fun y M => stateLo TD s (stateTr κ s cur m₀ y M) (dualLetter y)) (fun y M => stateLo TD s M y)
        (stateTr κ s cur m₀) (portW := fun M => [stateCl TD s cur m₀ M])
        (trGate (R := TD.datum f conj) (stateLo TD s) (stateCl TD s cur m₀) (stateTr κ s cur m₀)
          (stateTp TD H s hTC f conj cur m₀) (stateTp_input TD H s hTC f conj hcs hm₀)
          (stateTp_output TD H s hTC f conj hcs hct hm₀) (stateCup TD s f conj mate))
        W P' (SymPlGH.Evaluation.Odd.Record.Expr.id [stateCl TD s cur m₀ (innerPort (stateTr κ s cur m₀) W P')])⟩
  | [], [], _, P, _, hP => by subst hP; rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | yt :: Wt, a :: W, h, P, _, hP => by
      subst hP
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hya, hW⟩ := h
      have htr : stateTrT κ s cur m₀ yt P = stateTr κ s cur m₀ a P := by
        rw [stateTrT, hya, stateTr_canon κ s cur m₀ C₀.names_pos]
      have hfar : stateLoT TD s (stateTrT κ s cur m₀ yt P) (dualLetter yt) =
          stateLo TD s (stateTr κ s cur m₀ a P) (dualLetter a) := by
        rw [htr]
        change stateLo TD s _ (dualLetter (untypeL yt)) = _
        rw [hya, ← canonLetter_dualLetter, stateLo_canon TD s C₀.names_pos]
      have hdual : stateLoT TD s P yt = stateLo TD s P a := by
        rw [stateLoT, hya, stateLo_canon TD s C₀.names_pos]
      exact sigma_comp (sigma_stateGate_typed TD H s hTC f conj hcs hct hm₀ mate hya P)
        (sigma_tensor (sigma_id (congrArg (fun x => [x]) hfar))
          (sigma_tensor (sigma_stateNest_typed Wt W hW _ _ htr) (sigma_id (congrArg (fun x => [x]) hdual))))

variable (I : (routeLifted TD f conj s).CouponImage (routeMat C₀ f conj)) (hI : I.coupon = routeTypedCoupon hTC)

include hcs hct hm₀ mate hI in
/-- **At a transport entry of the route, the bent strip on the typed letters of the port word is the typed image of the
bent strip of the route** (Lemmas 14.24 and 14.37): at a key whose port word is the typed word of `Y N` at its
left lift, the travelling part of the port word is the typed word of `Y`, its last letter the current `N` at the right
lift `ρ`, and the bent strip of the transport node at the typed datum on them is the typed image at `ρ` of the bent
strip of `N` through `Y` (`sigma_typedImage_routeBent`, `sigma_stateNest_typed`). -/
theorem sigma_typedImage_routeBent_key (hcanon : ∀ m, cur m → canonName κ.names m = m) (Y : Word) (N : ℕ)
    (hN : cur N) (ρ : Equiv.Perm V) (hU : Expr.Untwisted (routeLifted TD f conj s).σ (routeBent H f conj Y N))
    (P' : DecoProgram) (i : ℕ) (fb : Bool)
    (hpw : pw (eraseDecorated P') i (!fb) = typedWordAt (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s)
      (Y ++ [(N, false)]) (leftLift (routeLifted TD f conj s).σ ((Y ++ [(N, false)]).map C₀.lo) ρ)) :
    (⟨_, _, trNest (R := TD.datum f conj) (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀)
        (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
        (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCupG TD s f conj mate)
        (pw (eraseDecorated P') i (!fb)).dropLast (lastCur (pw (eraseDecorated P') i (!fb)))⟩ :
        Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, LiftedLetters.typedImage I ρ (routeBent H f conj Y N) hU⟩ := by
  have hσN : (routeLifted TD f conj s).σ (C₀.lo (N, false)) = 1 :=
    routeLifted_σ_cur TD s f conj hcs (C₀ := C₀) hN
  have hlN : wordPerm (routeLifted TD f conj s).σ (Y.map C₀.lo) *
      leftLift (routeLifted TD f conj s).σ ((Y ++ [(N, false)]).map C₀.lo) ρ = ρ := by
    rw [List.map_append, wordPerm_mul_leftLift_append, List.map_singleton, leftLift_cons, hσN, inv_one, one_mul,
      leftLift_nil]
  have hlastL : routeTypedLetter κ.names s (N, false) ρ = (typedName V N ρ, false) := by
    simp [routeTypedLetter, typedLetter, canonLetter, hcanon N hN]
  have hsplit : pw (eraseDecorated P') i (!fb) =
      typedWordAt (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s) Y
          (leftLift (routeLifted TD f conj s).σ ((Y ++ [(N, false)]).map C₀.lo) ρ) ++ [(typedName V N ρ, false)] := by
    rw [hpw, typedWordAt_append, hlN, ← hlastL]
    rfl
  rw [hsplit, List.dropLast_concat, lastCur_snoc]
  refine (sigma_stateNest_typed TD H s hTC f conj hcs hct hm₀ mate _ Y.reverse ?_ (typedName V N ρ)
    (typedName V N ρ) rfl).trans (sigma_typedImage_routeBent TD H s hTC f conj hcs hct hm₀ mate I hI Y N hN ρ hU).symm
  rw [List.map_reverse, List.map_reverse, map_untypeL_typedWordAt TD s f conj]

end Typed

end SymPlGH.Record.Direct
