module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreStrips
public import SymPlGH.Evaluation.Odd.Record.TypeLift

/-!
# The gates of the island cores are forced at the typed datum

Section 14 (at a gate the permutations of the two words agree. Cabling the respective code
equations proves naturality for the frame at each of these maps. Such a map needs no nontrivial
list; the rail coupons `.rot` have no change of sort), Lemmas 14.24, 14.34 and 14.37.

The forcing of the gates of an island core is a structural fact: a gate is built from the rail coupons, the genuine cups
and caps and identities, and a read gate adds read layers. Stated for any law of the coupons (`ForcedBy`,
`ForcedRBy`), it holds at the typed datum of the route, where the law of a coupon is its naturality at every right lift
in the labelled frame (`RouteLiftNatural`, `RecordDatum.LiftNatural`): the gates, the strip gates and the strip and
leaf entries of both shores are forced at the typed datum when the rail coupons and the genuine cups and caps are
natural there at every lift (`liftForced_rotC`, `liftForced_legGate`, `liftForced_stripGate`, `slAtOf_liftForcedR`,
`dlAtOf_liftForcedR`).

* `ForcedBy`, `ForcedRBy`: every coupon satisfies the law and there is no reader, or readers only in read layers.
* `forcedBy_gateY`, `forcedRBy_leafFold`, `forcedBy_gateFold`, `forcedRBy_readFold`, `forcedBy_cupGate`: the generic
  gates.
* `forcedBy_legGate`, `forcedRBy_dlEntry`, `forcedBy_stripGate`, `forcedRBy_slEntry`, `slAtOf_forcedRBy`,
  `dlAtOf_forcedRBy`: the gates and the entries of the island cores of the route.
* `RouteLiftNatural`, `LiftForced`, `LiftForcedR` and the statements at the typed datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Forced by a law of the coupons -/

section ForcedByDef

variable {n : ℕ} {S : CouponSignature n} (good : Fin S.coupons → Prop)

/-- **Forced by a law of the coupons**: every coupon satisfies `good` and there is no reader. -/
def ForcedBy : ∀ {u v : List (Fin n)}, OExpr S u v → Prop
  | _, _, .coupon k => good k
  | _, _, .id _ => True
  | _, _, .read _ => False
  | _, _, .comp f g => ForcedBy f ∧ ForcedBy g
  | _, _, .tensor f g => ForcedBy f ∧ ForcedBy g

/-- **Forced by a law of the coupons up to read layers**: every coupon satisfies `good`, and the readers occur only in
a read layer directly after or before an expression forced by `good`. -/
def ForcedRBy : ∀ {u v : List (Fin n)}, OExpr S u v → Prop
  | _, _, .coupon k => good k
  | _, _, .id _ => True
  | _, _, .read _ => False
  | _, _, .comp f g => (ForcedRBy f ∧ ForcedRBy g) ∨ (ForcedBy good f ∧ Expr.IsReadLayer g) ∨
      (Expr.IsReadLayer f ∧ ForcedBy good g)
  | _, _, .tensor f g => ForcedRBy f ∧ ForcedRBy g

variable {good}

theorem forcedBy_castSource {u u' v : List (Fin n)} (h : u = u') (e : OExpr S u v) :
    ForcedBy good (castSource h e) ↔ ForcedBy good e := by
  subst h; rfl

theorem forcedBy_castTarget {u v v' : List (Fin n)} (h : v = v') (e : OExpr S u v) :
    ForcedBy good (castTarget h e) ↔ ForcedBy good e := by
  subst h; rfl

theorem forcedRBy_castSource {u u' v : List (Fin n)} (h : u = u') (e : OExpr S u v) :
    ForcedRBy good (castSource h e) ↔ ForcedRBy good e := by
  subst h; rfl

theorem forcedRBy_castTarget {u v v' : List (Fin n)} (h : v = v') (e : OExpr S u v) :
    ForcedRBy good (castTarget h e) ↔ ForcedRBy good e := by
  subst h; rfl

/-- An expression forced by a law is forced by it up to read layers. -/
theorem forcedRBy_of_forcedBy : ∀ {u v : List (Fin n)} (e : OExpr S u v), ForcedBy good e → ForcedRBy good e
  | _, _, .coupon _, h => h
  | _, _, .id _, h => h
  | _, _, .read _, h => h
  | _, _, .comp f g, h => Or.inl ⟨forcedRBy_of_forcedBy f h.1, forcedRBy_of_forcedBy g h.2⟩
  | _, _, .tensor f g, h => ⟨forcedRBy_of_forcedBy f h.1, forcedRBy_of_forcedBy g h.2⟩

end ForcedByDef

/-- **Forced is forced by the naturality of the coupons.** -/
theorem forced_iff_forcedBy {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) :
    ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v), Forced R laws e ↔ ForcedBy (R.NaturalCoupon laws) e
  | _, _, .coupon _ => Iff.rfl
  | _, _, .id _ => Iff.rfl
  | _, _, .read _ => Iff.rfl
  | _, _, .comp f g => and_congr (forced_iff_forcedBy laws f) (forced_iff_forcedBy laws g)
  | _, _, .tensor f g => and_congr (forced_iff_forcedBy laws f) (forced_iff_forcedBy laws g)

/-! ## The gates are forced by any law that their coupons satisfy -/

section Gates

variable {n : ℕ} {S : CouponSignature n} {good : Fin S.coupons → Prop} {lo : Letter → Fin n} {A : ℕ}
  {rot : ∀ z : Letter, OExpr S [lo z, lo (A, true)] [lo (A, true), lo z]}
  {cup : ∀ b : Letter, OExpr S [] [lo b, lo (dualLetter b)]}
  {cap : ∀ b : Letter, OExpr S [lo (dualLetter b), lo b] []}

section Forcing

variable (hrot : ∀ z, ForcedBy good (rot z)) (hcup : ∀ b, ForcedBy good (cup b))
  (hcap : ∀ b, ForcedBy good (cap b))

include hrot hcup hcap

theorem forcedBy_leftPass (y : Letter) : ForcedBy good (leftPass lo A rot cup cap y) := by
  unfold leftPass
  exact ⟨⟨hcup y, trivial⟩, ⟨⟨trivial, ⟨hrot _, trivial⟩⟩, ⟨trivial, hcap y⟩⟩⟩

theorem forcedBy_rotSnake (y : Letter) : ForcedBy good (rotSnake lo A rot cup cap y) := by
  unfold rotSnake cupDual capDual
  exact ⟨⟨(forcedBy_castTarget _ _).mpr (hcup _), trivial⟩,
    ⟨⟨trivial, ⟨hrot y, trivial⟩⟩, ⟨trivial, (forcedBy_castSource _ _).mpr (hcap _)⟩⟩⟩

theorem forcedBy_rightPass (y : Letter) : ForcedBy good (rightPass lo A rot cup cap y) := by
  unfold rightPass
  exact ⟨⟨hcup _, trivial⟩, ⟨⟨trivial, ⟨forcedBy_rotSnake hrot hcup hcap y, trivial⟩⟩, ⟨trivial, hcap _⟩⟩⟩

omit hcap in
theorem forcedBy_legMid (y : Letter) : ForcedBy good (legMid lo A rot cup y) := by
  unfold legMid
  exact ⟨⟨hcup y, trivial⟩, ⟨trivial, hrot _⟩⟩

/-- **The gate of a letter on the enlarged leg is forced by a law** that its rail coupons, cups and caps satisfy. -/
theorem forcedBy_gateY (y : Letter) : ForcedBy good (gateY lo A rot cup cap y) := by
  unfold gateY
  exact ⟨⟨trivial, ⟨forcedBy_legMid hrot hcup y, trivial⟩⟩,
    ⟨forcedBy_leftPass hrot hcup hcap y, ⟨trivial, forcedBy_rightPass hrot hcup hcap y⟩⟩⟩

end Forcing

section ForcingR

variable (hrot : ∀ z, ForcedBy good (rot z)) (hcup : ∀ b, ForcedRBy good (cup b))
  (hcap : ∀ b, ForcedRBy good (cap b))

include hrot hcup hcap

theorem forcedRBy_leftPass (y : Letter) : ForcedRBy good (leftPass lo A rot cup cap y) := by
  unfold leftPass
  exact Or.inl ⟨⟨hcup y, trivial⟩, Or.inl ⟨⟨trivial, ⟨forcedRBy_of_forcedBy _ (hrot _), trivial⟩⟩,
    ⟨trivial, hcap y⟩⟩⟩

/-- **The enlarged leaf with read cups and caps is forced by a law up to its read layers.** -/
theorem forcedRBy_leafFold (railCap : OExpr S [lo (A, true), lo (A, false)] []) (hrail : ForcedRBy good railCap) :
    ∀ Z : Word, ForcedRBy good (leafFold lo A rot cup cap railCap Z)
  | [] => hrail
  | y :: Z => by
      unfold leafFold
      exact Or.inl ⟨⟨forcedRBy_leftPass hrot hcup hcap y, trivial⟩, ⟨trivial, forcedRBy_leafFold railCap hrail Z⟩⟩

end ForcingR

end Gates

section Folds

variable {L : ExactFieldPresentation} {R : RecordDatum L} {good : Fin R.signature.coupons → Prop}
  (far dualL : Fin R.letters → Fin R.letters)
  (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
  (gate : ∀ (a : Fin R.letters) (Q : List (Fin R.letters)),
    SymPlGH.Evaluation.Odd.Record.Expr R.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))

/-- The gate fold of gates forced by a law is forced by it. -/
theorem forcedBy_gateFold (hgate : ∀ a Q, ForcedBy good (gate a Q)) :
    ∀ (W Q : List (Fin R.letters)), ForcedBy good (gateFold far dualL nextPort gate W Q)
  | [], _ => trivial
  | a :: W, Q => by
      rw [gateFold]
      exact ⟨hgate a Q, ⟨trivial, ⟨forcedBy_gateFold hgate W (nextPort a Q), trivial⟩⟩⟩

/-- **The read gate of gates forced by a law is forced by it up to its read layer** (Lemmas 14.34 and 14.37). -/
theorem forcedRBy_readFold (hgate : ∀ a Q, ForcedBy good (gate a Q)) (W Q : List (Fin R.letters)) :
    ForcedRBy good (readFold far dualL nextPort gate W Q) := by
  unfold readFold
  exact Or.inr (Or.inl ⟨(forcedBy_castTarget _ _).mpr (forcedBy_gateFold far dualL nextPort gate hgate W Q),
    ⟨isReadLayer_readsOn _, ⟨trivial, isReadLayer_readsOn _⟩⟩⟩)

variable (line : Fin R.letters → Bool) (ℓ₀ : Fin R.letters)

theorem forcedBy_datumCupE (hcup : ∀ b, good (datumCup R b)) (b : Fin R.letters) : ForcedBy good (datumCupE R b) := by
  rw [datumCupE, forcedBy_castTarget, forcedBy_castSource]
  exact hcup b

/-- The cup extension of a gate is forced by a law that the cup coupons satisfy. -/
theorem forcedBy_cupGate (hcup : ∀ b, good (datumCup R b)) (a : Fin R.letters) (Q : List (Fin R.letters)) :
    ForcedBy good (cupGate R line ℓ₀ a Q) := by
  rw [cupGate, forcedBy_castSource, forcedBy_castTarget]
  exact ⟨forcedBy_datumCupE hcup _, ⟨trivial, forcedBy_datumCupE hcup _⟩⟩

end Folds

/-! ## The gates and the entries of the island cores of the route -/

section Datum

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {good : Fin (C.datum f conj).signature.coupons → Prop}
  (hcup : ∀ b, good (datumCup (C.datum f conj) b)) (hcap : ∀ b, good (datumCap (C.datum f conj) b))

section Shore

variable {T : ReplayTable L.K} {s : Bool} {rotIdx : Letter → Fin C.coupons}
  {rotIn : ∀ z, (C.couponWords (rotIdx z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)]}
  {rotOut : ∀ z, (C.couponWords (rotIdx z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z]}
  (hrot : ∀ z, good (C.tableCoupon f conj (rotIdx z)))

include hrot in
theorem forcedBy_rotC (z : Letter) : ForcedBy good (rotC C f conj T s rotIdx rotIn rotOut z) := by
  rw [rotC, forcedBy_castTarget, forcedBy_castSource]
  exact hrot z

include hcup in
omit [StarRing L.K] in
theorem forcedBy_cupL (b : Letter) : ForcedBy good (cupL C f conj b) := by
  rw [cupL, letterCupOf, forcedBy_castTarget, forcedBy_castSource]
  exact hcup _

include hcap in
omit [StarRing L.K] in
theorem forcedBy_capL (b : Letter) : ForcedBy good (capL C f conj b) := by
  rw [capL, letterCapOf, forcedBy_castTarget, forcedBy_castSource]
  exact hcap _

include hcup in
omit [StarRing L.K] in
theorem forcedRBy_cupLR (b : Letter) : ForcedRBy good (cupLR C f conj b) :=
  Or.inr (Or.inl ⟨forcedBy_cupL hcup b, isReadLayer_readsOn _⟩)

include hcap in
omit [StarRing L.K] in
theorem forcedRBy_capLR (b : Letter) : ForcedRBy good (capLR C f conj b) :=
  Or.inr (Or.inr ⟨isReadLayer_readsOn _, forcedBy_capL hcap b⟩)

include hcup hcap hrot in
/-- **The gate of a datum letter on the enlarged leg is forced by a law** that the rail coupons and the genuine cups and
caps satisfy. -/
theorem forcedBy_legGate (nodup : κ.names.Nodup) (line : Fin (C.datum f conj).letters → Bool)
    (ℓ₀ : Fin (C.datum f conj).letters) (a : Fin (C.datum f conj).letters) :
    ForcedBy good (legGate C f conj nodup T s rotIdx rotIn rotOut line ℓ₀ a) := by
  rw [legGate, forcedBy_castSource, forcedBy_castTarget]
  exact forcedBy_gateY (forcedBy_rotC hrot) (forcedBy_cupL hcup) (forcedBy_capL hcap) _

include hcup hcap hrot in
/-- **The enlarged leaf is forced by a law up to its read layers.** -/
theorem forcedRBy_dlEntry (Z : Word) : ForcedRBy good (dlEntry C f conj T s rotIdx rotIn rotOut Z) := by
  rw [dlEntry, forcedRBy_castSource]
  exact forcedRBy_leafFold (forcedBy_rotC hrot) (forcedRBy_cupLR hcup) (forcedRBy_capLR hcap) _
    (forcedRBy_of_forcedBy _ (forcedBy_capL hcap _)) Z

end Shore

section Families

variable {nodup : κ.names.Nodup} {T : ReplayTable L.K} {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ s z, (C.couponWords (rotIdx s z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)]}
  {rotOut : ∀ s z, (C.couponWords (rotIdx s z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z]}
  {line : Fin (C.datum f conj).letters → Bool} {ℓ₀ : Fin (C.datum f conj).letters}
  (hrot : ∀ s z, good (C.tableCoupon f conj (rotIdx s z)))

include hcup hcap hrot

/-- **Every gate of the strip family is forced by a law** that the rail coupons of both shores and the genuine cups and
caps satisfy. -/
theorem forcedBy_stripGate (a : Fin (C.datum f conj).letters) (Q : List (Fin (C.datum f conj).letters)) :
    ForcedBy good (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀ a Q) := by
  unfold stripGate
  by_cases h₀ : Q = legW C f conj T false
  · rw [dite_eq_left h₀, forcedBy_castSource, forcedBy_castTarget]
    exact forcedBy_legGate hcup hcap (hrot false) nodup line ℓ₀ a
  · rw [dite_eq_right h₀]
    by_cases h₁ : Q = legW C f conj T true
    · rw [dite_eq_left h₁, forcedBy_castSource, forcedBy_castTarget]
      exact forcedBy_legGate hcup hcap (hrot true) nodup line ℓ₀ a
    · rw [dite_eq_right h₁, forcedBy_castTarget]
      exact forcedBy_cupGate line ℓ₀ hcup a Q

/-- **The enlarged strip is forced by a law up to its read layer** (Lemmas 14.34 and 14.37). -/
theorem forcedRBy_slEntry (s : Bool) (Y : Word) (hY : ∀ y ∈ Y, line (loD C f conj y) = true) :
    ForcedRBy good (slEntry C f conj nodup T rotIdx rotIn rotOut line ℓ₀ s Y hY) := by
  rw [slEntry, forcedRBy_castTarget]
  exact forcedRBy_readFold _ _ _ _ (fun a Q => forcedBy_stripGate hcup hcap hrot a Q) _ _

/-- The strip entries are forced by a law up to their read layers. -/
theorem slAtOf_forcedRBy :
    ∀ s Y e, slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀ s Y = some e → ForcedRBy good e := by
  intro s Y e he
  obtain ⟨h, rfl⟩ := slAtOf_eq he
  exact forcedRBy_slEntry hcup hcap hrot s Y h.2

/-- The leaf entries are forced by a law up to their read layers. -/
theorem dlAtOf_forcedRBy :
    ∀ s Z e, dlAtOf C f conj T rotIdx rotIn rotOut s Z = some e → ForcedRBy good e := by
  intro s Z e he
  obtain ⟨-, rfl⟩ := dlAtOf_eq he
  exact forcedRBy_dlEntry hcup hcap (hrot s) Z

end Families

end Datum

/-! ## At the typed datum -/

section Typed

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  (C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf) (f : ℂ → L.K) (conj : L.K →+* L.K)
  (s : Letter → Equiv.Perm V) (laws : (TD.datum f conj).Laws)
  (B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K)

/-- **A coupon of the route natural at the typed datum** (Section 14): at every right lift, its matrix read
between the passages of the typed datum through its two words at their left lifts is twisted by the twist of its node
alone. -/
def RouteLiftNatural (k : Fin (C.datum f conj).signature.coupons) : Prop :=
  ∀ ρ, (TD.datum f conj).LiftNatural laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
    ((routeLifted TD f conj s).passage laws) (routeMat C f conj) B ρ k

/-- **Forced at the typed datum**: every coupon natural at the typed datum at every lift, no reader. -/
abbrev LiftForced {u v : List (Fin (C.datum f conj).letters)} (e : OExpr (C.datum f conj).signature u v) : Prop :=
  ForcedBy (RouteLiftNatural TD C f conj s laws B) e

/-- **Forced at the typed datum up to read layers.** -/
abbrev LiftForcedR {u v : List (Fin (C.datum f conj).letters)} (e : OExpr (C.datum f conj).signature u v) : Prop :=
  ForcedRBy (RouteLiftNatural TD C f conj s laws B) e

variable {TD C f conj s laws B}
  (hcup : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCup (C.datum f conj) b))
  (hcap : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCap (C.datum f conj) b))

/-- **The rail coupon of a letter is forced at the typed datum** when it is natural there at every lift. -/
theorem liftForced_rotC {T : ReplayTable L.K} {sh : Bool} {rotIdx : Letter → Fin C.coupons}
    {rotIn : ∀ z, (C.couponWords (rotIdx z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)]}
    {rotOut : ∀ z, (C.couponWords (rotIdx z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z]}
    (natural : ∀ z, RouteLiftNatural TD C f conj s laws B (C.tableCoupon f conj (rotIdx z))) (z : Letter) :
    LiftForced TD C f conj s laws B (rotC C f conj T sh rotIdx rotIn rotOut z) :=
  forcedBy_rotC natural z

include hcup hcap

/-- **Every gate of the strip family is forced at the typed datum** (Section 14). -/
theorem liftForced_stripGate {nodup : κ.names.Nodup} {T : ReplayTable L.K} {rotIdx : Bool → Letter → Fin C.coupons}
    {rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)]}
    {rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z]}
    {line : Fin (C.datum f conj).letters → Bool} {ℓ₀ : Fin (C.datum f conj).letters}
    (natural : ∀ sh z, RouteLiftNatural TD C f conj s laws B (C.tableCoupon f conj (rotIdx sh z)))
    (a : Fin (C.datum f conj).letters) (Q : List (Fin (C.datum f conj).letters)) :
    LiftForced TD C f conj s laws B (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀ a Q) :=
  forcedBy_stripGate hcup hcap natural a Q

end Typed

end SymPlGH.Record.Direct
