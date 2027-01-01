module

public import SymPlGH.Even.Direct.Route.RouteMemoHandle

/-!
# The strip banks of the transports of the word handle at the typed datum of the route

Lemma 14.37.

The transports of the states read a word subdivision at the one-letter ports of their currents. So the bank of the
levels of every such subdivision (`PortNest.StripBank`, the hypothesis `hSB` of the word handle at the typed datum of
the route) holds when the probe rows of the typed datum at the input words of length at most `3` lie in the lines of
the probe tables (`stripBank_transport_of_bank`, from `PortNest.stripBank_of_bank` at ports of length `1`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Handle

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀) (hcanon : ∀ m, cur m → canonName κ.names m = m)
  (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C₀ f conj)) (hI : I.coupon = routeTypedCoupon hTC)
  {trLabel : ℕ} {rail : Letter → Bool}
  {table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo))}
  (htable : TransportTableRead (C₀.routeExpansion f conj rail table₀) (fun N => C₀.lo (N, false)) (routeTr κ)
    (H.tp f conj) (H.tp_input f conj) (H.tp_output f conj) trLabel)
  (hcurT : ∀ (u v : Word) (e : OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)),
    table₀ trLabel u v = some e → ∀ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] → cur N)
  {Q : Letter → Prop}
  (hQT : ∀ (u v : Word) (e : OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)),
    table₀ trLabel u v = some e → ∀ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] → ∀ y ∈ Y, Q y)
  (ws : WordProgram) {laws : (TD.datum f conj).Laws} {Mo : MoritaLines (TD.datum f conj) laws}
  {hsize : ∀ b, 0 < Mo.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {P' : DecoProgram}
  {D' : DecoReading (TD.datum f conj)} {ET : EvenTables Mo hsize Λ val}
  {couponOut : Fin (TD.datum f conj).signature.coupons → (TD.datum f conj).Perms → SelWord (TD.datum f conj) →
    SelWord (TD.datum f conj)}
  {carries : Fin (TD.datum f conj).signature.coupons → Bool} {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d)
  (hr : ∀ a, (TD.datum f conj).readerCount a ≤ d)

include hcs hct hm₀ mate in
/-- **The strip banks of the transports of the states from a bank of the probe rows** (Lemma 14.37): when
the probe rows of the typed datum at the input words of length at most `3` lie in the lines of the probe tables `Pt`,
the levels of the word subdivision of every transport, at the one-letter port of its current, have their banks. -/
theorem stripBank_transport_of_bank (ML : MultLines Mo hsize) (Pt : ProbeTables Mo hsize Λ val)
    (hbank : ∀ {u v : List (Fin (TD.datum f conj).letters)}
      (e : SymPlGH.Evaluation.Odd.Record.Expr (TD.datum f conj).signature u v)
      (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount e), u.length ≤ 3 →
      (TD.datum f conj).ConsistentNode laws e ℓ → ∀ (h : (TD.datum f conj).Perms) (sv : SelWord (TD.datum f conj))
      (ev : sv.letters = v), (∀ s ∈ sv, Mo.isLine s.1) → ∀ c : Fin Mo.blocks,
      InLinesP Pt.rep (ML.prow e ℓ h sv ev c)) :
    ∀ (Y : Word) (N : ℕ), PortNest.StripBank (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y))
      (fun y M => stateLoT TD s M y) (stateTrT κ s cur m₀) (portW := fun M => [stateCl TD s cur m₀ M])
      (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
        (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
        (stateCupG TD s f conj mate)) ML Pt Y.reverse N
      (SymPlGH.Evaluation.Odd.Record.Expr.id [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) Y.reverse N)]) 1 :=
  fun Y N => PortNest.stripBank_of_bank _ _ _ _ ML Pt 1 (fun _ _ => True) (fun _ _ _ _ _ => ⟨trivial, le_rfl⟩)
    hbank Y.reverse N _ 1 trivial le_rfl

end Handle

end SymPlGH.Record.Direct
