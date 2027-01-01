module

public import SymPlGH.Even.Direct.TD.TDStripOutputs
public import SymPlGH.Even.Direct.Route.RouteIslandTD
public import SymPlGH.Even.Direct.Typed.TypedWordNodes
public import SymPlGH.Even.Direct.Route.RouteTableLifts

/-!
# The strips of the island cores keep their outputs on their oracle values

Lemma 14.37, at the lifts of the letters (Lemma 14.24).

A strip coupon of an island core is the read gate of its word on a gate family without readers. At the labels read
from the turns of its oracle value (`slotLabels`), when the value is a pair of runs carrying the far word and the
reversed dual word of the strip word, the first run as long as the word, the output of the strip kept on its oracle
value denotes the output selected word of the entry (`stripOutT_keeps_of_readFold`, by `den_stripOutT_of_readFold`).

At the route the typed strip entries are the read gates of the typed strip words on the typed gate family
(`RouteIslandC.tdStrip_entry`), without readers, the gates being forced (`RouteIslandC.readSlots_tdGate`). Where
the oracle value of every strip is such a pair of runs, every strip keeps its output on its oracle value at every
selected word of the typed input word of its entry (`RouteIslandC.routeStrips_keep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} (PT : DecoProgram) (DT : DecoReading RT)
  {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)

/-- **A strip keeps its output on its oracle value** (Lemmas 14.24 and 14.37): when its
entry is the read gate of a word on a gate family without readers, its labels are read from the turns of its oracle
value, and the value is a pair of runs carrying the far word and the reversed dual word, the first run as long as the
word. -/
theorem stripOutT_keeps_of_readFold (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
    (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
      (couponOut k g su).letters = RT.signature.output k)
    (far dualL : Fin RT.letters → Fin RT.letters)
    (nextPort : Fin RT.letters → List (Fin RT.letters) → List (Fin RT.letters))
    (gate : ∀ (a : Fin RT.letters) (Q : List (Fin RT.letters)),
      OExpr RT.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))
    (hgR : ∀ a Q, readSlots (gate a Q) = []) (W Q : List (Fin RT.letters)) {u v : List (Fin RT.letters)}
    (e : OExpr RT.signature u v)
    (hE : (⟨u, v, e⟩ : Σ a b, OExpr RT.signature a b) = ⟨Q, _, readFold far dualL nextPort gate W Q⟩)
    {σo x y : DecoSel RT RT.Perms} (hσo : σo = .cat x y)
    (hlet : (DecoSel.den PT DT (.cat x y)).letters = W.map far ++ (W.map dualL).reverse)
    (hlx : DecoSel.len PT x = W.length) {ℓ : Expr.Labels RT.Perms RT.readerCount e}
    (hℓ : slotLabels (laws := laws) e (selTurns hr (DecoSel.den PT DT σo)) = some ℓ) (s : SelWord RT)
    (hs : s.letters = u) :
    DecoSel.den PT DT (stripOutT PT σo (outSel couponOut e ℓ s)) = outSel couponOut e ℓ s := by
  subst hσo
  obtain ⟨hc, hv⟩ := slotLabels_spec hℓ
  refine den_stripOutT_of_readFold PT DT couponOut couponLetters far dualL nextPort gate hgR W Q e hE ℓ hc x y ?_ hlet
    hlx s hs
  rw [hv]
  unfold selTurns
  rw [List.map_map]
  rfl

end Generic

/-! ## The strips of the route -/

section Route

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

/-- Casting the source does not change the read slots. -/
theorem readSlots_castSourceO {n : ℕ} {S : CouponSignature n} {u u' v : List (Fin n)} (h : u = u')
    (e : OExpr S u v) : readSlots (castSource h e) = readSlots e := by
  subst h
  rfl

/-- Casting the target does not change the read slots. -/
theorem readSlots_castTargetO {n : ℕ} {S : CouponSignature n} {u v v' : List (Fin n)} (h : v = v')
    (e : OExpr S u v) : readSlots (castTarget h e) = readSlots e := by
  subst h
  rfl

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj))

/-- **The gates of the island cores have no readers**: they are forced by the natural coupons. -/
theorem readSlots_gateOf (a : Fin (C.datum f conj).letters) (Q : List (Fin (C.datum f conj).letters)) :
    readSlots (D.gate a Q) = [] :=
  readSlots_of_forcedBy _ (D.gateForced a Q)

/-- **The typed gates have no readers**: at a matched pair the typed image of a gate, at any other pair the cup
extension of the port. -/
theorem readSlots_tdGate (a : Fin (TD.datum f conj).letters)
    (Q : List (Fin (TD.datum f conj).letters)) : readSlots (D.tdGate I a Q) = [] := by
  unfold tdGate typedGate
  split
  · exact (readSlots_castSourceO _ _).trans ((readSlots_castTargetO _ _).trans
      ((readSlots_typedImage _ _ _ _).trans (D.readSlots_gateOf _ _)))
  · refine (readSlots_castTargetO _ _).trans ?_
    unfold cupGate datumCupE
    simp only [readSlots_castSource, readSlots_castTarget, readSlots, List.map_nil, List.nil_append]

variable {PT : DecoProgram} {DT : DecoReading (TD.datum f conj)} {d : ℕ}
  (hr : ∀ a, (TD.datum f conj).readerCount a ≤ d)
  (couponOut : Fin (TD.datum f conj).signature.coupons → (TD.datum f conj).Perms → SelWord (TD.datum f conj) →
    SelWord (TD.datum f conj))

/-- **Every strip of the route keeps its output on its oracle value** (Lemmas 14.24 and 14.37):
where a condition `Qc` at a
strip coupon gives an oracle value that is a pair of runs carrying the far word and the
reversed dual word of the typed strip word, the first run as long as the strip word (`hOrS`), the strip kept on its
oracle value outputs the output selected word of the typed image of its entry at the labels of the slots of the value,
on every selected word of the typed input word of the entry. -/
theorem routeStrips_keep
    (couponLetters : ∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
      (couponOut k g su).letters = (TD.datum f conj).signature.output k)
    (ws : WordProgram) (trLabel : ℕ) (Or : ℕ → DecoSel (TD.datum f conj) (TD.datum f conj).Perms)
    {Qc : CExpr (C.datum f conj).signature → List (Fin d) → ℕ → Equiv.Perm V → Prop}
    (hOrS : ∀ c y off ρ, Qc c y off ρ → ∀ l a b, c = .table l a b → D.stripL l = true → l ≠ trLabel →
      ∀ W, D.stripOf l (portWordAt ws a) (portWordAt ws b) = some W → ∃ x z, Or off = .cat x z ∧
        SelWord.letters (DecoSel.den PT DT (.cat x z)) =
          ((routeLifted TD f conj s).word W ρ).map D.tdFar ++
            (((routeLifted TD f conj s).word W ρ).map D.tdDual).reverse ∧
        DecoSel.len PT x = W.length) :
    ∀ c y off ρ, Qc c y off ρ → ∀ l a b, c = .table l a b → l ≠ trLabel → D.stripL l = true →
      ∀ e₀ (hU : Expr.Untwisted (routeLifted TD f conj s).σ e₀) ℓ,
        table l (portWordAt ws a) (portWordAt ws b) = some e₀ →
        slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e₀ hU) (selTurns hr (DecoSel.den PT DT (Or off))) =
          some ℓ →
        ∀ sv : SelWord (TD.datum f conj), sv.letters = (routeLifted TD f conj s).word
            ((portWordAt ws a).map C.lo) (leftLift (routeLifted TD f conj s).σ ((portWordAt ws a).map C.lo) ρ) →
          DecoSel.den PT DT (stripOutT PT (Or off) (outSel couponOut (LiftedLetters.typedImage I ρ e₀ hU) ℓ sv)) =
            outSel couponOut (LiftedLetters.typedImage I ρ e₀ hU) ℓ sv := by
  intro c y off ρ hq l a b hc hl hsl e₀ hU ℓ he₀ hℓ sv hsv
  obtain ⟨W', hW', -, hE⟩ := D.tdStrip_entry (I := I) hsl he₀ hU
    (u' := routeTypedWord C TD f conj s (portWordAt ws a) ρ) rfl
  obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.mp hW'
  obtain ⟨x, z, hOr, hlet, hlx⟩ := hOrS c y off ρ hq l a b hc hsl hl W hW
  exact stripOutT_keeps_of_readFold PT DT hr couponOut couponLetters D.tdFar D.tdDual D.tdNext (D.tdGate I)
    (D.readSlots_tdGate I) _ _ _ hE hOr hlet (hlx.trans ((routeLifted TD f conj s).length_word W ρ).symm) hℓ sv
    hsv

end RouteIslandC

end Route

end SymPlGH.Record.Direct
