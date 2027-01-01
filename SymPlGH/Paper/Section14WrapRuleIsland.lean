module

public import SymPlGH.Paper.Section14WrapRule
public import SymPlGH.Even.Direct.RouteCore.RouteCoreStripGate

/-!
# Rule 2 at the gates of the island cores (Lemma 14.51)

The wraps of the route are the word subdivisions of the cores of its islands: a letter of a strip is wrapped by its
gate, the cup of the letter beside the leg port with the crossings of the letter with the strands of the port. At a
matched pair the gate kills no nonzero row read at the number of the far letter and the same number of the dual letter,
because the cup of a numbered letter is a nonzero multiple of an isometry between a summand and its image under the
matching and the crossings are unitary on the numbered parts (`RouteIslandC.routeStripGate_facts`, with the range of
the typed strip gates `RouteIslandC.tdGate_selOn_range`).

* `wrapMap_injOn_island`: **the map `Ω` of Rule 2 is injective on the space `𝓜` of the station** at the gates of the
  island cores, when the number of the far letter, moved back by the list of the wrapped disc, is that of the dual
  letter (`x = g(x')`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)

section Island

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V] {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf}
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states) {hTC : TypedCouponsOf TD s C}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
  {nodup : κ.names.Nodup} {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)]}
  {rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z]}
  {line : Fin (C.datum f conj).letters → Bool} {ℓ₀' : Fin (C.datum f conj).letters}
  (hgate : ∀ a Q, (⟨_, _, D.gate a Q⟩ : Σ u v, OExpr (C.datum f conj).signature u v) =
    ⟨_, _, stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀' a Q⟩)
  (hne : legW C f conj T false ≠ legW C f conj T true)
  (hA : ∀ sh, T.L.strand sh ∈ κ.names) (hrail : ∀ sh, s (T.L.strand sh, true) = 1)
  (data : ∀ sh z ρ t, TD.SwapGateData t (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ))
    (typedLetter s (T.L.strand sh, true) ρ) (typedLetter s (T.L.strand sh, true) (railLineLift s κ.names z ρ))
    (C.couponTable (rotIdx sh z)))
  (hcode : ∀ sh z ρ, TD.LetterCode (TD.lo (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ)))
    (TD.lo (typedLetter s (T.L.strand sh, true) ρ))
    (TD.lo (typedLetter s (T.L.strand sh, true) (railLineLift s κ.names z ρ)))
    ((railSwapMatrix TD C s (rotIdx sh) (T.L.strand sh, true) z ρ).map L.complexEmbedding))
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (rotTable : ∀ sh, ∀ z : Letter, z.1 ∈ κ.names → ∀ o i, C.couponTable (rotIdx sh z) o i = rotRailEntry T sh z o i)
  (hdim : ∀ a : Letter, a.1 ∈ κ.names → (C.datum f conj).letterDim (loD C f conj a) = T.alphabet.dim a.1)

include hI mate hfT hc hgate hne hA hrail data hcode hf rotTable hdim in
/-- **Rule 2 at the gates of the island cores: `Ω` is injective** (Lemma 14.51). At a matched pair `(a, Q)` of a strip
of an island core, with consistent labels of its gate, the map `Ω` of the wrap of a disc with the port `Q`, the front
`wX`, the front numbers `tX` and the list `g`, at the station `c` and its image `c₂` under the matching of the dual
letter, is injective on the space `𝓜` of the station, when the number `i` of the far letter moved back by `g` is the
number `j` of the dual letter. The lines of the datum meet every block (`hrow`), the letters of the strips are old
letters whose typed letters and their duals are lines, and the letters of the front are lines. -/
theorem wrapMap_injOn_island
    {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
    {readers : Fin (2 * κ.names.length) → ℕ}
    {hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a}
    {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
    (hrow : ∀ b, M.isLine b → ∀ (i : Fin ((TD.datum f conj).readerCount b)) c, ∃ c', 0 < M.mult b i c c')
    (hold : ∀ a, D.good a → (gateLetter C f conj line ℓ₀' a).1 ∈ T.oldLetters)
    (hlineG : ∀ a, D.good a → ∀ ρ, M.isLine (TD.lo (routeTypedLetter κ.names s (gateLetter C f conj line ℓ₀' a) ρ)))
    (hlineG' : ∀ a, D.good a → ∀ ρ, M.isLine ((TD.datum f conj).dual
      (TD.lo (routeTypedLetter κ.names s (gateLetter C f conj line ℓ₀' a) ρ))))
    (hTw : TwistLaws (TD.datum f conj) B act)
    (hT : TwistsLetters B (routeLifted TD f conj s) laws)
    (hR : TwistsReaders B (routeLifted TD f conj s) readers hreaders)
    (ρ : Equiv.Perm V) (a : Fin (C.datum f conj).letters) (Q : List (Fin (C.datum f conj).letters))
        (hgood : D.StripGood a Q)
    (ℓg : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers
      ((C.datum f conj).toMirrors (D.gate a Q)))
    (hcons : (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
      ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers ρ
      ((C.datum f conj).toMirrors (D.gate a Q)) ℓg)
    {wX : List (Fin (C.datum f conj).letters)} (i : Fin (readers (D.far a))) (j : Fin (readers (D.dualL a)))
    (tX : TSel readers) (htX : tX.letters = wX) (g : (TD.datum f conj).Perms)
    (hdiag : (finCongr (hreaders (leftLift (routeLifted TD f conj s).σ [D.far a]
        (leftLift (routeLifted TD f conj s).σ (wX ++ [D.dualL a]) ρ)) (D.far a))
      ((TD.datum f conj).readerAct g⁻¹ ((routeLifted TD f conj s).lo (leftLift (routeLifted TD f conj s).σ [D.far a]
        (leftLift (routeLifted TD f conj s).σ (wX ++ [D.dualL a]) ρ)) (D.far a))
        (finCongr (hreaders (leftLift (routeLifted TD f conj s).σ [D.far a]
          (leftLift (routeLifted TD f conj s).σ (wX ++ [D.dualL a]) ρ)) (D.far a)).symm i))).val = j.val)
    (hl : ∀ x ∈ (routeLifted TD f conj s).selWord readers hreaders ([⟨D.far a, i⟩] ++ (tX ++ [⟨D.dualL a, j⟩]))
      (leftLift (routeLifted TD f conj s).σ ([D.far a] ++ (wX ++ [D.dualL a])) ρ), M.isLine x.1)
    (c c₂ : Fin M.blocks)
    (hc₂ : M.leftOf [wrapSlot (routeLifted TD f conj s) readers hreaders
      (leftLift (routeLifted TD f conj s).σ [D.dualL a] ρ) (D.dualL a) j] c = some c₂) :
    Set.InjOn (wrapMap ML (routeLifted TD f conj s) (routeMatM C f conj) B readers hreaders
        (ML.lmatM ((routeLifted TD f conj s).typedVal laws (routeMatM C f conj) B readers hreaders
          (leftLift (routeLifted TD f conj s).σ Q ρ * 1) ρ ((C.datum f conj).toMirrors (D.gate a Q)) ℓg 1 1))
        ρ (leftLift (routeLifted TD f conj s).σ (wX ++ [D.dualL a]) ρ) g (D.far a) (D.dualL a) (D.nextPort a Q) i j c
        c₂)
      (stationSpace ML (routeLifted TD f conj s) B readers hreaders
        (leftLift (routeLifted TD f conj s).σ [D.dualL a] ρ) (D.nextPort a Q) wX tX htX g c₂) :=
  wrapMap_injOn hTw hT hR ρ (D.far a) (D.dualL a) i j tX htX g _
    (fun G hG h0 => ((D.routeStripGate_facts hTw ML
      (fun sh a hP ha l sf sd hsd ℓ hcn => D.tdGate_selOn_range hI mate hfT hc hTw.one hgate hne hA hrail data hcode
        hf rotTable hdim ML hrow sh hP ha (hold a ha) (hlineG a ha) (hlineG' a ha) l rfl rfl sf sd hsd ℓ hcn)
      (fun sh _ hP ha l sf sd hsd ℓ hcn => D.tdGate_selOn_kill hI mate hfT hc hTw.one hgate hne hA hrail data hcode
        sh hP ha l rfl rfl sf sd hsd ℓ hcn)) ρ a Q hgood ℓg hcons _ 1 1 _ j).1 hdiag G hG h0)
    hl hrow c c₂ hc₂

end Island

end SymPlGH.Paper.StepsDiscs
