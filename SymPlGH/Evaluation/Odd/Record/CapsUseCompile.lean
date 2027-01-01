module

public import SymPlGH.Evaluation.Odd.Record.CapsUse
public import SymPlGH.Even.Direct.Compile.CompileCupNatural
public import SymPlGH.Evaluation.Odd.Record.CompileBentRead
public import SymPlGH.Evaluation.Odd.Record.BendingDatumMatrices
public import SymPlGH.Evaluation.Odd.Record.BendingShape

/-!
# The caps of the compiled record are natural

Lemma 15.23 (the outside arcs capped by the genuine dualities), Lemma 15.7 (every edge one
coupon `U` inside the tree), Lemma 13.19 (natural coupons).

The cap system of the bent compiled expression with readers uses only genuine caps of letters: the caps of the
letters of the datum with the rotations and the embedded caps of the letters of the datum
(`ExpansionTable.capsUse_bentReadCompiledExpr`). The caps of the letters are natural (`naturalCoupon_capOf`,
`naturalCoupon_datumCap`), and embedding keeps natural coupons (`naturalCoupon_bendEmb`), so the cap system uses
natural coupons (`ExpansionTable.capsNatural_bentReadCompiledExpr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Geometry SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
  SymPlGH.Problem.CaiChen
open Bend SymPlGH.Record.Direct
open scoped Kronecker

namespace Bend

variable {n : ℕ} {S S' : CouponSignature n} {dual : Fin n → Fin n} (B : BendSignature S S' dual)

/-- The embedding of a cap step: the embedded cap coupon. -/
theorem embedExpr_capStep {l r : List (Fin n)} (k : Fin S.coupons) (hk : S.output k = [])
    (rest : Expr S (l ++ [] ++ r) []) :
    embedExpr B (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
      (hk ▸ Expr.coupon k : Expr S (S.input k) [])) (Expr.id r)) rest) =
    Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
      (castExpr (B.emb_input k) ((B.emb_output k).trans hk) (Expr.coupon (B.emb k)))) (Expr.id r))
      (embedExpr B rest) := by
  show Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
    (embedExpr B (hk ▸ Expr.coupon k : Expr S (S.input k) []))) (Expr.id r)) (embedExpr B rest) = _
  rw [embedExpr_castCod]
  simp only [embedExpr]
  rw [castExpr_trans]

/-- The value of a cast expression is heterogeneously equal to the value. -/
theorem value_castExpr_heq {𝕜 : Type} [CommRing 𝕜] (dim : Fin n → ℕ)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜) {u v u' v' : List (Fin n)}
    (hu : u = u') (hv : v = v') (E : Expr S u v) :
    HEq (Expr.value dim mat (castExpr hu hv E)) (Expr.value dim mat E) := by
  subst hu hv
  rfl

/-! ## Cap systems with prescribed cap coupons over a signature -/

/-- **A cap system whose cap coupons satisfy `P`**, over any signature (`RecordDatum.CapsUse` over the signature of
a datum). -/
inductive CapsWith (S : CouponSignature n) (P : Fin S.coupons → Prop) : ∀ {w : List (Fin n)}, Expr S w [] → Prop
  | done : CapsWith S P (Expr.id [])
  | cap {l r : List (Fin n)} (k : Fin S.coupons) (hk : S.output k = []) (rest : Expr S (l ++ [] ++ r) []) :
      P k → CapsWith S P rest →
        CapsWith S P (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
          (hk ▸ Expr.coupon k : Expr S (S.input k) [])) (Expr.id r)) rest)

/-- Cap systems with caps in `P` are invariant under recasting the input word. -/
theorem CapsWith.recastDom {P : Fin S.coupons → Prop} {w w' : List (Fin n)} (e : w = w')
    {c : Expr S w []} (h : CapsWith S P c) : CapsWith S P (recastDom e c) := by
  subst e
  exact h

/-- Cap systems with caps in `P` are invariant under casting the input word. -/
theorem CapsWith.castDom {P : Fin S.coupons → Prop} {w w' : List (Fin n)} (e : w = w')
    {c : Expr S w []} (h : CapsWith S P c) : CapsWith S P (castExpr e rfl c) := by
  subst e
  exact h

/-- A cap in `P` followed by a cap system with caps in `P` is one. -/
theorem CapsWith.castCap {P : Fin S.coupons → Prop} {l r u : List (Fin n)} (k : Fin S.coupons)
    (hin : S.input k = u) (hout : S.output k = []) {rest : Expr S (l ++ [] ++ r) []} (hk : P k)
    (hr : CapsWith S P rest) :
    CapsWith S P (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
      (castExpr hin hout (Expr.coupon k))) (Expr.id r)) rest) := by
  subst hin
  exact CapsWith.cap k hout rest hk hr

/-- The caps of a gap followed by a cap system with prescribed caps use the caps of the letters. -/
theorem closeGap_capsWith {P : Fin S'.coupons → Prop} (hP : ∀ a, P (B.capOf a)) (pre : List (Fin n)) :
    ∀ (ps post : List (Fin n)) (k : Expr S' (pre ++ post) []), CapsWith S' P k →
      CapsWith S' P (closeGap B pre ps post k)
  | [], post, k, hk => by
    simp only [closeGap]
    exact hk.castDom _
  | p :: ps, post, k, hk => by
    simp only [closeGap]
    exact (CapsWith.cap _ (B.capOf_output p) _ (hP p) ((closeGap_capsWith hP pre ps post k hk).castDom _)).castDom _

/-- **The caps of the pairs followed by a cap system with prescribed caps** use the caps of the letters. -/
theorem pairCaps_capsWith {P : Fin S'.coupons → Prop} (hP : ∀ a, P (B.capOf a)) : ∀ (pre : List (Fin n))
    (G : List (List (Fin n) × Fin n)) (fin : List (Fin n)) (rest : Expr S' (pre ++ G.map Prod.snd) []),
      CapsWith S' P rest → CapsWith S' P (pairCaps B pre G fin rest)
  | pre, [], fin, rest, h => by
    simp only [pairCaps]
    exact (closeGap_capsWith B hP _ _ _ _ (h.castDom _)).castDom _
  | pre, (ps, x) :: G, fin, rest, h => by
    simp only [pairCaps]
    exact (closeGap_capsWith B hP _ _ _ _ ((pairCaps_capsWith hP (pre ++ [x]) G fin _ (h.castDom _)).castDom _)).castDom _

/-- **Embedding keeps the prescription of the caps**, along the embedding of the coupons. -/
theorem embedExpr_capsWith {P : Fin S.coupons → Prop} {Q : Fin S'.coupons → Prop} (hPQ : ∀ k, P k → Q (B.emb k))
    {w : List (Fin n)} {c : Expr S w []} (hc : CapsWith S P c) : CapsWith S' Q (embedExpr B c) := by
  induction hc with
  | done => exact CapsWith.done
  | @cap l r k hk rest hPk _ ih =>
    rw [embedExpr_capStep]
    exact CapsWith.castCap _ _ _ (hPQ k hPk) ih

/-- **The caps closing a bent tree state** use the caps of the letters and the embedded caps. -/
theorem bentCaps_capsWith {P : Fin S.coupons → Prop} {Q : Fin S'.coupons → Prop} (hcap : ∀ a, Q (B.capOf a))
    (hPQ : ∀ k, P k → Q (B.emb k)) {w : List (Fin n)} (y : TreeSyn S w) {c : Expr S w []}
    (hc : CapsWith S P c) : CapsWith S' Q (bentCaps B y c) :=
  (pairCaps_capsWith B hcap [] (y.bend B).gaps (y.bend B).fin _
    ((embedExpr_capsWith B hPQ hc).castDom (by simp [(y.bend B).letters]))).castDom (by simp)

end Bend

variable {L : ExactFieldPresentation}

namespace RecordDatum

variable {R : RecordDatum L}

/-- A cap system with prescribed caps over the signature of a datum. -/
theorem capsUse_of_capsWith {P : Fin R.signature.coupons → Prop} {w : List (Fin R.letters)}
    {c : Expr R.signature w []} (h : CapsWith R.signature P c) : R.CapsUse P c := by
  induction h with
  | done => exact CapsUse.done
  | cap k hk rest hPk _ ih => exact CapsUse.cap k hk rest hPk ih

variable (hdual : ∀ a, R.dual (R.dual a) = a)

end RecordDatum

/-! ## The compiled cap systems -/

namespace ExpansionTable

variable {R : RecordDatum L} {q : ℕ} {Pr : Presentation q q} {Res : ResiduePalette Pr} {N : ℕ} [NeZero N]
  {embed : Pr.field.K →+* L.K}
variable (T : ExpansionTable R Pr Res N embed)

/-- **The cap system of the cap order uses the genuine caps of the letters.** -/
theorem capsWith_capSys {P : Fin R.signature.coupons → Prop} (hP : ∀ b, P (R.capSig b)) :
    ∀ (bs : List (LegLabel N)) (pos : List ℕ) (c : Expr R.signature (T.legs (bs.map relabel)) []),
      T.capSys bs pos = some c → CapsWith R.signature P c
  | bs, [], c, h => by
    unfold capSys at h
    split_ifs at h with hb
    · cases h
      subst hb
      exact CapsWith.done
  | bs, i :: rest, c, h => by
    unfold capSys at h
    split_ifs at h with hc
    · obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp h
      exact CapsWith.recastDom _ (CapsWith.cap _ _ _ (hP _) (CapsWith.recastDom _ (capsWith_capSys hP _ rest c' hc')))
    · exact capsWith_capSys hP bs rest c h

/-- **The unit state with its counit is closed by the empty cap system.** -/
theorem capsWith_closerCap {P : Fin R.signature.coupons → Prop} : CapsWith R.signature P T.closerCap :=
  CapsWith.recastDom _ CapsWith.done

variable (x : FieldedInput Pr) (hdual : ∀ a, R.dual (R.dual a) = a)

/-- **The caps of the bent compiled expression with readers** (for Lemma 15.23): its cap system uses the caps of the
letters of the datum with the rotations and the embedded caps of the letters of the datum. -/
theorem capsUse_bentReadCompiledExpr (code : PlaneTreeCode) {Q : Fin (R.bendDatum hdual).signature.coupons → Prop}
    (hcap : ∀ a, Q ((R.bendSignature hdual).capOf a))
    (hbase : ∀ b, Q ((R.bendSignature hdual).emb (R.capSig b))) :
    ∃ (w : List (Fin R.letters)) (t : Expr (R.bendDatum hdual).signature [] w)
      (c : Expr (R.bendDatum hdual).signature w []),
      T.bentReadCompiledExpr x hdual code = Expr.comp (readAll t) c ∧ (R.bendDatum hdual).CapsUse Q c := by
  let P : Fin R.signature.coupons → Prop := fun k => ∃ b, k = R.capSig b
  have hPQ : ∀ k, P k → Q ((R.bendSignature hdual).emb k) := by
    rintro k ⟨b, rfl⟩
    exact hbase b
  unfold bentReadCompiledExpr
  split
  · next c hc =>
    exact ⟨_, _, _, rfl, RecordDatum.capsUse_of_capsWith (bentCaps_capsWith (R.bendSignature hdual) hcap hPQ _
      (T.capsWith_capSys (P := P) (fun b => ⟨b, rfl⟩) _ _ c hc))⟩
  · exact ⟨_, _, _, rfl, RecordDatum.capsUse_of_capsWith (bentCaps_capsWith (R.bendSignature hdual) hcap hPQ _
      (T.capsWith_closerCap (P := P)))⟩

end ExpansionTable

end SymPlGH.Evaluation.Odd.Record
