module

public import SymPlGH.Evaluation.Odd.Record.Row.RowPositions
public import SymPlGH.Evaluation.Odd.Record.Row.RowVisitLabels

/-!
# The frame of the walk at positions

Lemmas 14.34 and 14.36, read in the labelled frame of Lemmas 13.25 and 13.27.

The walk keeps positions in a frame (`PosFrame`): at a node, the variables from a base carry the stored lists of its
occurrences, the oracle fits it on the domain, and a family of labellings of its expansion, consistent at its lift and
agreeing with its codes and the turns of the oracle, has its nodes keeping positions. The frame passes to the arms of
composites and tensor products (`PosFrame.comp`, `PosFrame.tensor`), and at a leaf it gives the labellings at which the
leaf outputs the output selected word of its expansion (`posFrame_leafLabels`), the hypothesis `hlab` of
`leafPositions_of_outSelL`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms) {q d : ℕ} (code : R.Perms ↪ Fin d)
  (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d) (X : CompressedExpansion S)
  (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr S → List ℕ) (Asel : SelAlg R) {N : ℕ}
  (O : (Fin N → Fin q) → ℕ → Asel.Sel) (Qo : CExpr S → Asel.Sel → Prop) (D : (Fin N → Fin q) → Prop)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers)
  (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) (leafV : (Fin N → Fin q) → ℕ → R.Perms × H) {K : ℕ}
  (st : (Fin N → Fin q) → Fin K → Σ s, Fin (R.slots s)) (outP : CExpr S → H)

/-- **The frame of the walk at positions** (Section 12): the variables from a base carry the
stored lists of the occurrences of the node, the oracle fits the node on the domain, and a family of labellings of its
expansion, consistent at its lift and agreeing with its codes and the turns of the oracle, has its nodes keeping
positions. -/
def PosFrame (ρ : H) (c : CExpr S) (y : (Fin N → Fin q) → List (Fin d)) (off vb : ℕ) : Prop :=
  LeavesAt T code outP leafV D c ρ y vb ∧ (∀ z, D z → OracleFits wp Asel (O z) Qo c off) ∧
    NodeLabelled laws T mat A act code hr hrL X ws wp Asel O D
      (fun ρ _ _ e ℓ => PosNodes T hreaders couponOutL τ leafV st D ρ e ℓ) ρ c y off

variable {laws T hreaders mat A act code hr hrL X ws wp Asel O Qo D couponOutL τ leafV st outP}

/-- **The frame at positions passes to the arms of a composite.** -/
theorem PosFrame.comp
    (hwb : ∀ c : CExpr S, IsWordNode c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    {ρ : H} {f g : CExpr S} {y : (Fin N → Fin q) → List (Fin d)} {off vb : ℕ}
    (h : PosFrame laws T hreaders mat A act code hr hrL X ws wp Asel O Qo D couponOutL τ leafV st outP ρ (.comp f g)
      y off vb) :
    PosFrame laws T hreaders mat A act code hr hrL X ws wp Asel O Qo D couponOutL τ leafV st outP ρ f
        (fun z => (y z).take (nVars f)) off vb ∧
      PosFrame laws T hreaders mat A act code hr hrL X ws wp Asel O Qo D couponOutL τ leafV st outP ρ g
        (fun z => (y z).drop (nVars f)) (off + nWord f) (vb + nVars f) := by
  obtain ⟨hL, hfit, hN⟩ := h
  obtain ⟨hNf, hNg⟩ := NodeLabelled.comp hwb (fun _ _ _ _ _ _ _ h => h) hfit hN
  exact ⟨⟨hL.comp.1, fun z hz => (hfit z hz).1, hNf⟩, ⟨hL.comp.2, fun z hz => (hfit z hz).2, hNg⟩⟩

/-- **The frame at positions passes to the arms of a tensor product**, the first at the left lift of the output of the
second. -/
theorem PosFrame.tensor
    (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      outP c = wordPerm T.σ E.2.1)
    (hwb : ∀ c : CExpr S, IsWordNode c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    {ρ : H} {f g : CExpr S} {y : (Fin N → Fin q) → List (Fin d)} {off vb : ℕ}
    (h : PosFrame laws T hreaders mat A act code hr hrL X ws wp Asel O Qo D couponOutL τ leafV st outP ρ
      (.tensor f g) y off vb) :
    PosFrame laws T hreaders mat A act code hr hrL X ws wp Asel O Qo D couponOutL τ leafV st outP
        (permLift (outP g) ρ) f (fun z => (y z).take (nVars f)) off vb ∧
      PosFrame laws T hreaders mat A act code hr hrL X ws wp Asel O Qo D couponOutL τ leafV st outP ρ g
        (fun z => (y z).drop (nVars f)) (off + nWord f) (vb + nVars f) := by
  obtain ⟨hL, hfit, hN⟩ := h
  obtain ⟨hNf, hNg⟩ := NodeLabelled.tensor outP houtP hwb (fun _ _ _ _ _ _ _ _ h => ⟨h.1, h.2.1⟩) hfit hN
  exact ⟨⟨hL.tensor.1, fun z hz => (hfit z hz).1, hNf⟩, ⟨hL.tensor.2, fun z hz => (hfit z hz).2, hNg⟩⟩

/-- **The frame at positions at a node from a family of labellings with reader legs at positions**
(Section 12): when the variables from a base carry the stored lists of the occurrences of the node, the oracle fits
it on the domain, and a family of consistent labellings of its expansion, agreeing with its codes and the turns of the
oracle, has its reader legs at positions, its nodes keep positions as soon as its leaves do (`posNodes_cexpr`). -/
theorem posFrame_of_posLegs {Good : Fin S.coupons → Prop} (hτ : SlotTwist T A act readers hreaders τ)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k)
    {inProgram : CExpr S → H}
    (hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      outP c = wordPerm T.σ E.2.1)
    (htop : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers E.2.2),
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1)
    (hleafU : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → wordPerm T.σ E.1 = wordPerm T.σ E.2.1)
    (hleafN : ∀ c : CExpr S, IsLeafC c → (∀ k, CExpr.CouponOccurs X ws c k → Good k) →
      ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (y : (Fin N → Fin q) → List (Fin d)) (vb : ℕ)
        (ℓ : (Fin N → Fin q) → Expr.Labels R.Perms readers E.2.2), LeavesAt T code outP leafV D c ρ y vb →
        (∀ z, D z → R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 (ℓ z) ∧
          Agrees code hrL E.2.2 (ℓ z) ps (y z)) →
        PosLegs T code hrL τ leafV st D ρ E.2.2 ℓ → PosNodes T hreaders couponOutL τ leafV st D ρ E.2.2 ℓ)
    {ρ : H} {c : CExpr S} (hG : ∀ k, CExpr.CouponOccurs X ws c k → Good k) {y : (Fin N → Fin q) → List (Fin d)}
    {off vb : ℕ}
    (hLv : LeavesAt T code outP leafV D c ρ y vb) (hfit : ∀ z, D z → OracleFits wp Asel (O z) Qo c off)
    {E : Σ u v, OExpr S u v} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (E, ps))
    (ℓ : (Fin N → Fin q) → Expr.Labels R.Perms readers E.2.2)
    (hℓ : ∀ z, D z → R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 (ℓ z) ∧
      Agrees code hrL E.2.2 (ℓ z) ps (y z) ∧
      Agrees code hrL E.2.2 (ℓ z) (wordCoords ws X wp c) (oracleTurns hr Asel (O z) c off))
    (hP : PosLegs T code hrL τ leafV st D ρ E.2.2 ℓ) :
    PosFrame laws T hreaders mat A act code hr hrL X ws wp Asel O Qo D couponOutL τ leafV st outP ρ c y off vb :=
  ⟨hLv, hfit, E, ps, hE, ℓ, hℓ, posNodes_cexpr T hreaders code hrL act inProgram outP X ws couponOutL τ leafV st D
    (fun ρ {_u _v} e ℓ => R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
    (liftedSelLaws_lift T readers hreaders mat couponOutL couponLetters) hτ hinP houtP htop hleafU hleafN c hG hE ρ y
      vb ℓ
    hLv (fun z hz => ⟨(hℓ z hz).1, (hℓ z hz).2.1⟩) hP⟩

variable {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {AL : (Fin N → Fin q) → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Fin N → Fin q) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {Q : (z : Fin N → Fin q) → H → CExpr S → List (Fin d) → ℕ → (AL z).Sel → Prop}

/-- **At a leaf the frame at positions gives labellings at which the leaf outputs the output selected word of its
expansion** (Lemma 14.37): the family of labellings of the frame, when every leaf reads, under the
invariant of the walk,
the output selected word of its expansion at every consistent labelling agreeing with its codes and the turns of the
oracle (`hout`, the leaf hypothesis of `outOL_spec`). -/
theorem posFrame_leafLabels
    (hout : ∀ z, D z → ∀ c : CExpr S, IsLeafC c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (y : List (Fin d)) (off : ℕ) (σ : (AL z).Sel)
        (ℓ : Expr.Labels R.Perms readers E.2.2), Q z ρ c y off σ →
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ →
        Agrees code hrL E.2.2 ℓ ps y → OracleFits wp Asel (O z) Qo c off →
        Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr Asel (O z) c off) →
        ((AL z).den σ).map Sigma.fst = E.1 →
        (AL z).den (HoutL z c y off ρ σ) = T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ ((AL z).den σ)) :
    ∀ c : CExpr S, IsLeafC c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (y : (Fin N → Fin q) → List (Fin d)) (off : ℕ) (ρ : H)
        (σ : ∀ z, (AL z).Sel) (vb : ℕ), (∀ z, D z → Q z ρ c (y z) off (σ z)) →
        PosFrame laws T hreaders mat A act code hr hrL X ws wp Asel O Qo D couponOutL τ leafV st outP ρ c y off vb →
        (∀ z, D z → ((AL z).den (σ z)).map Sigma.fst = E.1) → ∃ ℓ : (Fin N → Fin q) → Expr.Labels R.Perms readers E.2.2,
          (∀ z, D z → (AL z).den (HoutL z c (y z) off ρ (σ z)) =
            T.outSelL readers hreaders couponOutL ρ E.2.2 (ℓ z) ((AL z).den (σ z))) ∧
          PosNodes T hreaders couponOutL τ leafV st D ρ E.2.2 ℓ := by
  intro c hc E ps hE y off ρ σ vb hQ hF hlet
  obtain ⟨-, hfit, E', ps', hE', ℓ, hl, hN⟩ := hF
  rw [hE] at hE'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE')
  exact ⟨ℓ, fun z hz => hout z hz c hc hE ρ (y z) off (σ z) (ℓ z) (hQ z hz) (hl z hz).1 (hl z hz).2.1 (hfit z hz)
    (hl z hz).2.2 (hlet z hz), hN⟩

end SymPlGH.Evaluation.Odd.Record
