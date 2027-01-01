module

public import SymPlGH.Paper.Section14PlusDiscHvalDrop
public import SymPlGH.Paper.Section14Rule1Identity

/-!
# Rule 1 at a disc of `D⁺` without a local tensor (Lemma 14.50, in the proof of Lemma 14.36)

A disc `.local p none b` of the family (C1 with no local tensor: a juxtaposition of discs, or a cup placed beside a
disc) has the term of its body, so its expansion is the expansion `e` of the juxtaposition of the body. Its value at a
station is `Λ_𝐥` on the arrangement of the body on `e` (`c1FrontOf`) at the identity local tensor with the list `1`,
the list of the disc being the list of `e` after the identity.

* `stationRow_c1_identity`: the value of the term of the arrangement of a body is `Λ_𝐥` at the identity;
* `plusDisc_rule1_none`: **the value of a disc (C1) of `D⁺` without a local tensor**, with the readers at any set `Q`
  of coordinates of its expansion read with mirrors replaced, in the form of Rule 1.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

section Value

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (act : H → R.Perms → R.Perms) {W A' : Type}

/-- **The value of the term of the arrangement of a body is `Λ_𝐥` at the identity local tensor** (Lemma 14.50 without
a local tensor): at every right offset, station, labelling `μ` of the expression `e` of the body and numbers `tw` of
its front, the value of `e` is `Λ_𝐥` on the arrangement of the body on `e` at the identity of its source with the list
`1`, the list of `e` after the identity, at the values of the discs of the body at their stations. -/
theorem stationRow_c1_identity (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {w v : List (Fin n)}
    (b : Section14Composite.Body W A') (e : Expr S w v)
    (hcl : Rule1Clauses ML T mat A readers hreaders act (Expr.id w) (c1FrontOf b e)) (ρ : H) (c : Fin M.blocks)
    (μ : Expr.Labels R.Perms readers e) (tw : TSel readers) (hw : tw.letters = v) :
    stationRow ML T mat A readers hreaders ρ e μ tw hw c =
      rule1Lam ML T mat A readers hreaders act ρ c (Expr.id w) (1 : R.Perms)
        (Expr.top e μ * act (nodeTwist T.σ w v ρ) (Expr.top (readers := readers) (Expr.id (S := S) w) (1 : R.Perms)))
        (c1FrontOf b e) (c1LocalOf b e μ tw hw)
        (c1Vals ML T mat A readers hreaders ρ c (c1FrontOf b e) (c1LocalOf b e μ tw hw) (c1FillingOf b e μ)) := by
  rw [← stationRow_comp_id hA hT ρ e μ tw hw c]
  exact stationRow_c1_rule1 ML T mat A readers hreaders act (Expr.id w) b e hcl ρ c _ 1 μ tw hw

end Value

section Plus

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)


variable (Cat : PlusCatalogue (plusDataAt X R ex)) (ws : WordProgram)

set_option maxHeartbeats 4000000 in
/-- **The value of a disc (C1) of `D⁺` without a local tensor, in the form of Rule 1** (Lemma 14.50, in the proof of
Lemma 14.36): let the term of the disc `.local p none b` expand to `e'`, with a front of numbered letters. For every set
`Q` of coordinates, at every right offset, station, labelling `μ` of `dropReads Q (toMirrors e')` and numbers `tw` of
the front, the value of the disc on `dropReads Q (toMirrors e')` is `Λ_𝐥` on the arrangement of `b` on that
expression at the identity local tensor with the list `1`, the list of the expression after the identity, at the
values of the discs of the body at their stations. -/
theorem plusDisc_rule1_none (p : Word) (b : Body Letter (Section14Composite.Piece (plusDataAt X R ex)))
    {u v : List (Fin (plusRD X R ex).letters)} {e' : OExpr (plusRD X R ex).signature u v} {ps' : List ℕ}
    (he : CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws)
      (flatten Cat ws ((Disc.local p none b).term (plusKinds Cat ws))) = some (⟨u, v, e'⟩, ps'))
    (hfront : ∀ a ∈ v, (untypedLetter a).1 ∈ (routeTable X R).oldLetters) :
    CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (flatten Cat ws (b.term (plusKinds Cat ws))) =
        some (⟨u, v, e'⟩, ps') ∧
      ∀ (Q : ℕ → Bool) (ρ : Equiv.Perm (ClassVariant D DL DR C)) (c : Fin (plusML X R ex).blocks)
        (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (dropReads Q ((plusRD X R ex).toMirrors e')))
        (tw : TSel (𝐫𝐝)) (hw : tw.letters = v),
        stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
            (dropReads Q ((plusRD X R ex).toMirrors e')) μ tw hw c =
          rule1Lam (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusAct X R ex) ρ c
            (Expr.id u) (1 : (plusTDatum X R ex).Perms)
            (Expr.top (dropReads Q ((plusRD X R ex).toMirrors e')) μ *
              plusAct X R ex (nodeTwist (𝐓𝐋𝐔).σ u v ρ)
                (Expr.top (readers := 𝐫𝐝) (Expr.id (S := (plusRD X R ex).withMirrors.signature) u)
                  (1 : (plusTDatum X R ex).Perms)))
            (c1FrontOf b (dropReads Q ((plusRD X R ex).toMirrors e')))
            (c1LocalOf b (dropReads Q ((plusRD X R ex).toMirrors e')) μ tw hw)
            (c1Vals (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ c
              (c1FrontOf b (dropReads Q ((plusRD X R ex).toMirrors e')))
              (c1LocalOf b (dropReads Q ((plusRD X R ex).toMirrors e')) μ tw hw)
              (c1FillingOf b (dropReads Q ((plusRD X R ex).toMirrors e')) μ)) :=
  ⟨he, fun _ ρ c μ tw hw =>
    stationRow_c1_identity (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusAct X R ex)
      (plusTwist_lawsA X R ex) (plusTwistsLetters X R ex) b _
      (lemma_14_50_full X R ex _ _ hfront) ρ c μ tw hw⟩

end Plus

end SymPlGH.Paper.Section14Record
