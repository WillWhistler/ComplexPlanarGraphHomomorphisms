module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC1Plus
public import SymPlGH.Paper.Section14PlusDiscSegFacts

/-!
# Rule 1 at the discs of `D⁺` at labellings of the expansion (proof of Lemma 14.36, the recursion of the values)

The value of a disc (C1) of `D⁺` at a station, read with mirrors at the image `labelsToMirrors e' μ` of a labelling `μ`
of the expansion `e'` of its term (the form of the values of the keys of the fold, `PlusKeyDisc.val`), is `Λ_𝐥` of
the values of the discs of its body at their stations (`plusDisc_rule1` at the labels with mirrors of `μ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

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
/-- **The value of a disc (C1) of `D⁺` at a labelling of its expansion, in the form of Rule 1** (Lemma 14.50): let the
term of the disc `.local p (some l) b` expand to `e'` with a front of numbered letters. Then `e'` is the composite of the
expansions `eΛ` of `l` and `eb` of the body, and at every right offset, station, labelling `μ` of `e'` and numbers `tw`
of the front, the value of the disc read with mirrors at `labelsToMirrors e' μ` is `Λ_𝐥` at the labels with mirrors of
`μ` of the values of the discs of the body at their stations. -/
theorem plusDisc_rule1_labels (p : Word) (l : Term Letter (Section14Composite.Piece (plusDataAt X R ex)))
    (b : Body Letter (Section14Composite.Piece (plusDataAt X R ex))) {u v : List (Fin (plusRD X R ex).letters)}
    {e' : OExpr (plusRD X R ex).signature u v} {ps' : List ℕ}
    (he : CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws)
      (flatten Cat ws ((Disc.local p (some l) b).term (plusKinds Cat ws))) = some (⟨u, v, e'⟩, ps'))
    (hfront : ∀ a ∈ v, (untypedLetter a).1 ∈ (routeTable X R).oldLetters) :
    ∃ (w : List (Fin (plusRD X R ex).letters)) (eΛ : OExpr (plusRD X R ex).signature u w)
      (eb : OExpr (plusRD X R ex).signature w v) (pΛ pb : List ℕ),
      CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (flatten Cat ws l) = some (⟨u, w, eΛ⟩, pΛ) ∧
      CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (flatten Cat ws (b.term (plusKinds Cat ws))) =
        some (⟨w, v, eb⟩, pb) ∧
      e' = Expr.comp eΛ eb ∧
      ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (c : Fin (plusML X R ex).blocks)
        (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp eΛ eb))
        (tw : TSel (𝐫𝐝)) (hw : tw.letters = v),
        stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
            ((plusRD X R ex).toMirrors (Expr.comp eΛ eb)) ((plusRD X R ex).labelsToMirrors (Expr.comp eΛ eb) μ)
            tw hw c =
          rule1Lam (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusAct X R ex) ρ c
            ((plusRD X R ex).toMirrors eΛ) ((plusRD X R ex).labelsToMirrors eΛ μ.2.1) μ.1
            (c1FrontOf b ((plusRD X R ex).toMirrors eb))
            (c1LocalOf b ((plusRD X R ex).toMirrors eb) ((plusRD X R ex).labelsToMirrors eb μ.2.2) tw hw)
            (c1Vals (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ c
              (c1FrontOf b ((plusRD X R ex).toMirrors eb))
              (c1LocalOf b ((plusRD X R ex).toMirrors eb) ((plusRD X R ex).labelsToMirrors eb μ.2.2) tw hw)
              (c1FillingOf b ((plusRD X R ex).toMirrors eb) ((plusRD X R ex).labelsToMirrors eb μ.2.2))) := by
  obtain ⟨w, eΛ, eb, pΛ, pb, hΛ, hb, he', h⟩ := plusDisc_rule1 X R ex Cat ws p l b he hfront
  exact ⟨w, eΛ, eb, pΛ, pb, hΛ, hb, he', fun ρ c μ tw hw =>
    h ρ c μ.1 ((plusRD X R ex).labelsToMirrors eΛ μ.2.1) ((plusRD X R ex).labelsToMirrors eb μ.2.2) tw hw⟩

set_option maxHeartbeats 4000000 in
/-- **The value of a disc (C1) of `D⁺` in the form of a shape** (the hypothesis `hval` of the part of the discs at a
disc of Rule 1): at the expansion `comp eΛ eb` of the term of the disc, at every right offset, station, labelling and
numbers of the front, when the map `Λ_𝐥` of the disc is a nonzero multiple of the map `M` of a shape, read along an
equality of the numbers of discs inside, and the values of the discs of the body at their stations are the values `ys`
of the entries of the row, the value of the disc is a nonzero multiple of `M` at `ys`. -/
theorem plusDisc_c1_hval (p : Word) (l : Term Letter (Section14Composite.Piece (plusDataAt X R ex)))
    (b : Body Letter (Section14Composite.Piece (plusDataAt X R ex))) {u v : List (Fin (plusRD X R ex).letters)}
    {e' : OExpr (plusRD X R ex).signature u v} {ps' : List ℕ}
    (he : CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws)
      (flatten Cat ws ((Disc.local p (some l) b).term (plusKinds Cat ws))) = some (⟨u, v, e'⟩, ps'))
    (hfront : ∀ a ∈ v, (untypedLetter a).1 ∈ (routeTable X R).oldLetters) :
    ∃ (w : List (Fin (plusRD X R ex).letters)) (eΛ : OExpr (plusRD X R ex).signature u w)
      (eb : OExpr (plusRD X R ex).signature w v),
      e' = Expr.comp eΛ eb ∧
      ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (c : Fin (plusML X R ex).blocks)
        (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp eΛ eb))
        (tw : TSel (𝐫𝐝)) (hw : tw.letters = v) {h₂ : ℕ}
        (hh : h₂ = (c1FrontOf b ((plusRD X R ex).toMirrors eb)).holes)
        (M : MultilinearMap (RingHom.id (routeLetters X).K.K) (fun _ : Fin h₂ => (plusML X R ex).PRow)
          (plusML X R ex).PRow) (a : (routeLetters X).K.K) (_ha : a ≠ 0)
        (_hshape : ∀ x, rule1Lam (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusAct X R ex) ρ c
            ((plusRD X R ex).toMirrors eΛ) ((plusRD X R ex).labelsToMirrors eΛ μ.2.1) μ.1
            (c1FrontOf b ((plusRD X R ex).toMirrors eb))
            (c1LocalOf b ((plusRD X R ex).toMirrors eb) ((plusRD X R ex).labelsToMirrors eb μ.2.2) tw hw) x =
          a • M (fun j => x (Fin.cast hh j)))
        (ys : Fin h₂ → (plusML X R ex).PRow)
        (_hys : ∀ j, c1Vals (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ c
              (c1FrontOf b ((plusRD X R ex).toMirrors eb))
              (c1LocalOf b ((plusRD X R ex).toMirrors eb) ((plusRD X R ex).labelsToMirrors eb μ.2.2) tw hw)
              (c1FillingOf b ((plusRD X R ex).toMirrors eb) ((plusRD X R ex).labelsToMirrors eb μ.2.2))
              (Fin.cast hh j) = ys j),
        ∃ k : (routeLetters X).K.K, k ≠ 0 ∧
          stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
            ((plusRD X R ex).toMirrors (Expr.comp eΛ eb)) ((plusRD X R ex).labelsToMirrors (Expr.comp eΛ eb) μ)
            tw hw c = k • M ys := by
  obtain ⟨w, eΛ, eb, pΛ, pb, -, -, he', h⟩ := plusDisc_rule1_labels X R ex Cat ws p l b he hfront
  exact ⟨w, eΛ, eb, he', fun ρ c μ tw hw h₂ hh M a ha hshape ys hys =>
    hval_of_castShape hh _ M a ha hshape _ _ (h ρ c μ tw hw) ys hys⟩

end SymPlGH.Paper.Section14Record
