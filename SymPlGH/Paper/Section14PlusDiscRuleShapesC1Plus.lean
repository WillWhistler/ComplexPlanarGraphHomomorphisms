module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC1
public import SymPlGH.Paper.Section14RulesFull
public import SymPlGH.Paper.Section14DiscRoot

/-!
# Rule 1 at the discs of `D⁺` (Lemma 14.50, in the proof of Lemma 14.36)

A disc of the family of `D⁺` obtained by (C1) with a local tensor has the term `comp l (T_{Δ₁} ⊗ ⋯ ⊗ T_{Δₘ})`, so its
expansion is the composite of the expansion `Λ'` of `l` and the expansion `e` of the juxtaposition of its body. Read
in the signature with mirrors, at the coupon matrices with mirrors, the value of the disc at every station is `Λ_𝐥` of
the values of the discs of its body at their stations, on the arrangement of the body on `e` (`c1FrontOf`), when its
front is a string of numbered letters.

* `plusDisc_rule1`: **the value of a disc (C1) of `D⁺` in the form of Rule 1**;
* `plusDisc_rule1_ne_zero_iff`: the set identity that the fold consumes (`rule1PiecesV_union`, `hR`).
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
/-- The coupon signature of the expansion with mirrors. -/
local notation "𝐒" => routeSignatureM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

variable (Cat : PlusCatalogue (plusDataAt X R ex)) (ws : WordProgram)

set_option maxHeartbeats 4000000 in
/-- **The value of a disc (C1) of `D⁺` in the form of Rule 1** (Lemma 14.50, in the proof of Lemma 14.36): let the
term of the disc `.local p (some l) b` expand to `e'`. Then `e'` is the composite of the expansion `Λ'` of `l` and the
expansion `e` of the juxtaposition of the body, and, when the front of the disc is a string of numbered letters, at
every right offset, station, labels `(k, μΛ, μ)` and numbers `tw` of the front, the value of the disc read in the
signature with mirrors is `Λ_𝐥` at the local labels read off `(μ, tw)` of the values of the discs of the body at their
stations. -/
theorem plusDisc_rule1 (p : Word) (l : Term Letter (Section14Composite.Piece (plusDataAt X R ex)))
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
      ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (c : Fin (plusML X R ex).blocks) (k : (plusTDatum X R ex).Perms)
        (μΛ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) ((plusRD X R ex).toMirrors eΛ))
        (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) ((plusRD X R ex).toMirrors eb))
        (tw : TSel (𝐫𝐝)) (hw : tw.letters = v),
        stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ
            (Expr.comp ((plusRD X R ex).toMirrors eΛ) ((plusRD X R ex).toMirrors eb)) (k, μΛ, μ) tw hw c =
          rule1Lam (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusAct X R ex) ρ c
            ((plusRD X R ex).toMirrors eΛ) μΛ k (c1FrontOf b ((plusRD X R ex).toMirrors eb))
            (c1LocalOf b ((plusRD X R ex).toMirrors eb) μ tw hw)
            (c1Vals (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ c
              (c1FrontOf b ((plusRD X R ex).toMirrors eb)) (c1LocalOf b ((plusRD X R ex).toMirrors eb) μ tw hw)
              (c1FillingOf b ((plusRD X R ex).toMirrors eb) μ)) := by
  change CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws)
    (.comp (flatten Cat ws l) (flatten Cat ws (b.term (plusKinds Cat ws)))) = _ at he
  obtain ⟨u₀, w, v₀, eΛ, eb, pΛ, pb, hΛ, hb, hE, -⟩ := expandVars_comp_inv he
  cases hE
  refine ⟨w, eΛ, eb, pΛ, pb, hΛ, hb, rfl, fun ρ c k μΛ μ tw hw => ?_⟩
  exact stationRow_c1_rule1 (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusAct X R ex)
    ((plusRD X R ex).toMirrors eΛ) b ((plusRD X R ex).toMirrors eb)
    (lemma_14_50_full X R ex _ _ hfront) ρ c k μΛ μ tw hw

/-- **A front of old letters is a string of numbered letters** (the front of a disc of the family of `D⁺`, Section
14.10): when the old names of the catalogue are old letters of the route, the letters of the expansion of a front whose
letters have old names are the typed letters of old letters of the route, the hypothesis of Lemma 14.50 at `D⁺`. -/
theorem plus_front_numbered (hnames : ∀ m, m ∈ Cat.oldNames → m ∈ (routeTable X R).oldLetters) {F : Word}
    (hF : ∀ a ∈ F, a.1 ∈ Cat.oldNames) :
    ∀ a ∈ F.map (plusLo X R ex), (untypedLetter a).1 ∈ (routeTable X R).oldLetters := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  have hold := hnames _ (hF x hx)
  rw [untypedLetter_lo (plusCore X R ex) (routeNames_old X R _ hold)]
  exact hold

end SymPlGH.Paper.Section14Record
