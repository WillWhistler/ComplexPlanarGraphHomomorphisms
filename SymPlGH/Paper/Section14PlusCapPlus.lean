module

public import SymPlGH.Paper.Section14PlusExpandCapped
public import SymPlGH.Paper.Section14RulesFull
public import SymPlGH.Paper.Section14DiscRoot

/-! The capped disc formula at the lifted data and signature used in the fold. -/

@[expose] public section

noncomputable section
set_option autoImplicit false


namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open LiftedLetters SymPlGH.Paper.Section14Composite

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


/-- The untyped-letter test required in Rule 1 follows from the oldness
test of the unexpanded front. -/
theorem plusDisc_front_mapped_old (w : Word) (h : ∀ a ∈ w, a.1 ∈ (routeTable X R).oldLetters) :
    ∀ y ∈ w.map (plusX X R ex).letterOf, (untypedLetter y).1 ∈ (routeTable X R).oldLetters := by
  intro y hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
  change (untypedLetter ((routeDatumAt X R).lo a)).1 ∈ (routeTable X R).oldLetters
  rw [untypedLetter_lo (routeDatumAt X R) (routeNames_old X R _ (h a ha))]
  exact h a ha

open Classical in
/-- The capped disc at the lifted data of D⁺, for all labels. The only line
hypothesis is on the remaining front. -/
theorem plusDisc_rule1_capped {a b : Fin (plusRD X R ex).letters} {p u v : List (Fin (plusRD X R ex).letters)}
    (w : List (Fin (plusRD X R ex).letters))
    (E : Expr (𝐒) [a,b] []) (g : Expr (𝐒) u v) (J : Expr (𝐒) p ((a :: b :: w) ++ u))
    (l : Word) (r : Body Letter (Section14Composite.Piece (plusDataAt X R ex)))
    (hfront : ∀ y ∈ w ++ v, (untypedLetter y).1 ∈ (routeTable X R).oldLetters)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) (c : Fin (plusML X R ex).blocks)
    (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (capLeaf w E g J))
    (tw : TSel (𝐫𝐝)) (hw : tw.letters = w ++ v) :
    let e := Expr.tensor (capLocalLeg w E) g
    let F := c1FrontOf (.leg l r) e
    let μ' := capLeafBodyLab (𝐓𝐋𝐔) w E g J (plusAct X R ex) ρ μ
    let lab := c1LocalOf (.leg l r) e μ' tw hw
    let x := c1FillingOf (.leg l r) e μ'
    stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ (capLeaf w E g J) μ tw hw c =
      (if capLeafOK (laws := plusTD_laws X R ex) (mat := (𝐦)) (A := plusTwist X R ex)
            (act := plusAct X R ex) (𝐓𝐋𝐔) w E g J ρ μ then
        rule1Lam (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusAct X R ex) ρ c
          J μ.2.1.2.1 μ.1 F lab else 0)
        (c1Vals (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ c F lab x) :=
  stationRow_capLeaf_rule1 (𝐓𝐋𝐔) w E g J (plusTwist_lawsAct X R ex) (plus_twistsLettersU X R ex)
    l r (lemma_14_50_full X R ex _ _ hfront) ρ μ tw hw c

end SymPlGH.Paper.Section14Record
