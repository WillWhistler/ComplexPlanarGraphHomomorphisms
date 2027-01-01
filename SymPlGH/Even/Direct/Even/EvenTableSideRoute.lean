module

public import SymPlGH.Even.Direct.Even.EvenTableSide
public import SymPlGH.Even.Direct.RouteCore.RouteCoreReps

/-!
# The table side of the even record route from the route catalogue

Lemmas 14.34 and 14.37.

`EvenTableSide.ofRoute` builds the table side of the even record route from a replay table with its actual
gadgets, the data of the route catalogue (`RouteKeyData`) and a datum on its keys (`RouteCoupons`). The list-`1`
table is the table of the route with the island cores (`routeCoreTable`) at the island labels of the replay table
(`ReplayTable.islandLabel`): the unit and the split of the enlarged COPY, the strips as read gates (`slAtOf`), the
leaves (`dlAtOf`) and the closures of the charts (`clAtOf`), the charts read by their entries `chartAt`, every other
label by the table of the route. The node tables are those with the island cores (`routeCoreNodeTables`), and the
nodes are represented by their expressions (`routeCoreNodeRep`) at the states whose island coupons sit at the types of
their labels (`coreShapeOf`, `listOneEntries_routeCore`). The arguments are the data of the table and of the datum that
these do not determine: the entries of the table's transport, strip and chart coupons and of the rail passages, the
line letters of the strips, the closures among the further labels and the distinct labels of the island cores, the
entrance coupons and the folded extraction. The forcing of the entries and the selections at their nodes are read at
the typed datum Lemmas 13.19, 13.25 and 13.27.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted SymPlGH.GHStatement FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {Lm : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {Tm : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData Lm) (DR : NativeBankShoreData Tm)
  (Ce : D.RightEntranceCarriers DR.control period phasePeriod)

/-- **The table side of the even record route from the route catalogue** (for Lemma 14.13). -/
def EvenTableSide.ofRoute (L : ExactFieldPresentation) [StarRing L.K] (ι : D.presentation.field.K →ₐ[ℚ] L.K)
    (ι_emb : ∀ z, L.complexEmbedding (ι z) = D.presentation.field.complexEmbedding z)
    (star_emb : ∀ z : L.K, L.complexEmbedding (star z) = star (L.complexEmbedding z))
    (sqrtQ : L.K) (sqrtQ_sq : sqrtQ ^ 2 = (q : L.K))
    (T : ReplayTable L.K) (keyOf : ℕ → EntranceTableKey D period phasePeriod DL DR)
    (oldLetters_keys : ∀ x ∈ T.oldLetters, tableLetterIndex D DL DR (keyOf x) = x)
    (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → L.K)
    (current : ℕ → List D.residuePalette.PortCurrent) (κ : RouteKeyData (K := L.K))
    (codeWord : ℕ → List Bool) (codeCurrent : ℕ → List D.residuePalette.PortCurrent)
    (codeEmbed : ℕ → ℕ → List (Fin q ⊕ Fin q) → L.K)
    (actual : ReplayTable.ActualFor D.residuePalette ι.toRingHom T fine embed current κ.couponType codeWord
      codeCurrent codeEmbed)
    (fine_key : ∀ x ∈ T.oldLetters, fine x = List.ofFn (entranceTableSegment D DL DR Ce (keyOf x)).word)
    (current_key : ∀ x ∈ T.oldLetters, current x = List.ofFn (entranceTableSegment D DL DR Ce (keyOf x)).currents)
    (old : ∀ x ∈ T.oldLetters, x ∈ κ.names)
    (phys : T.L.strandL ∈ κ.names ∧ T.L.strandR ∈ κ.names ∧ T.L.host ∈ κ.names) (nodup : κ.names.Nodup)
    (C : EvenDatumCore L.K L.complexEmbedding κ.names T.alphabet.dim) (H : RouteCoupons κ (T := T) C)
    (f : ℂ → L.K) (conj : L.K →+* L.K) (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
    (rail : Letter → Bool) (railIn : ∀ a, rail a = true → RouteCoupons.nameLetterOf (κ := κ) (C.lo a) ∈ κ.railLetters)
    (railStrand : ∀ s, rail (T.L.strand s, true) = true) (hLR : T.L.strandL ≠ T.L.strandR)
    (cur : ℕ → Prop) (cur_closed : ∀ M, cur M → ∀ x : Letter, cur (routeTr κ x M))
    (cur_offRail : ∀ M, cur M → rail (M, false) = false) (curKey : ∀ M, cur M → κ.isCurrent M = true)
    (stripAt : Bool → (u v : Word) →
      Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
    (stripShape : Bool → Word → Word → Prop)
    (stripEntries : ∀ s u v, stripShape s u v → ∃ e, stripAt s u v = some e ∧
      MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e (T.alphabet.coupon (T.strip s) u v))
    (rotIdx : Bool → Letter → Fin C.coupons)
    (rotIn : ∀ s z, (C.couponWords (rotIdx s z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)])
    (rotOut : ∀ s z, (C.couponWords (rotIdx s z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z])
    (rotTable : ∀ s, ∀ z : Letter, z.1 ∈ κ.names → ∀ o i, C.couponTable (rotIdx s z) o i = rotRailEntry T s z o i)
    (line : Fin (C.datum f conj).letters → Bool) (ℓ₀ : Fin (C.datum f conj).letters)
    (lineOld : ∀ y : Letter, y.1 ∈ T.oldLetters → line (loD C f conj y) = true)
    (closureExtra : ∀ s, ∀ ch ∈ T.charts s, T.islandLabel (.cl (T.L.strand s) 0 ch) ∈ κ.extraLabels)
    (coreNodup : ((coreList T T.islandLabel).map Prod.fst).Nodup)
    (transportEntries : ∀ (X : Word) (M : ℕ), (∀ a ∈ X, a.1 ∈ T.oldLetters) → cur M →
      T.alphabet.coupon T.transportLabel (X ++ [(M, false)]) ((trW (routeTr κ) X M, false) :: X) =
        transportEntry (fun M => C.lo (M, false)) (routeTr κ) (C.datum f conj).letterDim (RouteCoupons.leafE (κ := κ))
          X M)
    (chartAt : ℕ → (u v : Word) →
      Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
    (chartEntries : ∀ s, ∀ l ∈ T.charts s, ∀ u v, (u, v) ∈ routeTypes T κ.couponType κ.extraTypes l →
      ∃ e, chartAt l u v = some e ∧
        MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e (T.alphabet.coupon l u v))
    (block : ℕ → ℕ → D.presentation.field.K) (field : Bool → ℕ → ℕ → D.presentation.field.K)
    (entrance : EntranceCoupons T ι.toRingHom block field) (folded : T.FoldedExtraction) :
    EvenTableSide D DL DR Ce where
  L := L
  starRing := inferInstance
  ι := ι
  ι_emb := ι_emb
  star_emb := star_emb
  sqrtQ := sqrtQ
  sqrtQ_sq := sqrtQ_sq
  T := T
  keyOf := keyOf
  oldLetters_keys := oldLetters_keys
  fine := fine
  embed := embed
  current := current
  couponType := κ.couponType
  codeWord := codeWord
  codeCurrent := codeCurrent
  codeEmbed := codeEmbed
  actual := actual
  fine_key := fine_key
  current_key := current_key
  names := κ.names
  old := old
  C := C
  f := f
  conj := conj
  hf := hf
  hc := hc
  table := H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
    (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj T.islandLabel) rail T.transportLabel stripAt
    (routeCoreOf T T.islandLabel)
  transportLabel := T.transportLabel
  tr := routeTr κ
  tp := H.tp f conj
  tin := H.tp_input f conj
  tout := H.tp_output f conj
  cur := cur
  transportTable X M hg hM := by
    rw [RouteCoupons.routeCoreTable_of_none H f conj nodup chartAt _ _ _ rail T.transportLabel stripAt _
      (routeCoreOf_islandLabel_none T.transportLabel_not_mem_islandLabels)]
    have hcur : ∀ Z : Word, cur (trW (routeTr κ) Z M) := by
      intro Z
      induction Z with
      | nil => exact hM
      | cons x Z ih => exact cur_closed _ ih x
    exact H.routeChartTable_transport f conj nodup rail T.transportLabel stripAt chartAt
      (fun s h => (T.chartsApart s _ h).2.2.2.2.2 rfl) X M
      ⟨hg.1, fun Y₁ Y₂ h => RouteKeyData.transportRail_eq_false (hg.2 Y₁ Y₂ h) (curKey _ (hcur Y₂))⟩
  transportTableShape := H.routeCoreTable_transportTable rail T.transportLabel stripAt (routeCoreOf T T.islandLabel)
    (fun s h => (T.chartsApart s _ h).2.2.2.2.2 rfl)
    (routeCoreOf_islandLabel_none T.transportLabel_not_mem_islandLabels)
  NT := H.routeCoreNodeTables f conj T.transportLabel T.islandLabel
  types := routeTypes T κ.couponType κ.extraTypes
  occLabels := T.oldLabels ++ κ.extraLabels
  rail := rail
  stripShape := stripShape
  coreShape := coreShapeOf T (routeTypes T κ.couponType κ.extraTypes) T.islandLabel
  reps p terminal typed labels owners shaped charted freshOne v hv :=
    H.routeCoreNodeRep f conj hf rfl old phys T.transportLabel T.islandLabel T.transportApart.1
      (fun _ hk => coreLabel_islandLabel_not_old hk) rail _ terminal typed
      (fun c hc hl => List.mem_append.mp (labels c hc hl)) owners
      (H.listOneEntries_routeCore f conj nodup rotIdx rotIn rotOut line ℓ₀ chartAt rail T.transportLabel stripAt hf rfl
        rotTable hLR (fun s => by cases s; exacts [phys.1, phys.2.1]) old lineOld
        ⟨T.transportApart.2.1, fun s => (T.transportApart.2.2.2.2 s).1⟩ railIn railStrand transportEntries stripShape
        stripEntries _ chartEntries
        (fun s ch hch t ht => (mem_keys_occ κ).mpr ⟨Or.inr (closureExtra s ch hch), ht⟩) coreNodup cur_closed
        cur_offRail curKey shaped charted)
      freshOne hv
  block := block
  field := field
  entrance := entrance
  folded := folded

end SymPlGH.Record.Direct
