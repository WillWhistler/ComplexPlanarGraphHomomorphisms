module

public import SymPlGH.Paper.Section14RecordPlusEntryOldValues
public import SymPlGH.Paper.Section14RecordPlusEvalKit
public import SymPlGH.Even.Direct.RouteCore.RouteCoreReps
public import SymPlGH.Even.Direct.Route.RouteDatumFacts

/-!
# The values of the island table at the kit (Section 14.10)

The island cores of the evaluation of `D⁺` at the kit are read by the island table (`kitIslandTable`). At the label of
the unit, the split, an enlarged strip or an enlarged leaf of a side, at the words of its shape, the island table has an
entry, and its value, read on index lists, is the coupon of the replay table of the route at that label and these words
(`kitIslandTable_coreValue`): the entry is the entry of the table of the route as an expression of `D⁺`, which has the
value of the route (`expValue_plusIslandOf`), and the entry of the route represents the coupon of the table at its
label (`routeTableSide_coreEntry`). No closure of a bank shares such a label (`kitCloseTable_core`). Read as
the table coupon of a compressed expression between two port words, it expands without variables to this value
(`kitIsland_expandsTo_cu`, `kitIsland_expandsTo_dp`, `kitIsland_expandsTo_sl`, `kitIsland_expandsTo_dl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

/-! ## A table coupon of a compressed expression -/

section Generic

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] (dim : Fin n → ℕ)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)

/-- **A table coupon between two port words expands to the value of its entry.** -/
theorem expandsTo_table {Xe : CompressedExpansion S} {ws : WordProgram} {l : ℕ} {p q : ℕ × Bool} {u v : Word}
    (hp : portWordAt ws p = u) (hq : portWordAt ws q = v) {E : OExpr S (u.map Xe.letterOf) (v.map Xe.letterOf)}
    (h : Xe.table l u v = some E) {F : List ℕ → List ℕ → 𝕜} (hE : ExpValue dim mat E F) :
    ExpandsTo dim mat Xe ws (.table l p q) (u.map Xe.letterOf) (v.map Xe.letterOf) F := by
  subst hp hq
  exact ⟨E, by simp [CExpr.expandVars, h], hE⟩

end Generic

/-! ## The core entries of the table of the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K

/-- **The labels of the island cores of the route are distinct** for distinct kinds. -/
theorem routeCoreLabel_injective : Function.Injective (coreLabel (𝕋) (𝕋).islandLabel) := fun k k' h =>
  coreCode_injective (by
    have h' := h
    rw [route_core_label, route_core_label] at h'
    simpa [EvenTableInputs.islandLabelAt] using h')

/-- **The table of the route has an entry at the label of a unit, a split, a strip or a leaf of the island cores**,
at the words of its shape, and the entry represents the coupon of the replay table at that label. -/
theorem routeTableSide_coreEntry {k : CoreKind} (hk : k ∈ coreKinds (𝕋)) {u v : Word}
    (ht : coreShapeAt (𝕋) (fun _ => []) (𝕋).islandLabel k (u, v)) :
    ∃ x, (routeTableSide X).table (coreLabel (𝕋) (𝕋).islandLabel k) u v = some x ∧
      MapRep ((routeDatumAt X (routeTyping X)).datum 𝐟 𝐜).letterDim
        ((routeDatumAt X (routeTyping X)).datum 𝐟 𝐜).signatureMat x
        ((𝕋).alphabet.coupon (coreLabel (𝕋) (𝕋).islandLabel k) u v) := by
  have hstr : ∀ s, (𝕋).L.strand s ∈ (routeKeyData X (routeTyping X)).names := fun s => by
    cases s
    exacts [(routeNames_phys X (routeTyping X)).1, (routeNames_phys X (routeTyping X)).2.1]
  have railA : ∀ s, RouteCoupons.nameLetterOf (κ := routeKeyData X (routeTyping X))
      ((routeDatumAt X (routeTyping X)).lo ((𝕋).L.strand s, true)) ∈ (routeKeyData X (routeTyping X)).railLetters ∧
      (RouteCoupons.nameLetterOf (κ := routeKeyData X (routeTyping X))
        ((routeDatumAt X (routeTyping X)).lo ((𝕋).L.strand s, true))).1 = (𝕋).L.strand s := fun s =>
    ⟨routeRailIn X (routeTyping X) _ (routeRail_strand X (routeTyping X) s),
      by rw [RouteCoupons.nameLetterOf_lo (C := routeDatumAt X (routeTyping X)) (hstr s)]⟩
  obtain ⟨x, hx⟩ := (routeCouponsAt X (routeTyping X)).coreAt_some_of_shapeAt 𝐟 𝐜
    (nodup := routeNames_nodup X (routeTyping X)) (rotIdx := routeRotIdx X (routeTyping X))
    (rotIn := route_rot_in X (routeTyping X)) (rotOut := route_rot_out X (routeTyping X))
    (line := routeLine X (routeTyping X)) (ℓ₀ := (routeDatumAt X (routeTyping X)).lo ((𝕋).L.host, false))
    (types := fun _ => []) railA (routeNames_old X (routeTyping X)) (routeLine_old X (routeTyping X))
    (fun _ _ _ t ht => absurd ht List.not_mem_nil) k hk u v ht
  have hkl : routeCoreOf (𝕋) (𝕋).islandLabel (coreLabel (𝕋) (𝕋).islandLabel k) = some k :=
    routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) hk
  have he : (routeTableSide X).table (coreLabel (𝕋) (𝕋).islandLabel k) u v = some x := by
    rw [routeTableSide_table, RouteCoupons.routeCoreTable_of_some _ _ _ _ _ _ _ _ _ _ _ _ hkl]
    exact hx
  refine ⟨x, he, ?_⟩
  rw [routeTableSide_table] at he
  have hdim : ∀ a : Letter, a.1 ∈ (routeKeyData X (routeTyping X)).names →
      ((routeDatumAt X (routeTyping X)).datum 𝐟 𝐜).letterDim
        (loD (routeDatumAt X (routeTyping X)) 𝐟 𝐜 a) = (𝕋).alphabet.dim a.1 :=
    fun a ha => (routeDatumAt X (routeTyping X)).letterDim_lo ha
  exact (routeCouponsAt X (routeTyping X)).routeCoreTable_core_mapRep (routeRail X) (𝕋).transportLabel
    (routeStripAt X (routeTyping X) 𝐟 𝐜) (routeCoreOf (𝕋) (𝕋).islandLabel)
    (routeDatum_rangeSection X (routeTyping X)) (fun _ _ h => routeCoreOf_label h)
    (fun s => (𝕋).enlargedUnitLaw s) (fun s => (𝕋).enlargedSplitLaw s)
    (fun a Y => ((𝕋).islandLabel_wordFree a 0 0 Y []).1) (fun a Z => ((𝕋).islandLabel_wordFree a 0 0 [] Z).2.1)
    (slAtOf_mapRep (routeDatum_rangeSection X (routeTyping X)) (routeRotTable X (routeTyping X)) hdim hstr
      (routeStrands_ne X (routeTyping X)) (fun s => (𝕋).enlargedStripLaw s))
    (dlAtOf_mapRep (routeDatum_rangeSection X (routeTyping X)) (routeRotTable X (routeTyping X)) hdim hstr
      (fun s => (𝕋).enlargedLeafLaw s))
    ((routeCouponsAt X (routeTyping X)).clAtOf_mapRep (routeDatum_rangeSection X (routeTyping X)) (𝕋).islandLabel)
    hkl u v x he

end Route

/-! ## The core entries of the island table at the kit -/

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

local notation "𝕋" => routeTable X (routeTyping X)
local notation "𝐑" => routeTyping X
local notation "𝐞" => kitExtra X B V
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K

/-- Every closure key of the banks sits at the label of the closure of a chart. -/
theorem kitCloseKeys_label {p : ℕ × PlusKey} (hp : p ∈ kitCloseKeys X B V) :
    ∃ s ch, p.1 = coreLabel (𝕋) (𝕋).islandLabel (.cl s ch) := by
  simp only [kitCloseKeys, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨b, -, hp | hp⟩ | ⟨b, -, hp | hp⟩ <;> subst hp <;> exact ⟨_, _, rfl⟩

/-- **No closure of a bank sits at the label of a unit, a split, a strip or a leaf.** -/
theorem kitCloseTable_core {k : CoreKind} (hcl : ∀ s ch, k ≠ .cl s ch) (u v : Word) :
    kitCloseTable X B V (coreLabel (𝕋) (𝕋).islandLabel k) u v = none := by
  unfold kitCloseTable
  refine List.findSome?_eq_none_iff.mpr fun p hp => ?_
  obtain ⟨s, ch, hs⟩ := kitCloseKeys_label X B V hp
  have hne : p.1 ≠ coreLabel (𝕋) (𝕋).islandLabel k := fun h =>
    hcl s ch (routeCoreLabel_injective X (hs.symm.trans h)).symm
  rw [ite_eq_right_iff.mpr fun h => absurd h hne]

/-- **The island table at the label of a unit, a split, a strip or a leaf has the value of the replay table**: at the
words of the shape of the kind, the island table has an entry, whose value read on index lists is the coupon of the
replay table of the route at that label and these words. -/
theorem kitIslandTable_coreValue {k : CoreKind} (hk : k ∈ coreKinds (𝕋)) (hcl : ∀ s ch, k ≠ .cl s ch) {u v : Word}
    (ht : coreShapeAt (𝕋) (fun _ => []) (𝕋).islandLabel k (u, v)) :
    ∃ E, kitIslandTable X B V (coreLabel (𝕋) (𝕋).islandLabel k) u v = some E ∧
      ExpValue (routeLifted (plusTD X (𝐑) (𝐞)) 𝐟 𝐜 (routePerm X)).dim (routeMat (plusCore X (𝐑) (𝐞)) 𝐟 𝐜) E
        ((𝕋).alphabet.coupon (coreLabel (𝕋) (𝕋).islandLabel k) u v) := by
  obtain ⟨x, hx, hF⟩ := routeTableSide_coreEntry X hk ht
  rw [kitIslandTable_core X B V (kitCloseTable_core X B V hcl u v)]
  have hkt : kitCoreTable X (coreLabel (𝕋) (𝕋).islandLabel k) u v = some x := by
    rw [kitCoreTable_of_core X (routeCoreOf_coreLabel (routeCoreNodup X (𝐑)) hk) hcl]
    exact hx
  exact expValue_plusIslandOf X (𝐑) (𝐞) hkt hF

variable (tbl : ℕ → (u v : Word) → Option (OExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature
  (u.map (plusLo X (routeTyping X) (kitExtra X B V))) (v.map (plusLo X (routeTyping X) (kitExtra X B V)))))

/-- **The unit of the enlarged COPY of a side expands to its coupon**: read between the port words
`[Aᵛ, A]` and `[Aᵛ, Aᵛ, A]` of the strand `A` of the side, over an expansion whose table at its label is the island
table. -/
theorem kitIsland_expandsTo_cu (s : Bool) {ws : WordProgram} {p r : ℕ × Bool}
    (hp : portWordAt ws p = [((𝕋).L.strand s, true), ((𝕋).L.strand s, false)])
    (hr : portWordAt ws r = enlargedLegWord ((𝕋).L.strand s))
    (htbl : tbl ((kitEvalData X B V).labCu s) [((𝕋).L.strand s, true), ((𝕋).L.strand s, false)]
        (enlargedLegWord ((𝕋).L.strand s)) =
      kitIslandTable X B V ((kitEvalData X B V).labCu s) [((𝕋).L.strand s, true), ((𝕋).L.strand s, false)]
        (enlargedLegWord ((𝕋).L.strand s))) :
    ExpandsTo (routeLifted (plusTD X (𝐑) (𝐞)) 𝐟 𝐜 (routePerm X)).dim (routeMat (plusCore X (𝐑) (𝐞)) 𝐟 𝐜)
      { plusX X (𝐑) (𝐞) with table := tbl } ws (.table ((kitEvalData X B V).labCu s) p r)
      ([((𝕋).L.strand s, true), ((𝕋).L.strand s, false)].map (plusLo X (𝐑) (𝐞)))
      ((enlargedLegWord ((𝕋).L.strand s)).map (plusLo X (𝐑) (𝐞)))
      ((𝕋).alphabet.coupon ((𝕋).islandLabel (.cu ((𝕋).L.strand s)))
        [((𝕋).L.strand s, true), ((𝕋).L.strand s, false)] (enlargedLegWord ((𝕋).L.strand s))) := by
  obtain ⟨E, hE, hv⟩ := kitIslandTable_coreValue X B V (k := .cu s)
    (mem_coreKinds (Or.inl (Or.inl rfl))) (fun _ _ h => by cases h) rfl
  exact expandsTo_table _ _ hp hr (htbl.trans hE) hv

/-- **The split of an enlarged leg of a side expands to its coupon**: read between the port words
`[Aᵛ, Aᵛ, A]` and `[Aᵛ, Aᵛ, A, Aᵛ, Aᵛ, A]`. -/
theorem kitIsland_expandsTo_dp (s : Bool) {ws : WordProgram} {p r : ℕ × Bool}
    (hp : portWordAt ws p = enlargedLegWord ((𝕋).L.strand s))
    (hr : portWordAt ws r = enlargedLegWord ((𝕋).L.strand s) ++ enlargedLegWord ((𝕋).L.strand s))
    (htbl : tbl ((kitEvalData X B V).labDp s) (enlargedLegWord ((𝕋).L.strand s))
        (enlargedLegWord ((𝕋).L.strand s) ++ enlargedLegWord ((𝕋).L.strand s)) =
      kitIslandTable X B V ((kitEvalData X B V).labDp s) (enlargedLegWord ((𝕋).L.strand s))
        (enlargedLegWord ((𝕋).L.strand s) ++ enlargedLegWord ((𝕋).L.strand s))) :
    ExpandsTo (routeLifted (plusTD X (𝐑) (𝐞)) 𝐟 𝐜 (routePerm X)).dim (routeMat (plusCore X (𝐑) (𝐞)) 𝐟 𝐜)
      { plusX X (𝐑) (𝐞) with table := tbl } ws (.table ((kitEvalData X B V).labDp s) p r)
      ((enlargedLegWord ((𝕋).L.strand s)).map (plusLo X (𝐑) (𝐞)))
      ((enlargedLegWord ((𝕋).L.strand s) ++ enlargedLegWord ((𝕋).L.strand s)).map (plusLo X (𝐑) (𝐞)))
      ((𝕋).alphabet.coupon ((𝕋).islandLabel (.dp ((𝕋).L.strand s))) (enlargedLegWord ((𝕋).L.strand s))
        (enlargedLegWord ((𝕋).L.strand s) ++ enlargedLegWord ((𝕋).L.strand s))) := by
  obtain ⟨E, hE, hv⟩ := kitIslandTable_coreValue X B V (k := .dp s)
    (mem_coreKinds (Or.inl (Or.inr (Or.inl rfl)))) (fun _ _ h => by cases h) rfl
  exact expandsTo_table _ _ hp hr (htbl.trans hE) hv

/-- **The enlarged strip of a side on a word of old letters expands to its coupon**: read between
the port words `[Aᵛ, Aᵛ, A]` and `Y [Aᵛ, Aᵛ, A] Yᵛ`. -/
theorem kitIsland_expandsTo_sl (s : Bool) (Y : Word) (hY : ∀ y ∈ Y, y.1 ∈ (𝕋).oldLetters) {ws : WordProgram}
    {p r : ℕ × Bool} (hp : portWordAt ws p = enlargedLegWord ((𝕋).L.strand s))
    (hr : portWordAt ws r = Y ++ (enlargedLegWord ((𝕋).L.strand s) ++ WordNode.dualWord Y))
    (htbl : tbl ((kitEvalData X B V).labSl s) (enlargedLegWord ((𝕋).L.strand s))
        (Y ++ (enlargedLegWord ((𝕋).L.strand s) ++ WordNode.dualWord Y)) =
      kitIslandTable X B V ((kitEvalData X B V).labSl s) (enlargedLegWord ((𝕋).L.strand s))
        (Y ++ (enlargedLegWord ((𝕋).L.strand s) ++ WordNode.dualWord Y))) :
    ExpandsTo (routeLifted (plusTD X (𝐑) (𝐞)) 𝐟 𝐜 (routePerm X)).dim (routeMat (plusCore X (𝐑) (𝐞)) 𝐟 𝐜)
      { plusX X (𝐑) (𝐞) with table := tbl } ws (.table ((kitEvalData X B V).labSl s) p r)
      ((enlargedLegWord ((𝕋).L.strand s)).map (plusLo X (𝐑) (𝐞)))
      ((Y ++ (enlargedLegWord ((𝕋).L.strand s) ++ WordNode.dualWord Y)).map (plusLo X (𝐑) (𝐞)))
      ((𝕋).alphabet.coupon ((𝕋).islandLabel (.sl ((𝕋).L.strand s) Y)) (enlargedLegWord ((𝕋).L.strand s))
        (Y ++ (enlargedLegWord ((𝕋).L.strand s) ++ WordNode.dualWord Y))) := by
  obtain ⟨E, hE, hv⟩ := kitIslandTable_coreValue X B V (k := .sl s)
    (mem_coreKinds (Or.inl (Or.inr (Or.inr (Or.inl rfl))))) (fun _ _ h => by cases h) ⟨Y, hY, rfl⟩
  exact expandsTo_table _ _ hp hr (htbl.trans hE) hv

/-- **The enlarged leaf of a side on a word of old letters expands to its coupon**: read between the port
words `[Aᵛ] Z [A]` and `Z`. -/
theorem kitIsland_expandsTo_dl (s : Bool) (Z : Word) (hZ : ∀ y ∈ Z, y.1 ∈ (𝕋).oldLetters) {ws : WordProgram}
    {p r : ℕ × Bool} (hp : portWordAt ws p = [((𝕋).L.strand s, true)] ++ (Z ++ [((𝕋).L.strand s, false)]))
    (hr : portWordAt ws r = Z)
    (htbl : tbl ((kitEvalData X B V).labDl s) ([((𝕋).L.strand s, true)] ++ (Z ++ [((𝕋).L.strand s, false)])) Z =
      kitIslandTable X B V ((kitEvalData X B V).labDl s)
        ([((𝕋).L.strand s, true)] ++ (Z ++ [((𝕋).L.strand s, false)])) Z) :
    ExpandsTo (routeLifted (plusTD X (𝐑) (𝐞)) 𝐟 𝐜 (routePerm X)).dim (routeMat (plusCore X (𝐑) (𝐞)) 𝐟 𝐜)
      { plusX X (𝐑) (𝐞) with table := tbl } ws (.table ((kitEvalData X B V).labDl s) p r)
      (([((𝕋).L.strand s, true)] ++ (Z ++ [((𝕋).L.strand s, false)])).map (plusLo X (𝐑) (𝐞)))
      (Z.map (plusLo X (𝐑) (𝐞)))
      ((𝕋).alphabet.coupon ((𝕋).islandLabel (.dl ((𝕋).L.strand s) Z))
        ([((𝕋).L.strand s, true)] ++ (Z ++ [((𝕋).L.strand s, false)])) Z) := by
  obtain ⟨E, hE, hv⟩ := kitIslandTable_coreValue X B V (k := .dl s)
    (mem_coreKinds (Or.inl (Or.inr (Or.inr (Or.inr rfl))))) (fun _ _ h => by cases h) ⟨Z, hZ, rfl⟩
  exact expandsTo_table _ _ hp hr (htbl.trans hE) hv

end Kit

end SymPlGH.Paper.Section14Record
