module

public import SymPlGH.Paper.Section14RecordPlusRunsGatherStarts
public import SymPlGH.Paper.Section14RecordKitCatalogueCovers
public import SymPlGH.Paper.Section14RecordKitRotation
public import SymPlGH.Paper.Section14RecordPlusDatumFacts
public import SymPlGH.Paper.Section14RecordPlusDatumWords
public import SymPlGH.Paper.Section14RecordMoveShadedFormsJuxt

/-!
# The starts of the runs through the gathering map at the matrix of the datum (proof of Lemma 14.23, `Boxes`)

At the matrix of the datum the gathered letters of a juxtaposition are no colour letters: the target of the gathering
map is the string of the bank wires of the two forms, and the letter of a bank wire is the letter of its vacuum, a
bank letter (`concreteCat_wireWord_notColour`). The catalogue tells its letters apart, keeps the colour letters along
its transports, and lists the old letters of every program, so the start of an output leg of the gathering map
(`Record.gather_runStarts_iff`) holds there with the record hypotheses alone (`Record.gather_runStarts_iff_concrete`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Decision.Even.Exist
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Evaluation.Odd.Record

/-! ## The wires of the program -/

/-- The wires of two optional sides of bank wires are bank wires. -/
theorem optWires_bank {bank : Bool → ℕ → Prop} {R L : Option ℕ} (hR : OptBank bank true R)
    (hL : OptBank bank false L) : ∀ b ∈ optWires R L, ∃ s, bank s b := by
  intro b hb
  simp only [optWires, List.mem_append, Option.mem_toList] at hb
  rcases hb with hb | hb
  · exact ⟨true, hR b hb⟩
  · exact ⟨false, hL b hb⟩

/-- **The letter nodes of a stretch of wires read their letters**, in any later program. -/
theorem legWord_sbWireNodes_append (K : RecordKit) (bs : List ℕ) (ws more : WordProgram) (k m : ℕ)
    (hkm : k + m ≤ bs.length) :
    legWord (ws ++ Record.sbWireNodes K bs ++ more) ((List.range m).map (ws.length + k + ·)) =
      ((bs.drop k).take m).map K.wire := by
  rw [legWord_append _ _ _ (fun p hp => ?_), legWord_sbWireNodes K bs ws k m hkm]
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  simp only [List.mem_range] at hi
  simp only [List.length_append, Record.sbWireNodes, List.length_map]
  omega

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The letters of a string of bank wires are no colour letters** at the matrix of the datum. -/
theorem concreteCat_wireWord_notColour (r : ℕ) {ws : List ℕ}
    (hws : ∀ b ∈ ws, ∃ s, (recordKit X r).bank s ((recordKit X r).wire b)) :
    ∀ a ∈ (plusCatalogue X (routeBlocks X) (routeBanks X)).flatW (ws.map (recordKit X r).wire),
      (plusCatalogue X (routeBlocks X) (routeBanks X)).isColour a = false := by
  intro a ha
  obtain ⟨w, hw, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
  obtain ⟨s, hs⟩ := hws b hb
  have hb' := recordKit_bank_iff.mp hs
  have hwl : (plusCatalogue X (routeBlocks X) (routeBanks X)).wl ((recordKit X r).wire b) =
      [((routeExtraction X).vacLetter ((routeBanks X).vacOf b), true)] := (routeBanks X).bankWord s b hb'
  rw [hwl, List.mem_singleton] at ha
  subst ha
  exact isColour_bank X _ _ (vacLetter_bankLetter (bankWire_digits hb').1) true

/-- **The output legs of the gathering map of a juxtaposition start their runs** at the matrix of the datum
(`Record.gather_runStarts_iff`), for a gathering map whose target is the string of bank wires `ws`. -/
theorem Record.gather_runStarts_iff_concrete (r : ℕ) {R : Record} (hwt : R.WellTyped (recordKit X r))
    (hcov : R.Covered (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r))
    {g t a₁ a₂ : ℕ} {A B : List ℕ} {k : Fin (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature.coupons}
    (e0 : R.exprs[g]? = some (.fixedMap t A B)) (e1 : R.exprs[g + 1]? = some (.mtensor a₁ a₂))
    (e2 : R.exprs[g + 2]? = some (.mcomp g (g + 1))) (ha₁ : a₁ < g) (ha₂ : a₂ < g)
    (hsome : ∀ j < g, Record.plusAt (plusCatalogue X (routeBlocks X) (routeBanks X))
      ((plusCatalogue X (routeBlocks X) (routeBanks X)).legTag R.program) (recordKit X r) R j =
        some (Record.nodeTagged (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r) R j))
    (hk : (plusCatalogue X (routeBlocks X) (routeBanks X)).fixed t (legWord R.program A) (legWord R.program B) = some k)
    {ws : List ℕ} (hB : legWord R.program B = ws.map (recordKit X r).wire)
    (hws : ∀ b ∈ ws, ∃ s, (recordKit X r).bank s ((recordKit X r).wire b))
    {c₁ c₂ : CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature} {back₁ fwd₁ back₂ fwd₂ : ℕ × ℕ → ℕ × ℕ}
    {bB₁ bF₁ bB₂ bF₂ : ℕ → OccBlock → OccBlock} {NM₁ NC₁ NM₂ NC₂ : ℕ × ℕ → Prop}
    (X₁ : FormRunsX (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r) R
      (Record.nodeTagged (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r) R a₁) c₁
      back₁ fwd₁ bB₁ bF₁ NM₁ NC₁)
    (X₂ : FormRunsX (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r) R
      (Record.nodeTagged (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r) R a₂) c₂
      back₂ fwd₂ bB₂ bF₂ NM₂ NC₂)
    (hlen : (runSrc ((plusCatalogue X (routeBlocks X) (routeBanks X)).plusProgram R.program)
      (.tensor (Record.nodeTagged (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r) R a₁)
        (Record.nodeTagged (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r) R a₂)) 0).length =
        ((plusCatalogue X (routeBlocks X) (routeBanks X)).flatW (legWord R.program B)).length)
    (hnd : ∀ j < ((plusCatalogue X (routeBlocks X) (routeBanks X)).flatW (legWord R.program B)).length,
      ∀ k' < ((plusCatalogue X (routeBlocks X) (routeBanks X)).flatW (legWord R.program B)).length,
      srcLetter ((plusCatalogue X (routeBlocks X) (routeBanks X)).plusProgram R.program)
          (.tensor (Record.nodeTagged (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r) R a₁)
            (Record.nodeTagged (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r) R a₂)) j =
        srcLetter ((plusCatalogue X (routeBlocks X) (routeBanks X)).plusProgram R.program)
          (.tensor (Record.nodeTagged (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r) R a₁)
            (Record.nodeTagged (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r) R a₂)) k' →
      j = k') :
    ∀ j < ((plusCatalogue X (routeBlocks X) (routeBanks X)).flatW (legWord R.program B)).length,
      (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r) R
          (legOfCode (legCode g 0 (((plusCatalogue X (routeBlocks X) (routeBanks X)).flatW (legWord R.program A)).length + j))).1
          (legOfCode (legCode g 0 (((plusCatalogue X (routeBlocks X) (routeBanks X)).flatW (legWord R.program A)).length + j))).2.1
          (legOfCode (legCode g 0 (((plusCatalogue X (routeBlocks X) (routeBanks X)).flatW (legWord R.program A)).length + j))).2.2
          = true ↔
        (((runSrc ((plusCatalogue X (routeBlocks X) (routeBanks X)).plusProgram R.program)
          (.tensor (Record.nodeTagged (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r) R a₁)
            (Record.nodeTagged (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r) R a₂)) 0).getD j
              ((0, 0), false)).2 = false ∧
        ∀ e ∈ markers (CExpr.tensor (Record.nodeTagged (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r) R a₁)
            (Record.nodeTagged (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r) R a₂)),
          LinkedAt ((plusCatalogue X (routeBlocks X) (routeBanks X)).plusProgram R.program)
            (.tensor (Record.nodeTagged (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r) R a₁)
              (Record.nodeTagged (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r) R a₂)) 0
            (srcLetter ((plusCatalogue X (routeBlocks X) (routeBanks X)).plusProgram R.program)
              (.tensor (Record.nodeTagged (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r) R a₁)
                (Record.nodeTagged (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r) R a₂)) j) (e.1, 0) →
          Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r) R
            (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = false)) :=
  Record.gather_runStarts_iff (plusCatalogue_lettersApart X _ _) (plusCatalogue_transColour X _ _)
    (plusCatalogue_wordsListed X _ _ _) (plusCatalogue_oldWords X _ _ _) hwt hcov e0 e1 e2 ha₁ ha₂ hsome hk
    (by rw [hB]; exact concreteCat_wireWord_notColour X r hws) X₁ X₂ hlen hnd

end Route

end SymPlGH.Paper.Section14Record
