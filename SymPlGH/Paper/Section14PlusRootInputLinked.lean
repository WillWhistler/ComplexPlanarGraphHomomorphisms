module

public import SymPlGH.Paper.Section14PlusDiscTextLinked
public import SymPlGH.Paper.Section14DiscP2SeamRun
public import SymPlGH.Paper.Section14PlusRootSuppColourOn
public import SymPlGH.Paper.Section14PlusTextDiscPrime

/-!
# The chains of the turns of the disc of the root with the seams (proof of Lemma 14.36, Lemma 14.55)

At the closed record of an outcome of the run, read with the legs of its discs, every turn coordinate of the closed
text of the disc of the root with the seams that is no coordinate of a colour turn is carried by a turn letter off the
colour wires (`not_colourTurnC_of_plusColourCoords`), which is linked to a variable (`p2_run'`); so `plusChainAt` finds
a chain there.

* `plusDiscText_chain_run'`: **every turn of the disc of the root with the seams off the colour turns has a chain**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation
open SymPlGH.Problem.CaiChen SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The expansion along the disc of the closed text. -/
local notation "𝐜𝐜" => flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))
/-- The turn coordinates of the expansion along the disc of the closed text. -/
local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) 𝐜𝐜

set_option maxHeartbeats 4000000 in
/-- **Every turn of the disc of the root with the seams off the colour turns has a chain** (Lemma 14.55, Lemma 14.36),
at the closed record of an outcome of the run, read with the legs of its discs: at every turn coordinate of the closed
text of the disc of the node `root` of the family with the seams that is no coordinate of a colour turn, `plusChainAt`
finds a chain from the reader of a variable of the text. -/
theorem plusDiscText_chain_run' {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (tD : PlusDiscText X Cp r)
    (hroot : tD.IsRoot' (plusSeamCands X) root) :
    ∀ (m : ℕ) (hm : m < (𝐰𝐜).length),
      plusColourCoordsOn X r tD.toOn ((𝐰𝐜)[m]) = false →
        (plusChainAt X (routeTyping X) (concExtra X) (runWs X Cp r) 𝐜𝐜 m).isSome := by
  intro m hm hcol
  obtain ⟨x₁, hx⟩ := plus_exists_carrier X (routeTyping X) (concExtra X) (runWs X Cp r) 𝐜𝐜
    (by rw [tD.hE]; rfl) m hm
  have hnc := not_colourTurnC_of_plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) r.program
    (runWs X Cp r) hm hcol hx
  exact plusChainAt_isSome hx (p2_run' H h hroot tD.hE _ x₁ m hx hnc)

end SymPlGH.Paper.Section14Record
