module

public import SymPlGH.Paper.Section14PlusDiscC1KeyVal
public import SymPlGH.Paper.Section14PlusColourKeyDiscOn

/-!
# The value of a key with the colour summands summed, as a value of its disc, at a closed text (proof of Lemma 14.36)

As `plusDropKey_val` of `Section14PlusDiscC1KeyVal`, at a closed text `t : ClosedTextOn X ws c` of any compressed
expression `c` (`plusDropKeyOn_val`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

section Plus

open SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {words : List GroupWordNode}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)

variable (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ →
    ∀ a, Fin ((𝐫𝐝) a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

set_option maxHeartbeats 4000000 in
/-- **The value of the disc of a key at the dropped data of its disc**, at the labels `ℓ` of the text: the station row
of the expansion read with mirrors with the readers at `Q` replaced afterwards, at the labels of the dropped data at
`ℓ` carried along `toMirrors_dropReads`, at the front numbers named at `ℓ`. -/
theorem plusDropKeyOn_val (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c) (k : PlusDiscKey X) (d₀ : PlusDiscAtDataOn X r₀ t)
    (cq : ℕ → Bool) (ℓ : PlusTextLabOn t) :
    (plusKeyDiscZOfOn X frZ dfl r₀ t k (plusDropDataOn cq d₀) (words := words)).val ℓ =
      stationRow (plusMLs X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (𝐦𝐌) (plusTwist X (routeTyping X) (concExtra X))
        (𝐫𝐝) (𝐡𝐫) k.2.2.1 (dropReads (fun i => cq (i + d₀.o)) ((𝐔).toMirrors d₀.e))
        (dropMirrorLab (𝐔) (fun i => cq (i + d₀.o)) d₀.e (plusDiscLabKOn X (plusDropDataOn cq d₀) ℓ))
        (frontOfNums d₀.v (plusFrontKOn X frZ r₀ t k ℓ)) (frontOfNums_letters _ _) k.2.2.2 := by
  rw [plusKeyDiscZOfOn_val]
  exact stationRow_cast (plusMLs X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (𝐦𝐌)
    (plusTwist X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐡𝐫) k.2.2.1
    (toMirrors_dropReads (𝐔) (fun i => cq (i + d₀.o)) d₀.e) _ _ _ _

end Plus

end SymPlGH.Paper.Section14Record
