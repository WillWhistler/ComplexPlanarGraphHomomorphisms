module

public import SymPlGH.Paper.Section14PlusDiscFamilyRootAtom
public import SymPlGH.Paper.Section14PlusTableReadH
public import SymPlGH.Even.Direct.TD.TDOracleMixLeafP

/-!
# The program of names at turns and at variables of the root

The even branch calls the program of names at turns. The odd branch reads a coordinate
of the decoded codes of the input tuple, using the kinds of variables at the closed text.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CompileProg (NB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run)

open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run appP appP_run isNatProgram isNatProgram_run)

section Generic

variable {I : Type} {eI : BitEncoding I}
  (ms js : Program I (List ℕ) eI (listBitEncoding NB))

/-- Emit the coordinates of the name part of a pair key. -/
def rootAtomIdsP : Program I (List ℕ) eI (listBitEncoding NB) :=
  appP (mapWithProgram ms (addP (entProgram NB) (entProgram NB)))
    (mapWithProgram js (addP (addP (entProgram NB) (entProgram NB)) (constant _ NB 1)))

theorem rootAtomIdsP_run (x : I) :
    (rootAtomIdsP ms js).run x = rootAtomIds (ms.run x) (js.run x) := by
  simp only [rootAtomIdsP, appP_run, mapWithProgram_run, addP_run, entProgram_run, constant_run,
    rootAtomIds, two_mul]

end Generic

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐭𝐥" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
/-- The encoding of the input of a query. -/
local notation "𝐐𝐁" => prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝))

local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (𝐓𝐃) (le_refl _) (plusTD_laws X (routeTyping X) (concExtra X))

variable (hid : (r : Record) → (t : PlusClosedText X Cp r) → PlusTextTuple X r t → ℕ → Fin 𝐭𝐥)
  (hidP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin 𝐭𝐥) 𝐐𝐁 (finBitEncoding 𝐭𝐥))
  (words : List GroupWordNode)

/-- The name program for the two kinds of coordinates of a pair key. -/
def hidRP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin 𝐭𝐥) 𝐐𝐁 (finBitEncoding 𝐭𝐥) :=
  let jP := natDivProgram (plusQlP X) 2
  let ysP := (routeCodesProgram (𝐂𝐋) (textLabelCode (𝐓𝐃)) (plusKDP X S)).comp
    ((plusQxP X).fanout (plusQzP X))
  ifProgram (isNatProgram (SymPlGH.Record.Direct.natModProgram (plusQlP X) 2) 0)
    (hidP.comp (((plusQxP X).fanout jP).fanout (plusQzP X)))
    (getDP jP ysP (textLabelCode (𝐓𝐃) 1))

set_option maxHeartbeats 2000000 in
/-- The name program hypothesis of `plusQueryH_read_of_names` for the mixed map of names. -/
theorem hidRP_hhid (hhid : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ z : PlusTextTuple X r t,
    plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words z →
    ∀ j, hidP.run ((x, j), List.ofFn z) = hid r t z j) :
    ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ z : PlusTextTuple X r t,
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words z →
      ∀ j, (hidRP X S hidP).run ((x, j), List.ofFn z) = hidR X hid r t z j := by
  intro x r t ho z hz j
  obtain ⟨root, hout⟩ := plusFoldText_outcome X S ho
  have hKD := plusKDP_run X S x r root hout t.hE
  have hcodes := plusCodesP_run (plusKDP X S) x hKD hz
  simp only [hidRP, ifProgram_run, isNatProgram_run, SymPlGH.Record.Direct.natModProgram_run,
    natDivProgram_run, plusQlP, plusQxP, plusQzP, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, getDP_run, hcodes, hhid x r t ho z hz, hidR, plusRootAtom]
  by_cases h : j % 2 = 0 <;> simp [h]


end SymPlGH.Paper.Section14Record
