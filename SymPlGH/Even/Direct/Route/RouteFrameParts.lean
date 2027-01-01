module

public import SymPlGH.Even.Direct.Route.RouteFrameTwist

/-!
# The frame parts of the even datum and of the route with the code legs on the slots

Lemmas 13.27 and 14.35 (the code legs on the slots), read in
the labelled frame of Lemma 14.24.

The frame parts with the labelled twisted resolutions at placements of the codes and of the names hold with the code
legs of the datum on its slots (`RecordCodeLegs.ofSlots`, at the slot width):
`EvenDatumCore.parts_of_ports_twist_slots`, `EvenDatumCore.parts_of_names_twist_slots`, and at the datum of the typed
names of the route, `routeTD_parts_of_names_twist_slots`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open Matrix SymPlGH SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Even.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open PhysicalFrame

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}

variable {C} {H : Type} {A : H → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}

variable (C) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))

local notation "PWord" => SymPlGH.Decision.Spaces.Word (SymPlGH.Evaluation.Odd.Typed.Letter Rp)

/-- **The frame parts at placements of the codes and of the letters, with the code legs on the
slots** (Lemmas 14.24 and 14.35 and Section 13): as `EvenDatumCore.parts_of_ports_twist`, with the
code legs of the datum on
its slots at the slot width, which is positive. -/
theorem parts_of_ports_twist_slots (codePl : ∀ s, PortPlacement Rp (C.family.X s))
    (letterPl : ∀ a, PortPlacement Rp (Fin ((C.datum f conj).letterDim a)))
    (emptyWire : (1 : Matrix Unit Unit ℂ) ∈ Rp.currentCodeMapBank (shores (.empty : PWord))
      (shores (.empty : PWord)) (currents (.empty : PWord)) (currents (.empty : PWord)) (emptyChart qP)
      (emptyChart qP))
    (mul : ∀ s : C.sorts, copyProduct (C.family.X s) ∈ Rp.currentCodeMapBank
      (Fin.append (shores (codePl s).word) (shores (codePl s).word)) (shores (codePl s).word)
      (Fin.append (currents (codePl s).word) (currents (codePl s).word)) (currents (codePl s).word)
      (orderedProductChart (codePl s).wordChart (codePl s).wordChart) (codePl s).wordChart)
    (cross : ∀ s t : C.sorts, C.family.cross s t ∈ Rp.currentCodeMapBank
      (Fin.append (shores (codePl s).word) (shores (codePl t).word))
      (Fin.append (shores (codePl t).word) (shores (codePl s).word))
      (Fin.append (currents (codePl s).word) (currents (codePl t).word))
      (Fin.append (currents (codePl t).word) (currents (codePl s).word))
      (orderedProductChart (codePl s).wordChart (codePl t).wordChart)
      (orderedProductChart (codePl t).wordChart (codePl s).wordChart))
    (unitC : ∀ s : C.sorts, unitColumn (C.family.X s) ∈ Rp.currentCodeMapBank (shores (.empty : PWord))
      (shores (codePl s).word) (currents (.empty : PWord)) (currents (codePl s).word) (emptyChart qP)
      (codePl s).wordChart)
    (comul : ∀ s : C.sorts, copyMatrix (C.family.X s) ∈ Rp.currentCodeMapBank (shores (codePl s).word)
      (Fin.append (shores (codePl s).word) (shores (codePl s).word)) (currents (codePl s).word)
      (Fin.append (currents (codePl s).word) (currents (codePl s).word))
      (codePl s).wordChart (orderedProductChart (codePl s).wordChart (codePl s).wordChart))
    (counit : ∀ s : C.sorts, (unitColumn (C.family.X s))ᴴ ∈ Rp.currentCodeMapBank (shores (codePl s).word)
      (shores (.empty : PWord)) (currents (codePl s).word) (currents (.empty : PWord)) (codePl s).wordChart
      (emptyChart qP))
    (adj : Rp.AdjointClosed)
    (hP : ∀ (a : Fin (C.datum f conj).letters) (s : C.sorts), (C.letterCarrier a).pass s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (codePl s).word) (shores (letterPl a).word))
      (Fin.append (shores (letterPl a).word) (shores (codePl s).word))
      (Fin.append (currents (codePl s).word) (currents (letterPl a).word))
      (Fin.append (currents (letterPl a).word) (currents (codePl s).word))
      (orderedProductChart (codePl s).wordChart (letterPl a).wordChart)
      (orderedProductChart (letterPl a).wordChart (codePl s).wordChart))
    (coaction : ∀ a : Fin (C.datum f conj).letters,
      CoactionMem (codePl (C.inputs.letterSort a)) (letterPl a) (C.letterReader a).proj)
    (pts : ∀ s : C.sorts, C.family.X s)
    (hcoupon : CouponsZeroMem (C.datum f conj) C.family C.sort
      (placementOfPorts (C.datum f conj) C.family codePl letterPl emptyWire) C.resolution C.full
      (C.datumSlot f conj) (slotPlace_typed (C.datum f conj) C.family C.sort (C.datum_slots f conj))
      (slotPlace_injective (C.datum f conj) C.family C.sort (C.datum_slots f conj)))
    (hact : ActualsOfPlacement (C.datum f conj) C.family C.sort C.resolution
      (placementOfPorts (C.datum f conj) C.family codePl letterPl emptyWire) C.actuals)
    (typedFT : ∀ X Y : PWord, (actualRays Pr.field.complexEmbedding X Y).Finite)
    [Group H] {act : H → (C.datum f conj).Perms → (C.datum f conj).Perms} (hA : TwistLaws (C.datum f conj) A act)
    (tw : C.FrameTwist A)
    (transfer : ∀ (t : H) (s : C.sorts), codeTransfer (tw.πs t) (tw.πx t) s ∈ Rp.currentCodeMapBank
      (shores (codePl s).word) (shores (codePl (tw.πs t s)).word) (currents (codePl s).word)
      (currents (codePl (tw.πs t s)).word) (codePl s).wordChart (codePl (tw.πs t s)).wordChart) :
    0 < (C.datum f conj).slotWidth ∧ ∃ PF : PhysicalFrame (C.datum f conj) (C.datum f conj).slotWidth,
      PhysicalClosure PF (C.datum_laws hf hc)
          (RecordCodeLegs.ofSlots (C.datum f conj) (le_refl _) (C.datum_laws hf hc)) ∧ TopWiring PF ∧
        (∀ (s t : SymPlGH.Evaluation.Odd.Record.Shape (C.datum f conj).letters) (a : PF.Attach s) (b : PF.Attach t),
          (projectiveRay ℂ '' Set.range
            (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite) ∧
        TwistClosure (RecordCodeLegs.ofSlots (C.datum f conj) (le_refl _) (C.datum_laws hf hc)) A act PF := by
  obtain ⟨w₀, hw₀, memState⟩ := C.exists_rootState (placementOfPorts (C.datum f conj) C.family codePl letterPl
    emptyWire) hact
  obtain ⟨u, -, -⟩ := slotPlace_onto (C.datum f conj) C.family C.sort (C.datum_slots f conj) 0
  exact ⟨Fin.pos u, _, C.frameParts_slots_twist hf hc (placementOfPorts (C.datum f conj) C.family codePl
    letterPl emptyWire) mul cross unitC comul counit adj hP
    (fun a => (congrArg (· ∈ _) (readerPts_coaction (C.letterReader a))).mpr (coaction a)) pts w₀ hw₀ memState
    hcoupon typedFT hA tw transfer⟩

/-- **The frame parts at placements of the codes and of the names, with the code legs on the slots** (Lemma 14.24 and
Sections 13 and 14): as `EvenDatumCore.parts_of_names_twist`, with the code legs of the datum on its
slots at the slot width. -/
theorem parts_of_names_twist_slots (codePl : ∀ s, PortPlacement Rp (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement Rp (Fin (dimOf names[i])))
    (emptyWire : (1 : Matrix Unit Unit ℂ) ∈ Rp.currentCodeMapBank (shores (.empty : PWord))
      (shores (.empty : PWord)) (currents (.empty : PWord)) (currents (.empty : PWord)) (emptyChart qP)
      (emptyChart qP))
    (mul : ∀ s : C.sorts, copyProduct (C.family.X s) ∈ Rp.currentCodeMapBank
      (Fin.append (shores (codePl s).word) (shores (codePl s).word)) (shores (codePl s).word)
      (Fin.append (currents (codePl s).word) (currents (codePl s).word)) (currents (codePl s).word)
      (orderedProductChart (codePl s).wordChart (codePl s).wordChart) (codePl s).wordChart)
    (cross : ∀ s t : C.sorts, C.family.cross s t ∈ Rp.currentCodeMapBank
      (Fin.append (shores (codePl s).word) (shores (codePl t).word))
      (Fin.append (shores (codePl t).word) (shores (codePl s).word))
      (Fin.append (currents (codePl s).word) (currents (codePl t).word))
      (Fin.append (currents (codePl t).word) (currents (codePl s).word))
      (orderedProductChart (codePl s).wordChart (codePl t).wordChart)
      (orderedProductChart (codePl t).wordChart (codePl s).wordChart))
    (unitC : ∀ s : C.sorts, unitColumn (C.family.X s) ∈ Rp.currentCodeMapBank (shores (.empty : PWord))
      (shores (codePl s).word) (currents (.empty : PWord)) (currents (codePl s).word) (emptyChart qP)
      (codePl s).wordChart)
    (comul : ∀ s : C.sorts, copyMatrix (C.family.X s) ∈ Rp.currentCodeMapBank (shores (codePl s).word)
      (Fin.append (shores (codePl s).word) (shores (codePl s).word)) (currents (codePl s).word)
      (Fin.append (currents (codePl s).word) (currents (codePl s).word))
      (codePl s).wordChart (orderedProductChart (codePl s).wordChart (codePl s).wordChart))
    (counit : ∀ s : C.sorts, (unitColumn (C.family.X s))ᴴ ∈ Rp.currentCodeMapBank (shores (codePl s).word)
      (shores (.empty : PWord)) (currents (codePl s).word) (currents (.empty : PWord)) (codePl s).wordChart
      (emptyChart qP))
    (adj : Rp.AdjointClosed)
    (hP : ∀ (a : Fin (2 * names.length)) (s : C.sorts), (C.letterCarrier a).pass s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (codePl s).word) (shores (C.letterPlacement pl a).word))
      (Fin.append (shores (C.letterPlacement pl a).word) (shores (codePl s).word))
      (Fin.append (currents (codePl s).word) (currents (C.letterPlacement pl a).word))
      (Fin.append (currents (C.letterPlacement pl a).word) (currents (codePl s).word))
      (orderedProductChart (codePl s).wordChart (C.letterPlacement pl a).wordChart)
      (orderedProductChart (C.letterPlacement pl a).wordChart (codePl s).wordChart))
    (name : ∀ (i : Fin names.length) (o : Bool),
      CoactionMem (codePl (C.letterSort i o)) (cond o (pl i).mate (pl i)) (C.reader i o).proj)
    (pts : ∀ s : C.sorts, C.family.X s)
    (hcoupon : CouponsZeroMem (C.datum f conj) C.family C.sort
      (placementOfPorts (C.datum f conj) C.family codePl (C.letterPlacement pl) emptyWire) C.resolution C.full
      (C.datumSlot f conj) (slotPlace_typed (C.datum f conj) C.family C.sort (C.datum_slots f conj))
      (slotPlace_injective (C.datum f conj) C.family C.sort (C.datum_slots f conj)))
    (hact : ActualsOfPlacement (C.datum f conj) C.family C.sort C.resolution
      (placementOfPorts (C.datum f conj) C.family codePl (C.letterPlacement pl) emptyWire) C.actuals)
    (typedFT : ∀ X Y : PWord, (actualRays Pr.field.complexEmbedding X Y).Finite)
    [Group H] {act : H → (C.datum f conj).Perms → (C.datum f conj).Perms} (hA : TwistLaws (C.datum f conj) A act)
    (tw : C.FrameTwist A)
    (transfer : ∀ (t : H) (s : C.sorts), codeTransfer (tw.πs t) (tw.πx t) s ∈ Rp.currentCodeMapBank
      (shores (codePl s).word) (shores (codePl (tw.πs t s)).word) (currents (codePl s).word)
      (currents (codePl (tw.πs t s)).word) (codePl s).wordChart (codePl (tw.πs t s)).wordChart) :
    0 < (C.datum f conj).slotWidth ∧ ∃ PF : PhysicalFrame (C.datum f conj) (C.datum f conj).slotWidth,
      PhysicalClosure PF (C.datum_laws hf hc)
          (RecordCodeLegs.ofSlots (C.datum f conj) (le_refl _) (C.datum_laws hf hc)) ∧ TopWiring PF ∧
        (∀ (s t : SymPlGH.Evaluation.Odd.Record.Shape (C.datum f conj).letters) (a : PF.Attach s) (b : PF.Attach t),
          (projectiveRay ℂ '' Set.range
            (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite) ∧
        TwistClosure (RecordCodeLegs.ofSlots (C.datum f conj) (le_refl _) (C.datum_laws hf hc)) A act PF :=
  C.parts_of_ports_twist_slots hf hc codePl (C.letterPlacement pl) emptyWire mul cross unitC comul counit adj hP
    (fun a => C.memCoaction_of_names codePl pl name a) pts hcoupon hact typedFT hA tw transfer

end EvenDatumCore

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) {E : ExactFieldPresentation} (lift : D.presentation.field.K →+* E.K)
  (keep : ∀ z, E.complexEmbedding (lift z) = D.presentation.field.complexEmbedding z)

set_option quotPrecheck false in
local notation "RTD" => routeTD X R
set_option quotPrecheck false in
local notation "RDat" => (routeTD X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
set_option quotPrecheck false in
local notation "RPal" => localExt D.residuePalette period lift
set_option quotPrecheck false in
local notation "RCP" => routeCodePl X R lift keep
set_option quotPrecheck false in
local notation "RWord" => SymPlGH.Decision.Spaces.Word (SymPlGH.Evaluation.Odd.Typed.Letter RPal)
set_option quotPrecheck false in
local notation "RNames" => typedNames (ClassVariant D DL DR C) (routeKeyData X R).names

/-- **The frame parts of the route with the code legs on the slots** (Lemmas 14.24 and 14.35 and Section 13): as
`routeTD_parts_of_names_twist`, with the code legs of the datum of the typed names of the route on
its slots at the slot width. -/
theorem routeTD_parts_of_names_twist_slots
    (pl : ∀ i : Fin (RNames).length, PortPlacement RPal (Fin (typedDimOf (routeTable X R).alphabet.dim (RNames)[i])))
    (emptyWire : (1 : Matrix Unit Unit ℂ) ∈ (RPal).currentCodeMapBank (shores (.empty : RWord))
      (shores (.empty : RWord)) (currents (.empty : RWord)) (currents (.empty : RWord)) (emptyChart q)
      (emptyChart q))
    (mul : ∀ s : (RTD).sorts, copyProduct ((RTD).family.X s) ∈ (RPal).currentCodeMapBank
      (Fin.append (shores (RCP s).word) (shores (RCP s).word)) (shores (RCP s).word)
      (Fin.append (currents (RCP s).word) (currents (RCP s).word)) (currents (RCP s).word)
      (orderedProductChart (RCP s).wordChart (RCP s).wordChart) (RCP s).wordChart)
    (cross : ∀ s t : (RTD).sorts, (RTD).family.cross s t ∈ (RPal).currentCodeMapBank
      (Fin.append (shores (RCP s).word) (shores (RCP t).word))
      (Fin.append (shores (RCP t).word) (shores (RCP s).word))
      (Fin.append (currents (RCP s).word) (currents (RCP t).word))
      (Fin.append (currents (RCP t).word) (currents (RCP s).word))
      (orderedProductChart (RCP s).wordChart (RCP t).wordChart)
      (orderedProductChart (RCP t).wordChart (RCP s).wordChart))
    (unitC : ∀ s : (RTD).sorts, unitColumn ((RTD).family.X s) ∈ (RPal).currentCodeMapBank (shores (.empty : RWord))
      (shores (RCP s).word) (currents (.empty : RWord)) (currents (RCP s).word) (emptyChart q) (RCP s).wordChart)
    (comul : ∀ s : (RTD).sorts, copyMatrix ((RTD).family.X s) ∈ (RPal).currentCodeMapBank (shores (RCP s).word)
      (Fin.append (shores (RCP s).word) (shores (RCP s).word)) (currents (RCP s).word)
      (Fin.append (currents (RCP s).word) (currents (RCP s).word))
      (RCP s).wordChart (orderedProductChart (RCP s).wordChart (RCP s).wordChart))
    (counit : ∀ s : (RTD).sorts, (unitColumn ((RTD).family.X s))ᴴ ∈ (RPal).currentCodeMapBank (shores (RCP s).word)
      (shores (.empty : RWord)) (currents (RCP s).word) (currents (.empty : RWord)) (RCP s).wordChart (emptyChart q))
    (adj : (RPal).AdjointClosed)
    (hP : ∀ (a : Fin (2 * (RNames).length)) (s : (RTD).sorts), ((RTD).letterCarrier a).pass s ∈
      (RPal).currentCodeMapBank
      (Fin.append (shores (RCP s).word) (shores ((RTD).letterPlacement pl a).word))
      (Fin.append (shores ((RTD).letterPlacement pl a).word) (shores (RCP s).word))
      (Fin.append (currents (RCP s).word) (currents ((RTD).letterPlacement pl a).word))
      (Fin.append (currents ((RTD).letterPlacement pl a).word) (currents (RCP s).word))
      (orderedProductChart (RCP s).wordChart ((RTD).letterPlacement pl a).wordChart)
      (orderedProductChart ((RTD).letterPlacement pl a).wordChart (RCP s).wordChart))
    (name : ∀ (i : Fin (RNames).length) (o : Bool),
      CoactionMem (RCP ((RTD).letterSort i o)) (cond o (pl i).mate (pl i)) ((RTD).reader i o).proj)
    (pts : ∀ s : (RTD).sorts, (RTD).family.X s)
    (hcoupon : CouponsZeroMem (RDat) (RTD).family (RTD).sort
      (placementOfPorts (RDat) (RTD).family (RCP) ((RTD).letterPlacement pl) emptyWire) (RTD).resolution
      (RTD).full ((RTD).datumSlot (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
      (slotPlace_typed (RDat) (RTD).family (RTD).sort
        ((RTD).datum_slots (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)))
      (slotPlace_injective (RDat) (RTD).family (RTD).sort
        ((RTD).datum_slots (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))))
    (hact : ActualsOfPlacement (RDat) (RTD).family (RTD).sort (RTD).resolution
      (placementOfPorts (RDat) (RTD).family (RCP) ((RTD).letterPlacement pl) emptyWire) (RTD).actuals)
    (typedFT : ∀ X' Y' : RWord,
      (actualRays (D.presentation.coefficientExtend lift).field.complexEmbedding X' Y').Finite) :
    0 < (RDat).slotWidth ∧ ∃ PF : PhysicalFrame (RDat) (RDat).slotWidth,
      PhysicalClosure PF (routeTD_laws X R) (RecordCodeLegs.ofSlots (RDat) (le_refl _) (routeTD_laws X R)) ∧
        TopWiring PF ∧
        (∀ (s t : SymPlGH.Evaluation.Odd.Record.Shape (RDat).letters) (a : PF.Attach s) (b : PF.Attach t),
          (projectiveRay ℂ '' Set.range
            (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite) ∧
        TwistClosure (RecordCodeLegs.ofSlots (RDat) (le_refl _) (routeTD_laws X R)) (routeTwist X R)
          (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
          PF :=
  (RTD).parts_of_names_twist_slots (routeTD_rangeSection X R) (routeLetters X).conj_emb (RCP) pl emptyWire mul cross
    unitC comul counit adj hP name pts hcoupon hact typedFT (routeTwist_laws X R) (routeFrameTwist X R)
    (fun t s => codeTransfer_relabel_mem (F₀ := routeCodes X)
      (fun c => ExchangeFamily.localPlacement (entranceExchangeFamily D DL DR C X.ex X.opposite X.fixes X.probes)
        period lift keep c) t s)

end Route

end SymPlGH.Record.Direct
