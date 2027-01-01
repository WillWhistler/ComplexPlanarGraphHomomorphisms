module

public import SymPlGH.Even.Direct.Even.EvenFrameParts
public import SymPlGH.Even.Direct.MemberSlotParts

/-!
# The physical frame of the even datum on the slot legs

Theorem 13.16 and Lemmas 13.19, 13.25, 13.27, 13.28 and 14.35. As `EvenDatumCore.frameParts`, with
the code legs and the physical frame named: the slot legs of the datum (`RecordCodeLegs.ofSlots`, leg values the
global slot numbers) and the physical frame of its member frame (`EvenDatumCore.frameParts_slots`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open Matrix SymPlGH SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Even.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open PhysicalFrame

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
  (S : SlotPlacementData (C.datum f conj) C.family (Rp := Rp))

/-- **The physical frame of the even datum on the slot legs** Theorem 13.16 and
Lemmas 13.19, 13.25, 13.27, 13.28 and 14.35: at a placement of its member frame, the even datum has
a physical frame with code legs, its physical closure,
its top wiring and finitely many rays of diagrams at every boundary. -/
theorem frameParts_slots
    (mul : ∀ s : C.sorts, copyProduct (C.family.X s) ∈ Rp.currentCodeMapBank
      (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (shores (S.codeWord s))
      (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s))) (currents (S.codeWord s))
      (orderedProductChart (S.codeChart s) (S.codeChart s)) (S.codeChart s))
    (cross : ∀ s t : C.sorts, C.family.cross s t ∈ Rp.currentCodeMapBank
      (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
      (Fin.append (shores (S.codeWord t)) (shores (S.codeWord s)))
      (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
      (Fin.append (currents (S.codeWord t)) (currents (S.codeWord s)))
      (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart t) (S.codeChart s)))
    (unitC : ∀ s : C.sorts, unitColumn (C.family.X s) ∈ Rp.currentCodeMapBank (shores (.empty :
      SymPlGH.Decision.Spaces.Word (SymPlGH.Evaluation.Odd.Typed.Letter Rp)))
      (shores (S.codeWord s)) (currents (.empty : SymPlGH.Decision.Spaces.Word (SymPlGH.Evaluation.Odd.Typed.Letter
        Rp))) (currents (S.codeWord s)) (emptyChart qP)
      (S.codeChart s))
    (comul : ∀ s : C.sorts, copyMatrix (C.family.X s) ∈ Rp.currentCodeMapBank (shores (S.codeWord s))
      (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (currents (S.codeWord s))
      (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s)))
      (S.codeChart s) (orderedProductChart (S.codeChart s) (S.codeChart s)))
    (counit : ∀ s : C.sorts, (unitColumn (C.family.X s))ᴴ ∈ Rp.currentCodeMapBank (shores (S.codeWord s))
      (shores (.empty : SymPlGH.Decision.Spaces.Word (SymPlGH.Evaluation.Odd.Typed.Letter Rp))) (currents (S.codeWord
        s)) (currents (.empty : SymPlGH.Decision.Spaces.Word (SymPlGH.Evaluation.Odd.Typed.Letter Rp)))
      (S.codeChart s) (emptyChart qP))
    (adj : Rp.AdjointClosed)
    (hP : ∀ (a : Fin (C.datum f conj).letters) (s : C.sorts), (C.letterCarrier a).pass s ∈ Rp.currentCodeMapBank
      (Fin.append (shores (S.codeWord s)) (shores (S.letterWord a)))
      (Fin.append (shores (S.letterWord a)) (shores (S.codeWord s)))
      (Fin.append (currents (S.codeWord s)) (currents (S.letterWord a)))
      (Fin.append (currents (S.letterWord a)) (currents (S.codeWord s)))
      (orderedProductChart (S.codeChart s) (S.letterChart a)) (orderedProductChart (S.letterChart a) (S.codeChart s)))
    (hδ : ∀ a, (fun (cy : C.family.X (C.inputs.letterSort a) × Fin ((C.datum f conj).letterDim a)) y =>
        readerPts (C.letterReader a) ⟨C.inputs.letterSort a, cy.1⟩ cy.2 y) ∈
      Rp.currentCodeMapBank (shores (S.letterWord a))
        (Fin.append (shores (S.codeWord (C.inputs.letterSort a))) (shores (S.letterWord a)))
        (currents (S.letterWord a))
        (Fin.append (currents (S.codeWord (C.inputs.letterSort a))) (currents (S.letterWord a)))
        (S.letterChart a) (orderedProductChart (S.codeChart (C.inputs.letterSort a)) (S.letterChart a)))
    (pts : ∀ s : C.sorts, C.family.X s) (w₀ : C.family.Tup C.sort → ℂ) (hw₀ : C.resolution.ιᴴ *ᵥ w₀ = C.root)
    (memState : RootStateMem (C.datum f conj) C.family C.sort S w₀)
    (hcoupon : CouponsZeroMem (C.datum f conj) C.family C.sort S C.resolution C.full (C.datumSlot f conj)
      (slotPlace_typed (C.datum f conj) C.family C.sort (C.datum_slots f conj))
      (slotPlace_injective (C.datum f conj) C.family C.sort (C.datum_slots f conj)))
    (typedFT : ∀ X Y : SymPlGH.Decision.Spaces.Word (SymPlGH.Evaluation.Odd.Typed.Letter Rp), (actualRays
      Pr.field.complexEmbedding X Y).Finite) :
    PhysicalClosure (resMemberFrame (C.datum f conj) C.family C.resolution C.full (C.datumSlot f conj)
        (slotPlace_typed (C.datum f conj) C.family C.sort (C.datum_slots f conj))
        (slotPlace_injective (C.datum f conj) C.family C.sort (C.datum_slots f conj))
        (zeroMem (C.datum f conj) C.family C.sort S)).toPhysical (C.datum_laws hf hc)
      (RecordCodeLegs.ofSlots (C.datum f conj) (le_refl _) (C.datum_laws hf hc)) ∧
    TopWiring (resMemberFrame (C.datum f conj) C.family C.resolution C.full (C.datumSlot f conj)
        (slotPlace_typed (C.datum f conj) C.family C.sort (C.datum_slots f conj))
        (slotPlace_injective (C.datum f conj) C.family C.sort (C.datum_slots f conj))
        (zeroMem (C.datum f conj) C.family C.sort S)).toPhysical ∧
    ∀ (s t : SymPlGH.Evaluation.Odd.Record.Shape (C.datum f conj).letters)
      (a : (resMemberFrame (C.datum f conj) C.family C.resolution C.full (C.datumSlot f conj)
        (slotPlace_typed (C.datum f conj) C.family C.sort (C.datum_slots f conj))
        (slotPlace_injective (C.datum f conj) C.family C.sort (C.datum_slots f conj))
        (zeroMem (C.datum f conj) C.family C.sort S)).toPhysical.Attach s)
      (b : (resMemberFrame (C.datum f conj) C.family C.resolution C.full (C.datumSlot f conj)
        (slotPlace_typed (C.datum f conj) C.family C.sort (C.datum_slots f conj))
        (slotPlace_injective (C.datum f conj) C.family C.sort (C.datum_slots f conj))
        (zeroMem (C.datum f conj) C.family C.sort S)).toPhysical.Attach t),
      (projectiveRay ℂ '' Set.range
        ((resMemberFrame (C.datum f conj) C.family C.resolution C.full (C.datumSlot f conj)
          (slotPlace_typed (C.datum f conj) C.family C.sort (C.datum_slots f conj))
          (slotPlace_injective (C.datum f conj) C.family C.sort (C.datum_slots f conj))
          (zeroMem (C.datum f conj) C.family C.sort S)).toPhysical.B.read' :
          Diagram _ ((resMemberFrame (C.datum f conj) C.family C.resolution C.full (C.datumSlot f conj)
            (slotPlace_typed (C.datum f conj) C.family C.sort (C.datum_slots f conj))
            (slotPlace_injective (C.datum f conj) C.family C.sort (C.datum_slots f conj))
            (zeroMem (C.datum f conj) C.family C.sort S)).toPhysical.physWord s a)
            ((resMemberFrame (C.datum f conj) C.family C.resolution C.full (C.datumSlot f conj)
            (slotPlace_typed (C.datum f conj) C.family C.sort (C.datum_slots f conj))
            (slotPlace_injective (C.datum f conj) C.family C.sort (C.datum_slots f conj))
            (zeroMem (C.datum f conj) C.family C.sort S)).toPhysical.physWord t b) → _)).Finite := by
  have ties : SlotTies (C.datum f conj) C.family C.resolution C.full (C.datumSlot f conj) C.letterCarrier
      (fun a => readerPts (C.letterReader a)) (C.resolution.ιᴴ *ᵥ w₀) := hw₀ ▸ C.slotTies hf
  exact slotParts_of_placement (C.datum f conj) (C.datum_laws hf hc) C.family C.sort S C.resolution C.full
    (C.datumSlot f conj) (slotPlace_typed (C.datum f conj) C.family C.sort (C.datum_slots f conj))
    (slotPlace_injective (C.datum f conj) C.family C.sort (C.datum_slots f conj)) mul cross unitC comul adj
    C.letterCarrier hP (fun a => readerPts (C.letterReader a)) (fun a t => by
      rcases t with ⟨_ | n, ht⟩
      · exact hδ a
      · exact absurd (show n + 1 < 1 from ht) (by omega))
    C.datumSlot_lineSort pts w₀ ties
    (C.slotActionTie hf) (slotPlace_onto (C.datum f conj) C.family C.sort (C.datum_slots f conj)) memState counit
    hcoupon typedFT

end EvenDatumCore

end SymPlGH.Record.Direct
