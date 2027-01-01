module

public import SymPlGH.Even.Direct.Even.EvenFrameSlots
public import SymPlGH.Even.Direct.Even.EvenMemberPlacement
public import SymPlGH.Even.Direct.Even.EvenRouteCoaction
public import SymPlGH.Evaluation.Odd.Record.Member.MemberMovedCups
public import SymPlGH.Evaluation.Odd.Record.MergedTwistClosure

/-!
# The labelled twisted resolutions in the physical frame of the even datum

Theorem 13.16 and Lemmas 13.19, 13.25, 13.27, 13.28 and 14.35, read in the labelled frame of
Lemmas 13.27 and 14.24.

A twist of the frame of an even datum (`EvenDatumCore.FrameTwist`) moves the slots of the frame and the sorts of the
codes, with bijections of the points of the codes, and the twists of the datum read in `ℂ` move the compressed slot
images accordingly (Lemma 14.24: the copies move with their slots). When the code of every sort and the code of its
image are one physical code at the placement (the transfers of the codes are members), the physical frame of the even
datum realizes the labelled twisted resolutions besides its closure, its top wiring and its finitely many rays, for the
same frame and the same code legs:

* `EvenDatumCore.frameParts_slots_twist`: at a placement of the member frame, the four parts, with the frame and the
  code legs named as in `EvenDatumCore.frameParts_slots`;
* `EvenDatumCore.parts_of_ports_twist`, `EvenDatumCore.parts_of_names_twist`: the four parts at placements of the codes
  and of the letters, and at placements of the codes and of the names, as `EvenDatumCore.parts_of_ports` and
  `EvenDatumCore.parts_of_names`.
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

/-- **A twist of the frame of an even datum** (Lemma 14.24: the copies move with their slots): moves of the slots
of the frame and of the sorts of the codes, with bijections of the points of the codes, under which the twists of the
datum read in `ℂ` move the compressed slot images, `A_t γ_i(c) = γ_(σ_t i)(π_t c)`. -/
structure FrameTwist {H : Type} (A : H → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K) where
  /-- The move of the slots. -/
  σ : H → Fin (C.frameSize + 2) → Fin (C.frameSize + 2)
  /-- The move of the sorts. -/
  πs : H → C.sorts ≃ C.sorts
  /-- The bijections of the points of the codes. -/
  πx : ∀ t s, C.family.X s ≃ C.family.X (πs t s)
  /-- A moved slot has the moved sort. -/
  sort_move : ∀ t i, C.sort (σ t i) = πs t (C.sort i)
  /-- The twist moves the compressed slot images. -/
  move : ∀ t c i, (A t).map L.complexEmbedding *
      (show Matrix (C.datum f conj).Reg Unit ℂ from C.family.compSlotImage C.sort C.resolution c i) =
    (show Matrix (C.datum f conj).Reg Unit ℂ from
      C.family.compSlotImage C.sort C.resolution (ptMove (πs t) (πx t) c) (σ t i))

variable {C} {H : Type} {A : H → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}

/-- The twist of the merged frame of the slot resolution of the datum. -/
def FrameTwist.toMerged (tw : C.FrameTwist A) :
    MergedTwist (C.datum f conj) (C.resolution.toMergedFrame C.full) A where
  π t := ptMove (tw.πs t) (tw.πx t)
  σ := tw.σ
  move := tw.move

variable (C) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))

local notation "PWord" => SymPlGH.Decision.Spaces.Word (SymPlGH.Evaluation.Odd.Typed.Letter Rp)

/-- **The physical frame of the even datum realizes the labelled twisted resolutions** Theorem 13.16
and Lemmas 13.19, 13.25, 13.27 and 13.28: at a placement of its member frame at which the transfers
of the codes of a twist of the frame
are members, the even datum has a physical frame with code legs, its physical closure, its top wiring, finitely many
rays of diagrams at every boundary and the physical realization of the labelled twisted resolutions, all for the same
frame and the same code legs. -/
theorem frameParts_slots_twist (S : SlotPlacementData (C.datum f conj) C.family (Rp := Rp))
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
    (unitC : ∀ s : C.sorts, unitColumn (C.family.X s) ∈ Rp.currentCodeMapBank (shores (.empty : PWord))
      (shores (S.codeWord s)) (currents (.empty : PWord)) (currents (S.codeWord s)) (emptyChart qP)
      (S.codeChart s))
    (comul : ∀ s : C.sorts, copyMatrix (C.family.X s) ∈ Rp.currentCodeMapBank (shores (S.codeWord s))
      (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (currents (S.codeWord s))
      (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s)))
      (S.codeChart s) (orderedProductChart (S.codeChart s) (S.codeChart s)))
    (counit : ∀ s : C.sorts, (unitColumn (C.family.X s))ᴴ ∈ Rp.currentCodeMapBank (shores (S.codeWord s))
      (shores (.empty : PWord)) (currents (S.codeWord s)) (currents (.empty : PWord))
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
    (typedFT : ∀ X Y : PWord, (actualRays Pr.field.complexEmbedding X Y).Finite)
    [Group H] {act : H → (C.datum f conj).Perms → (C.datum f conj).Perms} (hA : TwistLaws (C.datum f conj) A act)
    (tw : C.FrameTwist A)
    (transfer : ∀ (t : H) (s : C.sorts), codeTransfer (tw.πs t) (tw.πx t) s ∈ Rp.currentCodeMapBank
      (shores (S.codeWord s)) (shores (S.codeWord (tw.πs t s))) (currents (S.codeWord s))
      (currents (S.codeWord (tw.πs t s))) (S.codeChart s) (S.codeChart (tw.πs t s))) :
    PhysicalClosure (resMemberFrame (C.datum f conj) C.family C.resolution C.full (C.datumSlot f conj)
        (slotPlace_typed (C.datum f conj) C.family C.sort (C.datum_slots f conj))
        (slotPlace_injective (C.datum f conj) C.family C.sort (C.datum_slots f conj))
        (zeroMem (C.datum f conj) C.family C.sort S)).toPhysical (C.datum_laws hf hc)
      (RecordCodeLegs.ofSlots (C.datum f conj) (le_refl _) (C.datum_laws hf hc)) ∧
    TopWiring (resMemberFrame (C.datum f conj) C.family C.resolution C.full (C.datumSlot f conj)
        (slotPlace_typed (C.datum f conj) C.family C.sort (C.datum_slots f conj))
        (slotPlace_injective (C.datum f conj) C.family C.sort (C.datum_slots f conj))
        (zeroMem (C.datum f conj) C.family C.sort S)).toPhysical ∧
    (∀ (s t : SymPlGH.Evaluation.Odd.Record.Shape (C.datum f conj).letters)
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
            (zeroMem (C.datum f conj) C.family C.sort S)).toPhysical.physWord t b) → _)).Finite) ∧
    TwistClosure (RecordCodeLegs.ofSlots (C.datum f conj) (le_refl _) (C.datum_laws hf hc)) A act
      (resMemberFrame (C.datum f conj) C.family C.resolution C.full (C.datumSlot f conj)
        (slotPlace_typed (C.datum f conj) C.family C.sort (C.datum_slots f conj))
        (slotPlace_injective (C.datum f conj) C.family C.sort (C.datum_slots f conj))
        (zeroMem (C.datum f conj) C.family C.sort S)).toPhysical := by
  obtain ⟨h1, h2, h3⟩ := C.frameParts_slots hf hc S mul cross unitC comul counit adj hP hδ pts w₀ hw₀ memState
    hcoupon typedFT
  refine ⟨h1, h2, h3, ?_⟩
  refine resMemberFrame_twistClosure (C.datum f conj) C.family C.resolution C.full (C.datumSlot f conj)
    (slotPlace_typed (C.datum f conj) C.family C.sort (C.datum_slots f conj))
    (slotPlace_injective (C.datum f conj) C.family C.sort (C.datum_slots f conj))
    (zeroMem (C.datum f conj) C.family C.sort S) A (C.datum_laws hf hc) (C.slotTies hf).mul (C.slotActionTie hf)
    (slotPlace_onto (C.datum f conj) C.family C.sort (C.datum_slots f conj)) hA tw.toMerged
    ⟨fun t {p₁ p₂} τ₁ τ₂ => Or.inr ?_, fun t {p₁ p₂} τ₁ τ₂ => Or.inr ?_⟩
  · have h := S.placement_movedCups C.sort mul cross unitC comul (tw.πs t⁻¹) (tw.πx t⁻¹) (transfer t⁻¹)
      (C.datumSlot f conj) C.datumSlot_lineSort (fun j => tw.σ t⁻¹ (lineSlot (C.datum f conj) (C.datumSlot f conj) j))
      (fun j => tw.sort_move t⁻¹ _) τ₁ τ₂
    rw [slotMovedCupPB_eq (C.datum f conj) C.family _ _ C.resolution C.full τ₁ τ₂] at h
    exact h
  · have h := S.placement_movedRevCups C.sort mul cross unitC comul (tw.πs t) (tw.πx t) (transfer t) adj
      (C.datumSlot f conj) C.datumSlot_lineSort (fun j => tw.σ t (lineSlot (C.datum f conj) (C.datumSlot f conj) j))
      (fun j => tw.sort_move t _) τ₁ τ₂
    rw [slotMovedRevCupPB_eq (C.datum f conj) C.family _ _ C.resolution C.full τ₁ τ₂] at h
    exact h

end EvenDatumCore

end SymPlGH.Record.Direct
