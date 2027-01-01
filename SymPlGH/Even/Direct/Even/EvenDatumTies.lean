module

public import SymPlGH.Evaluation.Odd.Record.ChargedSlotTies
public import SymPlGH.Even.Direct.Even.EvenRouteDatum

/-!
# The ties of the member frame at the even record datum of the route

Theorem 13.16 and Lemmas 13.19, 13.25, 13.27, 14.24 and 14.32, with Lemmas 12.1 and 13.28 for the closed family of the
record.

The even record datum of the route is the complex datum on the old letters rooted at its root (`rootedAt`): its
product is the compressed frame product, its unit the compressed frame unit, its passage through a letter the
compressed passage through the carrier of the letter, its reader at the slot `i` the opened action reader of the
natural action of the letter, and its slot action the slot action of the slot resolution. So every tie of the
resolution member frame holds (`EvenDatumCore.slotTies`), the slots of the frame carrying the leg values by
`slotPlace` (`EvenDatumCore.datumSlot`), and so does the tie of the slot actions (`EvenDatumCore.slotActionTie`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open Matrix SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Even.Record
  SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- The slots of the datum are those of the frame. -/
theorem datum_slots (s : C.sorts) : (C.datum f conj).slots s = C.family.slotCount C.sort s := rfl

/-- **The slot of the frame carrying a leg value of the datum.** -/
def datumSlot : Fin (C.datum f conj).slotWidth → Fin (C.frameSize + 2) :=
  slotPlace (C.datum f conj) C.family C.sort (C.datum_slots f conj)

variable {f conj}

/-- **The ties of the resolution member frame at the even datum** Theorem 13.16 and Lemma 13.19: the product, the unit
and the passages are the compressed ones, the root is the root of the datum, and the reader of a letter at a slot is
the opened action reader of its natural action. -/
theorem slotTies (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) :
    SlotTies (C.datum f conj) C.family C.resolution C.full (C.datumSlot f conj) C.letterCarrier
      (fun a => readerPts (C.letterReader a)) C.root where
  unit r := ComplexRecordData.emb_unit C.complexData L f hf r
  mul r r₁ r₂ := ComplexRecordData.emb_mul C.complexData L f hf r (r₁, r₂)
  passage a y'' r r' y := by
    refine (ComplexRecordData.emb_passage C.complexData L f hf a (y'', r) (r', y)).trans ?_
    exact congrFun (congrFun (ofOld_passage (2 * names.length) C.dim C.letterCarrier dualAt C.sort
      C.resolution.ι a) (y'', r)) (r', y)
  root i := ComplexRecordData.emb_root C.complexData L f hf i
  reader a i k' y' k y := by
    have hj : C.datumSlot f conj ((C.datum f conj).globalSlot ⟨(C.datum f conj).letterSort a, i⟩) =
        C.family.slotAt C.sort ((C.datum f conj).letterSort a) i :=
      slotPlace_globalSlot _ _ _ _ _ _
    show L.complexEmbedding _ = ∑ c, (C.resolution.slotReaders C.full).z c
      (C.datumSlot f conj ((C.datum f conj).globalSlot ⟨(C.datum f conj).letterSort a, i⟩)) k' k *
        readerPts (C.letterReader a) c y'.1 y.1
    rw [hj]
    refine (ComplexRecordData.emb_reader C.complexData L f hf a i (k', y'.1) (k, y.1)).trans ?_
    change actionReader (C.family.compMulOf C.sort C.resolution.ι) (slotIdem C.resolution (C.inputs.letterSort a) i)
      (C.letterReader a).proj (k', y'.1) (k, y.1) = _
    rw [actionReader_apply]
    refine Eq.trans ?_ (ChargedInputData.sum_mul_ite_readers (fun c => (C.resolution.slotReaders C.full).z c
      (C.family.slotAt C.sort ((C.datum f conj).letterSort a) i) k' k)
      (fun x => (⟨C.inputs.letterSort a, x⟩ : C.family.Pt))
      (fun x => (C.letterReader a).proj x) y'.1 y.1).symm
    refine Finset.sum_congr rfl fun x _ => ?_
    change _ = (C.family.compMulOf C.sort C.resolution.ι * insertRightUnit (C.family.compSlotImage C.sort C.resolution
      ⟨C.inputs.letterSort a, x⟩ (C.family.slotAt C.sort (C.inputs.letterSort a) i))) k' k * _
    congr 1
    exact (mul_insertRightUnit_apply (C.family.compMulOf C.sort C.resolution.ι) _ k' k).symm

/-- **The slot action of the even datum is the compressed slot action of the frame** (Lemma 13.27). -/
theorem slotActionTie (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) :
    SlotActionTie (C.datum f conj) C.family C.resolution (C.datumSlot f conj) := by
  intro g
  refine ⟨g, fun v => ?_, fun r r' => ComplexRecordData.emb_slotAction C.complexData L f hf g r r'⟩
  obtain ⟨x, rfl⟩ : ∃ x, v = (C.datum f conj).globalSlot x :=
    ⟨(C.datum f conj).slotAt v, (RecordDatum.globalSlot_slotAt' _ v).symm⟩
  obtain ⟨s, i⟩ := x
  have h1 : C.datumSlot f conj ((C.datum f conj).globalSlot ⟨s, i⟩) = C.family.slotAt C.sort s i :=
    slotPlace_globalSlot _ _ _ _ _ _
  have h2 : C.datumSlot f conj ((C.datum f conj).globalSlot ⟨s, g s i⟩) = C.family.slotAt C.sort s (g s i) :=
    slotPlace_globalSlot _ _ _ _ _ _
  rw [RecordDatum.slotBlock_globalSlot, h1]
  change slotPerm C.sort g (C.family.slotAt C.sort s i) = C.datumSlot f conj ((C.datum f conj).globalSlot ⟨s, g s i⟩)
  rw [h2]
  exact slotPerm_symm_mk C.sort g s i

end EvenDatumCore

end SymPlGH.Record.Direct
