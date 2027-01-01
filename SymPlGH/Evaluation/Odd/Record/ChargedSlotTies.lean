module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotClosure
public import SymPlGH.Evaluation.Odd.Record.ChargedFrameTies
public import SymPlGH.Even.Record.OpenedActionReader

/-!
# The slots of the frame carrying the leg values, and the ties at the charged record inputs

Lemma 13.19 (opened points), Lemma 15.19.

When the slots of the record datum are those of a slot resolution (`D.slots s = F.slotCount sort s`), the slot of
the frame carrying the global slot number of `(s, i)` is the slot `i` of the sort `s` (`slotPlace`): a bijection of
the leg values with the slots of the frame, typed and onto (`slotPlace_typed`, `slotPlace_injective`,
`slotPlace_onto`).

At the charged inputs every tie of `SlotTies` holds by construction (`ChargedInputData.slotTies`), and so does the
tie of the slot actions (`ChargedInputData.slotActionTie`, `g' = g`): the unit, the
product and the passages are the compressed ones, the root is `h`, and the reader of a letter at the slot `i` is the
opened action reader `Σ_x R_{γ_i(x)} ⊗ ρ_x` of Section 15, which is `Σ_c z_{c, slotPlace(s, i)} ⊗ ρ'_c` with `ρ'_c`
the action of the point `c` when `c` is a point of the sort of the letter and zero otherwise (`readerPts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Even.Record SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

section Place

variable {L : ExactFieldPresentation} (D : RecordDatum L) (F : CodeFamily D.sorts) {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) (hs : ∀ s, D.slots s = F.slotCount sort s)

/-- **The slot of the frame carrying a leg value**: the global slot `(s, i)` sits at the slot `i` of the sort
`s`. -/
def slotPlace (v : Fin D.slotWidth) : Fin (n + 2) :=
  (slotSigma sort).symm ⟨(D.slotAt v).1, Fin.cast (hs _) (D.slotAt v).2⟩

/-- The slot at the global number of a slot is the slot. -/
alias slotAt_globalSlot_any := SymPlGH.Evaluation.Odd.Record.RecordDatum.slotAt_globalSlot'

/-- The place of the global slot of `(s, i)` is the slot `i` of sort `s` in the sorted numbering. -/
theorem slotPlace_globalSlot (s : D.sorts) (i : Fin (D.slots s)) :
    slotPlace D F sort hs (D.globalSlot ⟨s, i⟩) = (slotSigma sort).symm ⟨s, Fin.cast (hs s) i⟩ := by
  change (fun x : Σ s, Fin (D.slots s) => (slotSigma sort).symm ⟨x.1, Fin.cast (hs x.1) x.2⟩)
    (D.slotAt (D.globalSlot ⟨s, i⟩)) = _
  rw [slotAt_globalSlot_any]

/-- The place of a leg of a slot has the sort of the slot. -/
theorem slotPlace_typed : ∀ s v, v ∈ slotLegs D s → sort (slotPlace D F sort hs v) = s := by
  intro s v hv
  obtain ⟨i, rfl⟩ := (D.mem_slotLegSet (le_refl _)).mp hv
  have e : Fin.castLE (le_refl D.slotWidth) (D.globalSlot ⟨s, i⟩) = D.globalSlot ⟨s, i⟩ := Fin.ext rfl
  rw [e, slotPlace_globalSlot]
  exact slotSigma_symm_sort sort _

/-- The slot placement is injective. -/
theorem slotPlace_injective : Function.Injective (slotPlace D F sort hs) := by
  intro v v' h
  have hf : ∀ x y : Σ s, Fin (D.slots s),
      (slotSigma sort).symm ⟨x.1, Fin.cast (hs x.1) x.2⟩ = (slotSigma sort).symm ⟨y.1, Fin.cast (hs y.1) y.2⟩ →
        x = y := by
    rintro ⟨s, i⟩ ⟨s', i'⟩ e
    have e' := (slotSigma sort).symm.injective e
    rw [Sigma.mk.inj_iff] at e'
    obtain ⟨rfl, e2⟩ := e'
    rw [heq_eq_eq, Fin.cast_inj] at e2
    exact Sigma.ext rfl (heq_of_eq e2)
  exact (Fintype.equivFin _).symm.injective (hf _ _ h)

/-- Every place is the place of a leg of its sort. -/
theorem slotPlace_onto : ∀ j, ∃ u, u ∈ slotLegs D (sort j) ∧ slotPlace D F sort hs u = j := by
  intro j
  refine ⟨D.globalSlot ⟨(slotSigma sort j).1, Fin.cast (hs _).symm (slotSigma sort j).2⟩,
    (D.mem_slotLegSet (le_refl _)).mpr ⟨_, Fin.ext rfl⟩, ?_⟩
  rw [slotPlace_globalSlot]
  have : (⟨(slotSigma sort j).1, Fin.cast (hs _) (Fin.cast (hs _).symm (slotSigma sort j).2)⟩ :
      Σ s, Fin (F.slotCount sort s)) = slotSigma sort j :=
    Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
  rw [this, Equiv.symm_apply_apply]

end Place

/-- **The point readers of a letter on all points**: the action of a point of the sort of the letter, zero at the
points of the other sorts. -/
def readerPts {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]
    {P : F.Carrier Y} {s : σ} (ρ : F.Reader P s) (c : F.Pt) : Matrix Y Y ℂ :=
  ∑ x : F.X s, if c = ⟨s, x⟩ then ρ.proj x else 0

variable {qP : ℕ} {Pr : SymPlGH.TwoSorted.Presentation qP qP} {Rp : SymPlGH.TwoSorted.ResiduePalette Pr}

namespace ChargedInputData

variable {D : SymPlGH.TwoSorted.FramedProductData Pr Rp} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ]
  [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k}
  {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))

/-- A sum over the points of a reader supported on the points of one sort. -/
theorem sum_mul_ite_readers {P X Y : Type} [Fintype P] [DecidableEq P] [Fintype X] (f : P → ℂ) (line : X → P)
    (M : X → Matrix Y Y ℂ) (a b : Y) :
    ∑ c, f c * (∑ x, if c = line x then M x else 0) a b = ∑ x, f (line x) * M x a b := by
  simp only [Matrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (line x) (fun c _ hc => by simp [hc]) (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- The reader tie at the charged inputs: the reader of a letter at a slot is `Σ_c z_{c,j} ⊗ ρ_c`. -/
theorem slotTies_reader (a : Fin (Charged.dLetters period))
    (i : Fin (X.toInputs.datum.slots (X.toInputs.datum.letterSort a)))
    (k' : X.toInputs.datum.Reg) (y' : WordIdx X.toInputs.datum.letterDim [a]) (k : X.toInputs.datum.Reg)
    (y : WordIdx X.toInputs.datum.letterDim [a]) :
    X.L.complexEmbedding (X.toInputs.datum.wordReader a i (k', y') (k, y)) =
      ∑ c, (R.slotReaders full).z c (slotPlace X.toInputs.datum F sort (fun _ => rfl)
        (X.toInputs.datum.globalSlot ⟨X.toInputs.datum.letterSort a, i⟩)) k' k *
          readerPts (rd (Charged.chargeOf period a)) c y'.1 y.1 := by
    have hj : slotPlace X.toInputs.datum F sort (fun _ => rfl)
        (X.toInputs.datum.globalSlot ⟨X.toInputs.datum.letterSort a, i⟩) =
          F.slotAt sort (X.toInputs.datum.letterSort a) i :=
      slotPlace_globalSlot _ _ _ _ _ _
    rw [hj]
    refine (ComplexRecordData.emb_reader X.complexData X.L X.f X.hf a i (k', y'.1) (k, y.1)).trans ?_
    change actionReader (F.compMulOf sort R.ι) (slotIdem R (letterSort (Charged.chargeOf period a)) i)
      (rd (Charged.chargeOf period a)).proj (k', y'.1) (k, y.1) = _
    rw [actionReader_apply]
    refine Eq.trans ?_ (sum_mul_ite_readers (fun c => (R.slotReaders full).z c
      (slotAt sort (X.toInputs.datum.letterSort a) i) k' k)
      (fun x => (⟨letterSort (Charged.chargeOf period a), x⟩ : F.Pt))
      (fun x => (rd (Charged.chargeOf period a)).proj x) y'.1 y.1).symm
    refine Finset.sum_congr rfl fun x _ => ?_
    change _ = (F.compMulOf sort R.ι * insertRightUnit
      (F.compSlotImage sort R ⟨letterSort (Charged.chargeOf period a), x⟩
        (F.slotAt sort (letterSort (Charged.chargeOf period a)) i))) k' k * _
    congr 1
    exact (mul_insertRightUnit_apply (F.compMulOf sort R.ι) _ k' k).symm

/-- **The ties of the resolution member frame at the charged inputs** (Lemma 13.19 and Section 15): the leg values
placed at the slots of the frame by `slotPlace`, the carriers of the letters, the point readers of the letters on
all points, and the root `h`. -/
theorem slotTies :
    SlotTies X.toInputs.datum F R full (slotPlace X.toInputs.datum F sort fun _ => rfl)
      (fun a => chargedDCarrier period V W a) (fun a => readerPts (rd (Charged.chargeOf period a))) X.h where
  unit r := ComplexRecordData.emb_unit X.complexData X.L X.f X.hf r
  mul := X.datum_mul_tie
  passage := X.datum_passage_tie
  root i := ComplexRecordData.emb_root X.complexData X.L X.f X.hf i
  reader a i k' y' k y := (X.slotTies_reader full a i k' y' k y).trans rfl

/-- **The slot action of the charged datum is the compressed slot action of the frame** (Lemma 13.27): the slot
permutations of the charged datum are those of the frame, `α_g` is the slot action of the slot resolution, and the
slot of the frame carrying the image of a global slot is the image of its slot. -/
theorem slotActionTie :
    SlotActionTie X.toInputs.datum F R (slotPlace X.toInputs.datum F sort fun _ => rfl) := by
  intro g
  refine ⟨g, fun v => ?_, fun r r' => ComplexRecordData.emb_slotAction X.complexData X.L X.f X.hf g r r'⟩
  obtain ⟨x, rfl⟩ : ∃ x, v = X.toInputs.datum.globalSlot x :=
    ⟨X.toInputs.datum.slotAt v, (RecordDatum.globalSlot_slotAt' _ v).symm⟩
  obtain ⟨s, i⟩ := x
  have h1 : slotPlace X.toInputs.datum F sort (fun _ => rfl) (X.toInputs.datum.globalSlot ⟨s, i⟩) =
      F.slotAt sort s i := slotPlace_globalSlot _ _ _ _ _ _
  have h2 : slotPlace X.toInputs.datum F sort (fun _ => rfl) (X.toInputs.datum.globalSlot ⟨s, g s i⟩) =
      F.slotAt sort s (g s i) := slotPlace_globalSlot _ _ _ _ _ _
  rw [RecordDatum.slotBlock_globalSlot, h1]
  change slotPerm sort g (F.slotAt sort s i) =
    slotPlace X.toInputs.datum F sort (fun _ => rfl) (X.toInputs.datum.globalSlot ⟨s, g s i⟩)
  rw [h2]
  exact slotPerm_symm_mk sort g s i

end ChargedInputData

end SymPlGH.Evaluation.Odd.Record
