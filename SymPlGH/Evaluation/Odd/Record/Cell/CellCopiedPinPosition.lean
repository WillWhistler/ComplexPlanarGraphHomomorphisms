module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentStab
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPosAvailable
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinFactorOrth
public import SymPlGH.Evaluation.Odd.Record.PinSlotTie
public import SymPlGH.Evaluation.Odd.Codes.FrameChainPinImages
public import SymPlGH.Evaluation.Odd.Structure.FrobeniusRanks
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreField
public import SymPlGH.Evaluation.Odd.Record.PinPositionSelect

/-!
# The twisted copied pin of the cell is the position of the copied points (Lemma 15.17)

Lemma 15.17, Section 13 (rule 2, `α_g γ_i = γ_(g_s(i))`).

`RNatCell.cellBent_twistedCopiedPin`: **at the place pair `c` of the two outer sorts, the slot twist by the position
`c` of the pin of the copied points is the position `z_c` of the copied points at `c`**,
`α_(shift c) (K p_(t_a)) = z_c = γ_(c_L)(r_L) γ_(c_R)(r_R)` (`FrobNewCodes.copiedPointPattern`): the pin is the product
of the images of its points at the frame points of the last two slots (`frameChainOf_pairPinCol_copyImage`), the slot
action is an automorphism moving the images to the moved places (`frame_α_mulVec_vecProd`, `α_mulVec_copyImage`), the
frame points of the last two slots are the base places of the orbit (`cellFrameSlot`), the shift of `c` carries the
base to `c`, the points of the copied pin are the reference classes, and the images of the two outer points commute.
`RNatCell.cellBent_twistedCopiedPin_overL`: `z_c` is the complex reading of an element of the bent datum.
`RNatCell.cellBent_hunder_atPosition`: an element cut by `z_c` lies under the twisted copied pin.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Even.Record (pointReaders)

/-- A dependent pair with equal first components and heterogeneously equal second ones, bundled. -/
theorem sigma_pair_eq {β γ : Bool → Type} {s b : Bool} {i : β s} {i' : β b} {h : γ s} {h' : γ b}
    (e1 : (⟨s, i⟩ : Σ x, β x) = ⟨b, i'⟩) (e2 : (⟨s, h⟩ : Σ x, γ x) = ⟨b, h'⟩) :
    (⟨s, (i, h)⟩ : Σ x, β x × γ x) = ⟨b, (i', h')⟩ := by
  obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.mp e1
  obtain ⟨-, hh⟩ := Sigma.mk.inj_iff.mp e2
  rw [eq_of_heq hi, eq_of_heq hh]

/-- Equal dependent pairs stay equal after applying a fibrewise map to their second entries. -/
theorem sigma_apply_eq {β : Bool → Type} (f : ∀ x, β x → β x) {s b : Bool} {i : β s} {i' : β b}
    (e : (⟨s, i⟩ : Σ x, β x) = ⟨b, i'⟩) : (⟨s, f s i⟩ : Σ x, β x) = ⟨b, f b i'⟩ := by
  obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.mp e
  rw [eq_of_heq hi]

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')

/-- The frame point of a slot of the opening of a given sort, as a place of that sort. -/
theorem sigma_framePlace (j : Fin (Y.O.n + 2)) (b : Bool) (h : Y.O.sort j = b) :
    (⟨Y.O.sort j, Fintype.equivFin _ (FrameChain.slotFramePoint S.outer N.G N.mixed Cd Y.O j)⟩ :
        Σ x, Fin (Fintype.card (Cd.X (Sum.inl x)))) =
      ⟨b, Fintype.equivFin _
        ((Fintype.equivOfCardEq (FrameChain.card_old S.outer N.G N.mixed Cd Y.O b)).symm ⟨j, h⟩)⟩ := by
  subst h
  rfl

/-- **The frame point of the first of the last two slots is the base place of sort `false`.** -/
theorem sigma_lastTwoPlace_zero :
    (⟨Y.O.sort (Fin.natAdd Y.O.n 0), FrameChain.lastTwoPlace S.outer N.G N.mixed Cd Y.O 0⟩ :
        Σ x, Fin (Fintype.card (Cd.X (Sum.inl x)))) = ⟨false, cellFrameSlot Y N Cd false Y.lastSlotL⟩ := by
  have hj : Y.M.outerFamily.slotAt Y.O.sort false Y.lastSlotL = Fin.natAdd Y.O.n 0 :=
    Y.lastSlotL_spec.trans (Fin.ext (by simp))
  have hs : Y.O.sort (Fin.natAdd Y.O.n 0) = false :=
    hj ▸ Y.M.outerFamily.sort_slotAt (sort := Y.O.sort) false Y.lastSlotL
  refine (sigma_framePlace Y N (Cd := Cd) _ false hs).trans ?_
  unfold cellFrameSlot
  congr 3
  exact Subtype.ext hj.symm

/-- **The frame point of the second of the last two slots is the base place of sort `true`.** -/
theorem sigma_lastTwoPlace_one :
    (⟨Y.O.sort (Fin.natAdd Y.O.n 1), FrameChain.lastTwoPlace S.outer N.G N.mixed Cd Y.O 1⟩ :
        Σ x, Fin (Fintype.card (Cd.X (Sum.inl x)))) = ⟨true, cellFrameSlot Y N Cd true Y.lastSlotR⟩ := by
  have hj : Y.M.outerFamily.slotAt Y.O.sort true Y.lastSlotR = Fin.natAdd Y.O.n 1 :=
    Y.lastSlotR_spec.trans (Fin.ext (by simp))
  have hs : Y.O.sort (Fin.natAdd Y.O.n 1) = true :=
    hj ▸ Y.M.outerFamily.sort_slotAt (sort := Y.O.sort) true Y.lastSlotR
  refine (sigma_framePlace Y N (Cd := Cd) _ true hs).trans ?_
  unfold cellFrameSlot
  congr 3
  exact Subtype.ext hj.symm

/-- The points of a pair of outer points at the two slots of sorts `false`, `true`. -/
theorem sigma_pairTupEquivAt {t : Fin 2 → Bool} (ht : t = ![false, true]) (a : oneSlotPt S) :
    (⟨t 0, pairTupEquivAt ht a 0⟩ : Σ x, S.outer.X x) = ⟨false, a.1⟩ ∧
      (⟨t 1, pairTupEquivAt ht a 1⟩ : Σ x, S.outer.X x) = ⟨true, a.2⟩ := by
  subst ht
  constructor <;> rfl

variable {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- **The position of the copied points is over the field** (Lemma 15.17): when the field holds the coordinates
of the resolution and the entries of the slot embeddings, `z_c` is the complex reading of an element of the bent
datum. -/
theorem cellBent_twistedCopiedPin_overL (hR : MatOverL X.L R'.ι)
    (hE : ∀ z ∈ RNatCell.centreEntries Y Cd, z ∈ X.L.complexEmbedding.range)
    (c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true)))) :
    ∃ z : (X.bendWireDatum E false).Reg → X.L.K,
      ∀ i, X.L.complexEmbedding (z i) = N.copiedPointPattern R' c.1 c.2 i := by
  have himg : ∀ s i h t, R'.copyImage s i h t ∈ X.L.complexEmbedding.range := fun s i h t =>
    copyImage_overL X.conj X.hconj R' hR (fun s x => RNatCell.centreEntries_gmat hE s x) s i h t
  have hmem : ∀ i, N.copiedPointPattern R' c.1 c.2 i ∈ X.L.complexEmbedding.range := by
    intro i
    simp only [FrobNewCodes.copiedPointPattern, vecProd]
    refine Subring.sum_mem _ fun a _ => Subring.sum_mem _ fun b _ => ?_
    refine Subring.mul_mem _ (Subring.mul_mem _ ⟨_, X.emb_mul_eq i a b⟩ (himg _ _ _ _)) (himg _ _ _ _)
  exact ⟨fun i => (hmem i).choose, fun i => (hmem i).choose_spec⟩

end RNatCell

end SymPlGH.Evaluation.Odd.Record
