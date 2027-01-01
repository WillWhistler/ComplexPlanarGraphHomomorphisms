module

public import SymPlGH.Even.Direct.StrandOutputRange
public import SymPlGH.Even.Direct.Even.EvenFieldDecoders
public import SymPlGH.Even.Direct.FieldDecoderPlaced

/-!
# A placed decoder gadget places its decoder datum on the ranges

Lemmas 14.13 and 14.21 (Section 14), Section 14
(Section 14). A decoder datum read from a placed matrix `placed` on the packet of its input word
(`FieldDecoderDatum.ofPlaced`) is placed on the ranges of the word and of the strand `A_s` as soon as a placed gadget
from the physical word of the packet to one port of the shore `s` reads a nonzero multiple of `placed` at every
output colour (`EvenTableInputs.placedRange_of_gadget`): the input of `fieldDecodersActual_of_data`.

* `wordFine_tableRail`, `wordCurrent_tableRail`, `wordEmbed_tableRail`: a word without strand letters has the same
  physical word, currents and coordinates with the strands added.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle
open scoped BigOperators Matrix

section Rail

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {K' : Type} [Field K'] [StarRing K']
  (Lb : PhysicalLabels) {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K'}
  {current : ℕ → List R.PortCurrent}

omit [StarRing K'] in
/-- The fine word with rails of a word avoiding the strands is its fine word. -/
theorem wordFine_tableRail {V : Word} (h : ∀ a ∈ V, a.1 ≠ Lb.strandL ∧ a.1 ≠ Lb.strandR) :
    wordFine (tableRailFine Lb fine) V = wordFine fine V := by
  induction V with
  | nil => rfl
  | cons a V ih =>
    have ha := h a (List.mem_cons_self ..)
    simp only [wordFine, List.flatMap_cons] at ih ⊢
    rw [ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
    simp [orFine, tableRailFine_of_ne Lb fine ha.1 ha.2]

/-- The current word with rails of a word avoiding the strands is its current word. -/
theorem wordCurrent_tableRail {V : Word} (h : ∀ a ∈ V, a.1 ≠ Lb.strandL ∧ a.1 ≠ Lb.strandR) :
    wordCurrent R (tableRailCurrent R Lb current) V = wordCurrent R current V := by
  induction V with
  | nil => rfl
  | cons a V ih =>
    have ha := h a (List.mem_cons_self ..)
    simp only [wordCurrent, List.flatMap_cons] at ih ⊢
    rw [ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
    simp [orCurrent, tableRailCurrent_of_ne Lb current ha.1 ha.2]

/-- The word embedding with rails of a word avoiding the strands is its word embedding. -/
theorem wordEmbed_tableRail {V : Word} (h : ∀ a ∈ V, a.1 ≠ Lb.strandL ∧ a.1 ≠ Lb.strandR) (i : List ℕ)
    (c : List (Fin q ⊕ Fin q)) :
    wordEmbed (tableRailFine Lb fine) (tableRailEmbed Lb embed) V i c = wordEmbed fine embed V i c := by
  induction V generalizing i c with
  | nil => cases i <;> cases c <;> rfl
  | cons a V ih =>
    have ha := h a (List.mem_cons_self ..)
    cases i with
    | nil => rfl
    | cons n i =>
      have orF : orFine (tableRailFine Lb fine) a = orFine fine a := by
        simp [orFine, tableRailFine_of_ne Lb fine ha.1 ha.2]
      have orE : orEmbed (tableRailEmbed Lb embed) a = orEmbed embed a := by
        funext b w
        simp [orEmbed, tableRailEmbed_of_ne Lb embed ha.1 ha.2]
      simp only [wordEmbed, orF, orE, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

end Rail

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat)

/-- **A placed decoder gadget places its datum on the ranges** (Lemmas 14.13 and 14.21): a placed
gadget from the physical word of the packet of `V` to one port of the shore `s`, a nonzero multiple of `placed x` at
the output colour `x`, places the decoder datum read from `placed` on the ranges of `V` and of `A_s` with the
coordinate matrix `([x], z) ↦ entry (z^rev ++ [x])`. -/
theorem placedRange_of_gadget (FD : I.FieldDecoderSquares) (typing : RouteTyping) (V : Word)
    (old : ∀ a ∈ V, a.1 ∈ E.oldLetters) (Pk : E.WordPacket V) (decoder : Matrix (Fin q) Pk.Index ℂ)
    (placed : Fin q → (Fin Pk.arity → Fin q ⊕ Fin q) → D.presentation.field.K)
    (hplaced : ∀ x y, D.presentation.field.complexEmbedding (placed x y) = (decoder * Pk.packet.cut.chartᴴ) x y)
    (s : Bool) (B : MarkedRectangularOperator D.residuePalette Pk.word (fun _ : Fin 1 => s) Pk.currents 0)
    (c : D.presentation.field.K) (hc : c ≠ 0)
    (hB : ∀ x y, B.table (fun _ => strandColour s x) y = c * placed x y) :
    RangeMap D.residuePalette E.ι (tableRailFine (I.replayTable FD typing).L E.fine)
      (tableRailEmbed (I.replayTable FD typing).L E.embed)
      (tableRailCurrent D.residuePalette (I.replayTable FD typing).L E.current) (I.replayTable FD typing).alphabet.dim
      V [((I.replayTable FD typing).L.strand s, false)]
      (fun o i => (EvenTableLetters.FieldDecoderDatum.ofPlaced E V old Pk decoder placed hplaced).entry
        (i.reverse ++ o)) := by
  have fit := I.replayTable_fit FD typing
  have hrc := I.replayTable_railCoords FD typing
  have hnot : ∀ a ∈ V, a.1 ≠ (I.replayTable FD typing).L.strandL ∧ a.1 ≠ (I.replayTable FD typing).L.strandR :=
    fun a ha => ⟨fun h => (I.replayTable FD typing).physicalLetters.1 (h ▸ old a ha),
      fun h => (I.replayTable FD typing).physicalLetters.2.1 (h ▸ old a ha)⟩
  have hU : ∀ a ∈ V, a.1 ∈ (I.replayTable FD typing).oldLetters ++
      [(I.replayTable FD typing).L.strandL, (I.replayTable FD typing).L.strandR] :=
    fun a ha => List.mem_append_left _ (old a ha)
  have hfineV : List.ofFn Pk.word = wordFine (tableRailFine (I.replayTable FD typing).L E.fine) V := by
    rw [wordFine_tableRail _ hnot, Pk.fine]
  have hcurV : List.ofFn Pk.currents =
      wordCurrent D.residuePalette (tableRailCurrent D.residuePalette (I.replayTable FD typing).L E.current) V := by
    rw [wordCurrent_tableRail _ hnot, Pk.current]
  have hfineS : List.ofFn (fun _ : Fin 1 => s) =
      wordFine (tableRailFine (I.replayTable FD typing).L E.fine) [((I.replayTable FD typing).L.strand s, false)] := by
    simp [wordFine, orFine, tableRailFine_strand _ E.fine (I.replayTable_strandsApart FD typing)]
  have hcurS : List.ofFn (0 : Fin 1 → D.residuePalette.PortCurrent) =
      wordCurrent D.residuePalette (tableRailCurrent D.residuePalette (I.replayTable FD typing).L E.current)
        [((I.replayTable FD typing).L.strand s, false)] := by
    simp [wordCurrent, orCurrent, tableRailCurrent_strand]
  have hP := PlacedMap.of_fn_operator (ι := E.ι) B
  rw [hfineV, hfineS, hcurV, hcurS] at hP
  have hlen : (wordFine (tableRailFine (I.replayTable FD typing).L E.fine) V).length = Pk.arity := by
    rw [← hfineV, List.length_ofFn]
  let N : Fin q → List (Fin q ⊕ Fin q) → E.K.K := fun x Z =>
    if h : Z.length = Pk.arity then E.ι (placed x fun k => Z[k.val]'(by rw [h]; exact k.isLt)) else 0
  refine (RangeMap.ofStrandPlaced hrc fit.colours hU s hP (E.ι c) ((map_ne_zero _).mpr hc) N
    (fun x yi => ?_)).congr_valid fun o i vo vi => ?_
  · have hl : (List.ofFn yi).length = Pk.arity := by rw [List.length_ofFn, hlen]
    unfold readTable
    split_ifs with h1
    · simp only [N, hl, dite_true, List.getElem_singleton]
      rw [hB, map_mul]
    · exact absurd ⟨rfl, hl⟩ h1
  · obtain ⟨x, hx, rfl⟩ : ∃ x, x < q ∧ o = [x] := by
      rcases vo with _ | ⟨h1, _ | _⟩
      exact ⟨_, by rwa [(I.replayTable FD typing).dim_strand s, fit.colours] at h1, rfl⟩
    change _ = E.placedDecoderEntry V Pk.arity placed (i.reverse ++ [(⟨x, hx⟩ : Fin q).val])
    rw [E.placedDecoderEntry_read V Pk.arity placed i.reverse ⟨x, hx⟩, List.reverse_reverse]
    split_ifs with h1
    · rw [sum_ofFn_length hlen (fun Z => N ⟨[x].headD 0, h1⟩ Z *
        wordEmbed (tableRailFine (I.replayTable FD typing).L E.fine) (tableRailEmbed (I.replayTable FD typing).L E.embed)
          V i Z)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [wordEmbed_tableRail _ hnot]
      simp only [N, List.length_ofFn, dite_true, List.getElem_ofFn]
      rfl
    · exact absurd hx h1

end EvenTableInputs

end SymPlGH.Record.Direct
