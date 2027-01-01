module

public import SymPlGH.Paper.Section17EntriesQData
public import SymPlGH.Paper.Section17EntriesSlots
public import SymPlGH.Paper.Section17SlotFormBits

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 17.27 for Clifford summands: every array has slot form

For face entries with the data of the proof of Lemma 17.27 for Clifford summands (`EntriesInternalsQ`):

* **every array has slot form** (`EntriesInternalsQ.slotForm_arrays`): the coordinates of a word are its bit words
  and, for each, the printed slots of its strands (`bitsRow` over `superRow`); every array of an atom of the closed
  diagram, at the face labels around it, has slot form there with one bound on the number of moves and one finite
  table of fixed data: a fixed number, zero or a power of `ι`, followed by the moves of the strand program of a code
  (`slotForm_bits`, `slotForm_kern`);
* **the closed diagram is a program on slots, carried out on arcs, times one phase sum**
  (`EntriesInternalsQ.slotPrograms_face`): the entry `F_b(z)` is the phase sum, one sum of a quadratic phase over the
  solutions of a linear system over `𝔽₂`, times the sum of the values of at most `2^m` programs on slots, `m` the
  number of moves of the closed strand program, each of at most `2m` moves with fixed data from one finite table.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.TypedRecord.Strand SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon SymPlGH.Paper.Section17Slots
open SymPlGH.Core (fourthPhase)
open Matrix

namespace EntriesInternalsQ

variable {q : ℕ} {P : Presentation q} {E : FaceEntries P} (D : EntriesInternalsQ E)

/-- The coordinates of the strands of a word on the printed slots. -/
def strandsSlots (w : List (Fin E.n)) :
    WordIdx (strandDim (d := D.sd) D.s) w ≃ SumRowIdx (superRow D.par (strandLen D.s w)) :=
  (strandsEquiv D.s w).trans (superEquiv D.par _)

/-- **The printed slots of a word with its bits**: the sum over its bit words of the printed slots of its strands. -/
abbrev slotRows (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d)
    (b : E.Λ) (w : List (Fin E.n)) : SumRow :=
  bitsRow (WordIdx (D.μ G z b) w) (superRow D.par (strandLen D.s w))

/-- **The coordinates of a word on its printed slots with its bits.** -/
def slotCoords (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d)
    (b : E.Λ) (w : List (Fin E.n)) : WordIdx D.dQ w ≃ SumRowIdx (D.slotRows G z b w) :=
  bitsCoords _ (splitW (D.sp G z b) w) (D.strandsSlots w)

/-- The matrices of the moves of the programs of the atoms, their transposes and zero. -/
def fixedMats : Set (Matrix (Fin D.sd) (Fin D.sd) E.eval.L.K) :=
  {M | M = 0 ∨ M ∈ Set.range D.tab ∨ Mᵀ ∈ Set.range D.tab}

theorem fixedMats_finite : D.fixedMats.Finite := by
  refine ((Set.finite_singleton 0).union ((Set.finite_range D.tab).union
    ((Set.finite_range D.tab).image Matrix.transpose))).subset ?_
  rintro M (rfl | hM | hM)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hM)
  · exact Or.inr (Or.inr ⟨Mᵀ, hM, Matrix.transpose_transpose M⟩)

/-- The fixed numbers of the bit parts: zero and the powers of `ι`. -/
def phaseNums : Set E.eval.L.K := {c | ∃ e : Option (ZMod 4), c = e.elim 0 (fourthPhase D.ι)}

theorem phaseNums_finite : D.phaseNums.Finite :=
  (Set.finite_range fun e : Option (ZMod 4) => e.elim 0 (fourthPhase D.ι)).subset fun _ ⟨e, he⟩ => ⟨e, he.symm⟩

/-- **The finite table of the arrays**: the blocks between parity slots of the fixed matrices, and the fixed numbers
of the bit parts. -/
def slotTable : Set (Σ μ μ' : List Slot, Matrix (RowIdx μ') (RowIdx μ) E.eval.L.K) :=
  blkTable D.par D.fixedMats ∪ numData '' D.phaseNums

theorem slotTable_finite : D.slotTable.Finite :=
  (blkTable_finite D.par D.fixedMats_finite).union (D.phaseNums_finite.image _)

theorem strandMats_subset (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d)
    (b : E.Λ) (c : D.LA) (hc : c ∈ PExpr.atoms (D.lexpr G)) (k : ZMod 4) :
    strandMats (D.prog G z b c k) ⊆ D.fixedMats := by
  rintro M (rfl | ⟨m, hm, hM⟩)
  · exact Or.inl rfl
  · have ht := D.prog_tab G z b c hc k m hm
    cases m with
    | mat i A =>
      simp only [moveMats, List.mem_singleton] at hM
      subst hM
      exact Or.inr (Or.inl ht)
    | cap i A =>
      simp only [moveMats, List.mem_singleton] at hM
      subst hM
      exact Or.inr (Or.inl ht)
    | cup i A =>
      simp only [moveMats, List.mem_singleton] at hM
      subst hM
      exact Or.inr (Or.inr (by rw [Matrix.transpose_transpose]; exact ht))
    | cross i => simp [moveMats] at hM

/-- **The weighted matrix part of an array at a code has slot form** on the printed slots of the strands of its words. -/
theorem slotForm_weighted (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d)
    (b : E.Λ) (c : D.LA) (hc : c ∈ PExpr.atoms (D.lexpr G)) (k : ZMod 4) :
    SlotForm (2 * D.progBound + D.slotBound) (blkTable D.par D.fixedMats)
      (superRow D.par (strandLen D.s (E.inp (D.forget c)))) (superRow D.par (strandLen D.s (E.out (D.forget c))))
      (D.strandsSlots _) (D.strandsSlots _) (∑ τ, qWeight D.ι k τ • D.M₀ G z b c τ) := by
  have h := slotForm_kern D.par (D.prog G z b c k) (strandLen D.s (E.inp (D.forget c))) (D.prog_range G z b c hc k)
    (D.prog_homog G z b c hc k) (D.prog_caps G z b c hc k)
  rw [D.prog_width G z b c hc k] at h
  have h' := slotForm_reindex h (strandsEquiv (d := D.sd) D.s (E.inp (D.forget c)))
    (strandsEquiv (d := D.sd) D.s (E.out (D.forget c)))
  refine slotForm_mono (B := 2 * (D.prog G z b c k).length + strandLen D.s (E.inp (D.forget c))) ?_ ?_
    (blkTable_mono D.par (D.strandMats_subset G z b c hc k))
  · have e : Matrix.submatrix (fun (y : Fin (strandLen D.s (E.out (D.forget c))) → Fin D.sd)
        (x : Fin (strandLen D.s (E.inp (D.forget c))) → Fin D.sd) =>
          kern D.par (D.prog G z b c k) (List.ofFn y) (List.ofFn x))
        (strandsEquiv (d := D.sd) D.s (E.out (D.forget c))) (strandsEquiv (d := D.sd) D.s (E.inp (D.forget c))) =
        ∑ τ, qWeight D.ι k τ • D.M₀ G z b c τ := by
      funext y x
      rw [D.prog_kern G z b c hc k y x]
      exact congrArg₂ (kern D.par (D.prog G z b c k)) (ofFn_strandsEquiv D.s _ y) (ofFn_strandsEquiv D.s _ x)
    rw [← e]
    exact h'
  · exact Nat.add_le_add (Nat.mul_le_mul_left 2 (D.prog_length G z b c hc k)) (D.slots_le c).1

/-- **Every array has slot form** (Lemma 17.27, Clifford summands): with one bound on the number of moves and
one finite table of fixed data, at every input, tuple and outer face label, the array of every atom of the closed
diagram at the face labels around it has slot form on the printed slots of the words of the atom with their bits. -/
theorem slotForm_arrays :
    ∃ (B : ℕ) (T : Set (Σ μ μ' : List Slot, Matrix (RowIdx μ') (RowIdx μ) E.eval.L.K)), T.Finite ∧
      ∀ G z b, ∀ c ∈ PExpr.atoms (D.lexpr G),
        SlotForm B T (D.slotRows G z b (E.inp (D.forget c))) (D.slotRows G z b (E.out (D.forget c)))
          (D.slotCoords G z b _) (D.slotCoords G z b _) (D.loc G z b c) := by
  refine ⟨2 * D.progBound + D.slotBound + 1, D.slotTable, D.slotTable_finite, fun G z b c hc => ?_⟩
  refine slotForm_bits _ _ D.phaseNums _ _ _ _ _ _ (qWeight D.ι) (D.M₀ G z b c) (D.Bt G z b c)
    (fun o i => ?_) (fun k => D.slotForm_weighted G z b c hc k) _ (fun y x => ?_)
  · obtain ⟨ex, k, hk⟩ := D.Bt_phase G z b c hc o i
    exact ⟨_, ⟨ex, rfl⟩, k, hk⟩
  · rw [D.loc_split G z b c hc, Matrix.sum_apply]
    rfl

/-- The moves of the closed strand program are homogeneous. -/
theorem closed_homog' (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d)
    (b : E.Λ) : ∀ m ∈ ((D.codes G z b).map MoveCode.decode).map (fun μ => μ.1.toMove D.tab),
      ∃ sh, MoveHomog D.par (m, sh) := by
  intro m hm
  simp only [List.map_map, List.mem_map] at hm
  obtain ⟨μ, hμ, rfl⟩ := hm
  exact ⟨_, D.closed_homog G z b μ hμ⟩

/-- **The program of the entries is the phase sum times the arc program on the move codes** of the closed strand
program. -/
theorem arcs (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) (b : E.Λ) :
    E.faceProgram.run ((G, List.ofFn z), E.eJ b) =
      D.phase G z b * (strandValueProgram E.eval.L D.par D.tab).run (D.codes G z b) := by
  rw [SymPlGH.Evaluation.Ordinary.TypedRecord.strandValue_of_valid E.eval.L D.par D.tab _ (D.closed_range G z b)
    (D.closed_width G z b) (D.closed_homog G z b)]
  exact D.closed G z b

/-- **The closed diagram is a program on slots, carried out on arcs, times one phase sum** (Lemma 17.27,
Clifford summands). -/
theorem slotPrograms_face :
    ∃ T : Set (Σ μ μ' : List Slot, Matrix (RowIdx μ') (RowIdx μ) E.eval.L.K), T.Finite ∧
      ∀ G z b, ∃ ps : List (SlotProgram E.eval.L.K),
        ps.length ≤ 2 ^ (((D.codes G z b).map MoveCode.decode).map fun μ => μ.1.toMove D.tab).length ∧
        (∀ p ∈ ps, p.length ≤ 2 * (((D.codes G z b).map MoveCode.decode).map fun μ => μ.1.toMove D.tab).length ∧
          ∀ x ∈ p.data, x ∈ T) ∧
        IsQPhaseSum (E.eval.L.complexEmbedding D.ι) (E.eval.L.complexEmbedding (D.phase G z b)) ∧
        E.faceProgram.run ((G, List.ofFn z), E.eJ b) = D.phase G z b * (ps.map SlotProgram.value).sum ∧
        E.face G z b = E.eval.L.complexEmbedding (D.phase G z b * (ps.map SlotProgram.value).sum) ∧
        E.faceProgram.run ((G, List.ofFn z), E.eJ b) =
          D.phase G z b * (strandValueProgram E.eval.L D.par D.tab).run (D.codes G z b) := by
  refine ⟨blkTable D.par D.fixedMats, blkTable_finite D.par D.fixedMats_finite, fun G z b => ?_⟩
  obtain ⟨ps, hl, hp, hv⟩ := exists_slotPrograms D.par (((D.codes G z b).map MoveCode.decode).map
    fun μ => μ.1.toMove D.tab) (D.closed_range G z b) (D.closed_width G z b) (D.closed_homog' G z b)
  have hsub : strandMats (((D.codes G z b).map MoveCode.decode).map fun μ => μ.1.toMove D.tab) ⊆ D.fixedMats := by
    rintro M (rfl | ⟨m, hm, hM⟩)
    · exact Or.inl rfl
    · simp only [List.mem_map] at hm
      obtain ⟨μ, -, rfl⟩ := hm
      obtain ⟨μ, sh⟩ := μ
      cases μ with
      | mat i j =>
        simp only [SMove.toMove, moveMats, List.mem_singleton] at hM
        exact Or.inr (Or.inl ⟨j, hM.symm⟩)
      | cap i j =>
        simp only [SMove.toMove, moveMats, List.mem_singleton] at hM
        exact Or.inr (Or.inl ⟨j, hM.symm⟩)
      | cup i j =>
        simp only [SMove.toMove, moveMats, List.mem_singleton] at hM
        exact Or.inr (Or.inr ⟨j, by rw [hM, Matrix.transpose_transpose]⟩)
      | cross i => simp [SMove.toMove, moveMats] at hM
  have hrun : E.faceProgram.run ((G, List.ofFn z), E.eJ b) = D.phase G z b * (ps.map SlotProgram.value).sum := by
    rw [hv]; exact D.closed G z b
  refine ⟨ps, hl, fun p hp' => ⟨(hp p hp').1, fun x hx => blkTable_mono D.par hsub ((hp p hp').2 x hx)⟩,
    D.phase_sum G z b, hrun, ?_, D.arcs G z b⟩
  rw [← hrun, FaceEntries.faceProgram_run]

/-- **The printed conclusions of Lemma 17.27 for Clifford summands**: every array has slot form
(`slotForm_arrays`), and the closed diagram is a program on slots, carried out on arcs, times one phase sum
(`slotPrograms_face`). -/
def Printed : Prop :=
  (∃ (B : ℕ) (T : Set (Σ μ μ' : List Slot, Matrix (RowIdx μ') (RowIdx μ) E.eval.L.K)), T.Finite ∧
      ∀ G z b, ∀ c ∈ PExpr.atoms (D.lexpr G),
        SlotForm B T (D.slotRows G z b (E.inp (D.forget c))) (D.slotRows G z b (E.out (D.forget c)))
          (D.slotCoords G z b _) (D.slotCoords G z b _) (D.loc G z b c)) ∧
  (∃ T : Set (Σ μ μ' : List Slot, Matrix (RowIdx μ') (RowIdx μ) E.eval.L.K), T.Finite ∧
      ∀ G z b, ∃ ps : List (SlotProgram E.eval.L.K),
        ps.length ≤ 2 ^ (((D.codes G z b).map MoveCode.decode).map fun μ => μ.1.toMove D.tab).length ∧
        (∀ p ∈ ps, p.length ≤ 2 * (((D.codes G z b).map MoveCode.decode).map fun μ => μ.1.toMove D.tab).length ∧
          ∀ x ∈ p.data, x ∈ T) ∧
        IsQPhaseSum (E.eval.L.complexEmbedding D.ι) (E.eval.L.complexEmbedding (D.phase G z b)) ∧
        E.faceProgram.run ((G, List.ofFn z), E.eJ b) = D.phase G z b * (ps.map SlotProgram.value).sum ∧
        E.face G z b = E.eval.L.complexEmbedding (D.phase G z b * (ps.map SlotProgram.value).sum) ∧
        E.faceProgram.run ((G, List.ofFn z), E.eJ b) =
          D.phase G z b * (strandValueProgram E.eval.L D.par D.tab).run (D.codes G z b))

theorem printed : D.Printed := ⟨D.slotForm_arrays, D.slotPrograms_face⟩

end EntriesInternalsQ

end SymPlGH.Paper.Section17
