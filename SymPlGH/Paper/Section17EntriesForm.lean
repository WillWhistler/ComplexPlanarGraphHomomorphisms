module

public import SymPlGH.Paper.Section17EntriesData
public import SymPlGH.Paper.Section17EntriesSlots

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 17.27: every array has slot form

For face entries with the data of the proof of Lemma 17.27 (`EntriesInternals`), the arrays of the atoms, read on
the sums of rows of the printed slots of their words, have slot form with a bounded number of moves and fixed
matrices from one finite table (`EntriesInternals.slotForm_arrays`): where the face labels pass an atom its array is
the kernel of its strand program read through the frames, and that kernel has slot form (`slotForm_kern`); elsewhere
the array is zero.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.TypedRecord.Strand SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon SymPlGH.Paper.Section17Slots
open Matrix

namespace EntriesInternals

variable {q : ℕ} {P : Presentation q} {E : FaceEntries P} (D : EntriesInternals E)

/-- **The array of an atom in the strand coordinates of its words**: the kernel of its strand program. -/
def strandArray (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d)
    (a : E.A) (l : E.Λ) :
    Matrix (WordIdx (strandDim (d := D.sd) D.s) (E.out a)) (WordIdx (strandDim (d := D.sd) D.s) (E.inp a))
      E.eval.L.K :=
  fun y x => kern D.par (D.prog G z a l) (toListS D.s (E.out a) y) (toListS D.s (E.inp a) x)

/-- The matrices of the moves of the programs of the atoms, their transposes and zero. -/
def fixedMats : Set (Matrix (Fin D.sd) (Fin D.sd) E.eval.L.K) := {M | M = 0 ∨ M ∈ D.tabA ∨ Mᵀ ∈ D.tabA}

/-- **The finite table of the arrays**: the blocks between parity slots of the fixed matrices. -/
def slotTable : Set (Σ μ μ' : List Slot, Matrix (RowIdx μ') (RowIdx μ) E.eval.L.K) :=
  blkTable D.par D.fixedMats

theorem fixedMats_finite : D.fixedMats.Finite := by
  refine ((Set.finite_singleton 0).union (D.tabA_finite.union (D.tabA_finite.image Matrix.transpose))).subset ?_
  rintro M (rfl | hM | hM)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hM)
  · exact Or.inr (Or.inr ⟨Mᵀ, hM, Matrix.transpose_transpose M⟩)

theorem slotTable_finite : D.slotTable.Finite := blkTable_finite D.par D.fixedMats_finite

theorem strandMats_subset (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d)
    (a : E.A) (l : E.Λ) : strandMats (D.prog G z a l) ⊆ D.fixedMats := by
  rintro M (rfl | ⟨m, hm, hM⟩)
  · exact Or.inl rfl
  · have ht := D.prog_tab G z a l m hm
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

/-- The coordinates of the input of an atom on the printed slots. -/
def inEquiv (a : E.A) :
    WordIdx (strandDim (d := D.sd) D.s) (E.inp a) ≃ SumRowIdx (superRow D.par (strandLen D.s (E.inp a))) :=
  (strandsEquiv D.s (E.inp a)).trans (superEquiv D.par _)

/-- The coordinates of the output of an atom on the printed slots. -/
def outEquiv (a : E.A) :
    WordIdx (strandDim (d := D.sd) D.s) (E.out a) ≃ SumRowIdx (superRow D.par (strandLen D.s (E.out a))) :=
  (strandsEquiv D.s (E.out a)).trans (superEquiv D.par _)

/-- **The array of an atom in its strand coordinates has slot form** on the printed slots of its words. -/
theorem slotForm_strandArray (G : NonemptyConnectedPublicGraphInput)
    (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) (a : E.A) (l : E.Λ) :
    SlotForm (2 * D.progBound + D.slotBound) D.slotTable (superRow D.par (strandLen D.s (E.inp a)))
      (superRow D.par (strandLen D.s (E.out a))) (D.inEquiv a) (D.outEquiv a) (D.strandArray G z a l) := by
  have h := slotForm_kern D.par (D.prog G z a l) (strandLen D.s (E.inp a)) (D.prog_range G z a l)
    (D.prog_homog G z a l) (D.prog_caps G z a l)
  rw [D.prog_width G z a l] at h
  have h' := slotForm_reindex h (strandsEquiv (d := D.sd) D.s (E.inp a)) (strandsEquiv (d := D.sd) D.s (E.out a))
  refine slotForm_mono (B := 2 * (D.prog G z a l).length + strandLen D.s (E.inp a)) ?_ ?_
    (blkTable_mono D.par (D.strandMats_subset G z a l))
  · have e : Matrix.submatrix (fun (y : Fin (strandLen D.s (E.out a)) → Fin D.sd)
        (x : Fin (strandLen D.s (E.inp a)) → Fin D.sd) => kern D.par (D.prog G z a l) (List.ofFn y) (List.ofFn x))
        (strandsEquiv (d := D.sd) D.s (E.out a)) (strandsEquiv (d := D.sd) D.s (E.inp a)) = D.strandArray G z a l := by
      funext y x
      exact congrArg₂ (kern D.par (D.prog G z a l)) (ofFn_strandsEquiv D.s _ y) (ofFn_strandsEquiv D.s _ x)
    rw [← e]
    exact h'
  · exact Nat.add_le_add (Nat.mul_le_mul_left 2 (D.prog_length G z a l)) (D.slots_le a).1

/-- **Every array has slot form** (Lemma 17.27): with one bound on the number of moves and one finite table of
fixed matrices, at every input, tuple, atom and pair of label paths with common end labels, where the face labels pass
the atom its array is its array in the strand coordinates read through the isometric frames, and that array has slot
form on the printed slots of the words of the atom; where they do not pass it, the array is zero. -/
theorem slotForm_arrays :
    ∃ (B : ℕ) (T : Set (Σ μ μ' : List Slot, Matrix (RowIdx μ') (RowIdx μ) E.eval.L.K)), T.Finite ∧
      ∀ G z, ∀ a ∈ PExpr.atoms (E.pexpr G), ∀ (p : Path E.Λ (E.inp a)) (q : Path E.Λ (E.out a)), EndsAgree p q →
        (D.law G z a p = some q →
          SlotForm B T (superRow D.par (strandLen D.s (E.inp a))) (superRow D.par (strandLen D.s (E.out a)))
              (D.inEquiv a) (D.outEquiv a) (D.strandArray G z a (p 0)) ∧
            D.Ψ G z a p q = (wordFrame D.W (E.out a) q)ᴴ * (D.strandArray G z a (p 0)).map E.eval.L.complexEmbedding *
              wordFrame D.W (E.inp a) p) ∧
        (D.law G z a p ≠ some q → D.Ψ G z a p q = 0) := by
  refine ⟨2 * D.progBound + D.slotBound, D.slotTable, D.slotTable_finite, fun G z a ha p q hpq => ⟨fun hl => ?_,
    fun hl => ?_⟩⟩
  · refine ⟨D.slotForm_strandArray G z a (p 0), ?_⟩
    rw [D.Ψ_eq G z a ha p q hpq]
    congr 3
    funext y x
    simp only [Matrix.of_apply, hl, ↓reduceIte]
    rfl
  · rw [D.Ψ_eq G z a ha p q hpq]
    have h0 : (Matrix.of fun y x => if D.law G z a p = some q then
        kern D.par (D.prog G z a (p 0)) (toListS D.s (E.out a) y) (toListS D.s (E.inp a) x) else 0) = 0 := by
      funext y x
      simp [hl]
    rw [h0, Matrix.map_zero _ (map_zero _), Matrix.mul_zero, Matrix.zero_mul]

/-- **The closed strand program of the diagram at an input, a tuple and a face label.** -/
abbrev closedMoves (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d)
    (b : E.Λ) : List (Move E.eval.L.K D.sd) :=
  ((D.codes G z b).map MoveCode.decode).map fun μ => μ.1.toMove D.tab

/-- The matrices of the closed programs, their transposes and zero. -/
def closedMats : Set (Matrix (Fin D.sd) (Fin D.sd) E.eval.L.K) :=
  {M | M = 0 ∨ M ∈ Set.range D.tab ∨ Mᵀ ∈ Set.range D.tab}

/-- **The finite table of the closed programs**: the blocks between parity slots of their matrices. -/
def closedTable : Set (Σ μ μ' : List Slot, Matrix (RowIdx μ') (RowIdx μ) E.eval.L.K) :=
  blkTable D.par D.closedMats

theorem closedTable_finite : D.closedTable.Finite := by
  refine blkTable_finite D.par (((Set.finite_singleton 0).union ((Set.finite_range D.tab).union
    ((Set.finite_range D.tab).image Matrix.transpose))).subset ?_)
  rintro M (rfl | hM | hM)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hM)
  · exact Or.inr (Or.inr ⟨Mᵀ, hM, Matrix.transpose_transpose M⟩)

theorem strandMats_closed_subset (G : NonemptyConnectedPublicGraphInput)
    (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) (b : E.Λ) :
    strandMats (D.closedMoves G z b) ⊆ D.closedMats := by
  rintro M (rfl | ⟨m, hm, hM⟩)
  · exact Or.inl rfl
  · simp only [closedMoves, List.mem_map] at hm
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

/-- **The closed diagram is a program on slots, carried out on arcs** (Lemma 17.27): at every input, tuple and
face label the entry `F_b(z)` is the image of the sum of the values of at most `2^m` programs on slots, `m` the number
of moves of the closed strand program, each of at most `2m` moves with fixed data from one finite table; this sum is
the value of the closed strand program, which the arc program `strandValueProgram` computes from its move codes. -/
theorem slotPrograms_face :
    ∃ T : Set (Σ μ μ' : List Slot, Matrix (RowIdx μ') (RowIdx μ) E.eval.L.K), T.Finite ∧
      ∀ G z b, ∃ ps : List (SlotProgram E.eval.L.K), ps.length ≤ 2 ^ (D.closedMoves G z b).length ∧
        (∀ p ∈ ps, p.length ≤ 2 * (D.closedMoves G z b).length ∧ ∀ x ∈ p.data, x ∈ T) ∧
        E.face G z b = E.eval.L.complexEmbedding (ps.map SlotProgram.value).sum ∧
        E.faceProgram.run ((G, List.ofFn z), E.eJ b) = (ps.map SlotProgram.value).sum ∧
        E.faceProgram.run ((G, List.ofFn z), E.eJ b) =
          (strandValueProgram E.eval.L D.par D.tab).run (D.codes G z b) := by
  refine ⟨D.closedTable, D.closedTable_finite, fun G z b => ?_⟩
  obtain ⟨ps, hl, hp, hv⟩ := exists_slotPrograms D.par (D.closedMoves G z b) (D.closed_range G z b)
    (D.closed_width G z b) (D.closed_homog G z b)
  have hrun : E.faceProgram.run ((G, List.ofFn z), E.eJ b) = (ps.map SlotProgram.value).sum := by
    rw [hv]; exact D.closed G z b
  refine ⟨ps, hl, fun p hp' => ⟨(hp p hp').1, fun x hx =>
    blkTable_mono D.par (D.strandMats_closed_subset G z b) ((hp p hp').2 x hx)⟩, ?_, hrun, D.arcs G z b⟩
  rw [← hrun, FaceEntries.faceProgram_run]

/-- **The printed conclusions of Lemma 17.27** for face entries with the data of its proof: every array has slot
form, pinned by the isometric frames (`slotForm_arrays`), and the closed diagram is a program on slots, carried out on
arcs (`slotPrograms_face`). -/
def Printed : Prop :=
  (∃ (B : ℕ) (T : Set (Σ μ μ' : List Slot, Matrix (RowIdx μ') (RowIdx μ) E.eval.L.K)), T.Finite ∧
      ∀ G z, ∀ a ∈ PExpr.atoms (E.pexpr G), ∀ (p : Path E.Λ (E.inp a)) (q : Path E.Λ (E.out a)), EndsAgree p q →
        (D.law G z a p = some q →
          SlotForm B T (superRow D.par (strandLen D.s (E.inp a))) (superRow D.par (strandLen D.s (E.out a)))
              (D.inEquiv a) (D.outEquiv a) (D.strandArray G z a (p 0)) ∧
            D.Ψ G z a p q = (wordFrame D.W (E.out a) q)ᴴ * (D.strandArray G z a (p 0)).map E.eval.L.complexEmbedding *
              wordFrame D.W (E.inp a) p) ∧
        (D.law G z a p ≠ some q → D.Ψ G z a p q = 0)) ∧
  (∃ T : Set (Σ μ μ' : List Slot, Matrix (RowIdx μ') (RowIdx μ) E.eval.L.K), T.Finite ∧
      ∀ G z b, ∃ ps : List (SlotProgram E.eval.L.K), ps.length ≤ 2 ^ (D.closedMoves G z b).length ∧
        (∀ p ∈ ps, p.length ≤ 2 * (D.closedMoves G z b).length ∧ ∀ x ∈ p.data, x ∈ T) ∧
        E.face G z b = E.eval.L.complexEmbedding (ps.map SlotProgram.value).sum ∧
        E.faceProgram.run ((G, List.ofFn z), E.eJ b) = (ps.map SlotProgram.value).sum ∧
        E.faceProgram.run ((G, List.ofFn z), E.eJ b) =
          (strandValueProgram E.eval.L D.par D.tab).run (D.codes G z b))

theorem printed : D.Printed := ⟨D.slotForm_arrays, D.slotPrograms_face⟩

end EntriesInternals

end SymPlGH.Paper.Section17
