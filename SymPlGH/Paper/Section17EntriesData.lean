module

public import SymPlGH.Evaluation.Ordinary.Record.RecordAvgEvaluation
public import SymPlGH.Paper.Section17EntriesFrames
public import SymPlGH.Paper.Section17SlotFormStrands

/-!
# Lemma 17.27: the programs behind the entries at the face labels

For face entries `E` (the entries `F_b(z)` at the face labels and the record entry `F(z)`, their mean) the data of
the proof of Lemma 17.27 (`EntriesInternals`):

* **the program on slots, carried out on arcs**: a fixed finite table of matrices on one slot; for every input, tuple
  and face label a list of move codes over the table, the closed strand program of the diagram; the program of the
  entries is the arc program `strandValueProgram` on these codes (`arcs`), and its value is the value of the closed
  strand program (`closed`);
* **the slots**: the number of slots of every letter, and isometric frames placing the coordinates of a letter at a
  pair of face labels on the products of its slots (`W`, `W_isom`);
* **the arrays in slot form**: the arrays of the tensors of the list with the operators of the labels inserted (`Ψ`),
  whose labelled evaluation at a face label is the entry there (`face_Ψ`); for every atom, at its left face label, a
  strand program on its slots with kernels from a finite table (`prog`, `prog_tab`), acting on the slots of its input
  and ending on those of its output (`prog_range`, `prog_width`), of homogeneous moves whose caps come before its
  cups (`prog_homog`, `prog_caps`), with a bounded number of moves on a bounded number of slots (`prog_length`,
  `slots_le`), whose kernel, where the labels pass the atom (`law`), is the array read through the frames (`arrays`);
  the array lives on the coordinates at the labels of its paths (`Ψ_fit`, so `Ψ_eq`);
* **the closed program** acts on the empty row and ends on it, by homogeneous moves (`closed_range`, `closed_width`,
  `closed_homog`).

`entriesInternalsAvg` gives these data for the face entries of the averaged typed record evaluation
(`faceEntriesAvg`) of the compiled expression, with the labelled strand data of its atoms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.TypedRecord.Strand SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open Matrix

/-- **The kernel of a move lies in a set of matrices** (no kernel for a crossing). -/
def KernelIn {K : Type} {d : ℕ} (S : Set (Matrix (Fin d) (Fin d) K)) : Move K d → Prop
  | .mat _ A => A ∈ S
  | .cup _ A => A ∈ S
  | .cap _ A => A ∈ S
  | .cross _ => True

/-- **The data of the proof of Lemma 17.27 for face entries.** -/
structure EntriesInternals {q : ℕ} {P : Presentation q} (E : FaceEntries P) where
  /-- The dimension of a slot and the parities of its indices. -/
  sd : ℕ
  [nz : NeZero sd]
  par : Fin sd → ZMod 2
  /-- The finite table of the closed programs. -/
  mT : ℕ
  tab : Fin mT → Matrix (Fin sd) (Fin sd) E.eval.L.K
  /-- The move codes of the closed strand program of the diagram at every input, tuple and face label. -/
  codes : ∀ G : NonemptyConnectedPublicGraphInput, (Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) → E.Λ →
    List (MoveCode mT)
  /-- The program of the entries is the arc program on the codes. -/
  arcs : ∀ G z b, E.faceProgram.run ((G, List.ofFn z), E.eJ b) =
    (strandValueProgram E.eval.L par tab).run (codes G z b)
  /-- Its value is the value of the closed strand program. -/
  closed : ∀ G z b, E.faceProgram.run ((G, List.ofFn z), E.eJ b) =
    Strand.value par (((codes G z b).map MoveCode.decode).map fun μ => μ.1.toMove tab)
  /-- The closed strand program acts on the empty row and ends on it, by homogeneous moves. -/
  closed_range : ∀ G z b, InRange (((codes G z b).map MoveCode.decode).map fun μ => μ.1.toMove tab) 0
  closed_width : ∀ G z b, widthOut (((codes G z b).map MoveCode.decode).map fun μ => μ.1.toMove tab) 0 = 0
  closed_homog : ∀ G z b, ∀ μ ∈ ((codes G z b).map MoveCode.decode).map (fun μ => μ.1.toMove tab),
    ∃ sh, MoveHomog par (μ, sh)
  /-- The number of slots of every letter, the face labels of the coordinates, and the frames. -/
  s : Fin E.n → ℕ
  lab : ∀ x, Fin (E.dim x) → E.Λ × E.Λ
  W : ∀ x (_ _ : E.Λ), Matrix (Fin (strandDim (d := sd) s x)) (Fin (E.dim x)) ℂ
  W_isom : ∀ x l l', (W x l l')ᴴ * W x l l' = diagonal fun t => if lab x t = (l, l') then 1 else 0
  W_lab : ∀ x l l' c t, W x l l' c t ≠ 0 → lab x t = (l, l')
  /-- The arrays, with the operators of the labels inserted. -/
  Ψ : ∀ G (_ : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) (a : E.A), Path E.Λ (E.inp a) → Path E.Λ (E.out a) →
    Matrix (WordIdx E.dim (E.out a)) (WordIdx E.dim (E.inp a)) ℂ
  face_Ψ : ∀ G z b, E.face G z b = lvalB (Ψ G z) (E.pexpr G) (atLabel b, ()) (atLabel b, ())
  /-- An array lives on the coordinates at the labels of its paths. -/
  Ψ_fit : ∀ G z a p q j i, Ψ G z a p q j i ≠ 0 → Fits₀Of lab (E.out a) q j ∧ Fits₀Of lab (E.inp a) p i
  /-- The finite table of the arrays. -/
  tabA : Set (Matrix (Fin sd) (Fin sd) E.eval.L.K)
  tabA_finite : tabA.Finite
  /-- The strand program of an atom at its left face label. -/
  prog : ∀ G (_ : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) (_ : E.A), E.Λ → List (Move E.eval.L.K sd)
  prog_tab : ∀ G z a l, ∀ μ ∈ prog G z a l, KernelIn tabA μ
  prog_range : ∀ G z a l, InRange (prog G z a l) (strandLen s (E.inp a))
  prog_width : ∀ G z a l, widthOut (prog G z a l) (strandLen s (E.inp a)) = strandLen s (E.out a)
  prog_homog : ∀ G z a l, ∀ μ ∈ prog G z a l, ∃ sh, MoveHomog par (μ, sh)
  prog_caps : ∀ G z a l, Section17Slots.CapsFirst (prog G z a l)
  /-- The programs of the atoms have a bounded number of moves, and the words of the atoms a bounded number of
  slots. -/
  progBound : ℕ
  prog_length : ∀ G z a l, (prog G z a l).length ≤ progBound
  slotBound : ℕ
  slots_le : ∀ a : E.A, strandLen s (E.inp a) ≤ slotBound ∧ strandLen s (E.out a) ≤ slotBound
  /-- The face labels passing an atom. -/
  law : ∀ G (_ : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) (a : E.A), Path E.Λ (E.inp a) →
    Option (Path E.Λ (E.out a))
  /-- Every array is the kernel of the program of its atom, read through the frames. -/
  arrays : ∀ G z, ∀ a ∈ PExpr.atoms (E.pexpr G), ∀ (p : Path E.Λ (E.inp a)) (q : Path E.Λ (E.out a)),
    EndsAgree p q →
    (Matrix.of fun y x => if law G z a p = some q then
        kern par (prog G z a (p 0)) (toListS s (E.out a) y) (toListS s (E.inp a) x) else 0).map
          E.eval.L.complexEmbedding * wordFrame W (E.inp a) p =
      wordFrame W (E.out a) q * Ψ G z a p q

attribute [instance] EntriesInternals.nz

open Classical in
/-- **Every array is the kernel of the program of its atom, compressed by the frames**: the frames are isometries on
the coordinates fitting the paths, and the array lives there. -/
theorem EntriesInternals.Ψ_eq {q : ℕ} {P : Presentation q} {E : FaceEntries P} (D : EntriesInternals E)
    (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) (a : E.A)
    (ha : a ∈ PExpr.atoms (E.pexpr G)) (p : Path E.Λ (E.inp a)) (q : Path E.Λ (E.out a)) (hpq : EndsAgree p q) :
    D.Ψ G z a p q = (wordFrame D.W (E.out a) q)ᴴ *
      (Matrix.of fun y x => if D.law G z a p = some q then
        kern D.par (D.prog G z a (p 0)) (toListS D.s (E.out a) y) (toListS D.s (E.inp a) x) else 0).map
          E.eval.L.complexEmbedding * wordFrame D.W (E.inp a) p := by
  rw [Matrix.mul_assoc, D.arrays G z a ha p q hpq, ← Matrix.mul_assoc,
    wordFrame_conj_mul_fits D.lab D.W D.W_isom (E.out a) q]
  ext j i
  rw [Matrix.diagonal_mul]
  by_cases h : D.Ψ G z a p q j i = 0
  · rw [h, mul_zero]
  · rw [if_pos (D.Ψ_fit G z a p q j i h).1, one_mul]

/-- The kernel of the move of a code lies in the range of the table. -/
theorem kernelIn_toMove {K : Type} {d m : ℕ} (T : Fin m → Matrix (Fin d) (Fin d) K) (μ : SMove m) :
    KernelIn (Set.range T) (μ.toMove T) := by
  cases μ <;> simp [SMove.toMove, KernelIn]

end SymPlGH.Paper.Section17
