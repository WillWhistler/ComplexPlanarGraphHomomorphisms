module

public import SymPlGH.Paper.Section17EntriesData
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyQParts
public import SymPlGH.Paper.Section17SlotFormStrands

/-!
# Lemma 17.27 for Clifford summands: the data of the proof

For face entries `E` (the entries `F_b(z)` at the face labels and the record entry `F(z)`, their mean) the data of the
proof of Lemma 17.27 when the summands are Clifford summands (`EntriesInternalsQ`):

* **the slots and the bits**: every coordinate of a letter that the arrays use is a coordinate of its matrix slots,
  `s x` strands of dimension `sd`, and a bit word (`sp`); these coordinates embed into the coordinates of the letter
  (`emb`), and the blocks of the face entries are read through the frames of this embedding;
* **the closed diagram with the face labels of its regions**: a labelled closed expression (`lexpr`) whose atoms are
  the tensors of the list with the labels around them (`forget`); at an outer face label `b` each atom has the label
  path of the face labels propagated from `b` (`pathIn`, `law`), its array there (`loc`) is its block at these face
  labels read through the frames (`loc_blk`), and the entry `F_b(z)` is the value of the expression with these arrays
  (`face_loc`);
* **the arrays of Clifford summands**: each array is a sum over the twist `τ` of a matrix part on the strands times a
  bit part (`loc_split`); at all bits the bit part is a fixed number, zero or a power of `i`, times the weight
  `i^{τ k}` of a code `k` (`Bt_phase`); the weighted matrix part of code `k` is the kernel of a strand program
  (`prog_kern`), with kernels from a finite table (`prog_tab`), at most `progBound` moves (`prog_length`), acting on
  the slots of the words of the atom (`prog_range`, `prog_width`) by homogeneous moves (`prog_homog`), all its caps
  before all its cups (`prog_caps`);
* **the program on slots, carried out on arcs, and the phase sum**: the program of the entries computes `F_b(z)` as a
  number `phase`, one sum of a quadratic phase over the solutions of the bit equations (`phase_sum`,
  `IsQPhaseSum`), times the value of the closed strand program of move codes over the table (`closed`), a valid program of homogeneous moves (`closed_range`, `closed_width`, `closed_homog`); the words of
  the atoms have boundedly many strands (`slots_le`).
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
open SymPlGH.Core (fourthPhase BooleanModFourQuadratic)
open SymPlGH.Algorithm.Pfaffian (BoolParityRow)
open LinearMap (BilinForm)

open Classical in
/-- **The phase sum of a closed expression**: zero, or a fixed fourth root of `1` times one sum of `ι^{Q(x)}` over the
solutions `x` of a list of rows of linear equations over `𝔽₂`, with `Q` a quadratic function with values in `ℤ/4`. -/
def IsQPhaseSum {K : Type} [CommRing K] (ι : K) (c : K) : Prop :=
  c = 0 ∨ ∃ (w : ℕ) (rows : List BoolParityRow) (C : BilinForm (ZMod 2) (Fin w → ZMod 2))
    (Q : BooleanModFourQuadratic C) (k : ZMod 4),
    c = (∑ x ∈ Finset.univ.filter (fun x => ∀ row ∈ rows, SymPlGH.Evaluation.Ordinary.RowHolds w row x), fourthPhase ι (Q x)) *
      fourthPhase ι k

/-- **The image of a phase sum under a ring homomorphism is a phase sum.** -/
theorem IsQPhaseSum.map {K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') {ι c : K} (h : IsQPhaseSum ι c) :
    IsQPhaseSum (f ι) (f c) := by
  rcases h with rfl | ⟨w, rows, C, Q, k, rfl⟩
  · exact Or.inl (map_zero f)
  · refine Or.inr ⟨w, rows, C, Q, k, ?_⟩
    simp only [map_mul, map_sum, fourthPhase, map_pow]

/-- **The data of the proof of Lemma 17.27 for face entries of Clifford summands.** -/
structure EntriesInternalsQ {q : ℕ} {P : Presentation q} (E : FaceEntries P) where
  /-- The dimension of a strand and the parities of its indices. -/
  sd : ℕ
  [nz : NeZero sd]
  par : Fin sd → ZMod 2
  /-- The finite table of matrices on one strand. -/
  mT : ℕ
  tab : Fin mT → Matrix (Fin sd) (Fin sd) E.eval.L.K
  /-- A square root of `-1`. -/
  ι : E.eval.L.K
  hι : ι ^ 2 = -1
  /-- The strands and the bits of the coordinates of the letters. -/
  s : Fin E.n → ℕ
  dQ : Fin E.n → ℕ
  nb : Fin E.n → ℕ
  μ : ∀ G (_ : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) (_ : E.Λ), Fin E.n → ℕ
  bx : ∀ G z b x, Fin (μ G z b x) ≃ (Fin (nb x) → ZMod 2)
  sp : ∀ G z b x, Fin (dQ x) ≃ Fin (strandDim (d := sd) s x) × Fin (μ G z b x)
  /-- The coordinates of the strands and the bits among those of the letters. -/
  emb : ∀ x, Fin (dQ x) → Fin (E.dim x)
  emb_inj : ∀ x, Function.Injective (emb x)
  /-- The labelled closed diagram. -/
  LA : Type
  forget : LA → E.A
  lexpr : ∀ G : NonemptyConnectedPublicGraphInput,
    PExpr LA (fun c => E.inp (forget c)) (fun c => E.out (forget c)) [] []
  /-- The face labels around the atoms, propagated from an outer face label. -/
  pathIn : ∀ G (_ : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) (_ : E.Λ) (c : LA), Path E.Λ (E.inp (forget c))
  law : ∀ G (_ : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) (c : LA), Path E.Λ (E.inp (forget c)) →
    Option (Path E.Λ (E.out (forget c)))
  /-- The arrays of the atoms at the face labels around them. -/
  loc : ∀ G (_ : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) (_ : E.Λ) (c : LA),
    Matrix (WordIdx dQ (E.out (forget c))) (WordIdx dQ (E.inp (forget c))) E.eval.L.K
  /-- The entry at a face label is the value of the closed diagram with its arrays there. -/
  face_loc : ∀ G z b, E.face G z b = E.eval.L.complexEmbedding (PExpr.value dQ (loc G z b) (lexpr G) () ())
  /-- An array is the block of its atom at the face labels around it, read through the frames. -/
  loc_blk : ∀ G z b (c : LA) (p' : Path E.Λ (E.out (forget c))), law G z c (pathIn G z b c) = some p' →
    (E.blk G z (forget c) (pathIn G z b c) p').map E.κ *
        wordFrame (embFrame (K := ℂ) (Λ := E.Λ) emb) (E.inp (forget c)) (pathIn G z b c) =
      wordFrame (embFrame (K := ℂ) (Λ := E.Λ) emb) (E.out (forget c)) p' *
        (loc G z b c).map E.eval.L.complexEmbedding
  /-- The array vanishes where the face labels do not pass the atom. -/
  loc_none : ∀ G z b (c : LA), law G z c (pathIn G z b c) = none → loc G z b c = 0
  /-- The matrix parts and the bit parts of the arrays. -/
  M₀ : ∀ G (_ : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) (_ : E.Λ) (c : LA), Fin 2 →
    Matrix (WordIdx (strandDim (d := sd) s) (E.out (forget c))) (WordIdx (strandDim (d := sd) s) (E.inp (forget c)))
      E.eval.L.K
  Bt : ∀ G (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) (b : E.Λ) (c : LA), Fin 2 →
    Matrix (WordIdx (μ G z b) (E.out (forget c))) (WordIdx (μ G z b) (E.inp (forget c))) E.eval.L.K
  loc_split : ∀ G z b, ∀ c ∈ PExpr.atoms (lexpr G),
    loc G z b c = ∑ τ, krW (sp G z b) (M₀ G z b c τ) (Bt G z b c τ)
  /-- At all bits the bit part is a fixed number, zero or a power of `ι`, times the weight of a code. -/
  Bt_phase : ∀ G z b, ∀ c ∈ PExpr.atoms (lexpr G), ∀ o i, ∃ e : Option (ZMod 4), ∃ k : ZMod 4, ∀ τ,
    Bt G z b c τ o i = e.elim 0 (fourthPhase ι) * qWeight ι k τ
  /-- The strand programs of the weighted matrix parts. -/
  prog : ∀ G (_ : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) (_ : E.Λ) (_ : LA) (_ : ZMod 4),
    List (Move E.eval.L.K sd)
  prog_kern : ∀ G z b, ∀ c ∈ PExpr.atoms (lexpr G), ∀ k y w,
    (∑ τ, qWeight ι k τ • M₀ G z b c τ) y w =
      kern par (prog G z b c k) (toListS s (E.out (forget c)) y) (toListS s (E.inp (forget c)) w)
  prog_tab : ∀ G z b, ∀ c ∈ PExpr.atoms (lexpr G), ∀ k, ∀ m ∈ prog G z b c k, KernelIn (Set.range tab) m
  progBound : ℕ
  prog_length : ∀ G z b, ∀ c ∈ PExpr.atoms (lexpr G), ∀ k, (prog G z b c k).length ≤ progBound
  prog_range : ∀ G z b, ∀ c ∈ PExpr.atoms (lexpr G), ∀ k, InRange (prog G z b c k) (strandLen s (E.inp (forget c)))
  prog_width : ∀ G z b, ∀ c ∈ PExpr.atoms (lexpr G), ∀ k,
    widthOut (prog G z b c k) (strandLen s (E.inp (forget c))) = strandLen s (E.out (forget c))
  prog_homog : ∀ G z b, ∀ c ∈ PExpr.atoms (lexpr G), ∀ k, ∀ m ∈ prog G z b c k, ∃ sh, MoveHomog par (m, sh)
  prog_caps : ∀ G z b, ∀ c ∈ PExpr.atoms (lexpr G), ∀ k, SymPlGH.Paper.Section17Slots.CapsFirst (prog G z b c k)
  /-- A bound on the numbers of strands of the words of the atoms. -/
  slotBound : ℕ
  slots_le : ∀ c : LA, strandLen s (E.inp (forget c)) ≤ slotBound ∧ strandLen s (E.out (forget c)) ≤ slotBound
  /-- The phase sum and the move codes of the closed strand program at every input, tuple and face label. -/
  phase : ∀ G (_ : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) (_ : E.Λ), E.eval.L.K
  phase_sum : ∀ G z b, IsQPhaseSum (E.eval.L.complexEmbedding ι) (E.eval.L.complexEmbedding (phase G z b))
  codes : ∀ G (_ : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) (_ : E.Λ), List (MoveCode mT)
  /-- Its value is the phase sum times the value of the closed strand program. -/
  closed : ∀ G z b, E.faceProgram.run ((G, List.ofFn z), E.eJ b) =
    phase G z b * Strand.value par (((codes G z b).map MoveCode.decode).map fun μ => μ.1.toMove tab)
  /-- The closed strand program acts on the empty row, ends on it, and has homogeneous moves. -/
  closed_range : ∀ G z b, InRange (((codes G z b).map MoveCode.decode).map fun μ => μ.1.toMove tab) 0
  closed_width : ∀ G z b, widthOut (((codes G z b).map MoveCode.decode).map fun μ => μ.1.toMove tab) 0 = 0
  closed_homog : ∀ G z b, ∀ μ ∈ codes G z b, MoveHomog par ((MoveCode.decode μ).1.toMove tab, (MoveCode.decode μ).2)

attribute [instance] EntriesInternalsQ.nz

end SymPlGH.Paper.Section17
