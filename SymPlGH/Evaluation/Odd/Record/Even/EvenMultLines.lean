module

public import SymPlGH.Evaluation.Odd.Record.MoritaWords

/-!
# Selected words with multiplicities: the lines of every word

Lemma 13.23 (every letter is a partial Morita line between typed reference
algebras), Lemma 14.37 (at the output block `(f(c), c)` the source has the multiplicity
`V^*_(f(b),f(c)) ⊗ Z_b ⊗ V_(bc)`; the physical rails are not lines), with Section 14.

`WordLines` identifies the selected part of `F(Y_u)` for words of line letters, where every letter carries
multiplicity at most one along a partial bijection of blocks. A physical rail carries a multiplicity space at a pair of
blocks, so a word containing rails has several lines at one outer pair. Here every selected word gets its lines with a
multiplicity index at each letter:

* `MoritaLines.MIdx M sw b c`: the multiplicity indices of `sw` at the outer pair `(b, c)`: for each letter, the block
  to its right and a copy of the letter at its pair of blocks;
* `MoritaLines.mline`: the line of a word at an index, the relative tensor product of the identifications of its letters
  at the copies of the index, contracted at the first index of every middle block (as in `WordLines.line_cons`);
* `MultLines M hsize`: the laws of these lines (selected, orthogonal with nonzero norms, spanning the selected part,
  the reference acting on both sides as on the matrix units of the outer blocks).

On words of line letters the indices at a pair of the partial bijection form one point and the lines are those of
`WordLines`; on words with rails they carry the rail multiplicities of Lemma 14.37. The laws are those of Lemma 14.37
with multiplicities.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace MoritaLines

variable (M : MoritaLines R laws)

/-- **The multiplicity indices of a selected word at an outer pair of blocks** `(b, c)`: for every letter, the block
to its right and a copy of the letter at its pair of blocks. -/
def MIdx : SelWord R → Fin M.blocks → Fin M.blocks → Type
  | [], b, c => PLift (b = c)
  | ⟨a, i⟩ :: rest, b, c => Σ c' : Fin M.blocks, Fin (M.mult a i b c') × MIdx rest c' c

/-- The multiplicity indices of a word at a pair form a finite type. -/
@[instance_reducible]
def fintypeMIdx : ∀ (sw : SelWord R) (b c : Fin M.blocks), Fintype (M.MIdx sw b c)
  | [], b, c => by
      unfold MIdx
      exact if h : b = c then Fintype.ofSubsingleton ⟨h⟩ else ⟨∅, fun x => absurd x.down h⟩
  | ⟨a, i⟩ :: rest, b, c => by
      unfold MIdx
      letI := fun c' => fintypeMIdx rest c' c
      infer_instance

/-- The multiplicity indices are finite. -/
instance instFintypeMIdx (sw : SelWord R) (b c : Fin M.blocks) : Fintype (M.MIdx sw b c) :=
  M.fintypeMIdx sw b c

/-- The multiplicity indices of a word at a pair have decidable equality. -/
@[instance_reducible]
def decEqMIdx : ∀ (sw : SelWord R) (b c : Fin M.blocks), DecidableEq (M.MIdx sw b c)
  | [], b, c => by
      unfold MIdx
      exact fun x y => isTrue (by cases x; cases y; rfl)
  | ⟨a, i⟩ :: rest, b, c => by
      unfold MIdx
      letI := fun c' => decEqMIdx rest c' c
      infer_instance

/-- The multiplicity indices have decidable equality. -/
instance instDecEqMIdx (sw : SelWord R) (b c : Fin M.blocks) : DecidableEq (M.MIdx sw b c) :=
  M.decEqMIdx sw b c

variable {M} (hsize : ∀ b, 0 < M.size b)

/-- **The line of a selected word at a multiplicity index** (Lemma 14.37): the empty word is the reference (the
matrix units); a letter in front gives the relative tensor product of its identification at the copy of the index with
the line of the rest, both at the first index of the middle block. -/
def mline : (sw : SelWord R) → (b c : Fin M.blocks) → M.MIdx sw b c → Fin (M.size b) → Fin (M.size c) →
    (sw.Coords → L.K)
  | [], _, c, ι, j, k => fun p => M.unit c (ι.down ▸ j) k p.1
  | ⟨a, i⟩ :: rest, b, c, ⟨c', μ, ι⟩, j, k =>
      relTensor R laws a (M.line a i b c' μ j ⟨0, hsize c'⟩) (mline rest c' c ι ⟨0, hsize c'⟩ k)

end MoritaLines

open Classical in
/-- **Selected words as lines with multiplicities** (Lemmas 14.32 and 14.37): the laws of the lines
`MoritaLines.mline` of every selected word. They are selected at the positions of the word, orthogonal with a nonzero
norm given by the outer pair and the index, span the selected part of `F(Y_u)`, and the reference acts on the left
(on its factor) as on the matrix units of the left block and on the right (through the passage of the word) as on those
of the right block. -/
structure MultLines (M : MoritaLines R laws) (hsize : ∀ b, 0 < M.size b) where
  /-- The norm of the lines of a word at an outer pair and an index. -/
  norm : (sw : SelWord R) → (b c : Fin M.blocks) → M.MIdx sw b c → L.K
  norm_ne : ∀ sw b c ι, norm sw b c ι ≠ 0
  /-- The lines lie in the selected part. -/
  line_sel : ∀ sw b c ι j k, selProj R laws sw *ᵥ M.mline hsize sw b c ι j k = M.mline hsize sw b c ι j k
  /-- Lines at different outer pairs are orthogonal. -/
  line_orth_pair : ∀ (sw : SelWord R) (b c b' c' : Fin M.blocks) (ι : M.MIdx sw b c) (ι' : M.MIdx sw b' c') j k j' k',
    ¬ (b = b' ∧ c = c') → R.inner (M.mline hsize sw b c ι j k) (M.mline hsize sw b' c' ι' j' k') = 0
  /-- At one outer pair the lines are orthogonal with the norm of their index. -/
  line_orth : ∀ (sw : SelWord R) (b c : Fin M.blocks) (ι ι' : M.MIdx sw b c) j k j' k',
    R.inner (M.mline hsize sw b c ι j k) (M.mline hsize sw b c ι' j' k') =
      if ι = ι' ∧ j = j' ∧ k = k' then norm sw b c ι else 0
  /-- The lines span the selected part of `F(Y_u)`. -/
  sel_expand : ∀ (sw : SelWord R) (v : sw.Coords → L.K),
    selProj R laws sw *ᵥ v = ∑ b, ∑ c, ∑ ι : M.MIdx sw b c, ∑ j, ∑ k,
      (R.inner (M.mline hsize sw b c ι j k) v / norm sw b c ι) • M.mline hsize sw b c ι j k
  /-- The reference acts on the left (on its factor) as on the matrix units of the left block. -/
  line_left : ∀ sw b c ι j k b' j' j'',
    (leftMulR (R.regAlgebra laws) (M.unit b' j' j'') ⊗ₖ (1 : Matrix (WordIdx R.letterDim sw.letters)
        (WordIdx R.letterDim sw.letters) L.K)) *ᵥ M.mline hsize sw b c ι j k =
      if h : b' = b then (if (h ▸ j'') = j then M.mline hsize sw b c ι (h ▸ j') k else 0) else 0
  /-- The reference acts on the right through the passage of the word as on the matrix units of the right block. -/
  line_right : ∀ sw b c ι j k c' k' k'',
    passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) sw.letters)
        (M.unit c' k' k'') *ᵥ M.mline hsize sw b c ι j k =
      if h : c' = c then (if (h ▸ k') = k then M.mline hsize sw b c ι j (h ▸ k'') else 0) else 0

end SymPlGH.Evaluation.Odd.Record
