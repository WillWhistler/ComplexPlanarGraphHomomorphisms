module

public import SymPlGH.Evaluation.Odd.Record.MoritaLines
public import SymPlGH.Evaluation.Odd.Record.TermRight

/-!
# Selected words as partial Morita lines

Lemma 13.23 (ordered relative tensor products of partial Morita lines are partial Morita lines),
Lemma 13.19 (a word is passed by successive passages; the tensorator is unitary on the balanced range), Section 14
(the partial bijections of the words at their positions).

A selected word is a list of letters with a reader slot at each (`SelWord`). Its letters are read
by the transported readers (`selProj`): the reader of the first letter on its factor, then the
selection of the rest after passing the reference past the first letter. `WordLines M` records, for
every selected word of line letters and pair of blocks, the identification of the selected part of
`F(Y_u)` at the pair with `M_(n_b × n_c)`: vectors on which the reference acts on the left as on the
matrix units of the left block and on the right (through the passage of the word) as on those of the
right block, orthogonal with nonzero norms on the pairs of the partial bijection of the word and
zero elsewhere, spanning the selected part, and multiplicative over concatenation through the
relative tensor product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- A selected word: letters with a reader slot each. -/
abbrev SelWord (R : RecordDatum L) := List (Σ a : Fin R.letters, Fin (R.readerCount a))

namespace SelWord

/-- The letters of a selected word. -/
abbrev letters (sw : SelWord R) : List (Fin R.letters) := sw.map Sigma.fst

/-- The coordinates of `F(Y_u) = R ⊗ Y_u`. -/
abbrev Coords (sw : SelWord R) := R.Reg × WordIdx R.letterDim sw.letters

end SelWord

variable (R) (laws)

/-- **The transported readers of a selected word** on `F(Y_u)`: the reader of the first letter on
its factor, and the selection of the rest on `F(Y_w)` after passing the reference past the first
letter. -/
def selProj : (sw : SelWord R) → Matrix sw.Coords sw.Coords L.K
  | [] => 1
  | ⟨a,i⟩ :: rest =>
      (Matrix.of fun (p q : R.Reg × (Fin (R.letterDim a) × WordIdx R.letterDim (SelWord.letters rest))) =>
          R.reader a i (p.1,p.2.1) (q.1,q.2.1) * if p.2.2 = q.2.2 then 1 else 0) *
        (passFirstInv (R.refPassage laws a) (WordIdx R.letterDim (SelWord.letters rest)) *
          onSecond (Fin (R.letterDim a)) (selProj rest) *
          passFirst (R.refPassage laws a) (WordIdx R.letterDim (SelWord.letters rest)))

/-- The relative tensor product of a vector of `F(Y_a)` and one of `F(Y_w)` in `F(Y_a Y_w)`:
`(v ⊗ v')(p, (y, y')) = ∑_t (v · e_t)(p, y) v'(t, y')`, the right action of the reference
coordinate `e_t` on `v` through the passage. -/
def relTensor (a : Fin R.letters) {W : Type} [Fintype W] (v : R.Reg × Fin (R.letterDim a) → L.K)
    (v' : R.Reg × W → L.K) : R.Reg × (Fin (R.letterDim a) × W) → L.K :=
  fun p => ∑ t, (passRightAct (R.regAlgebra laws) (R.refPassage laws a) (Pi.single t 1) *ᵥ v) (p.1,p.2.1) *
    v' (t,p.2.2)

variable {R} {laws}

/-- The composite partial bijection of a selected word of line letters, from the right block. -/
def MoritaLines.leftOf (M : MoritaLines R laws) : SelWord R → Fin M.blocks → Option (Fin M.blocks)
  | [], c => some c
  | ⟨a,i⟩ :: rest, c => (M.leftOf rest c).bind fun c' =>
      by classical exact if h : ∃ b, 0 < M.mult a i b c' then some (Classical.choose h) else none

/-- **Selected words of line letters as partial Morita lines** (Lemma 13.23): identifications of
the selected parts of the words at the pairs of their partial bijections. -/
structure WordLines (M : MoritaLines R laws) where
  line : (sw : SelWord R) → (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → (sw.Coords → L.K)
  norm : SelWord R → Fin M.blocks → L.K
  /-- Off the partial bijection the identifications vanish. -/
  line_off : ∀ sw b c j k, M.leftOf sw c ≠ some b → line sw b c j k = 0
  norm_ne : ∀ sw b c, (∀ s ∈ sw, M.isLine s.1) → M.leftOf sw c = some b → norm sw c ≠ 0
  /-- The identifications lie in the selected part. -/
  line_sel : ∀ sw b c j k, selProj R laws sw *ᵥ line sw b c j k = line sw b c j k
  /-- The reference acts on the left (on its factor) as on the matrix units of the left block. -/
  line_left : ∀ sw b c j k b' j' j'',
    (leftMulR (R.regAlgebra laws) (M.unit b' j' j'') ⊗ₖ (1 : Matrix (WordIdx R.letterDim sw.letters)
        (WordIdx R.letterDim sw.letters) L.K)) *ᵥ line sw b c j k =
      if h : b' = b then (if (h ▸ j'') = j then line sw b c (h ▸ j') k else 0) else 0
  /-- The reference acts on the right through the passage of the word as on the matrix units of the
  right block. -/
  line_right : ∀ sw b c j k c' k' k'',
    passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) sw.letters)
        (M.unit c' k' k'') *ᵥ line sw b c j k =
      if h : c' = c then (if (h ▸ k') = k then line sw b c j (h ▸ k'') else 0) else 0
  /-- The identifications are orthogonal, with the norm of the word at the right block on the pairs of
  the partial bijection. -/
  line_orth : ∀ sw b c j k b' c' j' k',
    R.inner (line sw b c j k) (line sw b' c' j' k') =
      if h : b = b' ∧ c = c' then
        (if (h.1 ▸ j) = j' ∧ (h.2 ▸ k) = k' ∧ M.leftOf sw c = some b then norm sw c else 0) else 0
  /-- On words of line letters the identifications span the selected part. -/
  sel_expand : ∀ sw, (∀ s ∈ sw, M.isLine s.1) → ∀ v : sw.Coords → L.K,
    selProj R laws sw *ᵥ v = ∑ b, ∑ c, ∑ j, ∑ k, (R.inner (line sw b c j k) v / norm sw c) • line sw b c j k
  /-- The empty word is the reference: the matrix units. -/
  line_nil : ∀ b c j k, line [] b c j k =
    if h : b = c then (fun p => M.unit c (h ▸ j) k p.1) else (fun _ => 0)
  /-- One more line letter in front: the relative tensor product with the identification of the
  letter at its copy and the first index of the middle block. -/
  line_cons : ∀ a i rest b c j k (c' : Fin M.blocks) (_line : M.isLine a) (_mid : M.leftOf rest c = some c')
      (hc : 0 < M.size c') (μ : Fin (M.mult a i b c')),
    line (⟨a,i⟩ :: rest) b c j k =
      relTensor R laws a (M.line a i b c' μ j ⟨0,hc⟩) (line rest c' c ⟨0,hc⟩ k)

end SymPlGH.Evaluation.Odd.Record
