module

public import SymPlGH.Even.Direct.Table.TableTransfer
public import SymPlGH.Even.Direct.PacketBlocks
public import SymPlGH.Even.Direct.EntranceRechart

/-!
# Code passages through the letters of the replay table

Lemma 14.24: every letter `X` carries actual unitary
passages `h^X_c: D_c ⊗ X → X ⊗ D_c` of the codes of the family, natural for the COPY of the
code. Read in the coordinates of the letter and of the code, such a passage is a magic array of
blocks indexed by the code colours (Section 13: a passage natural for the COPY of `D_c` has
orthogonal projections as blocks, with rows and columns resolutions of the identity).

* `CodeLetterRead`: a code passage through a letter in complex coordinates: an operator whose
  blocks are a magic array, and a placed crossing of the code word and the letter word whose
  table, compressed by the two charts, is a nonzero field multiple of the operator.
* `CodeLetterRead.rechart`: the same passage read in other coordinates of the letter.
* `codeEntry`, `numberedCodeEntry`: the blocks over an overfield `K'` of the field of the datum,
  read from the placed crossing by coordinates of the letter and of the code in `K'`.
* `magic_numberedCodeEntry`: these blocks satisfy `MagicBlocks`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

section Complex

variable {l r n b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {X Y D : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D]

/-- **A code passage through a letter** (for Lemma 14.24): the letter has the isometric chart `chart`
on its physical word `u` with currents `p`; the code has the isometric chart `J` on its physical
word `codeWord` with currents `codeCurrent`. The passage `D ⊗ X → X ⊗ D` is an operator whose
blocks (indexed by the code colours) form a magic array, and a placed crossing of the code word
over the letter word reads it up to a nonzero field scale. -/
structure CodeLetterRead (R : ResiduePalette P) (embed : P.field.K →+* ℂ) (u : Fin n → Bool)
    (p : Fin n → R.PortCurrent) (chart : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ) (codeWord : Fin b → Bool)
    (codeCurrent : Fin b → R.PortCurrent) (J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ) where
  operator : Matrix (X × D) (D × X) ℂ
  blocks : CheckerboardBlockProjections operator
  placed : MarkedRectangularOperator R (Fin.append codeWord u) (Fin.append u codeWord)
    (Fin.append codeCurrent p) (Fin.append p codeCurrent)
  scale : P.field.Kˣ
  read : placed.table.map embed = embed (scale : P.field.K) •
    (orderedProductChart chart J * operator * (orderedProductChart J chart)ᴴ)

variable {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {chart : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ}
  {codeWord : Fin b → Bool} {codeCurrent : Fin b → R.PortCurrent} {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ}

/-- **The same code passage in other coordinates of the letter**: an isometry `K` with the range
projection of `chart` reads the same placed crossing; the operator is transported by `Kᴴ chart`. -/
def CodeLetterRead.rechart (W : CodeLetterRead R embed u p chart codeWord codeCurrent J)
    (chartIso : chartᴴ * chart = 1) (K : Matrix (Fin n → Fin l ⊕ Fin r) Y ℂ) (iso : Kᴴ * K = 1)
    (range : K * Kᴴ = chart * chartᴴ) : CodeLetterRead R embed u p K codeWord codeCurrent J where
  operator := transportCodePassage (Kᴴ * chart) W.operator
  blocks := by
    have cIso : (Kᴴ * chart)ᴴ * (Kᴴ * chart) = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc K,
        range, Matrix.mul_assoc, chartIso, Matrix.mul_one, chartIso]
    have cCoiso : (Kᴴ * chart) * (Kᴴ * chart)ᴴ = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc chart,
        ← range, Matrix.mul_assoc, iso, Matrix.mul_one, iso]
    exact W.blocks.transport_unitary _ cIso cCoiso
  placed := W.placed
  scale := W.scale
  read := by
    rw [W.read]
    congr 1
    have back : K * (Kᴴ * chart) = chart := by
      rw [← Matrix.mul_assoc, range, Matrix.mul_assoc, chartIso, Matrix.mul_one]
    change _ = orderedProductChart K J * (((Kᴴ * chart) ⊗ₖ (1 : Matrix D D ℂ)) * W.operator *
      ((1 : Matrix D D ℂ) ⊗ₖ (Kᴴ * chart)ᴴ)) * (orderedProductChart J K)ᴴ
    have left := orderedProductChart_mul_kronecker K J (Kᴴ * chart) (1 : Matrix D D ℂ)
    have right := orderedProductChart_mul_kronecker J K (1 : Matrix D D ℂ) (Kᴴ * chart)
    rw [back, Matrix.mul_one] at left right
    have right' := congrArg Matrix.conjTranspose right
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at right'
    rw [← right', ← left]
    simp only [Matrix.mul_assoc]

/-- **The entries of a code passage** (Lemma 14.24): the block `(j, i)` at `(a, c)` is the
compression of the placed crossing by the two charts, divided by the field scale; the code enters
with colour `i` before the letter and leaves with colour `j` after it. -/
theorem CodeLetterRead.operator_apply (W : CodeLetterRead R embed u p chart codeWord codeCurrent J)
    (chartIso : chartᴴ * chart = 1) (codeIso : Jᴴ * J = 1) (a c : X) (j i : D) :
    W.operator (a, j) (i, c) = (embed (W.scale : P.field.K))⁻¹ *
      ∑ y : Fin n → Fin l ⊕ Fin r, ∑ y' : Fin b → Fin l ⊕ Fin r, ∑ z' : Fin b → Fin l ⊕ Fin r,
        ∑ z : Fin n → Fin l ⊕ Fin r, star (chart y a) * star (J y' j) *
          embed (W.placed.table (Fin.append y y') (Fin.append z' z)) * J z' i * chart z c := by
  have iso1 := orderedProductChart_isometry chart J chartIso codeIso
  have iso2 := orderedProductChart_isometry J chart codeIso chartIso
  have hc : embed (W.scale : P.field.K) ≠ 0 := (map_ne_zero embed).2 W.scale.ne_zero
  have key : (orderedProductChart chart J)ᴴ * W.placed.table.map embed * orderedProductChart J chart =
      embed (W.scale : P.field.K) • W.operator := by
    rw [W.read, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc _ = ((orderedProductChart chart J)ᴴ * orderedProductChart chart J) * W.operator *
          ((orderedProductChart J chart)ᴴ * orderedProductChart J chart) := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [iso1, iso2, Matrix.one_mul, Matrix.mul_one]
  have e := congrFun (congrFun key (a, j)) (i, c)
  rw [Matrix.smul_apply, smul_eq_mul] at e
  rw [eq_inv_mul_iff_mul_eq₀ hc, ← e]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [← (Fin.appendEquiv n b).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  rw [← (Fin.appendEquiv b n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun z _ => ?_
  have e1 : (Fin.appendEquiv n b).symm (Fin.append y y') = (y, y') :=
    (Fin.appendEquiv n b).symm_apply_apply (y, y')
  have e2 : (Fin.appendEquiv b n).symm (Fin.append z' z) = (z', z) :=
    (Fin.appendEquiv b n).symm_apply_apply (z', z)
  have a1 : (Fin.appendEquiv n b) (y, y') = Fin.append y y' := rfl
  have a2 : (Fin.appendEquiv b n) (z', z) = Fin.append z' z := rfl
  simp only [a1, a2, orderedProductChart, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, e1, e2,
    star_mul', id]
  ring

/-- **A paid crossing of a code cut over a letter cut is a code passage** (for Lemma 14.24): a paid map
from the code cut followed by the letter cut to the letter cut followed by the code cut, whose
operator is a magic array; the two gauges cancel in the multiplier. -/
def CodeLetterRead.ofPaid {Z : Type} [Fintype Z] [DecidableEq Z] {codeWord : Fin b → Bool}
    {codeCurrent : Fin b → R.PortCurrent} (A : NativePacketCut R embed u p X)
    (Q : NativePacketCut R embed codeWord codeCurrent Z) {f : Matrix (X × Z) (Z × X) ℂ}
    (paid : (Q.tensor A).PaidMap (A.tensor Q) f) (blocks : CheckerboardBlockProjections f) :
    CodeLetterRead R embed u p A.chart codeWord codeCurrent Q.chart where
  operator := f
  blocks := blocks
  placed := paid.placed
  scale := paid.scale
  read := by
    rw [paid.read]
    congr 1
    unfold NativePacketCut.multiplier
    change embed (paid.scale : P.field.K) * (((A.gauge * Q.gauge) / (Q.gauge * A.gauge) : ℂˣ) : ℂ) = _
    rw [mul_comm A.gauge Q.gauge, div_self', Units.val_one, mul_one]

end Complex

section Field

variable {l r n b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {K' : Type} [Field K'] [StarRing K'] {φ : K' →+* ℂ} (ι : P.field.K →+* K')
  {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {chart : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ}
  {codeWord : Fin b → Bool} {codeCurrent : Fin b → R.PortCurrent} {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ}

/-- **A code passage entry over a field** (Theorem 14.1 and Lemma 14.24): the compression of the placed
crossing, read in `K'` through `ι`, by coordinates `E` of the letter and `Ec` of the code in
`K'`, divided by the field scale. -/
def codeEntry (W : CodeLetterRead R embed u p chart codeWord codeCurrent J)
    (E : X → (Fin n → Fin l ⊕ Fin r) → K') (Ec : D → (Fin b → Fin l ⊕ Fin r) → K') (j i : D) (a c : X) : K' :=
  (ι W.scale)⁻¹ * ∑ y : Fin n → Fin l ⊕ Fin r, ∑ y' : Fin b → Fin l ⊕ Fin r, ∑ z' : Fin b → Fin l ⊕ Fin r,
    ∑ z : Fin n → Fin l ⊕ Fin r, star (E a y) * star (Ec j y') *
      ι (W.placed.table (Fin.append y y') (Fin.append z' z)) * Ec i z' * E c z

/-- Under an embedding compatible with `ι`, a code entry maps to the matching operator entry. -/
theorem map_codeEntry (starMap : ∀ z, φ (star z) = star (φ z)) (hι : ∀ z, φ (ι z) = embed z)
    (W : CodeLetterRead R embed u p chart codeWord codeCurrent J)
    (chartIso : chartᴴ * chart = 1) (codeIso : Jᴴ * J = 1)
    (E : X → (Fin n → Fin l ⊕ Fin r) → K') (read : ∀ a y, φ (E a y) = chart y a)
    (Ec : D → (Fin b → Fin l ⊕ Fin r) → K') (readCode : ∀ k y, φ (Ec k y) = J y k)
    (j i : D) (a c : X) : φ (codeEntry ι W E Ec j i a c) = W.operator (a, j) (i, c) := by
  rw [W.operator_apply chartIso codeIso, codeEntry]
  simp only [map_mul, map_inv₀, map_sum, starMap, read, readCode, hι]

/-- The code passage entries numbered as table blocks (zero outside the ranges). -/
def numberedCodeEntry {d m : ℕ} (eX : X ≃ Fin d) (eD : D ≃ Fin m)
    (W : CodeLetterRead R embed u p chart codeWord codeCurrent J)
    (E : X → (Fin n → Fin l ⊕ Fin r) → K') (Ec : D → (Fin b → Fin l ⊕ Fin r) → K') (j i a c : ℕ) : K' :=
  if h : a < d ∧ c < d ∧ j < m ∧ i < m then
    codeEntry ι W E Ec (eD.symm ⟨j, h.2.2.1⟩) (eD.symm ⟨i, h.2.2.2⟩) (eX.symm ⟨a, h.1⟩) (eX.symm ⟨c, h.2.1⟩)
  else 0

/-- Under an embedding compatible with `ι`, a numbered code entry maps to the matching block of the
reindexed operator. -/
theorem map_numberedCodeEntry (starMap : ∀ z, φ (star z) = star (φ z)) (hι : ∀ z, φ (ι z) = embed z)
    {d m : ℕ} (eX : X ≃ Fin d) (eD : D ≃ Fin m) (W : CodeLetterRead R embed u p chart codeWord codeCurrent J)
    (chartIso : chartᴴ * chart = 1) (codeIso : Jᴴ * J = 1)
    (E : X → (Fin n → Fin l ⊕ Fin r) → K') (read : ∀ a y, φ (E a y) = chart y a)
    (Ec : D → (Fin b → Fin l ⊕ Fin r) → K') (readCode : ∀ k y, φ (Ec k y) = J y k) (j i a c : ℕ) :
    φ (numberedCodeEntry ι eX eD W E Ec j i a c) = natBlock (reindexPassage eX eD W.operator) j i a c := by
  unfold numberedCodeEntry natBlock
  split_ifs with h
  · rw [map_codeEntry ι starMap hι W chartIso codeIso E read Ec readCode]
    rfl
  · exact map_zero φ

/-- **The magic laws of a code passage over the field** (Lemma 14.24). -/
theorem magic_numberedCodeEntry (starMap : ∀ z, φ (star z) = star (φ z)) (hι : ∀ z, φ (ι z) = embed z)
    {d m : ℕ} (eX : X ≃ Fin d) (eD : D ≃ Fin m) (W : CodeLetterRead R embed u p chart codeWord codeCurrent J)
    (chartIso : chartᴴ * chart = 1) (codeIso : Jᴴ * J = 1)
    (E : X → (Fin n → Fin l ⊕ Fin r) → K') (read : ∀ a y, φ (E a y) = chart y a)
    (Ec : D → (Fin b → Fin l ⊕ Fin r) → K') (readCode : ∀ k y, φ (Ec k y) = J y k) :
    MagicBlocks (fun _ => d) [0] m (fun _ => numberedCodeEntry ι eX eD W E Ec) := by
  apply MagicBlocks.of_map (φ := φ) φ.injective starMap
  have M := magicBlocks_of_passages (dim := fun _ => d) (letters := [0]) eD (fun _ => X)
    (fun _ => eX) (fun _ => W.operator) (fun _ _ => W.blocks)
  convert M using 1
  funext x j i a c
  exact map_numberedCodeEntry ι starMap hι eX eD W chartIso codeIso E read Ec readCode j i a c

end Field

end SymPlGH.Record.Direct
