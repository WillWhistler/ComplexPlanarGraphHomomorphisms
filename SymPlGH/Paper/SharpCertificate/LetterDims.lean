module

public import SymPlGH.Even.Direct.Table.TableLetterDims
public import SymPlGH.Decision.Even.Bound.FrameDims

/-!
# The letters of the replay table have dimension at most `q`

The bound `(2q)^2` of `EvenTableLetters.dim_le` counts the colourings of the ports of a key. The true dimension of a
letter is smaller: the coordinates `E.S k` of a key are an isometry onto the range of the projection of its packet,
so their number is at most the number of columns of the chart of the packet (`card_S_le_card_index`). These columns
are, for each kind of key:

* a carry `W`: the reader classes of the squares of the rows, at most `q` of them (`card_fieldReaderClass_le`);
* a bank current, a pad `N_t[a → b]` and a field current: the atoms of the maximal code of the shore, at most `q`
  (`blockCount_le`).

So every letter has dimension at most `q` (`EvenTableLetters.dim_le_self`), a word of `n` letters at most `q^n`
(`EvenTableLetters.prod_dim_le_pow`), and the row string of degree `j` at most `q^(2j+1)`
(`EvenTableLetters.rowStringWord_prod_dim_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope
open scoped BigOperators Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

omit [Nonempty (Fin q)] in
/-- The atoms of the maximal code of the shore L number at most `q`. -/
theorem blockCount_le_left : L.split.blockCount ≤ q :=
  (SymPlGH.Decision.Even.Bound.blockCount_le L).trans_eq (Fintype.card_fin q)

omit [Nonempty (Fin q)] in
/-- The atoms of the maximal code of the shore R number at most `q`. -/
theorem blockCount_le_right : T.split.blockCount ≤ q :=
  (SymPlGH.Decision.Even.Bound.blockCount_le T).trans_eq (Fintype.card_fin q)

variable (D DL DR C) in
/-- **The chart of the packet of every key has at most `q` columns**: the reader classes of the squares for a carry,
the atoms of the maximal code of its shore for a bank current, a pad and a field current. -/
theorem card_index_le : ∀ k : EntranceTableKey D period phasePeriod DL DR,
    Fintype.card (entranceTableSegment D DL DR C k).Index ≤ q
  | .inl (.inl _) => by
      change Fintype.card (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2))
        ≤ q
      convert SymPlGH.Decision.Even.Bound.card_fieldReaderClass_le
        (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2) using 1
      exact (Fintype.card_fin q).symm
  | .inl (.inr (.inl _)) => (Fintype.card_fin _).trans_le blockCount_le_left
  | .inl (.inr (.inr _)) => (Fintype.card_fin _).trans_le blockCount_le_right
  | .inr (.inl (false, _, _)) => (Fintype.card_fin _).trans_le blockCount_le_left
  | .inr (.inl (true, _, _)) => (Fintype.card_fin _).trans_le blockCount_le_right
  | .inr (.inr (.inl _)) => (Fintype.card_fin _).trans_le blockCount_le_left
  | .inr (.inr (.inr _)) => (Fintype.card_fin _).trans_le blockCount_le_right

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The coordinates of a key are at most the columns of the chart of its packet**: they are an isometry onto the
range of the projection `chart * chartᴴ`. -/
theorem card_S_le_card_index (k : EntranceTableKey D period phasePeriod DL DR) :
    Fintype.card (E.S k) ≤ Fintype.card (entranceTableSegment D DL DR C k).Index := by
  classical
  set A := (entranceTableSegment D DL DR C k).packet.cut.chart
  have h1 : ((E.J k)ᴴ * E.J k).rank = Fintype.card (E.S k) := by rw [E.iso k, Matrix.rank_one]
  have h2 : ((E.J k)ᴴ * E.J k).rank ≤ (E.J k).rank := Matrix.rank_mul_le_right _ _
  have h3 : E.J k = A * (Aᴴ * E.J k) := by
    rw [← Matrix.mul_assoc, ← E.range k, Matrix.mul_assoc, E.iso k, Matrix.mul_one]
  have h4 : (E.J k).rank ≤ A.rank := by
    rw [h3]
    exact Matrix.rank_mul_le_left _ _
  have h5 : A.rank ≤ Fintype.card (entranceTableSegment D DL DR C k).Index := Matrix.rank_le_card_width _
  omega

/-- **The coordinates of every key number at most `q`.** -/
theorem card_S_le_self (k : EntranceTableKey D period phasePeriod DL DR) : Fintype.card (E.S k) ≤ q :=
  (E.card_S_le_card_index k).trans (card_index_le D DL DR C k)

/-- **Every letter of the replay table has dimension at most `q`**: a carry `W` at most the number of square classes,
a bank current, a pad or a field current at most the number of atoms of the maximal code of its shore. -/
theorem dim_le_self (x : ℕ) : E.dim x ≤ q := by
  set k := keyAt (tableLetterIndex D DL DR) (defaultKey D DL DR C) x
  have hdim : E.dim x = Fintype.card (E.S k) := by
    rw [Fintype.card_congr (E.eX k), Fintype.card_fin]
    rfl
  rw [hdim]
  exact E.card_S_le_self k

/-- **The letter of a key has dimension at most `q`.** -/
theorem dim_key_le (k : EntranceTableKey D period phasePeriod DL DR) : E.dim (tableLetterIndex D DL DR k) ≤ q :=
  E.dim_le_self _

/-- **A word of `n` letters has dimension at most `q^n`.** -/
theorem prod_dim_le_pow : ∀ W : Word, (W.map fun a => E.dim a.1).prod ≤ q ^ W.length
  | [] => le_rfl
  | a :: W => by
      rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ, Nat.mul_comm (q ^ W.length)]
      exact Nat.mul_le_mul (E.dim_le_self a.1) (prod_dim_le_pow W)

variable (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

/-- **The row string of degree `j` has dimension at most `q^(2j+1)`.** -/
theorem rowStringWord_prod_dim_le (j : ℕ) :
    ((rowStringWord D DL DR C divides twoPower j).map fun a => E.dim a.1).prod ≤ q ^ (2 * j + 1) := by
  rw [← length_rowStringWord D DL DR C divides twoPower j]
  exact E.prod_dim_le_pow _

end EvenTableLetters

end SymPlGH.Record.Direct
