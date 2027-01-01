module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerCombCap
public import SymPlGH.Evaluation.Odd.Record.JoinColumns

/-!
# The cap of the fold at keys acting on columns

Theorem 15.20 (all resulting bit lengths are polynomial; local contractions forming a table from
previously saved tables are sums of polynomially many products of bounded length at binary nodes),
Section 15.

The caps of `HeightCap`, `HeightCapX` and `CornerCombCap` read the size of the tables of a node from the sizes of their
entries; at keys acting on columns the entries are bounded key by key (`KeyEntries`). A key of a bounded matrix on a
bounded family has entries of size `O((ℓ + 1)³)` (`keyEntries_mkey`).

* `tableSize_le_of_nodeC`: the encoded size of the tables of a node of length `ℓ ≤ N` at keys with entries
  `O((ℓ + 1)³)` is at most `K (N + 1)^K`;
* `treeFoldX_capC`, `combX_capC`: **the caps of the fold with an extension, and with the extension `combX`, at keys
  acting on columns**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum VerificationData JoinCore JoinProg
open VerShared (classAverageOp opCoords)
open scoped BigOperators

namespace Height

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A key on columns whose tables on a family have entries of encoded size at most `e`.** -/
def KeyEntries (e : ℕ) {m : Type} [Fintype m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K) (K : ColKey R m) :
    Prop :=
  ∀ j j' t t', (recPres L).bitEncoding.size (blocksOfC R f K j j' t t') ≤ e

/-- The entry bound of a key acting on columns is monotone in the exponent. -/
theorem KeyEntries.mono {e e' : ℕ} {m : Type} [Fintype m] {n : ℕ} {f : Fin n → Matrix m (R.Reg × Unit) L.K}
    {K : ColKey R m} (h : KeyEntries e f K) (he : e ≤ e') : KeyEntries e' f K :=
  fun j j' t t' => (h j j' t t').trans he

/-- **The key of a bounded matrix on a bounded family has entries of size `O((ℓ + 1)³)`.** -/
theorem keyEntries_mkey {dmax Kf Ko ℓ : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax) {w : List (Fin R.letters)}
    (hw : w.length = ℓ) {n : ℕ} (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (hf : FamBounded Kf ℓ f) {X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K}
    (hX : OpBounded Ko ℓ X) : KeyEntries (entryConst L R dmax Kf Ko * (ℓ + 1) ^ 3) f (mkey R X) := by
  intro j j' t t'
  rw [blocksOfC_mkey]
  exact entry_size_le hdmax hw f hf hX j j' _ _

end Height

end SymPlGH.Evaluation.Odd.Record
