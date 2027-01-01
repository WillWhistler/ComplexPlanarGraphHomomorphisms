module

public import SymPlGH.Evaluation.Odd.Record.ParityCaps
public import SymPlGH.Evaluation.Odd.Record.ParityBlocks
public import SymPlGH.Evaluation.Odd.Record.Cap.CapStepMove
public import SymPlGH.Evaluation.Odd.Record.Cap.CapDone

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cap systems with the parity keys

Theorem 15.20 and Lemma 15.24.

The block density statement of the cap systems with the keys with parities (`CapDensityAtP`), each cap keyed at the
component `zs n`: it holds for the empty cap system (`capDoneStepP`). At a member of a family every cap is keyed at
the member of `capGapsOf` (`famCapGaps`, Lemma 15.24): a cap with label `g` at the member where the cap system
is read, the rest at `mv g i` (`famCapGaps_cap`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (sgn)
open RecordDatum Bend

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
  (Kc : V.CapKeyTableP) (Ec : V.CapParityTable)

/-- The block list of a cap system on a word of pieces, with the keys with parities, the cap `n` read at the
component `zs n` reached at its gap. -/
def capBlocksP (U : List (Fin V.pieces)) {w : List (Fin R.letters)} (c : Expr R.signature w [])
    (ℓ : Expr.Labels R.Perms R.readerCount c) (zs : ℕ → V.avail) : List (Fin V.blockCount × List ℕ) :=
  capBlockListTwP (V.capKeyP Kc Ec U (capVerticesTw c ℓ (List.range w.length) (List.replicate w.length 1))
    (capPassers c ℓ 0 (List.replicate w.length [])) zs) c ℓ

/-- **A choice of the component reached at the gap of every cap** of every cap system read on every word of pieces
(Section 15): the cap `n` of the cap system `c` with the labels `ℓ` on `U` is read at `G U c ℓ n`. -/
abbrev CapGapFn :=
  List (Fin V.pieces) → ∀ {w : List (Fin R.letters)} (c : Expr R.signature w []),
    Expr.Labels R.Perms R.readerCount c → ℕ → V.avail

/-- **The block states at the cap coupons with the parity keys** (Section 15): at the component of
the data and the fresh keys (piece, `1`, `0`), the block lies on the pieces, is a fresh block of the tables at that
component, and its block state acts, up to a scalar with nonnegative real image, as the compressed density of the
cap. -/
def CapBlocksP : Prop :=
  ∀ (k : Fin R.signature.coupons) (hk : R.signature.output k = []) (Um : List (Fin V.pieces))
    (hUm : Um.map V.base = R.signature.input k) (ls : Fin 6 → R.Perms),
    ∃ hs : V.blockSites (Kc k ls ⟨V.comp, V.comp_avail⟩ fun j => (Um[j.val]?).map fun p => (p, 1, 0)) = Um,
      ∃ hf : V.toLetters.FreshBlock ⟨V.comp, V.comp_avail⟩
        (Kc k ls ⟨V.comp, V.comp_avail⟩ fun j => (Um[j.val]?).map fun p => (p, 1, 0)),
      ∃ a : L.K, (∃ lam : ℝ, 0 ≤ lam ∧ L.complexEmbedding a = lam) ∧
        act laws V.pass Um (a • ocast R rfl (congrArg (R.jflat V.base) hs) (V.blockState _ hf)) =
          V.costateDensity Um (ocast R hUm.symm hk (Record.termOf R laws (Expr.coupon k) (ls 5)))

/-! ### The members keyed at the caps at a member of a family -/

/-- The member keyed at the cap `n` of a cap system read at the member `i` (`capGapsOf`). -/
def famCapMember (Fam : VerFamily V.toLetters) (i : Fam.ι) {w : List (Fin R.letters)}
    (c : Expr R.signature w []) (ℓ : Expr.Labels R.Perms R.readerCount c) (n : ℕ) : Fam.ι :=
  gapAt (capGapsOf Fam.mv i c ℓ) i n

/-- **The components keyed at the caps at a member of a family** (Lemma 15.24): the cap `n` of a cap system
read at the member `i` is keyed at the component of the member of `capGapsOf` (`famCapMember`), on every word of
pieces. -/
def famCapGaps (Fam : VerFamily V.toLetters) (i : Fam.ι) : V.CapGapFn := fun _ _ c ℓ n =>
  ⟨(Fam.F (V.famCapMember Fam i c ℓ n)).comp, (Fam.F _).comp_avail⟩

end VerificationData

end SymPlGH.Evaluation.Odd.Record
