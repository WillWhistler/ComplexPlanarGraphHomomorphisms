module

public import SymPlGH.Evaluation.Odd.Record.ParityCaps
public import SymPlGH.Evaluation.Odd.Record.ParityInert
public import SymPlGH.Evaluation.Odd.Record.VerificationAssembly

/-!
# The passages of the slot lines and the block tables across twists

Lemma 13.27 (at a passage the slot line `L_g` acts by the unitary `W_g` moving the free
coefficient by the slot twist, the identity on the physical letter), Lemma 15.17 (slot arrows act by such
bijections; the even projection `P` may be spanned by a vector of either parity; `H_Y = End(S_Y)`,
`dim S_Y = d_B`), Theorem 15.20 (the block of a vertex is determined by the vertex, its pieces, the
slot twists carried to them and the parities of the coupons whose slot lines passed them), Lemma 15.24.

When the slot permutations keep the spin spaces and the parities of the pieces, the passage of the slot line of a
compressed coupon with label `g` and parity `e` is `W g e = parity^e ∘ id`: the identity reindexing from `S_p` to
`S_{g·p}` followed by the parity `(-1)^{e |i|}` (`parityIdW`); it is even (`parityIdW_even`) and unitary
(`parityIdW_mul_conjTranspose`).

A key of a block table gives at every output (input) a piece, a twist and a parity; the piece before the twist is
`u (p, t)`, so that `(u (p, t), 1, 0)` is the fresh key of the same block. A table is keyed with parities from its
fresh blocks (`ParityKeyed`) when at every key with all entries present the block lies on the pieces of the key
and its coordinates are those of the block at the fresh key, times the sign `(-1)^{Σ_j ε_j |l_j|}` of the parities
`ε_j` of the key (`keyPar`). Passing the first `m` entries by the slot line of `(g, e)` adds `e` to their parities,
keeps the pieces before the twist and multiplies the block by `parity^e` on those sites, so such a table is a table
across twists for `W` (`twistTableP_of_parityKeyed`, `twistTableCapP_of_parityKeyed`). Every key is reached from
its fresh key by such passages, so the blocks at the fresh keys determine the whole table.

* `EntryTwist V`: the fields `W`, `W_even`, `W_unitary`, `twistT`, `twistC` of `EntryVerification` at verification
  data `V` with the tables of `V`; `entryTwistOf` builds them.
* `VerificationInput.SlotKept`, `VerificationInput.TablesParityKeyed`, `VerificationInput.entryTwist`: the same
  at the verification data of an input `I`, from its spin spaces and parities kept by the slot permutations and its
  tables keyed with parities.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (sgn)

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (S : VerShared R laws)

/-! ## The slot permutations on the pieces -/

end VerShared

namespace VerLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (S : VerLetters R laws)

/-! ## The passages of the slot lines -/

/-! ## The parity of a prefix -/

end VerLetters

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (S : VerShared R laws)

/-! ## Tables keyed with parities -/
/-- **The parity of the sites of a key** at a list of basis indices: `Σ_j ε_j |l_j|`, `ε_j` the parity of the
key at the entry `j` and `|l_j|` the parity of the index `l_j` in the spin space of its piece. -/
def keyPar {n : ℕ} (ps : Fin n → Fin S.pieces × R.Perms × ZMod 2) (l : List ℕ) : ZMod 2 :=
  ∑ j, (ps j).2.2 * S.parity (ps j).1 (l.getD j 0)


end VerShared

namespace VerLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (S : VerLetters R laws)

end VerLetters

/-! ## The fields of the entry calculation -/

/-- **The passages of the slot lines and the tables across twists of the entry calculation**
(Section 15): the passage unitaries `W g e` of the slot lines of the compressed coupons
of parity `e`, even and unitary, with the tree and cap tables of `V` across twists; the fields `W`, `W_even`,
`W_unitary`, `twistT`, `twistC` of `EntryVerification` with the tables `K := V.blockTree`, `Kc := V.blockCap`. -/
structure EntryTwist {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
    (V : VerificationData R laws) where
  W : (g : R.Perms) → ZMod 2 → (p : Fin V.pieces) → Matrix (Fin (V.spin (V.pieceTw g p))) (Fin (V.spin p)) ℂ
  W_even : ∀ g e p i j, W g e p i j ≠ 0 → V.parity (V.pieceTw g p) i.val = V.parity p j.val
  W_unitary : ∀ g e p, W g e p * (W g e p)ᴴ = 1
  twistT : V.toLetters.TwistTableP W fun k lab z o => V.blockTree k lab z o
  twistC : V.toLetters.TwistTableCapP W fun k lab z o => V.blockCap k lab z o

section Entry

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

end Entry

namespace VerificationInput

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (I : VerificationInput R laws)

/-- **The slot permutations keep the spin spaces and the parities of the pieces** (Lemmas 13.27 and 15.17:
slot arrows act by such bijections; Lemma 15.17: `dim S_Y = d_B`): the piece moved by a slot permutation has the
spin dimension and the parities of the piece. -/
def SlotKept : Prop :=
  (∀ (g : R.Perms) (p : Fin I.pieces), I.spin (I.pieceTw g p) = I.spin p) ∧
    ∀ (g : R.Perms) (p : Fin I.pieces), I.parity (I.pieceTw g p) = I.parity p

end VerificationInput

end SymPlGH.Evaluation.Odd.Record
