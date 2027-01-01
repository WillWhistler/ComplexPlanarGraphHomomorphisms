module

public import SymPlGH.Evaluation.Odd.Record.InsertStepFacts
public import SymPlGH.Evaluation.Odd.Record.JuxtaposeStep
public import SymPlGH.Evaluation.Odd.Record.KeyedBlockTables

/-!
# The keys of the block tables with the accumulated parities

Section 15, Theorem 15.20 (the even projection may be spanned by a vector of either parity; the block marginal
is graded, ordered by the super flip), Lemma 15.24 (the vertex table records the component reached at its gap).

A state inserted with label `g` into a gap of a tree state passes the outputs before the gap by its slot line.
When its compressed coupon has parity `e`, the passage unitaries are `W g e = parity^e ∘ W_g`, and the block of a
straddling vertex changes by the parity on the sites the slot line passes. The keys of a vertex therefore record
at each output the piece, the accumulated twist and the accumulated parity, the sum of the parities of the
coupons whose slot lines passed it (`treeOutputKeysP`, with the passers of `treePassers`).

* `epOf E z U x`: the parity of the compressed coupon of a vertex, read by a table `E` at the coupon, its labels,
  the component `z` reached at its gap and the untwisted pieces of its outputs (the pieces at the time of its
  insertion); it does not change under later insertions (`epOf_insertMove`).
* `keyP`: the block index of the vertex at index `i` of a tree state, read by a table `K` at the component reached
  at its gap and the keys with parities, the vertices being read at the components `zs` reached at their gaps.
* `twistKeysP g e m`, `TwistTableP`: the block table across twists with the parities.
* `keysP_insertMove`: the keys of a vertex before an inserted state are its keys twisted by `(g, e)` at the outputs
  before the gap, `e` the parity of the inserted coupon.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum Bend

namespace VerLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (S : VerLetters R laws)

/-- **The passage unitaries on the sites of a prefix** (as `VerificationData.transportSpinor`, on the shared
data). -/
def transportSpinorS {g : R.Perms}
    (W : (p : Fin S.pieces) → Matrix (Fin (S.spin (S.pieceTwS g p))) (Fin (S.spin p)) ℂ) :
    ∀ (Wl Wr : List (Fin S.pieces)), Spinor S.spin (Wl ++ Wr) → Spinor S.spin (Wl.map (S.pieceTwS g) ++ Wr)
  | [], _, ψ => ψ
  | a :: Wl, Wr, ψ => fun s =>
      ∑ j : Fin (S.spin a), W a s.1 j * transportSpinorS W Wl Wr (fun t => ψ (j, t)) s.2

/-- The keys of a vertex with its first `m` outputs passed by the slot line of a state with label `g` and parity
`e`: the piece moved by `g`, the twist multiplied by `g` on the left, the parity increased by `e`. -/
def twistKeysP (g : R.Perms) (e : ZMod 2) {n : ℕ} (m : ℕ) (o : Fin n → Option (Fin S.pieces × R.Perms × ZMod 2)) :
    Fin n → Option (Fin S.pieces × R.Perms × ZMod 2) :=
  fun j => if j.val < m then (o j).map fun pt => (S.pieceTwS g pt.1, g * pt.2.1, pt.2.2 + e) else o j

/-- **The block table across twists with the parities** (Section 15): with
passage unitaries `W g e`, the block at the keys twisted by `(g, e)` on the first `m` outputs lies on the moved
pieces and is, up to a phase, the transport by `W g e` of the untwisted block, at every component reached at the
gap. -/
def TwistTableP (W : (g : R.Perms) → ZMod 2 → (p : Fin S.pieces) →
      Matrix (Fin (S.spin (S.pieceTwS g p))) (Fin (S.spin p)) ℂ) {n : Fin R.signature.coupons → ℕ}
    (K : (k : Fin R.signature.coupons) → (Fin 6 → R.Perms) → S.avail →
      (Fin (n k) → Option (Fin S.pieces × R.Perms × ZMod 2)) → Fin S.blockCount) : Prop :=
  ∀ (z : S.avail) k lab (ps : Fin (n k) → Fin S.pieces × R.Perms × ZMod 2) (g : R.Perms) (e : ZMod 2) (m : ℕ),
    let b := K k lab z fun j => some (ps j)
    let b' := K k lab z (S.twistKeysP g e m fun j => some (ps j))
    ∃ hs : S.blockSites b' = ((S.blockSites b).take m).map (S.pieceTwS g) ++ (S.blockSites b).drop m,
      ∃ lam : ℂ, ‖lam‖ = 1 ∧ ∀ s : WordIdx S.spin (S.blockSites b'),
        S.blockCoeff b' (wordIdxNats s) = lam *
          S.transportSpinorS (W g e) ((S.blockSites b).take m) ((S.blockSites b).drop m)
            (fun t => S.blockCoeff b (wordIdxNats t)) (cast (congrArg (WordIdx S.spin) hs) s)

end VerLetters

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- A table of parities at the coupons, their labels, the component reached at the gap and the untwisted pieces of
their outputs. -/
abbrev ParityTable :=
  (k : Fin R.signature.coupons) → (Fin 6 → R.Perms) → V.avail →
    (Fin (R.signature.output k).length → Option (Fin V.pieces)) → ZMod 2

/-- **The parity of the compressed coupon of a vertex** on a word, read at the component `z` reached at its gap: the
table `E` at the coupon, its labels, `z` and, at each output, the piece moved back by its accumulated twist. -/
def epOf (E : V.ParityTable) (z : V.avail) (U : List (Fin V.pieces)) (x : TreeVertex R.signature R.Perms) :
    ZMod 2 :=
  E x.coupon (vertexLabelSix x.labels) z fun j => (treeOutputKeys U x j.val).map V.untwistTree

/-- A table of blocks keyed by the component reached at the gap and by the piece, the accumulated twist and the
accumulated parity at each output. -/
abbrev TreeKeyTableP :=
  (k : Fin R.signature.coupons) → (Fin 6 → R.Perms) → V.avail →
    (Fin (R.signature.output k).length → Option (Fin V.pieces × R.Perms × ZMod 2)) → Fin V.blockCount

/-- **The block index of a vertex of a tree state** with the parities (Section 15): the table `K` at the
coupon, the labels, the component `zs i` reached at its gap and the keys with parities of the outputs of the vertex
at index `i`, its passers read in the tree state, each passer at the component reached at its own gap. -/
def keyP (K : V.TreeKeyTableP) (E : V.ParityTable) (U : List (Fin V.pieces))
    (vs : List (TreeVertex R.signature R.Perms)) (ps : List (List (List ℕ))) (zs : ℕ → V.avail) (i : ℕ)
    (x : TreeVertex R.signature R.Perms) : Fin V.blockCount :=
  K x.coupon (vertexLabelSix x.labels) (zs i) fun j => treeOutputKeysP (fun n => V.epOf E (zs n) U) U vs ps i x j.val

/-! ## The parity of a coupon under an insertion -/

/-! ## The keys with parities under an insertion -/

end VerificationData

end SymPlGH.Evaluation.Odd.Record
