module

public import SymPlGH.Evaluation.Odd.Record.ParityKeys
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTwists
public import SymPlGH.Evaluation.Odd.Record.Cap.CapStepProof
public import SymPlGH.Evaluation.Odd.Record.VerificationInstance
public import SymPlGH.Evaluation.Odd.Record.FlatVertices
public import SymPlGH.Evaluation.Odd.Record.InsertSpinor
/-!
# The keys of the caps with the accumulated parities

Theorem 15.20 and Lemma 15.24.

A cap with label `g` of a cap system acts on the cup state of the rest as an inserted state with label `h = g⁻¹`:
the inputs of the later caps before it move to the pieces `h p` with twist `t h⁻¹`, and, the compressed cap being
of parity `e`, its slot line adds `e` to their accumulated parities. The keys of a cap input record the piece, the
accumulated twist and the accumulated parity (`capInputKeysP`, with the passers of `capPassers`).

* `epcOf Ec z U xt`: the parity of a compressed cap, read by a table `Ec` at the coupon, its labels, the component `z`
  reached at its gap and the untwisted pieces `pieceTw t p` of its inputs; a cap step does not change it
  (`epcOf_capMove`).
* `twistKeysCapP h e m`, `TwistTableCapP`: the cap table across twists with the parities, at every component.
* `keysCapP_move`: the keys of a cap of the rest after a cap with label `g` and parity `e` are its keys twisted by
  `(g⁻¹, e)` at the inputs before the cap; the caps of the rest keep the components reached at their gaps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (sgn)
open RecordDatum Bend

namespace VerLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (S : VerLetters R laws)

/-- The keys of a cap whose first `m` inputs lie before a cap with label `h⁻¹` and parity `e`: the piece moved by
`h`, the twist multiplied by `h⁻¹` on the right, the parity increased by `e`. -/
def twistKeysCapP (h : R.Perms) (e : ZMod 2) {n : ℕ} (m : ℕ)
    (o : Fin n → Option (Fin S.pieces × R.Perms × ZMod 2)) : Fin n → Option (Fin S.pieces × R.Perms × ZMod 2) :=
  fun j => if j.val < m then (o j).map fun pt => (S.pieceTwS h pt.1, pt.2.1 * h⁻¹, pt.2.2 + e) else o j

/-- **The cap table across twists with the parities** (Theorem 15.20 and Lemma 15.24): the block
of a cap whose first `m` inputs are moved by `h` with parity `e` lies on the moved pieces and is, up to a phase, the
transport by `W h e` of the unmoved block, at every component reached at the gap. -/
def TwistTableCapP (W : (g : R.Perms) → ZMod 2 → (p : Fin S.pieces) →
      Matrix (Fin (S.spin (S.pieceTwS g p))) (Fin (S.spin p)) ℂ)
    (Kc : (k : Fin R.signature.coupons) → (Fin 6 → R.Perms) → S.avail →
      (Fin (R.signature.input k).length → Option (Fin S.pieces × R.Perms × ZMod 2)) → Fin S.blockCount) : Prop :=
  ∀ (z : S.avail) k lab (ps : Fin (R.signature.input k).length → Fin S.pieces × R.Perms × ZMod 2) (h : R.Perms)
    (e : ZMod 2) (m : ℕ),
    let b := Kc k lab z fun j => some (ps j)
    let b' := Kc k lab z (S.twistKeysCapP h e m fun j => some (ps j))
    ∃ hs : S.blockSites b' = ((S.blockSites b).take m).map (S.pieceTwS h) ++ (S.blockSites b).drop m,
      ∃ lam : ℂ, ‖lam‖ = 1 ∧ ∀ s : WordIdx S.spin (S.blockSites b'),
        S.blockCoeff b' (wordIdxNats s) = lam *
          S.transportSpinorS (W h e) ((S.blockSites b).take m) ((S.blockSites b).drop m)
            (fun t => S.blockCoeff b (wordIdxNats t)) (cast (congrArg (WordIdx S.spin) hs) s)

end VerLetters

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- A table of cap blocks keyed by the component reached at the gap and by the piece, the accumulated twist and the
accumulated parity at each input. -/
abbrev CapKeyTableP :=
  (k : Fin R.signature.coupons) → (Fin 6 → R.Perms) → V.avail →
    (Fin (R.signature.input k).length → Option (Fin V.pieces × R.Perms × ZMod 2)) → Fin V.blockCount

/-- A table of parities at the cap coupons, their labels, the component reached at the gap and the untwisted pieces
of their inputs. -/
abbrev CapParityTable :=
  (k : Fin R.signature.coupons) → (Fin 6 → R.Perms) → V.avail →
    (Fin (R.signature.input k).length → Option (Fin V.pieces)) → ZMod 2

/-- **The parity of a compressed cap** on a word, read at the component `z` reached at its gap: the table `Ec` at the
coupon, its labels, `z` and, at each input, the piece moved back by its accumulated twist (`pieceTw t p` at the key
`(p, t)`). -/
def epcOf (Ec : V.CapParityTable) (z : V.avail) (U : List (Fin V.pieces))
    (xt : CapVertex R.signature R.Perms × List R.Perms) : ZMod 2 :=
  Ec xt.1.coupon (vertexLabelSix xt.1.labels) z fun j => (capInputKeys U xt j.val).map V.untwistCap

/-- The block index of a cap of a cap system with the parities (Section 15): the table at the component `zs i`
reached at its gap, its passers read at the components reached at their gaps. -/
def capKeyP (Kc : V.CapKeyTableP) (Ec : V.CapParityTable) (U : List (Fin V.pieces))
    (cs : List (CapVertex R.signature R.Perms × List R.Perms)) (ps : List (List (List ℕ))) (zs : ℕ → V.avail)
    (i : ℕ) (xt : CapVertex R.signature R.Perms × List R.Perms) : Fin V.blockCount :=
  Kc xt.1.coupon (vertexLabelSix xt.1.labels) (zs i) fun j =>
    capInputKeysP (fun n => V.epcOf Ec (zs n) U) U cs ps i xt j.val

end VerificationData

end SymPlGH.Evaluation.Odd.Record
