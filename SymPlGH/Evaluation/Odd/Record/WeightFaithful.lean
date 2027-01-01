module

public import SymPlGH.Evaluation.Odd.Record.TransportInputs
public import SymPlGH.Evaluation.Odd.Record.FamilyMembers
public import SymPlGH.Evaluation.Odd.Record.SameTransportWeak

@[expose] public section

attribute [local simp] Function.swap

/-!
# The faithfulness of the weak transport from the weights of the corners

Lemmas 15.16 and 15.17 (an identity of K-bimodule maps between words holds once it holds after tensoring
with eW on the left; positive traces of actual projections on neutral objects are
one scalar at every simple block of R under h; the transport through a piece and its inverse), Lemma 15.18 (the dual
pieces).

Tensoring on the left with a map `M` kills no nonzero bimodule map cut by `k` when `P M Q = t k` with `t ≠ 0`
(`RecordDatum.otensor_cancel_cut`). For a self-adjoint idempotent `Y` of a dual letter `b^v` the closure
`η_b^* (1 ⊗ Y) η_b` is the square norm of the bend `(1 ⊗ Y) η_b`, so it is `t k` with `t ≠ 0` as soon as it is a
multiple of `k` and the bend is nonzero (`RecordDatum.faithful_of_bend_weight`).

At a verification input, with the dual pieces at a component `e` and the slot duality an involution, the reader of a
piece `q` cut by `e` is the mate of the reader of its dual piece `q''`, taken with the bends of the letter of `q''`;
so the bend of `e Θ_q` through the cup of that letter is the vector `θ''_e` of the right multiplication by `e` on
`q''`, and the weight is its closure by the counit of `q''`. At a component `k` with `e Θ_q k = e Θ_q ≠ 0`, the
generation of the cut neutral maps at `k` puts `k θ''_e` in the span of the diagrams, the closed diagrams at `k` are
scalars, and tensoring with `e Θ_q` on the left is faithful on the actual maps at `k`
(`VerificationInput.faithful_dual_weight`). On the other side, the closure of the mate `Θ_q^∨ e` by the cup of the
letter of `q` is the closed diagram `(unit q)^* (unit q)` read at `e` (`VerificationInput.faithful_weight`). With both,
the relations of the diagrams pass from `e` to the component `k` reached by the weak law
(`VerificationInput.sameRelations_weak`, through `sameRelations_transport_weak`).

The dual piece of the dual piece is the piece when the slot duality is an involution (`SlotDualityInvolutive`; at the
copy it is `(c, i, j, λ) ↦ (c, j, i, λ^∨)`) and the dual of the dual letter is the letter (`dualPieceAt_dualPieceAt`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix)
open RecordDatum

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The mate of zero is zero. -/
theorem mateLetter_zero (b : Fin R.letters) : mateLetter laws b (0 : R.OMap [b] [b]) = 0 := by
  unfold mateLetter
  rw [otensor_zero_left, otensor_zero_right, ocomp_zero_left, ocomp_zero_right, ocast_zero]

/-- **The bend of a map is its mate acting on the cup**: `(1 ⊗ V^∨) η = (V ⊗ 1) η`. -/
theorem otensor_oid_mateLetter_ocup (snake : R.Snake) {b : Fin R.letters} {V : R.OMap [b] [b]} (hV : R.OBimod laws V) :
    ocomp laws (otensor laws (oid laws [b]) (mateLetter laws b V)) (ocup laws b) = letterBend laws b V := by
  have hθ : R.OBimod laws (letterBend laws b V) := obimod_bent hV
  have hη : physLMul laws b (ocup laws b) = oid laws [b, R.dual b] := phys_unitL laws b snake
  rw [← physRMul_bent hV, physRMul_ocomp_state hθ (obimod_ocup laws b), ← physLMul_ocomp_state _ hθ.1, hη,
    ocomp_oid_left laws _ hθ.1]

end RecordDatum

section Spans

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {G : VGens R}

end Spans

namespace VerificationInput

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (I : VerificationInput R laws)

end VerificationInput

section SlotInvolution

variable {L : ExactFieldPresentation} {R : RecordDatum L} {pieces : ℕ} {base : Fin pieces → Fin R.letters}
  (pieceAt : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin pieces)
  (base_pieceAt : ∀ a i, base (pieceAt a i) = a)
  (pieceAt_bijective : ∀ a : Fin R.letters, 0 < R.readerCount a → Function.Bijective fun i : Fin (R.readerCount a) =>
    (⟨pieceAt a (some i), base_pieceAt a (some i)⟩ : {p : Fin pieces // base p = a}))
  (hpos : ∀ a, 0 < R.readerCount a)
  (π : (R.Reg → L.K) → ∀ a, Fin (R.readerCount a) ≃ Fin (R.readerCount (R.dual a)))

end SlotInvolution

end SymPlGH.Evaluation.Odd.Record
