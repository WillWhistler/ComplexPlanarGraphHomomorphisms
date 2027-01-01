module

public import SymPlGH.Evaluation.Odd.Record.BendingDensity
public import SymPlGH.Evaluation.Odd.Record.Consistency
public import SymPlGH.Evaluation.Odd.Record.RightLinClosure

/-!
# The slot line passing the letters before an inserted state

Lemma 13.27 (at a passage the slot line `L_g` passes a physical letter by
the unitary `W_g`, moving the reader slots: `W_g (1 ⊗ Θ_i) = (Θ_{g(i)} ⊗ 1) W_g`), Theorem 15.20 (a
state inserted in a gap of a tree state hangs from its
reference line, which passes the letters before the gap; the density is the product of the block densities), Lemma 15.24
(the letter type: the selected piece and its old slot).

A state `X` twisted by `α_g` and inserted in the gap after the letters `l` of a state, by the tensor
rule `1_l ⊗ X ⊗ 1_r`, moves the reader slots of the letters of `l` by `g` and leaves those of `r`
(Lemma 13.27). On the fibre the slot line has dimension one, so the insertion acts on the spinor of
the state by the passage unitaries `W_g` on the sites of `l` and puts the spinor of `X` in the gap,
with the Koszul sign of carrying it past the sites of `r`.

* `pieceTw g p`: the piece of the reader slot `g(i)` of the letter of the piece `p` of slot `i`.
* `transportSpinor`: the passage unitaries on the sites of a prefix of a word.
* `insertSpinor`: a spinor put in the gap of another, with the Koszul sign.
* `insertOp`: the insertion `1_l ⊗ X ⊗ 1_r`; `insertDensity`: the compressed density of `1_l ⊗ X ⊗ 1_r` applied to a density on `l r`.
* `SlotTransport`: the passage unitaries `W_g` on the fibre.
* `twistKeys`, `TwistTable`: the block table across twists: the block of a vertex whose first `m`
  outputs are twisted by `g` is the transport by `W_g` of the untwisted block, up to a phase.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (sgn)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VerificationData

variable (V : VerificationData R laws)

/-- **The piece moved by a slot permutation**: the piece of the reader slot `g(i)` of the letter of
a piece of slot `i`; a piece of a letter without readers is kept. -/
def pieceTw (g : R.Perms) (p : Fin V.pieces) : Fin V.pieces :=
  if h : ∃ i, V.pieceAt (V.base p) (some i) = p then
    V.pieceAt (V.base p) (some (R.readerAct g (V.base p) h.choose))
  else p

/-- Twisting a piece keeps its base. -/
theorem base_pieceTw (g : R.Perms) (p : Fin V.pieces) : V.base (V.pieceTw g p) = V.base p := by
  unfold pieceTw
  split_ifs with h
  · exact V.base_pieceAt _ _
  · rfl

variable {V}

/-- **The passage unitaries on the sites of a prefix**: `W(p_1) ⊗ … ⊗ W(p_m) ⊗ 1` on the spinors of
`Wl Wr`, `Wl = p_1 … p_m`. -/
def transportSpinor {g : R.Perms}
    (W : (p : Fin V.pieces) → Matrix (Fin (V.spin (V.pieceTw g p))) (Fin (V.spin p)) ℂ) : ∀ (Wl Wr : List (Fin V.pieces)), Spinor V.spin (Wl ++ Wr) →
      Spinor V.spin (Wl.map (V.pieceTw g) ++ Wr)
  | [], _, ψ => ψ
  | a :: Wl, Wr, ψ => fun s =>
      ∑ j : Fin (V.spin a), W a s.1 j * transportSpinor W Wl Wr (fun t => ψ (j, t)) s.2

variable (V)

/-- The pieces at the slots of a letter are injective in the slot. -/
theorem pieceAt_inj {a : Fin R.letters} {i j : Fin (R.readerCount a)}
    (h : V.pieceAt a (some j) = V.pieceAt a (some i)) : j = i :=
  (V.pieceAt_bijective a i.pos).1 (Subtype.ext h)

/-- The piece of the reader slot `i` moves to the piece of the slot `g(i)`. -/
theorem pieceTw_pieceAt (g : R.Perms) (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    V.pieceTw g (V.pieceAt a (some i)) = V.pieceAt a (some (R.readerAct g a i)) := by
  have key : ∀ (a' : Fin R.letters) (e : a' = a) (j : Fin (R.readerCount a')),
      V.pieceAt a' (some j) = V.pieceAt a (some i) →
        V.pieceAt a' (some (R.readerAct g a' j)) = V.pieceAt a (some (R.readerAct g a i)) := by
    intro a' e j hj
    subst e
    rw [V.pieceAt_inj hj]
  have hex : ∃ j, V.pieceAt (V.base (V.pieceAt a (some i))) (some j) = V.pieceAt a (some i) :=
    ⟨(V.base_pieceAt a (some i)).symm ▸ i, by
      have : ∀ (a' : Fin R.letters) (e : a = a'), V.pieceAt a' (some (e ▸ i)) = V.pieceAt a (some i) := by
        intro a' e; subst e; rfl
      exact this _ (V.base_pieceAt a (some i)).symm⟩
  unfold pieceTw
  rw [dite_eq_left hex]
  exact key _ (V.base_pieceAt a (some i)) _ hex.choose_spec

/-- Twisting by the identity fixes every piece. -/
theorem pieceTw_one (p : Fin V.pieces) : V.pieceTw 1 p = p := by
  by_cases h : ∃ i, V.pieceAt (V.base p) (some i) = p
  · obtain ⟨i, hi⟩ := h
    have := V.pieceTw_pieceAt 1 (V.base p) i
    simp only [RecordDatum.readerAct_one] at this
    rw [hi] at this
    exact this
  · unfold pieceTw
    rw [dite_eq_right h]

/-- Twisting twice is twisting by the product. -/
theorem pieceTw_mul (h g : R.Perms) (p : Fin V.pieces) :
    V.pieceTw h (V.pieceTw g p) = V.pieceTw (h * g) p := by
  by_cases hp : ∃ i, V.pieceAt (V.base p) (some i) = p
  · obtain ⟨i, hi⟩ := hp
    have key : V.pieceTw h (V.pieceTw g (V.pieceAt (V.base p) (some i))) =
        V.pieceTw (h * g) (V.pieceAt (V.base p) (some i)) := by
      rw [V.pieceTw_pieceAt, V.pieceTw_pieceAt, V.pieceTw_pieceAt, RecordDatum.readerAct_mul]
    rw [hi] at key
    exact key
  · have e : ∀ k : R.Perms, V.pieceTw k p = p := fun k => by unfold pieceTw; rw [dite_eq_right hp]
    rw [e, e, e]

/-- **The passage unitaries of the slot lines** (Lemma 13.27 on the fibre): the unitaries `W_g` on the spin
spaces, even, carrying the piece of slot `i` to that of slot `g(i)`, composing as the slot lines do (`W_1 = 1`,
`W_{hg} = W_h W_g`, up to phases: the standard identification `L_{hg} = L_h ⊗_R L_g` at a branch). -/
structure SlotTransport where
  W : (g : R.Perms) → (p : Fin V.pieces) → Matrix (Fin (V.spin (V.pieceTw g p))) (Fin (V.spin p)) ℂ
  W_even : ∀ g p i j, W g p i j ≠ 0 → V.parity (V.pieceTw g p) i.val = V.parity p j.val
  W_one : ∀ p, ∃ c : ℂ, ‖c‖ = 1 ∧ W 1 p =
    c • Matrix.reindex (finCongr (congrArg V.spin (V.pieceTw_one p)).symm) (Equiv.refl _) 1
  W_mul : ∀ h g p, ∃ c : ℂ, ‖c‖ = 1 ∧ W (h * g) p =
    c • Matrix.reindex (finCongr (congrArg V.spin (V.pieceTw_mul h g p))) (Equiv.refl _)
      (W h (V.pieceTw g p) * W g p)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
