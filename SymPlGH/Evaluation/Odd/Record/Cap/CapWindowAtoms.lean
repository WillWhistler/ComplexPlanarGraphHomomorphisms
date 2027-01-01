module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowRoot
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowGlue

@[expose] public section

attribute [local simp] Function.swap

/-!
# The window operator at the reached atom

Lemma 15.23 (the trace identity `tr_Y(M_z X) = tr(t^* (1 ⊗ X ⊗ 1) t)`), Lemma 15.23 (the kernel at `α` is
`tr_Y(M_z M_{z'})/dim(hR)`), Lemma 15.17 (the transport through
a piece, `e Y = Y k`), in the reading of the whole neutral letters with transport along the selected word: the
members are the atoms of the scalar algebra of the whole neutral letters, a neutral state at the atom `k` reached after
a word `L` from the atom `e` is transported to `e` along `L`, and the word action of a neutral state is defined along
the successive supports of the word.

`WindowAtoms` collects the data and laws of that reading used for the window: the atoms with their cuts, of positive
dimension `dim(eR)`, and the atoms reached along words, stepwise along a concatenation; the neutral states at an atom
with their scalar pairing; the transport along a word and its inverse, carrying the pairing at the reached atom to the
pairing at the start; the placement of a state between the units of two words and the closure of the outside by their
adjoints; the matrix of the word action of a neutral state and the reader projection `Θ_U` of a word, which the action
absorbs; the trace identity of the word action on a word live at the atom, `Tr(act(y)^† act(x)) = dim(eR) y^† x`; the
gap equation (the action of a state transported from the reached atom and placed between the units of `L` and `R'` is
the identity of the reader ranges `Y_L`, `Y_R'` around the action of the state: `(1_L ⊗ act(y) ⊗ 1_R') Θ_{L M R'}`);
and the closure of the outside of the action of a neutral state is the action at the reached atom of a neutral state.

The window identity (`window_closure_eq`): on a word `L M R'` live at `e`, the closure of the outside of the action of a
neutral state `x` at `e` is `dim(eR)/dim(kR)` times the action at `k` of the inverse transport of `x_M`, the closure of
`x` by the adjoints of the units of `L` and `R'`. The proof tests both sides against the actions of the neutral states
`y` at `k`: by the trace of the bent operator (`trace_mul_capsAround`), the reader projection absorbed by the action of
`x`, the gap equation and the trace identity at `e`, the trace of the closure against the adjoint of the action of `y`
is `dim(eR)` times the pairing of `τ_L y` with `x_M`, which is the pairing of `y` with `τ_L⁻¹ x_M`; the trace identity
at `k` on the word `M`, live at `k`, and positivity of the trace identify the closure.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

include laws in
open scoped ComplexOrder in
/-- **The trace of the left multiplication by a nonzero self-adjoint idempotent is a positive real** under the
embedding (`dim(zR) > 0`): it is `tr(L_z^* L_z)`, nonzero. -/
theorem exists_emb_trace_leftMul_pos {z : R.Reg → L.K} (hzz : R.prod z z = z) (hzs : R.star z = z) (hz0 : z ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ L.complexEmbedding (Matrix.trace (R.leftMul z)) = r := by
  have hL : R.adj (R.leftMul z) * R.leftMul z = R.leftMul z := by
    rw [adj_leftMul' laws, hzs, leftMul_mul_leftMul laws, hzz]
  have hnn : 0 ≤ L.complexEmbedding (Matrix.trace (R.leftMul z)) := by
    have h := R.emb_trace_adj_mul_self_nonneg laws (R.leftMul z)
    rwa [hL] at h
  have hne : L.complexEmbedding (Matrix.trace (R.leftMul z)) ≠ 0 :=
    (map_ne_zero L.complexEmbedding).mpr (trace_leftMul_ne_zero laws hzz hzs hz0)
  have hpos : 0 < L.complexEmbedding (Matrix.trace (R.leftMul z)) := lt_of_le_of_ne hnn (Ne.symm hne)
  obtain ⟨hre, him⟩ := Complex.pos_iff.mp hpos
  exact ⟨_, hre, Complex.ext rfl (by simp [← him])⟩

end RecordDatum

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- The word of the bent operator of a word of pieces split in three. -/
theorem map_base_append3 (Lw M Rw : List (Fin V.pieces)) :
    (Lw ++ M ++ Rw).map V.base = (Lw.map V.base ++ M.map V.base) ++ Rw.map V.base := by
  simp only [List.map_append]

/-- **The data and laws of the reading of the whole neutral letters used for the window at the reached atom**
(Lemmas 15.17 and 15.23): the atoms of the scalar algebra with their cuts, of positive dimension; the atom reached
along a word, `e Y_L = Y_L k`, stepwise along a concatenation; the neutral states at an atom with their scalar pairing;
the transport and its inverse; the word action with the reader projection of a word, the trace identity on a word live
at the atom and the gap equation; and the closure of the outside of an action. -/
structure WindowAtoms where
  /-- The atoms of the scalar algebra: the members. -/
  Atom : Type
  /-- The cut of an atom. -/
  cut : Atom → R.Reg → L.K
  cut_star : ∀ e, R.star (cut e) = cut e
  cut_idem : ∀ e, R.prod (cut e) (cut e) = cut e
  /-- `dim(eR)` is a positive real. -/
  trace_pos : ∀ e, ∃ r : ℝ, 0 < r ∧ L.complexEmbedding (Matrix.trace (R.leftMul (cut e))) = r
  /-- The atom reached along a word of pieces, `none` when the word fails at a piece. -/
  trm : Atom → List (Fin V.pieces) → Option Atom
  /-- The atom reached along a concatenation is reached stepwise. -/
  trm_append : ∀ e Lw M, trm e (Lw ++ M) = (trm e Lw).bind fun k => trm k M
  /-- The states of the whole neutral letters of a word of pieces. -/
  NS : List (Fin V.pieces) → Type
  [instAddCommGroup : ∀ U, AddCommGroup (NS U)]
  [instModule : ∀ U, Module L.K (NS U)]
  /-- The neutral states at an atom. -/
  Neutral : Atom → ∀ U, NS U → Prop
  neutral_sub_smul : ∀ e U x y (a : L.K), Neutral e U x → Neutral e U y → Neutral e U (x - a • y)
  /-- The scalar pairing `y^† x` of two neutral states at an atom: `y^† x = pair e U y x · e`. -/
  pair : Atom → ∀ U, NS U → NS U → L.K
  pair_sub_smul : ∀ e U y x x' (a : L.K), Neutral e U y → Neutral e U x → Neutral e U x' →
    pair e U y (x - a • x') = pair e U y x - a * pair e U y x'
  /-- The transport along a word, from the reached atom to the start. -/
  tr : List (Fin V.pieces) → ∀ {U}, NS U → NS U
  /-- The inverse transport along a word, from the start to the reached atom. -/
  trInv : List (Fin V.pieces) → ∀ {U}, NS U → NS U
  tr_neutral : ∀ e Lw k U y, trm e Lw = some k → Neutral k U y → Neutral e U (tr Lw y)
  trInv_neutral : ∀ e Lw k U x, trm e Lw = some k → Neutral e U x → Neutral k U (trInv Lw x)
  /-- The transport carries the pairing at the reached atom to the pairing at the start. -/
  pair_tr : ∀ e Lw k U y x, trm e Lw = some k → Neutral k U y → Neutral e U x →
    pair e U (tr Lw y) x = pair k U y (trInv Lw x)
  /-- The placement `u_L ⊗ z ⊗ u_R'` of a state between the units of two words. -/
  place : ∀ Lw M Rw, NS M → NS (Lw ++ M ++ Rw)
  /-- The closure `x_M = (u_L^† ⊗ 1 ⊗ u_R'^†) x` of the outside of a state. -/
  closeW : ∀ Lw M Rw, NS (Lw ++ M ++ Rw) → NS M
  place_neutral : ∀ e Lw M Rw z, Neutral e M z → Neutral e (Lw ++ M ++ Rw) (place Lw M Rw z)
  closeW_neutral : ∀ e Lw M Rw x, Neutral e (Lw ++ M ++ Rw) x → Neutral e M (closeW Lw M Rw x)
  /-- The placement is adjoint to the closure. -/
  pair_place : ∀ e Lw M Rw z x, Neutral e M z → Neutral e (Lw ++ M ++ Rw) x →
    pair e (Lw ++ M ++ Rw) (place Lw M Rw z) x = pair e M z (closeW Lw M Rw x)
  /-- The matrix of the word action of a neutral state at an atom. -/
  actM : Atom → ∀ U, NS U →
    Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K
  actM_sub_smul : ∀ e U x y (a : L.K), actM e U (x - a • y) = actM e U x - a • actM e U y
  /-- The reader projection `Θ_U` of a word of pieces. -/
  readers : ∀ U : List (Fin V.pieces),
    Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K
  adj_readers : ∀ U, R.adj (readers U) = readers U
  /-- The action of a neutral state lies in the reader range: `act(x) Θ_U = act(x)`. -/
  actM_readers : ∀ e U x, Neutral e U x → actM e U x * readers U = actM e U x
  /-- The trace identity of the word action on a word live at the atom: `Tr(act(y)^† act(x)) = dim(eR) y^† x`. -/
  trace_actM : ∀ e U y x, trm e U ≠ none → Neutral e U y → Neutral e U x →
    Matrix.trace (R.adj (actM e U y) * actM e U x) = pair e U y x * Matrix.trace (R.leftMul (cut e))
  /-- The gap equation: `act(u_L ⊗ τ_L y ⊗ u_R') = (1_L ⊗ act(y) ⊗ 1_R') Θ_{L M R'}`, the identities of the reader
  ranges `Y_L` and `Y_R'` around the action of `y`. -/
  gap : ∀ e Lw k M Rw y, trm e Lw = some k → Neutral k M y →
    castM (List.append_assoc (Lw.map V.base) (M.map V.base) (Rw.map V.base)).symm
        (List.append_assoc (Lw.map V.base) (M.map V.base) (Rw.map V.base)).symm
        (R.sandwich laws (Lw.map V.base) (Rw.map V.base) (actM k M y)) *
      castM (V.map_base_append3 Lw M Rw) (V.map_base_append3 Lw M Rw) (readers (Lw ++ M ++ Rw)) =
    castM (V.map_base_append3 Lw M Rw) (V.map_base_append3 Lw M Rw) (actM e (Lw ++ M ++ Rw) (place Lw M Rw (tr Lw y)))
  /-- The closure of the outside of the action of a neutral state is the action at the reached atom of a neutral
  state: the closure commutes with the neutral inputs passing its target, and bends to a neutral state. -/
  red : ∀ e Lw k M Rw x, trm e Lw = some k → Neutral e (Lw ++ M ++ Rw) x →
    ∃ B, Neutral k M B ∧
      R.capsAround (Lw.map V.base) (M.map V.base) (Rw.map V.base) *
          R.sandwich laws (R.revDual (Lw.map V.base)) (R.revDual (Rw.map V.base))
            (castM (V.map_base_append3 Lw M Rw) (V.map_base_append3 Lw M Rw) (actM e (Lw ++ M ++ Rw) x)) *
          R.adj (R.capsAround (Lw.map V.base) (M.map V.base) (Rw.map V.base)) =
        actM k M B

attribute [instance] WindowAtoms.instAddCommGroup WindowAtoms.instModule

omit V in
/-- The trace of a product of two matrices recast along the same equality. -/
theorem trace_castM_mul {u u' : List (Fin R.letters)} (h : u = u')
    (X Y : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K) :
    Matrix.trace (castM h h X * castM h h Y) = Matrix.trace (X * Y) := by
  subst h
  rfl

omit V in
/-- A product of two matrices recast along the same equality is the recast product. -/
theorem castM_mul_castM {u u' : List (Fin R.letters)} (h : u = u')
    (X Y : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K) :
    castM h h X * castM h h Y = castM h h (X * Y) := by
  subst h
  rfl

namespace WindowAtoms

variable {V}

/-- `dim(eR) ≠ 0`. -/
theorem trace_ne_zero (H : V.WindowAtoms) (e : H.Atom) : Matrix.trace (R.leftMul (H.cut e)) ≠ 0 := by
  obtain ⟨r, hr, he⟩ := H.trace_pos e
  intro h0
  rw [h0, map_zero] at he
  exact hr.ne' (Complex.ofReal_eq_zero.mp he.symm)

/-- **The middle of a live word is live at the atom reached before it**: if `L M R'` is live at `e` and `L` reaches
`k`, then `M` is live at `k`. -/
theorem trm_mid_ne_none (H : V.WindowAtoms) {e k : H.Atom} {Lw M Rw : List (Fin V.pieces)}
    (htr : H.trm e Lw = some k) (hlive : H.trm e (Lw ++ M ++ Rw) ≠ none) : H.trm k M ≠ none := by
  have h1 : H.trm e (Lw ++ M) ≠ none := by
    intro h
    apply hlive
    rw [H.trm_append e (Lw ++ M) Rw, h, Option.bind_none]
  rw [H.trm_append e Lw M, htr, Option.bind_some] at h1
  exact h1

end WindowAtoms

/-- **The window identity at the reached atom** (Lemma 15.23, with the transport of Lemma 15.17): for a neutral
state `x` at the atom `e` on a word `L M R'` live at `e`, `k` reached after `L`, the closure of the outside of the
action of `x` by the bends of `L` and `R'` is `dim(eR)/dim(kR)` times the action at `k` of the inverse transport along
`L` of the closure `x_M` of `x`. -/
theorem window_closure_eq (H : V.WindowAtoms) (hs : R.Snake) (hb : R.StandardBends) (e k : H.Atom)
    (Lw M Rw : List (Fin V.pieces)) (htr : H.trm e Lw = some k) (hlive : H.trm e (Lw ++ M ++ Rw) ≠ none)
    (x : H.NS (Lw ++ M ++ Rw)) (hx : H.Neutral e (Lw ++ M ++ Rw) x) :
    R.capsAround (Lw.map V.base) (M.map V.base) (Rw.map V.base) *
        R.sandwich laws (R.revDual (Lw.map V.base)) (R.revDual (Rw.map V.base))
          (castM (V.map_base_append3 Lw M Rw) (V.map_base_append3 Lw M Rw) (H.actM e (Lw ++ M ++ Rw) x)) *
        R.adj (R.capsAround (Lw.map V.base) (M.map V.base) (Rw.map V.base)) =
      (Matrix.trace (R.leftMul (H.cut e)) / Matrix.trace (R.leftMul (H.cut k))) •
        H.actM k M (H.trInv Lw (H.closeW Lw M Rw x)) := by
  obtain ⟨B, hB, hred⟩ := H.red e Lw k M Rw x htr hx
  set Z := H.trInv Lw (H.closeW Lw M Rw x) with hZ
  have hZn : H.Neutral k M Z := H.trInv_neutral e Lw k M _ htr (H.closeW_neutral e Lw M Rw x hx)
  have hk0 := H.trace_ne_zero k
  have hMk : H.trm k M ≠ none := H.trm_mid_ne_none htr hlive
  have h3 : (Lw ++ M ++ Rw).map V.base = (Lw.map V.base ++ M.map V.base) ++ Rw.map V.base :=
    V.map_base_append3 Lw M Rw
  have ha : Lw.map V.base ++ (M.map V.base ++ Rw.map V.base) = (Lw.map V.base ++ M.map V.base) ++ Rw.map V.base :=
    (List.append_assoc (Lw.map V.base) (M.map V.base) (Rw.map V.base)).symm
  -- the trace of the action of `x` against `1 ⊗ act(y)^† ⊗ 1` is its trace against the adjoint of the action of the
  -- placed transported state: the action of `x` absorbs the reader projection, and the gap equation
  have hgap : ∀ y, H.Neutral k M y →
      Matrix.trace (castM h3 h3 (H.actM e (Lw ++ M ++ Rw) x) *
          castM ha ha (R.sandwich laws (Lw.map V.base) (Rw.map V.base) (R.adj (H.actM k M y)))) =
        Matrix.trace (R.adj (H.actM e (Lw ++ M ++ Rw) (H.place Lw M Rw (H.tr Lw y))) *
          H.actM e (Lw ++ M ++ Rw) x) := by
    intro y hy
    have hG : castM h3 h3 (H.actM e (Lw ++ M ++ Rw) x) =
        castM h3 h3 (H.actM e (Lw ++ M ++ Rw) x) * castM h3 h3 (H.readers (Lw ++ M ++ Rw)) := by
      rw [castM_mul_castM, H.actM_readers e _ x hx]
    have hS : castM h3 h3 (H.readers (Lw ++ M ++ Rw)) *
        castM ha ha (R.sandwich laws (Lw.map V.base) (Rw.map V.base) (R.adj (H.actM k M y))) =
        R.adj (castM h3 h3 (H.actM e (Lw ++ M ++ Rw) (H.place Lw M Rw (H.tr Lw y)))) := by
      rw [← H.gap e Lw k M Rw y htr hy, R.adj_mul, adj_castM, adj_castM, H.adj_readers, adj_sandwich]
    rw [hG, Matrix.mul_assoc, hS, adj_castM, trace_castM_mul, Matrix.trace_mul_comm]
  -- the pairing of the closure with the action of a neutral state at `k`
  have key : ∀ y, H.Neutral k M y →
      H.pair k M y B * Matrix.trace (R.leftMul (H.cut k)) =
        H.pair k M y Z * Matrix.trace (R.leftMul (H.cut e)) := by
    intro y hy
    rw [← H.trace_actM k M y B hMk hy hB, ← hred, trace_mul_capsAround laws hs hb, hgap y hy,
      H.trace_actM e _ _ x hlive (H.place_neutral e Lw M Rw _ (H.tr_neutral e Lw k M y htr hy)) hx,
      H.pair_place e Lw M Rw _ x (H.tr_neutral e Lw k M y htr hy) hx,
      H.pair_tr e Lw k M y _ htr hy (H.closeW_neutral e Lw M Rw x hx)]
  -- the difference of the two sides pairs to zero with itself
  set c := Matrix.trace (R.leftMul (H.cut e)) / Matrix.trace (R.leftMul (H.cut k)) with hc
  have hDn : H.Neutral k M (B - c • Z) := H.neutral_sub_smul k M B Z c hB hZn
  have hDD : H.pair k M (B - c • Z) (B - c • Z) = 0 := by
    have h1 := key (B - c • Z) hDn
    rw [H.pair_sub_smul k M _ B Z c hDn hB hZn]
    have hck : c * Matrix.trace (R.leftMul (H.cut k)) = Matrix.trace (R.leftMul (H.cut e)) := by
      rw [hc, div_mul_cancel₀ _ hk0]
    have h2 : H.pair k M (B - c • Z) B = H.pair k M (B - c • Z) Z * c := by
      apply mul_right_cancel₀ hk0
      rw [h1, mul_assoc, hck]
    rw [h2]
    ring
  have htr0 : Matrix.trace (R.adj (H.actM k M (B - c • Z)) * H.actM k M (B - c • Z)) = 0 := by
    rw [H.trace_actM k M _ _ hMk hDn hDn, hDD, zero_mul]
  have h0 : H.actM k M (B - c • Z) = 0 := by
    have hA := eq_zero_of_trace_adj_mul_self laws _ htr0
    exact hA
  rw [hred]
  rw [H.actM_sub_smul k M B Z c, sub_eq_zero] at h0
  exact h0

end VerShared

end SymPlGH.Evaluation.Odd.Record
