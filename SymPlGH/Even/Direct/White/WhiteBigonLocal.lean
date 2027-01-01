module

public import SymPlGH.Even.Direct.Program
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym

/-!
# The white-bigon identity on open legs

Theorem 14.10, in the bare form reached after the
clearing Theorem 14.10: the two corners `P = P_x` (vertex `x`, shore L) and `Q = Q_y` (vertex
`y`, shore R) are adjacent in both black faces, `P Q` in `F₁` and `Q P` in `F₂`, and the
colour of `x` (of `y`) reaches its two corners through one COPY split (merge). The old
piece and the new piece are open terms of `Program` with the same words

  `[x] → [h, h, y, h̄, h]`   (legs: `a` into `P` from `X₂`, `b` out of `Q` to `X₁`,
                               the colour of `y`, `c` into `Q` from `Y₂`, `d` out of `P`
                               to `Y₁`),

and `whiteBigon_scaled` proves `old = Tr(P_i Q_j) · new` on every assignment, where
`Tr(P_i Q_j)` is the constant `T` (`= q⁻¹` for the corners of Lemma 14.4, `|U_{xy}|² = q⁻¹`).
The proof uses only that the corners are of rank one and the trace is constant: it is the
computation of the proof of Theorem 14.10,
`(P_i Q_j)_{ab} (Q_j P_i)_{cd} = Tr(P_i Q_j) (P_i)_{ad} (Q_j)_{cb}`.
No placement is used; the substitution lemma `denote_fill_scaled` carries it to any
program that is a context around the old piece.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The coupon labels, letters and word addresses used by the white-bigon piece. -/
structure WhiteBigonLabels where
  /-- the corner `P` of `x` as a map `[x] → [h,h]` (row, column) -/
  cornerP : ℕ
  /-- the corner `Q` of `y` read along the strand: `[h] → [h,y]` (row in) -/
  cornerQIn : ℕ
  /-- the corner `Q` of `y` read against the strand: `[h] → [y,h̄]` (column in) -/
  cornerQOut : ℕ
  /-- the COPY split of the colour of `x` -/
  split_x : ℕ
  /-- the COPY merge of the colour of `y` -/
  mergeY : ℕ
  x : ℕ
  y : ℕ
  h : ℕ
  wX : ℕ
  wY : ℕ
  wH : ℕ
  wHbar : ℕ
  wHH : ℕ
  wXX : ℕ
  wYY : ℕ
  wHY : ℕ
  wYHbar : ℕ
  wHbarH : ℕ

namespace WhiteBigonLabels

variable (L : WhiteBigonLabels)

/-- The words at the addresses of the piece. -/
structure Words (ws : WordProgram) : Prop where
  x : ws.word L.wX = [(L.x,false)]
  y : ws.word L.wY = [(L.y,false)]
  h : ws.word L.wH = [(L.h,false)]
  hbar : ws.word L.wHbar = [(L.h,true)]
  hh : ws.word L.wHH = [(L.h,false),(L.h,false)]
  xx : ws.word L.wXX = [(L.x,false),(L.x,false)]
  yy : ws.word L.wYY = [(L.y,false),(L.y,false)]
  hy : ws.word L.wHY = [(L.h,false),(L.y,false)]
  yhbar : ws.word L.wYHbar = [(L.y,false),(L.h,true)]
  hbarh : ws.word L.wHbarH = [(L.h,true),(L.h,false)]

/-- The coupon table at the piece: two corners of rank one, `P_i = v_i w_iᵀ` and
`Q_j = s_j t_jᵀ`, with constant trace `Tr(P_i Q_j) = T`, and the COPY split and merge. -/
structure Table {K : Type} [CommRing K] (A : Alphabet K) (T : K) where
  v : ℕ → ℕ → K
  w : ℕ → ℕ → K
  s : ℕ → ℕ → K
  t : ℕ → ℕ → K
  cornerP : ∀ i a m, A.coupon L.cornerP [(L.x,false)] [(L.h,false),(L.h,false)] [a,m] [i] = v i a * w i m
  cornerQIn : ∀ j m b, A.coupon L.cornerQIn [(L.h,false)] [(L.h,false),(L.y,false)] [b,j] [m] = s j m * t j b
  cornerQOut : ∀ j c m, A.coupon L.cornerQOut [(L.h,false)] [(L.y,false),(L.h,true)] [j,c] [m] = s j c * t j m
  split_x : ∀ i i₁ i₂, A.coupon L.split_x [(L.x,false)] [(L.x,false),(L.x,false)] [i₁,i₂] [i] =
    if i₁ = i ∧ i₂ = i then 1 else 0
  mergeY : ∀ j j₁ j₂, A.coupon L.mergeY [(L.y,false),(L.y,false)] [(L.y,false)] [j] [j₁,j₂] =
    if j₁ = j ∧ j₂ = j then 1 else 0
  trace : ∀ i j, i < A.dim L.x → j < A.dim L.y →
    (∑ m : Fin (A.dim L.h), w i m * s j m) * (∑ m : Fin (A.dim L.h), t j m * v i m) = T

/-- `P Q` on the face `F₁`: `[x] → [h,h,y]`. -/
def faceOne : Expr :=
  .comp (.coupon L.cornerP L.wX L.wHH) (.tensor (.identity L.wH) (.coupon L.cornerQIn L.wH L.wHY))

/-- `Q P` on the face `F₂`: `[x] → [y,h̄,h]`. -/
def faceTwo : Expr :=
  .comp (.coupon L.cornerP L.wX L.wHH) (.tensor (.coupon L.cornerQOut L.wH L.wYHbar) (.identity L.wH))

/-- The old piece: split the colour of `x`, the two faces, merge the colour of `y`. -/
def old : Expr :=
  .comp (.comp (.coupon L.split_x L.wX L.wXX) (.tensor L.faceOne L.faceTwo))
    (.tensor (.identity L.wHH) (.tensor (.coupon L.mergeY L.wYY L.wY) (.identity L.wHbarH)))

/-- `Q` bent into a state `[] → [h,y,h̄]` by the genuine cup of `h`. -/
def bentQ : Expr :=
  .comp (.cup L.wH) (.tensor (.coupon L.cornerQIn L.wH L.wHY) (.identity L.wHbar))

/-- The new piece: one `P` on the merged face, with `Q` nested between its legs. -/
def new : Expr :=
  .comp (.coupon L.cornerP L.wX L.wHH) (.tensor (.identity L.wH) (.tensor L.bentQ (.identity L.wH)))

end WhiteBigonLabels

section Sums

variable {K : Type} [CommRing K]

/-- Collapse a Kronecker delta on the left. -/
theorem sum_fin_delta_left {n a : ℕ} (less : a < n) (g : Fin n → K) :
    (∑ m : Fin n, if a = m.val then g m else 0) = g ⟨a,less⟩ := by
  rw [Finset.sum_eq_single ⟨a,less⟩]
  · simp
  · intro m _ other
    have : a ≠ m.val := fun eq => other (Fin.ext eq.symm)
    simp [this]
  · simp

/-- Collapse a Kronecker delta on the right. -/
theorem sum_fin_delta_right {n a : ℕ} (less : a < n) (g : Fin n → K) :
    (∑ m : Fin n, if m.val = a then g m else 0) = g ⟨a,less⟩ := by
  simp_rw [eq_comm (a := (_ : ℕ)) (b := a)]
  exact sum_fin_delta_left less g

end Sums

namespace WhiteBigonLabels

variable (L : WhiteBigonLabels) {ws : WordProgram} (words : L.Words ws)
  {K : Type} [CommRing K] {A : Alphabet K} {T : K} (table : L.Table A T)

end WhiteBigonLabels

end SymPlGH.Record.Direct
