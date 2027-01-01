module

public import SymPlGH.Evaluation.Odd.Record.TransportAppend

/-!
# Coefficients in the lines of a selected word, read on a letter list

Sections 12 and 14. The calculus reads every vector of `F(Y_u)` on the
lines of a selected word with the letters `u` (`castLine`). The coefficient of a line in a vector is
its inner product with the line divided by the norm of the word (`coefOf`). A selected vector is the
combination of the lines with its coefficients (`expand_coefOf`). An expansion has these coefficients on
the pairs of the partial bijection (`coefOf_expansion`). The lines of a concatenation are the relative
tensor products of the lines of the parts (`castLine_append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M)

/-- **The coefficient of a line** of a selected word with the letters `u` in a vector of `F(Y_u)`. -/
def coefOf (sw : SelWord R) {u : List (Fin R.letters)} (e : sw.letters = u)
    (y : R.Reg × WordIdx R.letterDim u → L.K) (b c : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c)) : L.K :=
  R.inner (W.castLine sw e b c j k) y / W.norm sw c

/-- **A selected vector is the combination of the lines with its coefficients.** -/
theorem expand_coefOf (sw : SelWord R) (hl : ∀ s ∈ sw, M.isLine s.1) {u : List (Fin R.letters)}
    (e : sw.letters = u) (y : R.Reg × WordIdx R.letterDim u → L.K) (hy : R.selAt laws u (R.posOf sw) *ᵥ y = y) :
    y = ∑ b, ∑ c, ∑ j, ∑ k, W.coefOf sw e y b c j k • W.castLine sw e b c j k :=
  W.sel_expand_cast sw hl e y hy

/-- **The coefficients of an expansion** on the pairs of the partial bijection. -/
theorem coefOf_expansion (sw : SelWord R) (hl : ∀ s ∈ sw, M.isLine s.1) {u : List (Fin R.letters)}
    (e : sw.letters = u) (D : (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → L.K)
    (b c : Fin M.blocks) (hb : M.leftOf sw c = some b) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    W.coefOf sw e (∑ b, ∑ c, ∑ j, ∑ k, D b c j k • W.castLine sw e b c j k) b c j k = D b c j k := by
  subst e
  unfold coefOf castLine
  simp only [castIdx_rfl, Prod.mk.eta]
  have hn := W.norm_ne sw b c hl hb
  have lin : ∀ (w : sw.Coords → L.K) (x : sw.Coords → L.K) (s : L.K),
      R.inner w (s • x) = s * R.inner w x := by
    intro w x s
    simp only [RecordDatum.inner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have add : ∀ (w : sw.Coords → L.K) {ι : Type} (s : Finset ι) (x : ι → sw.Coords → L.K),
      R.inner w (∑ i ∈ s, x i) = ∑ i ∈ s, R.inner w (x i) := by
    intro w ι s x
    simp only [RecordDatum.inner, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  have key : R.inner (W.line sw b c j k) (∑ b, ∑ c, ∑ j, ∑ k, D b c j k • W.line sw b c j k) =
      D b c j k * W.norm sw c := by
    simp only [add, lin, W.line_orth]
    rw [Finset.sum_eq_single b, Finset.sum_eq_single c, Finset.sum_eq_single j, Finset.sum_eq_single k]
    · simp [hb]
    · intro k' _ hk; simp [Ne.symm hk]
    · simp
    · intro j' _ hj; simp [Ne.symm hj]
    · simp
    · intro c' _ hc'; simp [Ne.symm hc']
    · simp
    · intro b' _ hb'; simp [Ne.symm hb']
    · simp
  rw [key]
  field_simp

/-- **The lines of a concatenation** read on a letter list: the relative tensor products of the lines
of the parts at the partner block of the second part. -/
theorem castLine_append (hsize : ∀ b, 0 < M.size b) (s₁ s₂ : SelWord R) (hl₁ : ∀ s ∈ s₁, M.isLine s.1)
    {u₁ u₂ : List (Fin R.letters)} (e₁ : s₁.letters = u₁) (e₂ : s₂.letters = u₂)
    (e : (s₁ ++ s₂).letters = u₁ ++ u₂) (b c c₁ : Fin M.blocks) (hc : M.leftOf s₂ c = some c₁)
    (j : Fin (M.size b)) (k : Fin (M.size c)) (p : R.Reg) (idx : WordIdx R.letterDim (u₁ ++ u₂)) :
    W.castLine (s₁ ++ s₂) e b c j k (p,idx) =
      relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) u₁)
        (W.castLine s₁ e₁ b c₁ j ⟨0,hsize c₁⟩) (W.castLine s₂ e₂ c₁ c ⟨0,hsize c₁⟩ k)
        (p,appendEquiv R.letterDim u₁ u₂ idx) := by
  subst e₁; subst e₂
  unfold castLine
  rw [W.line_append hsize s₁ s₂ hl₁ b c c₁ hc j k p, castIdx_trans]
  simp only [castIdx_rfl]

end WordLines

end SymPlGH.Evaluation.Odd.Record
