module

public import SymPlGH.Paper.Choices.TransportLevels

@[expose] public section

attribute [local simp] Function.swap

/-!
# The second purification in presentation form, and its levels

Section 47, on the rows. Let `D` be a lift
of the purification `B`, with endpoint factors `t, t'`, and fix a
presentation of `D`. Normalize the endpoint factors at one colour on each
shore (`normFactor`); the normalized lift is a fixed multiple of `D`, so the
presentation passes to it (`GridPresentation.rescale`). For a comparison
`J` from `B` to a second purification `B'`, applying `J` to the factors of
the entry formula gives `B'` in presentation form
(`transport_entry` of `Paper.Formula.Entry`). Its moduli are

  `|B'(x, y)| = |J(λ)| |J(w_x)|⁻¹ |J(w'_y)|⁻¹ |∏_j J(κ_j)^{s_j ⊕ u_j}|`,

and summing their squares over the columns gives (4): `l'_x |J(w_x)|²` is
the same for every row (`transportedLevel_mul_eq`). The sum over the columns
does not depend on the row word since every column word carries the same
weight (`wordSum_level_eq`) and the word factor sums to
`∏_j (1 + |J(κ_j)|²)` for every row word.
-/

noncomputable section

namespace SymPlGH.Paper.Choices

open SymPlGH.Structure SymPlGH.Paper.Formula
open scoped BigOperators ComplexConjugate

variable {l r : ℕ}

/-- A presentation of a table passes to every nonzero multiple of it. -/
def _root_.SymPlGH.Structure.GridPresentation.rescale {m n : ℕ} {A A' : Fin m → Fin n → ℂ}
    (G : GridPresentation A) (c : ℂ) (hc : c ≠ 0) (h : ∀ x y, A' x y = c * A x y) :
    GridPresentation A' :=
  { G with
    scale := c * G.scale
    scale_ne_zero := mul_ne_zero hc G.scale_ne_zero
    entry := fun x y => by rw [h, G.entry]; ring }

/-- The comparison of the transposed tables. -/
def RelationTransport.transpose {B B' : Fin l → Fin r → ℂ} (T : RelationTransport B B') :
    RelationTransport (transposeTable B) (transposeTable B') where
  U := T.U
  π := T.π
  γ := T.γ
  injective := T.injective
  positive := T.positive
  purified := fun y x => T.purified x y
  entry := fun y x => T.entry x y
  phase_torsion := T.phase_torsion
  norm_eq_one := T.norm_eq_one

/-- The endpoint factor normalized at the colour `x₀`. -/
def normFactor (t : Fin l → ℝ) (x₀ : Fin l) : Fin l → ℂ := fun x => ((t x / t x₀ : ℝ) : ℂ)

theorem normFactor_ne_zero {t : Fin l → ℝ} (pos : ∀ x, 0 < t x) (x₀ x : Fin l) :
    normFactor t x₀ x ≠ 0 := by
  unfold normFactor
  exact_mod_cast (div_pos (pos x) (pos x₀)).ne'

/-- The lift is a fixed multiple of the lift with normalized endpoint factors. -/
theorem copyTable_normFactor {m n : ℕ} (B : Fin l → Fin r → ℂ) (E : Fin m → Fin l)
    (E' : Fin n → Fin r) (t : Fin l → ℝ) (t' : Fin r → ℝ) (pos : ∀ x, 0 < t x)
    (pos' : ∀ y, 0 < t' y) (x₀ : Fin l) (y₀ : Fin r) (i : Fin m) (j : Fin n) :
    copyTable B E E' (fun x => (t x : ℂ)) (fun y => (t' y : ℂ)) i j =
      ((t x₀ * t' y₀ : ℝ) : ℂ) * copyTable B E E' (normFactor t x₀) (normFactor t' y₀) i j := by
  have h0 : (t x₀ : ℂ) ≠ 0 := by exact_mod_cast (pos x₀).ne'
  have h0' : (t' y₀ : ℂ) ≠ 0 := by exact_mod_cast (pos' y₀).ne'
  simp only [copyTable, normFactor]
  push_cast
  field_simp

/-- The normalized endpoint factors are in the group of a comparison. -/
theorem isPurified_normFactor {U : Type} [CommGroup U] {π : U →* ℚˣ}
    (posπ : ∀ u, 0 < ((π u : ℚˣ) : ℚ)) {B : Fin l → Fin r → ℂ}
    (hB : ∀ x y, IsPurified π (B x y)) (live : ∀ x y, B x y ≠ 0) (hr : 0 < r)
    (law : RowProfileLaw B) {t : Fin l → ℝ} (pos : ∀ x, 0 < t x)
    (norm : ∀ x x', t x ^ 2 * rowLevel B x = t x' ^ 2 * rowLevel B x') (x₀ x : Fin l) :
    IsPurified π (normFactor t x₀ x) := by
  unfold normFactor
  rw [endpoint_ratio live hr t pos norm x x₀]
  exact isPurified_levelRatio posπ hB live hr law x x₀

section Entry

variable {m n : ℕ} {B B' : Fin l → Fin r → ℂ} (T : RelationTransport B B')
  {E : Fin m → Fin l} {E' : Fin n → Fin r} (onto : Function.Surjective E)
  (onto' : Function.Surjective E') {w : Fin l → ℂ} {w' : Fin r → ℂ}
  (G : GridPresentation (copyTable B E E' w w'))

/-- The modulus of an entry of the second purification, read through the
presentation (Section 47). -/
theorem norm_transported_entry (hw : ∀ x, IsPurified T.π (w x))
    (hw' : ∀ y, IsPurified T.π (w' y)) (x : Fin l) (y : Fin r) :
    ‖B' x y‖ = ‖transport T.π T.γ G.scale‖ / ‖transport T.π T.γ (w x)‖ /
      ‖transport T.π T.γ (w' y)‖ *
        ‖wordFactor (fun ν => transport T.π T.γ (G.axis ν))
          (G.leftWord (Function.surjInv onto x)) (G.rightWord (Function.surjInv onto' y))‖ := by
  have e := transport_entry (γ := T.γ) B E E' w w' G T.injective T.positive onto onto'
    T.purified hw hw' x y
  rw [T.entry] at e
  rw [e]
  simp only [norm_mul, norm_div, IsOfFinOrder.norm_eq_one (G.leftPhase_torsion _),
    IsOfFinOrder.norm_eq_one (G.rightPhase_torsion _),
      IsOfFinOrder.norm_eq_one (G.core_torsion _ _)]
  ring

end Entry

section WordFactor

variable {Ax : Type} [Fintype Ax] [DecidableEq Ax]

/-- `∑_u |∏_j κ_j^{s_j ⊕ u_j}|² = ∏_j (1 + |κ_j|²)` for every word `s`. -/
theorem sum_norm_wordFactor_sq (κ : Ax → ℂ) (s : Ax → Bool) :
    ∑ u : Ax → Bool, ‖wordFactor κ s u‖ ^ 2 = ∏ j, (1 + ‖κ j‖ ^ 2) := by
  have h : ∀ u : Ax → Bool, ‖wordFactor κ s u‖ ^ 2 =
      ∏ j, (if s j = u j then (1 : ℝ) else ‖κ j‖ ^ 2) := by
    intro u
    unfold wordFactor
    rw [norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  simp only [h]
  rw [← Fintype.prod_sum (fun j (b : Bool) => if s j = b then (1 : ℝ) else ‖κ j‖ ^ 2)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  cases s j <;> simp [add_comm]

end WordFactor

section Levels

variable {m n : ℕ} {B B' : Fin l → Fin r → ℂ} (T : RelationTransport B B')
  {E : Fin m → Fin l} {E' : Fin n → Fin r} (onto : Function.Surjective E)
  (onto' : Function.Surjective E') {w : Fin l → ℂ} {w' : Fin r → ℂ}
  (G : GridPresentation (copyTable B E E' w w'))

open Classical in
/-- A function of the colours that depends only on the level, read as a
function of the level. -/
def levelFn {M : Type*} [Zero M] (A : Fin l → Fin r → ℂ) (g : Fin l → M) (v : ℝ) : M :=
  if h : ∃ x, rowLevel A x = v then g (Classical.choose h) else 0

theorem levelFn_eq {M : Type*} [Zero M] {A : Fin l → Fin r → ℂ} {g : Fin l → M}
    (hg : ∀ x x', rowLevel A x = rowLevel A x' → g x = g x') (x : Fin l) :
    levelFn A g (rowLevel A x) = g x := by
  have h : ∃ x', rowLevel A x' = rowLevel A x := ⟨x, rfl⟩
  unfold levelFn
  simp only [h, ↓reduceDIte]
  exact hg _ _ (Classical.choose_spec h)

include onto in
/-- The columns of a given word carry the same total weight for every word,
for a weight depending only on the column level. -/
theorem columnWordSum_eq (hw0 : ∀ x, w x ≠ 0) (hw0' : ∀ y, w' y ≠ 0)
    (lawT : RowProfileLaw (transposeTable B)) (g : Fin r → ℝ)
    (hg : ∀ y y', rowLevel (transposeTable B) y = rowLevel (transposeTable B) y' → g y = g y')
    (u u' : G.Axis → Bool) :
    (∑ y, if G.rightWord (Function.surjInv onto' y) = u then g y else 0) =
      ∑ y, if G.rightWord (Function.surjInv onto' y) = u' then g y else 0 := by
  let Gt : GridPresentation (copyTable (transposeTable B) E' E w' w) :=
    presentationOfEq (copyTable_transpose B E E' w w') G.transpose
  have h := wordSum_level_eq Gt onto' onto hw0' hw0 lawT (levelFn (transposeTable B) g) u u'
  simp only [levelFn_eq hg] at h
  exact h

include onto onto' G in
/-- Section 47: the level of a row of the second purification times
`|J(w_x)|²` is the same for every row. -/
theorem transportedLevel_mul_eq (hw : ∀ x, IsPurified T.π (w x))
    (hw' : ∀ y, IsPurified T.π (w' y)) (hw0 : ∀ x, w x ≠ 0) (hw0' : ∀ y, w' y ≠ 0)
    (lawT : RowProfileLaw (transposeTable B))
    (hlev : ∀ y y', rowLevel (transposeTable B) y = rowLevel (transposeTable B) y' → w' y = w' y')
    (x x' : Fin l) :
    rowLevel B' x * ‖transport T.π T.γ (w x)‖ ^ 2 =
      rowLevel B' x' * ‖transport T.π T.γ (w x')‖ ^ 2 := by
  classical
  set ι' := Function.surjInv onto'
  set g : Fin r → ℝ := fun y => 1 / ‖transport T.π T.γ (w' y)‖ ^ 2
  have hg : ∀ y y', rowLevel (transposeTable B) y = rowLevel (transposeTable B) y' →
      g y = g y' := fun y y' h => by simp only [g, hlev y y' h]
  have key : ∀ x, rowLevel B' x * ‖transport T.π T.γ (w x)‖ ^ 2 =
      ‖transport T.π T.γ G.scale‖ ^ 2 * ∑ y, ‖wordFactor (fun ν => transport T.π T.γ (G.axis ν))
        (G.leftWord (Function.surjInv onto x)) (G.rightWord (ι' y))‖ ^ 2 * g y := by
    intro x
    have hJ : ‖transport T.π T.γ (w x)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (transport_ne_zero T.injective T.positive (hw x))
    unfold rowLevel
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hJ' : ‖transport T.π T.γ (w' y)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (transport_ne_zero T.injective T.positive (hw' y))
    rw [Complex.normSq_eq_norm_sq, norm_transported_entry T onto onto' G hw hw' x y]
    simp only [g]
    field_simp
    rfl
  have indep : ∀ s s' : G.Axis → Bool,
      (∑ y, ‖wordFactor (fun ν => transport T.π T.γ (G.axis ν)) s (G.rightWord (ι' y))‖ ^ 2 *
          g y) =
        ∑ y, ‖wordFactor (fun ν => transport T.π T.γ (G.axis ν)) s' (G.rightWord (ι' y))‖ ^ 2 *
          g y := by
    have fib : ∀ s : G.Axis → Bool,
        (∑ y, ‖wordFactor (fun ν => transport T.π T.γ (G.axis ν)) s (G.rightWord (ι' y))‖ ^ 2 *
          g y) =
        ∑ u, ‖wordFactor (fun ν => transport T.π T.γ (G.axis ν)) s u‖ ^ 2 *
          ∑ y, if G.rightWord (ι' y) = u then g y else 0 := by
      intro s
      rw [← Finset.sum_fiberwise Finset.univ (fun y => G.rightWord (ι' y))]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      simp only [mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [(Finset.mem_filter.mp hy).2]
    have const : ∀ u, (∑ y, if G.rightWord (ι' y) = u then g y else 0) =
        ∑ y, if G.rightWord (ι' y) = (fun _ => false) then g y else 0 :=
      fun u => columnWordSum_eq onto onto' G hw0 hw0' lawT g hg u _
    intro s s'
    rw [fib, fib]
    simp only [const]
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_norm_wordFactor_sq, sum_norm_wordFactor_sq]
  rw [key, key, indep]

end Levels

end SymPlGH.Paper.Choices
