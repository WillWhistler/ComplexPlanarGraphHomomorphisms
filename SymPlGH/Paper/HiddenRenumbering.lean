module

public import SymPlGH.Hardness.Ordinary.Chart.ToChart

/-!
# The renumbering of the hidden labels (Section 35.8)

Let the Hadamard factor have the form (163): after a sign gauge, the entry at the
indices `(g, p, s, k)` and `(g', p', s', k')` is
`C_{gg'}((p, 0), (p', 0)) α_{gg',p}(s) α_{g'g,p'}(s') (-1)^{sᵀ ϖ_{gg'} s'} U_g(k, g') U_{g'}(k', g)`
(the hidden law `DiagonalHiddenLaw` with the separated middle blocks `hres`; the phases
`α_{gj,p}` are `DiagonalHiddenLaw.endpoint`). Lemma 35.10 (`fusion_of_comm`) says that the
function `s ↦ α_{g,j*l,p}(s) conj α_{gl,p}(s) conj α_{gj,p}(s)` (`DiagonalHiddenLaw.fv`) does not
depend on `p` once the slices commute.

The renumbering: from this independence alone, for each position `(g, p, s)` the ratio
`j ↦ α_{gj,p}(s) / α_{gj,p₀}(s)` is a character of `(O, *_g)`, hence a row `U_g(k₁, ·)`, and
renumbering the hidden labels of the position by the row product `k ↦ k ⊕ k₁` replaces every
`α_{gj,p}` by `α_{gj,p₀}`. The renumbering keeps the outer label, the residual label and the bit
vector of every index (`exists_hiddenRenumbering`; from commuting slices,
`exists_hiddenRenumbering_of_comm`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.HiddenRenumbering

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open scoped BigOperators Matrix ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- If the fused phases `α_{g,j*l,p} conj α_{gl,p} conj α_{gj,p}` do not depend on the residual
label `p`, then the residual ratios `α_{gj,p}(s) conj α_{gj,p₀}(s)` are characters of the group
law `*_g` in `j`. -/
theorem resCharacter_of_fv_indep (D : DiagonalHiddenLaw P L X)
    (hind : ∀ i j k p p' x, D.fv i j k p x = D.fv i j k p' x) : D.ResCharacter := by
  intro i p x j k
  have hf := hind i j k p D.p₀ x
  unfold DiagonalHiddenLaw.fv at hf
  unfold DiagonalHiddenLaw.resRatio
  have u1 := D.endpoint_unimod i (D.mul i j k) D.p₀ x
  have u2 := D.endpoint_unimod' i k p x
  have u3 := D.endpoint_unimod' i j p x
  have u4 := D.endpoint_unimod i k D.p₀ x
  have u5 := D.endpoint_unimod i j D.p₀ x
  set A := D.endpoint i (D.mul i j k) p x
  set A0 := D.endpoint i (D.mul i j k) D.p₀ x
  set Bk := D.endpoint i k p x
  set Bk0 := D.endpoint i k D.p₀ x
  set Bj := D.endpoint i j p x
  set Bj0 := D.endpoint i j D.p₀ x
  linear_combination (-(A * star A0 * (Bj * star Bj))) * u2 - (A * star A0) * u3 +
    (star A0 * Bk * Bj) * hf + (star Bk0 * star Bj0 * Bk * Bj) * u1

/-- **The renumbering** (Section 35.8, after Lemma 35.10): let the Hadamard factor have the form
(163) (`hres`), and suppose that the fused phases do not depend on the residual label
(the statement of Lemma 35.10). Then there is a renumbering `σ` of the labels that changes only
the hidden label of each index, keeping its outer label, residual label and bit vector, after
which the Hadamard factor has the form (163) with the phases `α_{gj,p₀}` of one fixed
residual label `p₀` in place of `α_{gj,p}`. -/
theorem exists_hiddenRenumbering (D : DiagonalHiddenLaw P L X)
    {perm : Fin D.h → Fin D.h → Equiv.Perm (Fin D.e)}
    (hres : ∀ i j (Z W : Fin D.s × Cube D.e), D.C i j Z W =
      D.C i j (Z.1, 0) (W.1, 0) * D.endpoint i j Z.1 Z.2 * D.endpoint j i W.1 W.2 *
        (-1 : ℂ) ^ (permPairing (perm i j) Z.2 W.2).val)
    (hind : ∀ i j k p p' x, D.fv i j k p x = D.fv i j k p' x) :
    ∃ σ : (Fin D.h × Fin D.s × Cube D.e × Fin D.h) ≃ (Fin D.h × Fin D.s × Cube D.e × Fin D.h),
      (∀ t, (σ t).1 = t.1 ∧ (σ t).2.1 = t.2.1 ∧ (σ t).2.2.1 = t.2.2.1) ∧
      ∀ u v, D.gauge u * D.gauge v * L.core u v =
        D.C (σ (D.label u)).1 (σ (D.label v)).1 ((σ (D.label u)).2.1, 0) ((σ (D.label v)).2.1, 0) *
          D.endpoint (σ (D.label u)).1 (σ (D.label v)).1 D.p₀ (σ (D.label u)).2.2.1 *
          D.endpoint (σ (D.label v)).1 (σ (D.label u)).1 D.p₀ (σ (D.label v)).2.2.1 *
          (-1 : ℂ) ^ (permPairing (perm (σ (D.label u)).1 (σ (D.label v)).1)
            (σ (D.label u)).2.2.1 (σ (D.label v)).2.2.1).val *
          D.U (σ (D.label u)).1 (σ (D.label u)).2.2.2 (σ (D.label v)).1 *
          D.U (σ (D.label v)).1 (σ (D.label v)).2.2.2 (σ (D.label u)).1 := by
  have hchar := resCharacter_of_fv_indep D hind
  refine ⟨DiagonalHiddenLaw.shiftLabel hchar, fun t => ⟨rfl, rfl, rfl⟩, fun u v => ?_⟩
  simp only [DiagonalHiddenLaw.shiftLabel, Equiv.coe_fn_mk, DiagonalHiddenLaw.shiftPerm,
    Equiv.ofBijective_apply]
  rw [D.hidden u v, hres, D.endpoint_eq_ratio, D.endpoint_eq_ratio (D.label v).1 (D.label u).1,
    DiagonalHiddenLaw.shiftFun_spec, DiagonalHiddenLaw.shiftFun_spec,
    DiagonalHiddenLaw.rowRes_spec, DiagonalHiddenLaw.rowRes_spec]
  ring

/-- **The renumbering from commuting slices**: if the Hadamard factor has the form
(163) and its slices commute, the hidden labels can be renumbered inside each
position so that the phases no longer depend on the residual label (Lemma 35.10 with the
renumbering). -/
theorem exists_hiddenRenumbering_of_comm (D : DiagonalHiddenLaw P L X)
    {perm : Fin D.h → Fin D.h → Equiv.Perm (Fin D.e)}
    (hres : ∀ i j (Z W : Fin D.s × Cube D.e), D.C i j Z W =
      D.C i j (Z.1, 0) (W.1, 0) * D.endpoint i j Z.1 Z.2 * D.endpoint j i W.1 W.2 *
        (-1 : ℂ) ^ (permPairing (perm i j) Z.2 W.2).val)
    (sc : ℂ) (hsc : sc ≠ 0)
    (comm : ∀ c d, Commute (SymPlGH.ProjectingSpider.triangleSlice L.core sc c)
      (SymPlGH.ProjectingSpider.triangleSlice L.core sc d)) :
    ∃ σ : (Fin D.h × Fin D.s × Cube D.e × Fin D.h) ≃ (Fin D.h × Fin D.s × Cube D.e × Fin D.h),
      (∀ t, (σ t).1 = t.1 ∧ (σ t).2.1 = t.2.1 ∧ (σ t).2.2.1 = t.2.2.1) ∧
      ∀ u v, D.gauge u * D.gauge v * L.core u v =
        D.C (σ (D.label u)).1 (σ (D.label v)).1 ((σ (D.label u)).2.1, 0) ((σ (D.label v)).2.1, 0) *
          D.endpoint (σ (D.label u)).1 (σ (D.label v)).1 D.p₀ (σ (D.label u)).2.2.1 *
          D.endpoint (σ (D.label v)).1 (σ (D.label u)).1 D.p₀ (σ (D.label v)).2.2.1 *
          (-1 : ℂ) ^ (permPairing (perm (σ (D.label u)).1 (σ (D.label v)).1)
            (σ (D.label u)).2.2.1 (σ (D.label v)).2.2.1).val *
          D.U (σ (D.label u)).1 (σ (D.label u)).2.2.2 (σ (D.label v)).1 *
          D.U (σ (D.label v)).1 (σ (D.label v)).2.2.2 (σ (D.label u)).1 :=
  exists_hiddenRenumbering D hres fun i j k p p' x =>
    (D.fusion_of_comm hres sc hsc comm i j k).1 p p' x

end SymPlGH.Paper.HiddenRenumbering
