module

public import SymPlGH.Paper.Section34ExtremalPump
public import SymPlGH.Paper.OneIsingProduct
public import SymPlGH.Paper.Section35MiddleMatrices

/-!
# Lemmas 34.2 and 34.6 as printed

* `limit_card_le_full`: Lemma 34.2. The number of bits `e` of the extremal pump is the exponent
  with `pumpRatio X = 2^e` (rows of a component over components); such an `e ≥ 1` exists, and for
  it every set `S` as in the lemma has at most `2^e` elements.
* `oneIsingProduct_full`: Lemma 34.6. There is a bijection of the indices with the quadruples
  `(g, p, s, k)` (the coordinates of a factor form of the core, Lemma 35.3) in which the pump is
  `c ⊕_g I ⊗ W(κ_{g,1}, …, κ_{g,e}) ⊗ J`, the couplings of all outer labels agreeing as
  multisets, and after a renumbering of the bits in each outer part agreeing bit by bit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.ExtremalPump

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart SymPlGH.Core SymPlGH.TwoSorted
open Filter Topology
open scoped Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- A pump has at least two indices: its two distinct eigenvalues sit at two indices. -/
theorem two_le_order_of_isPump {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hX : SymPlGH.FiniteType.IsPump X) : 2 ≤ L.order := by
  obtain ⟨-, psd, i, j, -, -, hij⟩ := hX
  have hne : i ≠ j := fun h => hij (h ▸ rfl)
  have : Nontrivial (Fin L.order) := ⟨⟨i, j, hne⟩⟩
  have h1 := Fintype.one_lt_card (α := Fin L.order)
  rw [Fintype.card_fin] at h1
  omega

/-- **Lemma 34.2 (limits)**, as printed: if the problem is not `#P`-hard and `X` is an extremal
pump, its number of bits `e ≥ 1` (`pumpRatio X = 2^e`) exists, and for every sequence `Y_j` of
even gadget values that are real, nonnegative, positive semidefinite and without zero row, tending
to `Y`, every index `a₀` and every set `S` of indices with `Y(a₀, a) > 0` for `a ∈ S` and pairwise
different rows of `Y` on `S`, the set `S` has at most `2^e` elements. -/
theorem limit_card_le_full (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : IsExtremalPump P L X)
    (Dj : ℕ → Matrix (Fin L.order) (Fin L.order) ℝ) (D : Matrix (Fin L.order) (Fin L.order) ℝ)
    (act : ∀ j, ClassActual P L (Dj j)) (nn : ∀ j u v, 0 ≤ Dj j u v)
    (psd : ∀ j, (Dj j).PosSemidef) (full : ∀ j, FullRow (Dj j))
    (lim : ∀ u v, Tendsto (fun j => Dj j u v) atTop (𝓝 (D u v)))
    (x : Fin L.order) (S : Finset (Fin L.order)) (hpos : ∀ y ∈ S, 0 < D x y)
    (hdist : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → D y ≠ D y') :
    (∃ e : ℕ, 1 ≤ e ∧ pumpRatio X = 2 ^ e) ∧
      ∀ e : ℕ, pumpRatio X = 2 ^ e → S.card ≤ 2 ^ e := by
  have hord : 2 ≤ L.order := two_le_order_of_isPump hX.1.1
  obtain ⟨C⟩ := separatedChartTheorem P L hdiag hord nh X hX
  have hr : pumpRatio X = 2 ^ C.e := NoPump.pumpRatio_chart actual_nonnegative_class_theorem hdiag nh hX C
  refine ⟨⟨C.e, C.one_le_e, hr⟩, fun e he => ?_⟩
  have h2 : ((2 ^ e : ℕ) : ℚ) = ((2 ^ C.e : ℕ) : ℚ) := by push_cast; rw [← he, hr]
  have hee : e = C.e := Nat.pow_right_injective le_rfl (by exact_mod_cast h2)
  rw [hee]
  exact limit_card_le_core hdiag nh hX C Dj D act nn psd full lim x S hpos hdist

/-- **Lemma 34.2 (limits).** The printed statement: `limit_card_le_full`. -/
alias limit_card_le := limit_card_le_full

end SymPlGH.Paper.ExtremalPump

namespace SymPlGH.Paper.OneIsingProduct

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open scoped BigOperators

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **Lemma 34.6 (one Ising product for each outer label)**, as printed: if the problem is not
`#P`-hard and `X` is an extremal pump, there is a bijection `F.label` of the indices with the
quadruples `(g, p, s, k)` in which
`X((g,p,s,k),(g',p',s',k')) = c · [g = g'] [p = p'] ∏_t κ_{g,t}^[s_t ≠ s'_t]` with `c > 0` and
couplings strictly between `0` and `1`; the couplings `κ_{g,1}, …, κ_{g,e}`, counted with
multiplicity, are the same for all `g`; and the bits can be renumbered in each outer part so that
`κ_{g,t} = κ_t` for all `g`. -/
theorem oneIsingProduct_full (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : IsExtremalPump P L X) :
    ∃ F : FactorForm P L X, 0 < F.scale ∧
      (∃ κ : Fin F.h → Fin F.e → ℝ, (∀ g t, 0 < κ g t) ∧ (∀ g t, κ g t < 1) ∧
        (∀ g t, IsAlgebraic ℚ (κ g t)) ∧
        (∀ g g', (Finset.univ : Finset (Fin F.e)).val.map (κ g) =
          (Finset.univ : Finset (Fin F.e)).val.map (κ g')) ∧
        ∀ u v, X u v = F.scale *
          (if (F.label u).1 = (F.label v).1 ∧ (F.label u).2.1 = (F.label v).2.1 then
            ∏ t, (if (F.label u).2.2.1 t = (F.label v).2.2.1 t then 1 else κ (F.label u).1 t)
          else 0)) ∧
      ∃ (σ : Fin F.h → Equiv.Perm (Fin F.e)) (κ : Fin F.e → ℝ),
        (∀ t, 0 < κ t) ∧ (∀ t, κ t < 1) ∧ (∀ t, IsAlgebraic ℚ (κ t)) ∧
        ∀ u v, X u v = F.scale *
          (if (F.label u).1 = (F.label v).1 ∧ (F.label u).2.1 = (F.label v).2.1 then
            ∏ t, (if (F.label u).2.2.1 (σ (F.label u).1 t) = (F.label v).2.2.1 (σ (F.label u).1 t)
              then 1 else κ t)
          else 0) := by
  obtain ⟨F, -⟩ := SymPlGH.Paper.Coordinates.lemma_35_3 hdiag nh hX
  exact ⟨F, F.scale_pos, oneIsingProduct_core hdiag nh hX F⟩

/-- **Lemma 34.6 (one Ising product for each outer label).** The printed statement: `oneIsingProduct_full`. -/
alias oneIsingProduct := oneIsingProduct_full

end SymPlGH.Paper.OneIsingProduct
