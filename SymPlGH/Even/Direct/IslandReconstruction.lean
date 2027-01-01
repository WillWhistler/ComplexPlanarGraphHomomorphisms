module

public import SymPlGH.Even.Direct.Table.TableIsland
public import SymPlGH.Even.Direct.HostPassage

/-!
# The reconstruction of an island state from the candidate

Lemma 14.20 (`J_psi(omega_N) = psi`), Lemma 14.22.
The chart coupon of a vacuum `ω` reads the element `T_t` of the current `N` of the completion in the plane
order, `chart_t(x, z) = T_t(x, z)`, so `star chart_t(z, x) = T_t^*(x, z)` and the conjugates of the charts span
`N^* = M`, the current containing the individual range of the island state (Lemma 14.20); the range
condition `IslandRangeConj` is the projection onto their span.

Every element of `M = W Q` maps `η` to a multiple of `η` (Lemma 14.20: `X_g η = [g = 0] d_Q^(-1/2) η`), so the
conjugate charts have constant row sums `r_t`, and the vacuum of `N` has the coordinates `d_Q^(1/2) r_t` in the
chart. Under these two facts the candidate returns the state at the vacuum (`islandCandidate_reconstruct`):
`Σ_t ω(t) J(e_t)(y) = ψ(y)`, from the rows of the magic array (`Σ_z h^Y_(x z) = I`) alone. No naturality and
no actuality of `ψ` enters this identity.

* `islandCandidate_reconstruct`, `ReplayTable.IslandCompletion.reconstruct`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH
open scoped BigOperators

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (X : T.FoldedExtraction)

/-- **The candidate returns the state at the vacuum** (Lemma 14.20): if the conjugate charts have constant row
sums `r_t` and the vacuum has the coordinates `σ⁻¹ r_t` (`σ = d_Q^(-1/2)` the candidate scale), then under the
range condition `Σ_t ω(t) J(e_t)(y) = ψ(y)` for every assignment `y` of `Y`. -/
theorem islandCandidate_reconstruct (s : Bool) (chart : ℕ → ℕ) (σ : Kˣ) (ω : ℕ) (Y : Word)
    (hY : ∀ a ∈ Y, a.1 ∈ T.oldLetters) (ψ : List ℕ → K) (hq : 0 < T.q) (r : ℕ → K)
    (range : IslandRangeConj T X s chart ω Y ψ)
    (rows : ∀ t, t < T.old.dim (X.vacLetter ω) → ∀ x, x < T.q →
      ∑ z : Fin T.q, star (T.old.coupon (chart ω) [] (chartWord T X s ω) [t, z.val, x] []) = r t)
    (vac : ∀ t, t < T.old.dim (X.vacLetter ω) →
      T.old.coupon ω [] [(X.vacLetter ω, true)] [t] [] = (σ : K)⁻¹ * r t)
    (y : List ℕ) (vy : Valid T.old.dim Y y) :
    ∑ t : Fin (T.old.dim (X.vacLetter ω)), T.old.coupon ω [] [(X.vacLetter ω, true)] [t.val] [] *
      islandCandidate T X s chart (σ : K) ω Y ψ t.val y = ψ y := by
  set L : ℕ → ℕ → K := fun x z => sumOver T.old.dim Y (fun y' => wordBlock T.q (T.pass s) Y x z y y' * ψ y')
  set α : ℕ → K := fun t => ∑ x : Fin T.q, ∑ z : Fin T.q,
    T.old.coupon (chart ω) [] (chartWord T X s ω) [t, z.val, x.val] [] * L x.val z.val
  -- the row of `L` at the colour `0` is the state
  have row : ∑ z : Fin T.q, L 0 z.val = ψ y := by
    simp only [L]
    rw [← sumOver_finset_sum]
    calc
      _ = sumOver T.old.dim Y (fun y' => (if y = y' then 1 else 0) * ψ y') := by
        refine sumOver_congr T.old.dim Y fun y' vy' => ?_
        rw [← Finset.sum_mul, wordBlock_rowSum (T.magic s) Y hY 0 hq y y' vy vy']
      _ = ψ y := MagicBlocks.sumOver_delta T.old.dim Y y vy ψ
  have expand : ψ y = ∑ t : Fin (T.old.dim (X.vacLetter ω)), r t.val * α t.val := by
    rw [← row]
    calc
      _ = ∑ z : Fin T.q, ∑ t : Fin (T.old.dim (X.vacLetter ω)),
            star (T.old.coupon (chart ω) [] (chartWord T X s ω) [t.val, z.val, 0] []) * α t.val :=
        Finset.sum_congr rfl fun z _ => (range y vy 0 z.val hq z.isLt).symm
      _ = ∑ t : Fin (T.old.dim (X.vacLetter ω)),
            (∑ z : Fin T.q, star (T.old.coupon (chart ω) [] (chartWord T X s ω) [t.val, z.val, 0] [])) * α t.val := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => (Finset.sum_mul ..).symm
      _ = _ := Finset.sum_congr rfl fun t _ => by rw [rows t.val t.isLt 0 hq]
  rw [expand]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [vac t.val t.isLt]
  simp only [islandCandidate, α, L]
  have hσ : (σ : K) ≠ 0 := σ.ne_zero
  field_simp

namespace ReplayTable.IslandCompletion

variable {T X} {s : Bool}

/-- **The candidate of an island completion returns the state at the vacuum** (Lemma 14.20), from the row sums
and the vacuum of the chart, under the range condition. -/
theorem reconstruct (I : T.IslandCompletion X s) (ω : ℕ) (hω : ω ∈ T.vacua s) (Y : Word)
    (hY : ∀ a ∈ Y, a.1 ∈ T.oldLetters) (ψ : List ℕ → K) (range : IslandRangeConj T X s I.chart ω Y ψ)
    (y : List ℕ) (vy : Valid T.old.dim Y y) :
    ∑ t : Fin (T.old.dim (X.vacLetter ω)), T.old.coupon ω [] [(X.vacLetter ω, true)] [t.val] [] *
      islandCandidate T X s I.chart (I.candidateScale ω : K) ω Y ψ t.val y = ψ y := by
  have hq : 0 < T.q := Nat.pos_of_ne_zero fun h => T.q_nonzero (by rw [h, Nat.cast_zero])
  exact islandCandidate_reconstruct T X s I.chart (I.candidateScale ω) ω Y hY ψ hq (I.rowSum ω) range
    (I.rows ω hω) (I.vac ω hω) y vy

end ReplayTable.IslandCompletion

end SymPlGH.Record.Direct
