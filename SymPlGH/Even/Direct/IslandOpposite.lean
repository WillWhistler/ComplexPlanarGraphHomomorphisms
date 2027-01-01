module

public import SymPlGH.Even.Direct.IslandReconstruction
public import SymPlGH.Even.Direct.CompressedNaturality

/-!
# The candidate of an island is natural for the opposite strand

See Lemmas 14.20 and 14.22 and Section 14 (the source cube). The candidate
`J(e_t) = σ Σ_(x,z) chart_t(z, x) h_(x z) ψ` of an island on the
shore `s` (`h` the own passage of `A_s` through `Y`) is natural for the passage `g` of the opposite strand when

* the passage of the opposite strand moves past a block of the own passage applied to `ψ` with coefficients
  `κ` (`OppositeSwap`: `g_(j i) h_(x z) ψ = Σ_(a,b) κ(i, j, x, z, a, b) h_(a b) ψ`), which the source cube of
  `Y` gives from the naturality of `ψ` for the opposite strand, and
* the chart carries the same coefficients to the opposite passage of the current (`ChartOpposite`:
  `Σ_t' chart_t'(b, a) g^N_(j i)(t', t) = Σ_(x,z) chart_t(z, x) κ(i, j, x, z, a, b)`).

* `OppositeSwap`, `islandCandidate_natural_opposite` (with `ChartOpposite` of `TableIsland`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH
open scoped BigOperators

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (X : T.FoldedExtraction)

/-- **The opposite passage moves past the own blocks applied to `ψ`** with the coefficients `κ`. -/
def OppositeSwap (s : Bool) (Y : Word) (ψ : List ℕ → K) (κ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → K) : Prop :=
  ∀ i j x z, i < T.q → j < T.q → x < T.q → z < T.q → ∀ y', Valid T.old.dim Y y' →
    sumOver T.old.dim Y (fun y => wordBlock T.q (T.pass (!s)) Y j i y' y *
        sumOver T.old.dim Y (fun y'' => wordBlock T.q (T.pass s) Y x z y y'' * ψ y'')) =
      ∑ a : Fin T.q, ∑ b : Fin T.q, κ i j x z a.val b.val *
        sumOver T.old.dim Y (fun y'' => wordBlock T.q (T.pass s) Y a.val b.val y' y'' * ψ y'')

omit [StarRing K] in
/-- Two pairs of finite sums can be exchanged. -/
theorem sum_comm_22_island {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (f : A → B → C → D → K) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc
    _ = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- **The candidate is natural for the opposite strand** (Lemmas 14.20 and 14.22). -/
theorem islandCandidate_natural_opposite (s : Bool) (chart : ℕ → ℕ) (σ : K) (ω : ℕ) (Y : Word) (ψ : List ℕ → K)
    (κ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → K) (swap : OppositeSwap T s Y ψ κ) (chartOpp : ChartOpposite T X s chart ω κ) :
    IsNaturalMap T.old.dim T.q (T.pass (!s)) [(X.vacLetter ω, true)] Y
      (fun y t => islandCandidate T X s chart σ ω Y ψ (t.headD 0) y) := by
  intro i j hi hj y' tt vy' vt
  obtain ⟨t, rfl, ht⟩ : ∃ t, tt = [t] ∧ t < T.old.dim (X.vacLetter ω) := by
    rcases vt with _ | ⟨h, rest⟩
    cases rest
    exact ⟨_, rfl, h⟩
  set L : ℕ → ℕ → List ℕ → K := fun x z y => sumOver T.old.dim Y (fun y'' => wordBlock T.q (T.pass s) Y x z y y'' * ψ y'')
  simp only [List.headD_cons]
  set c : ℕ → ℕ → ℕ → K := fun t x z => T.old.coupon (chart ω) [] (chartWord T X s ω) [t, z, x] []
  set g : ℕ → ℕ → K := fun t' t => T.pass (!s) (X.vacLetter ω, true) j i t' t
  have hcand : ∀ t y, islandCandidate T X s chart σ ω Y ψ t y = σ * ∑ x : Fin T.q, ∑ z : Fin T.q,
      c t x.val z.val * L x.val z.val y := fun _ _ => rfl
  have left : sumOver T.old.dim Y (fun y => wordBlock T.q (T.pass (!s)) Y j i y' y *
        islandCandidate T X s chart σ ω Y ψ t y) =
      σ * ∑ x : Fin T.q, ∑ z : Fin T.q, c t x.val z.val *
        sumOver T.old.dim Y (fun y => wordBlock T.q (T.pass (!s)) Y j i y' y * L x.val z.val y) := by
    have pt : ∀ y, wordBlock T.q (T.pass (!s)) Y j i y' y * islandCandidate T X s chart σ ω Y ψ t y =
        ∑ x : Fin T.q, ∑ z : Fin T.q, σ * (c t x.val z.val * (wordBlock T.q (T.pass (!s)) Y j i y' y * L x.val z.val y)) := by
      intro y
      rw [hcand, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [sumOver_congr _ _ fun y _ => pt y, sumOver_finset_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sumOver_finset_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [sumOver_mul_left, sumOver_mul_left]
  have mid : ∀ x z : Fin T.q, sumOver T.old.dim Y (fun y => wordBlock T.q (T.pass (!s)) Y j i y' y * L x.val z.val y) =
      ∑ a : Fin T.q, ∑ b : Fin T.q, κ i j x.val z.val a.val b.val * L a.val b.val y' :=
    fun x z => swap i j x.val z.val hi hj x.isLt z.isLt y' vy'
  have right : sumOver T.old.dim [(X.vacLetter ω, true)] (fun x' => islandCandidate T X s chart σ ω Y ψ (x'.headD 0) y' *
        wordBlock T.q (T.pass (!s)) [(X.vacLetter ω, true)] j i x' [t]) =
      σ * ∑ a : Fin T.q, ∑ b : Fin T.q, (∑ t' : Fin (T.old.dim (X.vacLetter ω)), c t'.val a.val b.val * g t'.val t) *
        L a.val b.val y' := by
    simp only [sumOver, wordBlock_single, hj, ite_true, List.headD_cons, hcand]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t' _ => by simp only [g]; ring
  rw [left, right]
  congr 1
  simp only [mid, Finset.mul_sum]
  calc
    _ = ∑ a : Fin T.q, ∑ b : Fin T.q, ∑ x : Fin T.q, ∑ z : Fin T.q,
          c t x.val z.val * κ i j x.val z.val a.val b.val * L a.val b.val y' := by
      rw [sum_comm_22_island]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
    _ = _ := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have e : (∑ t' : Fin (T.old.dim (X.vacLetter ω)), c t'.val a.val b.val * g t'.val t) =
          ∑ x : Fin T.q, ∑ z : Fin T.q, c t x.val z.val * κ i j x.val z.val a.val b.val :=
        chartOpp i j a.val b.val t hi hj a.isLt b.isLt ht
      rw [e, Finset.sum_mul]
      simp only [Finset.sum_mul]

end SymPlGH.Record.Direct
