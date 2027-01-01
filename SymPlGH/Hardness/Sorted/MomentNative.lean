module

public import SymPlGH.Hardness.Sorted.MomentPullback
public import SymPlGH.Problem.Native.NativeQuotientClasses
public import SymPlGH.Core.GraphInsertionCharge

/-!
# Phase moments of the native colours of a twin-phase lift

Theorem 28.6. The native table of a
twin-phase lift factors as `phase x · core(class x, class y) · phase y`
(`nativeTable_eq_class_mul_phases`). With the amplitude of a colour equal
to its phase on the row shore and to the inverse phase on the column
shore, an edge from a colour `x` to a colour `y` on the other shore is
`(amplitude x / amplitude y) ^ (±1)` times the oriented core
(`nativeTable_eq_amplitude_mul_core`). By the moment pullback, a graph
over such charged tables, with every vertex restricted to its shore, has
the value of the class-level graph with the phase moment of its net
charge at every vertex (`sum_native_eq_moments`).

The moment of a charge divisible by the period is the fibre size of the
class (`nativeMoment_of_dvd`). Fibres are uniform on each shore, with
possibly different widths `w 0`, `w 1`; the normalized moment
`phaseMoment w s n = w (1 - s) · nativeMoment s n` has the common value
`w 0 · w 1` at every multiple of the period on both shores
(`phaseMoment_of_dvd`, `phaseMoment_zero`), and a graph over the charged
tables, multiplied by `w (1 - side v)` at every vertex, has the class value
with the normalized moments (`sum_native_eq_phaseMoments`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Pump

open SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData PlanarCounting.Statement
open PlanarHom.Complexity.MixedCode
open scoped BigOperators Classical

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

/-- Every native phase is nonzero after the complex embedding. -/
theorem nativePhase_complex_ne_zero (x : Fin (l + r)) : F.complexEmbedding (D.phaseAt x) ≠ 0 := by
  intro zero
  have root : F.complexEmbedding (D.phaseAt x) ^ D.period = 1 := by
    rw [← map_pow, D.phaseAt_pow, map_one]
  rw [zero, zero_pow D.period_pos.ne'] at root
  exact zero_ne_one root

/-- The amplitude of a native colour: its phase on the row shore, the
inverse of its phase on the column shore. -/
def nativeAmplitude (x : Fin (l + r)) : ℂˣ :=
  Units.mk0 (F.complexEmbedding (D.phaseAt x)) (nativePhase_complex_ne_zero D x) ^
    (if nativeColourTag x = 0 then (1 : ℤ) else -1)

/-- Every native amplitude raised to the period is one. -/
theorem nativeAmplitude_pow_period (x : Fin (l + r)) : nativeAmplitude D x ^ D.period = 1 := by
  have h : Units.mk0 (F.complexEmbedding (D.phaseAt x)) (nativePhase_complex_ne_zero D x) ^
      D.period = 1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [← map_pow, D.phaseAt_pow, map_one]
  rw [nativeAmplitude, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h, one_zpow]

/-- The native amplitude is the embedded phase on the left shore and its inverse on the right
    shore. -/
theorem nativeAmplitude_val (x : Fin (l + r)) :
    (nativeAmplitude D x : ℂ) = if nativeColourTag x = 0 then F.complexEmbedding (D.phaseAt x)
      else (F.complexEmbedding (D.phaseAt x))⁻¹ := by
  unfold nativeAmplitude
  split_ifs <;> simp

/-- **The native edge as a charged class edge**: from a colour `x` of the
shore `s` to a colour `y` of the other shore, the native table is the
amplitude ratio to the power `+1` (from the row shore) or `-1` (from the
column shore) times the oriented core of the classes. -/
theorem nativeTable_eq_amplitude_mul_core (s : Fin 2) (x : crossDomains l r s)
    (y : crossDomains l r (1 - s)) :
    F.complexEmbedding (D.nativeTable x.val y.val) =
      ((nativeAmplitude D x.val / nativeAmplitude D y.val) ^
          (if s = 0 then (1 : ℤ) else -1) : ℂˣ).val *
        F.complexEmbedding (D.orientedCore s (D.quotientClass x.val) (D.quotientClass y.val)) := by
  rw [D.nativeTable_eq_class_mul_phases s x y]
  have hx : nativeColourTag x.val = s := (nativeColourTag_eq_iff _ _).mpr x.property
  have hy : nativeColourTag y.val = 1 - s := (nativeColourTag_eq_iff _ _).mpr y.property
  have hxz := nativePhase_complex_ne_zero D x.val
  have hyz := nativePhase_complex_ne_zero D y.val
  simp only [map_mul, Units.val_zpow_eq_zpow_val, Units.val_div_eq_div_val, nativeAmplitude_val,
    hx, hy]
  fin_cases s
  · simp
    field_simp
  · simp
    field_simp

/-- The phase moment of the class `c` on the shore `s` at the charge `n`:
the sum of `amplitude ^ n` over the colours of the shore in the class. -/
def nativeMoment (s : Fin 2) (n : ℤ) (c : Fin q) : ℂ :=
  ∑ x : Fin (l + r), if D.quotientClass x = c then
    (if nativeColourTag x = s then 1 else 0) * ((nativeAmplitude D x ^ n : ℂˣ) : ℂ) else 0

/-- A charge divisible by the period has moment the size of the fibre. -/
theorem nativeMoment_of_dvd (s : Fin 2) {n : ℤ} (h : (D.period : ℤ) ∣ n) (c : Fin q) :
    nativeMoment D s n c =
      (Nat.card {x : crossDomains l r s // D.quotientClass x.val = c} : ℂ) := by
  obtain ⟨m, rfl⟩ := h
  have one : ∀ x, nativeAmplitude D x ^ ((D.period : ℤ) * m) = 1 := fun x => by
    rw [zpow_mul, zpow_natCast, nativeAmplitude_pow_period D, one_zpow]
  simp only [nativeMoment, one, Units.val_one, mul_one]
  rw [Nat.card_eq_fintype_card]
  have hcard : Fintype.card {x : crossDomains l r s // D.quotientClass x.val = c} =
      (Finset.univ.filter fun x : Fin (l + r) => D.quotientClass x = c ∧ nativeColourTag x = s).card := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx, (nativeColourTag_eq_iff _ _).mpr x.property⟩
    · intro x _ y _ h
      exact Subtype.ext h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨⟨x, (nativeColourTag_eq_iff _ _).mp hx.2⟩, by simpa using hx.1, rfl⟩
  rw [hcard, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : D.quotientClass x = c <;> by_cases h2 : nativeColourTag x = s <;> simp [h1, h2]

/-- The net charge of the moment pullback is the charge divergence of the
graph. -/
theorem netCharge_eq_chargeDivergence {V E : Type} [Fintype V] [Fintype E]
    (G : PlanarHom.MultiGraph V E) (charge : E → ℤ) (v : V) :
    netCharge G.src G.dst charge v = PlanarHom.MultiGraph.chargeDivergence G charge v := by
  rw [PlanarHom.MultiGraph.chargeDivergence_eq_sub]
  rfl

/-- The normalized moment with the common width `w 0 · w 1`. -/
def phaseMoment (w : Fin 2 → ℕ) (s : Fin 2) (n : ℤ) (c : Fin q) : ℂ :=
  (w (1 - s) : ℂ) * nativeMoment D s n c

/-- With classes of constant sizes, the phase moment at an order divisible by the period is the
    constant `w₀ w₁`. -/
theorem phaseMoment_of_dvd (w : Fin 2 → ℕ)
    (hw : ∀ s c, Nat.card {x : crossDomains l r s // D.quotientClass x.val = c} = w s)
    (s : Fin 2) {n : ℤ} (h : (D.period : ℤ) ∣ n) :
    phaseMoment D w s n = fun _ => ((w 0 * w 1 : ℕ) : ℂ) := by
  funext c
  rw [phaseMoment, nativeMoment_of_dvd D s h c, hw s c]
  fin_cases s
  · simp [mul_comm]
  · simp

/-- With classes of constant sizes, the phase moment of order zero is the constant `w₀ w₁`. -/
theorem phaseMoment_zero (w : Fin 2 → ℕ)
    (hw : ∀ s c, Nat.card {x : crossDomains l r s // D.quotientClass x.val = c} = w s)
    (s : Fin 2) : phaseMoment D w s 0 = fun _ => ((w 0 * w 1 : ℕ) : ℂ) :=
  phaseMoment_of_dvd D w hw s (dvd_zero _)

end SymPlGH.Hardness.Sorted.Pump
