module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComplementRelativeSignSeries

/-!
# A three-port readout of one Boolean derivative defect

One source port carries the derivative bit. Every other source port
with a one in the selected mask shares the second bit, and all
remaining ports share the reference bit. Repeated identifications
are literal reindexing in the nonplanar CSP closure.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {K : Type} [Field K]

/-- Physical source-port identification for the relative minor. -/
def caiFuRelativeMinorIndex {arity : ℕ}
    (pivot : Fin arity) (mask : Fin arity → Fin 2) :
    Fin arity → Fin 3 :=
  fun port => if port = pivot then 0 else if mask port = 1 then 1 else 2

/-- The all-zero relative slice reads exactly the source vacuum. -/
theorem caiFuRelativeMinor_zero {arity : ℕ}
    (pivot : Fin arity) (mask : Fin arity → Fin 2) :
    (![0,0,0] : Fin 3 → Fin 2) ∘
      caiFuRelativeMinorIndex pivot mask = (fun _ => 0) := by
  funext port
  by_cases hp : port = pivot
  · simp [caiFuRelativeMinorIndex, hp]
  · by_cases hm : mask port = 1 <;>
      simp [caiFuRelativeMinorIndex, hp, hm]

/-- The first derivative point is the singleton pivot bit. -/
theorem caiFuRelativeMinor_pivot {arity : ℕ}
    (pivot : Fin arity) (mask : Fin arity → Fin 2) :
    (![1,0,0] : Fin 3 → Fin 2) ∘
      caiFuRelativeMinorIndex pivot mask =
        (fun port => if port = pivot then 1 else 0) := by
  funext port
  by_cases hp : port = pivot
  · simp [caiFuRelativeMinorIndex, hp]
  · by_cases hm : mask port = 1 <;>
      simp [caiFuRelativeMinorIndex, hp, hm]

/-- The second derivative point is the selected mask when that mask
does not use the pivot coordinate. -/
theorem caiFuRelativeMinor_mask {arity : ℕ}
    (pivot : Fin arity) (mask : Fin arity → Fin 2)
    (hmask : mask pivot = 0) :
    (![0,1,0] : Fin 3 → Fin 2) ∘
      caiFuRelativeMinorIndex pivot mask = mask := by
  funext port
  by_cases hp : port = pivot
  · subst port
    simp [caiFuRelativeMinorIndex, hmask]
  · have hbit : mask port = 0 ∨ mask port = 1 := by omega
    rcases hbit with h | h <;>
      simp [caiFuRelativeMinorIndex, hp, h]

/-- The fourth minor entry is the mask with the pivot toggled. -/
theorem caiFuRelativeMinor_maskPivot {arity : ℕ}
    (pivot : Fin arity) (mask : Fin arity → Fin 2)
    (_hmask : mask pivot = 0) :
    (![1,1,0] : Fin 3 → Fin 2) ∘
      caiFuRelativeMinorIndex pivot mask =
        (fun port => if port = pivot then 1 else mask port) := by
  funext port
  by_cases hp : port = pivot
  · subst port
    simp [caiFuRelativeMinorIndex]
  · have hbit : mask port = 0 ∨ mask port = 1 := by omega
    rcases hbit with h | h <;>
      simp [caiFuRelativeMinorIndex, hp, h]

/-- A literal first-difference defect yields a scaled disequality in
the original language. The selected negative entry supplies the
relative sign pair, and the three-port minor preserves its two
columns and cross-product defect. -/
theorem caiFuComplementInvariant_derivativeDefect_realizable
    {arity : ℕ} (L : WeightedLanguage K 2)
    (f : (Fin arity → Fin 2) → K)
    (hreal : NonplanarRealizable L arity f)
    (hcomplement : ∀ word : Fin arity → Fin 2,
      f (fun port => word port + 1) = f word)
    (hsquares : ∀ word : Fin arity → Fin 2,
      f word ^ 2 = f (fun _ => 0) ^ 2)
    (pivot : Fin arity) (mask : Fin arity → Fin 2)
    (hmask : mask pivot = 0)
    (hdefect :
      f (fun _ => 0) *
          f (fun port => if port = pivot then 1 else mask port) ≠
        f mask * f (fun port => if port = pivot then 1 else 0))
    (hfull : ∀ word, f word ≠ 0)
    (negativePoint : Fin arity → Fin 2)
    (hnegative : f negativePoint = -f (fun _ => 0)) :
    NonplanarRealizable L 2
      (fun bits => if bits 0 = bits 1 then 0 else
        (4 : K) * f (fun _ => 0) ^ 2 * f mask) := by
  let g : (Fin 3 → Fin 2) → K :=
    fun bits => f (bits ∘ caiFuRelativeMinorIndex pivot mask)
  have hgreal : NonplanarRealizable L 3 g :=
    hreal.reindex (caiFuRelativeMinorIndex pivot mask)
  have hgcomplement (bits : Fin 3 → Fin 2) :
      g (fun port => bits port + 1) = g bits := by
    change f ((fun port => bits port + 1) ∘
        caiFuRelativeMinorIndex pivot mask) =
      f (bits ∘ caiFuRelativeMinorIndex pivot mask)
    have heq : ((fun port => bits port + 1) ∘
        caiFuRelativeMinorIndex pivot mask) =
      fun port => (bits ∘ caiFuRelativeMinorIndex pivot mask) port + 1 := rfl
    rw [heq, hcomplement]
  have hzero : g ![0,0,0] = f (fun _ => 0) := by
    exact congrArg f (caiFuRelativeMinor_zero pivot mask)
  have hpivot : g ![1,0,0] =
      f (fun port => if port = pivot then 1 else 0) := by
    exact congrArg f (caiFuRelativeMinor_pivot pivot mask)
  have hmaskRead : g ![0,1,0] = f mask := by
    exact congrArg f (caiFuRelativeMinor_mask pivot mask hmask)
  have hmaskPivot : g ![1,1,0] =
      f (fun port => if port = pivot then 1 else mask port) := by
    exact congrArg f (caiFuRelativeMinor_maskPivot pivot mask hmask)
  have hcolumnZero : g ![0,0,0] ^ 2 = g ![1,0,0] ^ 2 := by
    rw [hzero, hpivot,
      hsquares (fun port => if port = pivot then 1 else 0)]
  have hcolumnOne : g ![0,1,0] ^ 2 = g ![1,1,0] ^ 2 := by
    rw [hmaskRead, hmaskPivot, hsquares mask,
      hsquares (fun port => if port = pivot then 1 else mask port)]
  have hdet : g ![0,0,0] * g ![1,1,0] ≠
      g ![0,1,0] * g ![1,0,0] := by
    simpa only [hzero, hpivot, hmaskRead, hmaskPivot] using hdefect
  have hlast : g ![1,1,0] ≠ 0 := by
    rw [hmaskPivot]
    exact hfull _
  have hcross : g ![0,0,0] * g ![1,1,0] =
      -(g ![0,1,0] * g ![1,0,0]) := by
    exact caiFuSignedBinaryCross_of_det
      (fun bits : Fin 2 → Fin 2 => g ![bits 0,bits 1,0])
      hcolumnZero hcolumnOne hdet
  have hsign : NonplanarRealizable L 2
      (caiFuRelativeSignPair (f (fun _ => 0))) :=
    caiFuComplementInvariant_twoClassSign_realizable
      L f hreal hcomplement negativePoint hnegative
  have hminor := caiFuComplementInvariant_relativeSeries_realizable
    L g hgreal (f (fun _ => 0)) hsign hgcomplement
    hcolumnZero hcolumnOne hcross hlast
  convert hminor using 1
  funext bits
  simp only [hzero, hmaskRead]
  ring_nf

end SymPlGH.Bridge
