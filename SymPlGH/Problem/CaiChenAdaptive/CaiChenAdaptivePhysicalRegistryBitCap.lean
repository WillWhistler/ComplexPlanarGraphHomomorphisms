module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalWeightedReturns
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveTerminalCacheMiss
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveExactCacheHit
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackBounds
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchBitCap

/-!
# Bit envelope for a growing weighted-ray registry

Finite type bounds the number of registered rays by the fixed domain
size. Every stored row is an actual marginal, so a uniform encoded
bound on individual exact marginal scalars bounds the entire physical
registry. This isolates the numeric bit-cost resource needed by the
capped adaptive fold from the bounded stack and cache.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement

noncomputable abbrev CaiChenAdaptivePhysicalRegistryBitCap.RowEncoding
    {d : ℕ} (P : Presentation d) :=
  listBitEncoding P.bitEncoding
open CaiChenAdaptivePhysicalRegistryBitCap

noncomputable abbrev RegistryEncoding
    {d : ℕ} (P : Presentation d) :=
  listBitEncoding (RowEncoding P)

/-- Encoded size allowance for at most `d` actual marginal rows,
each with `d` scalars of at most `scalarBits` bits. -/
def adaptiveRegistryBitBudget
    (d scalarBits : ℕ) : ℕ :=
  2 * (d *
    (2 * (d * (scalarBits + 1) + 1) + 1) + 1)

/-- A pointwise bound on exact marginal scalar encodings bounds the
entire registered ray table. The registry rows must be actual;
finite type supplies the separate `rows.length ≤ d` premise. -/
theorem actualMarginalRayRegistry_size_le
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (hlength : registry.rows.length ≤ d)
    (scalarBits : ℕ)
    (hscalarBits : ∀ tuple : Fin n → Fin d,
      ∀ colour : Fin d,
      P.bitEncoding.size
        ((nonplanarRowVector f tuple) colour) ≤
          scalarBits) :
    (RegistryEncoding P).size
      (registry.rows.map List.ofFn) ≤
        adaptiveRegistryBitBudget d scalarBits := by
  have hentry : ∀ row ∈ registry.rows,
      (RowEncoding P).size (List.ofFn row) ≤
        2 * (d * (scalarBits + 1) + 1) := by
    intro row hrow
    obtain ⟨tuple, hactual, _⟩ :=
      registry.actual row hrow
    have hscalar : ∀ value ∈ List.ofFn row,
        P.bitEncoding.size value ≤
          scalarBits := by
      intro value hvalue
      obtain ⟨colour, rfl⟩ :=
        List.mem_ofFn.mp hvalue
      rw [hactual]
      exact hscalarBits tuple colour
    simpa only [List.length_ofFn] using
      listBitEncoding_size_le P.bitEncoding
        (List.ofFn row) scalarBits hscalar
  have hmapped : ∀ row ∈
      registry.rows.map List.ofFn,
      (RowEncoding P).size row ≤
        2 * (d * (scalarBits + 1) + 1) := by
    intro row hrow
    obtain ⟨actual, hactual, rfl⟩ :=
      List.mem_map.mp hrow
    exact hentry actual hactual
  have hsize := listBitEncoding_size_le
    (RowEncoding P)
    (registry.rows.map List.ofFn)
    (2 * (d * (scalarBits + 1) + 1))
    hmapped
  calc
    (RegistryEncoding P).size
        (registry.rows.map List.ofFn) ≤
      2 * ((registry.rows.map List.ofFn).length *
        (2 * (d * (scalarBits + 1) + 1) + 1) +
        1) := hsize
    _ ≤ adaptiveRegistryBitBudget d scalarBits := by
      simp only [List.length_map,
        adaptiveRegistryBitBudget]
      gcongr

/-- Fixed-domain bit envelope for the exact partial adaptive cache. -/
def adaptivePhysicalCacheBitBudget
    (d n : ℕ) : ℕ :=
  2 * ((n + 1) *
    (2 * (2 ^ d *
      (2 * (d *
        (finBitEncodingUniformBound d + 1) + 1) +
        1) + 1) + 1) + 1)

/-- A numeric scalar bound plus the proved fixed-domain physical
stack/cache bounds gives an explicit complete mutable-state cap. -/
def adaptivePhysicalSearchBitBudget
    (d n scalarBits : ℕ) : ℕ :=
  4 +
    2 * adaptiveRegistryBitBudget d scalarBits +
    4 * physicalTypeSearchStackBitBudget d n +
    2 * adaptivePhysicalCacheBitBudget d n +
    physicalTypeSearchRowBitBudget d

/-- The only numeric premise is the bound on exact marginal scalar
encodings. The registry's finite-type length bound, exact partial
cache, bounded stack, and duplicate-free last row pay for the rest. -/
theorem adaptivePhysicalSearchState_size_le_cap
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (hlength : registry.rows.length ≤ d)
    (scalarBits : ℕ)
    (hscalarBits : ∀ tuple : Fin n → Fin d,
      ∀ colour : Fin d,
      P.bitEncoding.size
        ((nonplanarRowVector f tuple) colour) ≤
          scalarBits)
    (stack : List (PhysicalTypeStackFrame d))
    (hstack : IsBoundedPhysicalTypeStack
      d n stack)
    (cache : List (List (List (Fin d))))
    (hcache : IsExactAdaptiveTypeCache P f
      registry cache)
    (lastRow : List (Fin d))
    (hlast : lastRow.Nodup) :
    (adaptivePhysicalSearchStateEncoding P).size
      (registry.rows.map List.ofFn,
        ((stack, cache), lastRow)) ≤
      adaptivePhysicalSearchBitBudget
        d n scalarBits := by
  have hreg :
      (listBitEncoding
        (listBitEncoding P.bitEncoding)).size
          (registry.rows.map List.ofFn) ≤
        adaptiveRegistryBitBudget d scalarBits :=
    actualMarginalRayRegistry_size_le
      P f registry hlength scalarBits hscalarBits
  have hs : (physicalTypeStackEncoding d).size
      stack ≤ physicalTypeSearchStackBitBudget d n := by
    simpa only [physicalTypeSearchStackBitBudget] using
      boundedPhysicalTypeStack_size_le d n stack hstack
  have hc :
      (listBitEncoding
        (listBitEncoding
          (listBitEncoding
            (finBitEncoding d)))).size cache ≤
        adaptivePhysicalCacheBitBudget d n := by
    simpa only [adaptivePhysicalCacheBitBudget] using
      exactAdaptiveTypeCache_size_le
        P f registry cache hcache
  have hr :
      (listBitEncoding (finBitEncoding d)).size
        lastRow ≤ physicalTypeSearchRowBitBudget d := by
    simpa only [physicalTypeSearchRowBitBudget] using
      physicalTypeRow_size_le d lastRow hlast
  simp only [adaptivePhysicalSearchStateEncoding,
    physicalTypeSearchStateEncoding,
    prodBitEncoding_size]
  change
    2 * (listBitEncoding
      (listBitEncoding P.bitEncoding)).size
        (registry.rows.map List.ofFn) + 1 +
      (2 * (2 *
        (physicalTypeStackEncoding d).size stack +
          1 +
        (listBitEncoding
          (listBitEncoding
            (listBitEncoding
              (finBitEncoding d)))).size cache) +
        1 +
        (listBitEncoding
          (finBitEncoding d)).size lastRow) ≤ _
  unfold adaptivePhysicalSearchBitBudget
  omega

end SymPlGH.Problem.CaiChen
