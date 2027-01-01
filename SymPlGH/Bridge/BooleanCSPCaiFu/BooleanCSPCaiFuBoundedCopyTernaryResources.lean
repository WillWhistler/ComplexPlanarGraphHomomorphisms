module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuForwardCopyIncidence
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualBinaryTernaryResources

/-!
# The ternary copy resource in every sufficiently large bounded host

The direct-copy palette selected from a physical incidence code
contains a literal degree-three equality corolla as soon as its bound
is at least two. Existing binary right symbols are inherited without
changing their labels or tables.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open scoped Classical

variable {F : Type} [Field F]

/-- The direct three-port copy table is Boolean equality. -/
theorem caiFuCopySignature_three_table
    (x y z : Fin 2) :
    (caiFuCopySignature (F := F) 3).table ![x, y, z] =
      if x = y ∧ y = z then 1 else 0 := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp [caiFuCopySignature, funext_iff, Fin.forall_fin_succ]

def caiFuTernaryCopyOfGet
    (palette : Palette F 2)
    (label : Fin palette.left.length)
    (sig : Statement.Signature F 2)
    (hget : palette.left.get label = sig)
    (harity : sig.arity = 3)
    (htable : ∀ x y z : Fin 2,
      sig.table (![x, y, z] ∘ Fin.cast harity) =
        if x = y ∧ y = z then 1 else 0) :
    CaiFuTernaryCopyResource palette := by
  cases hget
  exact ⟨label, harity, htable⟩

/-- The bounded direct-copy palette literally lists degree-three
equality whenever its maximum bound is at least two. -/
def caiFuBoundedCopyTernaryResource
    (right : List (Statement.Signature F 2))
    (maxArity : ℕ) (hbound : 2 ≤ maxArity) :
    CaiFuTernaryCopyResource
      (caiFuBoundedCopyPalette right maxArity) := by
  let label : Fin (caiFuBoundedCopyPalette right maxArity).left.length :=
    ⟨3, by simp [caiFuBoundedCopyPalette]; omega⟩
  have hget :
      (caiFuBoundedCopyPalette right maxArity).left.get label =
        caiFuCopySignature 3 := by
    simp [label, caiFuBoundedCopyPalette,
      List.get_eq_getElem, List.getElem_map,
      List.getElem_range]
  exact caiFuTernaryCopyOfGet
    (caiFuBoundedCopyPalette right maxArity) label
    (caiFuCopySignature 3) hget rfl
    (by intro x y z
        exact caiFuCopySignature_three_table (F := F) x y z)

/-- Widen the input-paid copy palette while retaining the same
ordered physical network. The minimum degree-three resource can
therefore be supplied even for a source with very few edges. -/
theorem caiFuLeftArityRelabel_copyWellFormed_le
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource
      (right.map
        (Holographic.rightSignature
          (caiFuHadamardMatrix (F := F)))))
    (maxArity : ℕ)
    (hmax : input.val.edgeCount ≤ maxArity) :
    (caiFuLeftArityRelabel input.val).WellFormed
      (caiFuBoundedCopyPalette right maxArity) := by
  let code := input.val
  have hsmall := caiFuLeftArityRelabel_copyWellFormed
    right input
  rcases hsmall with ⟨_hleftValid, hrightValid,
    hleftOnce, hrightOnce⟩
  have hdegree := code.row_degree_le_edgeCount
    input.property.leftOnce input.property.rightOnce
  refine ⟨?_, ?_, hleftOnce, hrightOnce⟩
  · intro row hrow
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
    have hdegreeOld := hdegree.1 old hold
    have hbound : old.ports.length < maxArity + 2 := by
      change old.ports.length ≤ input.val.edgeCount at hdegreeOld
      omega
    refine ⟨?_, ?_⟩
    · simpa [caiFuLeftArityRelabel, caiFuBoundedCopyPalette,
        RawCode.mapRowLabels, Row.mapLabel] using hbound
    · change old.ports.length =
        ((caiFuBoundedCopyPalette right maxArity).left.get
          ⟨old.ports.length, by
            simp [caiFuBoundedCopyPalette]; omega⟩).arity
      simp [caiFuBoundedCopyPalette, List.get_eq_getElem,
        List.getElem_map, List.getElem_range,
        caiFuCopySignature]
  · intro row hrow
    exact hrightValid row hrow

/-- The arbitrary-language direct-copy planar host may always be
given a bound at least two, so its palette contains literal ternary
equality for the binary-to-ternary substitution. -/
def caiFuForwardCopyPlaneInputWithTernary
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right)) :
    PlaneInput
      (caiFuBoundedCopyPresentation P
        ((caiFuForwardIncidenceSource P input).val.edgeCount + 2)) := by
  let forward := caiFuForwardIncidenceSource P input
  exact ⟨caiFuLeftArityRelabel forward.val,
    ⟨caiFuLeftArityRelabel_copyWellFormed_le
      P.palette.right forward (forward.val.edgeCount + 2)
      (by omega),
      caiFuLeftArityRelabel_isPlane
        forward.val forward.property.plane⟩⟩

end SymPlGH.Bridge
