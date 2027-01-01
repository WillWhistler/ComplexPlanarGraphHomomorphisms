module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFixedActualGuardedStep
public import SymPlGH.Bridge.Gadget.GadgetForeignMarkerMachine
public import SymPlGH.Bridge.Gadget.GadgetSubstitutionSize

/-!
# Literal count of fixed exceptional ternary rows

The bounded-copy palette may change with the source, but every foreign
physical vertex has the same appended right label.  Counting that
literal word gives an input-independent natural measure for the
guarded machine and its bounded marker fold.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

/-- Count the fixed appended right label in the raw physical code. -/
def caiFuActualForeignCount
    (P : Presentation 2)
    (code : LabelledCode (fun _ => Bool × ℕ)) : ℕ :=
  (paletteLabels code).count (true, P.palette.right.length)

/-- The foreign count of a host code counts its foreign vertices. -/
theorem caiFuActualForeignCount_semantic
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    (large : ℕ)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedCopyPresentation P large).palette.extend []
        [caiFuActualTernarySignature table])) :
    caiFuActualForeignCount P host.code =
      foreignVertexCount (caiFuBoundedCopyPresentation P large).palette
        host.code := by
  rw [foreignVertexCount_eq_paletteLabels_countP]
  unfold caiFuActualForeignCount
  rw [List.count_eq_countP]
  apply List.countP_congr
  intro label hmem
  obtain ⟨vertex, hvertex⟩ := List.mem_ofFn.mp hmem
  subst label
  simpa only [beq_iff_eq, decide_eq_true_eq] using
    (caiFuActualForeignLabel_iff P table large host vertex).symm

/-- The bound-independent guarded step removes one literal exceptional
label when one exists and otherwise leaves the count zero. -/
theorem CaiFuActualHost.step_foreignCount
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right small)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (state : CaiFuActualHost P table small) :
    caiFuActualForeignCount P
      (state.step P table actual scalar hscalar htable).val =
      caiFuActualForeignCount P state.val - 1 := by
  let large := Classical.choose state.property
  have hlarge := Classical.choose_spec state.property
  let host := Classical.choose hlarge.2
  have hcode := Classical.choose_spec hlarge.2
  let Q := caiFuBoundedCopyPresentation P large
  by_cases hp : 0 < foreignVertexCount Q.palette host.code
  · have hpresent :
        (caiFuActualForeignPresentProgram P).run state.val = true := by
      rw [← hcode, caiFuActualForeignPresentProgram_semantic]
      exact decide_eq_true hp
    rw [state.step_code P table actual scalar hscalar htable,
      dite_eq_left hpresent]
    have hinput : state.toPositive P table hpresent =
        CaiFuActualPositiveHost.ofClosed P table large host hp := by
      apply Subtype.ext
      exact (state.toPositive_code P table hpresent).trans hcode.symm
    rw [hinput]
    have htableWide : ∀ ports : Fin 3 → Fin 2,
        (actual.widenCaiFuCopyBound hlarge.1).sourceValue ports =
          scalar * table ports := by
      intro ports
      rw [PaletteFormalBoundary.widenCaiFuCopyBound_sourceValue]
      exact htable ports
    rw [caiFuActualPositiveInsertionProgram_replaceForeign
      P table actual hlarge.1 scalar hscalar htableWide host hp]
    have hdrop := host.replaceForeign_foreignCount_add_one
      Q [] [caiFuActualTernarySignature table]
      (caiFuActualTernaryPhysicalFamily Q table
        (actual.widenCaiFuCopyBound hlarge.1)
        scalar hscalar htableWide)
      (firstForeignVertex Q.palette host.code hp)
      (firstForeignVertex_foreign Q.palette host.code hp)
    have hnext := caiFuActualForeignCount_semantic P table large
      (host.replaceForeign Q [] [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily Q table
          (actual.widenCaiFuCopyBound hlarge.1)
          scalar hscalar htableWide)
        (firstForeignVertex Q.palette host.code hp)
        (firstForeignVertex_foreign Q.palette host.code hp))
    have hcurrent := caiFuActualForeignCount_semantic P table large host
    have hstate : caiFuActualForeignCount P state.val =
        foreignVertexCount Q.palette host.code :=
      (congrArg (caiFuActualForeignCount P) hcode).symm.trans hcurrent
    change caiFuActualForeignCount P
      (host.replaceForeign Q [] [caiFuActualTernarySignature table]
        (caiFuActualTernaryPhysicalFamily Q table
          (actual.widenCaiFuCopyBound hlarge.1)
          scalar hscalar htableWide)
        (firstForeignVertex Q.palette host.code hp)
        (firstForeignVertex_foreign Q.palette host.code hp)).code =
      foreignVertexCount Q.palette
        (host.replaceForeign Q [] [caiFuActualTernarySignature table]
          (caiFuActualTernaryPhysicalFamily Q table
            (actual.widenCaiFuCopyBound hlarge.1)
            scalar hscalar htableWide)
          (firstForeignVertex Q.palette host.code hp)
          (firstForeignVertex_foreign Q.palette host.code hp)).code at hnext
    rw [hnext, hstate]
    omega
  · have habsent :
        (caiFuActualForeignPresentProgram P).run state.val ≠ true := by
      have hzero : foreignVertexCount Q.palette host.code = 0 := by omega
      rw [← hcode, caiFuActualForeignPresentProgram_semantic, hzero]
      decide
    rw [state.step_code P table actual scalar hscalar htable,
      dite_eq_right habsent]
    have hzero : foreignVertexCount Q.palette host.code = 0 := by omega
    have hcount := caiFuActualForeignCount_semantic P table large host
    have hstate : caiFuActualForeignCount P state.val = 0 :=
      (congrArg (caiFuActualForeignCount P) hcode).symm.trans
        (hcount.trans hzero)
    simp [hstate]

end SymPlGH.Bridge
