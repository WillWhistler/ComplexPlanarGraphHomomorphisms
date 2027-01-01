module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedBinaryGuardedStep
public import SymPlGH.Bridge.Gadget.GadgetForeignMarkerMachine
public import SymPlGH.Bridge.Gadget.GadgetSubstitutionSize

/-!
# Literal count of fixed exceptional binary rows

The bounded-parity palette may change with the source, but every foreign
physical vertex has the same appended right label.  Counting that
literal word gives an input-independent natural measure for the
guarded machine and its bounded marker fold.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

/-- Count the fixed appended right label in the raw physical code. -/
def caiFuEQcBinaryForeignCount
    (P : Presentation 2)
    (code : LabelledCode (fun _ => Bool × ℕ)) : ℕ :=
  (paletteLabels code).count (true, P.palette.right.length)

/-- The binary foreign count of a host code counts its foreign vertices. -/
theorem caiFuEQcBinaryForeignCount_semantic
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    (large : ℕ)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedEQcPresentation P large).palette.extend []
        [caiFuBinaryCoreSignature table])) :
    caiFuEQcBinaryForeignCount P host.code =
      foreignVertexCount (caiFuBoundedEQcPresentation P large).palette
        host.code := by
  rw [foreignVertexCount_eq_paletteLabels_countP]
  unfold caiFuEQcBinaryForeignCount
  rw [List.count_eq_countP]
  apply List.countP_congr
  intro label hmem
  obtain ⟨vertex, hvertex⟩ := List.mem_ofFn.mp hmem
  subst label
  simpa only [beq_iff_eq, decide_eq_true_eq] using
    (caiFuEQcBinaryForeignLabel_iff P table large host vertex).symm

/-- The bound-independent guarded step removes one literal exceptional
label when one exists and otherwise leaves the count zero. -/
theorem CaiFuEQcBinaryHost.step_foreignCount
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (state : CaiFuEQcBinaryHost P table small) :
    caiFuEQcBinaryForeignCount P
      (state.step P table actual scalar hscalar htable).val =
      caiFuEQcBinaryForeignCount P state.val - 1 := by
  let large := Classical.choose state.property
  have hlarge := Classical.choose_spec state.property
  let host := Classical.choose hlarge.2
  have hcode := Classical.choose_spec hlarge.2
  let Q := caiFuBoundedEQcPresentation P large
  by_cases hp : 0 < foreignVertexCount Q.palette host.code
  · have hpresent :
        (caiFuActualForeignPresentProgram P).run state.val = true := by
      rw [← hcode, caiFuEQcBinaryForeignPresentProgram_semantic]
      exact decide_eq_true hp
    rw [state.step_code P table actual scalar hscalar htable,
      dite_eq_left hpresent]
    have hinput : state.toPositive P table hpresent =
        CaiFuEQcBinaryPositiveHost.ofClosed P table large host hp := by
      apply Subtype.ext
      exact (state.toPositive_code P table hpresent).trans hcode.symm
    rw [hinput]
    have htableWide : ∀ ports : Fin 2 → Fin 2,
        (actual.widenCaiFuEQcBound hlarge.1).sourceValue ports =
          scalar * table ports := by
      intro ports
      rw [PaletteFormalBoundary.widenCaiFuEQcBound_sourceValue]
      exact htable ports
    rw [caiFuEQcBinaryPositiveInsertionProgram_replaceForeign
      P table actual hlarge.1 scalar hscalar htableWide host hp]
    have hdrop := host.replaceForeign_foreignCount_add_one
      Q [] [caiFuBinaryCoreSignature table]
      (caiFuBinaryCoreSubstitutionFamily Q table
        (actual.widenCaiFuEQcBound hlarge.1)
        scalar hscalar htableWide)
      (firstForeignVertex Q.palette host.code hp)
      (firstForeignVertex_foreign Q.palette host.code hp)
    have hnext := caiFuEQcBinaryForeignCount_semantic P table large
      (host.replaceForeign Q [] [caiFuBinaryCoreSignature table]
        (caiFuBinaryCoreSubstitutionFamily Q table
          (actual.widenCaiFuEQcBound hlarge.1)
          scalar hscalar htableWide)
        (firstForeignVertex Q.palette host.code hp)
        (firstForeignVertex_foreign Q.palette host.code hp))
    have hcurrent := caiFuEQcBinaryForeignCount_semantic P table large host
    have hstate : caiFuEQcBinaryForeignCount P state.val =
        foreignVertexCount Q.palette host.code :=
      (congrArg (caiFuEQcBinaryForeignCount P) hcode).symm.trans hcurrent
    change caiFuEQcBinaryForeignCount P
      (host.replaceForeign Q [] [caiFuBinaryCoreSignature table]
        (caiFuBinaryCoreSubstitutionFamily Q table
          (actual.widenCaiFuEQcBound hlarge.1)
          scalar hscalar htableWide)
        (firstForeignVertex Q.palette host.code hp)
        (firstForeignVertex_foreign Q.palette host.code hp)).code =
      foreignVertexCount Q.palette
        (host.replaceForeign Q [] [caiFuBinaryCoreSignature table]
          (caiFuBinaryCoreSubstitutionFamily Q table
            (actual.widenCaiFuEQcBound hlarge.1)
            scalar hscalar htableWide)
          (firstForeignVertex Q.palette host.code hp)
          (firstForeignVertex_foreign Q.palette host.code hp)).code at hnext
    rw [hnext, hstate]
    omega
  · have habsent :
        (caiFuActualForeignPresentProgram P).run state.val ≠ true := by
      have hzero : foreignVertexCount Q.palette host.code = 0 := by omega
      rw [← hcode, caiFuEQcBinaryForeignPresentProgram_semantic, hzero]
      decide
    rw [state.step_code P table actual scalar hscalar htable,
      dite_eq_right habsent]
    have hzero : foreignVertexCount Q.palette host.code = 0 := by omega
    have hcount := caiFuEQcBinaryForeignCount_semantic P table large host
    have hstate : caiFuEQcBinaryForeignCount P state.val = 0 :=
      (congrArg (caiFuEQcBinaryForeignCount P) hcode).symm.trans
        (hcount.trans hzero)
    simp [hstate]

end SymPlGH.Bridge
