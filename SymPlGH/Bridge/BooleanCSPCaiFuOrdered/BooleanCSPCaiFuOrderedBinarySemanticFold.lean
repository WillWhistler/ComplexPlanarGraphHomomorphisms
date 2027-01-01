module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedBinaryMarkerFold
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalSubstitutionCumulative

/-!
# Exact semantic code of the uniform fixed-gadget marker trace

The bound-independent guarded TM2 sees only the physical raw code. Its
positive branch is the same selected replacement as the official
semantic elimination, for every larger bounded-copy palette. This
module identifies each step and then the complete final physical code.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity.TM2ThreadedListFold

variable (P : Presentation 2)
  (table : (Fin 2 → Fin 2) → P.K)
  {small large : ℕ}
  (actual : PaletteFormalBoundary
    (caiFuBoundedEQcPalette P.palette.right small)
    (fun _ : Fin 2 => false))
  (hle : small ≤ large)
  (scalar : P.K) (hscalar : scalar ≠ 0)
  (htable : ∀ ports : Fin 2 → Fin 2,
    actual.sourceValue ports = scalar * table ports)

def BooleanCSPCaiFuOrderedBinarySemanticFold.actualWide : PaletteFormalBoundary
    (caiFuBoundedEQcPresentation P large).palette
    (fun _ : Fin 2 => false) :=
  actual.widenCaiFuEQcBound hle
open BooleanCSPCaiFuOrderedBinarySemanticFold

theorem BooleanCSPCaiFuOrderedBinarySemanticFold.actualWide_sourceValue
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (ports : Fin 2 → Fin 2) :
    (actualWide P actual hle).sourceValue ports =
      scalar * table ports := by
  change (actual.widenCaiFuEQcBound hle).sourceValue ports = _
  rw [PaletteFormalBoundary.widenCaiFuEQcBound_sourceValue]
  exact htable ports

noncomputable def BooleanCSPCaiFuOrderedBinarySemanticFold.actualFamily
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    FixedPaletteSubstitution (caiFuBoundedEQcPresentation P large) []
      [caiFuBinaryCoreSignature table] :=
  caiFuBinaryCoreSubstitutionFamily
    (caiFuBoundedEQcPresentation P large) table
    (actualWide P actual hle) scalar hscalar
    (actualWide_sourceValue P table actual hle scalar htable)

/-- One semantic guarded replacement at the fixed source parity bound. -/
noncomputable def caiFuEQcBinarySemanticStep
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedEQcPresentation P large).palette.extend []
        [caiFuBinaryCoreSignature table])) :
    ClosedPalettePlaneCode
      ((caiFuBoundedEQcPresentation P large).palette.extend []
        [caiFuBinaryCoreSignature table]) :=
  if hp : 0 < foreignVertexCount
      (caiFuBoundedEQcPresentation P large).palette host.code then
    host.replaceForeign (caiFuBoundedEQcPresentation P large) []
      [caiFuBinaryCoreSignature table]
      (actualFamily P table actual hle scalar hscalar htable)
      (firstForeignVertex
        (caiFuBoundedEQcPresentation P large).palette host.code hp)
      (firstForeignVertex_foreign
        (caiFuBoundedEQcPresentation P large).palette host.code hp)
  else host

/-- Any erased-bound state whose bytes equal a certified source host
performs exactly that source host's next semantic physical insertion. -/
theorem CaiFuEQcBinaryHost.step_code_of_host
    (state : CaiFuEQcBinaryHost P table small)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedEQcPresentation P large).palette.extend []
        [caiFuBinaryCoreSignature table]))
    (hcode : state.val = host.code) :
    (state.step P table actual scalar hscalar htable).val =
      (caiFuEQcBinarySemanticStep P table actual hle scalar hscalar htable
        host).code := by
  let Q := caiFuBoundedEQcPresentation P large
  by_cases hp : 0 < foreignVertexCount Q.palette host.code
  · have hpresent :
        (caiFuActualForeignPresentProgram P).run state.val = true := by
      rw [hcode, caiFuEQcBinaryForeignPresentProgram_semantic]
      exact decide_eq_true hp
    rw [state.step_code P table actual scalar hscalar htable,
      dite_eq_left hpresent]
    have hinput : state.toPositive P table hpresent =
        CaiFuEQcBinaryPositiveHost.ofClosed P table large host hp := by
      apply Subtype.ext
      exact (state.toPositive_code P table hpresent).trans hcode
    rw [hinput]
    rw [caiFuEQcBinaryPositiveInsertionProgram_replaceForeign
      P table actual hle scalar hscalar
      (actualWide_sourceValue P table actual hle scalar htable) host hp]
    dsimp only [caiFuEQcBinarySemanticStep]
    split_ifs with h
    · rfl
    · exact False.elim (h hp)
  · have habsent :
        (caiFuActualForeignPresentProgram P).run state.val ≠ true := by
      have hzero : foreignVertexCount Q.palette host.code = 0 := by omega
      rw [hcode, caiFuEQcBinaryForeignPresentProgram_semantic, hzero]
      decide
    rw [state.step_code P table actual scalar hscalar htable,
      dite_eq_right habsent]
    dsimp only [caiFuEQcBinarySemanticStep]
    split_ifs with h
    · exact False.elim (hp h)
    · exact hcode

/-- The source-bound-specific semantic guarded trace. -/
noncomputable def caiFuEQcBinarySemanticStateAfter
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedEQcPresentation P large).palette.extend []
        [caiFuBinaryCoreSignature table]))
    (markers : List Unit) :
    ClosedPalettePlaneCode
      ((caiFuBoundedEQcPresentation P large).palette.extend []
        [caiFuBinaryCoreSignature table]) :=
  stateAfter
    (fun pair => caiFuEQcBinarySemanticStep P table actual hle
      scalar hscalar htable pair.1)
    host markers

/-- The uniform raw-backed trace and semantic source-bound-specific
trace print the same complete physical code at every prefix. -/
theorem caiFuEQcBinaryStateAfter_code_of_host
    (state : CaiFuEQcBinaryHost P table small)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedEQcPresentation P large).palette.extend []
        [caiFuBinaryCoreSignature table]))
    (hcode : state.val = host.code)
    (markers : List Unit) :
    (caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
      state markers).val =
    (caiFuEQcBinarySemanticStateAfter P table actual hle
      scalar hscalar htable host markers).code := by
  induction markers generalizing state host with
  | nil => simpa [caiFuEQcBinaryStateAfter,
      caiFuEQcBinarySemanticStateAfter, stateAfter] using hcode
  | cons marker rest ih =>
      change (caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
          (state.step P table actual scalar hscalar htable) rest).val =
        (caiFuEQcBinarySemanticStateAfter P table actual hle
          scalar hscalar htable
          (caiFuEQcBinarySemanticStep P table actual hle scalar hscalar
            htable host) rest).code
      exact ih _ _
        (state.step_code_of_host P table actual hle scalar hscalar
          htable host hcode)

private theorem caiFuEQcBinarySemanticStateAfter_finalCode_aux
    (n : ℕ)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedEQcPresentation P large).palette.extend []
        [caiFuBinaryCoreSignature table]))
    (hn : foreignVertexCount
      (caiFuBoundedEQcPresentation P large).palette host.code = n) :
    (caiFuEQcBinarySemanticStateAfter P table actual hle scalar hscalar
      htable host (List.replicate n ())).code =
      (eliminateForeignLabels (caiFuBoundedEQcPresentation P large) []
        [caiFuBinaryCoreSignature table]
        (actualFamily P table actual hle scalar hscalar htable)
        host).final.code := by
  revert host
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro host hn
    let Q := caiFuBoundedEQcPresentation P large
    let family := actualFamily P table actual hle scalar hscalar htable
    change foreignVertexCount Q.palette host.code = n at hn
    by_cases hzero : n = 0
    · have hhost : foreignVertexCount Q.palette host.code = 0 :=
        hn.trans hzero
      rw [hzero]
      simp only [List.replicate_zero]
      change host.code = _
      exact (eliminateForeignLabels_finalCode_zero Q []
        [caiFuBinaryCoreSignature table] family host hhost).symm
    · have hp : 0 < foreignVertexCount Q.palette host.code := by omega
      let next := host.replaceForeign Q []
        [caiFuBinaryCoreSignature table] family
        (firstForeignVertex Q.palette host.code hp)
        (firstForeignVertex_foreign Q.palette host.code hp)
      have hdrop := host.replaceForeign_foreignCount_add_one Q []
        [caiFuBinaryCoreSignature table] family
        (firstForeignVertex Q.palette host.code hp)
        (firstForeignVertex_foreign Q.palette host.code hp)
      have hnextCount : foreignVertexCount Q.palette next.code + 1 = n :=
        hdrop.trans hn
      have hlt : foreignVertexCount Q.palette next.code < n := by omega
      have hrep : List.replicate n () =
          () :: List.replicate
            (foreignVertexCount Q.palette next.code) () := by
        rw [← hnextCount, List.replicate_succ]
      have hstep : caiFuEQcBinarySemanticStep P table actual hle scalar
          hscalar htable host = next := by
        dsimp only [caiFuEQcBinarySemanticStep]
        split_ifs with h
        · rfl
        · exact False.elim (h hp)
      rw [hrep]
      change (caiFuEQcBinarySemanticStateAfter P table actual hle scalar
          hscalar htable
          (caiFuEQcBinarySemanticStep P table actual hle scalar hscalar
            htable host)
          (List.replicate (foreignVertexCount Q.palette next.code) ())
          ).code = _
      rw [hstep]
      rw [ih _ hlt next rfl]
      exact (eliminateForeignLabels_finalCode_step Q []
        [caiFuBinaryCoreSignature table] family host hp).symm

/-- With exactly the initial number of fixed exceptional rows, the
uniform raw-backed trace is literally the official semantic final
physical code, including zero-occurrence sources. -/
theorem caiFuEQcBinaryStateAfter_eliminate_finalCode
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedEQcPresentation P large).palette.extend []
        [caiFuBinaryCoreSignature table])) :
    (caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
      (CaiFuEQcBinaryHost.ofClosed P table hle host)
      (List.replicate (caiFuEQcBinaryForeignCount P host.code) ())).val =
      (eliminateForeignLabels (caiFuBoundedEQcPresentation P large) []
        [caiFuBinaryCoreSignature table]
        (actualFamily P table actual hle scalar hscalar htable)
        host).final.code := by
  rw [caiFuEQcBinaryStateAfter_code_of_host P table actual hle scalar
    hscalar htable (CaiFuEQcBinaryHost.ofClosed P table hle host) host
    rfl]
  rw [caiFuEQcBinaryForeignCount_semantic P table large host]
  exact caiFuEQcBinarySemanticStateAfter_finalCode_aux P table actual hle
    scalar hscalar htable _ host rfl

end SymPlGH.Bridge
