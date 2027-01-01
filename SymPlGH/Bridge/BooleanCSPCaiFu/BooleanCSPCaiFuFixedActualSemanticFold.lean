module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFixedActualMarkerFold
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
  (table : (Fin 3 → Fin 2) → P.K)
  {small large : ℕ}
  (actual : PaletteFormalBoundary
    (caiFuBoundedCopyPalette P.palette.right small)
    (fun _ : Fin 3 => false))
  (hle : small ≤ large)
  (scalar : P.K) (hscalar : scalar ≠ 0)
  (htable : ∀ ports : Fin 3 → Fin 2,
    actual.sourceValue ports = scalar * table ports)

def BooleanCSPCaiFuFixedActualSemanticFold.actualWide : PaletteFormalBoundary
    (caiFuBoundedCopyPresentation P large).palette
    (fun _ : Fin 3 => false) :=
  actual.widenCaiFuCopyBound hle
open BooleanCSPCaiFuFixedActualSemanticFold

theorem BooleanCSPCaiFuFixedActualSemanticFold.actualWide_sourceValue
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (ports : Fin 3 → Fin 2) :
    (actualWide P actual hle).sourceValue ports =
      scalar * table ports := by
  change (actual.widenCaiFuCopyBound hle).sourceValue ports = _
  rw [PaletteFormalBoundary.widenCaiFuCopyBound_sourceValue]
  exact htable ports

noncomputable def BooleanCSPCaiFuFixedActualSemanticFold.actualFamily
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    FixedPaletteSubstitution (caiFuBoundedCopyPresentation P large) []
      [caiFuActualTernarySignature table] :=
  caiFuActualTernaryPhysicalFamily
    (caiFuBoundedCopyPresentation P large) table
    (actualWide P actual hle) scalar hscalar
    (actualWide_sourceValue P table actual hle scalar htable)

/-- One semantic guarded replacement at the fixed source copy bound. -/
noncomputable def caiFuActualSemanticStep
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedCopyPresentation P large).palette.extend []
        [caiFuActualTernarySignature table])) :
    ClosedPalettePlaneCode
      ((caiFuBoundedCopyPresentation P large).palette.extend []
        [caiFuActualTernarySignature table]) :=
  if hp : 0 < foreignVertexCount
      (caiFuBoundedCopyPresentation P large).palette host.code then
    host.replaceForeign (caiFuBoundedCopyPresentation P large) []
      [caiFuActualTernarySignature table]
      (actualFamily P table actual hle scalar hscalar htable)
      (firstForeignVertex
        (caiFuBoundedCopyPresentation P large).palette host.code hp)
      (firstForeignVertex_foreign
        (caiFuBoundedCopyPresentation P large).palette host.code hp)
  else host

/-- Any erased-bound state whose bytes equal a certified source host
performs exactly that source host's next semantic physical insertion. -/
theorem CaiFuActualHost.step_code_of_host
    (state : CaiFuActualHost P table small)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedCopyPresentation P large).palette.extend []
        [caiFuActualTernarySignature table]))
    (hcode : state.val = host.code) :
    (state.step P table actual scalar hscalar htable).val =
      (caiFuActualSemanticStep P table actual hle scalar hscalar htable
        host).code := by
  let Q := caiFuBoundedCopyPresentation P large
  by_cases hp : 0 < foreignVertexCount Q.palette host.code
  · have hpresent :
        (caiFuActualForeignPresentProgram P).run state.val = true := by
      rw [hcode, caiFuActualForeignPresentProgram_semantic]
      exact decide_eq_true hp
    rw [state.step_code P table actual scalar hscalar htable,
      dite_eq_left hpresent]
    have hinput : state.toPositive P table hpresent =
        CaiFuActualPositiveHost.ofClosed P table large host hp := by
      apply Subtype.ext
      exact (state.toPositive_code P table hpresent).trans hcode
    rw [hinput]
    rw [caiFuActualPositiveInsertionProgram_replaceForeign
      P table actual hle scalar hscalar
      (actualWide_sourceValue P table actual hle scalar htable) host hp]
    dsimp only [caiFuActualSemanticStep]
    split_ifs with h
    · rfl
    · exact False.elim (h hp)
  · have habsent :
        (caiFuActualForeignPresentProgram P).run state.val ≠ true := by
      have hzero : foreignVertexCount Q.palette host.code = 0 := by omega
      rw [hcode, caiFuActualForeignPresentProgram_semantic, hzero]
      decide
    rw [state.step_code P table actual scalar hscalar htable,
      dite_eq_right habsent]
    dsimp only [caiFuActualSemanticStep]
    split_ifs with h
    · exact False.elim (hp h)
    · exact hcode

/-- The source-bound-specific semantic guarded trace. -/
noncomputable def caiFuActualSemanticStateAfter
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedCopyPresentation P large).palette.extend []
        [caiFuActualTernarySignature table]))
    (markers : List Unit) :
    ClosedPalettePlaneCode
      ((caiFuBoundedCopyPresentation P large).palette.extend []
        [caiFuActualTernarySignature table]) :=
  stateAfter
    (fun pair => caiFuActualSemanticStep P table actual hle
      scalar hscalar htable pair.1)
    host markers

/-- The uniform raw-backed trace and semantic source-bound-specific
trace print the same complete physical code at every prefix. -/
theorem caiFuActualStateAfter_code_of_host
    (state : CaiFuActualHost P table small)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedCopyPresentation P large).palette.extend []
        [caiFuActualTernarySignature table]))
    (hcode : state.val = host.code)
    (markers : List Unit) :
    (caiFuActualStateAfter P table actual scalar hscalar htable
      state markers).val =
    (caiFuActualSemanticStateAfter P table actual hle
      scalar hscalar htable host markers).code := by
  induction markers generalizing state host with
  | nil => simpa [caiFuActualStateAfter,
      caiFuActualSemanticStateAfter, stateAfter] using hcode
  | cons marker rest ih =>
      change (caiFuActualStateAfter P table actual scalar hscalar htable
          (state.step P table actual scalar hscalar htable) rest).val =
        (caiFuActualSemanticStateAfter P table actual hle
          scalar hscalar htable
          (caiFuActualSemanticStep P table actual hle scalar hscalar
            htable host) rest).code
      exact ih _ _
        (state.step_code_of_host P table actual hle scalar hscalar
          htable host hcode)

private theorem caiFuActualSemanticStateAfter_finalCode_aux
    (n : ℕ)
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedCopyPresentation P large).palette.extend []
        [caiFuActualTernarySignature table]))
    (hn : foreignVertexCount
      (caiFuBoundedCopyPresentation P large).palette host.code = n) :
    (caiFuActualSemanticStateAfter P table actual hle scalar hscalar
      htable host (List.replicate n ())).code =
      (eliminateForeignLabels (caiFuBoundedCopyPresentation P large) []
        [caiFuActualTernarySignature table]
        (actualFamily P table actual hle scalar hscalar htable)
        host).final.code := by
  revert host
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro host hn
    let Q := caiFuBoundedCopyPresentation P large
    let family := actualFamily P table actual hle scalar hscalar htable
    change foreignVertexCount Q.palette host.code = n at hn
    by_cases hzero : n = 0
    · have hhost : foreignVertexCount Q.palette host.code = 0 :=
        hn.trans hzero
      rw [hzero]
      simp only [List.replicate_zero]
      change host.code = _
      exact (eliminateForeignLabels_finalCode_zero Q []
        [caiFuActualTernarySignature table] family host hhost).symm
    · have hp : 0 < foreignVertexCount Q.palette host.code := by omega
      let next := host.replaceForeign Q []
        [caiFuActualTernarySignature table] family
        (firstForeignVertex Q.palette host.code hp)
        (firstForeignVertex_foreign Q.palette host.code hp)
      have hdrop := host.replaceForeign_foreignCount_add_one Q []
        [caiFuActualTernarySignature table] family
        (firstForeignVertex Q.palette host.code hp)
        (firstForeignVertex_foreign Q.palette host.code hp)
      have hnextCount : foreignVertexCount Q.palette next.code + 1 = n :=
        hdrop.trans hn
      have hlt : foreignVertexCount Q.palette next.code < n := by omega
      have hrep : List.replicate n () =
          () :: List.replicate
            (foreignVertexCount Q.palette next.code) () := by
        rw [← hnextCount, List.replicate_succ]
      have hstep : caiFuActualSemanticStep P table actual hle scalar
          hscalar htable host = next := by
        dsimp only [caiFuActualSemanticStep]
        split_ifs with h
        · rfl
        · exact False.elim (h hp)
      rw [hrep]
      change (caiFuActualSemanticStateAfter P table actual hle scalar
          hscalar htable
          (caiFuActualSemanticStep P table actual hle scalar hscalar
            htable host)
          (List.replicate (foreignVertexCount Q.palette next.code) ())
          ).code = _
      rw [hstep]
      rw [ih _ hlt next rfl]
      exact (eliminateForeignLabels_finalCode_step Q []
        [caiFuActualTernarySignature table] family host hp).symm

/-- With exactly the initial number of fixed exceptional rows, the
uniform raw-backed trace is literally the official semantic final
physical code, including zero-occurrence sources. -/
theorem caiFuActualStateAfter_eliminate_finalCode
    (host : ClosedPalettePlaneCode
      ((caiFuBoundedCopyPresentation P large).palette.extend []
        [caiFuActualTernarySignature table])) :
    (caiFuActualStateAfter P table actual scalar hscalar htable
      (CaiFuActualHost.ofClosed P table hle host)
      (List.replicate (caiFuActualForeignCount P host.code) ())).val =
      (eliminateForeignLabels (caiFuBoundedCopyPresentation P large) []
        [caiFuActualTernarySignature table]
        (actualFamily P table actual hle scalar hscalar htable)
        host).final.code := by
  rw [caiFuActualStateAfter_code_of_host P table actual hle scalar
    hscalar htable (CaiFuActualHost.ofClosed P table hle host) host
    rfl]
  rw [caiFuActualForeignCount_semantic P table large host]
  exact caiFuActualSemanticStateAfter_finalCode_aux P table actual hle
    scalar hscalar htable _ host rfl

end SymPlGH.Bridge
