module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCubeTernaryBase
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryRawProbe
public import SymPlGH.Bridge.Palette.PaletteUnaryHeadTwo

/-!
# Physical five-probe consequence of Cai–Fu Lemma 7.4

Five independent actual positive unary probes cannot all give
product-type contractions of a non-product ternary. A failed
contraction at any physical port is an actual right binary by a
planar unary collar. Only genuine cyclic turns are used to move
the middle or last port to the head; the resulting middle binary
transpose is checked explicitly.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

/-- An actual positive unary attached to the first port of an
actual right ternary realizes the exact raw contraction. -/
theorem caiFuFirstRawContraction_actual
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (unary : Fin 2 → P.K)
    (hsource : table ∈ actualBoundaryValues P.palette 3
      (fun _ : Fin 3 => false))
    (hprobe : unaryBoundaryValue unary ∈
      actualBoundaryValues P.palette 1 ![true]) :
    caiFuTernaryFirstRawContraction table unary ∈
      actualBoundaryValues P.palette 2
        (fun _ : Fin 2 => false) := by
  have hphysical := actualBoundaryValues_unaryCollarFirst
    P.palette 2 (fun _ : Fin 3 => false)
    table unary hsource (by simpa using hprobe)
  have htable :
      (fun boundary : Fin 2 → Fin 2 =>
        ∑ state : Fin 2,
          table (Fin.cons state boundary) * unary state) =
        caiFuTernaryFirstRawContraction table unary := by
    funext boundary
    have hbits : boundary = ![boundary 0, boundary 1] := by
      funext port
      fin_cases port <;> rfl
    rw [hbits]
    simp [caiFuTernaryFirstRawContraction,
      Fin.sum_univ_two]
    ring
  simpa only [htable] using hphysical

/-- The failed raw first-port contraction is an actual
non-product right binary with a costed exact substitution query. -/
theorem caiFuFirstRawNonproduct_binaryQuery
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (unary : Fin 2 → P.K)
    (hsource : table ∈ actualBoundaryValues P.palette 3
      (fun _ : Fin 3 => false))
    (hprobe : unaryBoundaryValue unary ∈
      actualBoundaryValues P.palette 1 ![true])
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryFirstRawContraction table unary))) :
    CaiFuActualNonproductBinaryQuery P := by
  let binary := caiFuTernaryFirstRawContraction table unary
  have hactual := caiFuFirstRawContraction_actual
    P table unary hsource hprobe
  refine ⟨binary, hactual, hnot, ?_⟩
  exact ⟨caiFuBinaryCoreStructuredFiniteQueryOfMem
    P binary 1 (by norm_num)
      (by simpa only [one_mul] using hactual)⟩

/-- One cyclic turn moves the last raw contraction to the
first port with the same ordered binary table. -/
theorem caiFuLastFirst_firstRaw
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (unary : Fin 2 → P.K) :
    caiFuTernaryFirstRawContraction
      (caiFuTernaryPermute caiFuTernaryLastFirst table)
      unary =
    caiFuTernaryLastRawContraction table unary := by
  funext bits
  have hbits : bits = ![bits 0, bits 1] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  simp [caiFuTernaryFirstRawContraction,
    caiFuTernaryLastRawContraction,
    caiFuTernaryLastFirst_table]

/-- Two cyclic turns move the middle raw contraction to the
first port; the two retained bits appear in transposed order. -/
theorem caiFuRotateTwice_firstRaw
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (unary : Fin 2 → P.K) :
    caiFuTernaryFirstRawContraction
      (caiFuTernaryPermute caiFuTernaryLastFirst
        (caiFuTernaryPermute caiFuTernaryLastFirst table))
      unary =
    caiFuBinaryTranspose
      (caiFuTernaryMiddleRawContraction table unary) := by
  funext bits
  have hbits : bits = ![bits 0, bits 1] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  simp [caiFuTernaryFirstRawContraction,
    caiFuTernaryMiddleRawContraction,
    caiFuBinaryTranspose,
    caiFuTernaryLastFirst_table]

/-- A failed last-port raw probe gives an actual non-product
binary after one physical cyclic turn. -/
theorem caiFuLastRawNonproduct_binaryQuery
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (unary : Fin 2 → P.K)
    (hsource : table ∈ actualBoundaryValues P.palette 3
      (fun _ : Fin 3 => false))
    (hprobe : unaryBoundaryValue unary ∈
      actualBoundaryValues P.palette 1 ![true])
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryLastRawContraction table unary))) :
    CaiFuActualNonproductBinaryQuery P := by
  let rotated :=
    caiFuTernaryPermute caiFuTernaryLastFirst table
  have hrotated :
      rotated ∈ actualBoundaryValues P.palette 3
        (fun _ : Fin 3 => false) := by
    simpa [rotated, caiFuTernaryCyclicTurns] using
      caiFuTernaryCyclicTurns_actual P table hsource 1
  have hnotRotated :
      ¬ FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryFirstRawContraction
            rotated unary)) := by
    simpa only [rotated,
      caiFuLastFirst_firstRaw] using hnot
  exact caiFuFirstRawNonproduct_binaryQuery
    P rotated unary hrotated hprobe hnotRotated

/-- A failed middle-port raw probe gives an actual non-product
binary after two physical cyclic turns. -/
theorem caiFuMiddleRawNonproduct_binaryQuery
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (unary : Fin 2 → P.K)
    (hsource : table ∈ actualBoundaryValues P.palette 3
      (fun _ : Fin 3 => false))
    (hprobe : unaryBoundaryValue unary ∈
      actualBoundaryValues P.palette 1 ![true])
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleRawContraction table unary))) :
    CaiFuActualNonproductBinaryQuery P := by
  let rotated :=
    caiFuTernaryPermute caiFuTernaryLastFirst
      (caiFuTernaryPermute caiFuTernaryLastFirst table)
  have hrotated :
      rotated ∈ actualBoundaryValues P.palette 3
        (fun _ : Fin 3 => false) := by
    simpa [rotated, caiFuTernaryCyclicTurns] using
      caiFuTernaryCyclicTurns_actual P table hsource 2
  have hnotRotated :
      ¬ FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryFirstRawContraction
            rotated unary)) := by
    intro hproduct
    change FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryFirstRawContraction
          (caiFuTernaryPermute caiFuTernaryLastFirst
            (caiFuTernaryPermute
              caiFuTernaryLastFirst table)) unary)) at hproduct
    rw [caiFuRotateTwice_firstRaw] at hproduct
    have hback := caiFuBinaryTranspose_productType
      P _ hproduct
    rw [caiFuBinaryTranspose_involutive] at hback
    exact hnot hback
  exact caiFuFirstRawNonproduct_binaryQuery
    P rotated unary hrotated hprobe hnotRotated

/-- Cai–Fu Lemma 7.4 as a physical fixed-palette consequence:
five independent actual positive unary probes force one actual
non-product right binary from any actual non-product right ternary.
The binary has a standard-TM2 one-symbol substitution query. -/
theorem caiFuFiveActualProbes_binaryQuery
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (unary : Fin 5 → Fin 2 → P.K)
    (hsource : table ∈ actualBoundaryValues P.palette 3
      (fun _ : Fin 3 => false))
    (hprobe : ∀ index : Fin 5,
      unaryBoundaryValue (unary index) ∈
        actualBoundaryValues P.palette 1 ![true])
    (hindependent : ∀ i j : Fin 5, i ≠ j →
      unary i 0 * unary j 1 -
        unary i 1 * unary j 0 ≠ 0)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table)) :
    CaiFuActualNonproductBinaryQuery P := by
  by_contra hnone
  have hproducts (index : Fin 5) :
      CaiFuTernaryRawProducts P table
        (unary index) := by
    refine ⟨?_, ?_, ?_⟩
    · by_contra hfailed
      exact hnone (caiFuFirstRawNonproduct_binaryQuery
        P table (unary index)
        hsource (hprobe index) hfailed)
    · by_contra hfailed
      exact hnone (caiFuMiddleRawNonproduct_binaryQuery
        P table (unary index)
        hsource (hprobe index) hfailed)
    · by_contra hfailed
      exact hnone (caiFuLastRawNonproduct_binaryQuery
        P table (unary index)
        hsource (hprobe index) hfailed)
  exact hnot (caiFuTernary_fiveIndependentRawProbes_productType
    P table unary hindependent hproducts)

end SymPlGH.Bridge
