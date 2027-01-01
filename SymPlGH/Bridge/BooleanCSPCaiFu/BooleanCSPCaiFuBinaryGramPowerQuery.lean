module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualBinaryGramWire
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWStarterFromLeftFactor
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardRightResources
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreSubstitution

/-!
# Paid powers of an actual binary Gram and a finite-order EQ₂ query

The checked width-one label printer repeats the actual Gram through
left EQ₂. If one positive Gram power is a nonzero scalar identity,
the generic fixed-right substitution removes one temporarily named
right EQ₂ in a single planar query. The hypothesis is exact: no
finite-order conclusion is inferred from nonsingularity alone.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Reduction.Exact
open scoped Matrix

variable (P : Presentation 2)
variable (copy : CaiFuNamedLeftCopyTwo P.palette)
variable (right : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))

/-- Give the Gram the matrix instance before taking powers. -/
def caiFuBinaryLeftGramMatrix (binary : Fin 2 → Fin 2 → P.K) :
    Matrix (Fin 2) (Fin 2) P.K :=
  caiFuBinaryLeftGram binary

/-- A literal planar chain of one or more two-copy Gram blocks. -/
noncomputable def caiFuBinaryGramPowerBoundary (markers : List Unit) :
    PaletteFormalBoundary P.palette (fun _ : Fin 2 => false) :=
  chosenWidthOneRightStarterBoundary P.palette
    (caiFuActualBinaryLeftGramBoundary copy right)
    (chosenWidthOneFactorTransfer P.palette
      (caiFuActualBinaryLeftGramBoundary copy right) copy.boundary)
    markers

/-- Standard-TM2 printer for the literal labels and shape of every
Gram chain. The marker list pays the number of repetitions. -/
noncomputable def caiFuBinaryGramPowerProgram :
    Program (List Unit)
      (PaletteLabelledOpenBoundary P.palette (fun _ : Fin 2 => false))
      (listBitEncoding unitBitEncoding)
      (paletteLabelledOpenBoundaryEncoding P.palette
        (fun _ : Fin 2 => false)) :=
  chosenWidthOneFactorStarterProgram P.palette
    (caiFuActualBinaryLeftGramBoundary copy right) copy.boundary
    (canonicalSignatureEncoding (valueBitEncoding P) 2)

/-- The binary Gram power program writes the boundary of the requested Gram power. -/
theorem caiFuBinaryGramPowerProgram_exact (markers : List Unit) :
    (caiFuBinaryGramPowerProgram P copy right).run markers =
      PaletteLabelledOpenBoundary.ofBoundary
        (caiFuBinaryGramPowerBoundary P copy right markers) :=
  chosenWidthOneFactorStarterProgram_exact P.palette
    (caiFuActualBinaryLeftGramBoundary copy right) copy.boundary
    (canonicalSignatureEncoding (valueBitEncoding P) 2) markers

/-- The ordered external tensor is exactly a positive matrix power
of the symmetric two-copy Gram. -/
theorem caiFuBinaryGramPowerBoundary_value
    (binary : Fin 2 → Fin 2 → P.K)
    (htable : ∀ u v : Fin 2,
      right.sourceValue ![u,v] = binary u v)
    (markers : List Unit) (u v : Fin 2) :
    (caiFuBinaryGramPowerBoundary P copy right markers).sourceValue ![u,v] =
      ((caiFuBinaryLeftGramMatrix P binary) ^ (markers.length + 1)) u v := by
  let G : Matrix (Fin 2) (Fin 2) P.K := caiFuBinaryLeftGramMatrix P binary
  let I : Matrix (Fin 2) (Fin 2) P.K := 1
  have hG : G.IsSymm := by
    ext x y
    exact caiFuBinaryLeftGram_symmetric binary y x
  have hI : I.IsSymm := by
    simp [I]
  have hGtable (x y : Fin 2) :
      (caiFuActualBinaryLeftGramBoundary copy right).sourceValue ![x,y] =
        G x y :=
    caiFuActualBinaryLeftGramBoundary_value copy right binary htable x y
  have hItable (x y : Fin 2) :
      copy.boundary.sourceValue ![x,y] = I x y := by
    rw [copy.boundary_table]
    simp [I, Matrix.one_apply]
  have h := chosenWidthOneFactorStarter_value P.palette
    (caiFuActualBinaryLeftGramBoundary copy right) copy.boundary
    (canonicalSignatureEncoding (valueBitEncoding P) 2)
    G I hG hI hGtable hItable markers u v
  change (caiFuBinaryGramPowerBoundary P copy right markers).sourceValue ![u,v] = _ at h
  rw [Matrix.mul_one] at h
  change (caiFuBinaryGramPowerBoundary P copy right markers).sourceValue ![u,v] =
    (G ^ (markers.length + 1)) u v
  rw [pow_succ]
  exact h

/-- A finite projective-order Gram power physically supplies the
named right EQ₂ and its exact inverse scalar correction. -/
noncomputable def caiFuBinaryGramFiniteOrderEqualityQuery
    (binary : Fin 2 → Fin 2 → P.K)
    (htable : ∀ u v : Fin 2,
      right.sourceValue ![u,v] = binary u v)
    (markers : List Unit) (scalar : P.K) (hscalar : scalar ≠ 0)
    (hpower :
      ((caiFuBinaryLeftGramMatrix P binary) ^ (markers.length + 1)) =
        scalar • (1 : Matrix (Fin 2) (Fin 2) P.K)) :
    StructuredFiniteQuery
      (planeInputBitEncoding
        (P.extend [] [caiFuRightEqualitySignature]))
      (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget
        (P.extend [] [caiFuRightEqualitySignature]))
      (planarHolantTarget P) := by
  let actual := caiFuBinaryGramPowerBoundary P copy right markers
  apply caiFuRightSignatureStructuredFiniteQuery P
    caiFuRightEqualitySignature actual scalar hscalar
  intro ports
  change Fin 2 → Fin 2 at ports
  have hbits : ports = ![ports 0, ports 1] := by
    funext port
    fin_cases port <;> rfl
  dsimp only [actual]
  rw [hbits]
  change (caiFuBinaryGramPowerBoundary P copy right markers).sourceValue
    ![ports 0,ports 1] = scalar * (if ports 0 = ports 1 then 1 else 0)
  rw [caiFuBinaryGramPowerBoundary_value P copy right binary htable]
  have hentry := congrFun (congrFun hpower (ports 0)) (ports 1)
  simpa [caiFuRightEqualitySignature, Matrix.one_apply] using hentry

end SymPlGH.Bridge
