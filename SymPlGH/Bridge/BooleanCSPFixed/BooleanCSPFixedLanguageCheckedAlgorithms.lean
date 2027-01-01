module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceWeightedProductFP
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPolynomialClass
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceAffineSupportFP
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageHolographicMatchgateFP

/-!
# Common exact evaluator interface for checked planar Boolean CSP cases

The product, affine, and Hadamard-matchgate algorithms have separate
source theorems.  This module presents their common output on the same
fully encoded planar-incidence source.  It states the actual fixed
witnesses used by each program.  In particular, the
matchgate branch requires the physical right resource and a whole
bordered-matchgate chart. These witnesses are stated without identifying them
with the published Cai–Fu classes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Core.Gaussian
open scoped Matrix

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- One exact standard-TM2 evaluator for the checked finite language
and its fully encoded planar-incidence input. -/
structure FixedLanguageCheckedAlgorithm where
  program : Program
    (FixedLanguageRawPlanarIncidenceSource P language) P.K
    (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
    (valueBitEncoding P)
  exact : ∀ input : FixedLanguageRawPlanarIncidenceSource P language,
    program.run input =
      fixedLanguageRawPlanarIncidenceCSPValue P language input

/-- A checked exact program immediately gives the source-level FP
predicate for the same input and output encodings. -/
theorem FixedLanguageCheckedAlgorithm.inFP
    (algorithm : FixedLanguageCheckedAlgorithm P language) :
    InFP
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue P language) := by
  have hfun : fixedLanguageRawPlanarIncidenceCSPValue P language =
      algorithm.program.run := by
    funext input
    exact (algorithm.exact input).symm
  rw [hfun]
  exact algorithm.program.polytime

/-- Reuse the checked product-type evaluator on this source. -/
noncomputable def FixedLanguageCheckedAlgorithm.ofProductType
    (data : FixedLanguageProductTypeData P language) :
    FixedLanguageCheckedAlgorithm P language where
  program := fixedLanguageRawPlanarIncidenceWeightedProductProgram
    P language data
  exact := fixedLanguageRawPlanarIncidenceWeightedProductProgram_exact
    P language data

end SymPlGH.Bridge
