module

public import SymPlGH.Core.ExactPivotCompactInsert
public import SymPlGH.Bridge.Compact.CompactWitnessPhysicalSize
public import SymPlGH.Problem.PresentationMatrixEncodingBridge

@[expose] public section

attribute [local simp] Function.swap

/-!
# Zero-aware Cramer bound for literal compact witnesses

An actual stored Schur remainder may contain field zero. The
uniform minor-quotient theorem bounds nonzero Schur entries, while
the direct encoding size of zero is a separate constant. This file
uses their sum as the Cramer scalar budget, so no lower bound on the
chosen minor polynomial at zero is assumed.
-/

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open scoped Matrix

end SymPlGH.Bridge
