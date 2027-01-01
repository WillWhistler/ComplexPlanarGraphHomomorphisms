module

public import SymPlGH.Problem.BlackLeaf.BlackLeafResolvedFreeze

/-!
# Freeze the retiring host with its current COPY layouts

An original flag in the resolved host names the current root and
both of its physical path tables, independently of the host's
representation by whole passage references.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode

/-- The freeze program with the live corner layout. -/
abbrev blackLeafLiveCornerFreezeProgram :=
  blackLeafResolvedFreezeProgram liveCornerLiteralRootInputBits liveCornerLiteralRootProgram

end SymPlGH.Record
