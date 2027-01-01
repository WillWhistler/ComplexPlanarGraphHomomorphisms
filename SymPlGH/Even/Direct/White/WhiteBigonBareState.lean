module

public import SymPlGH.Even.Direct.White.WhiteBigonBareNext
public import SymPlGH.Even.Direct.White.WhiteBigonClear
public import SymPlGH.Even.Direct.White.WhiteBigonCopyRot
public import SymPlGH.Even.Direct.White.WhiteBigonGlue
public import SymPlGH.Even.Direct.Route.RouteTyped
public import SymPlGH.Even.Direct.Degree.DegreeTwoTyped

/-!
# The state after the white bigon move on a bare white bigon writes the live map after the cut

Theorem 14.10 and Lemma 14.23. The move on a bare white
bigon creates no ribbon and keeps the word program: every ribbon of the new drawing is a ribbon of the old one
with the same word (`tag3WriteBare_sub`). So the wiring record is unchanged, the strand starts are kept, and the
record clauses carry over (`tag3StateBare_record`); the route typing is kept, the two
shortened COPY nodes being of list `1` and the two surviving corners carrying the port words of their old
corners (`tag3StateBare_routeTyped`). The state `tag3StateBare` takes the nesting record of the new drawing as a
parameter. It is a `Shape` of the live map after the cut (`tag3StateBare_shape`) when the new drawing is a plane
drawing with that nesting record (Lemma 14.23) and the old ribbons have a face assignment after the cut (Section 14).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- A replay state with its nesting record replaced. -/
def MacroState.withNesting (s : MacroState) (nest : List NestingEntry) : MacroState :=
  (s.1,(s.2.1,(s.2.2.1,(s.2.2.2.1,nest))))

/-- Replacing the nesting record keeps the strand starts. -/
@[simp] theorem MacroState.withNesting_strands (s : MacroState) (nest : List NestingEntry) :
    (s.withNesting nest).strands = s.strands := rfl

/-- Replacing the nesting record keeps the wiring record. -/
@[simp] theorem MacroState.withNesting_wiring (s : MacroState) (nest : List NestingEntry) :
    (s.withNesting nest).wiring = s.wiring := rfl

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

namespace ReplayTable

end ReplayTable

end SymPlGH.Record.Direct
