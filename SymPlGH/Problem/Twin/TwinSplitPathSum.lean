module

public import SymPlGH.Problem.Twin.TwinSplitPackageSum

/-!
# Class-equality path sums

Pinning the first labelled colour to a quotient class and joining
successive labelled colours by `1_tw` forces the entire path into that
class. The full labelled-colour sum then factors into independent class
moments. This is the class-constraint calculation in the splitting
construction before its loop and planar drawing steps.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open Classical

end SymPlGH.GHStatement
