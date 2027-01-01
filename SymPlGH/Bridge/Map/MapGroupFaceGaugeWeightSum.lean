module

public import SymPlGH.Bridge.Map.MapGroupFaceGaugeChart
public import SymPlGH.Core.Finite.FiniteGroupPrefixRecord
public import SymPlGH.Core.Finite.FiniteGroupFaceRecordFunction
/-!
# Weighted face-gauge reindexing for finite maps

The normalized group-gauge chart changes variables in the finite
paired-dart sum. The bent face-record identity then changes each local
tensor factor. A closed vertex-rotation list and a rooted face-tree
certificate are explicit inputs. This theorem does not eliminate
residual edge variables or print a constraint instance.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core
open scoped Classical

variable {G R : Type} [Group G] [CommSemiring R]

/-- One local tensor with a closed cyclic rotation tour. The closure
proof only says the tour returns to its starting dart; a graph adapter
must certify that the local factors cover vertex orbits exactly once. -/
structure MapGroupLocalFactor (code : MapCode)
    (G R : Type) where
  start : Fin code.dartCount
  frontCount : ℕ
  closed : (code.rotation^[frontCount+1]) start = start
  tensor : (List G × G) → R

end SymPlGH.Bridge
