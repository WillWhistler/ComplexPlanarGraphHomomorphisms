module

public import SymPlGH.Core.Native.NativeWordLocatedCut

/-!
# Retain the original addressed interval between two cuts

The second cut is in the actual suffix produced by the first.
Both cuts append instructions and keep every original address.
-/

@[expose] public section

namespace SymPlGH.NativeOwner.WordDag

variable {A : Type*} {n : ℕ} (d : WordDag A n)

/-- The three ordered pieces of a single original addressed word. -/
structure AddressedInterval (root : Fin n) (start finish : ℕ) where
  extension : Extension d
  before : Fin extension.size
  middle : Fin extension.size
  after : Fin extension.size
  beforeRead : extension.dag.read before = (d.read root).take start
  middleRead : extension.dag.read middle = ((d.read root).drop start).take (finish-start)
  afterRead : extension.dag.read after = (d.read root).drop finish

variable {d}

end SymPlGH.NativeOwner.WordDag
