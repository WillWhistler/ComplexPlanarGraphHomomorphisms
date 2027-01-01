module

public import SymPlGH.Paper.OrderEightFamily.Reject

/-!
# Rejected orbits of Section 46.4: `K₄` less an edge and the wheel

Each orbit has infinite type: for its representative, the value of `K₄` less the edge between
the terminals (`bridgeValue`) or of the wheel with four spokes (`wheelValue`) has two nonzero
entries of different absolute values.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH.Paper

/-- Rejected orbit 0: order 8, 66 normalised matrices, gadget W1. -/
def rejected00Word : List (ZMod 4) :=
  [0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 2, 2, 1, 1, 1, 1, 0, 0, 2, 2, 1, 1, 1, 1, 2, 2, 0, 0, 1, 1, 1, 1, 2, 2, 0, 0, 1, 1, 1, 1]

theorem rejected00_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected00Word) :=
  not_finiteType_bridge rejected00Word 1 1 1 1 1 0 0  ![0, 0] ![0, 4] ⟨16, 16⟩ ⟨0, 32⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 1: order 8, 36 normalised matrices, gadget W1. -/
def rejected01Word : List (ZMod 4) :=
  [0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 1, 1, 3, 3, 0, 0, 0, 0, 1, 1, 3, 3, 0, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 0, 3, 3, 1, 1, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0]

theorem rejected01_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected01Word) :=
  not_finiteType_bridge rejected01Word 1 1 1 1 1 0 0  ![0, 0] ![0, 2] ⟨32, 0⟩ ⟨16, -16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 2: order 8, 832 normalised matrices, gadget W1. -/
def rejected02Word : List (ZMod 4) :=
  [0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 2, 2, 0, 2, 0, 2, 0, 0, 2, 2, 2, 0, 2, 0, 0, 2, 0, 2, 1, 1, 1, 1, 0, 2, 2, 0, 1, 3, 3, 1, 2, 0, 0, 2, 1, 3, 3, 1, 2, 0, 2, 0, 1, 1, 1, 1]

theorem rejected02_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected02Word) :=
  not_finiteType_bridge rejected02Word 1 1 1 1 1 0 0  ![0, 0] ![0, 4] ⟨8, 8⟩ ⟨0, 16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 3: order 8, 440 normalised matrices, gadget W1. -/
def rejected03Word : List (ZMod 4) :=
  [0, 0, 0, 0, 0, 0, 2, 2, 0, 1, 0, 1, 3, 3, 0, 0, 0, 0, 2, 2, 0, 2, 0, 2, 0, 1, 2, 3, 3, 1, 2, 0, 0, 3, 0, 3, 1, 1, 0, 0, 0, 3, 2, 1, 1, 3, 2, 0, 2, 0, 0, 2, 0, 2, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0]

theorem rejected03_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected03Word) :=
  not_finiteType_bridge rejected03Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨16, 0⟩ ⟨8, -8⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 4: order 8, 264 normalised matrices, gadget W1. -/
def rejected04Word : List (ZMod 4) :=
  [0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 2, 2, 3, 2, 1, 0, 0, 2, 1, 3, 0, 0, 0, 0, 0, 2, 3, 1, 2, 0, 2, 1, 1, 3, 0, 2, 3, 1, 3, 2, 2, 2, 0, 0, 1, 0, 3, 3, 3, 1, 0, 2, 3, 3, 3]

theorem rejected04_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected04Word) :=
  not_finiteType_bridge rejected04Word 1 1 1 1 1 0 0  ![0, 0] ![0, 2] ⟨12, -4⟩ ⟨-4, -4⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 5: order 8, 144 normalised matrices, gadget W1. -/
def rejected05Word : List (ZMod 4) :=
  [0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 2, 3, 0, 1, 0, 0, 2, 2, 1, 0, 3, 2, 0, 0, 2, 2, 3, 2, 1, 0, 0, 2, 1, 3, 1, 1, 1, 1, 1, 3, 0, 2, 1, 3, 1, 3, 2, 0, 3, 1, 1, 1, 1, 1, 3, 1, 2, 0, 1, 3, 1, 3]

theorem rejected05_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected05Word) :=
  not_finiteType_bridge rejected05Word 1 1 1 1 1 0 0  ![0, 0] ![0, 4] ⟨8, -8⟩ ⟨0, -16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 6: order 8, 360 normalised matrices, gadget W1. -/
def rejected06Word : List (ZMod 4) :=
  [0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 2, 2, 3, 2, 1, 0, 0, 0, 2, 2, 3, 2, 1, 0, 2, 2, 1, 3, 0, 2, 0, 0, 2, 2, 3, 1, 2, 2, 2, 1, 3, 3, 0, 2, 3, 3, 3, 2, 2, 2, 2, 2, 3, 0, 1, 3, 1, 1, 0, 2, 3, 1, 3]

theorem rejected06_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected06Word) :=
  not_finiteType_bridge rejected06Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨-4, -4⟩ ⟨12, -4⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 7: order 8, 720 normalised matrices, gadget W1. -/
def rejected07Word : List (ZMod 4) :=
  [0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 2, 2, 3, 2, 1, 0, 0, 2, 0, 0, 3, 0, 1, 0, 2, 0, 1, 3, 0, 0, 0, 0, 2, 0, 3, 1, 2, 0, 2, 1, 3, 3, 0, 2, 1, 3, 1, 2, 2, 0, 0, 0, 3, 2, 1, 3, 1, 1, 0, 2, 1, 1, 1]

theorem rejected07_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected07Word) :=
  not_finiteType_bridge rejected07Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨12, 4⟩ ⟨-4, 4⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 8: order 8, 528 normalised matrices, gadget W1. -/
def rejected08Word : List (ZMod 4) :=
  [0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 2, 2, 3, 2, 1, 0, 0, 2, 2, 2, 1, 0, 3, 0, 2, 2, 1, 3, 0, 2, 0, 0, 2, 2, 3, 1, 2, 2, 2, 1, 3, 1, 0, 2, 1, 1, 1, 2, 2, 0, 2, 2, 1, 2, 3, 3, 1, 3, 0, 2, 1, 3, 1]

theorem rejected08_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected08Word) :=
  not_finiteType_bridge rejected08Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨-4, 4⟩ ⟨12, 4⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 9: order 8, 192 normalised matrices, gadget W1. -/
def rejected09Word : List (ZMod 4) :=
  [0, 0, 0, 0, 0, 1, 2, 3, 0, 1, 0, 2, 3, 0, 0, 0, 0, 0, 1, 3, 2, 2, 0, 2, 0, 2, 3, 1, 0, 2, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 1, 0, 2, 2, 0, 0, 3, 2, 2, 0, 0, 0, 0, 3, 0, 1, 3, 0, 2, 2, 0, 2, 1, 0]

theorem rejected09_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected09Word) :=
  not_finiteType_bridge rejected09Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨16, 0⟩ ⟨-8, 8⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 10: order 8, 312 normalised matrices, gadget W1. -/
def rejected10Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 0, 2, 3, 3, 0, 2, 0, 0, 2, 1, 0, 2, 1, 0, 1, 1, 3, 0, 3, 1, 0, 1, 1, 1, 3, 2, 1, 3, 2, 1, 2, 2, 0, 1, 0, 2, 1, 2, 2, 2, 2, 0, 1, 1, 2, 0]

theorem rejected10_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected10Word) :=
  not_finiteType_bridge rejected10Word 1 1 1 1 1 0 0  ![0, 0] ![0, 2] ⟨4, -4⟩ ⟨4, 12⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 11: order 8, 264 normalised matrices, gadget W1. -/
def rejected11Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 0, 2, 3, 3, 0, 2, 0, 0, 2, 3, 0, 2, 3, 0, 1, 1, 3, 0, 1, 3, 0, 1, 1, 1, 3, 2, 3, 1, 2, 1, 2, 2, 0, 3, 0, 2, 3, 2, 2, 2, 2, 0, 1, 1, 2, 0]

theorem rejected11_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected11Word) :=
  not_finiteType_bridge rejected11Word 1 1 1 1 1 0 0  ![0, 0] ![0, 2] ⟨4, -12⟩ ⟨4, 4⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 12: order 8, 624 normalised matrices, gadget W1. -/
def rejected12Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 0, 2, 3, 3, 0, 2, 0, 0, 2, 0, 3, 3, 2, 0, 0, 2, 0, 1, 0, 2, 1, 0, 1, 3, 3, 0, 1, 3, 0, 3, 1, 3, 3, 2, 3, 1, 2, 3, 2, 0, 2, 1, 0, 2, 1, 2, 2, 2, 0, 0, 3, 3, 2, 2]

theorem rejected12_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected12Word) :=
  not_finiteType_bridge rejected12Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨4, 12⟩ ⟨4, -4⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 13: order 8, 528 normalised matrices, gadget W1. -/
def rejected13Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 0, 2, 3, 3, 0, 2, 0, 0, 2, 0, 3, 3, 2, 0, 0, 2, 0, 3, 0, 2, 3, 0, 1, 3, 3, 0, 3, 1, 0, 3, 1, 3, 3, 2, 1, 3, 2, 3, 2, 0, 2, 3, 0, 2, 3, 2, 2, 2, 0, 0, 3, 3, 2, 2]

theorem rejected13_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected13Word) :=
  not_finiteType_bridge rejected13Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨4, 4⟩ ⟨4, -12⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 14: order 8, 24 normalised matrices, gadget W1. -/
def rejected14Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 1, 2, 0, 2, 0, 1, 0, 1, 0, 2, 2, 0, 1, 0, 0, 2, 2, 0, 1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 0, 1, 2, 0, 1, 0, 0, 0, 2, 2, 0, 1, 0, 2, 0, 0, 1, 2, 1, 0, 0, 0, 2, 1, 0]

theorem rejected14_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected14Word) :=
  not_finiteType_bridge rejected14Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨16, 0⟩ ⟨16, 16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 15: order 8, 24 normalised matrices, gadget W1. -/
def rejected15Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 2, 2, 1, 1, 0, 0, 0, 2, 2, 3, 0, 2, 2, 3, 0, 2, 3, 2, 2, 0, 3, 2, 1, 1, 0, 2, 0, 0, 2, 0, 1, 1, 2, 0, 0, 0, 0, 2, 2, 0, 2, 3, 2, 0, 2, 3, 2, 0, 3, 2, 0, 2, 3, 2]

theorem rejected15_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected15Word) :=
  not_finiteType_bridge rejected15Word 1 1 1 1 1 0 0  ![0, 0] ![0, 2] ⟨0, -16⟩ ⟨-16, -16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 16: order 8, 24 normalised matrices, gadget W1. -/
def rejected16Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 2, 3, 0, 2, 0, 3, 0, 2, 0, 3, 2, 0, 0, 3, 0, 3, 3, 2, 2, 2, 2, 0, 1, 0, 2, 2, 2, 0, 1, 2, 1, 2, 0, 2, 0, 2, 1, 2, 2, 0, 0, 2, 1, 1, 0, 0, 2, 3, 3, 0, 2, 2, 0, 2]

theorem rejected16_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected16Word) :=
  not_finiteType_bridge rejected16Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨16, -16⟩ ⟨16, 0⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 17: order 8, 72 normalised matrices, gadget W1. -/
def rejected17Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 2, 2, 0, 2, 0, 3, 0, 2, 0, 3, 0, 0, 2, 3, 2, 0, 0, 3, 0, 3, 3, 2, 2, 2, 2, 0, 1, 0, 2, 2, 0, 2, 1, 2, 1, 2, 0, 2, 2, 0, 1, 2, 2, 0, 0, 2, 1, 1, 0, 0, 2, 3, 3, 0, 2, 2, 0, 2]

theorem rejected17_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected17Word) :=
  not_finiteType_bridge rejected17Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨16, -16⟩ ⟨0, -16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 18: order 8, 152 normalised matrices, gadget W1. -/
def rejected18Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 3, 3, 0, 0, 0, 0, 1, 1, 3, 3, 0, 0, 1, 3, 0, 3, 0, 1, 0, 0, 3, 1, 2, 3, 2, 1, 1, 1, 0, 2, 3, 0, 3, 2, 1, 1, 3, 3, 0, 2, 2, 0, 3, 3, 0, 2, 3, 2, 3, 0, 3, 3, 1, 1, 2, 0, 0, 2]

theorem rejected18_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected18Word) :=
  not_finiteType_bridge rejected18Word 1 1 1 1 1 0 0  ![0, 0] ![0, 2] ⟨12, -4⟩ ⟨-4, -4⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 19: order 8, 200 normalised matrices, gadget W1. -/
def rejected19Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 3, 3, 0, 0, 2, 2, 1, 3, 1, 3, 0, 2, 1, 1, 3, 0, 2, 3, 0, 2, 1, 1, 3, 0, 2, 3, 1, 1, 3, 3, 2, 0, 2, 0, 1, 3, 0, 0, 0, 3, 1, 0, 3, 1, 2, 2, 2, 1, 3, 2, 3, 3, 3, 3, 0, 0, 2, 2]

theorem rejected19_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected19Word) :=
  not_finiteType_bridge rejected19Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨4, 12⟩ ⟨4, -4⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 20: order 8, 352 normalised matrices, gadget W1. -/
def rejected20Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 3, 3, 0, 1, 0, 3, 0, 3, 0, 1, 0, 0, 2, 2, 1, 1, 1, 1, 0, 3, 2, 3, 2, 3, 0, 3, 1, 0, 1, 2, 3, 0, 3, 2, 1, 3, 1, 3, 0, 2, 2, 0, 3, 0, 1, 0, 3, 2, 1, 2, 3, 1, 1, 3, 2, 0, 2, 0]

theorem rejected20_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected20Word) :=
  not_finiteType_bridge rejected20Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨0, -8⟩ ⟨-8, 8⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 21: order 8, 176 normalised matrices, gadget W1. -/
def rejected21Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 3, 3, 0, 1, 0, 3, 0, 3, 0, 1, 0, 0, 2, 2, 1, 3, 1, 3, 0, 3, 2, 3, 2, 1, 0, 1, 1, 0, 1, 2, 3, 0, 3, 2, 1, 3, 3, 1, 0, 0, 0, 0, 3, 0, 1, 0, 3, 0, 1, 0, 3, 1, 3, 1, 2, 0, 0, 2]

theorem rejected21_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected21Word) :=
  not_finiteType_bridge rejected21Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨8, -8⟩ ⟨0, -8⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 22: order 8, 64 normalised matrices, gadget W1. -/
def rejected22Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 3, 3, 0, 1, 0, 3, 2, 3, 1, 2, 0, 0, 2, 2, 3, 1, 1, 3, 0, 3, 2, 3, 2, 3, 3, 0, 1, 2, 3, 2, 1, 0, 0, 3, 1, 3, 1, 3, 0, 2, 0, 2, 3, 1, 1, 3, 0, 0, 0, 0, 3, 2, 3, 0, 3, 2, 0, 3]

theorem rejected22_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected22Word) :=
  not_finiteType_bridge rejected22Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨16, 0⟩ ⟨8, 0⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 23: order 8, 920 normalised matrices, gadget W1. -/
def rejected23Word : List (ZMod 4) :=
  [0, 0, 0, 0, 2, 2, 2, 2, 0, 1, 0, 3, 0, 0, 1, 3, 0, 0, 2, 0, 0, 2, 0, 0, 0, 3, 0, 1, 0, 0, 3, 1, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 0, 0, 0, 2, 2, 2, 1, 0, 3, 0, 2, 3, 1, 2, 3, 0, 1, 0, 2, 1, 3]

theorem rejected23_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected23Word) :=
  not_finiteType_bridge rejected23Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨16, 0⟩ ⟨8, 8⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 24: order 8, 168 normalised matrices, gadget W1. -/
def rejected24Word : List (ZMod 4) :=
  [0, 0, 0, 1, 1, 1, 2, 3, 0, 0, 0, 1, 1, 1, 2, 3, 0, 0, 1, 0, 2, 3, 1, 1, 1, 1, 0, 3, 1, 0, 0, 2, 1, 1, 2, 1, 3, 0, 2, 2, 1, 1, 3, 0, 0, 2, 1, 0, 2, 2, 1, 0, 2, 1, 1, 3, 3, 3, 1, 2, 2, 0, 3, 2]

theorem rejected24_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected24Word) :=
  not_finiteType_bridge rejected24Word 1 1 1 1 1 0 0  ![0, 0] ![0, 2] ⟨4, -4⟩ ⟨4, 12⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 25: order 8, 120 normalised matrices, gadget W1. -/
def rejected25Word : List (ZMod 4) :=
  [0, 0, 0, 1, 1, 1, 2, 3, 0, 0, 0, 1, 1, 1, 2, 3, 0, 0, 3, 0, 2, 3, 3, 1, 1, 1, 0, 1, 3, 0, 0, 2, 1, 1, 2, 3, 1, 0, 2, 2, 1, 1, 3, 0, 0, 2, 1, 0, 2, 2, 3, 0, 2, 1, 3, 3, 3, 3, 1, 2, 2, 0, 3, 2]

theorem rejected25_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected25Word) :=
  not_finiteType_bridge rejected25Word 1 1 1 1 1 0 0  ![0, 0] ![0, 4] ⟨4, -12⟩ ⟨-4, -4⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 26: order 8, 96 normalised matrices, gadget W1. -/
def rejected26Word : List (ZMod 4) :=
  [0, 0, 0, 1, 1, 1, 2, 3, 0, 0, 2, 1, 1, 3, 0, 1, 0, 2, 1, 1, 3, 0, 1, 0, 1, 1, 1, 2, 2, 2, 3, 0, 1, 1, 3, 2, 2, 0, 1, 2, 1, 3, 0, 2, 0, 3, 0, 3, 2, 0, 1, 3, 1, 0, 1, 0, 3, 1, 0, 0, 2, 3, 0, 3]

theorem rejected26_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected26Word) :=
  not_finiteType_bridge rejected26Word 1 1 1 1 1 0 0  ![0, 0] ![0, 2] ⟨-8, -8⟩ ⟨0, 16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 27: order 8, 48 normalised matrices, gadget W1. -/
def rejected27Word : List (ZMod 4) :=
  [0, 0, 0, 1, 1, 1, 2, 3, 0, 0, 2, 1, 1, 3, 0, 1, 0, 2, 1, 1, 3, 2, 1, 2, 1, 1, 1, 0, 0, 0, 3, 2, 1, 1, 3, 0, 0, 2, 1, 0, 1, 3, 2, 0, 2, 1, 2, 1, 2, 0, 1, 3, 1, 2, 1, 2, 3, 1, 2, 2, 0, 1, 2, 1]

theorem rejected27_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected27Word) :=
  not_finiteType_bridge rejected27Word 1 1 1 1 1 0 0  ![0, 0] ![0, 2] ⟨16, 0⟩ ⟨16, 16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 28: order 8, 96 normalised matrices, gadget W1. -/
def rejected28Word : List (ZMod 4) :=
  [0, 0, 0, 1, 1, 1, 2, 3, 0, 1, 0, 0, 2, 3, 1, 1, 0, 0, 2, 1, 3, 1, 0, 1, 1, 0, 1, 3, 1, 0, 0, 2, 1, 2, 3, 1, 1, 0, 0, 0, 1, 3, 1, 0, 0, 2, 1, 0, 2, 1, 0, 0, 0, 1, 3, 1, 3, 1, 1, 2, 0, 0, 1, 0]

theorem rejected28_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected28Word) :=
  not_finiteType_bridge rejected28Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨8, -8⟩ ⟨0, 8⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 29: order 8, 288 normalised matrices, gadget W1. -/
def rejected29Word : List (ZMod 4) :=
  [0, 0, 0, 1, 1, 1, 2, 3, 0, 1, 0, 0, 2, 3, 1, 1, 0, 0, 2, 1, 3, 3, 0, 3, 1, 0, 1, 3, 1, 0, 0, 2, 1, 2, 3, 1, 1, 2, 0, 2, 1, 3, 3, 0, 2, 0, 3, 0, 2, 1, 0, 0, 0, 3, 3, 3, 3, 1, 3, 2, 2, 0, 3, 2]

theorem rejected29_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected29Word) :=
  not_finiteType_bridge rejected29Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨0, 8⟩ ⟨-8, 8⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 30: order 8, 336 normalised matrices, gadget W1. -/
def rejected30Word : List (ZMod 4) :=
  [0, 0, 0, 1, 1, 1, 2, 3, 0, 1, 0, 0, 3, 3, 3, 2, 0, 0, 2, 1, 1, 3, 0, 1, 1, 0, 1, 3, 0, 0, 2, 1, 1, 3, 1, 0, 2, 2, 1, 2, 1, 3, 3, 0, 2, 0, 3, 0, 2, 3, 0, 2, 1, 3, 3, 2, 3, 2, 1, 1, 2, 0, 2, 1]

theorem rejected30_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected30Word) :=
  not_finiteType_bridge rejected30Word 1 1 1 1 1 0 0  ![0, 0] ![0, 2] ⟨12, -4⟩ ⟨4, 4⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 31: order 8, 240 normalised matrices, gadget W1. -/
def rejected31Word : List (ZMod 4) :=
  [0, 0, 0, 1, 1, 1, 2, 3, 0, 1, 1, 0, 0, 3, 2, 1, 0, 1, 3, 0, 2, 1, 0, 1, 1, 0, 0, 3, 3, 0, 3, 2, 1, 0, 2, 3, 1, 2, 1, 2, 1, 3, 1, 0, 2, 0, 1, 0, 2, 2, 0, 3, 1, 1, 2, 1, 3, 1, 1, 2, 2, 0, 1, 2]

theorem rejected31_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected31Word) :=
  not_finiteType_bridge rejected31Word 1 1 1 1 1 0 0  ![0, 0] ![0, 2] ⟨-4, -12⟩ ⟨-4, -4⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 32: order 8, 48 normalised matrices, gadget W1. -/
def rejected32Word : List (ZMod 4) :=
  [0, 0, 0, 1, 1, 1, 2, 3, 0, 1, 1, 0, 1, 3, 0, 2, 0, 1, 3, 2, 3, 3, 2, 2, 1, 0, 2, 1, 0, 0, 3, 1, 1, 1, 3, 0, 0, 2, 1, 0, 1, 3, 3, 0, 2, 2, 3, 2, 2, 0, 2, 3, 1, 3, 2, 3, 3, 2, 2, 1, 0, 2, 3, 3]

theorem rejected32_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected32Word) :=
  not_finiteType_bridge rejected32Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨8, 8⟩ ⟨8, 0⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 33: order 8, 12 normalised matrices, gadget W1. -/
def rejected33Word : List (ZMod 4) :=
  [0, 0, 0, 1, 1, 1, 2, 3, 0, 1, 3, 0, 1, 2, 0, 1, 0, 3, 1, 2, 1, 0, 0, 1, 1, 0, 2, 1, 0, 3, 1, 0, 1, 1, 1, 0, 0, 0, 3, 2, 1, 2, 0, 3, 0, 1, 1, 0, 2, 0, 0, 1, 3, 1, 0, 1, 3, 1, 1, 0, 2, 0, 1, 0]

theorem rejected33_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected33Word) :=
  not_finiteType_bridge rejected33Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨16, -16⟩ ⟨0, -16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 34: order 8, 72 normalised matrices, gadget W1. -/
def rejected34Word : List (ZMod 4) :=
  [0, 0, 0, 1, 1, 1, 2, 3, 0, 1, 3, 0, 1, 2, 0, 1, 0, 3, 1, 2, 1, 0, 0, 1, 1, 0, 2, 3, 2, 1, 1, 2, 1, 1, 1, 2, 2, 2, 3, 0, 1, 2, 0, 1, 2, 3, 1, 2, 2, 0, 0, 1, 3, 1, 0, 1, 3, 1, 1, 2, 0, 2, 1, 2]

theorem rejected34_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected34Word) :=
  not_finiteType_bridge rejected34Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨0, -16⟩ ⟨-8, -8⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 35: order 8, 120 normalised matrices, gadget W1. -/
def rejected35Word : List (ZMod 4) :=
  [0, 0, 0, 1, 1, 1, 2, 3, 0, 1, 3, 0, 2, 3, 0, 3, 0, 3, 1, 2, 0, 3, 0, 3, 1, 0, 2, 3, 1, 0, 1, 0, 1, 2, 0, 1, 3, 0, 1, 0, 1, 3, 3, 0, 0, 2, 3, 0, 2, 0, 0, 1, 1, 3, 0, 1, 3, 3, 3, 0, 0, 0, 1, 2]

theorem rejected35_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected35Word) :=
  not_finiteType_bridge rejected35Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨16, 0⟩ ⟨-8, 8⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 36: order 8, 144 normalised matrices, gadget W1. -/
def rejected36Word : List (ZMod 4) :=
  [0, 0, 0, 1, 1, 1, 2, 3, 0, 1, 3, 0, 3, 3, 2, 0, 0, 3, 3, 2, 1, 3, 0, 0, 1, 0, 2, 3, 0, 0, 3, 3, 1, 3, 1, 0, 0, 2, 1, 0, 1, 3, 3, 0, 2, 2, 3, 2, 2, 2, 0, 3, 1, 3, 2, 3, 3, 0, 0, 3, 0, 2, 3, 1]

theorem rejected36_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected36Word) :=
  not_finiteType_bridge rejected36Word 1 1 1 1 1 0 0  ![0, 1] ![0, 4] ⟨-8, 0⟩ ⟨8, -8⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 37: order 8, 48 normalised matrices, gadget W1. -/
def rejected37Word : List (ZMod 4) :=
  [0, 0, 0, 1, 1, 1, 2, 3, 0, 3, 1, 0, 1, 2, 0, 1, 0, 1, 3, 2, 1, 0, 0, 1, 1, 0, 2, 3, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 3, 2, 1, 2, 0, 1, 0, 3, 1, 0, 2, 0, 0, 1, 3, 1, 0, 1, 3, 1, 1, 0, 2, 0, 1, 0]

theorem rejected37_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected37Word) :=
  not_finiteType_bridge rejected37Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨16, -16⟩ ⟨16, 0⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 38: order 8, 288 normalised matrices, gadget W1. -/
def rejected38Word : List (ZMod 4) :=
  [0, 0, 0, 1, 2, 2, 2, 3, 0, 1, 3, 2, 0, 0, 2, 2, 0, 3, 1, 2, 0, 2, 0, 2, 1, 2, 2, 0, 3, 2, 2, 2, 2, 0, 0, 3, 0, 2, 2, 1, 2, 0, 2, 2, 2, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 2, 3, 2, 2, 2, 1, 2, 2, 0]

theorem rejected38_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected38Word) :=
  not_finiteType_bridge rejected38Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨16, 0⟩ ⟨8, -8⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 39: order 8, 96 normalised matrices, gadget W1. -/
def rejected39Word : List (ZMod 4) :=
  [0, 0, 1, 1, 1, 1, 2, 2, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 3, 1, 1, 3, 1, 1, 1, 1, 1, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 1, 1, 1, 1, 1, 3, 1, 1, 3, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0, 2, 2, 1, 1, 1, 1, 0, 0]

theorem rejected39_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected39Word) :=
  not_finiteType_bridge rejected39Word 1 1 1 1 1 0 0  ![0, 0] ![0, 2] ⟨0, -32⟩ ⟨-16, -16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 40: order 8, 112 normalised matrices, gadget W1. -/
def rejected40Word : List (ZMod 4) :=
  [0, 0, 1, 1, 1, 1, 2, 2, 0, 1, 0, 0, 1, 3, 0, 3, 1, 0, 1, 3, 0, 0, 3, 0, 1, 0, 3, 3, 2, 0, 1, 2, 1, 1, 0, 2, 0, 2, 1, 1, 1, 3, 0, 0, 2, 2, 3, 1, 2, 0, 3, 1, 1, 3, 2, 0, 2, 3, 0, 2, 1, 1, 0, 3]

theorem rejected40_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected40Word) :=
  not_finiteType_bridge rejected40Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨0, -16⟩ ⟨0, 8⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 41: order 8, 48 normalised matrices, gadget W1. -/
def rejected41Word : List (ZMod 4) :=
  [0, 0, 1, 1, 1, 1, 3, 3, 0, 0, 1, 1, 3, 3, 1, 1, 1, 1, 0, 0, 1, 3, 1, 3, 1, 1, 0, 0, 3, 1, 3, 1, 1, 3, 1, 3, 0, 1, 1, 0, 1, 3, 3, 1, 1, 0, 0, 1, 3, 1, 1, 3, 1, 0, 0, 1, 3, 1, 3, 1, 0, 1, 1, 0]

theorem rejected41_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected41Word) :=
  not_finiteType_bridge rejected41Word 1 1 1 1 1 0 0  ![0, 0] ![0, 4] ⟨16, 0⟩ ⟨16, -16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 42: order 8, 48 normalised matrices, gadget W1. -/
def rejected42Word : List (ZMod 4) :=
  [0, 0, 1, 1, 1, 1, 3, 3, 0, 0, 1, 1, 3, 3, 1, 1, 1, 1, 0, 0, 1, 3, 1, 3, 1, 1, 0, 0, 3, 1, 3, 1, 1, 3, 1, 3, 2, 3, 3, 2, 1, 3, 3, 1, 3, 2, 2, 3, 3, 1, 1, 3, 3, 2, 2, 3, 3, 1, 3, 1, 2, 3, 3, 2]

theorem rejected42_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected42Word) :=
  not_finiteType_bridge rejected42Word 1 1 1 1 1 0 0  ![0, 0] ![0, 4] ⟨0, -16⟩ ⟨-16, 16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 43: order 8, 48 normalised matrices, gadget W1. -/
def rejected43Word : List (ZMod 4) :=
  [0, 0, 1, 1, 2, 2, 2, 2, 0, 2, 0, 0, 0, 2, 3, 3, 1, 0, 2, 0, 0, 1, 0, 2, 1, 0, 0, 2, 0, 1, 2, 0, 2, 0, 0, 0, 2, 0, 3, 3, 2, 2, 1, 1, 0, 0, 2, 2, 2, 3, 0, 2, 3, 2, 0, 2, 2, 3, 2, 0, 3, 2, 2, 0]

theorem rejected43_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected43Word) :=
  not_finiteType_bridge rejected43Word 1 1 1 1 1 0 0  ![0, 0] ![0, 2] ⟨-16, -16⟩ ⟨0, 16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 44: order 8, 36 normalised matrices, gadget W1. -/
def rejected44Word : List (ZMod 4) :=
  [0, 1, 1, 1, 2, 2, 2, 3, 1, 0, 2, 2, 1, 1, 3, 2, 1, 2, 3, 1, 0, 2, 1, 2, 1, 2, 1, 3, 2, 0, 1, 2, 2, 1, 0, 2, 3, 1, 2, 1, 2, 1, 2, 0, 1, 3, 2, 1, 2, 3, 1, 1, 2, 2, 0, 1, 3, 2, 2, 2, 1, 1, 1, 0]

theorem rejected44_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected44Word) :=
  not_finiteType_bridge rejected44Word 1 1 1 1 1 0 0  ![0, 0] ![0, 2] ⟨-16, -16⟩ ⟨-16, 0⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 45: order 8, 36 normalised matrices, gadget W2. -/
def rejected45Word : List (ZMod 4) :=
  [0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 2, 3, 0, 1, 0, 0, 2, 2, 1, 0, 3, 2, 0, 0, 2, 2, 3, 2, 1, 0, 0, 2, 1, 3, 0, 0, 0, 0, 1, 3, 0, 2, 0, 2, 0, 2, 2, 0, 3, 1, 0, 0, 0, 0, 3, 1, 2, 0, 0, 2, 0, 2]

theorem rejected45_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected45Word) :=
  not_finiteType_bridge rejected45Word 1 2 1 2 1 0 0  ![0, 0] ![0, 2] ⟨16, 0⟩ ⟨8, -8⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 46: order 8, 36 normalised matrices, gadget W2. -/
def rejected46Word : List (ZMod 4) :=
  [0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 2, 3, 0, 1, 0, 0, 2, 2, 1, 0, 3, 2, 0, 0, 2, 2, 3, 2, 1, 0, 0, 2, 1, 3, 0, 2, 0, 2, 1, 3, 0, 2, 2, 2, 2, 2, 2, 0, 3, 1, 0, 2, 0, 2, 3, 1, 2, 0, 2, 2, 2, 2]

theorem rejected46_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected46Word) :=
  not_finiteType_bridge rejected46Word 1 2 1 2 1 0 0  ![0, 0] ![0, 2] ⟨16, 0⟩ ⟨8, 8⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 47: order 8, 36 normalised matrices, gadget W2. -/
def rejected47Word : List (ZMod 4) :=
  [0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 2, 3, 0, 1, 0, 0, 2, 2, 1, 0, 3, 2, 0, 0, 2, 2, 3, 2, 1, 0, 0, 2, 1, 3, 2, 0, 2, 0, 1, 3, 0, 2, 0, 0, 0, 0, 2, 0, 3, 1, 2, 0, 2, 0, 3, 1, 2, 0, 0, 0, 0, 0]

theorem rejected47_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected47Word) :=
  not_finiteType_bridge rejected47Word 1 2 1 2 1 0 0  ![0, 1] ![0, 2] ⟨16, 0⟩ ⟨8, -8⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 48: order 8, 36 normalised matrices, gadget W2. -/
def rejected48Word : List (ZMod 4) :=
  [0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 2, 3, 0, 1, 0, 0, 2, 2, 1, 0, 3, 2, 0, 0, 2, 2, 3, 2, 1, 0, 0, 2, 1, 3, 2, 2, 2, 2, 1, 3, 0, 2, 2, 0, 2, 0, 2, 0, 3, 1, 2, 2, 2, 2, 3, 1, 2, 0, 2, 0, 2, 0]

theorem rejected48_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected48Word) :=
  not_finiteType_bridge rejected48Word 1 2 1 2 1 0 0  ![0, 1] ![0, 2] ⟨16, 0⟩ ⟨8, 8⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 49: order 8, 18 normalised matrices, gadget W2. -/
def rejected49Word : List (ZMod 4) :=
  [0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 1, 2, 3, 0, 0, 0, 0, 1, 0, 3, 2, 2, 0, 2, 0, 2, 3, 0, 1, 0, 0, 0, 0, 3, 2, 1, 0, 2, 0, 2, 1, 0, 2, 0, 2, 0, 3, 2, 2, 0, 0, 0, 0, 3, 0, 1, 3, 0, 2, 0, 2, 2, 1, 0]

theorem rejected49_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected49Word) :=
  not_finiteType_bridge rejected49Word 1 2 1 2 1 0 0  ![0, 0] ![0, 5] ⟨16, 0⟩ ⟨-8, 8⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 50: order 8, 84 normalised matrices, gadget W2. -/
def rejected50Word : List (ZMod 4) :=
  [0, 0, 0, 0, 0, 1, 2, 3, 0, 2, 0, 1, 3, 0, 0, 0, 0, 0, 2, 3, 1, 0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 2, 0, 3, 1, 0, 2, 2, 0, 2, 1, 0, 0, 2, 2, 0, 3, 2, 2, 0, 0, 0, 0, 3, 0, 1, 3, 0, 0, 2, 2, 2, 1, 0]

theorem rejected50_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected50Word) :=
  not_finiteType_bridge rejected50Word 1 2 1 2 1 0 0  ![0, 0] ![0, 5] ⟨16, 0⟩ ⟨-8, 8⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 51: order 8, 66 normalised matrices, gadget W2. -/
def rejected51Word : List (ZMod 4) :=
  [0, 0, 0, 1, 2, 2, 2, 3, 0, 0, 2, 2, 0, 1, 3, 2, 0, 2, 0, 2, 0, 3, 1, 2, 1, 2, 2, 0, 3, 2, 2, 2, 2, 0, 0, 3, 0, 2, 2, 1, 2, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 2, 2, 2, 0, 2, 3, 2, 2, 2, 1, 2, 2, 0]

theorem rejected51_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected51Word) :=
  not_finiteType_bridge rejected51Word 1 2 1 2 1 0 0  ![0, 3] ![0, 4] ⟨8, -8⟩ ⟨-16, 0⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 52: order 8, 156 normalised matrices, gadget W2. -/
def rejected52Word : List (ZMod 4) :=
  [0, 1, 1, 1, 1, 1, 2, 3, 1, 0, 1, 1, 2, 3, 1, 1, 1, 1, 0, 3, 1, 3, 3, 2, 1, 1, 3, 0, 3, 2, 1, 3, 1, 2, 1, 3, 0, 1, 1, 1, 1, 3, 3, 2, 1, 0, 1, 3, 2, 1, 3, 1, 1, 1, 0, 1, 3, 1, 2, 3, 1, 3, 1, 0]

theorem rejected52_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected52Word) :=
  not_finiteType_bridge rejected52Word 1 2 1 2 1 0 0  ![0, 2] ![0, 6] ⟨-8, 8⟩ ⟨0, -16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 53: order 8, 156 normalised matrices, gadget W2. -/
def rejected53Word : List (ZMod 4) :=
  [0, 1, 1, 1, 1, 1, 2, 3, 1, 0, 1, 1, 3, 3, 3, 2, 1, 1, 2, 0, 1, 3, 1, 1, 1, 1, 0, 2, 3, 1, 1, 1, 1, 3, 1, 3, 2, 0, 1, 3, 1, 3, 3, 1, 0, 2, 1, 3, 2, 3, 1, 1, 1, 1, 0, 1, 3, 2, 1, 1, 3, 3, 1, 0]

theorem rejected53_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected53Word) :=
  not_finiteType_bridge rejected53Word 1 2 1 2 1 0 0  ![0, 1] ![0, 6] ⟨-8, 8⟩ ⟨0, -16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 54: order 8, 48 normalised matrices, gadget W3. -/
def rejected54Word : List (ZMod 4) :=
  [0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 2, 3, 0, 1, 0, 0, 0, 0, 2, 3, 0, 1, 0, 0, 2, 2, 1, 0, 3, 2, 1, 1, 3, 3, 0, 3, 2, 1, 2, 2, 0, 0, 3, 2, 1, 0, 3, 3, 1, 1, 2, 1, 0, 3]

theorem rejected54_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected54Word) :=
  not_finiteType_bridge rejected54Word 1 1 2 2 1 1 1  ![0, 0] ![4, 0] ⟨16, -16⟩ ⟨-32, 0⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 55: order 8, 108 normalised matrices, gadget W3. -/
def rejected55Word : List (ZMod 4) :=
  [0, 0, 0, 0, 0, 1, 2, 3, 0, 1, 1, 3, 3, 3, 2, 1, 0, 1, 1, 3, 3, 3, 2, 1, 0, 3, 3, 1, 1, 3, 2, 1, 0, 3, 3, 1, 1, 3, 2, 1, 1, 3, 3, 3, 3, 2, 3, 0, 2, 2, 2, 2, 2, 3, 0, 1, 3, 1, 1, 1, 1, 0, 1, 2]

theorem rejected55_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected55Word) :=
  not_finiteType_bridge rejected55Word 1 1 2 2 1 1 1  ![0, 0] ![1, 0] ⟨0, 32⟩ ⟨16, 16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 56: order 8, 72 normalised matrices, gadget W3. -/
def rejected56Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 1, 3, 3, 3, 1, 3, 0, 0, 3, 1, 3, 3, 3, 1, 1, 1, 3, 3, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 1, 1, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 3, 1, 1, 1, 3, 1]

theorem rejected56_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected56Word) :=
  not_finiteType_bridge rejected56Word 1 1 2 2 1 1 1  ![0, 0] ![2, 0] ⟨0, 32⟩ ⟨16, 16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 57: order 8, 72 normalised matrices, gadget W3. -/
def rejected57Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 3, 1, 3, 3, 1, 3, 0, 0, 1, 3, 3, 3, 3, 1, 1, 1, 3, 3, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 1, 1, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 3, 1, 1, 1, 1, 3]

theorem rejected57_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected57Word) :=
  not_finiteType_bridge rejected57Word 1 1 2 2 1 1 1  ![0, 0] ![2, 0] ⟨0, -32⟩ ⟨16, -16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 58: order 8, 192 normalised matrices, gadget W3. -/
def rejected58Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 2, 2, 3, 0, 0, 0, 0, 1, 2, 2, 3, 0, 0, 0, 2, 3, 0, 2, 1, 0, 0, 2, 1, 0, 3, 0, 2, 1, 1, 3, 0, 3, 2, 1, 1, 2, 2, 0, 3, 2, 1, 2, 0, 2, 2, 2, 0, 1, 2, 0, 3, 3, 3, 1, 2, 1, 0, 3, 3]

theorem rejected58_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected58Word) :=
  not_finiteType_bridge rejected58Word 1 1 2 2 1 1 1  ![0, 0] ![3, 0] ⟨16, -16⟩ ⟨-32, 0⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 59: order 8, 108 normalised matrices, gadget W3. -/
def rejected59Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 2, 2, 3, 0, 0, 0, 0, 1, 2, 2, 3, 0, 0, 1, 3, 3, 1, 3, 1, 0, 0, 3, 1, 3, 3, 1, 1, 1, 1, 3, 3, 2, 1, 1, 0, 2, 2, 1, 3, 1, 1, 3, 3, 2, 2, 3, 1, 1, 3, 1, 3, 3, 3, 1, 1, 0, 3, 3, 2]

theorem rejected59_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected59Word) :=
  not_finiteType_bridge rejected59Word 1 1 2 2 1 1 1  ![0, 0] ![2, 0] ⟨0, 32⟩ ⟨16, 16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 60: order 8, 96 normalised matrices, gadget W3. -/
def rejected60Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 2, 2, 3, 0, 0, 2, 2, 3, 2, 2, 1, 0, 2, 1, 1, 0, 0, 2, 2, 0, 2, 1, 1, 0, 0, 2, 2, 1, 3, 0, 0, 3, 1, 3, 1, 2, 2, 0, 0, 1, 0, 0, 3, 2, 2, 2, 2, 3, 0, 0, 1, 3, 1, 2, 2, 1, 3, 1, 3]

theorem rejected60_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected60Word) :=
  not_finiteType_bridge rejected60Word 1 1 2 2 1 1 1  ![0, 0] ![2, 0] ⟨16, -16⟩ ⟨-32, 0⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 61: order 8, 72 normalised matrices, gadget W3. -/
def rejected61Word : List (ZMod 4) :=
  [0, 0, 0, 1, 2, 2, 2, 3, 0, 0, 2, 3, 0, 2, 2, 1, 0, 2, 1, 0, 3, 0, 2, 2, 1, 3, 0, 3, 2, 1, 3, 1, 2, 0, 3, 2, 1, 2, 0, 0, 2, 2, 0, 1, 2, 0, 0, 3, 2, 2, 2, 3, 0, 0, 0, 1, 3, 1, 2, 1, 0, 3, 1, 3]

theorem rejected61_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected61Word) :=
  not_finiteType_bridge rejected61Word 1 1 2 2 1 1 1  ![0, 0] ![2, 0] ⟨16, -16⟩ ⟨-32, 0⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 62: order 8, 72 normalised matrices, gadget W4. -/
def rejected62Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 1, 2, 0, 2, 0, 1, 0, 1, 2, 1, 0, 0, 2, 0, 0, 2, 1, 0, 2, 0, 0, 1, 1, 0, 0, 2, 2, 0, 1, 0, 1, 2, 0, 0, 0, 2, 1, 0, 2, 0, 2, 0, 1, 1, 0, 0, 2, 1, 0, 1, 0, 0, 0, 2]

theorem rejected62_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected62Word) :=
  not_finiteType_bridge rejected62Word 1 1 3 3 1 0 0  ![0, 0] ![0, 1] ⟨16, 16⟩ ⟨16, 0⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 63: order 8, 24 normalised matrices, gadget W4. -/
def rejected63Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 3, 0, 2, 0, 3, 0, 2, 3, 0, 2, 0, 3, 0, 1, 1, 0, 2, 0, 0, 2, 0, 1, 1, 2, 0, 0, 0, 0, 2, 2, 0, 0, 3, 2, 0, 0, 3, 2, 0, 3, 0, 0, 2, 3, 0]

theorem rejected63_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected63Word) :=
  not_finiteType_bridge rejected63Word 1 1 3 3 1 0 0  ![0, 0] ![0, 2] ⟨16, 0⟩ ⟨16, 16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 64: order 8, 24 normalised matrices, gadget W4. -/
def rejected64Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 2, 2, 1, 1, 0, 0, 0, 2, 2, 1, 0, 2, 1, 2, 0, 2, 1, 2, 2, 0, 2, 1, 1, 1, 0, 2, 0, 0, 0, 2, 1, 1, 2, 0, 0, 0, 2, 0, 2, 0, 1, 2, 0, 2, 2, 1, 2, 0, 2, 1, 2, 0, 1, 2]

theorem rejected64_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected64Word) :=
  not_finiteType_bridge rejected64Word 1 1 3 3 1 0 0  ![0, 0] ![0, 2] ⟨0, 16⟩ ⟨-16, -16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 65: order 8, 72 normalised matrices, gadget W4. -/
def rejected65Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 2, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 2, 1, 2, 0, 0, 1, 0, 1, 1, 2, 0, 0, 2, 0, 1, 0, 2, 0, 0, 2, 1, 0, 1, 2, 0, 0, 2, 0, 1, 0, 2, 0, 0, 2, 1, 1, 0, 0, 2, 1, 1, 0, 0, 0, 0, 2]

theorem rejected65_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected65Word) :=
  not_finiteType_bridge rejected65Word 1 1 3 3 1 0 0  ![0, 0] ![0, 1] ⟨16, 16⟩ ⟨0, -16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 66: order 8, 48 normalised matrices, gadget W4. -/
def rejected66Word : List (ZMod 4) :=
  [0, 0, 1, 1, 1, 1, 3, 3, 0, 0, 1, 1, 3, 3, 1, 1, 1, 1, 0, 0, 1, 3, 1, 3, 1, 1, 0, 0, 3, 1, 3, 1, 1, 3, 1, 3, 0, 3, 3, 0, 1, 3, 3, 1, 3, 0, 0, 3, 3, 1, 1, 3, 3, 0, 0, 3, 3, 1, 3, 1, 0, 3, 3, 0]

theorem rejected66_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected66Word) :=
  not_finiteType_bridge rejected66Word 1 1 3 3 1 0 0  ![0, 0] ![0, 4] ⟨16, 0⟩ ⟨-16, 16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 67: order 8, 48 normalised matrices, gadget W4. -/
def rejected67Word : List (ZMod 4) :=
  [0, 0, 1, 1, 1, 1, 3, 3, 0, 0, 1, 1, 3, 3, 1, 1, 1, 1, 0, 0, 1, 3, 1, 3, 1, 1, 0, 0, 3, 1, 3, 1, 1, 3, 1, 3, 2, 1, 1, 2, 1, 3, 3, 1, 1, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 1, 3, 1, 3, 1, 2, 1, 1, 2]

theorem rejected67_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected67Word) :=
  not_finiteType_bridge rejected67Word 1 1 3 3 1 0 0  ![0, 0] ![0, 4] ⟨0, 16⟩ ⟨16, -16⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 68: order 8, 72 normalised matrices, gadget W5. -/
def rejected68Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 2, 2, 1, 1, 0, 0, 0, 2, 1, 2, 0, 2, 1, 2, 0, 2, 2, 1, 2, 0, 2, 1, 1, 1, 0, 2, 0, 0, 2, 0, 1, 1, 2, 0, 0, 0, 0, 2, 2, 0, 1, 2, 2, 0, 1, 2, 2, 0, 2, 1, 0, 2, 2, 1]

theorem rejected68_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected68Word) :=
  not_finiteType_wheel rejected68Word 1 1 2 1 3 1 1 1  ![0, 0] ![2, 2] ⟨-64, 64⟩ ⟨-128, -128⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 69: order 8, 72 normalised matrices, gadget W5. -/
def rejected69Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 2, 2, 1, 1, 0, 0, 0, 2, 3, 0, 0, 2, 0, 3, 0, 2, 0, 3, 2, 0, 3, 0, 1, 1, 0, 2, 0, 0, 0, 2, 1, 1, 2, 0, 0, 0, 2, 0, 2, 0, 0, 3, 0, 2, 3, 0, 2, 0, 3, 0, 2, 0, 0, 3]

theorem rejected69_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected69Word) :=
  not_finiteType_wheel rejected69Word 1 1 2 1 3 1 1 1  ![0, 0] ![2, 2] ⟨128, -128⟩ ⟨-64, -64⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 70: order 8, 144 normalised matrices, gadget W6. -/
def rejected70Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 2, 2, 0, 1, 1, 3, 1, 3, 0, 1, 0, 1, 2, 1, 0, 0, 2, 0, 0, 3, 1, 1, 3, 1, 0, 1, 1, 1, 0, 3, 3, 1, 1, 0, 1, 3, 0, 1, 1, 3, 1, 0, 2, 0, 2, 0, 1, 1, 0, 0, 2, 1, 0, 1, 0, 0, 0, 2]

theorem rejected70_not_finiteType : ¬ FiniteType (wordMatrix 8 rejected70Word) :=
  not_finiteType_wheel rejected70Word 1 3 1 3 2 1 1 1  ![0, 0] ![1, 1] ⟨64, 64⟩ ⟨128, 128⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 74: order 4, 6 normalised matrices, gadget W1. -/
def rejected74Word : List (ZMod 4) :=
  [0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 1, 1, 2, 0, 1, 1]

theorem rejected74_not_finiteType : ¬ FiniteType (wordMatrix 4 rejected74Word) :=
  not_finiteType_bridge rejected74Word 1 1 1 1 1 0 0  ![0, 0] ![0, 2] ⟨4, 4⟩ ⟨0, 8⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 75: order 4, 4 normalised matrices, gadget W1. -/
def rejected75Word : List (ZMod 4) :=
  [0, 0, 0, 2, 0, 1, 3, 0, 0, 3, 1, 0, 2, 0, 0, 0]

theorem rejected75_not_finiteType : ¬ FiniteType (wordMatrix 4 rejected75Word) :=
  not_finiteType_bridge rejected75Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨8, 0⟩ ⟨4, -4⟩
    (by decide +kernel) (by decide +kernel) (by decide)

/-- Rejected orbit 76: order 4, 8 normalised matrices, gadget W1. -/
def rejected76Word : List (ZMod 4) :=
  [0, 1, 1, 2, 1, 3, 1, 1, 1, 1, 3, 1, 2, 1, 1, 0]

theorem rejected76_not_finiteType : ¬ FiniteType (wordMatrix 4 rejected76Word) :=
  not_finiteType_bridge rejected76Word 1 1 1 1 1 0 0  ![0, 0] ![0, 1] ⟨0, -8⟩ ⟨-4, -4⟩
    (by decide +kernel) (by decide +kernel) (by decide)

end SymPlGH.Paper.OrderEightFamily
