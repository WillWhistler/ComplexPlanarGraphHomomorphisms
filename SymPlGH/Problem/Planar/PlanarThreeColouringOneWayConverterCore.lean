module

public import SymPlGH.Problem.Planar.PlanarThreeColouringExclusiveCrossover

/-!
# A physical one-way colour-converter core

Barbanchon's Figure 14 uses a planar one-way dark converter whose four
terminal colours obey `(white, white)`, `(black, black)`, or
`(black, gray)` when the ordered reference pair is `(black, gray)`.
This file gives a smaller seven-vertex plane graph with exactly that
terminal relation and one internal colouring per allowed tuple.

This core does **not** itself have the two sector reference-pair outputs
of Figure 14. Supplying those physical outputs with the right cyclic
placement is a separate construction; this file makes no such claim.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

/-- Ten edges, with directed darts in consecutive pairs. Vertices
`0,1,2,3` are respectively `x,t,b,g`; vertices `4,5,6` are private.
The edges are `xg,x6,t4,t6,bg,b5,g5,g6,45,46`. -/
def oneWayConverterCoreCode : MapCode where
  dartCount := 20
  rotation := ![2, 9, 0, 15, 6, 18, 4, 3, 10, 12,
    8, 17, 14, 11, 1, 19, 5, 13, 16, 7]
  pairing := ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8,
    11, 10, 13, 12, 15, 14, 17, 16, 19, 18]

/-- The ten genuine edge inequalities of the core. -/
def OneWayConverterCoreEdges (c : Fin 7 → Fin 3) : Prop :=
  c 0 ≠ c 3 ∧ c 0 ≠ c 6 ∧ c 1 ≠ c 4 ∧ c 1 ≠ c 6 ∧
  c 2 ≠ c 3 ∧ c 2 ≠ c 5 ∧ c 3 ≠ c 5 ∧ c 3 ≠ c 6 ∧
  c 4 ≠ c 5 ∧ c 4 ≠ c 6

instance (c : Fin 7 → Fin 3) : Decidable (OneWayConverterCoreEdges c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- For fixed public colours, only the three private vertex colours
remain to be assigned. -/
def OneWayConverterCoreFibre (black gray x t : Fin 3) :=
  {privateColour : Fin 3 → Fin 3 //
    OneWayConverterCoreEdges
      (![x, t, black, gray,
        privateColour 0, privateColour 1, privateColour 2] :
        Fin 7 → Fin 3)}

instance (black gray x t : Fin 3) :
    Fintype (OneWayConverterCoreFibre black gray x t) :=
  Subtype.fintype _

/-- The exact one-way dark relation, including the distinguished third
colour and the order of the input and output terminals. -/
def OneWayConverterCoreRelation
    (black gray x t : Fin 3) : Prop :=
  black ≠ gray ∧
    ((x = thirdColour black gray ∧
        t = thirdColour black gray) ∨
      (x = black ∧ (t = black ∨ t = gray)))

instance (black gray x t : Fin 3) :
    Decidable (OneWayConverterCoreRelation black gray x t) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

end SymPlGH.Problem
