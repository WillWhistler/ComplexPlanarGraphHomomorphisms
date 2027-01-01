module

public import SymPlGH.Problem.Initial.InitialNativeRailEnds
public import SymPlGH.Problem.BlackFace.BlackFaceNativeMeasuredSocket

/-!
# The original incoming wires of squares and traces

The incoming occurrences are counted by the original square's two
signed sockets and by the trace's ordered pairs of physical host pins.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.TwoSorted SymPlGH.Source
open PlanarHom MultiGraph Kasteleyn
open scoped Classical

variable (input : PlaneInput)
  (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
  (seed : PublicBlackDart input)

local notation "Graph" => checkerboardNativeRailSkeleton input success seed
local notation "Square" => PublicNegativeEdge input success
local notation "Face" => CheckerboardNativeFace input seed
local notation "Wire" => CheckerboardNativeWire input success
local notation "Aux" => (Square ⊕ Face)

/-- Auxiliary native vertices have no outgoing ribbons. -/
theorem checkerboardNativeAux_noOutgoing (c : Aux) :
    IsEmpty {e : Wire // (Graph).src e = .inr c} := by
  constructor
  rintro ⟨e,owns⟩
  obtain ⟨v,source⟩ := checkerboardNativeRailSkeleton_src_site input success seed e
  exact Sum.inl_ne_inr (source.symm.trans owns)

def incomingNames (c : Aux) :
    {d : Dart Wire // ((Graph).dartPair d).1 = .inr c} ≃ {e : Wire // (Graph).dst e = .inr c} where
  toFun d := ⟨d.val.1,by
    rcases d with ⟨⟨e,b⟩,owns⟩
    cases b
    · exact owns
    · exact ((checkerboardNativeAux_noOutgoing input success seed c).false ⟨e,owns⟩).elim⟩
  invFun e := ⟨(e.val,false),e.property⟩
  left_inv d := by
    rcases d with ⟨⟨e,b⟩,owns⟩
    cases b
    · rfl
    · exact ((checkerboardNativeAux_noOutgoing input success seed c).false ⟨e,owns⟩).elim
  right_inv _ := rfl

/-- The two incoming wires of a square. -/
def initialSquareIncomingOrder (s : Square) : Bool ≃ {e : Wire // (Graph).dst e = .inr (.inl s)} :=
  (checkerboardNativeHostSocket input success seed (.inr (.inl s))).trans
    (incomingNames input success seed (.inl s))

/-- The incoming wires of a trace face. -/
def initialTraceIncomingOrder (f : Face) :
    (Fin (checkerboardNativeFaceWidth input seed f) × Fin 2) ≃ {e : Wire // (Graph).dst e = .inr (.inr f)} :=
  (checkerboardNativeHostSocket input success seed (.inr (.inr f))).trans
    (incomingNames input success seed (.inr f))

/-- The incoming order of the initial square `s` at `b` is the wire `(s, b)`. -/
theorem initialSquareIncomingOrder_wire (s : Square) (b : Bool) :
    (initialSquareIncomingOrder input success seed s b).val = .inl (s,b) :=
  checkerboardNativeSocketEnds_wire input success seed (.inr (.inl s)) b

/-- The incoming order of the initial trace at `(slot, i)` of face `f` is the contour slot of the
    native face slot, together with `i`. -/
theorem initialTraceIncomingOrder_wire (f : Face) (p : Fin (checkerboardNativeFaceWidth input seed f) × Fin 2) :
    (initialTraceIncomingOrder input success seed f p).val =
      .inr (publicCheckerboardContourSlots input success seed (checkerboardNativeFaceSlot input seed f p.1),p.2) :=
  checkerboardNativeSocketEnds_wire input success seed (.inr (.inr f)) p

end SymPlGH.Record
