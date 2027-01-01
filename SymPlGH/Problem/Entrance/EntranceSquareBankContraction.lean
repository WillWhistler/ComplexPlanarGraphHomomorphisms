module

public import SymPlGH.Problem.Entrance.EntranceNamedRailColours
public import SymPlGH.Problem.Entrance.EntranceFiredComparisonContraction

/-!
# Contract the two paid bank sources at each original square

The four new rails of each square have their own independent
colours. Eliminating those colours restores its old local table
with the ratio of the completed payment to the original payment.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r}
  {C S Wire : Type} {Port : C → Type} {Port' : C ⊕ (S × Bool) → Type}
  (N : NativeSeamGraph P Port Wire) (A : NativeSeamGraph P Port' (Wire ⊕ (S × Bool × Fin 2)))
  (unchanged : ∀ w, A.side (.inl w) = N.side w)
  (bankSide : ∀ (s : S) (b : Bool) (i : Fin 2), A.side (.inr (s,b,i)) = b)

local notation "Names" => Equiv.refl (Wire ⊕ (S × Bool × Fin 2))
local notation "Bank" => EntranceBankAssignment (l := l) (r := r) (E := S)

def unchangedWire (b : Bool) :
    {w : Wire // A.side (.inl w) = b} ≃ N.TypedWire b :=
  Equiv.subtypeEquivProp (funext fun w => by rw [unchanged w])

def oldSquareAssignments : EntranceNamedOldAssignment A Names ≃ N.SharedAssignment :=
  ((unchangedWire N A unchanged false).arrowCongr (Equiv.refl (Fin l))).prodCongr
    ((unchangedWire N A unchanged true).arrowCongr (Equiv.refl (Fin r)))

/-- Split off the two new typed pairs at every square. The
original bank, signed and host assignments keep their own names. -/
def entranceSquareBankAssignmentChart : A.SharedAssignment ≃ N.SharedAssignment × Bank :=
  (entranceNamedSharedColourChart A Names bankSide).trans
    ((oldSquareAssignments N A unchanged).prodCongr (Equiv.refl Bank))

local notation "Restore" => Equiv.symm (entranceSquareBankAssignmentChart N A unchanged bankSide)

variable [Fintype C] [Fintype S] [Fintype Wire] (owner : S ↪ C)
  {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {state : S → EntranceState source one} (J : ∀ s, EntranceCompletion DL DR (state s))

/-- The original coupon after summing its private colours with
the shared colours fixed. -/
def entranceLocalTensor {X Y : Type} {Sock : X → Type}
    (M : NativeSeamGraph P Sock Y) (colours : M.SharedAssignment) (c : X) : P.field.K :=
  ∑ v, M.localFactor colours c v

/-- The local entrance tensor of ordered pieces is the contraction of their tensors along the
    seams. -/
theorem entranceLocalTensor_ofOrderedPieces {X Y : Type} [Fintype X] [Fintype Y] {Sock : X → Type}
    (seam : ∀ c, Sock c → Y) (side : Y → Bool)
    {R : ResiduePalette P} (piece : ∀ c, NativeOrderedRailPiece R (Sock c) (side ∘ seam c))
    (a : (NativeSeamGraph.ofOrderedPieces seam side piece).SharedAssignment) (c : X) :
    entranceLocalTensor (NativeSeamGraph.ofOrderedPieces seam side piece) a c =
      (piece c).socketTensor ((NativeSeamGraph.ofOrderedPieces seam side piece).sharedColour a ∘ seam c) :=
  NativeSeamGraph.sum_localFactor_eq_socketTensor seam side piece a c

local notation "Term" => entranceLocalTensor (P := P)
local notation "Old" => N.SharedAssignment
local notation "Exterior" => (Finset.univ \ Finset.univ.map owner : Finset C)

end SymPlGH.TwoSorted.NativeSourceOneRoster
