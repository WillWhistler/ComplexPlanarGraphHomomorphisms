module

public import SymPlGH.Problem.Native.NativeNeutralProbeFamily
public import SymPlGH.Problem.Placed.PlacedFineCopy
public import SymPlGH.Problem.Selected.SelectedFineSelfPassages
public import SymPlGH.Problem.Placed.PlacedDoubleFineCycle

/-!
# The neutral fine family of the two shores

Each fine colour belongs to the occupied chart of its own shore.
The two self-passages, the host twist and its genuine inverse
use these same charts, identities and coordinate COPY maps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.SelectedUnary
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open scoped Classical Matrix

/-- The probe labels of the two shores. -/
abbrev FineProbeLabel (A B : Type) : Bool → Type
  | false => A
  | true => B

instance {A B : Type} [left : Fintype A] [right : Fintype B] :
    ∀ side, Fintype (FineProbeLabel A B side)
  | false => left
  | true => right

instance {A B : Type} [left : DecidableEq A] [right : DecidableEq B] :
    ∀ side, DecidableEq (FineProbeLabel A B side)
  | false => left
  | true => right

instance {A B : Type} [left : Nonempty A] [right : Nonempty B] :
    ∀ side, Nonempty (FineProbeLabel A B side)
  | false => left
  | true => right

namespace NativeNeutralProbeFamily

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {J : Matrix (Fin 1 → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin 1 → Fin l ⊕ Fin r) B ℂ}

local notation "site[" k "]" => (fun _ : Fin 1 => (k : Bool))
local notation "leftSite" => site[false]
local notation "rightSite" => site[true]
local notation "emb" => P.field.complexEmbedding

/-- Assemble the two original neutral probes using the same
occupied colour chart in each of their four exchanges. -/
def ofTwoShores (lIso : Jᴴ * J = 1) (rIso : Kᴴ * K = 1)
    (leftWire : (1 : Matrix A A ℂ) ∈ R.currentCodeMapBank leftSite leftSite 0 0 J J)
    (rightWire : (1 : Matrix B B ℂ) ∈ R.currentCodeMapBank rightSite rightSite 0 0 K K)
    (leftCopy : (coordinateCopy (C := A)) ∈ R.currentCodeMapBank leftSite (Fin.append leftSite leftSite) 0
      (Fin.append 0 0) J (orderedProductChart J J))
    (right_copy : (coordinateCopy (C := B)) ∈ R.currentCodeMapBank rightSite (Fin.append rightSite rightSite) 0
      (Fin.append 0 0) K (orderedProductChart K K))
    (L : NativeProbeExchange R emb leftSite leftSite J J)
    (B₀ : NativeProbeExchange R emb rightSite rightSite K K)
    (across : NativeProbeExchange R emb leftSite rightSite J K)
    (back : NativeProbeExchange R emb rightSite leftSite K J) :
    NativeNeutralProbeFamily R (FineProbeLabel A B) where
  shore := id
  chart := fun
    | false => J
    | true => K
  isometry := fun
    | false => lIso
    | true => rIso
  wire := fun
    | false => leftWire
    | true => rightWire
  copy := fun
    | false => leftCopy
    | true => right_copy
  exchange := fun
    | false,false => L
    | true,true => B₀
    | false,true => across
    | true,false => back

end NativeNeutralProbeFamily

namespace Spectator.PlacedTagOneSupportPair

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (pair : PlacedTagOneSupportPair R)

local notation "emb" => P.field.complexEmbedding
local notation "H" => (Matrix.of fun i j : Fin q => emb (P.block i j))
local notation "L" => physicalPinChart (leftColourEmbedding q q)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "ls" => (fun _ : Fin 1 => false)
local notation "rs" => (fun _ : Fin 1 => true)
local notation "S" => pair.right.rightSupport
local notation "T" => pair.left.swapShores.rightSupport

end Spectator.PlacedTagOneSupportPair
end SymPlGH.TwoSorted
