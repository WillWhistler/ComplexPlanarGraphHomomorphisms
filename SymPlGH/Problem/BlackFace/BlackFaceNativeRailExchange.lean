module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeFaceOrder
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSiteDartOrder

/-!
# Exchange the names at both ends of each doubled spoke

Both rails of a doubled spoke have the same coupon owners.
Exchanging the rail names conjugates the compiled rotation and
fixes all the signed wires. The exchanged face rotation agrees
with the original flattened trace word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted PlanarHom.MultiGraph.Kasteleyn
open scoped Classical

variable (input : PlaneInput)
    (success : (numberedCheckerboardProgram.run
      (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input)

local notation "Coupon" => CheckerboardNativeCoupon input success seed
local notation "Socket" => CheckerboardNativeSocket input success seed
local notation "Wire" => CheckerboardNativeWire input success
local notation "Ends" => checkerboardNativeSocketEnds input success seed
local notation "Rows" => checkerboardNativeRotationRows input success seed

/-- Exchange the two actual matrix wires while fixing all signed wires. -/
def checkerboardNativeRailExchange : Equiv.Perm Wire :=
  (Equiv.refl _).sumCongr ((Equiv.refl _).prodCongr Fin.revPerm)

/-- Keep the direction of each edge, so both ends use its new name. -/
def checkerboardNativeDartRailExchange : Equiv.Perm (Dart Wire) :=
  (checkerboardNativeRailExchange input success).prodCongr (Equiv.refl Bool)

/-- Use the same exchange of names in each original coupon's socket chart. -/
def checkerboardNativeSocketRailExchange (c : Coupon) : Equiv.Perm (Socket c) := by
  rcases c with v | (e | face)
  · exact (Equiv.refl _).sumCongr ((Equiv.refl _).prodCongr Fin.revPerm)
  · exact Equiv.refl _
  · exact (Equiv.refl _).prodCongr Fin.revPerm

/-- Exchanging the rail names twice gives the dart back. -/
@[simp] theorem checkerboardNativeDartRailExchange_twice (a : Dart Wire) :
    checkerboardNativeDartRailExchange input success (checkerboardNativeDartRailExchange input success a) = a := by
  rcases a with ⟨(e | ⟨d,k⟩),bit⟩
  · rfl
  · change (Sum.inr (d,k.rev.rev),bit) = _
    rw [Fin.rev_rev]

/-- The rail exchange fixes the rails of signed edges. -/
@[simp] theorem checkerboardNativeDartRailExchange_signed (e : PublicNegativeEdge input success) (b bit : Bool) :
    checkerboardNativeDartRailExchange input success (.inl (e,b),bit) = (.inl (e,b),bit) := rfl

/-- The same fixed socket names are transformed on the coupon and
wire sides of the actual address equivalence. -/
theorem checkerboardNativeDartRailExchange_socket (c : Coupon) (p : Socket c) :
    checkerboardNativeDartRailExchange input success (checkerboardNativeSocketDart input success seed c p) =
      checkerboardNativeSocketDart input success seed c (checkerboardNativeSocketRailExchange input success seed c p) := by
  rcases c with v | (e | face)
  · rcases p with arm | ⟨leaf,k⟩ <;> rfl
  · rfl
  · rcases p with ⟨j,k⟩
    rfl

/-- Both names of any doubled spoke belong to the same typed
coupon at each end. -/
theorem checkerboardNativeDartRailExchange_host (a : Dart Wire) :
    ((checkerboardNativeRailSkeleton input success seed).dartPair (checkerboardNativeDartRailExchange input success a)).1 =
      ((checkerboardNativeRailSkeleton input success seed).dartPair a).1 := by
  let host := fun d => ((checkerboardNativeRailSkeleton input success seed).dartPair d).1
  let c := host a
  obtain ⟨p,read⟩ := (checkerboardNativeHostSocket input success seed c).surjective ⟨a,rfl⟩
  have same : checkerboardNativeSocketDart input success seed c p = a := congrArg Subtype.val read
  calc
    _ = host (checkerboardNativeDartRailExchange input success (checkerboardNativeSocketDart input success seed c p)) :=
      congrArg (host ∘ checkerboardNativeDartRailExchange input success) same.symm
    _ = c := (congrArg host (checkerboardNativeDartRailExchange_socket input success seed c p)).trans
      (checkerboardNativeSocketDart_host input success seed c _)
    _ = _ := rfl

/-- Read the same wheel rotation after the coherent exchange of
its two original matrix wire names. -/
def checkerboardNativeExchangedRotation : Equiv.Perm (Dart Wire) :=
  (checkerboardNativeDartRailExchange input success).trans ((Rows).rotation.trans
    (checkerboardNativeDartRailExchange input success))

variable (f : CheckerboardNativeFace input seed)

abbrev BlackFaceNativeRailExchange.width := checkerboardNativeFaceWidth input seed f
open BlackFaceNativeRailExchange
abbrev BlackFaceNativeRailExchange.faceDart (q : Fin (width input seed f) × Fin 2) :=
  checkerboardNativeSocketDart input success seed (.inr (.inr f)) q

/-- The old full reversal reads the face correctly when both
ends of each doubled spoke exchange their names. -/
theorem checkerboardNativeFaceOrder_next_after_exchange (i : Fin (width input seed f*2)) :
    let order : Fin (width input seed f*2) ≃ Fin (width input seed f) × Fin 2 :=
      Fin.revPerm.trans finProdFinEquiv.symm
    faceDart input success seed f (order (finRotate (width input seed f*2) i)) =
      checkerboardNativeExchangedRotation input success seed (faceDart input success seed f (order i)) := by
  intro order
  have chart (j : Fin (width input seed f*2)) :
      checkerboardNativeDartRailExchange input success (faceDart input success seed f (order j)) =
        faceDart input success seed f (checkerboardFaceWheelOrder (width input seed f) j) := by
    rw [checkerboardFaceWheelOrder_eq_swap_reversedFlat,checkerboardNativeDartRailExchange_socket]
    rfl
  change _ = checkerboardNativeDartRailExchange input success
    ((Rows).rotation (checkerboardNativeDartRailExchange input success (faceDart input success seed f (order i))))
  let exchange := checkerboardNativeDartRailExchange input success
  have reads := (congrArg (Rows).rotation (chart i)).trans
    ((checkerboardNativeFaceWheelOrder_next input success seed f i).symm.trans
      (chart (finRotate (width input seed f*2) i)).symm)
  exact ((congrArg exchange reads).trans (checkerboardNativeDartRailExchange_twice input success _)).symm

end SymPlGH.Record
