module

public import SymPlGH.Source.NativeCurrentIncidences

/-!
# The original itinerary from a vacuum to its owner

The itinerary is the successive port read of the joined wires.
A repeated coupon centre may appear at distinct rail ports.
-/

@[expose] public section

namespace SymPlGH.Source

namespace NativeCurrentIncidences

variable {T V O : Type*} {width : T → ℕ} (I : NativeCurrentIncidences width V O)

/-- A route whose last port is an original owner entry. -/
structure Itinerary (vacuum : V) (n : ℕ) where
  visited : Fin (n+1) → I.Port
  owner : O
  read : ∀ i, followCurrentWire I.next i.val (I.start vacuum) = some (visited i)
  last : visited (Fin.last n) = .inr (.inr owner)

namespace Itinerary

variable {I} {v : V} {n : ℕ} (path : I.Itinerary v n)

/-- A current path starts at the itinerary's start. -/
theorem source : path.visited 0 = I.start v := (Option.some.inj (path.read 0)).symm

/-- Each step of a current path follows the itinerary. -/
theorem step (i : Fin n) :
    I.next (path.visited i.castSucc) = some (path.visited i.succ) := by
  have prior : followCurrentWire I.next i.val (I.start v) = some (path.visited i.castSucc) :=
    path.read i.castSucc
  simpa only [Fin.val_succ,followCurrentWire,prior,Option.bind_some] using path.read i.succ

/-- A current path visits no point twice. -/
theorem injective : Function.Injective path.visited := by
  intro i j same
  have one := path.read i
  have other := path.read j
  rw [same] at one
  exact Fin.ext (I.unique_visit one other).2

include path in
/-- A current path has positive length. -/
theorem positive : 0 < n := by
  by_contra off
  have zero : n = 0 := Nat.eq_zero_of_not_pos off
  have equal : Fin.last n = (0 : Fin (n+1)) := Fin.ext zero
  have impossible := path.last
  rw [equal,path.source] at impossible
  exact Sum.inl_ne_inr impossible

end Itinerary

variable [Fintype T] [Fintype V] [Fintype O]

end NativeCurrentIncidences
end SymPlGH.Source
