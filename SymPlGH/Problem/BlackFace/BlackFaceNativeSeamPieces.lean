module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeSeamGraph

/-!
# Actual ordered pieces for the checkerboard rail graph

A site uses its ordered signed-arm and matrix-rail triples.
The signed coupon has the original incoming right port and
outgoing left port. A trace reverses its whole input word at
the oriented disc boundary.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeOrderedRailPiece

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
variable {Socket : Type} {shore : Socket → Bool} {word : Fin n → Bool}

/-- Keep the original marked graph and attach the socket names
in its exact contour order. -/
def nameSockets (G : ResidueBoundaryGadget R word) (order : Fin n ≃ Socket)
    (typed : word = shore ∘ order) : NativeOrderedRailPiece R Socket shore :=
  ⟨n,order,typed ▸ G⟩

/-- Naming the sockets of a boundary gadget keeps its input. -/
theorem nameSockets_input (G : ResidueBoundaryGadget R word) (order : Fin n ≃ Socket)
    (typed : word = shore ∘ order) :
    (nameSockets G order typed).gadget.input = G.input := by
  unfold nameSockets
  cases typed
  rfl

end SymPlGH.TwoSorted.NativeOrderedRailPiece

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical

variable (input : PlaneInput)
abbrev BlackFaceNativeSeamPieces.map := publicBlockFaceMap input
open BlackFaceNativeSeamPieces
variable (well : (map input).WellFormed)
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)
variable (seed : PublicBlackDart input)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
variable {grade leaf : R.PortCurrent}

local notation "one[" a "]" => (fun _ : Fin 1 => a)
local notation "Socket" => CheckerboardNativeSocket input success seed
local notation "WireSide" => checkerboardNativeWireShore input success
local notation "WireAt" => checkerboardNativeSocketWire input success seed

variable (v : PublicExteriorSite input) (n : ℕ)
variable (count : (checkerboardArmWord (checkerboardPrintedSiteRow input v)).length = n+1)

abbrev BlackFaceNativeSeamPieces.siteWord := checkerboardSiteShore (shoreSide v) false n

def siteContour :
    Fin (0 + checkerboardSiteArity n) ≃ Socket (.inl v) :=
  (finCongr (Nat.zero_add _)).trans (checkerboardSiteRailSlot input well success v n count)

attribute [local irreducible] checkerboardSiteRailSlot checkerboardSiteSlotWire
attribute [local irreducible] publicCheckerboardContourSlots publicBlackDartEquiv

theorem siteContour_typed :
    operatorContour (Fin.elim0 : Fin 0 → Bool) (siteWord input v n) =
      WireSide ∘ WireAt (.inl v) ∘ (siteContour input well success seed v n count) := by
  funext i
  let location := finCongr (Nat.zero_add (checkerboardSiteArity n))
  obtain ⟨j,eq⟩ := location.symm.surjective i
  have index : location.symm j = Fin.natAdd 0 j := Fin.ext (by simp [location])
  rw [← eq]
  have root : operatorContour (Fin.elim0 : Fin 0 → Bool) (siteWord input v n) (location.symm j) =
      siteWord input v n j :=
    (congrArg (operatorContour Fin.elim0 (siteWord input v n)) index).trans (Fin.append_right _ _ _)
  refine root.trans ?_
  simp only [Function.comp_apply,siteContour,Equiv.trans_apply,show finCongr (Nat.zero_add (checkerboardSiteArity n)) = location from rfl,
    Equiv.apply_symm_apply]
  change siteWord input v n j =
    WireSide (checkerboardSiteSlotWire input success v (checkerboardSiteRailSlot input well success v n count j))
  obtain ⟨⟨arm,rail⟩,rfl⟩ := (checkerboardSiteTripleIndex n).surjective j
  rw [siteWord,checkerboardSiteShore_at_triple]
  refine Fin.cases ?_ (fun r => ?_) rail
  · rw [checkerboardSiteRailSlot_arm,checkerboardSiteSlotWire_arm_shore]
    rfl
  · rw [checkerboardSiteRailSlot_leaf,checkerboardSiteSlotWire]
    change checkerboardAtomShore (shoreSide v) false r.succ = false
    fin_cases r <;> rfl

/-- Use the actual completed marked site, with its native ports
named by the original arm and black visit. -/
def checkerboardNativeSitePiece
    (site : MarkedRectangularOperator R Fin.elim0 (siteWord input v n) Fin.elim0
      (checkerboardSiteCurrent grade leaf n)) :
    NativeOrderedRailPiece R (Socket (.inl v)) (WireSide ∘ WireAt (.inl v)) :=
  NativeOrderedRailPiece.nameSockets site.gadget
    (siteContour input well success seed v n count) (siteContour_typed input well success seed v n count)

/-- The signed piece is read right to left in its actual input-output order. -/
def checkerboardNativeSignedPiece (e : PublicNegativeEdge input success)
    (right_grade left_grade : R.PortCurrent)
    (edge : MarkedRectangularOperator R one[true] one[false] one[right_grade] one[left_grade]) :
    NativeOrderedRailPiece R (Socket (.inr (.inl e))) (WireSide ∘ WireAt (.inr (.inl e))) :=
  NativeOrderedRailPiece.nameSockets edge.gadget finTwoEquiv (by
    funext i
    fin_cases i <;> rfl)

abbrev traceLength (f : CheckerboardNativeFace input seed) := checkerboardNativeFaceWidth input seed f * 2

/-- The closed selected or unopened face reads both physical
rails of each visit, with the reflected boundary order. -/
def checkerboardNativeFacePiece (f : CheckerboardNativeFace input seed)
    (current : Fin (traceLength input seed f) → R.PortCurrent)
    (trace : MarkedRectangularOperator R (fun _ : Fin (traceLength input seed f) => false)
      Fin.elim0 current Fin.elim0) :
    NativeOrderedRailPiece R (Socket (.inr (.inr f))) (WireSide ∘ WireAt (.inr (.inr f))) :=
  NativeOrderedRailPiece.nameSockets trace.gadget
    (Fin.revPerm.trans finProdFinEquiv.symm) (by
      funext i
      change operatorContour (fun _ : Fin (traceLength input seed f) => false) (Fin.elim0 : Fin 0 → Bool) i = false
      refine Fin.addCases (fun j => ?_) (fun j => j.elim0) i
      rw [operatorContour,Fin.append_left]
      rfl)

end SymPlGH.Record
