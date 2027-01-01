module

public import SymPlGH.Problem.Native.NativeMarkedSourcePacket

/-!
# The current annotation of a right packet

Each port tests the residue of its own shore. Equal right residues
give the same marked cut, with the same charts, passage tables and
source cube.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Matrix

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin n → Bool} {v : Fin m → Bool}
  {p q : Fin n → R.PortCurrent} {s t : Fin m → R.PortCurrent}

def MarkedRectangularOperator.withShoreCurrents
    (G : MarkedRectangularOperator R u v p s)
    (source : ∀ i, if u i then (p i).2 = (q i).2 else (p i).1 = (q i).1)
    (target : ∀ i, if v i then (s i).2 = (t i).2 else (s i).1 = (t i).1) :
    MarkedRectangularOperator R u v q t where
  gadget := G.gadget
  entry i := by
    have same := source i
    cases side : u i <;> simp only [side,Bool.false_eq_true,ite_false,ite_true] at same
    all_goals simpa only [ResiduePalette.CurrentNeutral,side,Bool.false_eq_true,ite_false,ite_true,
      Prod.fst_add,Prod.snd_add,same] using G.entry i
  exit i := by
    have same := target i
    cases side : v i <;> simp only [side,Bool.false_eq_true,ite_false,ite_true] at same
    all_goals simpa only [ResiduePalette.CurrentNeutral,side,Bool.false_eq_true,ite_false,ite_true,
      Prod.fst_sub,Prod.snd_sub,same] using G.exit i

variable {embed : P.field.K →+* ℂ} {X I : Type}
  [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  {a b : Fin 1 → R.PortCurrent}

local notation "rightSite" => (fun _ : Fin 1 => true)

/-- Re-express the current on an occupied original right cut. -/
def NativePacketCut.withRightCurrent (A : NativePacketCut R embed rightSite a X)
    (equal : ∀ i, (a i).2 = (b i).2) : NativePacketCut R embed rightSite b X where
  chart := A.chart
  isometry := A.isometry
  gauge := A.gauge
  projector := A.projector.withShoreCurrents equal equal
  projectorScale := A.projectorScale
  projectorRead := A.projectorRead

/-- The passage on a re-expressed right cut is the same marked
map with the same original field coefficient. -/
def NativePacketPassage.withRightCurrent {A : NativePacketCut R embed rightSite a X}
    {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
    (B : NativePacketPassage A side colour) (equal : ∀ i, (a i).2 = (b i).2) :
    NativePacketPassage (A.withRightCurrent equal) side colour where
  operator := B.operator
  blocks := B.blocks
  placed := B.placed.withShoreCurrents
    (fun i => Fin.addCases (fun j => by simp [Fin.append_left])
      (fun j => by simp only [Fin.append_right,ite_true,equal]) i)
    (fun i => Fin.addCases (fun j => by simp only [Fin.append_left,ite_true,equal])
      (fun j => by simp only [Fin.append_right]; split <;> trivial) i)
  scale := B.scale
  read := B.read

variable {U : Type} {left right : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true left right embed} {f g : U}

/-- The source endpoints and cube are on the same original
right packet at the matching physical right current. -/
def NativeMarkedSourcePacket.withRightCurrent
    (A : NativeMarkedSourcePacket source f g rightSite a X)
    (equal : ∀ i, (a i).2 = (b i).2) : NativeMarkedSourcePacket source f g rightSite b X where
  cut := A.cut.withRightCurrent equal
  left := A.left.withRightCurrent equal
  right := A.right.withRightCurrent equal
  cube := A.cube

end SymPlGH.TwoSorted
