module

public import SymPlGH.Problem.Original.OriginalRibbonFineSockets
public import SymPlGH.Problem.Ordered.OrderedGraphDrawing

/-!
# The fine outside cut at an original vertex disk

The boundary is precisely the old ports of that vertex, each
expanded into its directed finite word. Every other endpoint and
every open fine strand stays outside the disk.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {C : ∀ v, ExactDrawingVertexDisk D v (U v)}
variable {R : E → Set Plane}
variable (S : ∀ e, ExactDrawingEdgeStrip C e (R e))
variable (apart : Pairwise fun e f => Disjoint (S e).closedStrip (S f).closedStrip)
variable (width : E → ℕ) (v : V)
variable (row : NumberedRimCapMeasure (C v).chart (outgoingRibbonCap S v))

local notation "Darts" => {a : Dart E // Prod.fst (MultiGraph.dartPair G a) = v}
local notation "Vertex" => (Σ e, Fin (width e)) × Bool
local notation "Touching" => {p : Vertex // Prod.fst (MultiGraph.dartPair G (Sigma.fst (Prod.fst p),Prod.snd p)) = v}
local notation "Bank" => (fun i => width (Prod.fst (Subtype.val (NumberedRimCapMeasure.label row i))))
local notation "Count" => ∑ i, (Bank i)

def touchingRibbonEquiv : (Σ a : Darts, Fin (width a.val.1)) ≃ Touching where
  toFun s := ⟨(⟨s.1.val.1,s.2⟩,s.1.val.2),s.1.prop⟩
  invFun p := ⟨⟨(p.val.1.1,p.val.2),p.prop⟩,p.val.1.2⟩
  left_inv := by rintro ⟨⟨⟨a,b⟩,h⟩,i⟩; rfl
  right_inv := by rintro ⟨⟨⟨e,i⟩,s⟩,h⟩; rfl

def numberedFineSockets : Fin Count ≃ Touching :=
  (finSigmaFinEquiv (n := Bank)).symm.trans
    ((Equiv.sigmaCongr row.label (fun i => if row.reverseCap (row.label i) then Fin.revPerm else Equiv.refl _)).trans
      (touchingRibbonEquiv width v))

/-- Separate the printed fine exits of this original disk from
every other vertex of the same exterior drawing. -/
def fineRibbonPorts : Fin Count ↪ Vertex :=
  (numberedFineSockets S width v row).toEmbedding.trans
    ⟨Subtype.val,Subtype.val_injective⟩

/-- A vertex is a fine ribbon port exactly when its dart starts at `v`. -/
theorem mem_range_fineRibbonPorts (p : Vertex) :
    p ∈ range (fineRibbonPorts S width v row) ↔ (G.dartPair (p.1.1,p.2)).1 = v := by
  constructor
  · rintro ⟨i,rfl⟩
    exact (numberedFineSockets S width v row i).prop
  · intro hit
    obtain ⟨i,read⟩ := (numberedFineSockets S width v row).surjective ⟨p,hit⟩
    exact ⟨i,congrArg Subtype.val read⟩

end PlanarHom.MultiGraph.PlaneDrawing
