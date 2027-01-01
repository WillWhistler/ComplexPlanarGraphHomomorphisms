module

public import SymPlGH.Problem.Checkerboard.CheckerboardMacroPlacement
public import SymPlGH.Problem.NativeSeam.NativeSeamPlacement
public import Mathlib.Data.List.Rotate

/-!
# Read placed native sockets by stable macro names

Each fine wire keeps its macro arc name and its lane within that arc.
The agreement with the placed graph refers to the actual directed
connector ends and the measured cyclic order of each native piece.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open SymPlGH.Record

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C Wire : Type} {Port : C → Type} (A : NativeSeamPlacement R Port Wire)

/-- A fine connector is named by a stable macro arc and a fine lane.
An empty word has no fine lane. Its macro socket may still appear in
the written cyclic row. -/
structure MacroSockets (layout : CheckerboardMacroPlacement) where
  site : C ↪ ℕ
  wire : Wire ↪ ℕ × ℕ
  socket : ∀ c, Port c → CheckerboardMacroPort
  arcAt : ∀ w,
    let source := A.ends.symm (w,false)
    let target := A.ends.symm (w,true)
    ∃ arc : CheckerboardMacroArc,
      layout.2.1[(wire w).1]? = some (some arc) ∧
      arc.1 = ((site source.1,socket source.1 source.2),(site target.1,socket target.1 target.2))
  orderAt : ∀ c,
    ∃ row : CheckerboardMacroSite, ∃ base : ℕ, ∃ width : CheckerboardMacroPort → ℕ,
      layout.1[site c]? = some (some row) ∧ row.2.Nodup ∧
      (List.ofFn (fun i => socket c ((A.pieces c).order i))).rotate base =
        row.2.flatMap (fun p => List.replicate (width p) p)

namespace MacroSockets

variable {A} {layout : CheckerboardMacroPlacement} (read : A.MacroSockets layout)

/-- The coupons at the selected sites. -/
def selected (sites : Set ℕ) : Set C := {c | read.site c ∈ sites}

/-- Read the retained fine connector at its literal macro/lane
address. This is the same wire that indexes the exterior tensor. -/
def exteriorWire (sites : Set ℕ) : A.ExteriorWire (read.selected sites) ↪ ℕ × ℕ :=
  (Function.Embedding.subtype _).trans read.wire

end MacroSockets
end SymPlGH.TwoSorted.NativeSeamPlacement
