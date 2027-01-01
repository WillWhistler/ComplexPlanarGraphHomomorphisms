module

public import SymPlGH.Core.Code.CodeDiagramMatrices
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Exact conservation under the source-one entrance comparisons

Each wire has its own occupied coordinates and two encoded ends.
Every fixed coupon is read in the coordinates of its incident wires.
The comparison at each seam closes the two corresponding encoded
ends, including when the original wire has both ends at one coupon.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open Matrix
open scoped Matrix BigOperators Classical

section Product

variable {E : Type} [Fintype E] {X Y Z : E → Type}

def NativeSourceOneNetworkValue.wireProduct (M : ∀ e, Matrix (Y e) (X e) ℂ) : Matrix (∀ e, Y e) (∀ e, X e) ℂ :=
  Matrix.of fun y x => ∏ e, M e (y e) (x e)
open NativeSourceOneNetworkValue

end Product

variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
    (outVertex inVertex : E → V) {X Y Z : E → Type}
    [∀ e, Fintype (X e)]

abbrev NativeSourceOneNetworkValue.At (f : E → V) (D : E → Type) (v : V) := (e : {e // f e = v}) → D e.val
open NativeSourceOneNetworkValue
abbrev NativeSourceOneNetworkValue.restrictAt (f : E → V) {D : E → Type} (v : V) (x : ∀ e, D e) : At f D v :=
  fun e => x e.val

/-- The two coordinates of a coupon keep its outgoing and incoming
wire occurrences, even when a loop has the same coupon at both ends. -/
abbrev EntranceCoupon (D : E → Type) (v : V) := Matrix (At outVertex D v) (At inVertex D v) ℂ

def NativeSourceOneNetworkValue.couponMatrix (T : ∀ v, EntranceCoupon outVertex inVertex X v) :
    Matrix (∀ e, X e) (∀ e, X e) ℂ :=
  Matrix.of fun y x => ∏ v, T v (restrictAt outVertex v y) (restrictAt inVertex v x)

/-- The closed value on the original wire assignments. -/
def entranceValue (T : ∀ v, EntranceCoupon outVertex inVertex X v) : ℂ :=
  (couponMatrix outVertex inVertex T).trace

/-- Encode the original coupon on each of its ordered occupied ends. -/
def encodedEntranceCoupon (A : ∀ e, Matrix (Y e) (X e) ℂ) (B : ∀ e, Matrix (Z e) (X e) ℂ)
    (T : ∀ v, EntranceCoupon outVertex inVertex X v) (v : V) : Matrix (At outVertex Y v) (At inVertex Z v) ℂ :=
  wireProduct (fun e : {e // outVertex e = v} => A e.val) * T v *
    (wireProduct (fun e : {e // inVertex e = v} => B e.val))ᴴ

/-- At one coupon each output contributes its chart length and
each input contributes the reciprocal of its chart length. -/
def entranceCouponGauge (start finish : E → ℂˣ) (v : V) : ℂˣ :=
  (∏ e : {e // outVertex e = v}, start e.val) / ∏ e : {e // inVertex e = v}, finish e.val

end SymPlGH.NativeOwner
