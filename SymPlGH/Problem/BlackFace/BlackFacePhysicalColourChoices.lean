module

public import SymPlGH.Problem.BlackFace.BlackFacePhysicalShapeRows
public import SymPlGH.Problem.BlackFace.BlackFaceExteriorPublicFactors

/-!
# One colour choice at each original checkerboard site

The emitted site coupons each choose one original colour.
The signed edge and unopened trace coupons have only one choice.
Transporting through the vertex indices gives the original pair
of left and right assignments without extra summation factors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted

variable (input : PlaneInput)
abbrev BlackFacePhysicalColourChoices.map := publicBlockFaceMap input
open BlackFacePhysicalColourChoices
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)
variable (seed : PublicBlackDart input)
variable (l r : ℕ)

def BlackFacePhysicalColourChoices.siteChoice : PublicExteriorSite input → Type :=
  Sum.elim (fun _ => Fin l) (fun _ => Fin r)

abbrev BlackFacePhysicalColourChoices.vertex := PublicCheckerboardVertex input success seed
def roleChoice : vertex input success seed → Type :=
  Sum.elim (siteChoice input l r) (fun _ => Unit)

abbrev BlackFacePhysicalColourChoices.index := publicCheckerboardVertexIndex input success seed
abbrev BlackFacePhysicalColourChoices.shape := publicCheckerboardShape input success seed

/-- The local choice on an actual numbered output vertex. -/
def PublicCheckerboardChoice (v : Fin (shape input success seed).vertexCount) : Type :=
  roleChoice input success seed l r ((index input success seed).symm v)

@[instance_reducible]
def roleFintype (v : vertex input success seed) :
    Fintype (roleChoice input success seed l r v) :=
  match v with
  | .inl (.inl _) => inferInstanceAs (Fintype (Fin l))
  | .inl (.inr _) => inferInstanceAs (Fintype (Fin r))
  | .inr _ => inferInstanceAs (Fintype Unit)

/-- The colour choices at every vertex are finite. -/
@[instance_reducible]
def publicCheckerboardChoiceFintype (v : Fin (shape input success seed).vertexCount) :
    Fintype (PublicCheckerboardChoice input success seed l r v) :=
  roleFintype input success seed l r ((index input success seed).symm v)

def unitFunctions (A : Type) : (A → Unit) ≃ Unit where
  toFun _ := ()
  invFun _ _ := ()
  left_inv _ := funext fun _ => Subsingleton.elim _ _
  right_inv _ := rfl

def chosenSites : (∀ v, roleChoice input success seed l r v) ≃ PublicBlockAssignment input l r :=
  (Equiv.sumPiEquivProdPi (roleChoice input success seed l r)).trans <|
    ((Equiv.sumPiEquivProdPi (siteChoice input l r)).prodCongr (unitFunctions _)).trans <|
      Equiv.prodUnique _ Unit

/-- Exact equality between choosing the emitted local terms and
choosing one colour at each original public vertex. -/
def publicCheckerboardColourChoices :
    (∀ v, PublicCheckerboardChoice input success seed l r v) ≃ PublicBlockAssignment input l r :=
  (Equiv.piCongrLeft (roleChoice input success seed l r) (index input success seed).symm).trans
    (chosenSites input success seed l r)

end SymPlGH.Record
