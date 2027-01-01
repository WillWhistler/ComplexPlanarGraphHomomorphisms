module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeSeamGraph
public import SymPlGH.Problem.BlackFace.BlackFaceNativeRibbon

/-!
# Each seam has one site socket and one opposite socket

The site end is found from the signed arm or original black
dart. The other end is the corresponding signed coupon or
ordered trace position. The ribbon pairing switches these
two endpoints of exactly the same named rail.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.TwoSorted
open scoped Classical

variable (input : PlaneInput)
variable (success : (numberedCheckerboardProgram.run
  (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
variable (seed : PublicBlackDart input)

local notation "Coupon" => CheckerboardNativeCoupon input success seed
local notation "Socket" => CheckerboardNativeSocket input success seed
local notation "Wire" => CheckerboardNativeWire input success

def siteSockets :
    ((v : PublicExteriorSite input) × CheckerboardSiteRailSlot input v) ≃ Wire :=
  (Equiv.sigmaSumDistrib (CheckerboardPrintedArms input)
    (fun v => CheckerboardPrintedLeaves input v × Fin 2)).trans
    ((checkerboardSignedArmWires input success).symm.sumCongr
      (((Equiv.sigmaProdDistrib (CheckerboardPrintedLeaves input) (Fin 2)).symm).trans
        ((checkerboardSiteLeafDarts input).prodCongr (Equiv.refl (Fin 2)))))

def traceSockets :
    ((f : CheckerboardNativeFace input seed) × (Fin (checkerboardNativeFaceWidth input seed f) × Fin 2)) ≃
      PublicCheckerboardContourSlot input seed × Fin 2 where
  toFun p := (checkerboardNativeFaceSlot input seed p.1 p.2.1,p.2.2)
  invFun
    | (.inl j,rail) => ⟨none,(j,rail)⟩
    | (.inr ⟨f,j⟩,rail) => ⟨some f,(j,rail)⟩
  left_inv := by
    rintro ⟨face,j,rail⟩
    cases face <;> rfl
  right_inv := by
    rintro ⟨(j | ⟨f,j⟩),rail⟩ <;> rfl

def otherSockets :
    ((c : PublicNegativeEdge input success ⊕ CheckerboardNativeFace input seed) × Socket (.inr c)) ≃ Wire :=
  (Equiv.sumSigmaDistrib (fun c => Socket (.inr c))).trans
    ((Equiv.sigmaEquivProd (PublicNegativeEdge input success) Bool).sumCongr
      ((traceSockets input seed).trans ((publicCheckerboardContourSlots input success seed).prodCongr
        (Equiv.refl (Fin 2)))))

def twoEnds {W : Type} : W ⊕ W ≃ W × Bool where
  toFun := Sum.elim (fun w => (w,false)) (fun w => (w,true))
  invFun p := if p.2 then .inr p.1 else .inl p.1
  left_inv p := by cases p <;> rfl
  right_inv := by rintro ⟨w,(_|_)⟩ <;> rfl

/-- End bit false is the site socket, and true is the matching
signed coupon or face socket. -/
def checkerboardNativeSocketEnds : ((c : Coupon) × Socket c) ≃ Wire × Bool :=
  (Equiv.sumSigmaDistrib Socket).trans
    (((siteSockets input success).sumCongr (otherSockets input success seed)).trans twoEnds)

/-- The wire end of a coupon socket is the native socket wire of that coupon port. -/
theorem checkerboardNativeSocketEnds_wire (c : Coupon) (port : Socket c) :
    (checkerboardNativeSocketEnds input success seed ⟨c,port⟩).1 =
      checkerboardNativeSocketWire input success seed c port := by
  rcases c with v | (edge | face)
  · rcases port with arm | ⟨leaf,rail⟩ <;> rfl
  · rfl
  · rfl

/-- The end bit of a site rail socket is `false`. -/
theorem checkerboardNativeSocketEnds_site (v : PublicExteriorSite input) (slot : CheckerboardSiteRailSlot input v) :
    (checkerboardNativeSocketEnds input success seed ⟨.inl v,slot⟩).2 = false := rfl

/-- The two metric ribbon endpoints have the assigned sockets, so
all wire identifications are read from the same occurrence graph. -/
def checkerboardNativeSocketOfRibbon :
    VariableRibbonDart (checkerboardNativeRibbonExtra input success) ≃ ((c : Coupon) × Socket c) :=
  (checkerboardRibbonDart input success).trans (checkerboardNativeSocketEnds input success seed).symm

end SymPlGH.Record
