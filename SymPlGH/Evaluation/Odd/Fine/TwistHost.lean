module

public import SymPlGH.Evaluation.Odd.Fine.TwistDual
public import SymPlGH.Evaluation.Odd.Fine.SHostAssembly

/-!
# Twisted algebras, passages and S-hosts (Lemma 13.27 and Section 15)

Lemma 13.27, Section 15 (the S-host data).

A structure of twisted correspondences is a pair of structures of the two components whose maps are intertwined by the
twisted unitaries; its laws are the pairs of the laws of the components:

* `Twisted.endFst`, `endSnd`: the end algebras of the components of an end algebra of twisted correspondences;
* `Twisted.frobOf`, `passageOf`, `shoreHostOf`: Frobenius algebras, unitary passages and S-host data of twisted
  correspondences from those of the two components, given that the twisted unitaries intertwine their maps.

On the opened carriers under the slot action:

* `carrierLetterMul_eq`, `carrierLetterUnit_eq`: the product and unit of the opened letter of a carrier with the
  copy product are opened carrier maps after the comparisons;
* `twistLetterAlg`, `twistCarrierLetterAlg`: the opened letters as Frobenius algebras of twisted correspondences
  (their products and units are opened carrier maps after the comparisons, so they commute with the slot action);
* `twistTensorOpened`, `twistShostPass`: the opened maps of two carriers and the S-host passage
  `φ (I ⊗ F(s))(F(r) ⊗ I) φ⁻¹` as maps of twisted correspondences.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {a : K ≃⋆ₐ[ℂ] K}

namespace BimCat

namespace Twisted

/-- The end algebra of the first components of an end algebra of twisted correspondences. -/
abbrev endFst (A : EndAlgebra (monoidalDagger (F := F) (a := a))) : EndAlgebra (bimMonoidalDagger (F := F)) where
  M := A.M.fst
  Md := A.Md.fst
  ev := A.ev.fst
  unit := A.unit.fst

/-- The end algebra of the second components of an end algebra of twisted correspondences. -/
abbrev endSnd (A : EndAlgebra (monoidalDagger (F := F) (a := a))) : EndAlgebra (bimMonoidalDagger (F := F)) where
  M := A.M.snd
  Md := A.Md.snd
  ev := A.ev.snd
  unit := A.unit.snd

/-- **A Frobenius algebra of twisted correspondences** from Frobenius algebras of the two components whose products
and units are intertwined by a twisted unitary. -/
def frobOf (A₁ A₂ : FrobeniusAlgebra (bimMonoidalDagger (F := F))) (u : TwistIso a A₁.obj A₂.obj)
    (hmul : u.U * mat A₁.mul = mat A₂.mul * (u.tensor u).U)
    (hunit : u.U * mat A₁.unit = mat A₂.unit * F.autMat a) :
    FrobeniusAlgebra (monoidalDagger (F := F) (a := a)) where
  obj := ⟨A₁.obj, A₂.obj, u⟩
  mul := ⟨A₁.mul, A₂.mul, hmul⟩
  unit := ⟨A₁.unit, A₂.unit, hunit⟩
  mul_assoc := Hom.ext A₁.mul_assoc A₂.mul_assoc
  unit_mul := Hom.ext A₁.unit_mul A₂.unit_mul
  mul_unit := Hom.ext A₁.mul_unit A₂.mul_unit
  special := Hom.ext A₁.special A₂.special
  frobenius := Hom.ext A₁.frobenius A₂.frobenius

/-- **A unitary passage of twisted correspondences** from unitary passages of the two components intertwined by the
twisted unitaries. -/
def passageOf {X Y : Twisted F a} (c₁ : Passage (bimMonoidalDagger (F := F)) X.fst Y.fst)
    (c₂ : Passage (bimMonoidalDagger (F := F)) X.snd Y.snd)
    (h : (Y.u.tensor X.u).U * mat c₁.map = mat c₂.map * (X.u.tensor Y.u).U) :
    Passage (monoidalDagger (F := F) (a := a)) X Y where
  map := ⟨c₁.map, c₂.map, h⟩
  unitary_left := Hom.ext c₁.unitary_left c₂.unitary_left
  unitary_right := Hom.ext c₁.unitary_right c₂.unitary_right

/-- **S-host data of twisted correspondences** (Section 15) from S-host data of the two components whose hosts,
corners and cuts are related by twisted unitaries intertwining all their maps. -/
def shoreHostOf (A : EndAlgebra (monoidalDagger (F := F) (a := a))) (H₁ : ShoreHost (endFst A))
    (H₂ : ShoreHost (endSnd A)) (uZ : TwistIso a H₁.Z.obj H₂.Z.obj) (uA : TwistIso a H₁.cA.obj H₂.cA.obj)
    (uE : TwistIso a H₁.E H₂.E)
    (hZmul : uZ.U * mat H₁.Z.mul = mat H₂.Z.mul * (uZ.tensor uZ).U)
    (hZunit : uZ.U * mat H₁.Z.unit = mat H₂.Z.unit * F.autMat a)
    (hAmul : uA.U * mat H₁.cA.mul = mat H₂.cA.mul * (uA.tensor uA).U)
    (hAunit : uA.U * mat H₁.cA.unit = mat H₂.cA.unit * F.autMat a)
    (hp : F.autMat a * mat H₁.p = mat H₂.p * F.autMat a)
    (hs : uZ.U * mat H₁.s = mat H₂.s * (A.M.u.tensor A.Md.u).U)
    (hc : (uA.tensor uZ).U * mat H₁.c.map = mat H₂.c.map * (uZ.tensor uA).U)
    (hk : uA.U * mat H₁.k = mat H₂.k * uE.U) : ShoreHost A where
  Z := frobOf H₁.Z H₂.Z uZ hZmul hZunit
  cA := frobOf H₁.cA H₂.cA uA hAmul hAunit
  p := ⟨H₁.p, H₂.p, hp⟩
  hpZ := Hom.ext H₁.hpZ H₂.hpZ
  hpA := Hom.ext H₁.hpA H₂.hpA
  s := ⟨H₁.s, H₂.s, hs⟩
  sr := Hom.ext H₁.sr H₂.sr
  srange := Hom.ext H₁.srange H₂.srange
  smul := Hom.ext H₁.smul H₂.smul
  sunit := Hom.ext H₁.sunit H₂.sunit
  c := passageOf (X := ⟨H₁.Z.obj, H₂.Z.obj, uZ⟩) (Y := ⟨H₁.cA.obj, H₂.cA.obj, uA⟩) H₁.c H₂.c hc
  c_mul := Hom.ext H₁.c_mul H₂.c_mul
  c_unit := Hom.ext H₁.c_unit H₂.c_unit
  c_Dmul := Hom.ext H₁.c_Dmul H₂.c_Dmul
  c_Dunit := Hom.ext H₁.c_Dunit H₂.c_Dunit
  E := ⟨H₁.E, H₂.E, uE⟩
  k := ⟨H₁.k, H₂.k, hk⟩
  kiso := Hom.ext H₁.kiso H₂.kiso
  krange := Hom.ext H₁.krange H₂.krange

end Twisted

end BimCat

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
  SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg) (h_vv : V * Vᴴ = 1)
  (g : SlotPerm (F.slotCount sort))

section Letters

variable {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- **An opened letter as a Frobenius algebra of twisted correspondences**: its product and unit are opened carrier
maps after the comparisons (`letterMul_eq`, `letterUnit_eq`), so they commute with the slot action. -/
def twistLetterAlg {μ : Matrix Y (Y × Y) ℂ} {u : Matrix Y Unit ℂ} (hS : SpecialDaggerFrobeniusMatrix μ u 1)
    (hμ : CodeFamily.Carrier.Hom (P.tensor P) P μ) (hu : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) P u)
    (pass : CPass R V P) (passPP : CPass R V (P.tensor P)) (passU : CPass R V (CodeFamily.Carrier.unitC F)) :
    FrobeniusAlgebra (Twisted.monoidalDagger (F := cornerRefFrobenius hV) (a := cornerSlotAut R hV h_vv g)) :=
  Twisted.frobOf (letterAlg R P hS hV hp hμ hu pass) (letterAlg R P hS hV hp hμ hu pass)
    (carrierTwist R hV hp h_vv g P pass)
    (by
      rw [letterMul_eq R P hS hV hp hμ hu pass passPP]
      exact (twistCarrierTensor R hV hp h_vv g P P pass pass passPP ≫
        twistCarrierHom R hV hp h_vv g hμ passPP pass).comm)
    (by
      rw [letterUnit_eq R P hS hV hp hμ hu pass passU]
      exact ((twistUnitIso R hV hp h_vv g passU).hom ≫ twistCarrierHom R hV hp h_vv g hu passU pass).comm)

/-- The opened letter of a carrier with the copy product, as a Frobenius algebra of `BimCat`. -/
abbrev carrierLetterAlg (hM : ∀ t, CarrierMagic (P.pass t)) (hU : ∀ t, CarrierRowUnit (P.pass t))
    (pass : CPass R V P) : FrobeniusAlgebra (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) :=
  BalObj.toBimFrobenius (openedFrobeniusAlgebra (fun _ : Unit => carrierLetterData R P hV hp hM hU pass) ())

/-- **The product of the opened letter with the copy product is the opened copy after the tensor comparison.** -/
theorem carrierLetterMul_eq (hM : ∀ t, CarrierMagic (P.pass t)) (hU : ∀ t, CarrierRowUnit (P.pass t))
    (pass : CPass R V P) (passPP : CPass R V (P.tensor P)) :
    (carrierLetterAlg R hV hp P hM hU pass).mul =
      (carrierTensorIso R P P hV hp pass pass passPP).hom ≫
        carrierHom R hV hp (CodeFamily.Carrier.hom_copy_of_carrierMagic P hM) passPP pass := by
  apply BimCat.mat_injective
  rw [BimCat.mat_comp, mat_carrierTensorIso_hom]
  change BimCat.mat (BalObj.hom (openedFrobeniusAlgebra
      (fun _ : Unit => carrierLetterData R P hV hp hM hU pass) ()).mul) = _
  rw [BalObj.mat_eq_bflat, bflat_openedFrobeniusAlgebra_mul]
  rw [(carrierLetterData R P hV hp hM hU pass).mF_eq_jt]
  dsimp only [openedFrobeniusAlgebra, FlatFrobeniusData.frobeniusAlgebra, letterObj, balTree,
    MonoidalCategoryStruct.tensorObj, BalObj.bQ, BimTree.Q]
  simp only [conjTranspose_one, one_kronecker_one]
  erw [Matrix.one_mul, Matrix.one_mul]
  exact Matrix.mul_assoc _ _ _

/-- **The unit of the opened letter with the copy product is the opened column of ones after the unit
comparison.** -/
theorem carrierLetterUnit_eq (hM : ∀ t, CarrierMagic (P.pass t)) (hU : ∀ t, CarrierRowUnit (P.pass t))
    (hones : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) P (onesCol Y))
    (pass : CPass R V P) (passU : CPass R V (CodeFamily.Carrier.unitC F)) :
    (carrierLetterAlg R hV hp P hM hU pass).unit =
      (unitCarrierIso R hV hp passU).hom ≫ carrierHom R hV hp hones passU pass := by
  apply BimCat.mat_injective
  rw [BimCat.mat_comp]
  show BimCat.mat (BalObj.hom (openedFrobeniusAlgebra
      (fun _ : Unit => carrierLetterData R P hV hp hM hU pass) ()).unit) =
    BimCat.mat (carrierHom R hV hp hones passU pass) * unitColumns (cornerRefFrobenius hV)
      (carrierData R (CodeFamily.Carrier.unitC F) hV hp passU).letter.bim _
  rw [mat_comp_unitColumns, BalObj.mat_eq_bflat]
  erw [FlatFrobeniusData.bflat_frobeniusAlgebra_unit]
  dsimp only [openedFrobeniusAlgebra, FlatFrobeniusData.frobeniusAlgebra, letterObj, balTree,
    MonoidalCategoryStruct.tensorUnit, BalObj.bQ, BimTree.Q]
  simp only [conjTranspose_one]
  erw [Matrix.one_mul, Matrix.mul_one]
  refine congrArg (unitColumns (cornerRefFrobenius hV) (carrierData R P hV hp pass).letter.bim) ?_
  exact unit_vec_eq R V (onesCol Y)

/-- **An opened letter with the copy product as a Frobenius algebra of twisted correspondences.** -/
def twistCarrierLetterAlg (hM : ∀ t, CarrierMagic (P.pass t)) (hU : ∀ t, CarrierRowUnit (P.pass t))
    (hones : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) P (onesCol Y))
    (pass : CPass R V P) (passPP : CPass R V (P.tensor P)) (passU : CPass R V (CodeFamily.Carrier.unitC F)) :
    FrobeniusAlgebra (Twisted.monoidalDagger (F := cornerRefFrobenius hV) (a := cornerSlotAut R hV h_vv g)) :=
  Twisted.frobOf (carrierLetterAlg R hV hp P hM hU pass) (carrierLetterAlg R hV hp P hM hU pass)
    (carrierTwist R hV hp h_vv g P pass)
    (by
      rw [carrierLetterMul_eq R hV hp P hM hU pass passPP]
      exact (twistCarrierTensor R hV hp h_vv g P P pass pass passPP ≫
        twistCarrierHom R hV hp h_vv g (CodeFamily.Carrier.hom_copy_of_carrierMagic P hM) passPP pass).comm)
    (by
      rw [carrierLetterUnit_eq R hV hp P hM hU hones pass passU]
      exact ((twistUnitIso R hV hp h_vv g passU).hom ≫
        twistCarrierHom R hV hp h_vv g hones passU pass).comm)

end Letters

section Passages

variable {X Y X' Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype X'] [DecidableEq X']
  [Fintype Y'] [DecidableEq Y']

/-- **The opening of a natural map of two carriers through the tensor comparisons**, as a map of twisted
correspondences. -/
def twistTensorOpened {P : F.Carrier X} {Q : F.Carrier Y} {P' : F.Carrier X'} {Q' : F.Carrier Y'}
    {G : Matrix (X' × Y') (X × Y) ℂ} (hG : CodeFamily.Carrier.Hom (P.tensor Q) (P'.tensor Q') G)
    (pP : CPass R V P) (pQ : CPass R V Q) (pPQ : CPass R V (P.tensor Q)) (pP' : CPass R V P')
    (pQ' : CPass R V Q') (pP'Q' : CPass R V (P'.tensor Q')) :
    twistCarrier R hV hp h_vv g P pP ⊗ twistCarrier R hV hp h_vv g Q pQ ⟶
      twistCarrier R hV hp h_vv g P' pP' ⊗ twistCarrier R hV hp h_vv g Q' pQ' :=
  (twistCarrierTensorIso R hV hp h_vv g P Q pP pQ pPQ).hom ≫ twistCarrierHom R hV hp h_vv g hG pPQ pP'Q' ≫
    (twistCarrierTensorIso R hV hp h_vv g P' Q' pP' pQ' pP'Q').inv

variable {P : F.Carrier X} {Q : F.Carrier Y} {r' : Matrix (X × X) (X × X) ℂ} {s : Matrix (Y × X) (X × Y) ℂ}
  (hr : CodeFamily.Carrier.Hom (P.tensor P) (P.tensor P) r') (hs : CodeFamily.Carrier.Hom (P.tensor Q) (Q.tensor P) s)
  (π : SHostPasses R (V := V) P Q)

/-- **The opened S-host passage** `φ (I ⊗ F(s))(F(r) ⊗ I) φ⁻¹` as a map of twisted correspondences. -/
def twistShostPass : twistCarrier R hV hp h_vv g P π.pP ⊗ twistCarrier R hV hp h_vv g (P.tensor Q) π.pPQ ⟶
    twistCarrier R hV hp h_vv g (P.tensor Q) π.pPQ ⊗ twistCarrier R hV hp h_vv g P π.pP :=
  conjPass (twistCarrierTensorIso R hV hp h_vv g P Q π.pP π.pQ π.pPQ)
    (hostPass (twistTensorOpened R hV hp h_vv g hr π.pP π.pP π.pPP π.pP π.pP π.pPP)
      (twistTensorOpened R hV hp h_vv g hs π.pP π.pQ π.pPQ π.pQ π.pP π.pQP))

end Passages

end SymPlGH.Evaluation.Odd.Fine
