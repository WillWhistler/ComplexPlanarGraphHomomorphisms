module

public import SymPlGH.Paper.Section15CutsTestCrossCompareCore
public import SymPlGH.Paper.Section15CutsTestCrossCompareCut
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyRangeCmp
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyMeetCoords
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinRule
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutStrandLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastRead
public import SymPlGH.Evaluation.Odd.Fine.ExchangeReflection
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms

/-!
# The passage of a strand through the word of a code at a pair, on the range of the code (Lemma 15.17)

Lemma 15.17 (at independent slots the crossing is the restriction to the realization of the second object of the
passage of the first through the physical word; the copies over the position pairs), Lemma 15.16 (the passage of a
lift through a word, natural for the idempotent multiples of the actual maps of the words).

For a strand of the cell with word `A` and passages `g`, carried to the pair of the cell as a word `Z` (coordinates
`eZ`) with passages `p` that only depend on the realization words on the ranges, are natural for the maps of words
with an actual idempotent realization, and carry `g` through the words of the wire:

* `kread_of_core` (matrix algebra): a passage read on pairs of the form `(T c₂ ⊗ 1) C (1 ⊗ E)`, with `T c₂ = Π E'`
  and `E`, `E'` bijections of coordinates, read through coordinates and adjoined, agrees with the adjoint of `C` read
  through the bijections on every matrix fixed by the right rule of `Π`;
* `copyRangeIn_wire`, `copyCmp_wire_comp`: the word of a code at a pair lies in the range of the word of its
  realization list in the wire at the pair of the cell, and the comparisons compose to the identity;
* `StrandRuleNat`: the naturality of the passages for the maps of words with an actual idempotent realization;
  `strandRuleNat_of_laws`: from the laws of the strand (`StrandCopyLaws`);
* `strandK_wire`: **on every matrix fixed by the right rule of the transported identity of the word of a code at a
  pair `d`, the adjoint `K` of the read passage of `Z` through the word of the code at `d` is the adjoint of the
  transported passage of `A` through the word in the wire of the realization list of the code**, read through the
  cast of coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)

section Algebra

variable {K Ud Wb Zb WD BA : Type} [Fintype K] [DecidableEq K] [Fintype Ud] [DecidableEq Ud] [Fintype Wb]
  [DecidableEq Wb] [Fintype Zb] [DecidableEq Zb] [Fintype WD] [DecidableEq WD] [Fintype BA] [DecidableEq BA]

/-- **A passage read on pairs, compressed from a passage `C` by bijections of coordinates, adjoined**: for
`M = (Π E' ⊗ 1) C (1 ⊗ E)` with `E'`, `E` reading as identities through the coordinates and `Π` self-adjoint, the
adjoint of `M` read through the coordinates agrees with the adjoint of `C` read through the coordinates on every
matrix fixed by the right rule of `Π`. -/
theorem kread_of_core {N : Type} (Pm : Matrix (K × Ud) (K × Ud) ℂ) (E' : Matrix (K × Ud) (K × Wb) ℂ)
    (E : Matrix (K × Wb) (K × Ud) ℂ) (Cm : Matrix (K × (Wb × Zb)) (K × (Zb × Wb)) ℂ)
    (c : Matrix (Zb × K) (K × Zb) ℂ) (eD : WD ≃ Ud) (e0 : WD ≃ Wb) (eA : BA ≃ Zb) (hP : Pmᴴ = Pm)
    (hR' : (rtensorMat E' Zb).submatrix ((Equiv.refl K).prodCongr (eD.prodCongr eA))
      ((Equiv.refl K).prodCongr (e0.prodCongr eA)) = 1)
    (hL : (ltensorMat c E).submatrix ((Equiv.refl K).prodCongr (eA.prodCongr e0))
      ((Equiv.refl K).prodCongr (eA.prodCongr eD)) = 1)
    (X : Matrix (K × (WD × BA)) N ℂ)
    (hX : (rtensorMat Pm Zb).submatrix ((Equiv.refl K).prodCongr (eD.prodCongr eA))
      ((Equiv.refl K).prodCongr (eD.prodCongr eA)) * X = X) :
    ((rtensorMat (Pm * E') Zb * Cm * ltensorMat c E).submatrix ((Equiv.refl K).prodCongr (eD.prodCongr eA))
        ((Equiv.refl K).prodCongr (eA.prodCongr eD)))ᴴ * X =
      (Cm.submatrix ((Equiv.refl K).prodCongr (e0.prodCongr eA)) ((Equiv.refl K).prodCongr (eA.prodCongr e0)))ᴴ * X := by
  have m : (rtensorMat (Pm * E') Zb * Cm * ltensorMat c E).submatrix ((Equiv.refl K).prodCongr (eD.prodCongr eA))
      ((Equiv.refl K).prodCongr (eA.prodCongr eD)) =
      (rtensorMat Pm Zb).submatrix ((Equiv.refl K).prodCongr (eD.prodCongr eA))
        ((Equiv.refl K).prodCongr (eD.prodCongr eA)) *
      Cm.submatrix ((Equiv.refl K).prodCongr (e0.prodCongr eA)) ((Equiv.refl K).prodCongr (eA.prodCongr e0)) := by
    rw [rtensorMat_mul, ← Matrix.submatrix_mul_equiv _ _ _ ((Equiv.refl K).prodCongr (eA.prodCongr e0)), hL,
      Matrix.mul_one, ← Matrix.submatrix_mul_equiv _ _ _ ((Equiv.refl K).prodCongr (e0.prodCongr eA)),
      ← Matrix.submatrix_mul_equiv _ _ _ ((Equiv.refl K).prodCongr (eD.prodCongr eA)), hR', Matrix.mul_one]
  have hh : ((rtensorMat Pm Zb).submatrix ((Equiv.refl K).prodCongr (eD.prodCongr eA))
      ((Equiv.refl K).prodCongr (eD.prodCongr eA)))ᴴ = (rtensorMat Pm Zb).submatrix
        ((Equiv.refl K).prodCongr (eD.prodCongr eA)) ((Equiv.refl K).prodCongr (eD.prodCongr eA)) := by
    rw [Matrix.conjTranspose_submatrix, rtensorMat_conjTranspose, hP]
  rw [m, Matrix.conjTranspose_mul, Matrix.mul_assoc, hh, hX]

/-- The right rule of the matrix of a bijection beside the identity reads as the identity through compatible
coordinates. -/
theorem rtensor_ofEquiv_read (ε : Wb ≃ Ud) (eD : WD ≃ Ud) (e0 : WD ≃ Wb) (eA : BA ≃ Zb)
    (hε : ∀ w, ε (e0 w) = eD w) :
    (rtensorMat ((1 : Matrix K K ℂ) ⊗ₖ ofEquiv ε) Zb).submatrix ((Equiv.refl K).prodCongr (eD.prodCongr eA))
      ((Equiv.refl K).prodCongr (e0.prodCongr eA)) = 1 := by
  ext ⟨a, w, b⟩ ⟨a', w', b'⟩
  simp only [rtensorMat, Matrix.submatrix_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id_eq, OrderedCoordinateMatrix.ofEquiv_apply, hε,
    eD.injective.eq_iff, eA.injective.eq_iff, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The left rule of the matrix of a bijection beside the identity, through a unitary passage, reads as the identity
through compatible coordinates. -/
theorem ltensor_ofEquiv_read (c : Matrix (Zb × K) (K × Zb) ℂ) (hc : cᴴ * c = 1) (ε : Ud ≃ Wb) (eD : WD ≃ Ud)
    (e0 : WD ≃ Wb) (eA : BA ≃ Zb) (hε : ∀ w, ε (eD w) = e0 w) :
    (ltensorMat c ((1 : Matrix K K ℂ) ⊗ₖ ofEquiv ε)).submatrix ((Equiv.refl K).prodCongr (eA.prodCongr e0))
      ((Equiv.refl K).prodCongr (eA.prodCongr eD)) = 1 := by
  have hE : (1 : Matrix K K ℂ) ⊗ₖ ofEquiv ε = (1 : Matrix (K × Wb) (K × Wb) ℂ).submatrix
      ((Equiv.refl K).prodCongr (Equiv.refl Wb)) ((Equiv.refl K).prodCongr ε) := by
    ext ⟨a, w⟩ ⟨a', u⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.coe_refl, id_eq, OrderedCoordinateMatrix.ofEquiv_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  have h1 : ltensorMat c (1 : Matrix (K × Wb) (K × Wb) ℂ) = 1 := by
    have k := ltensorMat_kron (Y := Wb) c hc (β := (1 : Matrix K K ℂ)) (by simp)
    rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one] at k
    exact k
  rw [hE, ltensorMat_submatrix_words, h1, Matrix.submatrix_submatrix]
  ext ⟨a, z, w⟩ ⟨a', z', w'⟩
  simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl,
    id_eq, Matrix.one_apply, hε, Prod.mk.injEq, eA.injective.eq_iff, e0.injective.eq_iff]

/-- A comparison factoring as `E Π`, with a comparison back `Π E'`, `E' E = 1` and `Π Π = Π`, is the product of the
two after `E`. -/
theorem cmp_factor {K U W : Type} [Fintype K] [DecidableEq K] [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    (T1m : Matrix (K × W) (K × U) ℂ) (T2m : Matrix (K × U) (K × W) ℂ) (E : Matrix (K × W) (K × U) ℂ)
    (E' : Matrix (K × U) (K × W) ℂ) (Pm : Matrix (K × U) (K × U) ℂ) (h1 : T1m = E * Pm) (h2 : T2m = Pm * E')
    (hEE : E' * E = 1) (hPP : Pm * Pm = Pm) : T1m = T1m * T2m * E := by
  subst h1 h2
  rw [Matrix.mul_assoc (E * Pm), Matrix.mul_assoc Pm, hEE, Matrix.mul_one, Matrix.mul_assoc, hPP]

/-- The inverse of the bijection of a cast is the cast back. -/
theorem equiv_cast_symm_apply {α β : Type} (h : α = β) (x : β) : (Equiv.cast h).symm x = cast h.symm x := rfl

end Algebra

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.EDagY_cellCopy
  Notation.AlphY Notation.LObjY Notation.CBaseY Notation.BWY Notation.ExtCY_2 Notation.WuC Notation.jFY_FDagY_etc
  Notation.RngY Notation.HostY Notation.CRdY Notation.CRY

/-- The actual maps of words of all the shores contain the identifications of equal words. -/
theorem fAct_eqToHom {T T' : List Bool} (h : T = T') :
    eqToHom (congrArg (FExtY).wordObj h) ∈ (FActY).actual := by
  subst h
  exact (FActY).id_mem _

/-- **The naturality of the passages of a carried word for the maps with an actual idempotent realization.** -/
def StrandRuleNat (Z : Detectors.Alpha.AWords (FObjY)) (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) :
    Prop :=
  ∀ {U : Detectors.Alpha.AWords (FObjY)} (f : U ⟶ U), (FAlphY).realize f.hom ∈ (FActY).actual →
    (FAlphY).realize f.hom ≫ (FAlphY).realize f.hom = (FAlphY).realize f.hom → (Z ◁ f) ≫ p U = p U ≫ (f ▷ Z)

/-- The naturality of the passages for the maps with an actual idempotent realization, from the laws of the strand. -/
theorem strandRuleNat_of_laws {A : Detectors.Alpha.AWords (LObjY)} {g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A}
    {Z : Detectors.Alpha.AWords (FObjY)} {eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)}
    {ec : Z ⟶ Z} {p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z} (hL : StrandCopyLaws Y A g Z eZ ec p) :
    StrandRuleNat Y Z p := by
  obtain ⟨-, -, -, -, -, -, Pn, hPn, hnat⟩ := hL
  unfold StrandRuleNat
  intro U f ha hi
  apply hnat
  have k := hPn ha 1 (by rw [one_smul]; exact hi)
  rwa [one_smul] at k

set_option hygiene false in
local notation "UD" => copyWordAt Y d c.U

set_option hygiene false in
local notation "W0" => copyWordAt Y (cellPair₀ Y) (wireListWord Y (Y.sortList c))

variable (c : Y.CellSortCode) (d : PositionPair S.outer Y.O)

/-- The word of a code at a pair and the word of its realization list in the wire at the pair of the cell have the
same realization word. -/
theorem copyRword_code_wire : (FAlphY).rword (UD) = (FAlphY).rword (W0) :=
  (copy_rword_atPair Y d c.U).trans ((Y.rword_wireListWord (Y.sortList c)).symm.trans
    (copy_rword_atPair Y (cellPair₀ Y) (wireListWord Y (Y.sortList c))).symm)

/-- The word of the realization list of a code in the wire, at the pair of the cell, is realized by a unitary. -/
theorem copyWire_rproj : (EDagY).adjoint ((FAlphY).rincl (W0)) ≫ (FAlphY).rincl (W0) = 𝟙 _ :=
  (FAlphY).rproj_eq_id (Detectors.Alpha.liftAlphabet_ι_coiso_of_isLeft _ _ _ _ _) _
    (allLetters_cellWordAtPair Y (cellPair₀ Y) (wireListWord_wire Y (Y.sortList c)))

/-- **The word of a code at a pair lies in the range of the word of its realization list in the wire** at the pair of
the cell. -/
theorem copyRangeIn_wire : (FAlphY).RangeIn (UD) (W0) (Y.copyRword_code_wire c d) := by
  unfold Detectors.Alpha.Realized.RangeIn
  rw [Y.copyWire_rproj c, Category.comp_id]

/-- **The comparisons of the word of a code at a pair with the word in the wire compose to the identity.** -/
theorem copyCmp_wire_comp :
    rwordCmp Y (UD) (W0) (Y.copyRword_code_wire c d) ≫ rwordCmp Y (W0) (UD) (Y.copyRword_code_wire c d).symm =
      𝟙 (UD) := by
  apply InducedCategory.hom_ext
  change ((FAlphY).rincl (UD) ≫ eqToHom _ ≫ (EDagY).adjoint ((FAlphY).rincl (W0))) ≫
    ((FAlphY).rincl (W0) ≫ eqToHom _ ≫ (EDagY).adjoint ((FAlphY).rincl (UD))) = 𝟙 _
  simp only [Category.assoc]
  rw [reassoc_of% (Y.copyWire_rproj c), eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    (FAlphY).rincl_iso]

/-- The comparison of words with the same realization word, as a map of the readings. -/
theorem rwordCmp_hom (w w' : Detectors.Alpha.AWords (FObjY)) (h : (FAlphY).rword w = (FAlphY).rword w') :
    (rwordCmp Y w w' h).hom =
      (FAlphY).rincl w ≫ eqToHom (congrArg (FExtY).wordObj h) ≫ (EDagY).adjoint ((FAlphY).rincl w') :=
  rfl

/-- The comparison of words with the same realization word is actual. -/
theorem rwordCmp_actual (w w' : Detectors.Alpha.AWords (FObjY)) (h : (FAlphY).rword w = (FAlphY).rword w') :
    (rwordCmp Y w w' h).hom ∈ (FActY).actual := by
  rw [Y.rwordCmp_hom w w' h]
  exact (FActY).comp_mem ((FAlphY).rincl_actual _) ((FActY).comp_mem (fAct_eqToHom Y h)
    ((FActY).adjoint_mem ((FAlphY).rincl_actual _)))

set_option maxHeartbeats 1600000 in
/-- The realized comparison of the word in the wire through the word of a code at a pair is actual and idempotent. -/
theorem copyCmp_wire_realize :
    (FAlphY).realize (rwordCmp Y (W0) (UD) (Y.copyRword_code_wire c d).symm ≫
        rwordCmp Y (UD) (W0) (Y.copyRword_code_wire c d)).hom ∈ (FActY).actual ∧
      (FAlphY).realize (rwordCmp Y (W0) (UD) (Y.copyRword_code_wire c d).symm ≫
          rwordCmp Y (UD) (W0) (Y.copyRword_code_wire c d)).hom ≫
        (FAlphY).realize (rwordCmp Y (W0) (UD) (Y.copyRword_code_wire c d).symm ≫
          rwordCmp Y (UD) (W0) (Y.copyRword_code_wire c d)).hom =
      (FAlphY).realize (rwordCmp Y (W0) (UD) (Y.copyRword_code_wire c d).symm ≫
          rwordCmp Y (UD) (W0) (Y.copyRword_code_wire c d)).hom := by
  constructor
  · have hc := (FActY).comp_mem (Y.rwordCmp_actual (W0) (UD) (Y.copyRword_code_wire c d).symm)
      (Y.rwordCmp_actual (UD) (W0) (Y.copyRword_code_wire c d))
    exact (FActY).comp_mem ((FActY).adjoint_mem ((FAlphY).rincl_actual _))
      ((FActY).comp_mem hc ((FAlphY).rincl_actual _))
  · have hf : (rwordCmp Y (W0) (UD) (Y.copyRword_code_wire c d).symm ≫
        rwordCmp Y (UD) (W0) (Y.copyRword_code_wire c d)) ≫
        (rwordCmp Y (W0) (UD) (Y.copyRword_code_wire c d).symm ≫ rwordCmp Y (UD) (W0) (Y.copyRword_code_wire c d)) =
        rwordCmp Y (W0) (UD) (Y.copyRword_code_wire c d).symm ≫ rwordCmp Y (UD) (W0) (Y.copyRword_code_wire c d) := by
      simp only [Category.assoc]
      rw [reassoc_of% (Y.copyCmp_wire_comp c d)]
    rw [← Detectors.Alpha.Realized.realize_comp]
    exact congrArg (fun k => (FAlphY).realize (InducedCategory.Hom.hom k)) hf

set_option hygiene false in
local notation "WLc" => wireListWord Y (Y.sortList c)

set_option hygiene false in
local notation "E1" => copyTransportE Y (eqToHom (congrArg (FExtY).wordObj (Y.copyRword_code_wire c d)))

set_option hygiene false in
local notation "E2" => copyTransportE Y (eqToHom (congrArg (FExtY).wordObj (Y.copyRword_code_wire c d).symm))

set_option hygiene false in
local notation "PI" => copyTransport Y (𝟙 (UD))

set_option hygiene false in
local notation "TAUc" => Equiv.cast (congrArg (fun T => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj T)))
  (Eq.trans (rfl : (AlphY).rword (c).U = Y.sortList c) (Y.rword_wireListWord (Y.sortList c)).symm))

set_option maxHeartbeats 3200000 in
/-- **On every matrix fixed by the right rule of the transported identity of the word of a code at a pair `d`, the
adjoint `K` of the read passage of the carried word through the word of the code at `d` is the adjoint of the
transported passage of the strand through the word in the wire of the realization list of the code**, read through
the cast of the coordinates of the code (Lemma 15.17). -/
theorem strandK_wire {A : Detectors.Alpha.AWords (LObjY)} (g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A)
    (Z : Detectors.Alpha.AWords (FObjY)) (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z)
    (hR : ∀ (w w' : Detectors.Alpha.AWords (FObjY)) (h : (FAlphY).rword w = (FAlphY).rword w'),
      (FAlphY).RangeIn w w' h → p w = (Z ◁ rwordCmp Y w w' h) ≫ p w' ≫ (rwordCmp Y w' w h.symm ▷ Z))
    (hN : StrandRuleNat Y Z p)
    (hcar : strandGV Y A (WLc) (g (WLc)) =
      (((FCTY) (p (cellWordAtPair Y.M Y.O (cellPair₀ Y) (WLc)))).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y _ Z).symm)
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y Z _).symm)).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y (cellPair₀ Y) (WLc)).symm.prodCongr eZ.symm))
        ((Equiv.refl (Fin Y.O.k)).prodCongr (eZ.symm.prodCongr (copyBaseEquiv Y (cellPair₀ Y) (WLc)).symm)))
    {N : Type} (X : Matrix (Fin Y.O.k × (WuC c × Fine.wordTy (YB) ((CBaseY) A))) N ℂ)
    (hX : (Fine.rtensor (copyBase Y Z) (copyTransport Y (𝟙 (UD)))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d c.U).symm.prodCongr eZ.symm))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d c.U).symm.prodCongr eZ.symm)) * X = X) :
    Y.strandHostK c Z eZ p d * X =
      (strandGV Y A (WLc) (g (WLc)))ᴴ.submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.refl (Fine.wordTy (YB) ((CBaseY) A))).prodCongr (TAUc)))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((TAUc).prodCongr (Equiv.refl (Fine.wordTy (YB) ((CBaseY) A))))) * X := by
  have hl := Y.copyRangeIn_wire c d
  have hs := hR (UD) (W0) (Y.copyRword_code_wire c d) hl
  have h12 := Y.copyCmp_wire_comp c d
  have hra := Y.copyCmp_wire_realize c d
  have hnat := hN _ hra.1 hra.2
  have T1 := copyTransport_rwordCmp_rangeIn Y (UD) (W0) (Y.copyRword_code_wire c d) hl
  have T2 := copyTransport_rwordCmp_symm_rangeIn Y (UD) (W0) (Y.copyRword_code_wire c d) hl
  have hEE : copyTransportE Y (eqToHom (congrArg (FExtY).wordObj (Y.copyRword_code_wire c d).symm)) *
      copyTransportE Y (eqToHom (congrArg (FExtY).wordObj (Y.copyRword_code_wire c d))) = 1 := by
    rw [← copyTransportE_comp Y (eqToHom (congrArg (FExtY).wordObj (Y.copyRword_code_wire c d)))
      (eqToHom (congrArg (FExtY).wordObj (Y.copyRword_code_wire c d).symm)), eqToHom_trans, eqToHom_refl]
    exact copyTransportE_id_of_coiso Y (copy_wordObj_coiso Y ((FAlphY).rword (UD)))
  have hPP : copyTransport Y (𝟙 (UD)) * copyTransport Y (𝟙 (UD)) = copyTransport Y (𝟙 (UD)) := by
    rw [← copyTransport_comp Y (𝟙 (UD)) (𝟙 (UD)), Category.comp_id]
  have hE : copyTransport Y (rwordCmp Y (UD) (W0) (Y.copyRword_code_wire c d)) =
      copyTransport Y (rwordCmp Y (W0) (UD) (Y.copyRword_code_wire c d).symm ≫
        rwordCmp Y (UD) (W0) (Y.copyRword_code_wire c d)) *
        copyTransportE Y (eqToHom (congrArg (FExtY).wordObj (Y.copyRword_code_wire c d))) :=
    (cmp_factor _ _ _ _ _ T1 T2 hEE hPP).trans (congrArg (· * E1) (copyTransport_comp Y
      (rwordCmp Y (W0) (UD) (Y.copyRword_code_wire c d).symm) (rwordCmp Y (UD) (W0) (Y.copyRword_code_wire c d))).symm)
  have core := pairsRead_rangeCore (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
    (fun W => S.outer.compPass (Fine.wordCar (PcY) (copyBase Y W)) Y.O.sort Y.O.res.ι) (copyTransport_comp Y)
    (copyTransport_tensorHom_mats Y) (copyTransport_tensorHom_mats' Y) Z (UD) (W0) p
    (rwordCmp Y (UD) (W0) (Y.copyRword_code_wire c d)) (rwordCmp Y (W0) (UD) (Y.copyRword_code_wire c d).symm)
    (copyTransportE Y (eqToHom (congrArg (FExtY).wordObj (Y.copyRword_code_wire c d))))
    (Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) (copyBase Y Z))).2
    (Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) (copyBase Y (W0)))).2 hs h12 hnat hE
  rw [T2] at core
  have eE := copyTransportE_eqToHom Y (Y.copyRword_code_wire c d)
    (congrArg (FExtY).wordObj (Y.copyRword_code_wire c d))
  have eE' := copyTransportE_eqToHom_symm Y (Y.copyRword_code_wire c d)
    (congrArg (FExtY).wordObj (Y.copyRword_code_wire c d).symm)
  have hR' := rtensor_ofEquiv_read (K := Fin Y.O.k) (Zb := Fine.wordTy (YB) (copyBase Y Z))
    (Equiv.cast (congrArg (fun T => Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj T)))
      (Y.copyRword_code_wire c d))).symm (copyBaseEquiv Y d c.U).symm
    ((TAUc).trans (copyBaseEquiv Y (cellPair₀ Y) (WLc)).symm) eZ.symm (fun w => by
      simp only [copyBaseEquiv, Equiv.trans_apply, equiv_cast_symm_apply, Equiv.cast_apply, cast_cast])
  have hL := ltensor_ofEquiv_read (K := Fin Y.O.k) (Zb := Fine.wordTy (YB) (copyBase Y Z))
    (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y Z)) Y.O.sort Y.O.res.ι)
    (Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) (copyBase Y Z))).1
    (Equiv.cast (congrArg (fun T => Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj T))) (Y.copyRword_code_wire c d)))
    (copyBaseEquiv Y d c.U).symm ((TAUc).trans (copyBaseEquiv Y (cellPair₀ Y) (WLc)).symm) eZ.symm (fun w => by
      simp only [copyBaseEquiv, Equiv.trans_apply, equiv_cast_symm_apply, Equiv.cast_apply, cast_cast])
  have q1 := congrArg (fun M => (rtensorMat M (Fine.wordTy (YB) (copyBase Y Z))).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d c.U).symm.prodCongr eZ.symm))
    ((Equiv.refl (Fin Y.O.k)).prodCongr (((TAUc).trans (copyBaseEquiv Y (cellPair₀ Y) (WLc)).symm).prodCongr eZ.symm))) eE'
  have hR2 : (rtensorMat (E2) (Fine.wordTy (YB) (copyBase Y Z))).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d c.U).symm.prodCongr eZ.symm))
      ((Equiv.refl (Fin Y.O.k)).prodCongr (((TAUc).trans (copyBaseEquiv Y (cellPair₀ Y) (WLc)).symm).prodCongr eZ.symm)) = 1 := by
    kernel_exact ktrans% q1 hR'
  have q2 := congrArg (fun M => (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y Z)) Y.O.sort Y.O.res.ι)
    M).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (eZ.symm.prodCongr ((TAUc).trans (copyBaseEquiv Y (cellPair₀ Y) (WLc)).symm))) ((Equiv.refl (Fin Y.O.k)).prodCongr (eZ.symm.prodCongr (copyBaseEquiv Y d c.U).symm))) eE
  have hL2 : (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y Z)) Y.O.sort Y.O.res.ι) (E1)).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr (eZ.symm.prodCongr ((TAUc).trans (copyBaseEquiv Y (cellPair₀ Y) (WLc)).symm))) ((Equiv.refl (Fin Y.O.k)).prodCongr (eZ.symm.prodCongr (copyBaseEquiv Y d c.U).symm)) = 1 := by
    kernel_exact ktrans% q2 hL
  have key := kread_of_core (copyTransport Y (𝟙 (UD)))
    (copyTransportE Y (eqToHom (congrArg (FExtY).wordObj (Y.copyRword_code_wire c d).symm)))
    (copyTransportE Y (eqToHom (congrArg (FExtY).wordObj (Y.copyRword_code_wire c d))))
    (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y) (p (W0)))
    (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y Z)) Y.O.sort Y.O.res.ι)
    (copyBaseEquiv Y d c.U).symm ((TAUc).trans (copyBaseEquiv Y (cellPair₀ Y) (WLc)).symm) eZ.symm
    (copyTransport_id_adjoint Y (UD)) hR2 hL2 X (by kernel_exact hX)
  have e2 := congrArg (fun M => (M.submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d c.U).symm.prodCongr eZ.symm))
    ((Equiv.refl (Fin Y.O.k)).prodCongr (eZ.symm.prodCongr (copyBaseEquiv Y d c.U).symm)))ᴴ * X) core
  have e4 := congrArg (fun G => Gᴴ.submatrix
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.refl (Fine.wordTy (YB) ((CBaseY) A))).prodCongr (TAUc)))
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((TAUc).prodCongr (Equiv.refl (Fine.wordTy (YB) ((CBaseY) A))))) * X) hcar
  kernel_exact ktrans% (ktrans% e2 key) e4.symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
