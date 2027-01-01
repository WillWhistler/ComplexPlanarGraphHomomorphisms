module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableLifts
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCable
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostOpenedLaws
public import SymPlGH.Evaluation.Odd.Record.StrandCableNatural
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realization of a cable of two strands as the record cable of the strands (Lemmas 15.16 and 15.17)

Lemma 15.17 (the passage of a word through a word is the cable of the passages through its
letters), Lemma 15.16 (the passage of the host is the cable of the strands), Lemma 15.16.

The realization at the record of the cable `α (A ◁ p) α⁻¹ (q ▷ B) α` of two strands `A`, `B` through a word, the
strand `B` passing first, is the record cable of the two strands (`RecordDatum.strandCable`) of the realized
identities of `A` and `B` and the realized passages of the strands through the word, in the coordinates of the
juxtaposed record words (`RNatCell.realNatAt_cablePass`), and along the identification of the record word of `A ⊗ B`
with the juxtaposition in the coordinates of the host and the word (`RNatCell.realNatAt_cablePass_jSrc`). The record
cables of the two vacuum lifts of the cell are the realized passages of their strands (`RNatCell.liftCable`);
realizations are left-linear and commute with the left multiplications, and they are right-linear when natural for
the passages of the extra words (`RNatCell.olin_realNatAt_jSrc`, `RNatCell.olin_liftCable`,
`RNatCell.olin_realNat_id`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

without_info_trees
variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- Coordinates of a juxtaposition along an identification of the first word. -/
theorem appendIdx_cast_left' {u u' x : List (Fin R.letters)} {Yu T : Type} (hu : u = u')
    (eu : WordIdx R.letterDim u' ≃ Yu) (et : WordIdx R.letterDim x ≃ T) :
    appendIdx ((Equiv.cast (congrArg (WordIdx R.letterDim) hu)).trans eu) et =
      (Equiv.cast (congrArg (WordIdx R.letterDim) (congrArg (· ++ x) hu))).trans (appendIdx eu et) := by
  subst hu
  exact Equiv.ext fun _ => rfl

/-- Coordinates of a juxtaposition along an identification of the second word. -/
theorem appendIdx_cast_right' {u x x' : List (Fin R.letters)} {Yu T : Type} (hx : x = x')
    (eu : WordIdx R.letterDim u ≃ Yu) (et : WordIdx R.letterDim x' ≃ T) :
    appendIdx eu ((Equiv.cast (congrArg (WordIdx R.letterDim) hx)).trans et) =
      (Equiv.cast (congrArg (WordIdx R.letterDim) (congrArg (u ++ ·) hx))).trans (appendIdx eu et) := by
  subst hx
  exact Equiv.ext fun _ => rfl

/-- **Naturality of a cable is carried along an identification of the host word.** -/
theorem cableNat_ocast_host {laws : R.Laws} {h h₁ u : List (Fin R.letters)} (hh : h = h₁)
    {F : R.OMap (h ++ u) (u ++ h)} {J : R.OMap u u} (hF : CableNat laws F J) :
    CableNat laws (ocast R (congrArg (· ++ u) hh) (congrArg (u ++ ·) hh) F) J := by
  subst hh
  exact hF

end RecordDatum

namespace RNatCell

open SymPlGH.Even.Record


without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.cw

without_info_trees
open scoped Notation.LiftsY_2

without_info_trees
open scoped Notation.URealY_2

without_info_trees
open scoped Notation.FixY_2

without_info_trees
open scoped Notation.HutY_2

without_info_trees
open scoped Notation.StrandY_2

without_info_trees
open scoped Notation.VacY

without_info_trees
open scoped Notation.BraidedY

without_info_trees
open scoped Notation.cwe

without_info_trees
open scoped Notation.cwd

without_info_trees
open scoped Notation.rwY

without_info_trees
open scoped Notation.RA

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)


/-- An equivalence identity: if `f` followed by `g` is `c` followed by `k`, then `k` followed by the inverse of `g` is
the inverse of `c` followed by `f`. -/
theorem _root_.Equiv.trans_symm_eq_of_trans_eq {α β γ δ : Type*} {f : α ≃ γ} {g : γ ≃ δ} {c : α ≃ β} {k : β ≃ δ}
    (h : f.trans g = c.trans k) : k.trans g.symm = c.symm.trans f := by
  refine Equiv.ext fun z => ?_
  have hz := congrArg (fun φ : α ≃ δ => φ (c.symm z)) h
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at hz
  simp only [Equiv.trans_apply, ← hz, Equiv.symm_apply_apply]

/-- **The passages of the strands of the vacuum lifts of the cell through words are actual.** -/
theorem cellStrand_pass_actual (x : Bool) (T : Detectors.Alpha.AWords (LObjY)) :
    ((StrandY x).pass T).hom ∈ (EActY).actual :=
  Detectors.Alpha.liftVacPassages_actual (D := ExtCY) (S := (ExtCY).side) (side := id)
    (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
    (FixY) (HutY) Y.vacLaw (VacY) x T

/-- A realization at the record is left-linear. -/
theorem leftLinear_realNatAt {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    {x y : List (Fin (Rn).letters)} (ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) U))
    (ey : WordIdx (Rn).letterDim y ≃ Fine.wordTy (YB) ((CBaseY) W)) : (Rn).LeftLinear (RA g hg ex ey) :=
  (Rn).leftLinear_leftExtend (RLaws) _

/-- A realization at the record commutes with the left multiplications. -/
theorem leftComm_realNatAt {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    {x y : List (Fin (Rn).letters)} (ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) U))
    (ey : WordIdx (Rn).letterDim y ≃ Fine.wordTy (YB) ((CBaseY) W)) : (Rn).LeftComm (RLaws) (RA g hg ex ey) :=
  RecordDatum.leftComm_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) ex ey hK
    (oldUnitCol_overL Y N R' X hO) (realNat_overL Y N R' X hO hg)

/-- **A realization natural for the passages of the extra words is right-linear in the coordinates of juxtaposed
words.** -/
theorem olin_realNatAt_jSrc {A T : Detectors.Alpha.AWords (LObjY)} {g : A ⊗ T ⟶ T ⊗ A}
    (hg : g.hom ∈ (EActY).actual) (hN : CellNatural Y N R' X E g) :
    (Rn).OLin (RLaws) (RA g hg (jSrc Y N R' X E A T) (jSrc Y N R' X E T A)) := by
  have hx : cwd (A ⊗ T) = cwd A ++ cwd T := List.map_append
  have hy : cwd (T ⊗ A) = cwd T ++ cwd A := List.map_append
  have e := ocast_realNatAt Y N R' X E hK hO g hg hx hy (cwe (A ⊗ T)) (cwe (T ⊗ A))
  have h : (Rn).OLin (RLaws) (RecordDatum.ocast (Rn) hx hy (RA g hg (cwe (A ⊗ T)) (cwe (T ⊗ A)))) :=
    RecordDatum.olin_ocast hx hy (obimod_realNat Y N R' X E hK hO hg hN).2.2
  rw [e] at h
  have e1 : jSrc Y N R' X E A T = (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hx.symm)).trans (cwe (A ⊗ T)) :=
    appendIdx_cellWordEquiv Y N R' X E A T
  have e2 : jSrc Y N R' X E T A = (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hy.symm)).trans (cwe (T ⊗ A)) :=
    appendIdx_cellWordEquiv Y N R' X E T A
  rw [e1, e2]
  exact h

/-- **The record cable of a vacuum lift of the cell through a word of the wire**: the realization of the passage of
its strand through the word, in the coordinates of the juxtaposed record words. -/
def liftCable (x : Bool) (l : List Bool) :
    (Rn).OMap (cwd (StrandY x).obj ++ cwd (wireListWord Y l)) (cwd (wireListWord Y l) ++ cwd (StrandY x).obj) :=
  RA ((StrandY x).pass (wireListWord Y l)) (cellStrand_pass_actual Y x _)
    (jSrc Y N R' X E (StrandY x).obj (wireListWord Y l)) (jSrc Y N R' X E (wireListWord Y l) (StrandY x).obj)

/-- **The record cable of a lift is right-linear when the passage of its strand is natural for the passages of the
extra words.** -/
theorem olin_liftCable (x : Bool) (l : List Bool)
    (hN : CellNatural Y N R' X E ((StrandY x).pass (wireListWord Y l))) :
    (Rn).OLin (RLaws) (liftCable Y N R' X E hK hO x l) :=
  olin_realNatAt_jSrc Y N R' X E hK hO _ hN

/-- **The realized identity of a word is right-linear when it is natural for the passages of the extra words.** -/
theorem olin_realNat_id (A : Detectors.Alpha.AWords (LObjY)) (hN : CellNatural Y N R' X E (𝟙 A)) :
    (Rn).OLin (RLaws) (realNat Y N R' X E hK hO (𝟙 A) ((EActY).id_mem _)) :=
  (obimod_realNat Y N R' X E hK hO _ hN).2.2

set_option maxHeartbeats 380000 in
/-- **The realization of a cable of two strands through a word is the record cable of the two strands**
(Lemmas 15.16 and 15.17): the strand `B` passes first beside the realized identity of `A`, then the strand `A`
beside the realized identity of `B`, in the coordinates of the juxtaposed record words. -/
theorem realNatAt_cablePass {A B T : Detectors.Alpha.AWords (LObjY)} {p : B ⊗ T ⟶ T ⊗ B} {q : A ⊗ T ⟶ T ⊗ A}
    (hp : p.hom ∈ (EActY).actual) (hq : q.hom ∈ (EActY).actual)
    (hc : ((α_ A B T).hom ≫ (A ◁ p) ≫ (α_ A T B).inv ≫ (q ▷ B) ≫ (α_ T A B).hom).hom ∈ (EActY).actual) :
    RA ((α_ A B T).hom ≫ (A ◁ p) ≫ (α_ A T B).inv ≫ (q ▷ B) ≫ (α_ T A B).hom) hc
        ((RecordDatum.appendIdx (jSrc Y N R' X E A B) (cwe T)).trans ((WAY) (rwY A ++ rwY B) (rwY T)).symm)
        ((RecordDatum.appendIdx (cwe T) (jSrc Y N R' X E A B)).trans ((WAY) (rwY T) (rwY A ++ rwY B)).symm) =
      RecordDatum.strandCable (RLaws) (realNat Y N R' X E hK hO (𝟙 A) ((EActY).id_mem _))
        (RA q hq (jSrc Y N R' X E A T) (jSrc Y N R' X E T A))
        (realNat Y N R' X E hK hO (𝟙 B) ((EActY).id_mem _))
        (RA p hp (jSrc Y N R' X E B T) (jSrc Y N R' X E T B)) := by
  have h1A : InducedCategory.Hom.hom (𝟙 A) ∈ (EActY).actual := (EActY).id_mem _
  have h1B : InducedCategory.Hom.hom (𝟙 B) ∈ (EActY).actual := (EActY).id_mem _
  have hAp : (A ◁ p).hom ∈ (EActY).actual := (EActY).whiskerLeft_mem _ hp
  have hqB : (q ▷ B).hom ∈ (EActY).actual := (EActY).whiskerRight_mem _ hq
  have hiq : ((α_ A T B).inv ≫ (q ▷ B)).hom ∈ (EActY).actual :=
    (EActY).comp_mem (ChainData.associator_inv_actual (act := EActY) _ _ _) hqB
  have hg₂ : ((A ◁ p) ≫ (α_ A T B).inv ≫ (q ▷ B)).hom ∈ (EActY).actual := (EActY).comp_mem hAp hiq
  have hg₁ : (((A ◁ p) ≫ (α_ A T B).inv ≫ (q ▷ B)) ≫ (α_ T A B).hom).hom ∈ (EActY).actual :=
    (EActY).comp_mem hg₂ ((EActY).associator_mem _ _ _)
  have hg₁' : ((((A ◁ p) ≫ (α_ A T B).inv ≫ (q ▷ B)) ≫ (α_ T A B).hom) ≫ (α_ T A B).inv).hom ∈
      (EActY).actual := (EActY).comp_mem hg₁ (ChainData.associator_inv_actual (act := EActY) _ _ _)
  have hs₁ : ((α_ A B T).inv ≫ (α_ A B T).hom ≫ (A ◁ p) ≫ (α_ A T B).inv ≫ (q ▷ B) ≫ (α_ T A B).hom).hom ∈
      (EActY).actual := (EActY).comp_mem (ChainData.associator_inv_actual (act := EActY) _ _ _) hc
  -- the strand `B` beside the identity of `A`
  have e6 : RA (A ◁ p) hAp
      ((RecordDatum.appendIdx (cwe A) (jSrc Y N R' X E B T)).trans ((WAY) (rwY A) (rwY B ++ rwY T)).symm)
      ((RecordDatum.appendIdx (cwe A) (jSrc Y N R' X E T B)).trans ((WAY) (rwY A) (rwY T ++ rwY B)).symm) =
      RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO (𝟙 A) h1A)
        (RA p hp (jSrc Y N R' X E B T) (jSrc Y N R' X E T B)) :=
    (realNatAt_congr Y N R' X E hK hO (MonoidalCategory.id_tensorHom _ _).symm _
      (actual_tensorHom_cell Y h1A hp) _ _).trans
      (otensor_realNatAt_cast Y N R' X E hK hO h1A hp rfl rfl List.map_append.symm List.map_append.symm
        (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl) (appendIdx_cellWordEquiv Y N R' X E B T)
        (appendIdx_cellWordEquiv Y N R' X E T B)).symm
  -- the strand `A` beside the identity of `B`
  have e3 : RA (q ▷ B) hqB
      ((RecordDatum.appendIdx (jSrc Y N R' X E A T) (cwe B)).trans ((WAY) (rwY A ++ rwY T) (rwY B)).symm)
      ((RecordDatum.appendIdx (jSrc Y N R' X E T A) (cwe B)).trans ((WAY) (rwY T ++ rwY A) (rwY B)).symm) =
      RecordDatum.otensor (RLaws) (RA q hq (jSrc Y N R' X E A T) (jSrc Y N R' X E T A))
        (realNat Y N R' X E hK hO (𝟙 B) h1B) :=
    (realNatAt_congr Y N R' X E hK hO (MonoidalCategory.tensorHom_id _ _).symm _
      (actual_tensorHom_cell Y hq h1B) _ _).trans
      (otensor_realNatAt_cast Y N R' X E hK hO hq h1B List.map_append.symm List.map_append.symm rfl rfl
        (appendIdx_cellWordEquiv Y N R' X E A T) (appendIdx_cellWordEquiv Y N R' X E T A)
        (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)).symm
  -- the inverse associator between the two strands
  have r4 := realNatAt_associator_inv Y N R' X E hK hO hqB hiq
    ((RecordDatum.appendIdx (jSrc Y N R' X E T A) (cwe B)).trans ((WAY) (rwY T ++ rwY A) (rwY B)).symm)
  have q2 := ocomp_realNatAt Y N R' X E hK hO hAp hiq
    ((RecordDatum.appendIdx (cwe A) (jSrc Y N R' X E B T)).trans ((WAY) (rwY A) (rwY B ++ rwY T)).symm)
    ((RecordDatum.appendIdx (cwe A) (jSrc Y N R' X E T B)).trans ((WAY) (rwY A) (rwY T ++ rwY B)).symm)
    ((RecordDatum.appendIdx (jSrc Y N R' X E T A) (cwe B)).trans ((WAY) (rwY T ++ rwY A) (rwY B)).symm)
  -- the associator at the output
  have t1 := realNatAt_comp_associator_inv Y N R' X E hK hO hg₁ hg₁' ((RecordDatum.appendIdx (cwe A)
      (jSrc Y N R' X E B T)).trans ((WAY) (rwY A) (rwY B ++ rwY T)).symm)
    ((RecordDatum.appendIdx (jSrc Y N R' X E T A) (cwe B)).trans ((WAY) (rwY T ++ rwY A) (rwY B)).symm)
  have t1a := (realNatAt_congr Y N R' X E hK hO
    (by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] :
      (A ◁ p) ≫ (α_ A T B).inv ≫ (q ▷ B) =
        (((A ◁ p) ≫ (α_ A T B).inv ≫ (q ▷ B)) ≫ (α_ T A B).hom) ≫ (α_ T A B).inv) hg₂ hg₁' _ _).trans t1
  have key := appendEquiv_assoc_coords (dim := (Rn).letterDim) (cwe T) (cwe A) (cwe B) ((WAY) (rwY T) (rwY A))
    ((WAY) (rwY A) (rwY B)) ((WAY) (rwY T) (rwY A ++ rwY B)) ((WAY) (rwY T ++ rwY A) (rwY B))
  have hco : ((RecordDatum.appendIdx (jSrc Y N R' X E T A) (cwe B)).trans ((WAY) (rwY T ++ rwY A) (rwY B)).symm).trans
      (((WAY) (rwY T) (rwY A ++ rwY B)).trans (((Equiv.refl _).prodCongr ((WAY) (rwY A) (rwY B))).trans
        ((Equiv.prodAssoc _ _ _).symm.trans ((((WAY) (rwY T) (rwY A)).symm.prodCongr (Equiv.refl _)).trans
          ((WAY) (rwY T ++ rwY A) (rwY B)).symm)))).symm =
      (Equiv.cast (congrArg (WordIdx (Rn).letterDim) (List.append_assoc (cwd T) (cwd A) (cwd B)))).trans
        ((RecordDatum.appendIdx (cwe T) (jSrc Y N R' X E A B)).trans ((WAY) (rwY T) (rwY A ++ rwY B)).symm) :=
    Equiv.trans_symm_eq_of_trans_eq key
  have t2 : RecordDatum.ocast (Rn) rfl (List.append_assoc (cwd T) (cwd A) (cwd B)).symm
      (RA (((A ◁ p) ≫ (α_ A T B).inv ≫ (q ▷ B)) ≫ (α_ T A B).hom) hg₁ ((RecordDatum.appendIdx (cwe A)
          (jSrc Y N R' X E B T)).trans ((WAY) (rwY A) (rwY B ++ rwY T)).symm) ((RecordDatum.appendIdx (cwe T)
              (jSrc Y N R' X E A B)).trans ((WAY) (rwY T) (rwY A ++ rwY B)).symm)) =
      RA (((A ◁ p) ≫ (α_ A T B).inv ≫ (q ▷ B)) ≫ (α_ T A B).hom) hg₁ ((RecordDatum.appendIdx (cwe A)
          (jSrc Y N R' X E B T)).trans ((WAY) (rwY A) (rwY B ++ rwY T)).symm)
        ((Equiv.cast (congrArg (WordIdx (Rn).letterDim) (List.append_assoc (cwd T) (cwd A) (cwd B)))).trans
          ((RecordDatum.appendIdx (cwe T) (jSrc Y N R' X E A B)).trans ((WAY) (rwY T) (rwY A ++ rwY B)).symm)) :=
    ocast_realNatAt Y N R' X E hK hO _ hg₁ rfl (List.append_assoc (cwd T) (cwd A) (cwd B)).symm _ _
  have chain := (t1a.trans (congrArg (RA (((A ◁ p) ≫ (α_ A T B).inv ≫ (q ▷ B)) ≫ (α_ T A B).hom) hg₁
    ((RecordDatum.appendIdx (cwe A) (jSrc Y N R' X E B T)).trans ((WAY) (rwY A)
        (rwY B ++ rwY T)).symm)) hco)).trans t2.symm
  have hg1eq : RA (((A ◁ p) ≫ (α_ A T B).inv ≫ (q ▷ B)) ≫ (α_ T A B).hom) hg₁ ((RecordDatum.appendIdx (cwe A)
      (jSrc Y N R' X E B T)).trans ((WAY) (rwY A) (rwY B ++ rwY T)).symm) ((RecordDatum.appendIdx (cwe T)
          (jSrc Y N R' X E A B)).trans ((WAY) (rwY T) (rwY A ++ rwY B)).symm) =
      RecordDatum.ocast (Rn) rfl (List.append_assoc (cwd T) (cwd A) (cwd B))
        (RA ((A ◁ p) ≫ (α_ A T B).inv ≫ (q ▷ B)) hg₂ ((RecordDatum.appendIdx (cwe A) (jSrc Y N R' X E B T)).trans
            ((WAY) (rwY A) (rwY B ++ rwY T)).symm) ((RecordDatum.appendIdx (jSrc Y N R' X E T A) (cwe B)).trans ((WAY)
                (rwY T ++ rwY A) (rwY B)).symm)) := by
    have h := congrArg (RecordDatum.ocast (Rn) rfl (List.append_assoc (cwd T) (cwd A) (cwd B))) chain
    have hs : ∀ {u v : List (Fin (Rn).letters)} (hu : u = u) (hv : v = v) (f : (Rn).OMap u v),
        RecordDatum.ocast (Rn) hu hv f = f := fun _ _ _ => rfl
    exact (h.trans ((RecordDatum.ocast_ocast _ _ _ _ _).trans (hs _ _ _))).symm
  -- the associator at the input
  have s1 := realNatAt_associator_inv Y N R' X E hK hO hc hs₁ ((RecordDatum.appendIdx (cwe T)
      (jSrc Y N R' X E A B)).trans ((WAY) (rwY T) (rwY A ++ rwY B)).symm)
  have s1a := (realNatAt_congr Y N R' X E hK hO
    (by simp only [Category.assoc, Iso.inv_hom_id_assoc] :
      ((A ◁ p) ≫ (α_ A T B).inv ≫ (q ▷ B)) ≫ (α_ T A B).hom =
        (α_ A B T).inv ≫ (α_ A B T).hom ≫ (A ◁ p) ≫ (α_ A T B).inv ≫ (q ▷ B) ≫ (α_ T A B).hom) hg₁ hs₁ _ _).trans s1
  have hc1 : RA ((α_ A B T).hom ≫ (A ◁ p) ≫ (α_ A T B).inv ≫ (q ▷ B) ≫ (α_ T A B).hom) hc
      ((RecordDatum.appendIdx (jSrc Y N R' X E A B) (cwe T)).trans ((WAY) (rwY A ++ rwY B) (rwY T)).symm)
          ((RecordDatum.appendIdx (cwe T) (jSrc Y N R' X E A B)).trans ((WAY) (rwY T) (rwY A ++ rwY B)).symm) =
      RecordDatum.ocast (Rn) (List.append_assoc (cwd A) (cwd B) (cwd T)).symm rfl
        (RA (((A ◁ p) ≫ (α_ A T B).inv ≫ (q ▷ B)) ≫ (α_ T A B).hom) hg₁ ((RecordDatum.appendIdx (cwe A)
            (jSrc Y N R' X E B T)).trans ((WAY) (rwY A) (rwY B ++ rwY T)).symm) ((RecordDatum.appendIdx (cwe T)
                (jSrc Y N R' X E A B)).trans ((WAY) (rwY T) (rwY A ++ rwY B)).symm)) := by
    have h := congrArg (RecordDatum.ocast (Rn) (List.append_assoc (cwd A) (cwd B) (cwd T)).symm rfl) s1a
    have hs : ∀ {u v : List (Fin (Rn).letters)} (hu : u = u) (hv : v = v) (f : (Rn).OMap u v),
        RecordDatum.ocast (Rn) hu hv f = f := fun _ _ _ => rfl
    exact (h.trans ((RecordDatum.ocast_ocast _ _ _ _ _).trans (hs _ _ _))).symm
  calc _ = _ := hc1
    _ = _ := congrArg (RecordDatum.ocast (Rn) (List.append_assoc (cwd A) (cwd B) (cwd T)).symm rfl) hg1eq
    _ = _ := congrArg (fun F => RecordDatum.ocast (Rn) (List.append_assoc (cwd A) (cwd B) (cwd T)).symm rfl
        (RecordDatum.ocast (Rn) rfl (List.append_assoc (cwd T) (cwd A) (cwd B)) F)) q2.symm
    _ = _ := congrArg (fun F => RecordDatum.ocast (Rn) (List.append_assoc (cwd A) (cwd B) (cwd T)).symm rfl
        (RecordDatum.ocast (Rn) rfl (List.append_assoc (cwd T) (cwd A) (cwd B))
          (RecordDatum.ocomp (RLaws) F (RA (A ◁ p) hAp _ _)))) r4
    _ = _ := congrArg (fun F => RecordDatum.ocast (Rn) (List.append_assoc (cwd A) (cwd B) (cwd T)).symm rfl
        (RecordDatum.ocast (Rn) rfl (List.append_assoc (cwd T) (cwd A) (cwd B))
          (RecordDatum.ocomp (RLaws) (RecordDatum.ocast (Rn) (List.append_assoc (cwd A) (cwd T) (cwd B)) rfl F)
            (RA (A ◁ p) hAp _ _)))) e3
    _ = _ := congrArg (fun F => RecordDatum.ocast (Rn) (List.append_assoc (cwd A) (cwd B) (cwd T)).symm rfl
        (RecordDatum.ocast (Rn) rfl (List.append_assoc (cwd T) (cwd A) (cwd B))
          (RecordDatum.ocomp (RLaws) (RecordDatum.ocast (Rn) (List.append_assoc (cwd A) (cwd T) (cwd B)) rfl
            (RecordDatum.otensor (RLaws) (RA q hq (jSrc Y N R' X E A T) (jSrc Y N R' X E T A))
              (realNat Y N R' X E hK hO (𝟙 B) h1B))) F))) e6
    _ = _ := (RecordDatum.ocast_ocast _ _ _ _ _).trans rfl

/-- **The realization of a cable of two strands through a word, in the coordinates of the juxtaposed record words of
the host and the word**, is the record cable of the two strands along the identification of the record word of the
host with the juxtaposition of the record words of the strands. -/
theorem realNatAt_cablePass_jSrc {A B T : Detectors.Alpha.AWords (LObjY)} {p : B ⊗ T ⟶ T ⊗ B}
    {q : A ⊗ T ⟶ T ⊗ A} (hp : p.hom ∈ (EActY).actual) (hq : q.hom ∈ (EActY).actual)
    (hc : ((α_ A B T).hom ≫ (A ◁ p) ≫ (α_ A T B).inv ≫ (q ▷ B) ≫ (α_ T A B).hom).hom ∈ (EActY).actual) :
    RA ((α_ A B T).hom ≫ (A ◁ p) ≫ (α_ A T B).inv ≫ (q ▷ B) ≫ (α_ T A B).hom) hc
        (jSrc Y N R' X E (A ⊗ B) T) (jSrc Y N R' X E T (A ⊗ B)) =
      RecordDatum.ocast (Rn) (congrArg (· ++ cwd T) (List.map_append (f := cw) (l₁ := rwY A) (l₂ := rwY B)).symm)
        (congrArg (cwd T ++ ·) (List.map_append (f := cw) (l₁ := rwY A) (l₂ := rwY B)).symm)
        (RecordDatum.strandCable (RLaws) (realNat Y N R' X E hK hO (𝟙 A) ((EActY).id_mem _))
          (RA q hq (jSrc Y N R' X E A T) (jSrc Y N R' X E T A))
          (realNat Y N R' X E hK hO (𝟙 B) ((EActY).id_mem _))
          (RA p hp (jSrc Y N R' X E B T) (jSrc Y N R' X E T B))) := by
  have hU : cwd A ++ cwd B = cwd (A ⊗ B) := (List.map_append (f := cw) (l₁ := rwY A) (l₂ := rwY B)).symm
  have M := realNatAt_cablePass Y N R' X E hK hO hp hq hc
  have k1 : ((RecordDatum.appendIdx (jSrc Y N R' X E A B) (cwe T)).trans ((WAY) (rwY A ++ rwY B) (rwY T)).symm :
      WordIdx (Rn).letterDim ((cwd A ++ cwd B) ++ cwd T) ≃ Fine.wordTy (YB) ((CBaseY) ((A ⊗ B) ⊗ T))) =
      (Equiv.cast (congrArg (WordIdx (Rn).letterDim) (congrArg (· ++ cwd T) hU))).trans
        (jSrc Y N R' X E (A ⊗ B) T) :=
    (congrArg (fun φ => (RecordDatum.appendIdx φ (cwe T)).trans ((WAY) (rwY A ++ rwY B) (rwY T)).symm)
      (appendIdx_cellWordEquiv Y N R' X E A B)).trans
      ((congrArg (fun φ => φ.trans ((WAY) (rwY A ++ rwY B) (rwY T)).symm)
        (RecordDatum.appendIdx_cast_left' (R := Rn) hU (cwe (A ⊗ B)) (cwe T))).trans (Equiv.trans_assoc _ _ _))
  have k2 : ((RecordDatum.appendIdx (cwe T) (jSrc Y N R' X E A B)).trans ((WAY) (rwY T) (rwY A ++ rwY B)).symm :
      WordIdx (Rn).letterDim (cwd T ++ (cwd A ++ cwd B)) ≃ Fine.wordTy (YB) ((CBaseY) (T ⊗ (A ⊗ B)))) =
      (Equiv.cast (congrArg (WordIdx (Rn).letterDim) (congrArg (cwd T ++ ·) hU))).trans
        (jSrc Y N R' X E T (A ⊗ B)) :=
    (congrArg (fun φ => (RecordDatum.appendIdx (cwe T) φ).trans ((WAY) (rwY T) (rwY A ++ rwY B)).symm)
      (appendIdx_cellWordEquiv Y N R' X E A B)).trans
      ((congrArg (fun φ => φ.trans ((WAY) (rwY T) (rwY A ++ rwY B)).symm)
        (RecordDatum.appendIdx_cast_right' (R := Rn) hU (cwe T) (cwe (A ⊗ B)))).trans (Equiv.trans_assoc _ _ _))
  have M' := (congrArg₂ (fun (φ : WordIdx (Rn).letterDim ((cwd A ++ cwd B) ++ cwd T) ≃
      Fine.wordTy (YB) ((CBaseY) ((A ⊗ B) ⊗ T)))
      (ψ : WordIdx (Rn).letterDim (cwd T ++ (cwd A ++ cwd B)) ≃ Fine.wordTy (YB) ((CBaseY) (T ⊗ (A ⊗ B)))) =>
      RA ((α_ A B T).hom ≫ (A ◁ p) ≫ (α_ A T B).inv ≫ (q ▷ B) ≫ (α_ T A B).hom) hc φ ψ) k1 k2).symm.trans M
  have oc := ocast_realNatAt Y N R' X E hK hO
    ((α_ A B T).hom ≫ (A ◁ p) ≫ (α_ A T B).inv ≫ (q ▷ B) ≫ (α_ T A B).hom) hc
    (congrArg (· ++ cwd T) hU).symm (congrArg (cwd T ++ ·) hU).symm
    (jSrc Y N R' X E (A ⊗ B) T) (jSrc Y N R' X E T (A ⊗ B))
  have h := congrArg (RecordDatum.ocast (Rn) (congrArg (· ++ cwd T) hU) (congrArg (cwd T ++ ·) hU)) (oc.trans M')
  have hs : ∀ {u v : List (Fin (Rn).letters)} (hu : u = u) (hv : v = v) (f : (Rn).OMap u v),
      RecordDatum.ocast (Rn) hu hv f = f := fun _ _ _ => rfl
  exact (hs _ _ _).symm.trans ((RecordDatum.ocast_ocast _ _ _ _ _).symm.trans h)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
