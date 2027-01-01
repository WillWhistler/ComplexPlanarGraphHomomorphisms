module

public import SymPlGH.Decision.Compile.Bal.OddCol.DecTests
public import SymPlGH.Decision.Compile.Bal.Graded.DecForms

/-!
# The maps before and after the tested blocks of the decoding

Section 44 with Section 43: the decoded value of a map of the original problem is read
through the bridges, the normal shape of the words of input letters, the complete reductions and the summands of the
presentations of the conjugated objects (`decPre`, `decPost`). At a graded table whose input letters are the cut
letters of its bridges, for a word of a column, the tested word, end and inner indices, the complete reductions of
the first-rule procedure and two summands:

* `GradTab.preMap`: the word of the column read through its letters, the insertion of the bridges at its two ends,
  then between them all inner insertions, the normal shape, the reduction and the weighted summand beside the strand;
* `GradTab.postMap`: the unbending of the weighted summand of the target, the reduction, the normal shape and the
  inner insertions read back, the insertion at the two ends read back and the tested word read through its letters;
* at a completion the forms `decPre` and `decPost` read these maps (`rd_preMap`, `rd_postMap`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v

attribute [local instance] Bridges.fin

section Maps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hci : T.CutIns)

/-- **The map before the tested block of the decoding** (Section 44; `decPre`): the word of a column read
through its letters, the insertion of the bridges at its two ends, then between them all inner insertions, the normal
shape of the word of input letters, the reduction and the weighted summand `u` beside the strand. -/
def preMap (lx : List (Option (Bool ⊕ Empty))) (i k : T.br.I) (p : List T.br.I) {es' : List T.inp.ι}
    (P : T.AnsPaths ((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc) es')
    (u : (T.ansSrc P).ι) (c : ℝ) :
    real (gl (woR G R D z O) (woD G R D z O)) (rnest lx) ⟶
      T.br.Db i ⊗ (real (gl (extR G R D z O) (extD G R D z O)) ((T.ansSrc P).P u) ⊗
        ((Spaces.Graded.strS T.gc.ltr P.PM.last).V ⊗ T.br.Db' k)) :=
  Cut.phiW (woR G R D z O) (woD G R D z O) (rnest lx) ≫ Cut.ambG (T.br.a i) (T.br.a k) ≫
    T.br.Db i ◁ ((GradRd.JI T.br _ i k p ≫ eqToHom (T.mreal_cutLsI hci _ i k p).symm ≫
      nmap T.gc T.inp _ ≫ (nobj T.gc T.inp _).X ◁ P.PM.mapTo T.gc.Rs rfl ≫ (α_ _ _ _).inv ≫
        (((c : ℝ) : ℂ) • (T.ansSrc P).j u) ▷ _) ▷ T.br.Db' k) ≫ T.br.Db i ◁ (α_ _ _ _).hom

/-- **The map after the tested block of the decoding** (Section 44; `decPost`): the unbending of the weighted
summand `v` of the target along the strand, the reduction, the normal shape of the word of input letters and the inner
insertions read back, the insertion of the bridges at the two ends read back and the tested word read through its
letters. -/
def postMap (ly : List (Option (Bool ⊕ Empty))) (i k : T.br.I) (q : List T.br.I) {es : List T.inp.ι}
    (P : T.AnsPaths es ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc))
    (v : (T.ansTgt P).ι) (c : ℝ) :
    T.br.Db i ⊗ (real (gl (extR G R D z O) (extD G R D z O)) ((T.ansTgt P).P v) ⊗
        ((Spaces.Graded.strS T.gc.ltr P.PM.last).V ⊗ T.br.Db' k)) ⟶
      real (gl (woR G R D z O) (woD G R D z O)) (rnest ly) :=
  T.br.Db i ◁ (α_ _ _ _).inv ≫
    T.br.Db i ◁ (((Spaces.Graded.strS T.gc.ltr P.PM.last).unbend
        ((BalObj.monoidalDagger (extA G R D z O)).adjoint ((((c : ℝ) : ℂ)) • (T.ansTgt P).j v)) ≫
      (α_ _ _ _).hom ≫ (nobj T.gc T.inp _).X ◁ (BalObj.monoidalDagger (extA G R D z O)).adjoint
        (P.PL.mapTo T.gc.Rs P.hl) ≫ (BalObj.monoidalDagger (extA G R D z O)).adjoint (nmap T.gc T.inp _) ≫
      eqToHom (T.mreal_cutLsI hci _ i k q) ≫
        (BalObj.monoidalDagger (extA G R D z O)).adjoint (GradRd.JI T.br _ i k q)) ▷ T.br.Db' k) ≫
    (BalObj.monoidalDagger (extA G R D z O)).adjoint (Cut.ambG (T.br.a i) (T.br.a k)) ≫
      (BalObj.monoidalDagger (extA G R D z O)).adjoint (Cut.phiW (woR G R D z O) (woD G R D z O) (rnest ly))

end GradTab

end Maps

/-! ### The forms read the maps at a completion -/

section Reads

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot} {s₀ : Shape} {A₀ : ℕ → FM}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) (sc : List ℂ) {pre : List DSlot} {N₀ : ℕ}
  (hN : s₀.mats.length + pre.length ≤ N₀) (ex : List (List MTok × List MTok)) (ms : List MemC)
  (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits) (hci : T.CutIns)

local notation "SS" => Shape.fillUniv (Shape.extend s₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex)
local notation "AA" => Shape.extendA s₀ A₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc))
local notation "GP" => GradTab.gpartOf T hz F.k N₀ ms
local notation "Rd" => Reads (BalData.flatCat (extData G R D hz O)) (Shape.mat (SS) (AA)) (Shape.rows (SS))
  (Shape.cols (SS))

/-- No carrier code is zero. -/
theorem carrierCode_ne_zero (x : Bool ⊕ Empty) : carrierCode G R D z x ≠ 0 := by
  rcases x with b | e
  · simp [carrierCode]
  · exact e.elim

include hN hF hk hT in
/-- **The form before the tested block reads the map before it** at the completion. -/
theorem rd_preMap (lx : List (Option (Bool ⊕ Empty))) (i k : T.br.I) (p : List T.br.I)
    (hp : p.length = (Cut.flatW (rnest lx)).length - 1) {es' : List T.inp.ι}
    (P : T.AnsPaths ((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc) es')
    (u : (T.ansSrc P).ι) (c : ℝ) {tu : TM} (htu : Rd tu ((((c : ℝ) : ℂ)) • (T.ansSrc P).j u)) :
    Rd (decPre (SS) (GP) (lx.map (optCode (carrierCode G R D z))) (T.eI.symm i).val (T.eI.symm k).val
        (p.map fun j => (T.eI.symm j).val)
        (((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc).map fun e => (T.eZ.symm e).val)
        (pathT (ltabOf (SS) (GP)) (GP).lets (GP).wraps (GP).rules (GP).fac (codesOf P.PM)
          ((nstr T.gc T.inp (inWord T.gc T.inp
            ((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ)))
        (strandOf (ltabOf (SS) (GP)) (GP).lets (P.PM.last.map (FactorsC.cl T.gc.Φ))) tu)
      (T.preMap hci lx i k p P u c) := by
  have H := T.let_rd hz sc hN ex ms hF hk hT
  have HI := T.in_rd hz sc hN ex ms hF hT H
  have HR := T.rule_rd hz sc hN ex ms hF hT H
  have HB := T.brg_rd hz sc hN ex ms hF hk hT
  have hlc := carrierCode_ne_zero (G := G) (R := R) (D := D) (z := z)
  have hX0 : (GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc ≠ [] := fun h =>
    GradRd.cutLsI_ne_nil _ _ _ _ _ (List.map_eq_nil_iff.1 h)
  have k1 := HB.rd_phiWC hlc lx
  have k2 := HB.rd_ambGT (Cut.flatW (rnest lx)) i k
  rw [← fltC_codes hlc lx] at k2
  have kJ := HB.rd_JI (Cut.flatW (rnest lx)) i k p hp
  rw [← fltC_codes hlc lx] at kJ
  have kN := HI.rd_nmapT H _ hX0
  obtain ⟨M1, -, M3⟩ := HR.rd_pathT H P.PM
  have kMt := GradRd.RuleRd.rd_mapTo P.PM rfl M1
  obtain ⟨oA, gA⟩ := HI.ol_nobj H _ hX0
  obtain ⟨hv1, -, gv, -, -, -⟩ := H.rd_strand P.PM.last
  obtain ⟨-, -, gx, -, -, -⟩ := H.rd_strand (nstr T.gc T.inp (inWord T.gc T.inp
    ((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc)))
  have gM := HR.good_obj H P.PM
  have gPu := H.word.good_real H.tab.unit ((T.ansSrc P).P u)
  have kα := Reads.tassoc_i' H.tab gA gM gv oA M3.symm hv1
  have kj := Reads.twr' H.tab htu gPu gv hv1
  have hT1 := Reads.tcomp kJ (Reads.triv_comp (Reads.tcomp kN (Reads.tcomp (Reads.twl' H.tab gA oA kMt
    (gM.tensor gv)) (Reads.tcomp kα kj)))
    (FlatCat.triv_eqToHom (T.mreal_cutLsI hci (Cut.flatW (rnest lx)) i k p).symm))
  have gDi := HB.good_D i
  have gD'k := HB.good_D' k
  have k3 := Reads.twl' H.tab gDi (HB.D i) (Reads.twr' H.tab hT1 (gPu.tensor gv) gD'k (HB.D' k))
    ((gPu.tensor gv).tensor gD'k)
  have k4 := Reads.twl' H.tab gDi (HB.D i) (Reads.tassoc' H.tab gPu gv gD'k htu.2.1.symm hv1 (HB.D' k))
    (gPu.tensor (gv.tensor gD'k))
  exact Reads.tcomp k1 (Reads.tcomp k2 (Reads.tcomp k3 k4))

include hN hF hk hT in
/-- **The form after the tested block reads the map after it** at the completion. -/
theorem rd_postMap (ly : List (Option (Bool ⊕ Empty))) (i k : T.br.I) (q : List T.br.I)
    (hq : q.length = (Cut.flatW (rnest ly)).length - 1) {es : List T.inp.ι}
    (P : T.AnsPaths es ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc))
    (v : (T.ansTgt P).ι) (c : ℝ) {tv : TM} (htv : Rd tv ((((c : ℝ) : ℂ)) • (T.ansTgt P).j v)) :
    Rd (decPost (SS) (GP) (ly.map (optCode (carrierCode G R D z))) (T.eI.symm i).val (T.eI.symm k).val
        (q.map fun j => (T.eI.symm j).val)
        (((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc).map fun e => (T.eZ.symm e).val)
        (pathT (ltabOf (SS) (GP)) (GP).lets (GP).wraps (GP).rules (GP).fac (codesOf P.PL)
          ((nstr T.gc T.inp (inWord T.gc T.inp
            ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc))).map (FactorsC.cl T.gc.Φ)))
        (strandOf (ltabOf (SS) (GP)) (GP).lets (P.PM.last.map (FactorsC.cl T.gc.Φ))) tv)
      (T.postMap hci ly i k q P v c) := by
  have H := T.let_rd hz sc hN ex ms hF hk hT
  have HI := T.in_rd hz sc hN ex ms hF hT H
  have HR := T.rule_rd hz sc hN ex ms hF hT H
  have HB := T.brg_rd hz sc hN ex ms hF hk hT
  have hlc := carrierCode_ne_zero (G := G) (R := R) (D := D) (z := z)
  have hY0 : (GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc ≠ [] := fun h =>
    GradRd.cutLsI_ne_nil _ _ _ _ _ (List.map_eq_nil_iff.1 h)
  obtain ⟨L1, -, L3⟩ := HR.rd_pathT H P.PL
  obtain ⟨oB, gB⟩ := HI.ol_nobj H _ hY0
  obtain ⟨hv1, -, gv, -, -, -⟩ := H.rd_strand P.PM.last
  obtain ⟨-, -, gys, -, -, -⟩ := H.rd_strand (nstr T.gc T.inp (inWord T.gc T.inp
    ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc)))
  have gL := HR.good_obj H P.PL
  have gPv := H.word.good_real H.tab.unit ((T.ansTgt P).P v)
  have gDi := HB.good_D i
  have gD'k := HB.good_D' k
  have k1 := Reads.twl' H.tab gDi (HB.D i) (Reads.tassoc_i' H.tab gPv gv gD'k htv.2.1.symm hv1 (HB.D' k))
    ((gPv.tensor gv).tensor gD'k)
  have hlB : (extData G R D hz O).flatCat.ol ((nobj T.gc T.inp (inWord T.gc T.inp
      ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc))).X ⊗ (P.PL.obj T.gc.Rs).X) =
      noL (ltabOf (SS) (GP)) (GP).lets (GP).fac (GP).ans
        (((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc).map fun e => (T.eZ.symm e).val) ++
      (pathT (ltabOf (SS) (GP)) (GP).lets (GP).wraps (GP).rules (GP).fac (codesOf P.PL)
          ((nstr T.gc T.inp (inWord T.gc T.inp
            ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2.2 := by
    rw [FlatCat.ol_tensor, oB, L3]
  have kub := H.rd_ubT P.PM.last (gB.tensor gL) hlB (Reads.tadj htv)
  have kα := Reads.tassoc' H.tab gB gL gv oB L3.symm hv1
  have kL := Reads.twl' H.tab gB oB (Reads.tadj (GradRd.RuleRd.rd_mapTo P.PL P.hl L1)) gys
  have kNy := Reads.tadj (HI.rd_nmapT H _ hY0)
  have kJq := HB.rd_JI (Cut.flatW (rnest ly)) i k q hq
  rw [← fltC_codes hlc ly] at kJq
  have kJq' := Reads.triv_comp (Reads.tadj kJq)
    (FlatCat.triv_eqToHom (T.mreal_cutLsI hci (Cut.flatW (rnest ly)) i k q))
  have hT2 := Reads.tcomp kub (Reads.tcomp kα (Reads.tcomp kL (Reads.tcomp kNy kJq')))
  have k2 := Reads.twl' H.tab gDi (HB.D i) (Reads.twr' H.tab hT2 (HB.good_Lo _ i k) gD'k (HB.D' k))
    ((HB.good_Lo _ i k).tensor gD'k)
  have k3 := HB.rd_ambGT (Cut.flatW (rnest ly)) i k
  rw [← fltC_codes hlc ly] at k3
  have k4 := HB.rd_phiWC hlc ly
  exact Reads.tcomp k1 (Reads.tcomp k2 (Reads.tcomp (Reads.tadj k3) (Reads.tadj k4)))

end GradTab

end Reads

end SymPlGH.Decision.Compile.Bal.OddCol
