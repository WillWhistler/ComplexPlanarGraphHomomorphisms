module

public import SymPlGH.Decision.Compile.Bal.OddCol.SumSlots
public import SymPlGH.Decision.Compile.Bal.OrdPal.RepSem
public import SymPlGH.Decision.ReplicaDatum.TwoPort
public import SymPlGH.Decision.ReplicaDatum.MixedTwoPort
/-!
# The completion passes the checks of the odd branch and its tests (Theorem 44.4)

Sections 43 and 44 and Theorem 44.4: at the completion of a skeleton
by the column table of the inputs and a graded table (`SumSlots`), the checks of the branch pass (`valid_completion`:
`oddRV` with the column checks and the decoding checks through the bridges, and `gpOK`), the further identities hold
(`extra_completion`), and the linear tests of the decoding hold at the readings (`repSem_completion`).

* `oddRV_of_parts`, `oddTests_of_brg`: the checks and tests of the branch at a layout with bridges.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents Matrix
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Branch SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Structure

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### The checks and tests of the branch at a layout with bridges -/

section Gen

/-- **The checks of the branch pass** at a shape reading a layout with bridges whose column checks, decoding checks
and grading part pass. -/
theorem oddRV_of_parts {c : SheetCode} {w : PrimCert} {cc : CycCode} [NeZero cc.2.2.1]
    (hcyc : cycOf c w = some cc) {S : Shape} {g : GPart} {lay : Cols.ColsLayout} (hcp : ColPass cc S g lay)
    (hbrg : g.brg ≠ []) (hdec : decOK S g lay = true) (hgp : gpOK S g = true) :
    (oddRV oddMoreW c w S g && gpOK S g) = true := by
  have hpal : oddPalW c w = oddPal cc := by
    simp only [oddPalW_eq, hcyc, Option.map_some, Option.getD_some]
  have hpull : oddPullW c w = oddPull cc := by
    simp only [oddPullW_eq, hcyc, Option.map_some, Option.getD_some]
  have hchk : oddCheckW c w (colShape S g lay) lay = oddColsCheck cc (colShape S g lay) lay := by
    simp only [oddCheckW_eq, hcyc, Option.map_some, Option.getD_some]
  have hmore : oddMoreW c w (colShape S g lay) lay = oddMore cc (colShape S g lay) lay := by
    simp only [oddMoreW, hcyc, Option.map_some, Option.getD_some]
  rw [Bool.and_eq_true]
  refine ⟨?_, hgp⟩
  unfold oddRV
  rw [hcp.layout]
  simp only [Option.elim, hbrg, ↓reduceIte]
  unfold oddRVbrg
  rw [hpal, hpull, hchk, hmore]
  simp only [hcp.core, hcp.check, hcp.shape, hcp.size, hcp.more, hdec, Bool.and_self]

/-- **The tests of the branch** at a shape reading a layout with bridges are the tests of the decoding entries. -/
theorem oddTests_of_brg {c : SheetCode} {w : PrimCert} {S : Shape} {g : GPart} {lay : Cols.ColsLayout}
    (hlay : S.layout Cols.ColsLayout = some lay) (hbrg : g.brg ≠ []) :
    oddTests c w S g = decTests S g lay (mixedPairs w.n 3) := by
  unfold oddTests
  rw [hlay]
  simp only [Option.elim, hbrg, ↓reduceIte]

set_option maxHeartbeats 2000000 in
/-- The column checks do not read the requests of the grading part. -/
theorem ColPass.withMems {cc : CycCode} [NeZero cc.2.2.1] {S : Shape} {g : GPart} {lay : Cols.ColsLayout}
    (h : ColPass cc S g lay) (l : List MemC) : ColPass cc S (g.withMems l) lay :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩

/-- The bridges of a grading part do not depend on its requests. -/
theorem brg_withMems (g : GPart) (l : List MemC) : (g.withMems l).brg = g.brg := rfl

end Gen

/-! ### The completion -/

section Completion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (symMoveGens e R D (listedGens Gs)))
  (inp : GradedInputs (symMoveGens e R D (listedGens Gs)) gc) [Fintype inp.ι]
  {x : OddInts} {c : SheetCode} {w : PrimCert} (I : OddColumnInputs x c w Od G₀)
  (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
    (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))
  (hz : 𝟙 z = 0)
  (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))).length)
  (RT : I.RealTable)
  (T : GradTab (tcSymReal Od G₀ e) R D z
    (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))) Gs)
  (hci : T.CutIns)
  (hk : 0 < F.k) (N₀ : ℕ) {prm : PairInts} {bnd : SkelInts → ℕ} (s₀ : Shape) (A₀ : ℕ → FM)

local notation "OO" => natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))
local notation "LL" => ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl
local notation "CT" => CarrierLetters.flatTab RT (LL) hk
local notation "MS" => ([] : List MemC)
local notation "GP" => GradTab.gpartOf T hz F.k N₀ []
local notation "GT" => GradTab.gtlOf T hz F.k []

variable (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀)

local notation "TL" => tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "EX" => exOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "CP" => colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀
local notation "DP" => decPart Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "LAY" => colLayOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀

local notation "SS" => Shape.fillUniv (Shape.extend s₀ (TL) (EX))
local notation "AA" => Shape.extendA s₀ A₀ (TL)
local notation "FC" => BalData.flatCat (extData (tcSymReal Od G₀ e) R D hz (OO))
local notation "CW" => carrierWord (tcSymReal Od G₀ e) R D z
local notation "WR" => real (gl (woR (tcSymReal Od G₀ e) R D z (OO)) (woD (tcSymReal Od G₀ e) R D z (OO)))

/-- The grading part of the completion of a fitting table has bridges. -/
theorem brg_ne_completion (hT : T.Fits) : (GP).brg ≠ [] := by
  intro h
  have := T.length_brg_gpartOf hz F.k N₀ (MS)
  rw [h] at this
  have h2 := hT.nI
  simp at this
  omega

/-- **The further identities of the completion hold** at a covered skeleton. -/
theorem extra_completion (hC : SkelCover s₀ A₀) (hN : s₀.mats.length + ((CP) ++ (DP)).length ≤ N₀) (hT : T.Fits)
    (hv0 : ∀ i, T.inp.v (hci.ιc (.inr (i, i))) = [])
    (hvan : ∀ og ∈ cutGens Od G₀ e R D z Gs gc inp I UB hz hO2 RT, ∀ (i k : T.br.I) (p q : List T.br.I),
      p.length = (Cut.flatW (rnest og.lx)).length - 1 → q.length = (Cut.flatW (rnest og.ly)).length - 1 →
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest og.lx)) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 ≠
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest og.ly)) i k q).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 →
      GradRd.tildeI T.br i k p q
        (Cut.listc (d := BalObj.monoidalDagger (extA (tcSymReal Od G₀ e) R D z (OO))) og.φ) = 0) :
    (SS).Extra (AA) := by
  rw [Shape.extra_iff_idOK]
  intro x hx
  have hx' : x ∈ (CT).exAt s₀ (GP) ∨ (((x ∈ T.decEx hz (s₀.extend (TL) []).fillUniv F.k N₀ (MS) (LAY) ∨
      x ∈ decIds (s₀.extend (TL) []).fillUniv (AA) (GP) (LAY) (s₀.mats.length + (CP).length) (DP).length) ∨
      x ∈ T.gradEx hz (s₀.extend (TL) []).fillUniv F.k N₀ (MS)) ∨ x ∈ coverIds s₀ A₀) := by
    have hx0 : x ∈ EX := hx
    simpa only [exOf, gexOf, List.mem_append] using hx0
  rcases hx' with hx' | ((hx' | hx') | hx') | hx'
  · exact (colPass_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF hN).2 x hx'
  · have h := (T.decEx_ex hz s₀ (TL) (EX) F.k N₀ (MS) (LAY)).symm ▸ hx'
    exact T.idOK_decEx hz hN (EX) (MS) hF hk hT hci (cutGens Od G₀ e R D z Gs gc inp I UB hz hO2 RT)
      (hcs_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀)
      (hgens_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF) hv0 hvan x h
  · have h := (decIds_ex s₀ (TL) (EX) (AA) (GP) (LAY) (s₀.mats.length + (CP).length) (DP).length).symm ▸ hx'
    exact idOK_decIds x h
  · have h := (T.gradEx_ex hz s₀ (TL) (EX) F.k N₀ (MS)).symm ▸ hx'
    exact T.idOK_gradEx hz hN (EX) (MS) hF hk hT x h
  · exact idOK_coverIds hC (TL) (EX) x hx'

/-- **The checks of the branch pass at the completion** (`oddRV` with the column checks and the decoding checks
through the bridges, and the test of the grading part). -/
theorem valid_completion (hN : s₀.mats.length + ((CP) ++ (DP)).length ≤ N₀) (hT : T.Fits)
    (hv0 : ∀ i, T.inp.v (hci.ιc (.inr (i, i))) = [])
    (hvan : ∀ og ∈ cutGens Od G₀ e R D z Gs gc inp I UB hz hO2 RT, ∀ (i k : T.br.I) (p q : List T.br.I),
      p.length = (Cut.flatW (rnest og.lx)).length - 1 → q.length = (Cut.flatW (rnest og.ly)).length - 1 →
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest og.lx)) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 ≠
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest og.ly)) i k q).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 →
      GradRd.tildeI T.br i k p q
        (Cut.listc (d := BalObj.monoidalDagger (extA (tcSymReal Od G₀ e) R D z (OO))) og.φ) = 0)
    (hlenA : ∀ y ∈ (LAY).2.1, ∀ (i k : T.br.I) (p q : List T.br.I),
      p.length = (Cut.flatW (rnest (CW y.2))).length - 1 →
      q.length = (Cut.flatW (rnest (CW (LAY).toRows.2.2.1))).length - 1 →
      ∀ h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest (CW y.2))) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 =
        (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
          ((GradRd.cutLsI T.br (Cut.flatW (rnest (CW (LAY).toRows.2.2.1))) i k q).map hci.ιc))).map
            (FactorsC.cl T.gc.Φ))).2,
      (∀ u, wleaves ((T.ansSrc (T.ansPaths h)).P u) ≤ prm.2.2.2.1) ∧
        ∀ v, wleaves ((T.ansTgt (T.ansPaths h)).P v) ≤ prm.2.2.2.1) :
    (oddRV oddMoreW c w (SS) (fillReq (SS) (GP)) && gpOK (SS) (fillReq (SS) (GP))) = true :=
  oddRV_of_parts I.cc_eq
    ((colPass_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF hN).1.withMems _)
    (by rw [fillReq, brg_withMems]; exact brg_ne_completion Od G₀ e R D z Gs gc inp I UB hz T N₀ hT)
    (decOK_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF hN hT hv0 hvan
      (colPass_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF hN).1.layout
      (brg_ne_completion Od G₀ e R D z Gs gc inp I UB hz T N₀ hT) hlenA)
    (gpOK_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF hN hT)

/-- The tests of the odd branch at the completion are the decoding tests at the mixed pairs. -/
theorem oddTests_completion (hN : s₀.mats.length + ((CP) ++ (DP)).length ≤ N₀) (hT : T.Fits) :
    oddTests c w (SS) (fillReq (SS) (GP)) = decTests (SS) (fillReq (SS) (GP)) (LAY) (mixedPairs I.q₀ 3) :=
  (oddTests_of_brg (colPass_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF hN).1.layout
    (by rw [fillReq, brg_withMems]; exact brg_ne_completion Od G₀ e R D z Gs gc inp I UB hz T N₀ hT)).trans
    (congrArg (fun m => decTests (SS) (fillReq (SS) (GP)) (LAY) (mixedPairs m 3)) I.q₀_eq.symm)

/-- **The linear tests of the branch hold at the readings of the completion** (Theorem 41.3; for Theorem 44.4), when the
values of the decoding at the columns of the layout lie in the span of the mixed replica readings of the
native two-port tables of the inputs. -/
theorem repSem_completion (hC : SkelCover s₀ A₀) (hN : s₀.mats.length + ((CP) ++ (DP)).length ≤ N₀) (hT : T.Fits)
    (hv0 : ∀ i, T.inp.v (hci.ιc (.inr (i, i))) = [])
    (hvan : ∀ og ∈ cutGens Od G₀ e R D z Gs gc inp I UB hz hO2 RT, ∀ (i k : T.br.I) (p q : List T.br.I),
      p.length = (Cut.flatW (rnest og.lx)).length - 1 → q.length = (Cut.flatW (rnest og.ly)).length - 1 →
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest og.lx)) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 ≠
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest og.ly)) i k q).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 →
      GradRd.tildeI T.br i k p q
        (Cut.listc (d := BalObj.monoidalDagger (extA (tcSymReal Od G₀ e) R D z (OO))) og.φ) = 0)
    (hnat : ∀ y ∈ (LAY).2.1, ∀ (i k : T.br.I) (p q : List T.br.I),
      p.length = (Cut.flatW (rnest (CW y.2))).length - 1 →
      q.length = (Cut.flatW (rnest (CW (LAY).toRows.2.2.1))).length - 1 →
      ∀ (h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest (CW y.2))) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 =
        (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
          ((GradRd.cutLsI T.br (Cut.flatW (rnest (CW (LAY).toRows.2.2.1))) i k q).map hci.ιc))).map
            (FactorsC.cl T.gc.Φ))).2)
      (u : (T.ansSrc (T.ansPaths h)).ι) (v : (T.ansTgt (T.ansPaths h)).ι)
      (g : real (gl R D) ((T.ansSrc (T.ansPaths h)).P u) ⟶ real (gl R D) ((T.ansTgt (T.ansPaths h)).P v)),
      T.decVal hz hci (litQ I.cc * litQ I.cc) (CT).dec (colVal Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ y.1)
        (CW y.2) (CW (LAY).toRows.2.2.1) i k p q (T.ansPaths h) u v g ∈
        Submodule.span ℂ (Replica.mixedReads I.N I.lam (OrdPal.posRep (3 + 1) I.q₀)
          (ReplicaDatum.twoPortNative I.D₀))) :
    RepSem (tcSymReal Od G₀ e) R D hz (SS) (AA) (oddTests c w (SS) (fillReq (SS) (GP))) := by
  refine (congrArg (RepSem (tcSymReal Od G₀ e) R D hz (SS) (AA))
    (oddTests_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF hN hT)).mpr ?_
  rw [T.fillReq_gpartOf hz _ F.k N₀]
  refine T.repSem_decTests hz [] hN (EX) (reqTable (SS) (GP)) hF hk hT hci
    (basisOK_colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀)
    (hb_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF) rfl rfl rfl rfl
    (hcw_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀)
    (hcy_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀)
    (hℓr_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF)
    (hℓc_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF)
    (hℓm_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF)
    (hcol_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF)
    ?_
    (extra_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF hC hN hT hv0 hvan)
    I.detects (Replica.FlatFamily.hasTorsionRatios I.roots.pos
      (ReplicaDatum.twoPortNative_flat I.C₀ I.raw I.roots.block I.roots.left I.roots.right I.even)) hnat
  rw [T.decIds_mems hz _ _ F.k N₀]
  exact hexd_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF

end Completion

end SymPlGH.Decision.Compile.Bal.OddCol
