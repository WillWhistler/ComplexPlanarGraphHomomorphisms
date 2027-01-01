module

public import SymPlGH.Decision.Compile.Bal.OddCol.SumSupply
public import SymPlGH.Paper.OddMomentShapesLeaves
public import SymPlGH.Paper.Section44MembershipRowsTable
public import SymPlGH.Paper.Section44SupplyAtLength
public import SymPlGH.Paper.Section44SupplyDims
public import SymPlGH.Paper.Section44PaletteFull
public import SymPlGH.Paper.Section44WithinVB1CutGrading
public import SymPlGH.Paper.Section44WithinVB1CutLayout
public import SymPlGH.Paper.Section44WithinVB1CutHeader
public import SymPlGH.Paper.Section44WithinVB1Mats
public import SymPlGH.Paper.Section44WithinVB1Skel

/-!
# The listed data of the sorted odd branch with the layout of the completions (Table 45.bounds, row 17)

The completion of every skeleton by the column part, the decoding slots and the slots of the graded
table (`skelSupply_completion`) in the predicate form `SkelSupplyQ`: every completed shape reads, in
its first further identity, the layout of the column part (and has the letters and the reference of the
skeleton), whose columns after the zero column are
the representatives of the column table (`skelSupplyQ_completion`), at the declared slots and the
listed generators of the branch (`SkelSupplyQAt`, the body of `SkelSupplyQ` at given slots and
generators).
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
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v


section SupplyQ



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
  (hci : T.CutIns) (n : ℕ)
  (L : List (MemMap (tcSymReal Od G₀ e) R D z
    (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB)))))
  (hk : 0 < F.k) (N₀ : ℕ) {prm : PairInts} {bnd : SkelInts → ℕ}

local notation "OO" => natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))
local notation "LL" => ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl
local notation "CT" => CarrierLetters.flatTab RT (LL) hk
local notation "GP" => GradTab.gpartOf T hz F.k N₀ []
local notation "GT" => GradTab.gtlOf T hz F.k []
local notation "CW" => carrierWord (tcSymReal Od G₀ e) R D z


theorem layColsC_tail_length (N k : ℕ) (cols : List (List ℕ × FM)) :
    (layColsC N k cols).tail.length = cols.length - 1 := by
  simp [layColsC]

/-- **The data the sorted odd branch lists at a graded table and the column table of the inputs, with the layout of
the completions** (Theorem 44.4, Step 3; Table 45.bounds, row 17): as the library's completion
(`skelSupply_completion`), and every completed shape reads a layout whose columns after the zero column are the
representatives of the table, and its memberships are within the leaves of the membership maps of the table (`MemQ`,
Table 44.lengths). -/
theorem skelSupplyQ_completion (L₀ : List ℝ)
    (hGs : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ prm.2.2.2.1)
    (hcnt : (oddDecl I.cc I.iota).length + Gs.length ≤ prm.2.2.2.2.1)
    (hW : ∀ h ∈ oddDecl I.cc I.iota, h.Within prm.2.2.2.1 prm.2.2.2.2.2.1) (hT : T.Fits)
    (hv0 : ∀ i, T.inp.v (hci.ιc (.inr (i, i))) = [])
    (hvan : ∀ og ∈ cutGens Od G₀ e R D z Gs gc inp I UB hz hO2 RT, ∀ (i k : T.br.I) (p q : List T.br.I),
      p.length = (Cut.flatW (rnest og.lx)).length - 1 → q.length = (Cut.flatW (rnest og.ly)).length - 1 →
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest og.lx)) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 ≠
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest og.ly)) i k q).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 →
      GradRd.tildeI T.br i k p q
        (Cut.listc (d := BalObj.monoidalDagger (extA (tcSymReal Od G₀ e) R D z (OO))) og.φ) = 0)
    (hLd : ∀ μ ∈ T.decMaps hci (cutGens Od G₀ e R D z Gs gc inp I UB hz hO2 RT), μ ∈ L)
    (hL : ∀ μ ∈ T.memList, μ ∈ L)
    (hgen : ∀ μ ∈ L, GenN (BalObj.monoidalDagger (extA (tcSymReal Od G₀ e) R D z (OO)))
      (extR (tcSymReal Od G₀ e) R D z (OO)) (extD (tcSymReal Od G₀ e) R D z (OO))
      (listedGens (extGens (tcSymReal Od G₀ e) R D z (OO) Gs)) n μ.2.2)
    (hlenA : ∀ s₀ : Shape, ∀ y ∈ (colLayOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀).2.1,
      ∀ (i k : T.br.I) (p q : List T.br.I),
      p.length = (Cut.flatW (rnest (CW y.2))).length - 1 →
      q.length = (Cut.flatW (rnest (CW (colLayOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀
        s₀).toRows.2.2.1))).length - 1 →
      ∀ h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest (CW y.2))) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 =
        (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
          ((GradRd.cutLsI T.br (Cut.flatW (rnest (CW (colLayOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀
            s₀).toRows.2.2.1))) i k q).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2,
      (∀ u, wleaves ((T.ansSrc (T.ansPaths h)).P u) ≤ prm.2.2.2.1) ∧
        ∀ v, wleaves ((T.ansTgt (T.ansPaths h)).P v) ≤ prm.2.2.2.1)
    (hN : ∀ (s₀ : Shape) (A₀ : ℕ → FM)
      (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀),
      s₀.mats.length + (colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀ ++
        decPart Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF).length ≤ N₀)
    (hnat : ∀ s₀ : Shape, ∀ y ∈ (colLayOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀).2.1,
      ∀ (i k : T.br.I) (p q : List T.br.I),
      p.length = (Cut.flatW (rnest (CW y.2))).length - 1 →
      q.length = (Cut.flatW (rnest (CW (colLayOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀
        s₀).toRows.2.2.1))).length - 1 →
      ∀ (h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest (CW y.2))) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 =
        (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
          ((GradRd.cutLsI T.br (Cut.flatW (rnest (CW (colLayOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀
            s₀).toRows.2.2.1))) i k q).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2)
      (u : (T.ansSrc (T.ansPaths h)).ι) (v : (T.ansTgt (T.ansPaths h)).ι)
      (g : real (gl R D) ((T.ansSrc (T.ansPaths h)).P u) ⟶ real (gl R D) ((T.ansTgt (T.ansPaths h)).P v)),
      T.decVal hz hci (litQ I.cc * litQ I.cc) (CT).dec (colVal Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ y.1)
        (CW y.2) (CW (colLayOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀).toRows.2.2.1) i k p q
        (T.ansPaths h) u v g ∈
        Submodule.span ℂ (Replica.mixedReads I.N I.lam (OrdPal.posRep (3 + 1) I.q₀)
          (ReplicaDatum.twoPortNative I.D₀)))
    (hnorm : ∀ (s₀ : Shape) (A₀ : ℕ → FM)
      (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀),
      tyNorm (.list Prog.slotT) ((tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF).map
          DSlot.entry) +
        tyNorm (.list Prog.extraT) (exOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF) ≤
        prm.2.2.2.2.2.2)
    (dM : ℕ) (hLlv : ∀ μ ∈ L, wleaves μ.1 ≤ dM ∧ wleaves μ.2.1 ≤ dM)
    (Sz : ℕ) (lits : List (List (List NumC))) (hSz0 : bnd prm.skel ≤ Sz)
    (hSzT : ∀ (s₀ : Shape) (A₀ : ℕ → FM)
      (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀),
      ∀ h ∈ tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF, h.1 ≤ Sz ∧ h.2.1 ≤ Sz)
    (hlits : ∀ p ∈ oddPal I.cc, p.2.2 ∈ lits) (hexp : ∀ y, (T.exps y).length ≤ T.fac.length)
    (hBX : ∀ x h, ((extData (tcSymReal Od G₀ e) R D hz (OO)).flatCat.ol (T.gc.Rs.B x h).X).length = 1)
    (hAX : ∀ y, ((extData (tcSymReal Od G₀ e) R D hz (OO)).flatCat.ol (T.inp.A y).X).length ≤ 1)
    (hrepL : ∀ r ∈ RT.reps, r.2.wd.length ≤ SymPlGH.Paper.PrintedRows.lRep w.n (SymPlGH.Paper.PrintedRows.printedPeriod w))
    (hrepN : RT.reps.length ≤ SymPlGH.Paper.PrintedRows.nRep w.n (SymPlGH.Paper.PrintedRows.printedPeriod w))
    (hcW : ∀ a c, c ≤ (bimDims (tcSymReal Od G₀ e) R D z).length →
      Fintype.card (T.wrapObj a c).ι ≤ max 1 (Fintype.card (T.wrapObj a c).X.bo.bim.ι ^ 2)) :
    SymPlGH.Paper.PrintedRows.SkelSupplyTAt (tcSymReal Od G₀ e) R D hz prm dM bnd
      (fun s => oddRV oddMoreW c w s (fillReq s (GP)) && gpOK s (fillReq s (GP)) && s.plainGensListed)
      (fun s => oddTests c w s (fillReq s (GP))) (fun s => fillReq s (GP)) (ZetaEnv (tOf c w) L₀)
      (fun s => ∃ lay : Cols.ColsLayout, s.fillUniv.layout Cols.ColsLayout = some lay ∧
        lay.2.1.tail.length = RT.reps.length ∧ s.fillUniv.dims = bimDims (tcSymReal Od G₀ e) R D z ∧
        s.fillUniv.kdim = F.k ∧ T.MemQ hz hci (cutGens Od G₀ e R D z Gs gc inp I UB hz hO2 RT) F.k N₀ []
          s.fillUniv lay ∧
        (SymPlGH.Paper.PrintedRows.CatSharp s →
          SymPlGH.Paper.PrintedRows.VB1Cut c w s (GP) lay N₀ Sz lits (I.m + 1))) (oddDecl I.cc I.iota) Gs := by
  refine ⟨hGs, hcnt, hW, fun s₀ A₀ hF hC hQ => ?_⟩
  refine ⟨tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF,
    exOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF,
    boxed_tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF, hnorm s₀ A₀ hF,
    ?_, fun L' hL' => ?_,
    extra_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF hC (hN s₀ A₀ hF) hT hv0 hvan,
    repSem_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF hC (hN s₀ A₀ hF) hT hv0 hvan
      (hnat s₀), ?_, ?_, ⟨T.dimSlots hz, T.wrapDimData_completion hz [] (hN s₀ A₀ hF) _ _ hF hk hT hcW,
        T.dimSlots_le hz [] hT⟩⟩
  · rw [Bool.and_eq_true]
    exact ⟨valid_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF (hN s₀ A₀ hF) hT hv0 hvan
      (hlenA s₀), plainGensListed_of_cover hC _
        (hexCov_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF)⟩
  · obtain ⟨Lz, -, hz', rfl⟩ := hL'
    have htc : tOf c w = I.cc.1 := by simp only [tOf, I.cc_eq, Option.map_some, Option.getD_some]
    rw [htc] at hz'
    exact hF.lits_extend (litsAt_oddDecl I.iota hz')
      (litsAt_tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF _) _
  · exact T.tabSem_gpart hz (hN s₀ A₀ hF) _ hF hk hT hci (cutGens Od G₀ e R D z Gs gc inp I UB hz hO2 RT)
      (colPass_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF (hN s₀ A₀ hF)).1.layout
      (hcs_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀)
      (hgens_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF) hv0 hvan hL hLd hgen
      (hb_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF)
      (T.queries_reqList hz _ hQ _ fun m hm => by
        obtain ⟨μ, hμ, h⟩ := T.rd_reqList hz (hN s₀ A₀ hF) _ hF hk hT hci (cutGens Od G₀ e R D z Gs gc inp I UB hz hO2 RT)
          (colPass_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF (hN s₀ A₀ hF)).1.layout
          (hcs_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀)
          (hgens_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF) hv0 hvan hL hLd m hm
        rw [(T.lenM_of_rd hz _ (h := h)).1, (T.lenM_of_rd hz _ (h := h)).2]
        exact hLlv μ hμ)
  · refine ⟨colLayOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀, Shape.layout_of_extra rfl,
      (layColsC_tail_length _ _ _).trans (by simp [CarrierLetters.flatTab, CarrierLetters.colsOf]), hF.dims,
      hF.kdim, T.memQ_of_reads hz [] (hN s₀ A₀ hF) _ _ hF hk hT hci
        (cutGens Od G₀ e R D z Gs gc inp I UB hz hO2 RT) fun t ht =>
          (T.ansTestsAll_ok hz [] (hN s₀ A₀ hF) _ _ hF hk hT hci (cutGens Od G₀ e R D z Gs gc inp I UB hz hO2 RT)
            (hcs_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀)
            (hgens_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF) hv0 hvan t ht).1,
        fun hc => ?_⟩
    have hc0 : s₀.catGens.length ≤ s₀.sharpItems.length ∧
        ∀ e ∈ s₀.catGens, ∃ x ∈ s₀.sharpItems, e.1 = x.1 ∧ e.2.1 = x.2.1 := by
      unfold SymPlGH.Paper.PrintedRows.CatSharp at hc
      rw [SymPlGH.Paper.PrintedRows.catGens_extend, SymPlGH.Paper.PrintedRows.sharpItems_extend] at hc
      exact SymPlGH.Paper.PrintedRows.CatSharp.catGens hc
    exact
      { mems_nil := vb1Q_mems_nil ..
        gKeys := vb1Q_gKeys ..
        lets := vb1Q_lets ..
        basis := vb1Q_basis ..
        wraps := vb1Q_wraps ..
        rules := vb1Q_rules ..
        ans := vb1Q_ans (hci := hci) (hexp := hexp) ..
        presLen := vb1Q_presLen (hBX := hBX) (hAX := hAX) ..
        outerSlots := vb1Q_outerSlots Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
        gSlots_lt := vb1Q_gSlots_lt Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF (hN s₀ A₀ hF)
        layBasis := vb1Q_layBasis ..
        rep_le := vb1Q_rep_le Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀ A₀ hF hrepL
        layCups := vb1Q_layCups (hF := hF) ..
        layLits := vb1Q_layLits (hF := hF) ..
        layImages := vb1Q_layImages (hF := hF) ..
        layCols := vb1Q_layCols (hrepN := hrepN) ..
        layRows := vb1Q_layRows ..
        layWords := vb1Q_layWords (hT := hT) ..
        layRowKeys := vb1Q_layRowKeys Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF hT
        laySlots_lt := vb1Q_laySlots_lt Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
        header := SymPlGH.Paper.PrintedRows.vb1Q_header ..
        mats_len := vb1Q_mats_len (hN := hN s₀ A₀ hF) ..
        mats_entries := vb1Q_mats_entries Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF hSz0 (hSzT s₀ A₀ hF) hlits
        catGens := SymPlGH.Paper.PrintedRows.vb1Q_catGens (hcatSh := hc0) ..
        palette := by
          rw [I.cc_eq, Option.getD_some]
          exact palette_le_full Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
        brg_ne := SymPlGH.Paper.PrintedRows.brg_gpartOf_ne_nil Od G₀ e R D z Gs gc inp I UB hz T hk N₀ }

end SupplyQ

end SymPlGH.Decision.Compile.Bal.OddCol
