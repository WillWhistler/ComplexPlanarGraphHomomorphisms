module

public import SymPlGH.Decision.Compile.Bal.OddCol.SumTabSem

/-!
# The data the sorted odd branch lists at a graded table and the column table (Section 44)

Theorems 44.4 and 45.2, with Sections 43 and 44: at a graded
table whose original generators include the generators of the decoding of the column table of the inputs, the branch
lists its data on every skeleton (`skelSupply_completion`): the declared slots of the branch and the listed
generators, and at every skeleton the completion by the column part, the decoding slots and the slots of the graded
table (`SumSlots`), whose matrices are boxed, whose literal entries hold at every point where the chain pins `ζ`,
whose checks pass and whose identities and linear tests hold (`SumValid`), when its sizes are within the integers.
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

section Supply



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

/-- **The appended slots of the completion hold matrices in their boxes.** -/
theorem boxed_tlOf (s₀ : Shape) (A₀ : ℕ → FM)
    (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀) :
    ∀ h ∈ tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF, Boxed h.1 h.2.1 h.2.2.2 := by
  intro h hh
  have hh' : h ∈ (colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀ ++
      decPart Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF) ++
      List.replicate (N₀ - s₀.mats.length - (colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀ ++
        decPart Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF).length) DSlot.empty ++ (GT) := hh
  rcases List.mem_append.1 hh' with hh' | hh'
  · rcases List.mem_append.1 hh' with hh' | hh'
    · rcases List.mem_append.1 hh' with hh' | hh'
      · exact boxed_colTl (CT) s₀.kdim (s₀.trL A₀) h hh'
      · exact (T.decTl_slot hz hci hF hk _ _ _ _ _ _ h hh').2
    · rw [List.eq_of_mem_replicate hh']
      exact DSlot.boxed_empty
  · exact T.boxed_gtlOf hz F.k [] h hh'

/-- **The appended slots of the completion have their literal entries at every point.** -/
theorem litsAt_tlOf (s₀ : Shape) (A₀ : ℕ → FM)
    (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀) (L' : List ℝ) :
    ∀ h ∈ tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF, h.LitsAt L' := by
  have hnone : ∀ h : DSlot, h.2.2.1 = none → h.LitsAt L' := fun h hn lit hlit => by
    rw [hn] at hlit
    exact absurd hlit (by simp)
  intro h hh
  have hh' : h ∈ (colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀ ++
      decPart Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF) ++
      List.replicate (N₀ - s₀.mats.length - (colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀ ++
        decPart Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF).length) DSlot.empty ++ (GT) := hh
  rcases List.mem_append.1 hh' with hh' | hh'
  · rcases List.mem_append.1 hh' with hh' | hh'
    · rcases List.mem_append.1 hh' with hh' | hh'
      · rcases colTl_lit (CT) s₀.kdim (s₀.trL A₀) h hh' with hb | hn
        · exact litsAt_basisSlots L' s₀.kdim h hb
        · exact hnone h hn
      · exact hnone h (T.decTl_slot hz hci hF hk _ _ _ _ _ _ h hh').1
    · rw [List.eq_of_mem_replicate hh']
      exact DSlot.litsAt_empty L'
  · rcases T.gtlOf_lit hz F.k [] h hh' with hb | hn
    · exact litsAt_basisSlots L' F.k h hb
    · exact hnone h hn

/-- **The data the sorted odd branch lists at a graded table and the column table of the inputs**
(Theorems 44.4 and 45.2):
the declared slots of the branch and the listed generators within the
integers, and at every skeleton the completion by the column part, the decoding slots and the slots of the graded
table, when the generators of the decoding vanish across distinct strings, are realized and generate their maps, the
answer summands have at most `dG` leaves, the values of the decoding lie in the span of the mixed replica readings,
and the sizes of the completion are within the integers. -/
theorem skelSupply_completion (L₀ : List ℝ)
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
    (Cov : ℕ → List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y) → Prop)
    (hCov : Cov prm.2.2.2.1 Gs) (dM : ℕ)
    (hLlv : ∀ μ ∈ L, wleaves μ.1 ≤ dM ∧ wleaves μ.2.1 ≤ dM) :
    SkelSupplyT (tcSymReal Od G₀ e) R D hz prm dM bnd
      (fun s => oddRV oddMoreW c w s (fillReq s (GP)) && gpOK s (fillReq s (GP)) && s.plainGensListed)
      (fun s => oddTests c w s (fillReq s (GP))) (fun s => fillReq s (GP)) (ZetaEnv (tOf c w) L₀) Cov := by
  refine ⟨oddDecl I.cc I.iota, Gs, hCov, hGs, hcnt, hW, fun s₀ A₀ hF hC hQ => ?_⟩
  refine ⟨tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF,
    exOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF,
    boxed_tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF, hnorm s₀ A₀ hF,
    ?_, fun L' hL' => ?_,
    extra_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF hC (hN s₀ A₀ hF) hT hv0 hvan,
    repSem_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF hC (hN s₀ A₀ hF) hT hv0 hvan
      (hnat s₀), ?_⟩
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

end Supply

end SymPlGH.Decision.Compile.Bal.OddCol
