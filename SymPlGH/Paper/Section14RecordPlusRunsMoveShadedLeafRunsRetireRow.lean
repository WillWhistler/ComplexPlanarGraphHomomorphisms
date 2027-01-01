module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsMerge

/-!
# The runs of the shaded doubled leaf: the retirement of a closed tree as a row of steps (Lemma
14.39(d))

The retirement of a closed tree into a content (`slRetire`) juxtaposes the content with the regrouped box of the tree
(`slRetBox`), rotates the result by the block `V` (one item for each entry, `slRetNV`) and closes the block against its
dual (`slRetire_eq`). On a record with a program and expressions that extend those of the retirement, whose two faces
hold the content and the box and read, for a list of crossings `ps` whose nodes are the nodes of the block, the far
sides of the crossings and then `ZW`, and `ZD` and the near sides of the crossings backwards, the retirement is a row
of steps on the target items and the readings (`Record.slRetire_row`): the rotation steps by the block, then the
closings of the crossings `ps`, the content reading `ZW ZD`. Both retirements of the final digon are of this kind.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Defs

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ)
  (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool)))
  (rf : Record × BVForm)

/-- The regrouped box of a retirement, with its cups. -/
def slRetBox : Record × BVForm :=
  slRegroupOut V cf (slCupChain rf.1.program (slStubCups rf.1.program t₀ stubs)
    (slRegroup t₀.clearStubs.contour.reverse (slBoxOf ops scale s t N rf.1)))

/-- The nodes of the block of a retirement on its regrouped box, with the program that holds them. -/
def slRetNV : List ℕ × WordProgram := slRegroupNodes (slRetBox ops scale s t t₀ N stubs V cf rf).1.program V

/-- The juxtaposition of a retirement. -/
def slRetJ : Record × BVForm :=
  slJuxtStep ops (slRetBox ops scale s t t₀ N stubs V cf rf).2
    ({ (slRetBox ops scale s t t₀ N stubs V cf rf).1 with program := (slRetNV ops scale s t t₀ N stubs V cf rf).2 },
      rf.2)

/-- The letters before the block and its dual in a retirement. -/
def slRetI₀ : ℕ := nX + (slLetters rf.1.program t₀.contour - slLetters rf.1.program V)

theorem slRetire_eq : slRetire ops scale s t t₀ N stubs V nX cf rf =
    slCloseItems (slRetI₀ t₀ V nX rf) ((slRetNV ops scale s t t₀ N stubs V cf rf).1.map fun q => (q, true))
      (slRotItems ops ((slRetNV ops scale s t t₀ N stubs V cf rf).1.map fun q => (q, true))
        (slRetJ ops scale s t t₀ N stubs V cf rf)) := rfl

end Defs

section Row

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

set_option hygiene false in
local notation "BOX" => slRetBox ops scale σ t t₀ N stubs V cf rf
set_option hygiene false in
local notation "NV" => slRetNV ops scale σ t t₀ N stubs V cf rf
set_option hygiene false in
local notation "RES" => slRetire ops scale σ t t₀ N stubs V nX cf rf

/-- **A retirement as a row of steps** (see the head of the file). -/
theorem Record.slRetire_row (σ : Bool) (t t₀ : RTree) (N : ℕ) (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool))
    (nX : ℕ) (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm) {s : Record} {fB fD : ℕ}
    (hext : (RES).1.Extends s)
    (hWL : Cat.WordsListed s.program) (hOW : Cat.OldWords s.program) (hwt : s.WellTyped K)
    (hcov : s.Covered Cat K) (hF : Cat.FlatCat) (hB : Backward s.program)
    (hcB : Record.faceContent s fB = rf.2.node) (hcD : Record.faceContent s fD = (BOX).2.node)
    (hn₂ : rf.2.node < rf.1.exprs.length) (hnD : (BOX).2.node < (BOX).1.exprs.length)
    {tB tD : List Item} (hlB : s.exprLegs K (Record.faceContent s fB) = some ([], tB))
    (hlD : s.exprLegs K (Record.faceContent s fD) = some ([], tD))
    {ps : List (ℕ × ℕ)} (hps : ps.map Prod.snd = (NV).1)
    (hnVp : ∀ x ∈ ps, x.2 < (NV).2.length) (hnd : (ps.map Prod.fst).Nodup)
    (hcr : ∀ x ∈ ps, (x.1, x.2) ∈ Record.crossingItems s)
    {ZW ZD : List RItem} (hZn : ∀ x ∈ ZW ++ ZD, x.node < rf.1.program.length)
    (hZk : ∀ x ∈ ZW ++ ZD, x.key ∉ ps.map Prod.fst)
    (hi₀ : sbItemsLen rf.1.program (ZW ++ ZD) = slRetI₀ t₀ V nX rf) :
    ∃ (ssV ssC : List MgStep) (v : List Item),
      MgItemsRun Cat s (.tensor (Record.nodeTagged Cat K s (Record.faceContent s fB))
          (Record.nodeTagged Cat K s (Record.faceContent s fD))) (tB ++ tD)
        ((slFarIts ps ++ ZW) ++ (ZD ++ (slNearIts ps).reverse)) (ssV ++ ssC)
        (Record.nodeTagged Cat K s (RES).2.node) v (ZW ++ ZD) ∧
      s.exprLegs K (RES).2.node = some ([], v) ∧ (RES).2.node < (RES).1.exprs.length ∧
      (∀ st ∈ ssV, st.close = none) ∧ ssC.map MgStep.key = ps.map Prod.fst ∧
      (∀ st ∈ ssC, ∃ e ∈ ps, st.key = e.1 ∧ st.node = e.2 ∧ ∃ tt, st.close = some tt ∧
        tt.2.1 = (Cat.flatAddr s.program e.2, true) ∧ e.2 < s.program.length) := by
  set rbo := BOX with hrbo
  set nV := NV with hnV
  set rj := slRetJ ops scale σ t t₀ N stubs V cf rf with hrj
  set Vs := nV.1.map fun q => (q, true) with hVs
  set rr := slRotItems ops Vs rj with hrr
  set res := RES with hres
  set ws := rf.1.program with hws
  have hVsps : Vs = ps.map fun x => (x.2, true) := by rw [hVs, ← hps, List.map_map]; rfl
  have E₂B : rf.1.Extends rbo.1 :=
    slExt_trans (slBoxOf_ext ops scale _ _ _ _) (slExt_trans (slRegroup_ext _ _)
      (slExt_trans (slCupChain_ext _ _ _) (slRegroupOut_ext _ _ _)))
  obtain ⟨mV, hmV⟩ := slRegroupNodes_prog rbo.1.program V
  obtain ⟨J₁, J₂, J₃⟩ := slJuxtStep_expAt (Cat := Cat) (K := K) ops rbo.2
    (rf := (({ rbo.1 with program := nV.2 } : Record), rf.2))
    (show rf.2.node < rbo.1.exprs.length from lt_of_lt_of_le hn₂ E₂B.length_le) hnD
  have Ejr : rj.1.Extends rr.1 := slRotItems_extends ops Vs rj
  have hrr₃ : res = slCloseItems (slRetI₀ t₀ V nX rf) Vs rr := rfl
  obtain ⟨mB, hmB⟩ := E₂B.program
  have hnV2 : nV.2 = ws ++ (mB ++ mV) := by rw [show nV.2 = rbo.1.program ++ mV from hmV, hmB, List.append_assoc]
  obtain ⟨mj, hmj⟩ := J₁.program
  obtain ⟨mr, hmr⟩ := Ejr.program
  have hrrp : rr.1.program = nV.2 ++ (mj ++ mr) := by
    rw [hmr, show rj.1.program = nV.2 ++ mj from hmj, List.append_assoc]
  have hlen₂ : ws.length ≤ nV.2.length := by rw [hnV2, List.length_append]; omega
  set Z := ZW ++ ZD with hZ
  have hZ₀ : sbItemsLen nV.2 Z = slRetI₀ t₀ V nX rf := by
    rw [hnV2, sbItemsLen_append_prog _ hZn, hi₀]
  have hrr₁ : rr.2.node < rr.1.exprs.length :=
    (slRotItems_scratchOK (forms₀ := []) ops Vs rj (fun _ h => by cases h) (fun _ h => by cases h) J₂).2.2
  have I₃ : slOne res = Record.sbCloses nV.2 0 (slCloseList ps) (Z ++ (slNearIts ps).reverse ++ slFarIts ps ++ [])
      (slOne rr) := by
    rw [hrr₃, hVsps]
    exact slCloseItems_scratch (by simp) nV.2 (slRetI₀ t₀ V nX rf) Z hZ₀ ps [] rr (fun _ h => by cases h)
      (fun _ h => by cases h) ⟨_, hrrp⟩ hnVp hnd hZk (fun _ h => by cases h)
  obtain ⟨hn₃r, hF₃r, hfl₃r, hc₃r⟩ := slOne_facts hrr₁
  have A₃ := Record.FaceStepE.sbCloses (Cat := Cat) (K := K) nV.2 0 (slCloseList ps)
    (Z ++ (slNearIts ps).reverse ++ slFarIts ps ++ []) hn₃r (fun e he => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      show x.2 < rr.1.program.length
      rw [hrrp, List.length_append]; have := hnVp x hx; omega)
  rw [← I₃] at A₃
  have Err₃ : rr.1.Extends res.1 := ⟨A₃.ext.program, A₃.ext.exprs⟩
  have hresn : res.2.node < res.1.exprs.length := by
    have := A₃.nodes res.2 (by simp [Record.slScratch]); exact this
  have Errs : rr.1.Extends s := slExt_trans Err₃ hext
  have Ejs : rj.1.Extends s := slExt_trans Ejr Errs
  obtain ⟨xB, hxB⟩ := Record.plusAt_some hWL hOW hwt hcov hlB
  obtain ⟨xD, hxD⟩ := Record.plusAt_some hWL hOW hwt hcov hlD
  have eB := nodeTagged_of_plusAt Cat K hxB
  have eD := nodeTagged_of_plusAt Cat K hxD
  have XB : Record.ExpAt Cat K s rf.2.node xB tB := by rw [← hcB]; exact ⟨hxB, hlB⟩
  have XD : Record.ExpAt Cat K s rbo.2.node xD tD := by rw [← hcD]; exact ⟨hxD, hlD⟩
  have hJ : Record.ExpAt Cat K s rj.2.node (.tensor xB xD) (tB ++ tD) := J₃ s Ejs hwt xB tB xD tD XB XD
  obtain ⟨hn₁r, hF₁r, hfl₁r, hc₁r⟩ := slOne_facts (rf := rj) J₂
  have Irr : Record.rotItems ops 0 (Vs.map fun x => Item.node x.1 x.2) (slOne rj) = slOne rr :=
    (slRotItems_scratch ops (by simp) Vs rj (fun _ h => by cases h) (fun _ h => by cases h)).symm
  have hF₁ : List.Forall₂ (fun it a => ∃ b, it = Item.node a.node b) (Vs.map fun x => Item.node x.1 x.2)
      (slFarIts ps) := by
    rw [hVsps, List.map_map]
    unfold slFarIts
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun x _ => ⟨true, rfl⟩
  obtain ⟨ssV, x₁, t₁, run₁, hx₁, hnone₁⟩ := Record.sbRotRun ops hwt rfl (slFarIts ps)
    (ZW ++ (ZD ++ (slNearIts ps).reverse)) _ (slOne rj) _ _ hF₁
    (fun a ha => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      show x.2 < rj.1.program.length
      rw [show rj.1.program = nV.2 ++ mj from hmj, List.length_append]; have := hnVp x hx; omega)
    hn₁r hF₁r hfl₁r (by rw [Irr]; exact slOne_extends Errs) (by rw [hc₁r]; exact hJ)
  rw [Irr, hc₃r] at hx₁
  have hX₂ : ZW ++ (ZD ++ (slNearIts ps).reverse) ++ slFarIts ps =
      Z ++ (slNearIts ps).reverse ++ slFarIts ps ++ [] := by simp [hZ, List.append_assoc]
  rw [hX₂] at run₁
  obtain ⟨hmc, hsf⟩ := sbMergeCloses_nested s Z ps [] hnd hZk (fun _ h => by cases h) hcr
  have hws₂ : ∃ more, s.program = nV.2 ++ more := by
    obtain ⟨m', hm'⟩ := Errs.program; exact ⟨mj ++ mr ++ m', by rw [hm', hrrp, List.append_assoc]⟩
  have hitsX : ∀ x ∈ Z ++ (slNearIts ps).reverse ++ slFarIts ps ++ [], x.node < nV.2.length := by
    intro x hx
    simp only [List.append_nil, List.mem_append, List.mem_reverse] at hx
    rcases hx with (hx | hx) | hx
    · exact lt_of_lt_of_le (hZn x hx) hlen₂
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hnVp y hy
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hnVp y hy
  obtain ⟨ssC, x₂, v, run₂, hx₂, hkeysC, hinfoC, -⟩ := Record.sbCloseRun hwt rfl hF hB nV.2 hws₂ (slCloseList ps)
    _ _ (slOne rr) x₁ t₁ hmc (ItemsMatch.refl _) hitsX
    (fun e he => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact hnVp x hx) ⟨_, hrrp⟩ hn₃r hF₃r hfl₃r
    (by rw [← I₃]; exact slOne_extends hext) (by rw [hc₃r]; exact hx₁)
  rw [← I₃, (slOne_facts hresn).2.2.2] at hx₂
  rw [hsf] at run₂
  have ez : Record.nodeTagged Cat K s res.2.node = x₂ := nodeTagged_of_plusAt Cat K hx₂.1
  refine ⟨ssV, ssC, v, ?_, hx₂.2, hresn, hnone₁, ?_, ?_⟩
  · rw [eB, eD, ez]
    have run₁' : MgItemsRun Cat s (.tensor xB xD) (tB ++ tD) ((slFarIts ps ++ ZW) ++ (ZD ++ (slNearIts ps).reverse))
        ssV x₁ t₁ (Z ++ (slNearIts ps).reverse ++ slFarIts ps ++ []) := by
      simpa [List.append_assoc] using run₁
    have run₂' : MgItemsRun Cat s x₁ t₁ (Z ++ (slNearIts ps).reverse ++ slFarIts ps ++ []) ssC x₂ v (ZW ++ ZD) := by
      simpa [hZ] using run₂
    exact run₁'.append run₂'
  · rw [hkeysC]; simp [slCloseList]
  · intro st hst
    obtain ⟨e, he, h1, h2, tt, h3, p₀, h4, h5, h6⟩ := hinfoC st hst
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    rcases h6 with ⟨rfl, -⟩ | ⟨h7, -⟩
    · exact ⟨x, hx, h1, h2, tt, h3, h4, h5⟩
    · cases h7

end Row

end SymPlGH.Paper.Section14Record
