module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsRetireRow
public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipe
public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipeValue
public import SymPlGH.Paper.Section14RecordMoveWLPContentSteps
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsAbsentSteps

/-!
# The regrouped box of a retirement in the pipeline (Lemma 14.22, proof of Lemma 14.23)

Under the hypotheses of the retirement of a closed tree (`slRetire_spec`), the regrouped box with its cups
(`slRetBox`) is in the pipeline and its record extends the record of the content (`slRetBox_pipeOK`); in particular its
program refers backwards and its expressions refer below its program (`slRetBox_wlpGood`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The regrouped box of a retirement is in the pipeline** (see the head of the file). -/
theorem slRetBox_pipeOK (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ)
    (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (cf : Option (List (ℕ × Bool)))
    {rf : Record × BVForm}
    (h : PipeOK K Kt letters bank Gen rf) (ht : t.NodesBelow rf.1.program.length) (hN : bank s N)
    (hsrc : (K.detached t rf.1.program N).src = [K.wire N])
    (hnat : NaturalVal Kt (NVal.smul (K.const (scale N)) (K.detached t rf.1.program N)))
    (hgen : Gen (NVal.smul (K.const (scale N)) (K.detached t rf.1.program N)))
    (hfit : SlCupsFit rf.1.program (slStubCups rf.1.program t₀ stubs) (K.detached t rf.1.program N).tgt)
    (hV : ∀ x ∈ V, x.1 < rf.1.program.length) (hc₀ : ∀ x ∈ t₀.clearStubs.contour, x.1 < rf.1.program.length)
    {C' : Word}
    (hTb : slCupTgt rf.1.program (slStubCups rf.1.program t₀ stubs) (K.detached t rf.1.program N).tgt =
      C' ++ WordNode.dualWord (itemsString rf.1.program V))
    (hDet : (K.detached t rf.1.program N).tgt = WordNode.dualWord (itemsString rf.1.program t₀.clearStubs.contour))
    (hU : t.isEmptyEquality = true → (K.detached t rf.1.program N).tgt = [])
    (hcf : ∀ C, cf = some C → (∀ x ∈ C, x.1 < rf.1.program.length) ∧ itemsString rf.1.program C = C') :
    PipeOK K Kt letters bank Gen (slRetBox ops scale s t t₀ N stubs V cf rf) ∧
      rf.1.Extends (slRetBox ops scale s t t₀ N stubs V cf rf).1 := by
  set ws := rf.1.program with hws
  obtain ⟨hb₁, heb, hvb, htb⟩ := slBoxOf_spec hK ops M hbl scale s t N h.backward h.below h.on h.ne ht hN hsrc hnat hgen hU
  set rb := slBoxOf ops scale s t N rf.1 with hrb
  obtain ⟨⟨mb, hmb⟩, -⟩ := id heb
  set cs := t₀.clearStubs.contour.reverse with hcs
  have hcs₁ : ∀ x ∈ cs, x.1 < rb.1.program.length := fun x hx => by
    have h1 : x.1 < rf.1.program.length := hc₀ x (List.mem_reverse.mp hx)
    rw [hmb, List.length_append]; omega
  have hcsT : (rfVal K rb).tgt = (cs.map fun x => WordNode.dualWord (crossWord rb.1.program x.1 x.2)).flatten := by
    rw [htb, hDet, dualWord_itemsString_rev]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    rw [hmb, crossWord_grow_sl _ _ (hc₀ x (List.mem_reverse.mp hx))]
  obtain ⟨hg₁, heg, htg, -⟩ := slRegroup_spec hK hdim M cs hb₁ hcs₁ hcsT
  set rbg := slRegroup cs rb with hrbg
  have heg' : rf.1.Extends rbg.1 := Record.Extends.trans' heb heg
  obtain ⟨⟨mg, hmg⟩, -⟩ := id heg'
  have hnodes := slCupsFit_nodes _ _ _ hfit
  have hfit' : SlCupsFit rbg.1.program (slStubCups ws t₀ stubs) (rfVal K rbg).tgt := by
    rw [htg, htb, hmg]; exact slCupsFit_grow _ _ _ _ hfit
  obtain ⟨hc₁, hec, htc, -⟩ := slCupChain_spec (bank := bank) hK hdim PL M ws (slStubCups ws t₀ stubs) hg₁ hfit'
  set rbc := slCupChain ws (slStubCups ws t₀ stubs) rbg with hrbc
  have hec' : rf.1.Extends rbc.1 := Record.Extends.trans' heg' hec
  obtain ⟨⟨mc, hmc⟩, -⟩ := id hec'
  have hBt : (rfVal K rbc).tgt = C' ++ WordNode.dualWord (itemsString ws V) := by
    rw [htc, htg, htb, hmg, slCupTgt_grow _ _ _ _ hnodes]; exact hTb
  have hVc : ∀ x ∈ V, x.1 < rbc.1.program.length := fun x hx => by
    have h1 : x.1 < rf.1.program.length := hV x hx
    have e : ws.length = rf.1.program.length := by rw [hws]
    rw [hmc, List.length_append]; omega
  obtain ⟨ho₁, heo, -, -⟩ := slRegroupOut_spec hK hdim M V cf hc₁ hVc fun C hC => by
    obtain ⟨hCl, hCs⟩ := hcf C hC
    have e : ws.length = rf.1.program.length := by rw [hws]
    refine ⟨fun x hx => by rw [hmc, List.length_append]; have := hCl x hx; omega, ?_⟩
    rw [hBt, hmc, itemsString_grow_sl _ _ _ hCl, itemsString_grow_sl _ _ _ hV, hCs]
  exact ⟨ho₁, Record.Extends.trans' hec' heo⟩

/-- **The record of the regrouped box of a retirement refers backwards and below its program.** -/
theorem slRetBox_wlpGood {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} {s : Bool} {t t₀ : RTree} {N : ℕ}
    {stubs : List (ℕ × ℕ × Bool)} {V : List (ℕ × Bool)} {cf : Option (List (ℕ × Bool))} {rf : Record × BVForm}
    (h : PipeOK K Kt letters bank Gen (slRetBox ops scale s t t₀ N stubs V cf rf)) :
    WlpGood (slRetBox ops scale s t t₀ N stubs V cf rf).1 :=
  ⟨h.backward, h.below⟩

/-- **The record of the retirement extends the record of the regrouped box and the program of the nodes of its
block.** -/
theorem slRetBox_ext_retire (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree)
    (N : ℕ) (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool)))
    (rf : Record × BVForm) :
    (slRetBox ops scale s t t₀ N stubs V cf rf).1.Extends (slRetire ops scale s t t₀ N stubs V nX cf rf).1 ∧
      ∃ more, (slRetire ops scale s t t₀ N stubs V nX cf rf).1.program =
        (slRetNV ops scale s t t₀ N stubs V cf rf).2 ++ more := by
  set rbo := slRetBox ops scale s t t₀ N stubs V cf rf with hrbo
  set nV := slRegroupNodes rbo.1.program V with hnV
  set V' := nV.1.map fun q => (q, true) with hV'
  set rj := slJuxtStep ops rbo.2 ({ rbo.1 with program := nV.2 }, rf.2) with hrj
  set rr := slRotItems ops V' rj with hrr
  have e₃₀ : rbo.1.Extends ({ rbo.1 with program := nV.2 } : Record) :=
    extends_program_sl rbo.1 (slRegroupNodes_grow _ _)
  have e₄ : ({ rbo.1 with program := nV.2 } : Record).Extends (slRetire ops scale s t t₀ N stubs V nX cf rf).1 := by
    show ({ rbo.1 with program := nV.2 } : Record).Extends
      (slCloseItems (nX + (slLetters rf.1.program t₀.contour - slLetters rf.1.program V)) V' rr).1
    exact slExt_trans (slJuxtStep_ext ops rbo.2 ({ rbo.1 with program := nV.2 }, rf.2)) (slExt_trans (slRotItems_extends ops V' rj)
      (slCloseItems_ext _ V' rr))
  exact ⟨slExt_trans e₃₀ e₄, e₄.program⟩

/-- **The regrouped box of a retirement extends the record of the content.** -/
theorem slRetBox_ext (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree)
    (N : ℕ) (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (cf : Option (List (ℕ × Bool)))
    (rf : Record × BVForm) : rf.1.Extends (slRetBox ops scale s t t₀ N stubs V cf rf).1 :=
  slExt_trans (slBoxOf_ext ops scale _ _ _ _) (slExt_trans (slRegroup_ext _ _)
    (slExt_trans (slCupChain_ext _ _ _) (slRegroupOut_ext _ _ _)))

/-- **The regrouped box of the retirement that closes the whole string is in the pipeline**, under the hypotheses of
`slRetire_closed_spec` on a program extending `ws`. -/
theorem slRetBox_pipeOK_closed (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ)
    (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) {rf : Record × BVForm}
    (h : PipeOK K Kt letters bank Gen rf) {ws more : WordProgram} (hws : rf.1.program = ws ++ more)
    (hB : Backward ws) (ht : t.NodesBelow ws.length) (hN : bank s N)
    (hsrc : (K.detached t ws N).src = [K.wire N])
    (hnat : NaturalVal Kt (NVal.smul (K.const (scale N)) (K.detached t ws N)))
    (hgen : Gen (NVal.smul (K.const (scale N)) (K.detached t ws N)))
    (hfit : SlCupsFit ws (slStubCups ws t₀ stubs) (K.detached t ws N).tgt)
    (hc₀ : ∀ x ∈ t₀.contour, x.1 < ws.length) (hV : ∀ x ∈ V, x.1 < ws.length)
    (hTb : slCupTgt ws (slStubCups ws t₀ stubs) (K.detached t ws N).tgt = WordNode.dualWord (itemsString ws V))
    (hc₀' : ∀ x ∈ t₀.clearStubs.contour, x.1 < ws.length)
    (hDet : (K.detached t ws N).tgt = WordNode.dualWord (itemsString ws t₀.clearStubs.contour))
    (hU : t.isEmptyEquality = true → (K.detached t ws N).tgt = []) :
    PipeOK K Kt letters bank Gen (slRetBox ops scale s t t₀ N stubs V none rf) ∧
      rf.1.Extends (slRetBox ops scale s t t₀ N stubs V none rf).1 := by
  have hlet : ∀ L : List (ℕ × Bool), (∀ x ∈ L, x.1 < ws.length) → slLetters rf.1.program L = slLetters ws L :=
    fun L hL => by unfold slLetters; rw [hws, itemsString_grow_sl _ _ L hL]
  have gV : itemsString rf.1.program V = itemsString ws V := by rw [hws]; exact itemsString_grow_sl _ _ V hV
  have hdet : K.detached t rf.1.program N = K.detached t ws N := by rw [hws]; exact hK t ws more N hB ht
  have hstub : slStubCups rf.1.program t₀ stubs = slStubCups ws t₀ stubs := by
    unfold slStubCups
    simp only
    congr 1
    funext x
    rw [hlet _ fun y hy => hc₀ y (List.mem_of_mem_drop hy)]
  have hcn := slCupsFit_nodes _ _ _ hfit
  have hfit₁ : SlCupsFit rf.1.program (slStubCups rf.1.program t₀ stubs) (K.detached t rf.1.program N).tgt := by
    rw [hstub, hdet, hws]; exact slCupsFit_grow _ _ _ _ hfit
  have hTb₁ : slCupTgt rf.1.program (slStubCups rf.1.program t₀ stubs) (K.detached t rf.1.program N).tgt =
      [] ++ WordNode.dualWord (itemsString rf.1.program V) := by
    rw [hstub, hdet, hws, slCupTgt_grow _ _ _ _ hcn, ← hws, gV]; exact hTb
  have ht₁ : t.NodesBelow rf.1.program.length := RTree.nodesBelow_le (by rw [hws]; simp) t ht
  have hVl : ∀ x ∈ V, x.1 < rf.1.program.length := fun x hx => by
    rw [hws, List.length_append]; have := hV x hx; omega
  have hgrow : ∀ L : List (ℕ × Bool), (∀ x ∈ L, x.1 < ws.length) → itemsString rf.1.program L = itemsString ws L :=
    fun L hL => by rw [hws]; exact itemsString_grow_sl _ _ L hL
  have hc₁ : ∀ x ∈ t₀.clearStubs.contour, x.1 < rf.1.program.length := fun x hx => by
    rw [hws, List.length_append]; have := hc₀' x hx; omega
  exact slRetBox_pipeOK hK hdim PL ops M hbl scale s t t₀ N stubs V none h ht₁ hN (by rw [hdet]; exact hsrc)
    (by rw [hdet]; exact hnat) (by rw [hdet]; exact hgen) hfit₁ hVl hc₁ hTb₁
    (by rw [hdet, hgrow _ hc₀']; exact hDet) (fun h => by rw [hdet]; exact hU h) (fun C hC => by cases hC)

end SymPlGH.Paper.Section14Record
