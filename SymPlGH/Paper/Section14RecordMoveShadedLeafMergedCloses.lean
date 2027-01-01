module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafMergedSum

/-!
# The closings of the removed crossings of the hub, by value (Lemma 14.9(b), proof of Lemma 14.23)

The closings of the removed crossings (`slStubCloses`) give the node whose value is the value of the content with the
two sides of each removed crossing closed in turn (`slStubVal`), on any record whose program refers backwards with
listed nonempty words, whatever the strings before the sides read (`slStubCloses_value`): each closing is placed at
the number of letters of the items before the key, and only these numbers enter the value. On the record of the run,
the content of `W` through the pipeline is in the pipeline (`SlAt.rf₄_pipe`), so the closings of the merged reading
before the normal forms have the value of `slStubVal` on the program of the normal forms (`SlAt.cl_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {K : RecordKit} {letters : List ℕ}

/-- The letters of a string of nodes with passages are those of the words of the nodes. -/
theorem itemsString_length_nodes (ws : WordProgram) :
    ∀ l : List (ℕ × Bool), (itemsString ws l).length = (l.map fun x => (ws.word x.1).length).sum
  | [] => rfl
  | x :: l => by
    have ih := itemsString_length_nodes ws l
    simp only [itemsString, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    congr 1
    unfold crossWord
    split
    · exact length_dualWord' _
    · rfl

/-- **The closings of the removed crossings read the passages of the items only through their nodes.** -/
theorem slStubVal_flag_congr (dim : ℕ → ℕ) (ws : WordProgram) (fl fl' : RItem → ℕ × Bool)
    (hfl : ∀ it, (fl it).1 = (fl' it).1) :
    ∀ (cs : List (ℕ × ℕ × Bool)) (its : List RItem) (V : NVal),
      slStubVal dim ws fl cs its V = slStubVal dim ws fl' cs its V
  | [], _, _ => rfl
  | (key, p, inv) :: rest, its, V => by
    simp only [slStubVal]
    have : (itemsString ws (slBefore fl key its)).length = (itemsString ws (slBefore fl' key its)).length := by
      rw [itemsString_length_nodes, itemsString_length_nodes]
      unfold slBefore
      simp only [List.map_map, Function.comp_def, hfl]
    rw [this]
    exact slStubVal_flag_congr dim ws fl fl' hfl rest _ _

/-- **The closings of the removed crossings, by value**: on a record whose program refers backwards with listed
nonempty words, with the node of the form among its nodes and the nodes of the crossings and of the items on the
program, the closings give the node with the value `slStubVal`, the reading without the items of the closed
crossings, and an extension of the program. -/
theorem slStubCloses_value (hK : K.DetachedLocal) :
    ∀ (cs : List (ℕ × ℕ × Bool)) (its : List RItem) {rf : Record × BVForm}, Backward rf.1.program →
      (∀ e ∈ rf.1.exprs, e.NodesBelow rf.1.program.length) →
      (∀ p < rf.1.program.length, MagicBlocks.OnWord letters (rf.1.program.word p)) →
      (∀ p < rf.1.program.length, rf.1.program.word p ≠ []) → rf.2.node < rf.1.exprs.length →
      (∀ c ∈ cs, c.2.1 < rf.1.program.length) → (∀ it ∈ its, (rf.1.slItemFlag it).1 < rf.1.program.length) →
      nodeValue K (slStubCloses cs its rf).1 (slStubCloses cs its rf).2.1.node =
          slStubVal K.A.dim rf.1.program rf.1.slItemFlag cs its (rfVal K rf) ∧
        (slStubCloses cs its rf).2.2 = its.filter (fun it => decide (it.key ∉ cs.map Prod.fst)) ∧
        ∃ more, (slStubCloses cs its rf).1.program = rf.1.program ++ more
  | [], its, rf, _, _, _, _, _, _, _ => ⟨rfl, by simp [slStubCloses], [], by simp [slStubCloses]⟩
  | (key, p, inv) :: rest, its, rf, hB, hbel, hon, hne, hn, hcs, hits => by
    obtain ⟨qB, qbelow, qon, qne, qlt, qw, ⟨more, hmore⟩, qv⟩ :=
      slNear_spec (letters := letters) hK hB hbel hon hne (hcs _ List.mem_cons_self) inv
    set q := slNearNode rf.1.program p inv with hq
    set r₁ : Record := { rf.1 with program := q.2 } with hr₁
    set fl := rf.1.slItemFlag with hfl
    set i := slLetters rf.1.program ((its.takeWhile fun it => decide (it.key ≠ key)).map fun it =>
      ({ rf.1 with program := rf.1.program } : Record).slItemFlag it) with hi
    set rf₂ := closeStep i q.1 (r₁, rf.2) with hrf₂
    have hp₂ : rf₂.1.program = q.2 := by
      show (r₁.pushExprs _).program = _
      rw [Record.pushExprs_program]
    have hex₂ : rf₂.1.exprs = rf.1.exprs ++ [.close rf.2.map i q.1, .close rf.2.node i q.1] := by
      show (r₁.pushExprs _).exprs = _
      rw [Record.pushExprs_exprs]
    have hfl₂ : rf₂.1.slItemFlag = fl := by
      show (r₁.pushExprs _).slItemFlag = _
      rw [Record.slItemFlag_pushExprs]; rfl
    have hlen : rf.1.program.length ≤ q.2.length := by rw [hmore, List.length_append]; omega
    have e₂ : nodeValue K rf₂.1 rf₂.2.node =
        NVal.closeOut K.A.dim i (crossWord rf.1.program p inv).length (nodeValue K rf.1 rf.2.node) := by
      have l : r₁.exprs.length + 1 = (r₁.pushExpr (.close rf.2.map i q.1)).exprs.length := by
        simp [Record.pushExpr]
      show nodeValue K ((r₁.pushExpr (.close rf.2.map i q.1)).pushExpr (.close rf.2.node i q.1))
        (r₁.exprs.length + 1) = _
      rw [l, nodeValue_pushExpr_last]
      show NVal.closeOut K.A.dim i (q.2.word q.1).length
        (nodeValue K (r₁.pushExpr (.close rf.2.map i q.1)) rf.2.node) = _
      rw [nodeValue_pushExpr_lt K r₁ _ hn, qw, length_dualWord']
      exact congrArg _ (qv rf.2.node)
    have hits₂ : ∀ it ∈ its.filter (fun it => decide (it.key ≠ key)),
        (rf₂.1.slItemFlag it).1 < rf₂.1.program.length := by
      intro it hit
      rw [hfl₂, hp₂]
      exact lt_of_lt_of_le (hits it (List.mem_of_mem_filter hit)) hlen
    obtain ⟨hv₃, hits₃, more₃, hm₃⟩ := slStubCloses_value hK rest _ (rf := rf₂) (by rw [hp₂]; exact qB)
      (by
        intro e he
        rw [hp₂]
        rw [hex₂] at he
        rcases List.mem_append.mp he with he | he
        · exact qbelow e he
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> exact qlt)
      (by rw [hp₂]; exact qon) (by rw [hp₂]; exact qne)
      (by show rf.1.exprs.length + 1 < rf₂.1.exprs.length; rw [hex₂]; simp)
      (fun c hc => by rw [hp₂]; exact lt_of_lt_of_le (hcs c (List.mem_cons_of_mem _ hc)) hlen) hits₂
    simp only [slStubCloses]
    refine ⟨?_, ?_, more ++ more₃, ?_⟩
    · rw [hv₃, hfl₂, hp₂, hmore, slStubVal_grow _ _ _ _ rest _ _ (fun c hc => hcs c (List.mem_cons_of_mem _ hc))
        (fun it hit => hits it (List.mem_of_mem_filter hit))]
      show slStubVal K.A.dim rf.1.program fl rest _ (nodeValue K rf₂.1 rf₂.2.node) = _
      rw [e₂]
      rfl
    · rw [hits₃, List.filter_filter]
      congr 1
      funext it
      by_cases h1 : it.key = key <;> simp [h1]
    · rw [hm₃, hp₂, hmore, List.append_assoc]

namespace SlAt

variable {Kt : OpenKit} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- **The content of `W` through the pipeline is in the pipeline**, away from the final digon, on an extension of the
program of the normal forms. -/
theorem rf₄_pipe (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (M : MapClosure K.A.dim letters (kgen K))
    (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters) {test : Bool × RTree × WordProgram → Option ℕ}
    {scale : ℕ → ℕ} (hBF : DetachedBoxForm K Kt letters decs test scale)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false) {N : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hcp : ClosedPlane Kt letters decs PM) :
    PipeOK K Kt letters (kbank K) (kgen K) (r.slRf₄ ops scale d N) ∧
      ∃ more, (r.slRf₄ ops scale d N).1.program = r.slProgram d ++ more := by
  have hdim : K.A.dim = Kt.dim := h.den.1
  have hrun := h.run
  have hs := h.stageInv
  have hFS := slFaceShape_of_denotes h.den h.uinv hrun h.applies hf
  obtain ⟨T, hT₁, hT₂⟩ := h.W_split laws hcp hf
  obtain ⟨ht, hbank, hsrc, hnat, hgen, hitems, htgt, hl, hDet, hU⟩ := h.leaf_box laws hBF hN
  obtain ⟨ht₀, hc₀, hc₀', hk, hmine⟩ := h.tu₀_facts
  obtain ⟨hfit, hTb, hC⟩ := h.leaf_cups
  have hcf := Record.sl_cfineString hrun d
  obtain ⟨B, hB₁, hB₂⟩ := h.blockCoarse laws hcp hf
  have hfW : r.slW d ∈ r.faces := hFS.W_mem
  have hfr : ∀ it ∈ Record.faceReading (r.slW d), it ∈ r.allItems := fun it hit =>
    List.mem_flatMap.mpr ⟨_, hfW, by
      unfold Record.faceReading at hit
      obtain ⟨l, hl', hil⟩ := List.mem_flatten.mp hit
      exact List.mem_flatten.mpr ⟨l, List.mem_reverse.mp hl', hil⟩⟩
  have hTY : ∀ it, it ∈ T ++ r.slY₀ d → it ∈ r.allItems := fun it hit => hfr it (by
    rw [hT₁]; rcases List.mem_append.mp hit with h' | h'
    · exact List.mem_append_right _ h'
    · exact List.mem_append_left _ h')
  have hmem : ∀ it ∈ r.slRho d ++ r.slA d ++ r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slY₀ d, it ∈ r.allItems := by
    intro it hit
    simp only [List.mem_append] at hit
    rcases hit with ((((h' | h') | h') | h') | h') | h' <;>
      first
      | exact hTY it (List.mem_append_right _ h')
      | exact hTY it (by rw [hT₂]; simp [h'])
  have hd0 := h.dart
  subst hd0
  obtain ⟨Z, hT₀, hZ, hnodes⟩ := sl_W_tgt_of hK hrun hs hmem hfW hT₁ hT₂
  obtain ⟨h₀, -⟩ := sl_pipe_start (letters := letters) hK hrun h.forms h.on (e y).val hfW
  set ws := r.slProgram (e y).val with hwsd
  have hcw : ∀ l : List RItem, (l.map r.slItemFlag).flatMap (fun x => crossWord ws x.1 x.2) =
      (l.map fun it => crossWord ws (r.slItemFlag it).1 (r.slItemFlag it).2).flatten := by
    intro l; rw [List.flatMap_def, List.map_map]; rfl
  have hVs : itemsString ws (r.slV (e y).val) =
      itemsString ws ((r.slSegU (e y).val ++ r.slBs (e y).val).map r.slItemFlag) := by
    unfold itemsString
    rw [hcw, ← hB₁, List.flatMap_def, ← hB₂, List.flatten_flatten]
  have hZ' : Z ++ itemsString ws ((r.slY₀ (e y).val).map r.slItemFlag) =
      itemsString ws ((r.slA (e y).val).map r.slItemFlag) ++ itemsString ws (r.slV (e y).val) ++
        itemsString ws ((r.slSegR (e y).val).map r.slItemFlag) ++
        itemsString ws ((r.slRho (e y).val).map r.slItemFlag) := by
    rw [hVs]; exact hZ
  have hnodes' : ∀ x ∈ (r.slY₀ (e y).val).map r.slItemFlag ++ (r.slA (e y).val).map r.slItemFlag ++
      (r.slSegR (e y).val).map r.slItemFlag ++ (r.slRho (e y).val).map r.slItemFlag ++ r.slV (e y).val,
      x.1 < ws.length := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hnodes x (List.mem_append_left _ hx)
    · exact hc₀ x (List.mem_of_mem_take hx)
  have htgtD : (K.detached (r.slLeafTree (e y).val) ws N).tgt =
      WordNode.dualWord (itemsString ws (r.slLeafTree (e y).val).contour) := by
    rw [htgt, itemsWord_dual_contour]
  have hDet' : (K.detached (r.slLeafTree (e y).val) ws N).tgt =
      WordNode.dualWord (itemsString ws (r.slTu₀ (e y).val).clearStubs.contour) := htgt.trans hDet
  have hU' : (r.slLeafTree (e y).val).isEmptyEquality = true → (K.detached (r.slLeafTree (e y).val) ws N).tgt = [] :=
    fun hu => by rw [hDet', hU hu]; rfl
  obtain ⟨more, hmore⟩ := Record.slProgram_extends hrun (e y).val
  have hlow : ∀ l : List RItem, (∀ it ∈ l, it ∈ r.allItems) →
      itemsString ws (l.map r.slItemFlag) = itemsString r.program (l.map r.slItemFlag) := by
    intro l hl'
    rw [hwsd, hmore]
    refine itemsString_grow_sl _ _ _ fun x hx => ?_
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    rw [Record.slItemFlag_node]
    exact sl_node_lt_of_allItems hrun (hl' it hit)
  have hnX : r.slNX (e y).val = (itemsString ws ((r.slSegR (e y).val).map r.slItemFlag) ++
      itemsString ws ((r.slRho (e y).val).map r.slItemFlag) ++
      itemsString ws ((r.slA (e y).val).map r.slItemFlag)).length := by
    unfold Record.slNX slLetters
    rw [← hlow _ (fun it hit => hmem it (by simp at hit ⊢; tauto))]
    simp only [List.map_append, itemsString_append', List.length_append]
  have key := sl_chain_nonfinal hK hdim PL ops M hbl scale (r.graph.slSide (e y).val) (r.slLeafTree (e y).val)
    (r.slTu₀ (e y).val) N (r.slStubs (e y).val) h₀ rfl ((r.slY₀ (e y).val).map r.slItemFlag)
    ((r.slA (e y).val).map r.slItemFlag) ((r.slSegR (e y).val).map r.slItemFlag)
    ((r.slRho (e y).val).map r.slItemFlag) (r.slV (e y).val) hnodes' hT₀ hZ' ht hbank hsrc hnat hgen
    (by rw [htgtD]; exact hfit) hc₀ hC (by rw [htgtD]; exact hTb) hc₀' hDet' hU' (some (r.slCfine (e y).val))
    (fun C hC' => by cases hC'; exact hcf)
  obtain ⟨hpipe, hext, -, -⟩ := key
  have hrf₄ : r.slRf₄ ops scale (e y).val N = slRotItems ops ((r.slSegR (e y).val).map r.slItemFlag)
      (slRetire ops scale (r.graph.slSide (e y).val) (r.slLeafTree (e y).val) (r.slTu₀ (e y).val) N
        (r.slStubs (e y).val) (r.slV (e y).val)
        (itemsString ws ((r.slSegR (e y).val).map r.slItemFlag) ++ itemsString ws ((r.slRho (e y).val).map r.slItemFlag) ++
          itemsString ws ((r.slA (e y).val).map r.slItemFlag)).length (some (r.slCfine (e y).val))
        (slRotItems ops ((r.slA (e y).val).map r.slItemFlag)
          (slRotItems ops ((r.slY₀ (e y).val).map r.slItemFlag) (r.slRf₀ (e y).val)))) := by
    unfold Record.slRf₄ Record.slRf₃ Record.slRf₂
    rw [hnX]
  rw [hrf₄]
  exact ⟨hpipe, hext.1⟩

/-- **The closings of the merged reading before the normal forms, by value**: away from the final digon, the node of
the closings has the value of the content of `W` through the pipeline with the sides of the removed crossings of the
hub closed in turn, on the program of the normal forms; the reading left is the reading without the items of the
closed crossings; the program extends that of the normal forms. -/
theorem cl_value (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (M : MapClosure K.A.dim letters (kgen K))
    (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters) {test : Bool × RTree × WordProgram → Option ℕ}
    {scale : ℕ → ℕ} (hBF : DetachedBoxForm K Kt letters decs test scale)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false) {N : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hcp : ClosedPlane Kt letters decs PM) :
    nodeValue K (r.slCl ops scale d N).1 (r.slCl ops scale d N).2.1.node =
        slStubVal K.A.dim (r.slProgram d) r.slItemFlag (r.slStubsH d) (r.slReading₀ d)
          (rfVal K (r.slRf₄ ops scale d N)) ∧
      (r.slCl ops scale d N).2.2 =
        (r.slReading₀ d).filter (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) ∧
      ∃ more, (r.slCl ops scale d N).1.program = r.slProgram d ++ more := by
  obtain ⟨hp, more, hmore⟩ := h.rf₄_pipe laws hK PL ops M hbl hBF hf hN hcp
  have hrun := h.run
  have hFS := slFaceShape_of_denotes h.den h.uinv hrun h.applies hf
  obtain ⟨T, hT₁, hT₂⟩ := h.W_split laws hcp hf
  have hentry : ∀ l ∈ r.slEn d, ∀ x ∈ l, x ∈ r.allItems := by
    intro l hl x hx
    exact List.mem_flatMap.mpr ⟨_, hFS.W_mem, List.mem_flatten.mpr ⟨l, List.mem_rotate.mp hl, hx⟩⟩
  have hall : ∀ it ∈ r.slRho d ++ r.slSegR d, it ∈ r.allItems := by
    have h3 := Record.sl_en_length hrun d hFS
    intro it hit
    rcases List.mem_append.mp hit with h' | h'
    · unfold Record.slRho at h'
      obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp h'
      exact hentry l (List.mem_of_mem_take (List.mem_reverse.mp hl)) it hx
    · unfold Record.slSegR at h'
      exact hentry _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _) it
        (List.mem_of_mem_drop h')
  have hrd := Record.sl_reading₀_nodes hrun d hFS hall
  have hst := Record.sl_stubsH_lt hrun d
  have hlen : (r.slProgram d).length ≤ (r.slRf₄ ops scale d N).1.program.length := by
    rw [hmore, List.length_append]; omega
  obtain ⟨hv, hrd', more', hm'⟩ := slStubCloses_value (letters := letters) hK (r.slStubsH d) (r.slReading₀ d)
    hp.backward hp.below hp.on hp.ne hp.sound.1
    (fun c hc => lt_of_lt_of_le (hst c hc) hlen)
    (fun it hit => by rw [Record.slItemFlag_node]; exact lt_of_lt_of_le (hrd it hit).1 hlen)
  refine ⟨?_, hrd', more ++ more', ?_⟩
  · unfold Record.slCl
    rw [hv, hmore, slStubVal_grow _ _ _ _ _ _ _ hst
      (fun it hit => by rw [Record.slItemFlag_node]; exact (hrd it hit).1)]
    exact slStubVal_flag_congr _ _ _ _ (fun it => by rw [Record.slItemFlag_node, Record.slItemFlag_node]) _ _ _
  · unfold Record.slCl
    rw [hm', hmore, List.append_assoc]

end SlAt

end SymPlGH.Paper.Section14Record
