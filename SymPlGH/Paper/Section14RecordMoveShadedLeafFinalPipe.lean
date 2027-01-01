module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafValueZero

/-!
# The content of `W` in the final digon, on the record (Lemma 14.9(b), proof of Lemma 14.23)

In the final digon, read at its tip on the shore `R`, the face `W` has no rest: the content of `W` rotated by the
items after `L d` and by `A`, with the closed tree of the leaf retired against the block `V`, reads at `S_h a c` the
sum over the indices `u` of the dual of the block of the content of `W` at the rotation of `a u^r S_h` times the box of
the leaf with its cups at `c u` (`SlAt.rf₃_value_final`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

namespace SlAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- **The content of `W` with the closed tree of the leaf retired**, in the final digon with the tip on the shore
`R`: it reads `S_h`, `A` and the dual of the contour after the block, and at `ρ a c` (labels of `S_h`, `A` and of the
dual of the contour after the block) the sum over the indices `u` of the dual of the block of the content of `W` at
the rotation of `a u^r ρ` by `|Z|` times the box of the leaf with its cups at `c u`. -/
theorem rf₃_value_final (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (M : MapClosure K.A.dim letters (kgen K))
    (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters) {test : Bool × RTree × WordProgram → Option ℕ}
    {scale : ℕ → ℕ} (hBF : DetachedBoxForm K Kt letters decs test scale)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hfin : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true) {N : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) :
    ∃ Z : Word, (rfVal K (r.slRf₀ d)).tgt = itemsString (r.slProgram d) ((r.slY₀ d).map r.slItemFlag) ++ Z ∧
      Z ++ itemsString (r.slProgram d) ((r.slY₀ d).map r.slItemFlag) =
        itemsString (r.slProgram d) ((r.slA d).map r.slItemFlag) ++ itemsString (r.slProgram d) (r.slV d) ++
          itemsString (r.slProgram d) ((r.slSegR d).map r.slItemFlag) ∧
      PipeOK K Kt letters (kbank K) (kgen K) (r.slRf₃ ops scale d N) ∧
      (r.slRf₀ d).1.Extends (r.slRf₃ ops scale d N).1 ∧
      (rfVal K (r.slRf₃ ops scale d N)).tgt =
        itemsString (r.slProgram d) ((r.slSegR d).map r.slItemFlag) ++
          itemsString (r.slProgram d) ((r.slA d).map r.slItemFlag) ++
          WordNode.dualWord (itemsString (r.slProgram d) ((r.slTu₀ d).contour.drop (r.slCntU d))) ∧
      ∀ ρl al cl : List ℕ, ρl.length = (itemsString (r.slProgram d) ((r.slSegR d).map r.slItemFlag)).length →
        al.length = (itemsString (r.slProgram d) ((r.slA d).map r.slItemFlag)).length →
        cl.length = (WordNode.dualWord (itemsString (r.slProgram d)
          ((r.slTu₀ d).contour.drop (r.slCntU d)))).length →
        Valid K.A.dim (WordNode.dualWord (itemsString (r.slProgram d)
          ((r.slTu₀ d).contour.drop (r.slCntU d)))) cl →
        (rfVal K (r.slRf₃ ops scale d N)).f (ρl ++ al ++ cl) [] =
          sumOver K.A.dim (WordNode.dualWord (itemsString (r.slProgram d) (r.slV d))) fun u =>
            (rfVal K (r.slRf₀ d)).f ((al ++ u.reverse ++ ρl).rotate Z.length) [] *
              (slCupVal K.A.dim (r.slProgram d) (slStubCups (r.slProgram d) (r.slTu₀ d) (r.slStubs d))
                (slBoxOfVal K ops scale (r.slLeafTree d) (r.slProgram d) N)).f (cl ++ u) [] := by
  have hdim : K.A.dim = Kt.dim := h.den.1
  have hrun := h.run
  have hs := h.stageInv
  obtain ⟨dat, hWd⟩ := h.digon_case hfin hside
  obtain ⟨ht, hbank, hsrc, hnat, hgen, hitems, htgt, hl, hDet, hU⟩ := h.leaf_box laws hBF hN
  obtain ⟨ht₀, hc₀, hc₀', hk, hmine⟩ := h.tu₀_facts
  obtain ⟨hfit, hTb, hC⟩ := h.leaf_cups
  have hcf := Record.sl_cfineString hrun d
  have hd0 := h.dart
  subst hd0
  obtain ⟨-, p2, -, hrho, -, -, -, hmem, hfW, T, hT₁, hT₂⟩ :=
    sl_W_core_digon h.den h.uinv hrun hs h.pieces h.spot h.black h.move h.away h.valid dat hWd
  obtain ⟨B, hB₁, hB₂⟩ := sl_blockCoarse h.den h.uinv hrun hs h.move h.black h.applies h.valid p2
    (fun it hit => hmem it (by simp [hit]))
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
  rw [hrho] at hZ hnodes
  have hZ' : Z ++ itemsString ws ((r.slY₀ (e y).val).map r.slItemFlag) =
      itemsString ws ((r.slA (e y).val).map r.slItemFlag) ++ itemsString ws (r.slV (e y).val) ++
        itemsString ws ([] : List (ℕ × Bool)) ++ itemsString ws ((r.slSegR (e y).val).map r.slItemFlag) := by
    rw [hVs, hZ]
    simp [itemsString, List.append_assoc]
  have hnodes' : ∀ x ∈ (r.slY₀ (e y).val).map r.slItemFlag ++ (r.slA (e y).val).map r.slItemFlag ++
      ([] : List (ℕ × Bool)) ++ (r.slSegR (e y).val).map r.slItemFlag ++ r.slV (e y).val, x.1 < ws.length := by
    intro x hx
    simp only [List.append_nil] at hx
    rcases List.mem_append.mp hx with hx | hx
    · refine hnodes x ?_
      simp only [List.map_nil, List.append_nil, List.mem_append] at hx ⊢
      tauto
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
  have hnX : r.slNX (e y).val = (itemsString ws ([] : List (ℕ × Bool)) ++
      itemsString ws ((r.slSegR (e y).val).map r.slItemFlag) ++
      itemsString ws ((r.slA (e y).val).map r.slItemFlag)).length := by
    have hRA : ∀ it ∈ r.slSegR (e y).val ++ r.slA (e y).val, it ∈ r.allItems := fun it hit => by
      rcases List.mem_append.mp hit with h' | h'
      · exact hmem it (by simp [h'])
      · exact hmem it (by simp [h'])
    unfold Record.slNX slLetters
    rw [hrho, List.append_nil, ← hlow _ hRA, List.map_append, itemsString_append']
    simp [itemsString]
  have key := sl_chain_nonfinal hK hdim PL ops M hbl scale (r.graph.slSide (e y).val) (r.slLeafTree (e y).val)
    (r.slTu₀ (e y).val) N (r.slStubs (e y).val) h₀ rfl ((r.slY₀ (e y).val).map r.slItemFlag)
    ((r.slA (e y).val).map r.slItemFlag) [] ((r.slSegR (e y).val).map r.slItemFlag) (r.slV (e y).val) hnodes'
    hT₀ hZ' ht hbank hsrc hnat hgen (by rw [htgtD]; exact hfit) hc₀ hC (by rw [htgtD]; exact hTb) hc₀' hDet' hU'
    (some (r.slCfine (e y).val)) (fun C hC' => by cases hC'; exact hcf)
  obtain ⟨hok, hext, htg, hval⟩ := key
  have hrf₃ : r.slRf₃ ops scale (e y).val N = slRotItems ops []
      (slRetire ops scale (r.graph.slSide (e y).val) (r.slLeafTree (e y).val) (r.slTu₀ (e y).val) N
        (r.slStubs (e y).val) (r.slV (e y).val)
        (itemsString ws ([] : List (ℕ × Bool)) ++ itemsString ws ((r.slSegR (e y).val).map r.slItemFlag) ++
          itemsString ws ((r.slA (e y).val).map r.slItemFlag)).length (some (r.slCfine (e y).val))
        (slRotItems ops ((r.slA (e y).val).map r.slItemFlag)
          (slRotItems ops ((r.slY₀ (e y).val).map r.slItemFlag) (r.slRf₀ (e y).val)))) := by
    unfold Record.slRf₃ Record.slRf₂
    rw [hnX]
    rfl
  refine ⟨Z, hT₀, ?_, by rw [hrf₃]; exact hok, by rw [hrf₃]; exact hext, ?_, fun ρl al cl h₁ h₂ h₃ hv => ?_⟩
  · rw [hVs, hZ]; simp [itemsString, List.append_assoc]
  · rw [hrf₃]; refine htg.trans ?_; simp [itemsString]
  · rw [hrf₃]
    have := hval ρl al cl [] h₁ h₂ h₃ (by simp [itemsString]) hv
    simp only [List.append_nil] at this
    exact this

/-- **The cups of the removed crossings of the closed tree of the hub** fit the box of its normal form, and the
string after them is the dual of the whole contour, in the final digon with the tip on the shore `R`. -/
theorem hub_cups (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hfin : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true) :
    SlCupsFit (r.slProgram d) (slStubCups (r.slProgram d) (r.slTh₀ d) (r.slStubs d))
        (WordNode.dualWord (itemsString (r.slProgram d) (r.slHubTree d).contour)) ∧
      slCupTgt (r.slProgram d) (slStubCups (r.slProgram d) (r.slTh₀ d) (r.slStubs d))
          (WordNode.dualWord (itemsString (r.slProgram d) (r.slHubTree d).contour)) =
        WordNode.dualWord (itemsString (r.slProgram d) (r.slTh₀ d).contour) := by
  have hrun := h.run
  obtain ⟨-, -, -, hkn, hst⟩ := h.th₀_facts hfin hside
  have hd0 := h.dart
  subst hd0
  obtain ⟨he1, -⟩ := SLCase.Valid.e₁_enum h.valid h.den h.uinv h.applies
  obtain ⟨hxo, -⟩ := sl_end_readoutOk h.den h.uinv hrun h.applies he1 (SLCase.Valid.shoreX h.valid)
  set d := (e y).val with hdd
  have hth : r.slTh₀ d = r.slTx d := Record.slTh₀_side_true r d hside hfin
  have hVC : (r.slTh₀ d).contour = (r.slTh₀ d).contour ++ [] := (List.append_nil _).symm
  set σ : WordProgram × ℕ := ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) with hσ
  have hlt : r.slHubTree d = ((r.slTx d).norm σ).1 := by unfold Record.slHubTree; rw [hside]; rfl
  have hlt' : r.slHubTree d = (r.slParts d).nx.1 := by unfold Record.slHubTree; rw [hside]; rfl
  have hpre := Record.sl_pre_x hrun d
  have hBσ := (Record.sb_sLL_spec hrun d).2.1
  obtain ⟨m, hm⟩ := (Record.sl_norm_y hrun d Kt false).grow
  have hws : r.slProgram d = ((r.slTx d).norm σ).2.1.1 ++ m := by unfold Record.slProgram; rw [hm]; rfl
  obtain ⟨mr, hmr⟩ := sl_program_ext hrun d
  set nm' := normNaming ((r.slTx d).norm σ).2.2 nm with hnm'
  have hrwu : ((r.slTx d).norm σ).1.ReadoutWords (Kt.strand false) (((r.slTx d).norm σ).2.1.1 ++ m) nm' := by
    rw [← hws, ← hlt, hlt']
    exact RTree.readoutWords_of_ok nm' _ (Record.sl_readoutOk_x hrun d (Kt.strand false) hxo)
  have hrw₀ : (r.slTx d).ReadoutWords (Kt.strand false) (((r.slTx d).norm σ).2.1.1 ++ m) nm' := by
    rw [← hws, hmr]; exact readoutWords_ext hrun.backward nm' hxo
  rw [hth] at hkn hst hVC ⊢
  have key := sl_stubCups_fit_tgt (Kt := Kt) false hBσ hpre.1 hpre.2.1 hpre.2.2 hkn nm m nm' (fun κ _ => rfl)
    hrw₀ hrwu (r.slStubs d) hst (r.slTx d).contour [] hVC
  simp only [← hws, ← hlt] at key
  obtain ⟨k₁, k₂, -⟩ := key
  refine ⟨k₁, ?_⟩
  rw [k₂]
  rfl

/-- **The content of the one face after the final digon** (Lemma 14.22 on records): the content of `W` with the
closed tree of the leaf retired, retired against the whole contour of the closed tree of the hub, is the sum over the
indices `u` of the dual of that contour of the content before at `u^r` times the box of the hub with its cups at `u`. -/
theorem rf₄F_value (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (M : MapClosure K.A.dim letters (kgen K))
    (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters) {test : Bool × RTree × WordProgram → Option ℕ}
    {scale : ℕ → ℕ} (hBF : DetachedBoxForm K Kt letters decs test scale)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hfin : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true) {N N' : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N') :
    (rfVal K (r.slRf₃ ops scale d N)).tgt = itemsString (r.slProgram d) (r.slTh₀ d).contour ∧
    (rfVal K (r.slRf₄F ops scale d N N')).f [] [] =
      sumOver K.A.dim (WordNode.dualWord (itemsString (r.slProgram d) (r.slTh₀ d).contour)) fun u =>
        (rfVal K (r.slRf₃ ops scale d N)).f u.reverse [] *
          (slCupVal K.A.dim (r.slProgram d) (slStubCups (r.slProgram d) (r.slTh₀ d) (r.slStubs d))
            (slBoxOfVal K ops scale (r.slHubTree d) (r.slProgram d) N')).f u [] := by
  have hdim : K.A.dim = Kt.dim := h.den.1
  have hrun := h.run
  have hs := h.stageInv
  obtain ⟨-, -, -, hok, hext, htg, -⟩ := h.rf₃_value_final laws hK PL ops M hbl hBF hfin hside hN
  obtain ⟨hth, hbank', hsrc', hnat', hgen', -, htgt', -, hDet', hU'⟩ := h.hub_box laws hBF hfin hside hN'
  obtain ⟨-, hh₀, hh₀', -, -⟩ := h.th₀_facts hfin hside
  obtain ⟨hfit, hTb⟩ := h.hub_cups hfin hside
  have hcf := Record.sl_cfineString hrun d
  obtain ⟨dat, hWd⟩ := h.digon_case hfin hside
  have hd0 := h.dart
  subst hd0
  obtain ⟨-, -, p3, hrho, -, -, -, hmem, -⟩ :=
    sl_W_core_digon h.den h.uinv hrun hs h.pieces h.spot h.black h.move h.away h.valid dat hWd
  obtain ⟨-, B, hB₁, hB₂⟩ := sl_digonCoarse h.den h.uinv hrun hs h.move h.black h.applies h.valid hfin hrho p3
    (fun it hit => hmem it (by simp [hit]))
  set ws := r.slProgram (e y).val with hwsd
  have hcw : ∀ l : List RItem, (l.map r.slItemFlag).flatMap (fun x => crossWord ws x.1 x.2) =
      (l.map fun it => crossWord ws (r.slItemFlag it).1 (r.slItemFlag it).2).flatten := by
    intro l; rw [List.flatMap_def, List.map_map]; rfl
  have hT : (rfVal K (r.slRf₃ ops scale (e y).val N)).tgt = itemsString ws (r.slTh₀ (e y).val).contour := by
    rw [htg]
    have e₁ : itemsString ws (r.slTh₀ (e y).val).contour =
        ((r.slSegR (e y).val ++ r.slA (e y).val).map fun it =>
          crossWord ws (r.slItemFlag it).1 (r.slItemFlag it).2).flatten ++ itemsString ws (r.slCfine (e y).val) := by
      unfold itemsString
      rw [List.flatMap_def, ← hB₂, ← List.flatten_flatten, hB₁, List.flatten_append, List.flatMap_def]
    rw [e₁, hcf.2, List.map_append, List.flatten_append, ← hcw, ← hcw]
    rfl
  have htgtD : (K.detached (r.slHubTree (e y).val) ws N').tgt =
      WordNode.dualWord (itemsString ws (r.slHubTree (e y).val).contour) := by
    rw [htgt', itemsWord_dual_contour]
  have hDet'' : (K.detached (r.slHubTree (e y).val) ws N').tgt =
      WordNode.dualWord (itemsString ws (r.slTh₀ (e y).val).clearStubs.contour) := htgt'.trans hDet'
  have hU'' : (r.slHubTree (e y).val).isEmptyEquality = true →
      (K.detached (r.slHubTree (e y).val) ws N').tgt = [] :=
    fun hu => by rw [hDet'', hU' hu]; rfl
  obtain ⟨⟨more, hm⟩, -⟩ := hext
  have hB : Backward ws := (Record.sl_norm_y hrun (e y).val shadedKit₀ false).backward
  have hside' : (!r.graph.slSide (e y).val) = false := by rw [hside]; rfl
  obtain ⟨-, -, -, hval⟩ := slRetire_closed_spec hK hdim PL ops M hbl scale (!r.graph.slSide (e y).val)
    (r.slHubTree (e y).val) (r.slTh₀ (e y).val) N' (r.slStubs (e y).val) (r.slTh₀ (e y).val).contour hok
    (ws := ws) hm hB hth hbank' hsrc' hnat' hgen' (by rw [htgtD]; exact hfit) hh₀ hh₀ hT (Nat.sub_self _)
    (by rw [htgtD]; exact hTb) hh₀' hDet'' hU''
  exact ⟨hT, hval⟩

end SlAt

end SymPlGH.Paper.Section14Record
