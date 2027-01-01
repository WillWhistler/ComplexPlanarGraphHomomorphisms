module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafMergedEntries
public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipeValue
public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipeStart

/-!
# The content of `W` before the closings, on the record (Lemma 14.9(b), proof of Lemma 14.23)

The cups of the removed crossings of the closed tree of the leaf fit its box in normal form and give back the dual of
the contour, `C^∨ V^∨` (`SlAt.leaf_cups`). So, away from the final digon, the content of `W` carried through the
pipeline up to the rotation by the white corner of the hub reads, at `ρ a c h`, the sum over the indices `u` of the
dual of the block `V` of the old content at the rotation of `a u^r h ρ` times the box of the leaf with its cups at
`c u` (`SlAt.rf₄_value`).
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

/-- **The cups of the removed crossings of the closed tree of the leaf** fit the box of its normal form, and the
string after them is `C^∨ V^∨`, with `C` the contour after the block `V`. -/
theorem leaf_cups (h : SlAt Kt K letters decs PM r d nm e st ds c y k) :
    SlCupsFit (r.slProgram d) (slStubCups (r.slProgram d) (r.slTu₀ d) (r.slStubs d))
        (WordNode.dualWord (itemsString (r.slProgram d) (r.slLeafTree d).contour)) ∧
      slCupTgt (r.slProgram d) (slStubCups (r.slProgram d) (r.slTu₀ d) (r.slStubs d))
          (WordNode.dualWord (itemsString (r.slProgram d) (r.slLeafTree d).contour)) =
        WordNode.dualWord (itemsString (r.slProgram d) ((r.slTu₀ d).contour.drop (r.slCntU d))) ++
          WordNode.dualWord (itemsString (r.slProgram d) (r.slV d)) ∧
      (WordNode.dualWord (itemsString (r.slProgram d) ((r.slTu₀ d).contour.drop (r.slCntU d)))).length =
        slLetters (r.slProgram d) (r.slTu₀ d).contour - slLetters (r.slProgram d) (r.slV d) := by
  have hrun := h.run
  obtain ⟨-, -, -, hkn, hst⟩ := h.tu₀_facts
  have hd0 := h.dart
  subst hd0
  obtain ⟨he1, -⟩ := SLCase.Valid.e₁_enum h.valid h.den h.uinv h.applies
  obtain ⟨hxo, hyo⟩ := sl_end_readoutOk h.den h.uinv hrun h.applies he1 (SLCase.Valid.shoreX h.valid)
  set d := (e y).val with hdd
  have hVC : (r.slTu₀ d).contour = r.slV d ++ (r.slTu₀ d).contour.drop (r.slCntU d) :=
    (List.take_append_drop _ _).symm
  cases hside : r.graph.slSide d
  · have htu : r.slTu₀ d = r.slTx d := Record.slTu₀_side_false r d hside
    set σ : WordProgram × ℕ := ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) with hσ
    have hlt : r.slLeafTree d = ((r.slTx d).norm σ).1 := by unfold Record.slLeafTree; rw [hside]; rfl
    have hlt' : r.slLeafTree d = (r.slParts d).nx.1 := by unfold Record.slLeafTree; rw [hside]; rfl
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
    rw [htu] at hkn hst hVC ⊢
    have key := sl_stubCups_fit_tgt (Kt := Kt) false hBσ hpre.1 hpre.2.1 hpre.2.2 hkn nm m nm' (fun κ _ => rfl)
      hrw₀ hrwu (r.slStubs d) hst (r.slV d) _ hVC
    simp only [← hws, ← hlt] at key
    exact key
  · have htu : r.slTu₀ d = r.slTy d := Record.slTu₀_side_true r d hside
    have hlt : r.slLeafTree d = ((r.slTy d).norm (r.slParts d).nx.2.1).1 := by
      unfold Record.slLeafTree; rw [hside]; rfl
    have hlt' : r.slLeafTree d = (r.slParts d).ny.1 := by unfold Record.slLeafTree; rw [hside]; rfl
    have hpre := Record.sl_pre_y hrun d
    have hBσ := (Record.sl_norm_x hrun d Kt false).backward
    have hws : r.slProgram d = ((r.slTy d).norm (r.slParts d).nx.2.1).2.1.1 ++ [] := by
      rw [List.append_nil]; rfl
    obtain ⟨mr, hmr⟩ := sl_program_ext hrun d
    set nm' := normNaming ((r.slTy d).norm (r.slParts d).nx.2.1).2.2 nm with hnm'
    have hrwu : ((r.slTy d).norm (r.slParts d).nx.2.1).1.ReadoutWords (Kt.strand true)
        (((r.slTy d).norm (r.slParts d).nx.2.1).2.1.1 ++ []) nm' := by
      rw [← hws, ← hlt, hlt']
      exact RTree.readoutWords_of_ok nm' _ (Record.sl_readoutOk_y hrun d (Kt.strand true) hyo)
    have hrw₀ : (r.slTy d).ReadoutWords (Kt.strand true) (((r.slTy d).norm (r.slParts d).nx.2.1).2.1.1 ++ []) nm' := by
      rw [← hws, hmr]; exact readoutWords_ext hrun.backward nm' hyo
    rw [htu] at hkn hst hVC ⊢
    have key := sl_stubCups_fit_tgt (Kt := Kt) true hBσ hpre.1 hpre.2.1 hpre.2.2 hkn nm [] nm' (fun κ _ => rfl)
      hrw₀ hrwu (r.slStubs d) hst (r.slV d) _ hVC
    simp only [← hws, ← hlt] at key
    exact key

/-- **The content of `W` before the closings of the removed crossings of the hub**, away from the final digon: the
content of `W` on the program of the normal forms, rotated by the items after `L d` and by `A`, with the closed tree of
the leaf retired against the block `V` and rotated by the white corner of the hub, reads at `ρ a c h` the sum over the
indices `u` of the dual of the block of the content of `W` at the rotation of `a u^r h ρ` by `|Z|` times the box of
the leaf with its cups at `c u`. -/
theorem rf₄_value (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (M : MapClosure K.A.dim letters (kgen K))
    (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters) {test : Bool × RTree × WordProgram → Option ℕ}
    {scale : ℕ → ℕ} (hBF : DetachedBoxForm K Kt letters decs test scale)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false) {N : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hcp : ClosedPlane Kt letters decs PM) :
    ∃ Z : Word, (rfVal K (r.slRf₀ d)).tgt = itemsString (r.slProgram d) ((r.slY₀ d).map r.slItemFlag) ++ Z ∧
      (rfVal K (r.slRf₄ ops scale d N)).tgt =
        itemsString (r.slProgram d) ((r.slRho d).map r.slItemFlag) ++
          itemsString (r.slProgram d) ((r.slA d).map r.slItemFlag) ++
          WordNode.dualWord (itemsString (r.slProgram d) ((r.slTu₀ d).contour.drop (r.slCntU d))) ++
          itemsString (r.slProgram d) ((r.slSegR d).map r.slItemFlag) ∧
      ∀ ρl al cl hl : List ℕ, ρl.length = (itemsString (r.slProgram d) ((r.slRho d).map r.slItemFlag)).length →
        al.length = (itemsString (r.slProgram d) ((r.slA d).map r.slItemFlag)).length →
        cl.length = (WordNode.dualWord (itemsString (r.slProgram d)
          ((r.slTu₀ d).contour.drop (r.slCntU d)))).length →
        hl.length = (itemsString (r.slProgram d) ((r.slSegR d).map r.slItemFlag)).length →
        Valid K.A.dim (WordNode.dualWord (itemsString (r.slProgram d)
          ((r.slTu₀ d).contour.drop (r.slCntU d)))) cl →
        (rfVal K (r.slRf₄ ops scale d N)).f (ρl ++ al ++ cl ++ hl) [] =
          sumOver K.A.dim (WordNode.dualWord (itemsString (r.slProgram d) (r.slV d))) fun u =>
            (rfVal K (r.slRf₀ d)).f ((al ++ u.reverse ++ hl ++ ρl).rotate Z.length) [] *
              (slCupVal K.A.dim (r.slProgram d) (slStubCups (r.slProgram d) (r.slTu₀ d) (r.slStubs d))
                (slBoxOfVal K ops scale (r.slLeafTree d) (r.slProgram d) N)).f (cl ++ u) [] := by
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
  obtain ⟨-, -, htg, hval⟩ := key
  have hrf₄ : r.slRf₄ ops scale (e y).val N = slRotItems ops ((r.slSegR (e y).val).map r.slItemFlag)
      (slRetire ops scale (r.graph.slSide (e y).val) (r.slLeafTree (e y).val) (r.slTu₀ (e y).val) N
        (r.slStubs (e y).val) (r.slV (e y).val)
        (itemsString ws ((r.slSegR (e y).val).map r.slItemFlag) ++ itemsString ws ((r.slRho (e y).val).map r.slItemFlag) ++
          itemsString ws ((r.slA (e y).val).map r.slItemFlag)).length (some (r.slCfine (e y).val))
        (slRotItems ops ((r.slA (e y).val).map r.slItemFlag)
          (slRotItems ops ((r.slY₀ (e y).val).map r.slItemFlag) (r.slRf₀ (e y).val)))) := by
    unfold Record.slRf₄ Record.slRf₃ Record.slRf₂
    rw [hnX]
  refine ⟨Z, hT₀, by rw [hrf₄]; exact htg, fun ρl al cl hl h₁ h₂ h₃ h₄ hv => ?_⟩
  rw [hrf₄]
  exact hval ρl al cl hl h₁ h₂ h₃ h₄ hv

end SlAt

end SymPlGH.Paper.Section14Record
