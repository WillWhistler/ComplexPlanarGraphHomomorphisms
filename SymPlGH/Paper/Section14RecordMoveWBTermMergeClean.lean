module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeDeadRecord
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeDeadRoot
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeWrappedInput

/-!
# The unshaded bigon on records: the record after the merge describes the cleaning after the merge (Theorem 14.10)

`merge_clean_denotesE`: when the record describes the state listed for the merge with the roots of the other vertices
that become ghost strips wrapped (stripped, every ghost removed at once), the record after the merge with the dead
root closed (`Record.mergeCloseRoot`) describes the cleaning after the merge (`OState.clean₃` of its strip). When the
root of `x` keeps a leaf the merged state is already the wrapped one; when it keeps none, the cleaning wraps the root
of `x` and removes it, as the record closes it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

section Clean

variable {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)
  (move : BigonAt st.S st.OuterP pl.d)

include inv dat in
theorem deadStrip_mgX_false : deadStrip (st.mgX pl).tree = false := by
  show deadStrip (CTree.strip pl.W pl.a pl.b (.copy (.cons (SymPlGH.Decision.Even.Open.stackOn pl.ps
    (.leaf (st.cname (st.mgKz pl)))) pl.Tr))) = false
  rw [stackOn_open]
  obtain ⟨hk₁, hk₂⟩ := inv.cname_mark _ (dat.black_kz inv)
  obtain ⟨hg, hng⟩ := gclean_stackOn_leaf (st.cname (st.mgKz pl)) pl.ps
  have e₁ := stripMarks_stackOn_leaf_of_ne hk₁ hk₂ pl.ps
  unfold deadStrip
  show (CTree.copy (CForest.cons (stackOn pl.ps (.leaf (st.cname (st.mgKz pl)))) pl.Tr)).stripMarks.gclean.isGhost
    = false
  simp only [CTree.stripMarks, CTree.substAt, CForest.substAt] at e₁ ⊢
  rw [e₁]
  simp [CTree.gclean, CForest.gclean, hg, hng, CTree.isGhost]

end Clean

section Main

variable {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)
  (move : BigonAt st.S st.OuterP pl.d)

include inv dat in
/-- **The record after the merge with the dead root closed describes the cleaning after the merge.** -/
theorem merge_clean_denotesE (hsup : Supply st.ltr) {ds₀ : List D} (hp : st.pieces = [.face ds₀])
    {K : RecordKit} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}
    (hD : DenotesE Kt K r nm e ((st.wrapIf deadStrip).strip.canonU Kt)) (hS : StageInv K letters r)
    (hF : r.FormsSound K Kt) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) (vis : Bool)
    (hshape : MergeShape r nm (e pl.d).val (r.mgRoot (e pl.d).val vis) pl.W pl.a pl.b) :
    ∃ e' : (move.cut st.C).Dart ≃ Fin (r.mergeCloseRoot ops (e pl.d).val vis).graph.count,
      (∀ y, (e' y).val = rankBelow (ubKeep r.graph (e pl.d).val) (e ((move.cut st.C).flag y))) ∧
      DenotesE Kt K (r.mergeCloseRoot ops (e pl.d).val vis) nm e' ((st.mgNext Kt move).strip.clean₃ Kt) := by
  set i := (e pl.d).val with hi
  -- the wrapped state and the merge of it
  have inv' : StateInv Kt letters decs PM (st.wrapIf deadStrip) := StateInv.wrapIf deadStrip inv
  have dat' : MergeData (st.wrapIf deadStrip) (pl.wrapV deadStrip) :=
    dat.wrapIf deadStrip (deadStrip_mgX_false inv dat) (deadStrip_copy _)
  have hp' : (st.wrapIf deadStrip).pieces = [.face ds₀] := hp
  obtain ⟨hsh, hdP, hdB⟩ := merge_shapes_of_state inv' dat' hsup hp' hD hS vis hshape
  obtain ⟨e', he'₀, hDZ⟩ := mergeOp_denotesE inv' dat' move hsup hp' hD hS hF hK hdim PL ops M hbl vis hsh hdP hdB
    hshape
  have he' : ∀ y, (e' y).val = rankBelow (ubKeep r.graph i) (e ((move.cut st.C).flag y)) := he'₀
  have hsh' : MergeContentShape r i vis := hsh
  have hdP' : ∀ κ p, r.mgS i vis = [⟨κ, some true, p⟩] →
      Record.faceReading (r.mgFD i) = rootItems (r.mgRoot i vis) ++ [⟨κ, some false, p⟩] ∧
        r.mgDiskPre i vis = rootItems (r.mgRoot i vis) := hdP
  have hdB' : r.mgS i vis = [] → Record.faceReading (r.mgFD i) = rootItems (r.mgRoot i vis) := hdB
  have ht : MergeTreeShape r i vis := mergeTreeShape_of_state inv' dat' hsup hp' hD hS vis hshape
  have hdi : deadStrip (st.mgX' pl).tree = true ↔
      ((r.mgTreeX i).dropAt (r.mgRoot i vis).isSome (r.mgKzN i)).leaves = 0 :=
    merge_dead_iff inv' dat' hD vis hshape
  set Z := (st.wrapIf deadStrip).mgNext (pl := pl.wrapV deadStrip) Kt move with hZ
  set Y := st.mgNext Kt move with hY
  have hpY : Y.pieces = [.face (pullList (move.cut st.C).flag ds₀)] := merge_pieces move hp
  have hpZ : Z.pieces = [.face (pullList (move.cut st.C).flag ds₀)] := hpY
  have huY : UInv Kt letters decs PM Y.strip := OState.uinv_strip (StateInv.mgNext inv dat move) hsup hpY
  have huZ : UInv Kt letters decs PM Z.strip := OState.uinv_strip (StateInv.mgNext inv' dat' move) hsup hpZ
  have hYZ : Y.wrapIf deadStrip = Z.wrapIf deadStrip := (mgNext_wrapIf Kt move).symm
  have hGY : (Y.strip.clean₃ Kt).Similar Kt.dim ((Z.wrapIf deadStrip).strip.canonU Kt) := by
    have h := clean₃_similar_canonU_wrapIf huY hpY
    rw [← strip_wrapIf CTree.ghostStripRoot Y] at h
    rw [← hYZ]; exact h
  by_cases hdead : deadStrip (st.mgX' pl).tree = true
  · -- the root of `x` keeps no leaf: the cleaning removes it
    obtain ⟨x, post, hTv, hxr, hxt, hother⟩ := merge_wrapped_state inv dat move (Kt := Kt)
    set T := Z.strip.canonU Kt with hT
    have hng : NoGhost T := noGhost_canonU Kt Z.strip
    have huT : UInv Kt letters decs PM T := uinv_canonU huZ hpZ
    have hpT : T.pieces = [.face (pullList (move.cut st.C).flag ds₀)] := hpZ
    have hC : (CTree.copy pl.Tr).stripMarks.gclean = .copy .nil := by
      have hg : (CTree.copy pl.Tr).stripMarks.gclean.isGhost = true := hdead
      obtain ⟨cs, hcs⟩ : ∃ cs, (CTree.copy pl.Tr).stripMarks = .copy cs := ⟨_, rfl⟩
      rw [hcs] at hg ⊢
      simp only [CTree.gclean] at hg ⊢
      cases h : cs.gclean with
      | nil => rfl
      | cons _ _ => rw [h] at hg; simp [CTree.isGhost] at hg
    rw [hC] at hxt
    -- the cleaning after the merge is the state with that root removed
    have hX₁ : (T.wrapRoot.dropGhost₁ Kt).Similar Kt.dim (Y.strip.clean₃ Kt) := by
      have hcl := (clean₃_one_dead_root Kt hng hTv hxt hother).1
      have h₁ : (Z.strip.clean₃ Kt).Similar Kt.dim ((Z.strip.wrapIf CTree.ghostStripRoot).canonU Kt) :=
        clean₃_similar_canonU_wrapIf huZ hpZ
      have h₂ : (Z.strip.clean₃ Kt).Similar Kt.dim (T.wrapRoot.canonU Kt) :=
        (clean₃_similar_canon₃ huZ hpZ).trans (canon₃_similar_canonU_wrap huZ hpZ)
      have h₃ : (T.wrapRoot.dropGhosts Kt).Similar Kt.dim (T.wrapRoot.canonU Kt) :=
        dropGhosts_similar_canonU (uinv_wrapRoot huT) hpT
      have hT0 : T.dropGhosts Kt = T := Function.iterate_fixed (dropGhost_of_noGhost Kt hng) _
      have hTd : T.clean₃ Kt = T.wrapRoot.dropGhosts Kt := by
        show (T.dropGhosts Kt).wrapRoot.dropGhosts Kt = _
        rw [hT0]
      have e₁ : T.wrapRoot.dropGhost₁ Kt = T.wrapRoot.dropGhosts Kt := hcl.symm.trans hTd
      have hsw : (Z.wrapIf deadStrip).strip = Z.strip.wrapIf CTree.ghostStripRoot := strip_wrapIf CTree.ghostStripRoot Z
      rw [hsw] at hGY
      rw [e₁]
      exact (h₃.trans h₂.symm).trans (h₁.trans hGY.symm)
    have hkz : (e' x.root).val = rankBelow (ubKeep r.graph i) (r.graph.mgKz i) := by
      refine (he' x.root).trans ?_
      rw [hxr]
      congr 1
      show (e (st.mgKz pl)).val = r.graph.Linv (r.graph.Linv (e pl.d).val)
      rw [DartCode.Linv_enum e hD.2.1.1, DartCode.Linv_enum e hD.2.1.1]
      rfl
    cases hρ : r.mgRoot i vis with
    | none =>
        -- no root crossing: the root strip reads nothing
        have hroot := hshape.root
        rw [hρ] at hroot
        obtain ⟨hW, ha, hb⟩ := hroot
        rw [hW, ha, hb] at hxt
        rw [Record.mergeCloseRoot_live r ops i vis (fun ρ h => by rw [hρ] at h; cases h)]
        exact ⟨e', he', (denotesE_drop_empty_root huT hpT hng hTv hxt hother hDZ).of_similar hX₁⟩
    | some ρ =>
        have hd : ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0 := by
          have := hdi.mp hdead
          rw [hρ] at this; exact this
        have hu₀ : UInv Kt letters decs PM ((st.wrapIf deadStrip).strip.canonU Kt) :=
          uinv_canonU (OState.uinv_strip inv' hsup hp') hp'
        have hdiskN : (⟨ρ.1, some false, ρ.2.1⟩ : RItem) ∈ Record.faceReading (r.mgFD i) := by
          by_cases hS0 : r.mgS i vis = []
          · rw [hdB' hS0, hρ]; simp [rootItems]
          · obtain ⟨it, hit⟩ : ∃ it, r.mgS i vis = [it] := by
              unfold Record.mgS at hS0 ⊢
              split at hS0
              · rename_i hc
                rw [if_pos hc]
                cases h : ((r.mgEntry i).drop (r.mgN₀ i)) with
                | nil => rw [h] at hS0; exact absurd rfl hS0
                | cons x _ => exact ⟨x, by simp [h]⟩
              · exact absurd rfl hS0
            obtain ⟨κ, p, -, rfl, -⟩ := hsh'.far it hit
            rw [(hdP' κ p hit).1, hρ]; simp [rootItems]
        obtain ⟨hjB, V, hg₂, hst₂, hvt₂, htc, hwords, hfaces, hcorner, hread, hnear, hfar, hfree, hold, hval, hseg,
          hWAB⟩ := merge_close_record (i := i) hK hdim PL ops M hbl hS hF hsh' ht hρ hd hD hu₀ hshape hdiskN
        rw [← hkz] at hvt₂
        obtain ⟨e₂, he₂, hD₂⟩ := denotesE_close_dead huT hpT hng hTv hxt hother hWAB hDZ hg₂ hst₂ hvt₂ htc hwords
          hjB hfaces hcorner hread hnear hfar hfree hold hval hseg
        exact ⟨e₂, fun y => (he₂ y).trans (he' y), hD₂.of_similar hX₁⟩
  · -- the root of `x` keeps a leaf: the merged state is the wrapped one
    have hdead' : deadStrip (st.mgX' pl).tree = false := by simpa using hdead
    have hZw : Z.wrapIf deadStrip = Z := mgNext_wrapIf_live Kt move hdead'
    have hlive : ∀ ρ, r.mgRoot i vis = some ρ → ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves ≠ 0 := by
      intro ρ hρ h0
      apply hdead
      apply hdi.mpr
      rw [hρ]; exact h0
    rw [Record.mergeCloseRoot_live r ops i vis hlive]
    rw [hZw] at hGY
    exact ⟨e', he', hDZ.of_similar hGY.symm⟩

end Main

end SymPlGH.Paper.Section14Record
