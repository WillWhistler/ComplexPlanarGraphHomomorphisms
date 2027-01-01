module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafScratchChain
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsRetireRow

/-!
# The box of a retirement through the contents of the scratch record (proof of Lemma 14.23, `Boxes`)

The first part of the retirement of a closed tree (`slRetire`), read on the scratch record: the box of the tree, its
regrouping along the contour of the tree before its normal form, its cups and its regrouping along an output list
(`slRetBox`) keep the invariants through the contents and make a new first face that spells, entry by entry, the words
read after the block and the duals of the entries of the block backwards, the old content one face further keeping
its words (`sl_retireBox_chain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The box of a retirement** (`slRetBox`) on the scratch record, as a new first face: when the content spells the
strings of the items `V` and then the words `Xw`, and the contour of the closed tree before its normal form is `Vc Cr`
with `Vc` reading the strings of `V` item by item, the box spells the words read after `X` and then the duals of the
entries of `V`, backwards, one entry each, and the content one face further keeps its words. -/
theorem sl_retireBox_chain (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (scale : ℕ → ℕ) (σ : Bool) (t t₀ : RTree) (N : ℕ)
    (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nm : Naming)
    {F : List (List ℕ × List (List RItem) × ℕ)} (hF : 0 < F.length) {forms₀ : List BVForm} {rf : Record × BVForm}
    (hg : (Record.slScratch F 0 forms₀ rf).GState K Kt letters bank Gen) {Xw : List Word}
    (hW : (Record.slScratch F 0 forms₀ rf).FaceW K 0 (V.map (fun x => crossWord rf.1.program x.1 x.2) ++ Xw))
    (hV : ∀ x ∈ V, x.1 < rf.1.program.length)
    (ht : t.NodesBelow rf.1.program.length) (hN : bank σ N)
    (hsrc : (K.detached t rf.1.program N).src = [K.wire N])
    (hnat : NaturalVal Kt (NVal.smul (K.const (scale N)) (K.detached t rf.1.program N)))
    (hgen : Gen (NVal.smul (K.const (scale N)) (K.detached t rf.1.program N))) {l : List Item}
    (hitems : t.isEmptyEquality = false → t.items = some l)
    (htgt : t.isEmptyEquality = false → (K.detached t rf.1.program N).tgt = itemsWord rf.1.program (dualItems l))
    (hl : ∀ x ∈ dualItems l, x.InProgram rf.1.program ∧ x.word rf.1.program ≠ [])
    (hDet : t.isEmptyEquality = false →
      itemsWord rf.1.program (dualItems l) = WordNode.dualWord (itemsString rf.1.program t₀.clearStubs.contour))
    (hU : t.isEmptyEquality = true → t₀.clearStubs.contour = [])
    (ht₀ : t₀.NodesBelow rf.1.program.length) (hc₀ : ∀ x ∈ t₀.contour, x.1 < rf.1.program.length)
    (hc₀' : ∀ x ∈ t₀.clearStubs.contour, x.1 < rf.1.program.length)
    (hk : t₀.keys.Nodup) (hmine : stubs.filter (fun x => decide (x.1 ∈ t₀.keys)) = t₀.deadCross)
    {Vc Cr : List (ℕ × Bool)} (hcon : t₀.contour = Vc ++ Cr)
    (hVc : Vc.map (fun x => crossWord rf.1.program x.1 x.2) = V.map (fun x => crossWord rf.1.program x.1 x.2))
    (cf : Option (List (ℕ × Bool)))
    (hcf : ∀ C, cf = some C → (∀ x ∈ C, x.1 < rf.1.program.length) ∧
      itemsString rf.1.program C = WordNode.dualWord (itemsString rf.1.program Cr)) :
    (Record.slScratch (([], [], 0) :: (Record.slScratch F 0 forms₀ rf).faces) 0 (forms₀ ++ [rf.2])
        (slRetBox ops scale σ t t₀ N stubs V cf rf)).GState K Kt letters bank Gen ∧
      (Record.slScratch (([], [], 0) :: (Record.slScratch F 0 forms₀ rf).faces) 0 (forms₀ ++ [rf.2])
        (slRetBox ops scale σ t t₀ N stubs V cf rf)).FaceW K 0
        (slCoutWords rf.1.program Cr cf ++ (V.map fun x => WordNode.dualWord (crossWord rf.1.program x.1 x.2)).reverse) ∧
      (Record.slScratch (([], [], 0) :: (Record.slScratch F 0 forms₀ rf).faces) 0 (forms₀ ++ [rf.2])
        (slRetBox ops scale σ t t₀ N stubs V cf rf)).FaceW K 1 (V.map (fun x => crossWord rf.1.program x.1 x.2) ++ Xw) ∧
      ∃ more, (slRetBox ops scale σ t t₀ N stubs V cf rf).1.program = rf.1.program ++ more := by
  set ws := rf.1.program with hws
  set cw : ℕ × Bool → Word := fun x => crossWord ws x.1 x.2 with hcw
  -- the box
  obtain ⟨gb, fb, fb₁, ⟨mb, hmb⟩⟩ := sl_boxOf_chain ops M hbl scale σ t N hg ht hN hsrc hnat hgen hitems htgt hl hW
  set X := ([], [], 0) :: (Record.slScratch F 0 forms₀ rf).faces with hX
  have hX2 : 2 ≤ X.length := by rw [hX, List.length_cons, slScratch_faces_length]; omega
  set rb := slBoxOf ops scale σ t N rf.1 with hrb
  -- the regrouping
  set cs := t₀.clearStubs.contour.reverse with hcs
  have hcsl : ∀ x ∈ cs, x.1 < ws.length := fun x hx => hc₀' x (List.mem_reverse.mp hx)
  have hWb : (if t.isEmptyEquality then [] else (dualItems l).map fun x => x.word ws).flatten =
      (cs.map fun x => WordNode.dualWord (crossWord ws x.1 x.2)).flatten := by
    split
    · next hu => rw [hcs, hU hu]; rfl
    · next hu =>
      have hu' : t.isEmptyEquality = false := by simpa using hu
      rw [← List.flatMap_def, ← itemsWord, hDet hu', dualWord_itemsString_rev]
  have hWne : ∀ w ∈ (if t.isEmptyEquality then [] else (dualItems l).map fun x => x.word ws), w ≠ [] := by
    split
    · simp
    · intro w hw
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
      exact (hl x hx).2
  obtain ⟨gg, fg, fg₁, hpg⟩ := sl_regroup_chain hK hdim M hX2 gb ⟨mb, hmb⟩ cs hcsl fb hWne hWb fb₁
  set rbg := slRegroup cs rb with hrbg
  -- the cups
  have hpeel := RTree.peel ws nm t₀ [] []
  simp only [List.nil_append, List.append_nil] at hpeel
  have hT : ∀ y ∈ t₀.deadPeel ws nm [], y.1.2.1 < ws.length := fun y hy =>
    RTree.deadCross_node t₀ ht₀ y.1 (by rw [← RTree.deadPeel_fst ws nm t₀ []]; exact List.mem_map_of_mem hy)
  have hJ : dualWords ws t₀.clearStubs.zitems = cs.map fun x => WordNode.dualWord (crossWord ws x.1 x.2) := by
    rw [dualWords, RTree.zitems_snd]
  rw [← hJ] at fg
  obtain ⟨gc, fc, fc₁, hpc⟩ := sl_peelCups_chain hK hdim PL M hX2 (ws' := ws) hpeel (RTree.zitems_aligned t₀) hT rbg
    gg hpg fg fg₁
  have hsc : slCupChain ws (slStubCups ws t₀ stubs) rbg = slCupChain ws (peelCups (t₀.deadPeel ws nm [])) rbg :=
    slCupChain_snd ws ws _ _ (slStubCups_snd ws nm t₀ stubs hk hmine) rbg
  set rbc := slCupChain ws (slStubCups ws t₀ stubs) rbg with hrbc
  rw [← hsc] at gc fc fc₁ hpc
  -- the box reads the duals of the contour backwards
  have hdw : dualWords ws t₀.zitems = (Cr.reverse.map fun x => WordNode.dualWord (cw x)) ++
      (V.map fun x => WordNode.dualWord (cw x)).reverse := by
    rw [dualWords, RTree.zitems_snd, hcon, List.reverse_append, List.map_append]
    congr 1
    have := congrArg (fun L : List Word => (L.map WordNode.dualWord).reverse) hVc
    simp only [List.map_map] at this
    rw [List.map_reverse]
    exact this
  rw [hdw] at fc
  -- the regrouping along the output list
  have hout : (Record.slScratch X 0 (forms₀ ++ [rf.2]) (slRegroupOut V cf rbc)).GState K Kt letters bank Gen ∧
      (Record.slScratch X 0 (forms₀ ++ [rf.2]) (slRegroupOut V cf rbc)).FaceW K 0
        (slCoutWords ws Cr cf ++ (V.map fun x => WordNode.dualWord (cw x)).reverse) ∧
      (Record.slScratch X 0 (forms₀ ++ [rf.2]) (slRegroupOut V cf rbc)).FaceW K 1
        (V.map (fun x => crossWord ws x.1 x.2) ++ Xw) ∧
      ∃ more, (slRegroupOut V cf rbc).1.program = ws ++ more := by
    cases cf with
    | none => exact ⟨gc, fc, fc₁, hpc⟩
    | some C =>
      obtain ⟨hCl, hCs⟩ := hcf C rfl
      have hne₀ : ∀ x : ℕ × Bool, x.1 < ws.length → WordNode.dualWord (cw x) ≠ [] := fun x hx e' => by
        have := congrArg List.length e'
        rw [length_dualWord', length_crossWord_node] at this
        exact hg.ne x.1 hx (List.eq_nil_of_length_eq_zero this)
      have hcsl' : ∀ x ∈ (C.map fun x => (x.1, !x.2)) ++ V.reverse, x.1 < ws.length := fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hCl y hy
        · exact hV x (List.mem_reverse.mp hx)
      have hwords : ((C.map fun x => (x.1, !x.2)) ++ V.reverse).map (fun x => WordNode.dualWord (crossWord ws x.1 x.2)) =
          slCoutWords ws Cr (some C) ++ (V.map fun x => WordNode.dualWord (cw x)).reverse := by
        rw [List.map_append, map_dual_toggle_sl, List.map_reverse]; rfl
      obtain ⟨g₁, f₁, f₁', hp₁⟩ := sl_regroup_chain hK hdim M hX2 gc hpc _ hcsl' fc (fun w hw => by
          rcases List.mem_append.mp hw with hw | hw
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
            exact hne₀ x (hc₀ x (by rw [hcon]; exact List.mem_append_right _ (List.mem_reverse.mp hx)))
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hw)
            exact hne₀ x (hV x hx))
        (by rw [hwords, List.flatten_append, List.flatten_append]
            simp only [slCoutWords]
            rw [flatten_map_cross_sl, hCs, dualWord_itemsString_rev]) fc₁
      rw [hwords] at f₁
      exact ⟨g₁, f₁, f₁', hp₁⟩
  exact hout

end SymPlGH.Paper.Section14Record
