module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafMergedPre

/-!
# The box of the closed tree of the leaf, with its cups, on the state (Lemma 14.22, proof of Lemma 14.23)

The box of the closed tree of the leaf that the pipeline places is the box of its normal form, or the number `n` when
the normal form is the equality tensor with no further leg (`slBoxOfVal`). In both cases the box with the cups of the
removed crossings has, at the legs of the contour of the closed tree before its normal form read in the opposite
order, the sum over the colour of the root of the root tree `blT` of the leaf times its graft `blG`
(`SlAt.leaf_boxOf_value`): the cups only read the box at index lists of the length of its string
(`slCupVal_congr_len`), and the box of the empty equality tensor reads the number `n` there (`slBoxVal_empty`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The cups read the box only at index lists of the length of its string**: two values on the same string that
agree there agree after the cups, at every index list of the length of the string after the cups. -/
theorem slCupVal_congr_len (dim : ℕ → ℕ) (ws : WordProgram) :
    ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) (W : Word) (V V' : NVal), SlCupsFit ws cs W → V.tgt = W → V'.tgt = W →
      (∀ l : List ℕ, l.length = W.length → V.f l [] = V'.f l []) →
      ∀ o : List ℕ, o.length = (slCupTgt ws cs W).length →
        (slCupVal dim ws cs V).f o [] = (slCupVal dim ws cs V').f o []
  | [], W, V, V', _, _, _, h_vv, o, ho => h_vv o ho
  | (a, k, p, inv) :: rest, W, V, V', ⟨_, hk, hfit⟩, hV, hV', h_vv, o, ho => by
    simp only [slCupVal]
    have hc : (NVal.cupOf (WordNode.dualWord (crossWord ws p inv))).tgt = slCupWord ws p inv := by
      simp only [NVal.cupOf, slCupWord, SymPlGH.Record.Direct.dualWord_dualWord]
    refine slCupVal_congr_len dim ws rest _ _ _ hfit ?_ ?_ ?_ o ho
    · simp only [NVal.insertOut, hV, hc]
    · simp only [NVal.insertOut, hV', hc]
    · intro l hl
      simp only [NVal.insertOut]
      rw [h_vv]
      simp only [List.length_append, List.length_take, List.length_drop, hc] at hl ⊢
      rw [min_eq_left hk] at hl
      omega

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}

/-- **The box of the empty equality tensor** reads the number `n` at the empty index list. -/
theorem slBoxVal_empty {Gen : NVal → Prop} {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hT : DetachedTestSpec K Kt letters decs test scale) (ops : KitFormOps K Kt letters (kbank K) Gen)
    (g : DartCode) (s : Bool) {ws : WordProgram} (hB : Backward ws) (hw : ∀ p < ws.length, ws.word p ≠ [])
    {N : ℕ} (hN : test (s, .equality .nil, ws) = some N) (hbank : K.bank s (K.wire N))
    (hsrc : (K.detached (.equality .nil) ws N).src = [K.wire N]) (nm : Naming) :
    (slBoxVal K ops scale (.equality .nil) ws N).f [] [] = (Kt.q : ℂ) := by
  rw [slBoxVal_f ops scale s _ ws N hbank hsrc]
  have hnb : (RTree.equality .nil).NodesBelow ws.length := by
    simp [RTree.NodesBelow, RForest.NodesBelow]
  have hrf : (RTree.equality .nil).ReadoutsFit ws := by
    simp [RTree.ReadoutsFit, RTree.ReadoutsFit.RForest.ReadoutsFit]
  have hkn : (RTree.equality .nil).keys.Nodup := by
    simp [RTree.keys, RForest.keys]
  have hbox := (hT s (.equality .nil) (oneBoxRecord g ws (.equality .nil)) nm
    (runInv_oneBox K g hB hw (Or.inr rfl) hnb hrf hkn) (oneBox_mem_trees g ws _)
    (by simp [RTree.toCTree, RForest.toCForest, CTree.leaves, CForest.leaves])
    (by simp [RTree.toCTree, RForest.toCForest, CTree.WF, CForest.WF])
    (by simp [RTree.toCTree, RForest.toCForest, CTree.DecsIn, CForest.DecsIn])
    (by simp [RTree.toCTree, RForest.toCForest, CTree.legs, CForest.legs])).2 N hN (fun _ => 0)
    (by simp [RTree.toCTree, RForest.toCForest, CTree.legs, CForest.legs, CTree.word, CForest.word, Valid])
  simp only [oneBoxRecord] at hbox
  have hl : ((RTree.equality .nil).toCTree ws nm).legs = [] := by
    simp [RTree.toCTree, RForest.toCForest, CTree.legs, CForest.legs]
  rw [hl] at hbox
  simp only [List.map_nil, List.reverse_nil] at hbox
  rw [hbox]
  unfold closedTreeValue
  simp [RTree.toCTree, RForest.toCForest, CTree.val, CForest.val]

/-- **The box of the number `n`** reads `n` at the empty index list. -/
theorem slUnitVal_f {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) :
    (slUnitVal K ops).f [] [] = (Kt.q : ℂ) := by
  simp only [slUnitVal, NVal.smul, ops.q_const]
  have := ops.unit_fixed
  simp only [RecordKit.fixedVal] at this ⊢
  rw [this, mul_one]

namespace SlAt

variable {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- **The box of the closed tree of the leaf placed by the pipeline, with the cups of the removed crossings, has the
value of the state's closed tree** (Lemma 14.22, proof of Lemma 14.23): the legs of the contour of the closed tree of
the leaf before its normal form are those of the root tree `blT` of the leaf and of its graft `blG`; and at these legs
labelled by `ℓ`, read in the opposite order, when they read the string of the contour, the box with its cups is the
sum over the colour of the root of `blT` times `blG`. -/
theorem leaf_boxOf_value (laws : KitLaws Kt letters decs) {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters (kbank K) Gen) {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hT : DetachedTestSpec K Kt letters decs test scale) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) {N : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) (ℓ : ℕ → ℕ)
    (hv : Valid Kt.dim (itemsString (r.slProgram d) (r.slTu₀ d).contour)
      ((readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
        (r.slTu₀ d).ritems).map ℓ)) :
    readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slTu₀ d).ritems =
        (k.pl.blT k.s).legs ++ (k.S₀.blG k.pl Kt k.s).legs ∧
      (slCupVal K.A.dim (r.slProgram d) (slStubCups (r.slProgram d) (r.slTu₀ d) (r.slStubs d))
          (slBoxOfVal K ops scale (r.slLeafTree d) (r.slProgram d) N)).f
        ((readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
          (r.slTu₀ d).ritems).map ℓ).reverse [] =
      ∑ q : Fin Kt.q, (k.pl.blT k.s).val (Kt.strand k.s) q.val (fun _ => 0) ℓ *
        (k.S₀.blG k.pl Kt k.s).val (Kt.strand k.s) q.val (fun _ => 0) ℓ := by
  obtain ⟨ht, hbank, hsrc, -, -, -, htgt, -, hDet, hU⟩ := h.leaf_box laws hBF hN
  obtain ⟨hfit, hTb, -⟩ := h.leaf_cups
  have hd0 := h.dart
  subst hd0
  obtain ⟨h₁, h₂⟩ := SLCase.Valid.leaf_box_value h.valid h.den h.uinv h.run h.pieces h.spot h.black h.move
    h.away h.applies laws h.on ops hT hBF hN ℓ hv
  refine ⟨h₁, ?_⟩
  unfold slBoxOfVal
  split
  · rename_i hE
    rw [← h₂]
    set ws := r.slProgram (e y).val with hws
    have hlt : r.slLeafTree (e y).val = .equality .nil := by
      revert hE; cases r.slLeafTree (e y).val with
      | equality cs => cases cs <;> simp [RTree.isEmptyEquality]
      | _ => simp [RTree.isEmptyEquality]
    have hc0 : (r.slLeafTree (e y).val).contour = [] := by rw [hlt]; rfl
    have hW0 : WordNode.dualWord (itemsString ws (r.slLeafTree (e y).val).contour) = [] := by
      rw [hc0]; rfl
    have hstr : itemsString ws (r.slTu₀ (e y).val).contour =
        itemsString ws (r.slV (e y).val) ++ itemsString ws ((r.slTu₀ (e y).val).contour.drop (r.slCntU (e y).val)) := by
      rw [← itemsString_append']
      unfold Record.slV
      rw [List.take_append_drop]
    refine slCupVal_congr_len K.A.dim ws _ [] _ _ (by rw [← hW0]; exact hfit) ?_ ?_ ?_ _ ?_
    · rfl
    · show (K.detached (r.slLeafTree (e y).val) ws N).tgt = []
      rw [htgt, hDet, hU hE]; rfl
    · intro l hl
      have hl0 : l = [] := List.eq_nil_of_length_eq_zero hl
      subst hl0
      rw [slUnitVal_f ops]
      have hN' := hN
      rw [hlt] at hN' hsrc
      rw [hlt]
      exact (slBoxVal_empty hT ops r.graph _ (Record.sl_norm_y h.run (e y).val shadedKit₀ false).backward
        (fun p hp => (sl_prog_ne_on h.run (e y).val h.on p hp).1) hN' hbank hsrc nm).symm
    · have hl := hv.length_eq
      rw [← hW0, hTb, List.length_reverse, ← hl, hstr]
      simp only [List.length_append, WordNode.dualWord, List.length_reverse, List.length_map]
      omega
  · exact h₂

end SlAt

end SymPlGH.Paper.Section14Record
