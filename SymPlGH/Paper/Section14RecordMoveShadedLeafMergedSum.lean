module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafMergedBox
public import SymPlGH.Paper.Section14RecordMoveShadedFacesMergedValue
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWCups

/-!
# The content of `W` before the closings, on the state (Lemma 14.9(b), proof of Lemma 14.23)

Away from the final digon, the content of `W` carried through the pipeline up to the rotation by the white corner of
the hub reads, at the legs `blP`, `blC₁`, `blC₂` reversed and `blH` that the face of `W` reads after the move, the sum
over the assignments `k` of the letters of the block `blK` of the old content of `W` at its reading, the block
labelled by `k`, times the state of the closed tree of the leaf at `k` and the new legs (`SlAt.rf₄_sum`): the indices
`u` of the dual of the block are the reversed assignments of the block, the old content is read at the rotation of
its reading, and the box of the leaf with its cups is the state of its closed tree (`SlAt.leaf_boxOf_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

theorem valid_append_sl {dim : ℕ → ℕ} {W₁ W₂ : Word} {l₁ l₂ : List ℕ} (h₁ : Valid dim W₁ l₁)
    (h₂ : Valid dim W₂ l₂) : Valid dim (W₁ ++ W₂) (l₁ ++ l₂) :=
  List.rel_append h₁ h₂

theorem valid_dual_of_reverse_sl {dim : ℕ → ℕ} {W : Word} {l : List ℕ} (h : Valid dim W l) :
    Valid dim (WordNode.dualWord W) l.reverse := by
  have := valid_dual_reverse (dim := dim) (W := WordNode.dualWord W) (l := l.reverse)
  rw [SymPlGH.Record.Direct.dualWord_dualWord, List.reverse_reverse] at this
  rw [dualWord_eq_map_flip]
  rw [dualWord_eq_map_flip] at this
  exact (List.forall₂_reverse_iff.mpr (by simpa [Valid, flipLetter] using h))

namespace SlAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- **The string of the content of `W` through the pipeline**, away from the final digon: the letters of the legs
`blP`, `blC₁`, `blC₂` reversed and `blH` that the face of `W` reads after the move. -/
theorem rf₄_tgt (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM) (hK : K.DetachedLocal)
    (PL : PassLaws Kt letters) (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hBF : DetachedBoxForm K Kt letters decs test scale)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false) {N : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (dat : BLBase k.S₀ k.pl k.s) {w : D} {L : List D}
    (p2 : readingLegs r.program nm (r.slSegU d) ++ readingLegs r.program nm (r.slBs d) = k.S₀.blK k.pl k.s)
    (p3 : readingLegs r.program nm (r.slSegR d) = itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)))
    (p4 : readingLegs r.program nm (r.slRho d) ++ readingLegs r.program nm (r.slA d) = k.S₀.blP k.pl k.s w L)
    (hmem : ∀ it ∈ r.slRho d ++ r.slA d ++ r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slY₀ d, it ∈ r.allItems) :
    (rfVal K (r.slRf₄ ops scale d N)).tgt = (k.S₀.blP k.pl k.s w L ++ k.pl.blC₁ k.s ++ (k.pl.blC₂ k.s).reverse ++
      itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s))).map k.S₀.ltr := by
  have hrun := h.run
  have hs := h.stageInv
  have fresh := SLCase.Valid.fresh h.valid
  have hltr : k.S₀.ltr = st.ltr := by rw [SLCase.Valid.S₀_eq h.valid]; rfl
  obtain ⟨Z, -, htg, -⟩ := h.rf₄_value laws hK PL ops M hbl hBF hf hN hcp
  obtain ⟨B, hB₁, hB₂⟩ := h.blockCoarse laws hcp hf
  have hcups := SLCase.Valid.cups_string h.valid h.den h.uinv hrun h.pieces h.spot h.black h.move h.away
    (h.dart ▸ h.applies) laws dat fresh
  have hd0 := h.dart
  subst hd0
  set ws := r.slProgram (e y).val with hws
  obtain ⟨more, hmore⟩ := Record.slProgram_extends hrun (e y).val
  have S := fun (l : List RItem) (hl : ∀ it ∈ l, it ∈ r.allItems) => sl_items_string h.den h.uinv hrun hs more hl
  simp only [← hmore] at S
  have mρ : ∀ it ∈ r.slRho (e y).val, it ∈ r.allItems := fun it hit => hmem it (by simp [hit])
  have mA : ∀ it ∈ r.slA (e y).val, it ∈ r.allItems := fun it hit => hmem it (by simp [hit])
  have mUB : ∀ it ∈ r.slSegU (e y).val ++ r.slBs (e y).val, it ∈ r.allItems := fun it hit => hmem it (by
    simp only [List.mem_append] at hit ⊢; tauto)
  have mR : ∀ it ∈ r.slSegR (e y).val, it ∈ r.allItems := fun it hit => hmem it (by simp [hit])
  have hcw : ∀ l : List RItem, (l.map r.slItemFlag).flatMap (fun x => crossWord ws x.1 x.2) =
      (l.map fun it => crossWord ws (r.slItemFlag it).1 (r.slItemFlag it).2).flatten := by
    intro l; rw [List.flatMap_def, List.map_map]; rfl
  have hVs : itemsString ws (r.slV (e y).val) =
      itemsString ws ((r.slSegU (e y).val ++ r.slBs (e y).val).map r.slItemFlag) := by
    unfold itemsString
    rw [hcw, ← hB₁, List.flatMap_def, ← hB₂, List.flatten_flatten]
  have sV : itemsString ws (r.slV (e y).val) = (k.S₀.blK k.pl k.s).map k.S₀.ltr := by
    rw [hVs, (S _ mUB).1, readingLegs_append, p2, hltr]
  have hcups' : WordNode.dualWord (itemsString ws ((r.slTu₀ (e y).val).contour.drop (r.slCntU (e y).val))) ++
      WordNode.dualWord ((k.S₀.blK k.pl k.s).map k.S₀.ltr) =
        (k.pl.blC₁ k.s ++ (k.pl.blC₂ k.s).reverse).map k.S₀.ltr ++ WordNode.dualWord ((k.S₀.blK k.pl k.s).map k.S₀.ltr) := by
    rw [← hcups, ← sV, show itemsString ws (dualList (r.slTu₀ (e y).val).contour) =
      WordNode.dualWord (itemsString ws (r.slTu₀ (e y).val).contour) from itemsString_dual _ _]
    rw [← List.take_append_drop (r.slCntU (e y).val) (r.slTu₀ (e y).val).contour, itemsString_append',
      dualWord_append_m2c, List.take_append_drop]
    rfl
  have hCw := List.append_cancel_right hcups'
  rw [htg, hCw, (S _ mρ).1, (S _ mA).1, (S _ mR).1, ← List.map_append, p3, ← p4, hltr]
  simp only [List.map_append, List.append_assoc]

set_option maxHeartbeats 1000000 in
/-- **The content of `W` before the closings of the removed crossings of the hub, on the state**, away from the
final digon: at the legs `blP`, `blC₁`, `blC₂` reversed and `blH` labelled by `ℓ`, it is the sum over the assignments
`k` of the letters of the block `blK` of the old content of `W` at its reading with the block labelled by `k`, times
the state of the closed tree of the leaf at `k` and the labels of the new legs. -/
theorem rf₄_sum (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM) (hK : K.DetachedLocal)
    (PL : PassLaws Kt letters) (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hT : DetachedTestSpec K Kt letters decs test scale) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false) {N : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (dat : BLBase k.S₀ k.pl k.s) {w : D} {L : List D}
    (p2 : readingLegs r.program nm (r.slSegU d) ++ readingLegs r.program nm (r.slBs d) = k.S₀.blK k.pl k.s)
    (p3 : readingLegs r.program nm (r.slSegR d) = itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)))
    (p4 : readingLegs r.program nm (r.slRho d) ++ readingLegs r.program nm (r.slA d) = k.S₀.blP k.pl k.s w L)
    (p5 : (readingLegs r.program nm (Record.faceReading (r.slW d))).rotate
          (sbItemsLen r.program (r.slY₀ d) + sbItemsLen r.program (r.slA d)) =
        k.S₀.blK k.pl k.s ++ itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) ++ k.S₀.blP k.pl k.s w L)
    (hmem : ∀ it ∈ r.slRho d ++ r.slA d ++ r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slY₀ d, it ∈ r.allItems)
    (hnd : (k.S₀.blP k.pl k.s w L ++ k.S₀.blK k.pl k.s ++ itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s))).Nodup)
    (ℓ : ℕ → ℕ)
    (hℓ : ∀ n ∈ k.S₀.blP k.pl k.s w L ++ k.pl.blC₁ k.s ++ k.pl.blC₂ k.s ++ itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)),
      ℓ n < K.A.dim (k.S₀.ltr n).1) :
    (rfVal K (r.slRf₄ ops scale d N)).f ((k.S₀.blP k.pl k.s w L ++ k.pl.blC₁ k.s ++ (k.pl.blC₂ k.s).reverse ++
        itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s))).map ℓ) [] =
      sumOver K.A.dim ((k.S₀.blK k.pl k.s).map k.S₀.ltr) fun kk =>
        contentMap K r (r.slW d).2.2 ((readingLegs r.program nm (Record.faceReading (r.slW d))).map
          (assign ℓ (k.S₀.blK k.pl k.s) kk)) *
        closedStateOn (Kt.strand k.s) Kt.dim ((k.pl.blD₁ k.s ++ k.pl.blD₂ k.s).map k.S₀.ltr)
          (k.S₀.blK k.pl k.s).length (k.pl.blT k.s) (k.S₀.blG k.pl Kt k.s) (k.S₀.blKc k.pl k.s)
          (kk ++ (k.pl.blC₁ k.s).map ℓ ++ (k.pl.blC₂ k.s).map ℓ) := by
  have hdim : K.A.dim = Kt.dim := h.den.1
  have hrun := h.run
  have hs := h.stageInv
  have fresh := SLCase.Valid.fresh h.valid
  have inv := SLCase.Valid.stateInv h.uinv h.pieces h.spot h.black h.move h.away h.valid
  have hltr : k.S₀.ltr = st.ltr := by rw [SLCase.Valid.S₀_eq h.valid]; rfl
  obtain ⟨Z, hZ0, -, hval⟩ := h.rf₄_value laws hK PL ops M hbl hBF hf hN hcp
  obtain ⟨T, hT₁, hT₂⟩ := h.W_split laws hcp hf
  have hFS := slFaceShape_of_denotes h.den h.uinv hrun h.applies hf
  have hfW : r.slW d ∈ r.faces := hFS.W_mem
  obtain ⟨B, hB₁, hB₂⟩ := h.blockCoarse laws hcp hf
  have hcups := SLCase.Valid.cups_string h.valid h.den h.uinv hrun h.pieces h.spot h.black h.move h.away
    (h.dart ▸ h.applies) laws dat fresh
  have hd0 := h.dart
  subst hd0
  obtain ⟨Z', hZ'0, hZ', -⟩ := sl_W_tgt_of hK hrun hs hmem hfW hT₁ hT₂
  have hZZ : Z = Z' := List.append_cancel_left (hZ0.symm.trans hZ'0)
  subst hZZ
  -- the names of the parts
  set ws := r.slProgram (e y).val with hws
  set P := k.S₀.blP k.pl k.s w L with hP
  set Kb := k.S₀.blK k.pl k.s with hKb
  set H := itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) with hH
  set C₁ := k.pl.blC₁ k.s with hC₁
  set C₂ := k.pl.blC₂ k.s with hC₂
  set D₁ := k.pl.blD₁ k.s with hD₁
  set D₂ := k.pl.blD₂ k.s with hD₂
  set Lold := readingLegs r.program nm (Record.faceReading (r.slW (e y).val)) with hLold
  -- the letters of the parts
  obtain ⟨more, hmore⟩ := Record.slProgram_extends hrun (e y).val
  have S := fun (l : List RItem) (hl : ∀ it ∈ l, it ∈ r.allItems) => sl_items_string h.den h.uinv hrun hs more hl
  simp only [← hmore] at S
  have mρ : ∀ it ∈ r.slRho (e y).val, it ∈ r.allItems := fun it hit => hmem it (by simp [hit])
  have mA : ∀ it ∈ r.slA (e y).val, it ∈ r.allItems := fun it hit => hmem it (by simp [hit])
  have mUB : ∀ it ∈ r.slSegU (e y).val ++ r.slBs (e y).val, it ∈ r.allItems := fun it hit => hmem it (by
    simp only [List.mem_append] at hit ⊢; tauto)
  have mR : ∀ it ∈ r.slSegR (e y).val, it ∈ r.allItems := fun it hit => hmem it (by simp [hit])
  have mY : ∀ it ∈ r.slY₀ (e y).val, it ∈ r.allItems := fun it hit => hmem it (by simp [hit])
  have hcw : ∀ l : List RItem, (l.map r.slItemFlag).flatMap (fun x => crossWord ws x.1 x.2) =
      (l.map fun it => crossWord ws (r.slItemFlag it).1 (r.slItemFlag it).2).flatten := by
    intro l; rw [List.flatMap_def, List.map_map]; rfl
  have hVs : itemsString ws (r.slV (e y).val) =
      itemsString ws ((r.slSegU (e y).val ++ r.slBs (e y).val).map r.slItemFlag) := by
    unfold itemsString
    rw [hcw, ← hB₁, List.flatMap_def, ← hB₂, List.flatten_flatten]
  have sV : itemsString ws (r.slV (e y).val) = Kb.map k.S₀.ltr := by
    rw [hVs, (S _ mUB).1, readingLegs_append, p2, hltr]
  have lρ : (itemsString ws ((r.slRho (e y).val).map r.slItemFlag)).length =
      (readingLegs r.program nm (r.slRho (e y).val)).length := by
    rw [(S _ mρ).1, List.length_map]
  have lA : (itemsString ws ((r.slA (e y).val).map r.slItemFlag)).length =
      (readingLegs r.program nm (r.slA (e y).val)).length := by
    rw [(S _ mA).1, List.length_map]
  have lR : (itemsString ws ((r.slSegR (e y).val).map r.slItemFlag)).length = H.length := by
    rw [(S _ mR).1, List.length_map, p3]
  have lY : (itemsString ws ((r.slY₀ (e y).val).map r.slItemFlag)).length = sbItemsLen r.program (r.slY₀ (e y).val) :=
    (S _ mY).2
  have lUB : (itemsString ws ((r.slSegU (e y).val ++ r.slBs (e y).val).map r.slItemFlag)).length = Kb.length := by
    rw [← hVs, sV, List.length_map]
  have hlA : (readingLegs r.program nm (r.slA (e y).val)).length = sbItemsLen r.program (r.slA (e y).val) :=
    readingLegs_length _ _ _
  have hlP : P.length = (readingLegs r.program nm (r.slRho (e y).val)).length +
      (readingLegs r.program nm (r.slA (e y).val)).length := by
    rw [← p4, List.length_append]
  have hlZ : Z.length + sbItemsLen r.program (r.slY₀ (e y).val) =
      (readingLegs r.program nm (r.slA (e y).val)).length + Kb.length + H.length +
        (readingLegs r.program nm (r.slRho (e y).val)).length := by
    have := congrArg List.length hZ'
    simp only [List.length_append] at this
    rw [lY, lA, lUB, lR, lρ] at this
    exact this
  have hlL : Lold.length = Kb.length + H.length + P.length := by
    have := congrArg List.length p5
    simp only [List.length_rotate, List.length_append] at this
    exact this
  -- the string of the cups
  have hcups' : WordNode.dualWord (itemsString ws ((r.slTu₀ (e y).val).contour.drop (r.slCntU (e y).val))) ++
      WordNode.dualWord (Kb.map k.S₀.ltr) = (C₁ ++ C₂.reverse).map k.S₀.ltr ++ WordNode.dualWord (Kb.map k.S₀.ltr) := by
    rw [← hcups, ← sV, show itemsString ws (dualList (r.slTu₀ (e y).val).contour) =
      WordNode.dualWord (itemsString ws (r.slTu₀ (e y).val).contour) from itemsString_dual _ _]
    rw [← List.take_append_drop (r.slCntU (e y).val) (r.slTu₀ (e y).val).contour, itemsString_append',
      dualWord_append_m2c, List.take_append_drop]
    rfl
  have hCw := List.append_cancel_right hcups'
  have hlC₁ : C₁.length = D₁.length := by
    have := congrArg List.length (fresh.letters_c₁ k.s); simpa using this
  have hlC₂ : C₂.length = D₂.length := by
    have := congrArg List.length (fresh.letters_c₂ k.s); simpa using this
  -- the labels of the parts
  set ρl := (P.map ℓ).take (readingLegs r.program nm (r.slRho (e y).val)).length with hρl
  set al := (P.map ℓ).drop (readingLegs r.program nm (r.slRho (e y).val)).length with hal
  set cl := (C₁ ++ C₂.reverse).map ℓ with hcl
  set hl := H.map ℓ with hhl
  have hsplit : (P ++ C₁ ++ C₂.reverse ++ H).map ℓ = ρl ++ al ++ cl ++ hl := by
    simp only [hρl, hal, hcl, hhl, List.take_append_drop, List.map_append, List.append_assoc]
  have hvc : Valid K.A.dim (WordNode.dualWord (itemsString ws ((r.slTu₀ (e y).val).contour.drop
      (r.slCntU (e y).val)))) cl := by
    rw [hCw]
    exact valid_map_sb fun n hn => hℓ n (by
      simp only [List.mem_append, List.mem_reverse] at hn ⊢; tauto)
  rw [hsplit, hval ρl al cl hl (by simp [hρl, lρ, hlP]) (by simp [hal, lA, hlP]) (by rw [hvc.length_eq])
    (by simp [hhl, lR]) hvc, sV, SymPlGH.Record.Direct.sumOver_dualWord, hltr]
  rw [← hltr]
  refine sumOver_congr K.A.dim _ fun kk hkk => ?_
  have hkl : kk.length = Kb.length := by have := hkk.length_eq; simpa using this.symm
  simp only [List.reverse_reverse]
  -- the old content at the rotation of its reading
  have hnd' := List.nodup_append.mp hnd
  have hnd'' := List.nodup_append.mp hnd'.1
  have hoff : ∀ n ∈ P ++ H, assign ℓ Kb kk n = ℓ n := by
    intro n hn
    refine assign_of_not_mem ℓ Kb kk fun hK' => ?_
    rcases List.mem_append.mp hn with hn | hn
    · exact hnd''.2.2 n hn n hK' rfl
    · exact hnd'.2.2 n (List.mem_append_right _ hK') n hn rfl
  have hKm : Kb.map (assign ℓ Kb kk) = kk := map_assign ℓ Kb kk hnd''.2.1 hkl
  have hXm : (Lold.map (assign ℓ Kb kk)).rotate (sbItemsLen r.program (r.slY₀ (e y).val) +
      sbItemsLen r.program (r.slA (e y).val)) = kk ++ hl ++ ρl ++ al := by
    rw [← List.map_rotate, p5, List.map_append, List.map_append, hKm,
      List.map_congr_left fun n hn => hoff n (List.mem_append_right _ hn),
      List.map_congr_left fun n hn => hoff n (List.mem_append_left _ hn)]
    simp only [hρl, hal, hhl, List.take_append_drop, List.append_assoc]
  have hrot : (al ++ kk ++ hl ++ ρl).rotate Z.length = Lold.map (assign ℓ Kb kk) := by
    have e₁ : al ++ kk ++ hl ++ ρl = (kk ++ hl ++ ρl ++ al).rotate (kk ++ hl ++ ρl).length := by
      rw [List.rotate_append_length_eq]; simp only [List.append_assoc]
    rw [e₁, ← hXm, List.rotate_rotate, List.rotate_rotate]
    have hlen : sbItemsLen r.program (r.slY₀ (e y).val) + sbItemsLen r.program (r.slA (e y).val) +
        ((kk ++ hl ++ ρl).length + Z.length) = (Lold.map (assign ℓ Kb kk)).length * 2 := by
      simp only [List.length_append, List.length_map, hhl, hρl, List.length_take, hkl, hlL]
      rw [min_eq_left (by omega)]
      omega
    rw [hlen, List.rotate_length_mul]
  have hrf₀ : ∀ l, (rfVal K (r.slRf₀ (e y).val)).f l [] = contentMap K r (r.slW (e y).val).2.2 l := by
    intro l
    unfold rfVal Record.slRf₀ contentMap
    simp only [Record.slFormOf_node]
    rw [(sl_pipe_start (letters := letters) hK hrun h.forms h.on (e y).val hfW).2]
  rw [hrot, hrf₀]
  congr 1
  -- the box of the leaf with its cups
  have hm : ¬ k.S₀.markedP (k.S₀.blU k.pl k.s) := k.move₁.2.1
  have hKc : (Kb ++ D₁ ++ D₂).Nodup := dat.blKc_nodup inv fresh
  set ℓ'' := assign (assign (assign ℓ Kb kk) D₁ (C₁.map ℓ)) D₂ (C₂.map ℓ) with hℓ''
  obtain ⟨m₁, m₂, m₃, -⟩ := map_assign_three ℓ Kb D₁ D₂ kk (C₁.map ℓ) (C₂.map ℓ) hKc hkl
    (by rw [List.length_map, hlC₁]) (by rw [List.length_map, hlC₂])
  have hlc := dat.legs_closed inv fresh
  have hLm : ((k.pl.blT k.s).legs ++ (k.S₀.blG k.pl Kt k.s).legs).map ℓ'' = kk ++ C₂.map ℓ ++ (C₁.map ℓ).reverse := by
    rw [hlc, List.map_append, List.map_append, List.map_reverse, m₁, m₂, m₃]
  have hrev : (kk ++ C₂.map ℓ ++ (C₁.map ℓ).reverse).reverse = cl ++ kk.reverse := by
    simp [hcl, List.reverse_append, List.map_append, List.map_reverse, List.append_assoc]
  -- validity of the labels of the contour
  have hvt : Valid Kt.dim (itemsString ws (r.slTu₀ (e y).val).contour)
      ((readingLegs ws (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
        (r.slTu₀ (e y).val).ritems).map ℓ'') := by
    have hlt : readingLegs ws (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
        (r.slTu₀ (e y).val).ritems = (k.pl.blT k.s).legs ++ (k.S₀.blG k.pl Kt k.s).legs := by
      obtain ⟨-, -, hlegs⟩ := SLCase.Valid.leaf_closed h.valid h.den h.uinv hrun h.pieces h.spot h.black h.move
        h.away h.applies
      rw [RTree.readingLegs_ritems _ _ _ (sl_tu₀_fit hrun _)]
      exact hlegs
    rw [hlt, hLm]
    have hd' : itemsString ws (r.slTu₀ (e y).val).contour =
        WordNode.dualWord ((C₁ ++ C₂.reverse).map k.S₀.ltr ++ WordNode.dualWord (Kb.map k.S₀.ltr)) := by
      rw [← hcups, show itemsString ws (dualList (r.slTu₀ (e y).val).contour) =
        WordNode.dualWord (itemsString ws (r.slTu₀ (e y).val).contour) from itemsString_dual _ _,
        SymPlGH.Record.Direct.dualWord_dualWord]
    rw [hd', ← hdim]
    have := valid_dual_of_reverse_sl (valid_append_sl (valid_map_sb (dim := K.A.dim) (ltr := k.S₀.ltr) (ℓ := ℓ)
      (ns := C₁ ++ C₂.reverse) fun n hn => hℓ n (by
        rcases List.mem_append.mp hn with h1 | h1
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h1))
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mp h1))))
      (valid_dual_of_reverse_sl hkk))
    rw [List.reverse_append, List.reverse_reverse] at this
    convert this using 1
    simp [List.reverse_append, List.map_append, List.map_reverse, List.append_assoc]
  obtain ⟨hlt, hbox⟩ := h.leaf_boxOf_value laws ops hT hBF hN ℓ'' hvt
  rw [hlt, hLm, hrev] at hbox
  rw [hbox]
  unfold closedStateOn
  rw [if_pos]
  · have hsub : ∀ n, n ∈ Kb ++ D₂ ++ D₁.reverse → n ∈ k.S₀.blKc k.pl k.s := by
      intro n hn
      show n ∈ Kb ++ D₁ ++ D₂
      rcases List.mem_append.mp hn with hn | hn
      · rcases List.mem_append.mp hn with hn | hn
        · exact List.mem_append_left _ (List.mem_append_left _ hn)
        · exact List.mem_append_right _ hn
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mp hn))
    have hcs := closedState_eq (Kt.strand k.s) (k.pl.blT k.s) (k.S₀.blG k.pl Kt k.s) (k.S₀.blKc k.pl k.s) hKc
      (dat.leavesU inv hm) (BLBase.leaves_g inv)
      (fun n hn => hsub n (hlc ▸ List.mem_append_left _ hn))
      (fun n hn => hsub n (hlc ▸ List.mem_append_right _ hn)) (fun _ => 0) ℓ''
    have hKcm : (k.S₀.blKc k.pl k.s).map ℓ'' = kk ++ C₁.map ℓ ++ C₂.map ℓ := by
      show (Kb ++ D₁ ++ D₂).map ℓ'' = _
      rw [List.map_append, List.map_append, m₁, m₂, m₃]
    rw [hKcm] at hcs
    exact hcs
  · rw [List.append_assoc, List.drop_left' hkl]
    have hd₁ := fresh.letters_c₁ k.s
    have hd₂ := fresh.letters_c₂ k.s
    rw [← hdim, List.map_append]
    refine valid_append_sl ?_ ?_
    · have := valid_map_sb (dim := K.A.dim) (ltr := k.S₀.ltr) (ℓ := ℓ) (ns := C₁) fun n hn => hℓ n
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hn)))
      rw [hd₁] at this
      simpa [Valid, flipLetter, List.forall₂_map_left_iff] using this
    · have := valid_map_sb (dim := K.A.dim) (ltr := k.S₀.ltr) (ℓ := ℓ) (ns := C₂) fun n hn => hℓ n
        (List.mem_append_left _ (List.mem_append_right _ hn))
      rw [hd₂] at this
      simpa [Valid, flipLetter, List.forall₂_map_left_iff] using this

end SlAt

end SymPlGH.Paper.Section14Record
