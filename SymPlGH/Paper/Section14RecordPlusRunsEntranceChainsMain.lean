module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceChainsSlots
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceLabelTrace
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceFaceCover

/-!
# The ribbons of the entrance as chains on its diagram (Lemma 14.40, (R3); Lemma 14.21)

Each sector of the entrance with forms reads, item by item, the items of its content after the incidence leg: a
near side of a crossing or a readout at the node of the side, read as the side reads it, and a far side at a dual of
its node (the dual of the class leaf, or for the first corner the dual `o + 4m - 1` of `o + 1`, read the other way):
`dart_itemSide`, and so every face reads its content (`face_itemSide`). The nodes of the items of the contents of
the faces are distinct, over all faces (`tail_pos_unique`).

`entrance_chains`: any two occurrences of a node of the program of the entrance with forms are joined by a chain
of steps of its diagram (the field `chains` of `PlusRunInvW`). A node sealed in a face (the leaf of a wire `W_{s,1}`
or of `W_{s,m}` closed in its pair, and their duals) occurs in that face only, where its occurrences lie on one chain;
every other occurrence in a content is chained to the target, where it stands at the side of the reading of its
place (the node of a crossing or of a readout), or at the one item whose node it is.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem nodeTagged_of_EL {r : Record} {i : ℕ} {c : CExpr P.R.signature} (h : EL Cat K (r.exprLegs K) r i = some c) :
    Record.nodeTagged Cat K r i = c := by
  unfold Record.nodeTagged; unfold EL at h; rw [h]; rfl

theorem chForall₂_app {α β : Type} {Rl : α → β → Prop} : ∀ {a b : List α} {c d : List β},
    List.Forall₂ Rl a c → List.Forall₂ Rl b d → List.Forall₂ Rl (a ++ b) (c ++ d)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h1 h2, h => .cons h1 (chForall₂_app h2 h)

theorem chForall₂_flatMap {α β γ : Type} {Rl : α → β → Prop} (F : γ → List α) (G : γ → List β) :
    ∀ l : List γ, (∀ d ∈ l, List.Forall₂ Rl (F d) (G d)) → List.Forall₂ Rl (l.flatMap F) (l.map G).flatten
  | [], _ => .nil
  | d :: l, h => by
    simp only [List.flatMap_cons, List.map_cons, List.flatten_cons]
    exact chForall₂_app (h d (by simp)) (chForall₂_flatMap F G l (fun e he => h e (by simp [he])))

section Instance

variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

/-! ## The items of a sector against the items it reads -/

/-- **Each sector reads the items of its content after the incidence leg.** -/
theorem dart_itemSide (d : Fin (board D x).dartCount) (hd : icol x d = false) :
    List.Forall₂ (ItemSide Cat (entranceWithForms C x wt ops B banks)) (dartTail x d) (dartItems x d) := by
  set rF := entranceWithForms C x wt ops B banks
  set ws := rF.program
  have hws : ws = (entranceBase C x wt K banks).program := ewf_program C x wt ops B banks (K := K)
  have hlenB : (entranceAt C x wt).program.length ≤ ws.length := by rw [hws]; simp [entranceBase]
  set v := dartSite x d
  set m := halfDegree x v
  set o := siteOffset x v
  set k := sectorIndex x d
  have hkm : k < m := ef_sectorIndex_lt x d hd
  have lt : ∀ j, j < nodesPerSite m → o + j < ws.length := fun j hj =>
    lt_of_lt_of_le (siteNode_lt (C := C) (wt := wt) v hj) hlenB
  have hn4 : ∀ j, j ≤ 2 * m → j < nodesPerSite m := by intro j hj; unfold nodesPerSite; omega
  have hcd : ∀ j, 1 ≤ j → j ≤ m → ws.getD (o + (m + j)) .empty = .dual (o + j) := fun j h1 h2 => by
    rw [hws]; exact baseGetD_classDual (K := K) C x wt banks v h1 h2
  have wc : ∀ j, 1 ≤ j → j ≤ m → ws.word (o + j) = [(C.classWire (shoreSide v) m j, false)] := fun j h1 h2 => by
    rw [hws, baseWord_lt (siteNode_lt (C := C) (wt := wt) v (hn4 j (by omega)))]; exact efWord_class C x wt v j h1 h2
  have wcd : ∀ j, 1 ≤ j → j ≤ m → ws.word (o + (m + j)) = WordNode.dualWord (ws.word (o + j)) := fun j h1 h2 => by
    rw [hws, baseWord_lt (siteNode_lt (C := C) (wt := wt) v (hn4 (m + j) (by omega))),
      efWord_classDual C x wt v j h1 h2, ← hws, wc j h1 h2]; rfl
  have letter : ∀ j, j ≤ m → ∃ c o', ws.getD (o + j) .empty = .letter c o' := fun j hj => by
    rw [hws]; exact baseGetD_letter C x wt banks v (hn4 j (by omega)) (.inl hj)
  have hnear : ∀ j, 1 ≤ j → j < m → Record.sideDual rF (o + j) 0 = false := fun j h1 h2 => by
    have h := ewf_crossing_inv C x wt ops B banks (crossing_mem C x wt ops B banks v j h1 h2)
    unfold Record.sideDual; rw [h]; rfl
  have hfar : ∀ j, 1 ≤ j → j < m → Record.sideDual rF (o + j) 1 = true := fun j h1 h2 => by
    have h := ewf_crossing_inv C x wt ops B banks (crossing_mem C x wt ops B banks v j h1 h2)
    unfold Record.sideDual; rw [h]; rfl
  have hread : Record.sideDual rF o 2 = false := rfl
  -- the three kinds of items
  have near : ∀ j, 1 ≤ j → j < m →
      ItemSide Cat rF (Item.node (o + j) false) ⟨o + j, some false, o + j⟩ := fun j h1 h2 =>
    ⟨o + j, false, rfl, lt j (hn4 j (by omega)), lt j (hn4 j (by omega)), rfl,
      .inl ⟨crossing_mem C x wt ops B banks v j h1 h2, by simp [RItem.sideCode, nearSide]⟩, letter j (by omega),
      .inl ⟨rfl, by simp only [RItem.sideCode, nearSide]; rw [hnear j h1 h2]⟩⟩
  have far : ∀ j, 1 ≤ j → j < m →
      ItemSide Cat rF (Item.node (o + (m + j)) false) ⟨o + j, some true, o + j⟩ := fun j h1 h2 =>
    ⟨o + (m + j), false, rfl, lt (m + j) (hn4 _ (by omega)), lt j (hn4 j (by omega)), flatLen_of_dual (wcd j h1 (by omega)),
      .inl ⟨crossing_mem C x wt ops B banks v j h1 h2, by simp [RItem.sideCode, farSide]⟩, letter j (by omega),
      .inr ⟨hcd j h1 (by omega), by simp only [RItem.sideCode, farSide]; rw [hfar j h1 h2]; rfl⟩⟩
  have read : ItemSide Cat rF (Item.node o false) ⟨o, none, o⟩ :=
    ⟨o, false, rfl, by simpa using lt 0 (hn4 0 (by omega)), by simpa using lt 0 (hn4 0 (by omega)), rfl,
      .inr ⟨0, readout_mem C x wt ops B banks v, rfl⟩, by simpa using letter 0 (by omega),
      .inl ⟨rfl, by simp only [RItem.sideCode, readSide]; rw [hread]⟩⟩
  unfold dartTail dartItems
  change List.Forall₂ (ItemSide Cat rF) (secTail m o k) (sectorItems o m k)
  by_cases h1 : m = 1
  · have hk0 : k = 0 := by omega
    rw [show secTail m o k = [Item.node o false] by simp [secTail, h1],
      show sectorItems o m k = [⟨o, none, o⟩] by simp [sectorItems, h1, hk0]]
    exact .cons read .nil
  · by_cases hk0 : k = 0
    · rw [show secTail m o k = [Item.node (keepDual m o k) true] by simp [secTail, h1, hk0],
        show sectorItems o m k = [⟨o + 1, some false, o + 1⟩] by
          simp [sectorItems, hk0, show ¬ (1 = m) by omega, show 1 < m by omega]]
      have hkd : ws.getD (keepDual m o k) .empty = .dual (o + 1) := by
        rw [hws, baseGetD_keepDual (K := K) C x wt banks v hkm]; simp [keepNode, hk0]; rfl
      have hkdv : keepDual m o k = o + (2 * m + 1 + 2 * (m - 1)) := by
        simp only [keepDual, hk0, if_true]; rw [if_pos (by omega)]
      have hkl : keepDual m o k < ws.length := lt_of_lt_of_le (keepDual_lt (C := C) (wt := wt) v hkm) hlenB
      have wfd : ws.word (keepDual m o k) = WordNode.dualWord (ws.word (o + 1)) := by
        rw [hkdv, hws, baseWord_lt (siteNode_lt (C := C) (wt := wt) v (by unfold nodesPerSite; omega)),
          efWord_firstDual C x wt v (by omega), ← hws, wc 1 le_rfl (by omega)]; rfl
      refine .cons ⟨keepDual m o k, true, rfl, hkl, lt 1 (hn4 1 (by omega)), flatLen_of_dual wfd,
        .inl ⟨crossing_mem C x wt ops B banks v 1 le_rfl (by omega), by simp [RItem.sideCode, nearSide]⟩,
        letter 1 (by omega), .inr ⟨hkd, ?_⟩⟩ .nil
      simp only [RItem.sideCode, nearSide]; rw [hnear 1 le_rfl (by omega)]; rfl
    · by_cases h2 : k + 1 < m
      · rw [show secTail m o k = [Item.node (o + (m + k)) false, Item.node (o + (k + 1)) false] by
            simp [secTail, h1, hk0, h2]; constructor <;> omega,
          show sectorItems o m k = [⟨o + k, some true, o + k⟩, ⟨o + (k + 1), some false, o + (k + 1)⟩] by
            simp [sectorItems, show 1 ≤ k by omega, show ¬ (k + 1 = m) by omega, h2]]
        exact .cons (far k (by omega) (by omega)) (.cons (near (k + 1) (by omega) h2) .nil)
      · have hk' : k + 1 = m := by omega
        rw [show secTail m o k = [Item.node (o + (m + k)) false, Item.node o false] by
            simp [secTail, h1, hk0, h2]; omega,
          show sectorItems o m k = [⟨o + k, some true, o + k⟩, ⟨o, none, o⟩] by
            simp [sectorItems, show 1 ≤ k by omega, hk', h2]]
        exact .cons (far k (by omega) (by omega)) (.cons read .nil)

/-- **Every face reads the items of its content.** -/
theorem face_itemSide {f : ℕ} {d₀ : Fin (board D x).dartCount} (hd₀ : d₀ ∈ faceStarts x)
    (hf : ((entranceWithForms C x wt ops B banks).faces.getD f ([], [], 0)).2.1 = (faceWalk x d₀).map (dartItems x)) :
    List.Forall₂ (ItemSide Cat (entranceWithForms C x wt ops B banks)) (faceContentItems x d₀)
      (Record.faceReading ((entranceWithForms C x wt ops B banks).faces.getD f ([], [], 0))) := by
  have hcol := icol_faceWalk x d₀ (start_props hd₀).1
  rw [faceContentItems_eq x hd₀]
  unfold Record.faceReading
  rw [hf, ← List.map_reverse]
  exact chForall₂_flatMap _ _ _ (fun d hd => dart_itemSide C x wt ops B banks d (hcol d (List.mem_reverse.mp hd)))

/-! ## The items of the contents are distinct nodes -/

theorem faceStarts_nodup' : (faceStarts x).Nodup := by
  unfold faceStarts; exact (List.nodup_finRange _).filter _

/-- Two faces whose walks share a dart are the same face. -/
theorem faces_walk_eq {i₁ i₂ : ℕ} (h₁ : i₁ < (faceStarts x).length) (h₂ : i₂ < (faceStarts x).length)
    {d : IDart x} (hd₁ : d ∈ faceWalk x (faceStarts x)[i₁]) (hd₂ : d ∈ faceWalk x (faceStarts x)[i₂]) : i₁ = i₂ := by
  have hdis := (List.nodup_flatMap.mp (nodup_flatten_faceWalks x)).2
  by_contra hne
  have hne' : (faceStarts x)[i₁] ≠ (faceStarts x)[i₂] := fun e =>
    hne ((faceStarts_nodup' x).getElem_inj_iff.mp e)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact (List.pairwise_iff_getElem.mp hdis i₁ i₂ h₁ h₂ h) hd₁ hd₂
  · exact (List.pairwise_iff_getElem.mp hdis i₂ i₁ h₂ h₁ h) hd₂ hd₁

theorem mem_faceItems {d₀ : Fin (board D x).dartCount} (hd₀ : d₀ ∈ faceStarts x) {it : Item}
    (h : it ∈ faceContentItems x d₀) : ∃ d ∈ faceWalk x d₀, ∃ a b, it = .node a b ∧ DartNode x d a := by
  have hcol := icol_faceWalk x d₀ (start_props hd₀).1
  rw [faceContentItems_eq x hd₀] at h
  obtain ⟨d, hd, hit⟩ := List.mem_flatMap.mp h
  have hd' := List.mem_reverse.mp hd
  have hk : sectorIndex x d < halfDegree x (dartSite x d) := ef_sectorIndex_lt x d (hcol d hd')
  obtain ⟨t, b, ht, rfl⟩ := tail_idx hk hit
  exact ⟨d, hd', _, b, rfl, t, tailIdx_sec hk ht, rfl⟩

theorem tail_nodup (d : IDart x) (hd : icol x d = false) : ((dartTail x d).map chNode).Nodup := by
  have hk : sectorIndex x d < halfDegree x (dartSite x d) := ef_sectorIndex_lt x d hd
  unfold dartTail secTail
  split_ifs <;> simp [chNode] <;> omega

theorem faceItems_chNode_nodup {d₀ : Fin (board D x).dartCount} (hd₀ : d₀ ∈ faceStarts x) :
    ((faceContentItems x d₀).map chNode).Nodup := by
  have hcol := icol_faceWalk x d₀ (start_props hd₀).1
  have hnd : (faceWalk x d₀).Nodup := (List.nodup_flatMap.mp (nodup_flatten_faceWalks x)).1 d₀ hd₀
  have e : (faceContentItems x d₀).map chNode = (faceWalk x d₀).reverse.flatMap (fun d => (dartTail x d).map chNode) := by
    rw [faceContentItems_eq x hd₀]; simp [List.map_flatMap]
  rw [e]
  refine List.nodup_flatMap.mpr ⟨fun d hd => tail_nodup x d (hcol d (List.mem_reverse.mp hd)), ?_⟩
  have node_of : ∀ d, icol x d = false → ∀ a ∈ (dartTail x d).map chNode, DartNode x d a := by
    intro d hdc a ha
    obtain ⟨it, hit, hita⟩ := List.mem_map.mp ha
    have hk : sectorIndex x d < halfDegree x (dartSite x d) := ef_sectorIndex_lt x d hdc
    obtain ⟨t, b, ht, hite⟩ := tail_idx hk hit
    rw [hite] at hita
    exact ⟨t, tailIdx_sec hk ht, hita.symm⟩
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_reverse.mpr hnd)
  intro d d' hd hd' hne a ha ha'
  have hc1 := hcol d (List.mem_reverse.mp hd)
  have hc2 := hcol d' (List.mem_reverse.mp hd')
  exact hne (dartNode_inj x hc1 hc2 (node_of d hc1 a ha) (node_of d' hc2 a ha'))

/-- **The nodes of the items of the contents of the faces are distinct**, over all faces. -/
theorem tail_pos_unique {i₁ i₂ : ℕ} (h₁ : i₁ < (faceStarts x).length) (h₂ : i₂ < (faceStarts x).length)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < (faceContentItems x (faceStarts x)[i₁]).length)
    (hj₂ : j₂ < (faceContentItems x (faceStarts x)[i₂]).length)
    (he : chNode (faceContentItems x (faceStarts x)[i₁])[j₁] = chNode (faceContentItems x (faceStarts x)[i₂])[j₂]) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hs₁ : (faceStarts x)[i₁] ∈ faceStarts x := List.getElem_mem h₁
  have hs₂ : (faceStarts x)[i₂] ∈ faceStarts x := List.getElem_mem h₂
  obtain ⟨d, hd, a, b, hab, hn⟩ := mem_faceItems x hs₁ (List.getElem_mem hj₁)
  obtain ⟨d', hd', a', b', hab', hn'⟩ := mem_faceItems x hs₂ (List.getElem_mem hj₂)
  rw [hab, hab'] at he
  simp only [chNode] at he
  subst he
  have hc := icol_faceWalk x _ (start_props hs₁).1 d hd
  have hc' := icol_faceWalk x _ (start_props hs₂).1 d' hd'
  have hdd := dartNode_inj x hc hc' hn hn'
  subst hdd
  have hii := faces_walk_eq x h₁ h₂ hd hd'
  subst hii
  refine ⟨rfl, ?_⟩
  have hnd := faceItems_chNode_nodup x hs₁
  have := (List.Nodup.getElem_inj_iff hnd (i := j₁) (j := j₂) (hi := by simpa using hj₁) (hj := by simpa using hj₂)).mp
    (by simp [hab, hab', chNode])
  exact this

end Instance

end SymPlGH.Paper.Section14Record
