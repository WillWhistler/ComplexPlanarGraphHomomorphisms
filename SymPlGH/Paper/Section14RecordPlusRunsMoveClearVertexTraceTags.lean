module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexContentChain
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupChainTarget
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceNodes

/-!
# The target of a content with the cups of its atoms placed, traced (Theorem 14.10, Lemma 14.23)

The atoms of a face after the clearing are its old items and the halves of its cups. Placing the cups at their gaps
on the expansion of the old content, the target of the result, traced back to the old content, reads place by place
(`CTag`, `tagsOf`): at the letters of an old atom the next old letters, at the first half of the `k`-th cup its
letters in order, at the second half the same letters in the reverse order (`trace_tags`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **The tag of a place of the target**: the old letter `j`, or the letter `i` of the `k`-th cup. -/
inductive CTag
  | old (j : ℕ)
  | cup (k i : ℕ)
  deriving DecidableEq

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (ws : WordProgram)

/-- **The tags of the places of a list of atoms**, the old letters counted from `j`, the cups from `k`. -/
def tagsOf : List CAtom → ℕ → ℕ → List CTag
  | [], _, _ => []
  | .old it inv :: A, j, k => (List.range ((CAtom.old it inv).flen Cat ws)).map (fun i => CTag.old (j + i)) ++
      tagsOf A (j + (CAtom.old it inv).flen Cat ws) k
  | .cupA P :: A, j, k => (List.range (Cat.flatW (ws.word P)).length).map (CTag.cup k) ++ tagsOf A j k
  | .cupB P :: A, j, k => ((List.range (Cat.flatW (ws.word P)).length).map (CTag.cup k)).reverse ++
      tagsOf A j (k + 1)
  | .gapM _ :: A, j, k => tagsOf A j k
  | .corner _ :: A, j, k => tagsOf A j k

/-- The number of old letters of a list of atoms. -/
def oldFlen (A : List CAtom) : ℕ := (Cat.flatW (atomsWord ws (cleanA A))).length

/-- **The letter of a tag**: an old letter of `OT`, or the letter of the cup with the leaf `labs[k]`. -/
def CTag.interp (OT : List (ℕ × ℕ)) (labs : List ℕ) : CTag → (ℕ × ℕ) ⊕ (ℕ × ℕ)
  | .old j => .inl (OT.getD j (0, 0))
  | .cup k i => .inr (labs.getD k 0, i)

/-- The cups of a list of tags are below `n`. -/
def CTag.cupBelow (n : ℕ) : CTag → Prop
  | .old _ => True
  | .cup k _ => k < n

theorem interp_labs_append (OT : List (ℕ × ℕ)) (labs more : List ℕ) (t : CTag) (h : t.cupBelow labs.length) :
    t.interp OT (labs ++ more) = t.interp OT labs := by
  cases t with
  | old j => rfl
  | cup k i =>
    simp only [CTag.cupBelow] at h
    simp only [CTag.interp, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem flatW_append_length (a b : Word) :
    (Cat.flatW (a ++ b)).length = (Cat.flatW a).length + (Cat.flatW b).length := by
  rw [Cat.flatW_append, List.length_append]

theorem flatLenItems_append' (a b : List Item) :
    flatLenItems (Cat := Cat) (ws := ws) (a ++ b) =
      flatLenItems (Cat := Cat) (ws := ws) a + flatLenItems (Cat := Cat) (ws := ws) b := by
  simp [flatLenItems, itemsWord, Cat.flatW_append]

variable {Cat ws}

theorem cupBelow_mono {n m : ℕ} (h : n ≤ m) {t : CTag} (ht : t.cupBelow n) : t.cupBelow m := by
  cases t with
  | old j => trivial
  | cup k i => simp only [CTag.cupBelow] at ht ⊢; omega

variable (E₀ : CExpr Pd.R.signature)

variable (Cat ws) in
/-- The target of a chain of placed cups on `E₀`, traced back to `E₀`. -/
abbrev tracedTgt (ss : List PlusCatalogue.CupData) : List ((ℕ × ℕ) ⊕ (ℕ × ℕ)) :=
  (runTgt (Cat.plusProgram ws) (Cat.chainE ws E₀ ss) 0).map
    fun vb => Cat.traceR ws (Cat.plusProgram ws) E₀ ss.reverse vb.1

variable (Cat ws) in
/-- The cuts of a chain of placed cups (listed last placed first) take all the letters of the target before. -/
def ChainLens (ts : List PlusCatalogue.CupData) : Prop :=
  ∀ s ts', s :: ts' <:+ ts →
    (runTgt (Cat.plusProgram ws) (Cat.idPorts ws s.1) (leafCount (Cat.cupChainR ws E₀ ts'))).length +
      (runTgt (Cat.plusProgram ws) (Cat.idPorts ws s.2.2)
        (leafCount (Cat.cupChainR ws E₀ ts') + leafCount (Cat.idPorts ws s.1) + 1)).length =
      (runTgt (Cat.plusProgram ws) (Cat.cupChainR ws E₀ ts') 0).length

variable {E₀}

theorem runTgt_idPorts_items_length (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) (o : ℕ) :
    (runTgt (Cat.plusProgram ws) (Cat.idPorts ws (Cat.ports ws l)) o).length =
      flatLenItems (Cat := Cat) (ws := ws) l := by
  have := length_tgtL_idPorts_items (Cat := Cat) (ws := ws) l hl o
  simpa [tgtL] using this

theorem map_drop_split {α β : Type} (g : α → β) (d : α) (L : List α) (j n : ℕ) (h : j + n ≤ L.length) :
    (L.drop j).map g = (List.range n).map (fun i => g (L.getD (j + i) d)) ++ (L.drop (j + n)).map g := by
  have e : L.drop j = (L.drop j).take n ++ L.drop (j + n) := by
    rw [← List.drop_drop, List.take_append_drop]
  rw [e, List.map_append]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro i h₁ h₂
    simp only [List.length_map, List.length_range] at h₂
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by omega)]

/-- **The target of the cups of a list of atoms placed one after the other, traced**, tag by tag. -/
theorem trace_go : ∀ (B : List CAtom), Cupped B → (∀ a ∈ B, a.isCorner = false) →
    (∀ P, CAtom.cupA P ∈ B → P < ws.length ∧ ws.word P ≠ []) →
    ∀ (ssp : List PlusCatalogue.CupData) (labs : List ℕ) (T : List CTag) (Ip : List Item)
      (its : List (List Item)) (j : ℕ),
      List.Forall₂ (fun (a : CAtom) (l : List Item) => itemsWord ws l = a.word ws) (cleanA B) its →
      (∀ it ∈ Ip, it.InProgram ws ∧ it.word ws ≠ []) → (∀ l ∈ its, ∀ it ∈ l, it.InProgram ws ∧ it.word ws ≠ []) →
      (runTgt (Cat.plusProgram ws) (Cat.chainE ws E₀ ssp) 0).length =
        flatLenItems (Cat := Cat) (ws := ws) (Ip ++ its.flatten) →
      tracedTgt Cat ws E₀ ssp =
        T.map (CTag.interp ((runTgt (Cat.plusProgram ws) E₀ 0).map Prod.fst) labs) ++
          (((runTgt (Cat.plusProgram ws) E₀ 0).map Prod.fst).drop j).map Sum.inl →
      flatLenItems (Cat := Cat) (ws := ws) Ip = T.length →
      j + flatLenItems (Cat := Cat) (ws := ws) its.flatten = (runTgt (Cat.plusProgram ws) E₀ 0).length →
      (∀ t ∈ T, t.cupBelow labs.length) →
      (∀ c ∈ Cat.cupFwdR ws (Cat.plusProgram ws) E₀ ssp.reverse, ∃ k i, CTag.cup k i ∈ T ∧ c = (labs.getD k 0, i)) →
      ChainLens Cat ws E₀ ssp.reverse →
      labs.Pairwise (· < ·) → (∀ l ∈ labs, l < leafCount (Cat.cupChainR ws E₀ ssp.reverse)) →
      ∃ labs' : List ℕ, labs <+: labs' ∧
        tracedTgt Cat ws E₀ (ssp ++ cupChainData Cat ws (Ip ++ its.flatten) (atomCups ws B (itemsWord ws Ip).length)) =
          (T ++ tagsOf Cat ws B j labs.length).map
            (CTag.interp ((runTgt (Cat.plusProgram ws) E₀ 0).map Prod.fst) labs') ∧
        (∀ c ∈ Cat.cupFwdR ws (Cat.plusProgram ws) E₀
            (ssp ++ cupChainData Cat ws (Ip ++ its.flatten) (atomCups ws B (itemsWord ws Ip).length)).reverse,
          ∃ k i, CTag.cup k i ∈ T ++ tagsOf Cat ws B j labs.length ∧ c = (labs'.getD k 0, i)) ∧
        ChainLens Cat ws E₀
          (ssp ++ cupChainData Cat ws (Ip ++ its.flatten) (atomCups ws B (itemsWord ws Ip).length)).reverse ∧
        labs'.Pairwise (· < ·) ∧ ∀ t ∈ T ++ tagsOf Cat ws B j labs.length, t.cupBelow labs'.length
  | _, .nil, _, _, ssp, labs, T, Ip, its, j, hf, _, _, _, htt, _, hj, hcb, hcf, hcl, hpw, _ => by
    cases hf
    simp only [List.flatten_nil, List.append_nil, atomCups, cupChainData, tagsOf] at htt hj ⊢
    have hd : (((runTgt (Cat.plusProgram ws) E₀ 0).map Prod.fst).drop j) = [] := by
      apply List.drop_eq_nil_of_le; simp [flatLenItems, itemsWord, PlusCatalogue.flatW] at hj; simp; omega
    rw [hd, List.map_nil, List.append_nil] at htt
    exact ⟨labs, List.prefix_refl _, htt, hcf, hcl, hpw, by simpa using hcb⟩
  | _, .corner c A h, hc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    absurd (hc _ List.mem_cons_self) (by simp [CAtom.isCorner])
  | _, .gapNone A h, hc, hP, ssp, labs, T, Ip, its, j, hf, hIp, hits, hlen, htt, hT, hj, hcb, hcf, hcl, hpw, hlt => by
    have hf' : List.Forall₂ (fun (a : CAtom) (l : List Item) => itemsWord ws l = a.word ws) (cleanA A) its := by
      simpa [cleanA, List.filter_cons, CAtom.kept] using hf
    have := trace_go A h (fun a ha => hc a (List.mem_cons_of_mem _ ha))
      (fun P hm => hP P (List.mem_cons_of_mem _ hm)) ssp labs T Ip its j hf' hIp hits hlen htt hT hj hcb hcf hcl hpw hlt
    simpa [atomCups, tagsOf, CAtom.word] using this
  | _, .old it inv A h, hc, hP, ssp, labs, T, Ip, its, j, hf, hIp, hits, hlen, htt, hT, hj, hcb, hcf, hcl, hpw, hlt => by
    simp only [cleanA, List.filter_cons, CAtom.kept, ite_true] at hf
    cases hf with
    | cons hl hf' =>
      rename_i l its'
      have hlA : flatLenItems (Cat := Cat) (ws := ws) l = (CAtom.old it inv).flen Cat ws := by
        simp only [flatLenItems, hl, CAtom.flen]
      have hfl : flatLenItems (Cat := Cat) (ws := ws) (l :: its').flatten =
          flatLenItems (Cat := Cat) (ws := ws) l + flatLenItems (Cat := Cat) (ws := ws) its'.flatten := by
        rw [List.flatten_cons, flatLenItems_append']
      have hj' : j + (CAtom.old it inv).flen Cat ws + flatLenItems (Cat := Cat) (ws := ws) its'.flatten =
          (runTgt (Cat.plusProgram ws) E₀ 0).length := by rw [← hlA]; omega
      have htt' : tracedTgt Cat ws E₀ ssp =
          (T ++ (List.range ((CAtom.old it inv).flen Cat ws)).map (fun i => CTag.old (j + i))).map
              (CTag.interp ((runTgt (Cat.plusProgram ws) E₀ 0).map Prod.fst) labs) ++
            (((runTgt (Cat.plusProgram ws) E₀ 0).map Prod.fst).drop (j + (CAtom.old it inv).flen Cat ws)).map
              Sum.inl := by
        rw [htt, map_drop_split Sum.inl (0, 0) _ j ((CAtom.old it inv).flen Cat ws) (by simp; omega)]
        simp [List.map_append, List.map_map, Function.comp_def, CTag.interp, List.append_assoc]
      have ih := trace_go A h (fun a ha => hc a (List.mem_cons_of_mem _ ha))
        (fun P hm => hP P (List.mem_cons_of_mem _ hm)) ssp labs
        (T ++ (List.range ((CAtom.old it inv).flen Cat ws)).map (fun i => CTag.old (j + i))) (Ip ++ l) its'
        (j + (CAtom.old it inv).flen Cat ws) hf'
        (fun i hi => by
          rcases List.mem_append.mp hi with hi | hi
          · exact hIp i hi
          · exact hits l List.mem_cons_self i hi)
        (fun l' hl' => hits l' (List.mem_cons_of_mem _ hl'))
        (by rw [hlen, List.flatten_cons, List.append_assoc]) htt'
        (by rw [flatLenItems_append', hT, hlA]; simp)
        hj'
        (fun t ht => by
          rcases List.mem_append.mp ht with ht | ht
          · exact hcb t ht
          · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht; trivial)
        (fun c hc' => by
          obtain ⟨k, i, hk, e⟩ := hcf c hc'
          exact ⟨k, i, List.mem_append_left _ hk, e⟩)
        hcl hpw hlt
      have e₁ : (itemsWord ws (Ip ++ l)).length = (itemsWord ws Ip).length + ((CAtom.old it inv).word ws).length := by
        rw [← hl]; simp [itemsWord]
      have e₂ : Ip ++ (l :: its').flatten = Ip ++ l ++ its'.flatten := by simp
      simp only [atomCups, ← e₁, e₂, tagsOf, ← List.append_assoc]
      exact ih
  | _, .cup P A h, hc, hP, ssp, labs, T, Ip, its, j, hf, hIp, hits, hlen, htt, hT, hj, hcb, hcf, hcl, hpw, hlt => by
    obtain ⟨hPl, hPne⟩ := hP P List.mem_cons_self
    have hf' : List.Forall₂ (fun (a : CAtom) (l : List Item) => itemsWord ws l = a.word ws) (cleanA A) its := by
      simpa [cleanA, List.filter_cons, CAtom.kept] using hf
    set W := Cat.plusProgram ws
    set nP := (Cat.flatW (ws.word P)).length
    set sd : PlusCatalogue.CupData := (Cat.ports ws Ip, (Cat.flatAddr ws P, false), Cat.ports ws its.flatten)
    set c := leafCount (Cat.cupChainR ws E₀ ssp.reverse) + leafCount (Cat.idPorts ws sd.1)
    set blk : List CTag := (List.range nP).map (CTag.cup labs.length) ++
      ((List.range nP).map (CTag.cup labs.length)).reverse
    have hInIp : ∀ it ∈ Ip, it.InProgram ws := fun it hi => (hIp it hi).1
    have hInIts : ∀ it ∈ its.flatten, it.InProgram ws := fun it hi => by
      obtain ⟨l, hl, hi⟩ := List.mem_flatten.mp hi; exact (hits l hl it hi).1
    have hsplit : splitItems ws (itemsWord ws Ip).length (Ip ++ its.flatten) = some (Ip, its.flatten) :=
      splitItems_boundary ws Ip its.flatten fun it hi => (hIp it hi).2
    have hcups : atomCups ws (CAtom.cupA P :: CAtom.gapM (some P) :: CAtom.cupB P :: A) (itemsWord ws Ip).length =
        ((itemsWord ws Ip).length, P) ::
          atomCups ws A ((itemsWord ws Ip).length + (ws.word P).length + (WordNode.dualWord (ws.word P)).length) := by
      simp [atomCups, CAtom.word]
    have hdata : cupChainData Cat ws (Ip ++ its.flatten)
        (atomCups ws (CAtom.cupA P :: CAtom.gapM (some P) :: CAtom.cupB P :: A) (itemsWord ws Ip).length) =
        sd :: cupChainData Cat ws ((Ip ++ [Item.node P false, Item.node P true]) ++ its.flatten)
          (atomCups ws A (itemsWord ws (Ip ++ [Item.node P false, Item.node P true])).length) := by
      rw [hcups]
      simp only [cupChainData, hsplit]
      congr 2
      simp [itemsWord, Item.word, Nat.add_assoc]
    have hA : (runTgt W (Cat.idPorts ws sd.1) (leafCount (Cat.cupChainR ws E₀ ssp.reverse))).length = T.length := by
      rw [runTgt_idPorts_items_length Ip hInIp, hT]
    have hB : (runTgt W (Cat.idPorts ws sd.2.2)
        (leafCount (Cat.cupChainR ws E₀ ssp.reverse) + leafCount (Cat.idPorts ws sd.1) + 1)).length =
        flatLenItems (Cat := Cat) (ws := ws) its.flatten := runTgt_idPorts_items_length _ hInIts _
    have hprev : (runTgt W (Cat.cupChainR ws E₀ ssp.reverse) 0).length =
        flatLenItems (Cat := Cat) (ws := ws) Ip + flatLenItems (Cat := Cat) (ws := ws) its.flatten := by
      rw [← PlusCatalogue.chainE_eq_cupChainR, hlen, flatLenItems_append']
    have hlen0 : (runTgt W (Cat.idPorts ws sd.1) (leafCount (Cat.cupChainR ws E₀ ssp.reverse))).length +
        (runTgt W (Cat.idPorts ws sd.2.2)
          (leafCount (Cat.cupChainR ws E₀ ssp.reverse) + leafCount (Cat.idPorts ws sd.1) + 1)).length =
        (runTgt W (Cat.cupChainR ws E₀ ssp.reverse) 0).length := by
      rw [hA, hB, hprev, hT]
    have hm : (portWordAt W sd.2.1).length = nP := length_portWordAt_flatAddr (Cat := Cat) (ws := ws) hPl false
    have hrev : (ssp ++ [sd]).reverse = sd :: ssp.reverse := by simp
    have hch : Cat.chainE ws E₀ (ssp ++ [sd]) = Cat.cupChainR ws E₀ (sd :: ssp.reverse) := by
      rw [PlusCatalogue.chainE_eq_cupChainR, hrev]
    have hprevT : (runTgt W (Cat.cupChainR ws E₀ ssp.reverse) 0).map
        (fun vb => Cat.traceR ws W E₀ ssp.reverse vb.1) =
        T.map (CTag.interp ((runTgt W E₀ 0).map Prod.fst) labs) ++
          (((runTgt W E₀ 0).map Prod.fst).drop j).map Sum.inl := by
      rw [← PlusCatalogue.chainE_eq_cupChainR]; exact htt
    have hTl : (T.map (CTag.interp ((runTgt W E₀ 0).map Prod.fst) labs)).length = T.length := by simp
    have htt' : tracedTgt Cat ws E₀ (ssp ++ [sd]) =
        (T ++ blk).map (CTag.interp ((runTgt W E₀ 0).map Prod.fst) (labs ++ [c])) ++
          (((runTgt W E₀ 0).map Prod.fst).drop j).map Sum.inl := by
      unfold tracedTgt
      rw [hch, hrev, PlusCatalogue.traceR_runTgt_cons W E₀ ssp.reverse sd hlen0, List.map_take, List.map_drop,
        hprevT, hA, PlusCatalogue.cupLetters_traced,
        ← hTl, List.take_left, List.drop_left, hm]
      have e1 : T.map (CTag.interp ((runTgt W E₀ 0).map Prod.fst) (labs ++ [c])) =
          T.map (CTag.interp ((runTgt W E₀ 0).map Prod.fst) labs) :=
        List.map_congr_left fun t ht => interp_labs_append _ _ _ t (hcb t ht)
      have e2 : ∀ i, CTag.interp ((runTgt W E₀ 0).map Prod.fst) (labs ++ [c]) (CTag.cup labs.length i) = .inr (c, i) := by
        intro i; simp [CTag.interp]
      simp only [blk, List.map_append, e1, List.map_reverse, List.map_map, Function.comp_def, e2, List.append_assoc]
      rfl
    have hIp' : ∀ it ∈ Ip ++ [Item.node P false, Item.node P true], it.InProgram ws ∧ it.word ws ≠ [] := by
      intro it hi
      rcases List.mem_append.mp hi with hi | hi
      · exact hIp it hi
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · exact ⟨hPl, hPne⟩
        · refine ⟨hPl, ?_⟩
          simp only [Item.word]
          intro e
          have := congrArg List.length e
          rw [Decision.Even.Open.length_dualWord] at this
          exact hPne (List.eq_nil_of_length_eq_zero this)
    have hflP : flatLenItems (Cat := Cat) (ws := ws) [Item.node P false, Item.node P true] = nP + nP := by
      simp [flatLenItems, itemsWord, Item.word, Cat.flatW_append, length_flatW_dualWord, nP]
    have hlen' : (runTgt W (Cat.chainE ws E₀ (ssp ++ [sd])) 0).length =
        flatLenItems (Cat := Cat) (ws := ws) ((Ip ++ [Item.node P false, Item.node P true]) ++ its.flatten) := by
      rw [hch, PlusCatalogue.runTgt_cupChainR_cons]
      simp only [List.length_append]
      rw [hA, hB, flatLenItems_append', flatLenItems_append', hflP, hT]
      simp [PlusCatalogue.cupLetters, lettersAt, hm]
    have hT' : flatLenItems (Cat := Cat) (ws := ws) (Ip ++ [Item.node P false, Item.node P true]) = (T ++ blk).length := by
      rw [flatLenItems_append', hflP, hT]; simp [blk]
    have hcb' : ∀ t ∈ T ++ blk, t.cupBelow (labs ++ [c]).length := by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact cupBelow_mono (by simp) (hcb t ht)
      · simp only [blk, List.mem_append, List.mem_reverse, List.mem_map] at ht
        rcases ht with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> simp [CTag.cupBelow]
    have hcf' : ∀ c' ∈ Cat.cupFwdR ws W E₀ (ssp ++ [sd]).reverse, ∃ k i, CTag.cup k i ∈ T ++ blk ∧
        c' = ((labs ++ [c]).getD k 0, i) := by
      intro c' hc'
      rw [hrev] at hc'
      simp only [PlusCatalogue.cupFwdR, List.mem_append, List.mem_map, List.mem_range] at hc'
      rcases hc' with hc' | ⟨i, hi, rfl⟩
      · obtain ⟨k, i, hk, e⟩ := hcf c' hc'
        refine ⟨k, i, List.mem_append_left _ hk, ?_⟩
        rw [e]
        have := interp_labs_append ((runTgt W E₀ 0).map Prod.fst) labs [c] (CTag.cup k i) (hcb _ hk)
        simpa [CTag.interp] using this.symm
      · refine ⟨labs.length, i, List.mem_append_right _ ?_, by simp [c]⟩
        simp only [blk, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl ⟨i, by rw [← hm]; exact hi, rfl⟩
    have hcl' : ChainLens Cat ws E₀ (ssp ++ [sd]).reverse := by
      rw [hrev]
      intro s' ts' hsuf
      rcases List.suffix_cons_iff.mp hsuf with e | hsuf
      · obtain ⟨rfl, rfl⟩ := List.cons.inj e; exact hlen0
      · exact hcl s' ts' hsuf
    have hpw' : (labs ++ [c]).Pairwise (· < ·) := by
      refine List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      have := hlt a ha; simp only [c]; omega
    have hlt' : ∀ l ∈ labs ++ [c], l < leafCount (Cat.cupChainR ws E₀ (ssp ++ [sd]).reverse) := by
      rw [hrev]
      intro l hl
      have e : leafCount (Cat.cupChainR ws E₀ (sd :: ssp.reverse)) = leafCount (Cat.cupChainR ws E₀ ssp.reverse) +
          (leafCount (Cat.idPorts ws sd.1) + (1 + leafCount (Cat.idPorts ws sd.2.2))) := by
        simp [PlusCatalogue.cupChainR, PlusCatalogue.cupStepM, leafCount]
      rw [e]
      rcases List.mem_append.mp hl with hl | hl
      · have := hlt l hl; omega
      · simp only [List.mem_singleton] at hl; subst hl; simp only [c]; omega
    obtain ⟨labs'', hpre, H₁, H₂, H₃, H₄, H₅⟩ := trace_go A h (fun a ha => hc a (by simp [ha]))
      (fun Q hQ => hP Q (by simp [hQ])) (ssp ++ [sd]) (labs ++ [c]) (T ++ blk)
      (Ip ++ [Item.node P false, Item.node P true]) its j hf' hIp' hits hlen' htt' hT' hj hcb' hcf' hcl' hpw' hlt'
    have eT : T ++ tagsOf Cat ws (CAtom.cupA P :: CAtom.gapM (some P) :: CAtom.cupB P :: A) j labs.length =
        T ++ blk ++ tagsOf Cat ws A j (labs ++ [c]).length := by
      simp [tagsOf, blk, nP, List.append_assoc]
    have eS : ssp ++ cupChainData Cat ws (Ip ++ its.flatten)
        (atomCups ws (CAtom.cupA P :: CAtom.gapM (some P) :: CAtom.cupB P :: A) (itemsWord ws Ip).length) =
        ssp ++ [sd] ++ cupChainData Cat ws ((Ip ++ [Item.node P false, Item.node P true]) ++ its.flatten)
          (atomCups ws A (itemsWord ws (Ip ++ [Item.node P false, Item.node P true])).length) := by
      rw [hdata]; simp
    refine ⟨labs'', (List.prefix_append labs [c]).trans hpre, ?_, ?_, ?_, H₄, ?_⟩
    · rw [eS, eT]; exact H₁
    · rw [eS, eT]; exact H₂
    · rw [eS]; exact H₃
    · rw [eT]; exact H₅

/-- **The target of the content with the cups of its atoms placed, traced**: tag by tag of its atoms, every letter
of a cup of the chain at a tag of that cup, and the cuts of the chain take all the letters before them. -/
theorem trace_tags {A : List CAtom} (hA : Cupped A) (hc : ∀ a ∈ A, a.isCorner = false)
    (hP : ∀ P, CAtom.cupA P ∈ A → P < ws.length ∧ ws.word P ≠ []) {its : List (List Item)}
    (hf : List.Forall₂ (fun (a : CAtom) (l : List Item) => itemsWord ws l = a.word ws) (cleanA A) its)
    (hits : ∀ l ∈ its, ∀ it ∈ l, it.InProgram ws ∧ it.word ws ≠ [])
    (hlen : (runTgt (Cat.plusProgram ws) E₀ 0).length = flatLenItems (Cat := Cat) (ws := ws) its.flatten) :
    ∃ labs : List ℕ,
      tracedTgt Cat ws E₀ (cupChainData Cat ws its.flatten (atomCups ws A 0)) =
          (tagsOf Cat ws A 0 0).map (CTag.interp ((runTgt (Cat.plusProgram ws) E₀ 0).map Prod.fst) labs) ∧
        (∀ c ∈ Cat.cupFwdR ws (Cat.plusProgram ws) E₀ (cupChainData Cat ws its.flatten (atomCups ws A 0)).reverse,
          ∃ k i, CTag.cup k i ∈ tagsOf Cat ws A 0 0 ∧ c = (labs.getD k 0, i)) ∧
        ChainLens Cat ws E₀ (cupChainData Cat ws its.flatten (atomCups ws A 0)).reverse ∧
        labs.Pairwise (· < ·) ∧ ∀ t ∈ tagsOf Cat ws A 0 0, t.cupBelow labs.length := by
  have htt : tracedTgt Cat ws E₀ [] = ([] : List CTag).map (CTag.interp ((runTgt (Cat.plusProgram ws) E₀ 0).map Prod.fst) [])
      ++ (((runTgt (Cat.plusProgram ws) E₀ 0).map Prod.fst).drop 0).map Sum.inl := by
    simp [tracedTgt, PlusCatalogue.chainE, PlusCatalogue.traceR, Function.comp_def]
  obtain ⟨labs, -, h₁, h₂, h₃, h₄, h₅⟩ := trace_go A hA hc hP [] [] [] [] its 0 hf (by simp) hits
    (by simpa [PlusCatalogue.chainE] using hlen) htt (by simp [flatLenItems, itemsWord, PlusCatalogue.flatW])
    (by simp [hlen]) (by simp) (by simp [PlusCatalogue.cupFwdR]) (by
      intro s ts' h; simp at h) List.Pairwise.nil (by simp)
  refine ⟨labs, ?_, ?_, ?_, h₄, by simpa using h₅⟩
  · simpa [itemsWord] using h₁
  · simpa [itemsWord] using h₂
  · simpa [itemsWord] using h₃

end SymPlGH.Paper.Section14Record
