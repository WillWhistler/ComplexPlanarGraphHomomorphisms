module

public import SymPlGH.Even.Direct.LabelCarrySteps
public import SymPlGH.Even.Direct.White.WhitePetalLoop

/-!
# The labels through the loop of a white petal

Lemmas 14.11 and 14.34. The two corners
of the hub fuse into the loop (`ReplayTable.loopFuse`), and at a bare petal the corner of the hub leaves the root
(`ReplayTable.bareLoop`). Each is a region step on coupons whose ports carry no old letter, so it carries the labels
and the owner labels and keeps the replay facts (`ReplayTable.loopFuse_labelStep`, `ReplayTable.bareLoop_labelStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- The physical letters carry no old letter. -/
theorem not_old_strand (s : Bool) : ∀ a ∈ [(T.L.strand s,false)], (a : Letter).1 ∉ T.oldLetters := fun a ha => by
  rw [List.mem_singleton.mp ha]
  exact T.strand_not_old s

/-- The host letter is not an old letter. -/
theorem not_old_host : ∀ a ∈ [(T.L.host,false)], (a : Letter).1 ∉ T.oldLetters := fun a ha => by
  rw [List.mem_singleton.mp ha]
  exact T.host_not_old

/-- A COPY node and a corner are not strips. -/
theorem copyNode_ne_strip (legs : List ℕ) (l legIn yIn yOut legOut : ℕ) :
    copyNode T.L legs ≠ stripNode l legIn yIn yOut legOut :=
  ne_stripNode_of_unflagged (fun q hq => by
    simp only [copyNode, List.mem_map] at hq
    obtain ⟨_, _, rfl⟩ := hq
    rfl) _ _ _ _ _

/-- A corner node is not a strip node. -/
theorem cornerNode_ne_strip (c ℓ a b l legIn yIn yOut legOut : ℕ) :
    cornerNode c ℓ a b ≠ stripNode l legIn yIn yOut legOut :=
  ne_stripNode_of_unflagged (fun q hq => by
    simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rfl) _ _ _ _ _

/-- **The two corners of the hub fuse into a loop, carrying the labels** (Lemmas 14.11 and 14.34): a region step
on coupons whose ports carry no old letter, the host ribbon `h` between the two corners internal; it carries the labels
and the owner labels and keeps the replay facts with the same labelled letters. -/
theorem loopFuse_labelStep (st : MacroState) (wf : st.1.WellFormed) (s : Bool) (ℓ₁ ℓ₂ h a b : ℕ) (X : List ℕ)
    (Y : List MacroVertex)
    (hn : st.1.2.2.Perm ([copyNode T.L (ℓ₂ :: X),cornerNode (T.L.corner s) ℓ₁ a h,
      cornerNode (T.L.corner s) ℓ₂ h b] ++ Y))
    (distinct : [ℓ₁,ℓ₂,h,a,b].Nodup) (apart : ∀ e ∈ X, e ∉ [ℓ₁,ℓ₂,h])
    (w₁ : macroWord st.1 ℓ₁ = [(T.L.strand s,false)]) (w₂ : macroWord st.1 ℓ₂ = [(T.L.strand s,false)])
    (wX : ∀ o ∈ X, macroWord st.1 o = [(T.L.strand s,false)])
    (wh : macroWord st.1 h = [(T.L.host,false)]) (wa : macroWord st.1 a = [(T.L.host,false)])
    (wb : macroWord st.1 b = [(T.L.host,false)])
    (rec : WiringWellFormed st.wiring) {L : ℕ → LabelledWord} (lr : LabelReplay T st L) :
    LabelStep T listOne tsrc st (st.afterMove (T.loopFuse st.1 s ℓ₁ ℓ₂ h a b X) []) L := by
  set R := [copyNode T.L (ℓ₂ :: X),cornerNode (T.L.corner s) ℓ₁ a h,cornerNode (T.L.corner s) ℓ₂ h b] with hR
  set R' := [copyNode T.L (ℓ₁ :: ℓ₂ :: X),cornerNode (T.L.corner s) ℓ₂ a b] with hR'
  set m' := T.loopFuse st.1 s ℓ₁ ℓ₂ h a b X with hm'
  have sub : R.Subperm st.1.2.2 := (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have hS := T.loopFuse_spec st.1 wf s ℓ₁ ℓ₂ h a b X Y hn distinct apart w₁ w₂ wh wa wb
  obtain ⟨-,wf',-,-,names',keepW⟩ := hS
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at distinct
  obtain ⟨⟨n1,n2,n3,n4⟩,⟨k1,k2,k3⟩,⟨j1,j2⟩,-⟩ := distinct
  have hX : h ∉ X := fun hx => apart h hx (by simp)
  have countH : (portList R).count h = 2 := by
    simp only [hR,portList,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.count_append,ports_copyNode,
      cornerNode,List.map_cons,List.map_nil,List.count_cons,List.count_nil,List.count_eq_zero_of_not_mem hX]
    simp [Ne.symm n2,Ne.symm k1,j1,j2,Ne.symm j1,Ne.symm j2,n2,k1]
  have outside : ∀ v ∈ st.1.2.2, v ∉ R → ∀ q ∈ v.2, q.1 ∉ [h] := by
    intro v hv hvR q hq hqI
    rw [List.mem_singleton] at hqI
    exact eraseAll_away st.1 wf R sub q.1 (hqI ▸ countH) v (mem_eraseAll_keep _ _ hv hvR) (List.mem_map_of_mem hq)
  have hstep : RegionStep st (st.afterMove m' []) [] [] R R' [h] [] :=
    { drawing := by rw [Macro.extendWords_nil]; rfl
      strands := rfl
      wiring := rfl
      record := by rw [List.append_nil]; exact rec
      once := by simp [WritesOnce]
      wf := wf
      wf' := wf'
      nodes := fun v hv => sub.subset hv
      outside := outside
      outputs := fun ev hev => absurd hev List.not_mem_nil
      inputs := fun ev hev => absurd hev List.not_mem_nil
      ports := by
        intro v hv q hq hqI
        simp only [hR, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨_, List.mem_cons_self, by
            simp only [copyNode, List.mem_map] at hq ⊢
            obtain ⟨o, ho, rfl⟩ := hq
            exact ⟨o, List.mem_cons_of_mem _ ho, rfl⟩⟩
        · simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · exact ⟨_, List.mem_cons_self, by simp [copyNode]⟩
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [cornerNode]⟩
          · exact absurd (by simp) hqI
        · simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [cornerNode]⟩
          · exact absurd (by simp) hqI
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [cornerNode]⟩
      new := fun r hr => absurd hr List.not_mem_nil }
  have portsNoOld : ∀ v ∈ R', ∀ q ∈ v.2, ∀ x ∈ macroWord (st.afterMove m' []).1 q.1, x.1 ∉ T.oldLetters := by
    intro v hv q hq x hx
    have hx' : x ∈ macroWord m' q.1 := hx
    simp only [hR', List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · simp only [copyNode, List.mem_map] at hq
      obtain ⟨e, he, rfl⟩ := hq
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | he
      · rw [keepW _ n2, w₁] at hx'
        exact T.not_old_strand s x hx'
      · rw [keepW _ k1, w₂] at hx'
        exact T.not_old_strand s x hx'
      · rw [keepW _ (fun e => hX (e ▸ he)), wX _ he] at hx'
        exact T.not_old_strand s x hx'
    · simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · rw [keepW _ k1, w₂] at hx'
        exact T.not_old_strand s x hx'
      · rw [keepW _ (Ne.symm j1), wa] at hx'
        exact T.not_old_host x hx'
      · rw [keepW _ (Ne.symm j2), wb] at hx'
        exact T.not_old_host x hx'
  have hJON := hstep.no_old T listOne tsrc portsNoOld fun e he => absurd he List.not_mem_nil
  obtain ⟨j, o, n⟩ := hJON
  have strips := fun (hs : StripLabels T st) => hstep.stripLabels hs fun v hv _ sh legIn yIn yOut legOut hvs => by
    exfalso
    simp only [hR', List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact T.copyNode_ne_strip _ _ _ _ _ _ hvs
    · exact cornerNode_ne_strip _ _ _ _ _ _ _ _ _ hvs
  have c₁ : CarriesLabels T listOne tsrc st (st.afterMove m' []) := CarriesLabels.of_items ⟨hstep, j, o, n, strips⟩
  have o₁ : CarriesOwners T listOne tsrc st (st.afterMove m' []) := fun _ hs => hstep.ownerLabels_of_inl hs
    fun v hv => by
      simp only [hR', List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨T.L.copy, rfl⟩
      · exact ⟨T.L.corner s, rfl⟩
  have rep : ReplaysOn T.oldLetters m' L := by
    intro e he old
    obtain ⟨heS, heh⟩ := (names' e).mp he
    rw [keepW e heh] at old ⊢
    exact lr.replays e heS old
  have lr₁ : LabelReplay T (st.afterMove m' []) L := lr.step hstep rep
    (fun v hv recipe hr => by
      simp only [hR', List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> cases hr)
    (fun v hv sh legIn yIn yOut legOut hvs => by
      exfalso
      simp only [hR', List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact T.copyNode_ne_strip _ _ _ _ _ _ hvs
      · exact cornerNode_ne_strip _ _ _ _ _ _ _ _ _ hvs)
  exact ⟨⟨c₁, lr₁⟩, o₁⟩

/-- **The corner of the hub on a bare leg leaves the root, carrying the labels** (Lemma 14.11 with a
bare stem, Lemma 14.34): a region step on coupons whose ports carry no old letter, the leg `ℓ₁` of
the corner and the host ribbon `h`
between the two corners internal; it carries the labels and the owner labels and keeps the replay facts with the same
labelled letters. -/
theorem bareLoop_labelStep (st : MacroState) (wf : st.1.WellFormed) (s : Bool) (ℓ₁ ℓ₂ h a b : ℕ) (X₁ X₂ : List ℕ)
    (Y : List MacroVertex)
    (hn : st.1.2.2.Perm ([copyNode T.L (ℓ₂ :: (X₁ ++ ℓ₁ :: X₂)),cornerNode (T.L.corner s) ℓ₁ a h,
      cornerNode (T.L.corner s) ℓ₂ h b] ++ Y))
    (distinct : [ℓ₁,ℓ₂,h,a,b].Nodup) (apart : ∀ e ∈ X₁ ++ X₂, e ∉ [ℓ₁,ℓ₂,h])
    (w₁ : macroWord st.1 ℓ₁ = [(T.L.strand s,false)]) (w₂ : macroWord st.1 ℓ₂ = [(T.L.strand s,false)])
    (wX : ∀ o ∈ X₁ ++ X₂, macroWord st.1 o = [(T.L.strand s,false)])
    (wh : macroWord st.1 h = [(T.L.host,false)]) (wa : macroWord st.1 a = [(T.L.host,false)])
    (wb : macroWord st.1 b = [(T.L.host,false)])
    (rec : WiringWellFormed st.wiring) {L : ℕ → LabelledWord} (lr : LabelReplay T st L) :
    LabelStep T listOne tsrc st (st.afterMove (T.bareLoop st.1 s ℓ₁ ℓ₂ h a b X₁ X₂) []) L := by
  set R := [copyNode T.L (ℓ₂ :: (X₁ ++ ℓ₁ :: X₂)),cornerNode (T.L.corner s) ℓ₁ a h,
    cornerNode (T.L.corner s) ℓ₂ h b] with hR
  set R' := [copyNode T.L (ℓ₂ :: (X₁ ++ X₂)),cornerNode (T.L.corner s) ℓ₂ a b] with hR'
  set m' := T.bareLoop st.1 s ℓ₁ ℓ₂ h a b X₁ X₂ with hm'
  have sub : R.Subperm st.1.2.2 := (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have hS := T.bareLoop_spec st.1 wf s ℓ₁ ℓ₂ h a b X₁ X₂ Y hn distinct apart w₁ w₂ wh wa wb
  obtain ⟨-,wf',-,-,names',keepW⟩ := hS
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at distinct
  obtain ⟨⟨n1,n2,n3,n4⟩,⟨k1,k2,k3⟩,⟨j1,j2⟩,-⟩ := distinct
  have hX₁ : ℓ₁ ∉ X₁ ∧ h ∉ X₁ :=
    ⟨fun hx => apart ℓ₁ (List.mem_append_left _ hx) (by simp),fun hx => apart h (List.mem_append_left _ hx) (by simp)⟩
  have hX₂ : ℓ₁ ∉ X₂ ∧ h ∉ X₂ :=
    ⟨fun hx => apart ℓ₁ (List.mem_append_right _ hx) (by simp),
      fun hx => apart h (List.mem_append_right _ hx) (by simp)⟩
  have count2 : ∀ e ∈ [ℓ₁,h], (portList R).count e = 2 := by
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · simp only [hR,portList,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.count_append,ports_copyNode,
        cornerNode,List.map_cons,List.map_nil,List.count_cons,List.count_nil,
        List.count_eq_zero_of_not_mem hX₁.1,List.count_eq_zero_of_not_mem hX₂.1]
      simp [Ne.symm n1,Ne.symm n2,Ne.symm n3,Ne.symm n4]
    · simp only [hR,portList,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.count_append,ports_copyNode,
        cornerNode,List.map_cons,List.map_nil,List.count_cons,List.count_nil,
        List.count_eq_zero_of_not_mem hX₁.2,List.count_eq_zero_of_not_mem hX₂.2]
      simp [Ne.symm n2,Ne.symm k1,j1,j2,Ne.symm j1,Ne.symm j2,n2,k1]
  have outside : ∀ v ∈ st.1.2.2, v ∉ R → ∀ q ∈ v.2, q.1 ∉ [ℓ₁,h] := by
    intro v hv hvR q hq hqI
    exact eraseAll_away st.1 wf R sub q.1 (count2 q.1 hqI) v (mem_eraseAll_keep _ _ hv hvR) (List.mem_map_of_mem hq)
  have hstep : RegionStep st (st.afterMove m' []) [] [] R R' [ℓ₁,h] [] :=
    { drawing := by rw [Macro.extendWords_nil]; rfl
      strands := rfl
      wiring := rfl
      record := by rw [List.append_nil]; exact rec
      once := by simp [WritesOnce]
      wf := wf
      wf' := wf'
      nodes := fun v hv => sub.subset hv
      outside := outside
      outputs := fun ev hev => absurd hev List.not_mem_nil
      inputs := fun ev hev => absurd hev List.not_mem_nil
      ports := by
        intro v hv q hq hqI
        simp only [hR, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · simp only [copyNode, List.mem_map] at hq
          obtain ⟨o, ho, rfl⟩ := hq
          simp only [List.mem_cons, List.mem_append] at ho
          rcases ho with rfl | ho₁ | rfl | ho₂
          · exact ⟨_, List.mem_cons_self, by simp [copyNode]⟩
          · exact ⟨_, List.mem_cons_self, by simp [copyNode, ho₁]⟩
          · exact absurd (by simp) hqI
          · exact ⟨_, List.mem_cons_self, by simp [copyNode, ho₂]⟩
        · simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · exact absurd (by simp) hqI
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [cornerNode]⟩
          · exact absurd (by simp) hqI
        · simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [cornerNode]⟩
          · exact absurd (by simp) hqI
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [cornerNode]⟩
      new := fun r hr => absurd hr List.not_mem_nil }
  have portsNoOld : ∀ v ∈ R', ∀ q ∈ v.2, ∀ x ∈ macroWord (st.afterMove m' []).1 q.1, x.1 ∉ T.oldLetters := by
    intro v hv q hq x hx
    have hx' : x ∈ macroWord m' q.1 := hx
    simp only [hR', List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · simp only [copyNode, List.mem_map] at hq
      obtain ⟨e, he, rfl⟩ := hq
      rcases List.mem_cons.mp he with rfl | he
      · rw [keepW _ (by simp [Ne.symm n1,k1]), w₂] at hx'
        exact T.not_old_strand s x hx'
      · have he₁ : e ∉ [ℓ₁,h] := fun hI => apart e he (by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hI ⊢
          rcases hI with hI | hI
          · exact Or.inl hI
          · exact Or.inr (Or.inr hI))
        rw [keepW _ he₁, wX _ he] at hx'
        exact T.not_old_strand s x hx'
    · simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · rw [keepW _ (by simp [Ne.symm n1,k1]), w₂] at hx'
        exact T.not_old_strand s x hx'
      · rw [keepW _ (by simp [Ne.symm n3,Ne.symm j1]), wa] at hx'
        exact T.not_old_host x hx'
      · rw [keepW _ (by simp [Ne.symm n4,Ne.symm j2]), wb] at hx'
        exact T.not_old_host x hx'
  have hJON := hstep.no_old T listOne tsrc portsNoOld fun e he => absurd he List.not_mem_nil
  obtain ⟨j, o, n⟩ := hJON
  have strips := fun (hs : StripLabels T st) => hstep.stripLabels hs fun v hv _ sh legIn yIn yOut legOut hvs => by
    exfalso
    simp only [hR', List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact T.copyNode_ne_strip _ _ _ _ _ _ hvs
    · exact cornerNode_ne_strip _ _ _ _ _ _ _ _ _ hvs
  have c₁ : CarriesLabels T listOne tsrc st (st.afterMove m' []) := CarriesLabels.of_items ⟨hstep, j, o, n, strips⟩
  have o₁ : CarriesOwners T listOne tsrc st (st.afterMove m' []) := fun _ hs => hstep.ownerLabels_of_inl hs
    fun v hv => by
      simp only [hR', List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨T.L.copy, rfl⟩
      · exact ⟨T.L.corner s, rfl⟩
  have rep : ReplaysOn T.oldLetters m' L := by
    intro e he old
    obtain ⟨heS, heh⟩ := (names' e).mp he
    rw [keepW e heh] at old ⊢
    exact lr.replays e heS old
  have lr₁ : LabelReplay T (st.afterMove m' []) L := lr.step hstep rep
    (fun v hv recipe hr => by
      simp only [hR', List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> cases hr)
    (fun v hv sh legIn yIn yOut legOut hvs => by
      exfalso
      simp only [hR', List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact T.copyNode_ne_strip _ _ _ _ _ _ hvs
      · exact cornerNode_ne_strip _ _ _ _ _ _ _ _ _ hvs)
  exact ⟨⟨c₁, lr₁⟩, o₁⟩

end ReplayTable

end SymPlGH.Record.Direct
