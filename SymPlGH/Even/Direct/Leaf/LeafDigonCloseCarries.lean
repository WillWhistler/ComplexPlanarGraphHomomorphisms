module

public import SymPlGH.Even.Direct.Leaf.LeafDeleteLabels
public import SymPlGH.Even.Direct.Leaf.LeafDropChainLabels
public import SymPlGH.Even.Direct.Leaf.LeafDigonCloseFacts

/-!
# The closing of the digon carries the label invariants

Lemmas 14.7, 14.8, 14.9, 14.11, 14.23 and 14.34. After the sweep of a black leaf petal whose hub has
degree two, the closing goes by the endpoints that
received grafts: an endpoint with grafts whose corner reads its own host ribbon is cleared and its corner deleted with
its COPY leg (`ReplayTable.loopSide_carriesOwners`); an endpoint without graft is merged into the host identity first
(`ReplayTable.digonEnds_mergeClose_carriesOwners`); with no graft at all the chain of the other endpoint contracts and
its lone corner is deleted (`ReplayTable.digonEnds_none_carriesOwners`); with grafts at both endpoints both stems are
cleared and the face deleted (`ReplayTable.closeDigonBoth_carriesOwners`). Each carries the labels on states whose
strips carry equal replays, keeps the replay facts and carries the owner labels
(`ReplayTable.closeDigon_carriesOwners`).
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

/-- **An endpoint with grafts whose corner reads its own host ribbon is closed with the label invariants**
(Lemmas 14.7, 14.9, 14.23 and 14.34): its stem is cleared onto the legs of its grafted decoders at the step `K`,
and its corner is deleted with its COPY leg; the replay changes no label off the step. -/
theorem loopSide_carriesOwners (st : MacroState) (wf : st.1.WellFormed) (t : Bool) (B : GraftSide) (a : ℕ)
    (Y : List MacroVertex) (base K e₀ : ℕ)
    (hn : st.1.2.2.Perm ([copyNode T.L (B.n :: B.others),stripNode (T.strip t) B.ℓ B.y₁ B.y₂ B.n] ++
      ([cornerNode (T.L.corner t) B.ℓ a a] ++ Y)))
    (one : B.others ≠ []) (nd : (B.others ++ [B.n,B.ℓ,B.y₁,B.y₂]).Nodup) (ℓa : B.ℓ ≠ a)
    (wB : T.GraftSideWords (macroWord st.1) t B)
    (wO : ∀ o ∈ B.others, macroWord st.1 o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ st.1.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : st.1.1.word e₀ = []) (helen : e₀ < st.1.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (rec : WiringWellFormed (st.wiring ++ clearStepEvents st.1 base K B.others [(B.y₁,B.y₂,B.ℓ,false)]))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (emptyL : ∀ j, L (sweepName base K j) = []) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.closeLoopSide st.1 t B a base K e₀)
        (clearStepEvents st.1 base K B.others [(B.y₁,B.y₂,B.ℓ,false)])) ∧
      LabelReplay T (st.afterMove (T.closeLoopSide st.1 t B a base K e₀)
          (clearStepEvents st.1 base K B.others [(B.y₁,B.y₂,B.ℓ,false)]))
        (replayRecord L (clearStepEvents st.1 base K B.others [(B.y₁,B.y₂,B.ℓ,false)])) ∧
      ∀ x, (∀ j, x ≠ sweepName base K j) →
        replayRecord L (clearStepEvents st.1 base K B.others [(B.y₁,B.y₂,B.ℓ,false)]) x = L x) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.closeLoopSide st.1 t B a base K e₀)
        (clearStepEvents st.1 base K B.others [(B.y₁,B.y₂,B.ℓ,false)])) := by
  obtain ⟨wℓ,wn,wy,oldY,basedY⟩ := wB
  have hnS : st.1.2.2.Perm ([copyNode T.L ((GraftSide.asSide B).n :: B.others),
      stripNode (T.strip t) (GraftSide.asSide B).ℓ (GraftSide.asSide B).y₁ (GraftSide.asSide B).y₂
        (GraftSide.asSide B).n] ++ ([cornerNode (T.L.corner t) B.ℓ a a] ++ Y)) := hn
  have spec := T.clearSide_spec st.1 wf t (GraftSide.asSide B) B.others _ base K e₀ one hnS nd wℓ wn wO wy oldY basedY
    fresh empty helen mates
  simp only [GraftSide.asSide] at spec
  obtain ⟨-,wf₂,⟨J₂,n₂⟩,-,-,legs₂,legsJ₂,-,-,-,-⟩ := spec
  set m₂ := T.clearOpt st.1 t B.n [(B.y₁,B.y₂,B.ℓ,false)] (clearChain base K B.others 0) (sweepName base K 0)
    (chainOut (sweepName base K 0) (clearChain base K B.others 0)) e₀ with hm₂
  set oy := (clearChain base K B.others 0).map (·.2.1) with hoy
  have p : m₂.2.2.Perm ([copyNode T.L (B.ℓ :: oy),cornerNode (T.L.corner t) B.ℓ a a] ++ (Y ++ J₂)) := by
    refine n₂.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,List.append_assoc]
    omega
  have subL : [copyNode T.L (B.ℓ :: oy),cornerNode (T.L.corner t) B.ℓ a a].Subperm m₂.2.2 :=
    (List.sublist_append_left _ _).subperm.trans p.symm.subperm
  have newK : ∀ j, sweepName base K j ∉ st.1.2.1.map Prod.fst := sweepName_not_mem st.1 base K fresh
  have ℓIn : B.ℓ ∈ st.1.2.1.map Prod.fst :=
    wf.ports (stripNode (T.strip t) B.ℓ B.y₁ B.y₂ B.n) (hn.symm.subset (by simp)) (B.ℓ, false) (by simp [stripNode])
  have aIn : a ∈ st.1.2.1.map Prod.fst :=
    wf.ports (cornerNode (T.L.corner t) B.ℓ a a) (hn.symm.subset (by simp)) (a, false) (by simp [cornerNode])
  have away : ∀ o ∈ oy, o ≠ B.ℓ ∧ o ≠ a := fun o ho => by
    obtain ⟨j, hj⟩ := legsJ₂ o ho
    exact ⟨fun e => newK j (hj ▸ e ▸ ℓIn), fun e => newK j (hj ▸ e ▸ aIn)⟩
  -- the clearing of the stem
  obtain ⟨⟨c₁, lr₁, off₁⟩, ow₁⟩ := T.clearSide_carriesOwners listOne tsrc st wf t (GraftSide.asSide B) B.others _ base
    K e₀ one hnS nd wℓ wn wO wy oldY basedY fresh empty helen mates rec lr emptyL
  simp only [GraftSide.asSide] at c₁ lr₁ off₁ ow₁
  -- the deletion of the corner on its host loop
  obtain ⟨⟨c₂, lr₂⟩, ow₂⟩ := T.deleteLoop_carriesOwners listOne tsrc
    (st.afterMove m₂ (clearStepEvents st.1 base K B.others [(B.y₁,B.y₂,B.ℓ,false)])) t B.ℓ a oy rec wf₂ subL ℓa away
    legs₂ lr₁
  have e : (st.afterMove m₂ (clearStepEvents st.1 base K B.others [(B.y₁,B.y₂,B.ℓ,false)])).afterMove
      (T.deleteLoop (st.afterMove m₂ (clearStepEvents st.1 base K B.others [(B.y₁,B.y₂,B.ℓ,false)])).1 t B.ℓ a oy)
      [] = st.afterMove (T.closeLoopSide st.1 t B a base K e₀)
        (clearStepEvents st.1 base K B.others [(B.y₁,B.y₂,B.ℓ,false)]) := by
    simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_nil]
    rfl
  exact ⟨⟨(c₁.trans c₂).of_eq e, lr₂.of_eq e, off₁⟩, (CarriesOwners.trans c₁ ow₁ ow₂).of_eq e⟩

/-- **The merge of the endpoint `A` without graft into the host identity, then the closing of `B` on its host loop,
carry the labels on states whose strips carry equal replays, keep the replay facts and carry the owner labels**
(Lemmas 14.8, 14.9, 14.23 and 14.34). -/
theorem digonEnds_mergeClose_carriesOwners (st : MacroState) (tA tB : Bool) (A B : GraftSide) (a b : ℕ)
    (X : List MacroVertex) (base e₀ k : ℕ) (E : T.DigonEnds st.1 tA tB A B a b X base e₀ k)
    (bareA : A.others = []) (oneB : B.others ≠ [])
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let mA := st.1.mergeRegion (T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)])
      (linkLegs A.n [(A.y₁,A.y₂,A.ℓ,false)]) (stemPairs a b [(A.y₁,A.y₂,A.ℓ,false)])
    let CE := clearStepEvents mA base k B.others [(B.y₁,B.y₂,B.ℓ,false)]
    WiringWellFormed (st.wiring ++ CE) →
    ∀ {L : ℕ → LabelledWord}, LabelReplay T st L → (∀ j, L (sweepName base k j) = []) →
      (CarriesLabelsOn T listOne tsrc st (st.afterMove (T.closeLoopSide mA tB B a base k e₀) CE) ∧
        LabelReplay T (st.afterMove (T.closeLoopSide mA tB B a base k e₀) CE) (replayRecord L CE)) ∧
        CarriesOwners T listOne tsrc st (st.afterMove (T.closeLoopSide mA tB B a base k e₀) CE) := by
  intro mA CE rec L lr emptyL
  obtain ⟨-,wf₁,hn₁,keep₁,names₁,prog₁,-⟩ := T.digonEnds_mergeA st.1 tA tB A B a b X base e₀ k E bareA
  obtain ⟨ndB,-,-,apart,othApart⟩ := E.loop_facts T
  have names := E.namesIn T
  obtain ⟨vℓ,vn,vy,vold,vbased⟩ := E.wordsA
  have ndAll := E.nd
  have sub : ∀ l : List ℕ, (∀ x, l.count x ≤ (graftNames A ++ graftNames B ++ [a,b]).count x) → l.Nodup :=
    fun l h => nodup_of_count_le ndAll h
  have stemEq : T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)] = T.graftSideNodes tA A a b := by
    simp [stemRegion,graftSideNodes,bareA,linkNodes,linkEnd]
  have hn₀ : st.1.2.2.Perm (T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)] ++ (T.graftSideNodes tB B b a ++ X)) := by
    rw [stemEq,← List.append_assoc]; exact E.nodes
  have nd₀ : (a :: b :: (linkLegs A.n [(A.y₁,A.y₂,A.ℓ,false)] ++ chainYs [(A.y₁,A.y₂,A.ℓ,false)])).Nodup :=
    sub _ fun x => by
      simp only [linkLegs,chainYs,List.flatMap_cons,List.flatMap_nil,List.append_nil,graftNames,List.count_cons,
        List.count_append,List.count_nil]
      omega
  have cw₀ : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand tA) A.n [(A.y₁,A.y₂,A.ℓ,false)] := by
    refine ⟨fun e he => ?_,fun l hl => ?_⟩
    · simp only [linkLegs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · exact vn
      · exact vℓ
    · rw [List.mem_singleton] at hl
      subst hl
      exact ⟨vy,vold,vbased⟩
  set m₁ := st.1.mergeRegion (T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)]) (linkLegs A.n [(A.y₁,A.y₂,A.ℓ,false)])
    (stemPairs a b [(A.y₁,A.y₂,A.ℓ,false)]) with hm₁
  have kB : ∀ x ∈ [B.n,B.ℓ,B.y₁,B.y₂,a], x ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ x = macroWord st.1 x := fun x hx =>
    keep₁ x (names x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [graftNames])) (apart x hx)
  obtain ⟨bℓ,bn,by',bold,bbased⟩ := E.wordsB
  have wB : T.GraftSideWords (macroWord m₁) tB B :=
    ⟨by rw [(kB B.ℓ (by simp)).2]; exact bℓ,by rw [(kB B.n (by simp)).2]; exact bn,
      by rw [(kB B.y₂ (by simp)).2,(kB B.y₁ (by simp)).2]; exact by',by rw [(kB B.y₁ (by simp)).2]; exact bold,
      by rw [(kB B.y₁ (by simp)).2]; exact bbased⟩
  have wO : ∀ o ∈ B.others, macroWord m₁ o = [(T.L.strand tB,false)] := fun o ho => by
    rw [(keep₁ o (names o (List.mem_append_right _ (List.mem_append_right _ ho))) (othApart o ho)).2]
    exact E.othersB o ho
  have fresh₁ : ∀ e ∈ m₁.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < k ∧ e = sweepName base k' j := fun e he =>
    E.fresh e (names₁ e he)
  have emp₁ : m₁.1.word e₀ = [] := by rw [prog₁]; exact E.empty.1
  have len₁ : e₀ < m₁.1.length := by rw [prog₁]; exact E.empty.2
  obtain ⟨-, ℓa, -, -, -⟩ := E.loop_facts T
  -- the merge of the endpoint without graft
  obtain ⟨⟨c₁, lr₁⟩, ow₁⟩ := T.mergeStem_carriesOwners listOne tsrc st E.wf tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)] _ hn₀
    nd₀ cw₀ E.hostA E.hostB lr
  -- the closing of `B` on its host loop
  obtain ⟨⟨c₂, lr₂, -⟩, ow₂⟩ := T.loopSide_carriesOwners listOne tsrc (st.afterMove m₁ []) wf₁ tB B a _ base k e₀ hn₁
    oneB ndB ℓa wB wO fresh₁ emp₁ len₁ mates (by rw [MacroState.wiring_afterMove, List.append_nil]; exact rec) lr₁
    emptyL
  have e : (st.afterMove m₁ []).afterMove (T.closeLoopSide (st.afterMove m₁ []).1 tB B a base k e₀)
      (clearStepEvents (st.afterMove m₁ []).1 base k B.others [(B.y₁,B.y₂,B.ℓ,false)]) =
      st.afterMove (T.closeLoopSide m₁ tB B a base k e₀)
        (clearStepEvents m₁ base k B.others [(B.y₁,B.y₂,B.ℓ,false)]) := by
    rw [MacroState.afterMove_afterMove, List.nil_append]
    rfl
  exact ⟨⟨(c₁.trans c₂.on).of_eq e, lr₂.of_eq e⟩, (CarriesOwners.trans_on c₁ ow₁ ow₂).of_eq e⟩

/-- **With neither endpoint grafted the closing carries the labels on states whose strips carry equal replays,
keeps the replay facts and carries the owner labels** (Lemmas 14.9, 14.11, 14.23 and 14.34): the merge of the
endpoint `A`, the contraction of the chain of `B` and the deletion of its lone corner, with no event. -/
theorem digonEnds_none_carriesOwners (st : MacroState) (tA tB : Bool) (A B : GraftSide) (a b : ℕ)
    (X : List MacroVertex) (base e₀ k : ℕ) (E : T.DigonEnds st.1 tA tB A B a b X base e₀ k)
    (bareA : A.others = []) (bareB : B.others = []) (rec : WiringWellFormed st.wiring)
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) :
    let mN := T.deleteLoneCorner (T.dropChain (st.1.mergeRegion (T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)])
      (linkLegs A.n [(A.y₁,A.y₂,A.ℓ,false)]) (stemPairs a b [(A.y₁,A.y₂,A.ℓ,false)])) tB B.n
      [(B.y₁,B.y₂,B.ℓ,false)]) tB B.ℓ a
    (CarriesLabelsOn T listOne tsrc st (st.afterMove mN []) ∧ LabelReplay T (st.afterMove mN []) L) ∧
      CarriesOwners T listOne tsrc st (st.afterMove mN []) := by
  intro mN
  obtain ⟨-,wf₁,hn₁,keep₁,-,-,-⟩ := T.digonEnds_mergeA st.1 tA tB A B a b X base e₀ k E bareA
  obtain ⟨-,-,-,apart,-⟩ := E.loop_facts T
  have names := E.namesIn T
  obtain ⟨vℓ,vn,vy,vold,vbased⟩ := E.wordsA
  have ndAll := E.nd
  have sub : ∀ l : List ℕ, (∀ x, l.count x ≤ (graftNames A ++ graftNames B ++ [a,b]).count x) → l.Nodup :=
    fun l h => nodup_of_count_le ndAll h
  have stemEq : T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)] = T.graftSideNodes tA A a b := by
    simp [stemRegion,graftSideNodes,bareA,linkNodes,linkEnd]
  have hn₀ : st.1.2.2.Perm (T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)] ++ (T.graftSideNodes tB B b a ++ X)) := by
    rw [stemEq,← List.append_assoc]; exact E.nodes
  have nd₀ : (a :: b :: (linkLegs A.n [(A.y₁,A.y₂,A.ℓ,false)] ++ chainYs [(A.y₁,A.y₂,A.ℓ,false)])).Nodup :=
    sub _ fun x => by
      simp only [linkLegs,chainYs,List.flatMap_cons,List.flatMap_nil,List.append_nil,graftNames,List.count_cons,
        List.count_append,List.count_nil]
      omega
  have cw₀ : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand tA) A.n [(A.y₁,A.y₂,A.ℓ,false)] := by
    refine ⟨fun e he => ?_,fun l hl => ?_⟩
    · simp only [linkLegs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · exact vn
      · exact vℓ
    · rw [List.mem_singleton] at hl
      subst hl
      exact ⟨vy,vold,vbased⟩
  set m₁ := st.1.mergeRegion (T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)]) (linkLegs A.n [(A.y₁,A.y₂,A.ℓ,false)])
    (stemPairs a b [(A.y₁,A.y₂,A.ℓ,false)]) with hm₁
  have kB : ∀ x ∈ [B.n,B.ℓ,B.y₁,B.y₂,a], x ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ x = macroWord st.1 x := fun x hx =>
    keep₁ x (names x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [graftNames])) (apart x hx)
  obtain ⟨bℓ,bn,by',bold,bbased⟩ := E.wordsB
  set links : List StripLink := [(B.y₁,B.y₂,B.ℓ,false)] with hlinks
  set Y := X.map (renameNode (mergeRename (stemPairs a b [(A.y₁,A.y₂,A.ℓ,false)]))) with hY
  have hnD : m₁.2.2.Perm ((copyNode T.L [B.n] :: linkNodes (T.strip tB) B.n links) ++
      (cornerNode (T.L.corner tB) B.ℓ a a :: Y)) := by
    refine hn₁.trans ?_
    simp only [bareB,hlinks,linkNodes,Bool.false_eq_true,↓reduceIte,List.cons_append,List.nil_append]
    exact List.Perm.refl _
  have ndB4 : [B.n,B.ℓ,B.y₁,B.y₂].Nodup := nodup_of_count_le E.nd fun x => by
    simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
  have ndD : (linkLegs B.n links ++ chainYs links).Nodup := by
    simpa [hlinks,linkLegs,chainYs] using ndB4
  have cwD : ChainWords (macroWord m₁) T.oldLetters T.letterPath (T.L.strand tB) B.n links := by
    refine ⟨fun e he => ?_,fun l hl => ?_⟩
    · simp only [hlinks,linkLegs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · rw [(kB _ (by simp)).2]; exact bn
      · rw [(kB _ (by simp)).2]; exact bℓ
    · rw [hlinks,List.mem_singleton] at hl
      subst hl
      exact ⟨by rw [(kB B.y₂ (by simp)).2,(kB B.y₁ (by simp)).2]; exact by',
        by rw [(kB B.y₁ (by simp)).2]; exact bold,by rw [(kB B.y₁ (by simp)).2]; exact bbased⟩
  have a2 : a ≠ B.y₂ := by
    have h := nodup_of_count_le E.nd (l' := [B.y₂,a]) fun x => by
      simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    simp only [List.nodup_cons,List.mem_singleton,List.not_mem_nil,List.nodup_nil,and_true] at h
    exact Ne.symm h.1
  have a1 : a ≠ B.y₁ := by
    have h := nodup_of_count_le E.nd (l' := [B.y₁,a]) fun x => by
      simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    simp only [List.nodup_cons,List.mem_singleton,List.not_mem_nil,List.nodup_nil,and_true] at h
    exact Ne.symm h.1
  have hC : ∀ n ∈ (cornerNode (T.L.corner tB) B.ℓ a a).2.map Prod.fst, n ∉ chainYs links := by
    intro n hn hy
    have nd4 := ndB4
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at nd4
    simp only [cornerNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hn
    simp only [hlinks,chainYs,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_cons,
      List.not_mem_nil,or_false] at hy
    rcases hn with rfl | rfl | rfl <;> rcases hy with h | h
    · exact nd4.2.1.1 h
    · exact nd4.2.1.2 h
    · exact a1 h
    · exact a2 h
    · exact a1 h
    · exact a2 h
  obtain ⟨nD,-,-,-⟩ := T.dropChain_spec m₁ tB B.n links (cornerNode (T.L.corner tB) B.ℓ a a :: Y) hnD
  have wfD := T.dropChain_wellFormed m₁ wf₁ tB B.n links (cornerNode (T.L.corner tB) B.ℓ a a :: Y) hnD ndD
  have endEq : linkEnd B.n links = B.ℓ := by simp [hlinks,linkEnd]
  have pairsEq : chainPairs links = [(B.y₁,B.y₂)] := by simp [hlinks,chainPairs]
  have ρc : renameNode (mergeRename (chainPairs links)) (cornerNode (T.L.corner tB) B.ℓ a a) =
      cornerNode (T.L.corner tB) B.ℓ a a := by
    refine renameNode_eq_self _ _ fun p hp => ?_
    rw [pairsEq]
    simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp
    have nd4 := ndB4
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at nd4
    rcases hp with rfl | rfl | rfl <;> refine mergeRename_off_snd _ _ ?_ <;> simp
    · exact nd4.2.1.2
    · exact a2
    · exact a2
  have subL : [copyNode T.L [B.ℓ],cornerNode (T.L.corner tB) B.ℓ a a].Subperm
      (T.dropChain m₁ tB B.n links).2.2 := by
    refine List.Subperm.trans ?_ nD.symm.subperm
    rw [List.map_cons,ρc,endEq]
    refine (List.subperm_ext_iff.mpr fun v _ => ?_)
    simp only [List.count_append,List.count_cons,List.count_nil]
    split_ifs <;> omega
  obtain ⟨-, ℓa, -, -, -⟩ := E.loop_facts T
  -- the merge of the endpoint `A`
  obtain ⟨⟨c₁, lr₁⟩, ow₁⟩ := T.mergeStem_carriesOwners listOne tsrc st E.wf tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)] _ hn₀
    nd₀ cw₀ E.hostA E.hostB lr
  -- the contraction of the chain of `B`
  obtain ⟨⟨c₂, lr₂⟩, ow₂⟩ := T.dropChain_carriesOwners listOne tsrc (st.afterMove m₁ []) wf₁ tB B.n links _ hnD ndD
    cwD lr₁
  -- the deletion of the lone corner of `B`
  obtain ⟨⟨c₃, lr₃⟩, ow₃⟩ := T.deleteLoneCorner_carriesOwners listOne tsrc
    ((st.afterMove m₁ []).afterMove (T.dropChain m₁ tB B.n links) []) tB B.ℓ a
    (by simp only [MacroState.wiring_afterMove, List.append_nil]; exact rec) wfD subL ℓa lr₂
  have e : ((st.afterMove m₁ []).afterMove (T.dropChain m₁ tB B.n links) []).afterMove
      (T.deleteLoneCorner ((st.afterMove m₁ []).afterMove (T.dropChain m₁ tB B.n links) []).1 tB B.ℓ a) [] =
      st.afterMove (T.deleteLoneCorner (T.dropChain m₁ tB B.n links) tB B.ℓ a) [] := by
    simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_nil]
  exact ⟨⟨((c₁.trans c₂).trans c₃.on).of_eq e, lr₃.of_eq e⟩,
    (CarriesOwners.trans_on (c₁.trans c₂) (CarriesOwners.trans_on c₁ ow₁ ow₂) ow₃).of_eq e⟩

/-- **With grafts at both endpoints the closing carries the labels and the owner labels and keeps the replay facts**
(Lemmas 14.7, 14.9, 14.23 and 14.34): the clearing of the stem of the leaf at the step `k`, that of the stem of
the hub at the step `k + 1` and the deletion of the face, with the labelled letters empty on the names of the steps
from `k` on. -/
theorem closeDigonBoth_carriesOwners (st : MacroState) (s : Bool) (U V : GraftSide) (uIn w base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepStateT st.1 s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oneU : U.others ≠ []) (oneV : V.others ≠ []) :
    let EVB := clearStepEvents st.1 base k V.others [(V.y₁,V.y₂,V.ℓ,false)] ++
      clearStepEvents (T.clearOpt st.1 (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
        (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀) base (k+1)
        U.others [(U.y₁,U.y₂,U.ℓ,false)]
    WiringWellFormed (st.wiring ++ EVB) →
    ∀ {L : ℕ → LabelledWord}, LabelReplay T st L → (∀ k' j, k ≤ k' → L (sweepName base k' j) = []) →
      (CarriesLabels T listOne tsrc st (st.afterMove (T.closeDigonBoth st.1 s U V uIn w base k e₀) EVB) ∧
        LabelReplay T (st.afterMove (T.closeDigonBoth st.1 s U V uIn w base k e₀) EVB) (replayRecord L EVB)) ∧
        CarriesOwners T listOne tsrc st (st.afterMove (T.closeDigonBoth st.1 s U V uIn w base k e₀) EVB) := by
  intro EVB rec L lr emptyL
  have E := St.ends_vu
  obtain ⟨uℓ,un,uy,uold,ubased⟩ := E.wordsB
  obtain ⟨vℓ,vn,vy,vold,vbased⟩ := E.wordsA
  have names := E.namesIn T
  have ndAll := E.nd
  have sub : ∀ l : List ℕ, (∀ x, l.count x ≤ (graftNames V ++ graftNames U ++ [w,uIn]).count x) → l.Nodup :=
    fun l h => nodup_of_count_le ndAll h
  have inN : ∀ x ∈ [V.n,V.ℓ,V.y₁,V.y₂,U.n,U.ℓ,U.y₁,U.y₂,w,uIn], x ∈ st.1.2.1.map Prod.fst := fun x hx =>
    names x (List.mem_append_left _ (by simpa [graftNames] using hx))
  have othOut : ∀ o ∈ V.others ++ U.others, o ∉ graftNames V ++ graftNames U ++ [w,uIn] := E.others
  have ndOV : V.others.Nodup := (List.nodup_append.mp E.othersNd).1
  have ndOU : U.others.Nodup := (List.nodup_append.mp E.othersNd).2.1
  have ndV : (V.others ++ [V.n,V.ℓ,V.y₁,V.y₂]).Nodup := by
    have h₁ := sub [V.n,V.ℓ,V.y₁,V.y₂] fun x => by
      simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    refine List.nodup_append.mpr ⟨ndOV,h₁,fun a ha b hb e => ?_⟩
    subst e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    exact othOut a (List.mem_append_left _ ha) (by
      rcases hb with rfl | rfl | rfl | rfl <;> simp [graftNames])
  have ndU : (U.others ++ [U.n,U.ℓ,U.y₁,U.y₂]).Nodup := by
    have h₁ := sub [U.n,U.ℓ,U.y₁,U.y₂] fun x => by
      simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    refine List.nodup_append.mpr ⟨ndOU,h₁,fun a ha b hb e => ?_⟩
    subst e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    exact othOut a (List.mem_append_right _ ha) (by
      rcases hb with rfl | rfl | rfl | rfl <;> simp [graftNames])
  -- the clearing of the stem of `V`
  have hnV : st.1.2.2.Perm ([copyNode T.L ((GraftSide.asSide V).n :: V.others),
      stripNode (T.strip (!s)) (GraftSide.asSide V).ℓ (GraftSide.asSide V).y₁ (GraftSide.asSide V).y₂
        (GraftSide.asSide V).n] ++ ([cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ T.graftSideNodes s U uIn w ++ X)) := by
    refine E.nodes.trans ?_
    simp only [graftSideNodes,GraftSide.asSide,List.cons_append,List.nil_append]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]
  have st₁ := fun (R : RouteTyping) (P : T.PhysicalOne R) => T.clearSide_typed R P st.1 E.wf (!s) (GraftSide.asSide V)
    V.others _ base k e₀ oneV hnV ndV vℓ vn vy vold
    vbased E.fresh E.empty.1 E.empty.2
  have spec₁ := T.clearSide_spec st.1 E.wf (!s) (GraftSide.asSide V) V.others _ base k e₀ oneV hnV ndV vℓ vn
    E.othersA vy vold vbased E.fresh E.empty.1 E.empty.2 mates
  simp only [GraftSide.asSide] at spec₁ st₁
  have val₁ := spec₁.1
  obtain ⟨-,wf₁,⟨J₁,n₁⟩,keep₁,fresh₁,legs₁,legsJ₁,ndox,legsNe₁,emp₁,len₁⟩ := spec₁
  obtain ⟨m₁,hm₁⟩ : ∃ m₁, m₁ = T.clearOpt st.1 (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀ := ⟨_,rfl⟩
  rw [← hm₁] at wf₁ n₁ keep₁ fresh₁ legs₁ emp₁ len₁ val₁
  obtain ⟨ox,hox⟩ : ∃ ox, ox = (clearChain base k V.others 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hox] at n₁ legs₁ legsJ₁ legsNe₁ ndox
  have newK : ∀ j, sweepName base k j ∉ st.1.2.1.map Prod.fst := sweepName_not_mem st.1 base k E.fresh
  have newK₁ : ∀ j, sweepName base (k+1) j ∉ st.1.2.1.map Prod.fst :=
    sweepName_not_mem st.1 base (k+1) fun e he => (E.fresh e he).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
  have vnOut : ∀ x ∈ [U.n,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w], x ≠ V.n := by
    have h₁ := sub [V.n,U.n,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w] fun x => by
      simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    exact fun x hx e => (List.nodup_cons.mp h₁).1 (e ▸ hx)
  have k₁ : ∀ x ∈ [U.n,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w], x ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ x = macroWord st.1 x := by
    intro x hx
    refine keep₁ x ?_ (vnOut x hx)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact inN _ (by simp)
  have kO₁ : ∀ o ∈ U.others, macroWord m₁ o = macroWord st.1 o := fun o ho =>
    (keep₁ o (names o (List.mem_append_right _ (List.mem_append_right _ ho))) fun e =>
      othOut o (List.mem_append_right _ ho) (by rw [e]; simp [graftNames])).2
  -- the clearing of the stem of `U`
  have hnU : m₁.2.2.Perm ([copyNode T.L ((GraftSide.asSide U).n :: U.others),
      stripNode (T.strip s) (GraftSide.asSide U).ℓ (GraftSide.asSide U).y₁ (GraftSide.asSide U).y₂
        (GraftSide.asSide U).n] ++
      ([cornerNode (T.L.corner (!s)) V.ℓ w uIn,cornerNode (T.L.corner s) U.ℓ uIn w] ++ X ++
        (J₁ ++ [copyNode T.L (V.ℓ :: ox)]))) := by
    refine n₁.trans ?_
    simp only [graftSideNodes,GraftSide.asSide,List.cons_append,List.nil_append,List.append_assoc]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]; omega
  have w₁ := fun x hx => (k₁ x hx).2
  have wOU' : ∀ o ∈ U.others, macroWord m₁ o = [(T.L.strand s,false)] := fun o ho => by
    rw [kO₁ o ho]; exact E.othersB o ho
  have uℓ₁ : macroWord m₁ (GraftSide.asSide U).ℓ = [(T.L.strand s,false)] := by
    show macroWord m₁ U.ℓ = _; rw [w₁ U.ℓ (by simp)]; exact uℓ
  have un₁ : macroWord m₁ (GraftSide.asSide U).n = [(T.L.strand s,false)] := by
    show macroWord m₁ U.n = _; rw [w₁ U.n (by simp)]; exact un
  have uy₁ : macroWord m₁ (GraftSide.asSide U).y₂ = macroWord m₁ (GraftSide.asSide U).y₁ := by
    show macroWord m₁ U.y₂ = macroWord m₁ U.y₁; rw [w₁ U.y₂ (by simp),w₁ U.y₁ (by simp)]; exact uy
  have uold₁ : ∀ a ∈ macroWord m₁ (GraftSide.asSide U).y₁, a.1 ∈ T.oldLetters := by
    show ∀ a ∈ macroWord m₁ U.y₁, _; rw [w₁ U.y₁ (by simp)]; exact uold
  have ubased₁ : PathChain T.letterPath 1 (macroWord m₁ (GraftSide.asSide U).y₁) := by
    show PathChain _ _ (macroWord m₁ U.y₁); rw [w₁ U.y₁ (by simp)]; exact ubased
  have ndU' : (U.others ++ [(GraftSide.asSide U).n,(GraftSide.asSide U).ℓ,(GraftSide.asSide U).y₁,
      (GraftSide.asSide U).y₂]).Nodup := ndU
  have st₂ := fun (R : RouteTyping) (P : T.PhysicalOne R) => T.clearSide_typed R P m₁ wf₁ s (GraftSide.asSide U)
    U.others _ base (k+1) e₀ oneU hnU ndU' uℓ₁ un₁ uy₁
    uold₁ ubased₁ fresh₁ emp₁ len₁
  have spec₂ := T.clearSide_spec m₁ wf₁ s (GraftSide.asSide U) U.others _ base (k+1) e₀ oneU hnU ndU' uℓ₁ un₁ wOU'
    uy₁ uold₁ ubased₁ fresh₁ emp₁ len₁ mates
  simp only [GraftSide.asSide] at spec₂ st₂
  have val₂ := spec₂.1
  obtain ⟨-,wf₂,⟨J₂,n₂⟩,keep₂,-,legs₂,legsJ₂,ndoy,legsNe₂,-,-⟩ := spec₂
  obtain ⟨m₂,hm₂⟩ : ∃ m₂, m₂ = T.clearOpt m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base (k+1) U.others 0)
      (sweepName base (k+1) 0) (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) U.others 0)) e₀ :=
    ⟨_,rfl⟩
  rw [← hm₂] at wf₂ n₂ keep₂ legs₂ st₂ val₂
  obtain ⟨oy,hoy⟩ : ∃ oy, oy = (clearChain base (k+1) U.others 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hoy] at n₂ legs₂ legsJ₂ legsNe₂ ndoy
  -- the deletion of the face
  have unOut : ∀ x ∈ [V.ℓ,uIn,w], x ≠ U.n := by
    have h₁ := sub [U.n,V.ℓ,uIn,w] fun x => by
      simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    exact fun x hx e => (List.nodup_cons.mp h₁).1 (e ▸ hx)
  have k₂ : ∀ x ∈ [V.ℓ,uIn,w], macroWord m₂ x = macroWord st.1 x := fun x hx => by
    have hx' : x ∈ [U.n,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp
    rw [(keep₂ x (k₁ x hx').1 (unOut x hx)).2,(k₁ x hx').2]
  have kℓU : macroWord m₂ U.ℓ = macroWord st.1 U.ℓ := by
    have h₁ := sub [U.n,U.ℓ] fun x => by
      simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    rw [(keep₂ U.ℓ (k₁ U.ℓ (by simp)).1 fun e => (List.nodup_cons.mp h₁).1 (by simp [e])).2,(k₁ U.ℓ (by simp)).2]
  have oxIn : ∀ x ∈ ox, x ∈ m₁.2.1.map Prod.fst := fun x hx => by
    have hv : copyNode T.L (V.ℓ :: ox) ∈ m₁.2.2 :=
      n₁.symm.subset (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
    have hx' : x ∈ (copyNode T.L (V.ℓ :: ox)).2.map Prod.fst := by
      rw [ports_copyNode]; exact List.mem_cons_of_mem _ hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx'
    exact wf₁.ports _ hv p hp
  have unIn : U.n ∈ st.1.2.1.map Prod.fst := inN U.n (by simp)
  have wox : ∀ o ∈ ox, macroWord m₂ o = [(T.L.strand (!s),false)] := fun o ho => by
    rw [(keep₂ o (oxIn o ho) fun e => by
      obtain ⟨j,hj⟩ := legsJ₁ o ho
      exact newK j (hj ▸ e ▸ unIn)).2]
    exact legs₁ o ho
  have woy : ∀ o ∈ oy, macroWord m₂ o = [(T.L.strand (!!s),false)] := fun o ho => by
    rw [Bool.not_not]; exact legs₂ o ho
  have four : ∀ x ∈ [V.ℓ,U.ℓ,uIn,w], x ∈ st.1.2.1.map Prod.fst := fun x hx => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact inN _ (by simp)
  have away : ∀ o ∈ ox ++ oy, o ∉ [V.ℓ,U.ℓ,uIn,w] := fun o ho h => by
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨j,hj⟩ := legsJ₁ o ho
      exact newK j (hj ▸ four o h)
    · obtain ⟨j,hj⟩ := legsJ₂ o ho
      exact newK₁ j (hj ▸ four o h)
  have nd4 : [V.ℓ,U.ℓ,uIn,w].Nodup := sub _ fun x => by
    simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
  have pF : m₂.2.2.Perm (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy ++ (X ++ J₁ ++ J₂)) := by
    refine n₂.trans ?_
    simp only [deleteFaceNodes,Bool.not_not,List.cons_append,List.nil_append,List.append_assoc]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]; omega
  have wℓA : macroWord m₂ V.ℓ = [(T.L.strand (!s),false)] := by rw [k₂ V.ℓ (by simp)]; exact vℓ
  have wℓQ : macroWord m₂ U.ℓ = [(T.L.strand (!!s),false)] := by rw [kℓU, Bool.not_not]; exact uℓ
  have wh₁ : macroWord m₂ uIn = [(T.L.host,false)] := by rw [k₂ uIn (by simp)]; exact E.hostB
  have wh₂ : macroWord m₂ w = [(T.L.host,false)] := by rw [k₂ w (by simp)]; exact E.hostA
  have subp : (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy).Subperm m₂.2.2 :=
    (List.sublist_append_left _ _).subperm.trans pF.symm.subperm
  have e : T.closeDigonBoth st.1 s U V uIn w base k e₀ = T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w ox oy := by
    rw [hm₂,hm₁,hox,hoy]; rfl
  subst hoy hm₂ hox hm₁
  set M₁ := T.clearOpt st.1 (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0) (sweepName base k 0)
    (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀ with hM₁
  set E₁ := clearStepEvents st.1 base k V.others [(V.y₁,V.y₂,V.ℓ,false)] with hE₁
  set M₂ := T.clearOpt M₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base (k+1) U.others 0)
    (sweepName base (k+1) 0) (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) U.others 0)) e₀ with hM₂
  set E₂ := clearStepEvents M₁ base (k+1) U.others [(U.y₁,U.y₂,U.ℓ,false)] with hE₂
  rw [← List.append_assoc] at rec
  -- the clearing of the stem of the leaf
  obtain ⟨⟨c₁,lr₁,off₁⟩,ow₁⟩ := T.clearSide_carriesOwners listOne tsrc st E.wf (!s) (GraftSide.asSide V) V.others _
    base k e₀ oneV hnV ndV vℓ vn E.othersA vy vold vbased E.fresh E.empty.1 E.empty.2 mates
    (wiringWellFormed_of_append_left rec) lr (fun j => emptyL k j le_rfl)
  simp only [GraftSide.asSide] at c₁ lr₁ off₁ ow₁
  -- the clearing of the stem of the hub
  obtain ⟨⟨c₂,lr₂,-⟩,ow₂⟩ := T.clearSide_carriesOwners listOne tsrc (st.afterMove M₁ E₁) wf₁ s (GraftSide.asSide U)
    U.others _ base (k+1) e₀ oneU hnU ndU' uℓ₁ un₁ wOU' uy₁ uold₁ ubased₁ fresh₁ emp₁ len₁ mates rec lr₁
    (fun j => by
      rw [off₁ _ fun j' h => by have := (sweepName_injective base h).1; omega]
      exact emptyL (k+1) j (by omega))
  simp only [GraftSide.asSide] at c₂ lr₂ ow₂
  -- the deletion of the face
  obtain ⟨⟨c₃,lr₃⟩,ow₃⟩ := T.deleteFace_carriesOwners listOne tsrc ((st.afterMove M₁ E₁).afterMove M₂ E₂) (!s) V.ℓ
    U.ℓ uIn w _ _ rec wf₂ legsNe₁ legsNe₂ subp nd4 away wℓA wℓQ wh₁ wh₂ wox woy lr₂
  have fin : ((st.afterMove M₁ E₁).afterMove M₂ E₂).afterMove
      (T.deleteFace ((st.afterMove M₁ E₁).afterMove M₂ E₂).1 (!s) V.ℓ U.ℓ uIn w
        ((clearChain base k V.others 0).map (·.2.1)) ((clearChain base (k+1) U.others 0).map (·.2.1))) [] =
      st.afterMove (T.closeDigonBoth st.1 s U V uIn w base k e₀) EVB := by
    rw [e]; simp only [MacroState.afterMove_afterMove, MacroState.afterMove_fst, List.append_nil]; rfl
  refine ⟨⟨((c₁.trans c₂).trans c₃).of_eq fin, ?_⟩,
    (CarriesOwners.trans (c₁.trans c₂) (CarriesOwners.trans c₁ ow₁ ow₂) ow₃).of_eq fin⟩
  rw [replayRecord_append]
  exact lr₃.of_eq fin

/-- **The closing of the digon carries the labels on states whose strips carry equal replays, keeps the replay facts
and carries the owner labels** (Lemmas 14.9, 14.11, 14.23 and 14.34), with the events of `closeDigonEvents`, by
the endpoints that received grafts, with the labelled letters empty on the names of the steps from `k` on. -/
theorem closeDigon_carriesOwners (st : MacroState) (s : Bool) (U V : GraftSide) (uIn w base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepStateT st.1 s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (rec : WiringWellFormed (st.wiring ++ T.closeDigonEvents st.1 s U V uIn w base k e₀))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (emptyL : ∀ k' j, k ≤ k' → L (sweepName base k' j) = []) :
    (CarriesLabelsOn T listOne tsrc st (st.afterMove (T.closeDigon st.1 s U V uIn w base k e₀)
        (T.closeDigonEvents st.1 s U V uIn w base k e₀)) ∧
      LabelReplay T (st.afterMove (T.closeDigon st.1 s U V uIn w base k e₀)
          (T.closeDigonEvents st.1 s U V uIn w base k e₀))
        (replayRecord L (T.closeDigonEvents st.1 s U V uIn w base k e₀))) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.closeDigon st.1 s U V uIn w base k e₀)
        (T.closeDigonEvents st.1 s U V uIn w base k e₀)) := by
  unfold closeDigon closeDigonEvents at *
  by_cases hU : U.others = []
  · by_cases hV : V.others = []
    · simp only [hU, hV, ↓reduceIte] at rec ⊢
      rw [List.append_nil] at rec
      have h := T.digonEnds_none_carriesOwners listOne tsrc st (!s) s V U w uIn X base e₀ k St.ends_vu hV hU rec lr
      dsimp only at h
      exact h
    · simp only [hU, hV, ↓reduceIte] at rec ⊢
      have h := T.digonEnds_mergeClose_carriesOwners listOne tsrc st s (!s) U V uIn w X base e₀ k St.ends_uv hU hV mates
      dsimp only at h
      exact h rec lr (fun j => emptyL k j le_rfl)
  · by_cases hV : V.others = []
    · simp only [hU, hV, ↓reduceIte] at rec ⊢
      have h := T.digonEnds_mergeClose_carriesOwners listOne tsrc st (!s) s V U w uIn X base e₀ k St.ends_vu hV hU mates
      dsimp only at h
      exact h rec lr (fun j => emptyL k j le_rfl)
    · simp only [hU, hV, ↓reduceIte] at rec ⊢
      have h := T.closeDigonBoth_carriesOwners listOne tsrc st s U V uIn w base e₀ k X St mates hU hV
      dsimp only at h
      obtain ⟨⟨c, l⟩, o⟩ := h rec lr emptyL
      exact ⟨⟨c.on, l⟩, o⟩

end ReplayTable

end SymPlGH.Record.Direct
