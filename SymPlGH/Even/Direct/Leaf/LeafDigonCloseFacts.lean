module

public import SymPlGH.Even.Direct.Leaf.LeafDigonFacts
public import SymPlGH.Even.Direct.Leaf.LeafPetalOldNodes

/-!
# The closing of the digon keeps the facts on the old ribbons

Lemmas 14.9, 14.11 and 14.23. Every closing of the digon
keeps the facts of `WriterFacts`, with the events of `closeDigonEvents` (`closeDigon_facts`): the clearing of an
endpoint on its own host loop followed by the deletion of its corner (`loopSide_facts`), the merge of a bare endpoint
into the host identity followed by the closing of the other (`digonEnds_mergeClose_facts`), the closing without graft
(`digonEnds_none_facts`) and the closing with both endpoints grafted (`closeDigonBoth_facts`). So does the whole writer
of the digon (`tag2WriteDigon_facts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The endpoint on its own host loop, closed** (Lemma 14.9): its clearing at the step `K` and the deletion of its
corner keep the facts of `WriterFacts`. -/
theorem loopSide_facts (ws : WordProgram) (A A' : ℕ → Prop) (m : Macro) (wf : m.WellFormed)
    (pre : ∃ more, m.1 = ws ++ more) (t : Bool) (B : GraftSide) (a : ℕ) (Y : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ([copyNode T.L (B.n :: B.others),stripNode (T.strip t) B.ℓ B.y₁ B.y₂ B.n] ++
      ([cornerNode (T.L.corner t) B.ℓ a a] ++ Y)))
    (one : B.others ≠ []) (nd : (B.others ++ [B.n,B.ℓ,B.y₁,B.y₂]).Nodup)
    (wB : T.GraftSideWords (macroWord m) t B)
    (wO : ∀ o ∈ B.others, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (AK : ∀ j, A (sweepName base K j)) (hA' : ∀ x, A' x → A x ∧ ∀ j, x ≠ sweepName base K j) :
    T.WriterFacts ws e₀ A A' m (T.closeLoopSide m t B a base K e₀)
      (clearStepEvents m base K B.others [(B.y₁,B.y₂,B.ℓ,false)]) := by
  set m₂ := T.clearOpt m t B.n [(B.y₁,B.y₂,B.ℓ,false)] (clearChain base K B.others 0) (sweepName base K 0)
    (chainOut (sweepName base K 0) (clearChain base K B.others 0)) e₀ with hm₂
  obtain ⟨oy,hoy⟩ : ∃ oy, oy = (clearChain base K B.others 0).map (·.2.1) := ⟨_,rfl⟩
  have e₃ : T.closeLoopSide m t B a base K e₀ = T.deleteLoop m₂ t B.ℓ a oy := by rw [hoy]; rfl
  rw [e₃]
  obtain ⟨wℓ,wn,wy,oldY,basedY⟩ := wB
  have hnS : m.2.2.Perm ([copyNode T.L ((GraftSide.asSide B).n :: B.others),
      stripNode (T.strip t) (GraftSide.asSide B).ℓ (GraftSide.asSide B).y₁ (GraftSide.asSide B).y₂
        (GraftSide.asSide B).n] ++ ([cornerNode (T.L.corner t) B.ℓ a a] ++ Y)) := hn
  have spec := T.clearSide_spec m wf t (GraftSide.asSide B) B.others _ base K e₀ one hnS nd wℓ wn wO wy oldY basedY
    fresh empty helen mates
  simp only [GraftSide.asSide] at spec
  obtain ⟨-,wf₂,⟨J₂,n₂⟩,-,-,-,-,-,-,-,-⟩ := spec
  rw [← hm₂] at wf₂ n₂
  rw [← hoy] at n₂
  have p : m₂.2.2.Perm ([copyNode T.L (B.ℓ :: oy),cornerNode (T.L.corner t) B.ℓ a a] ++ (Y ++ J₂)) := by
    refine n₂.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,List.append_assoc]
    omega
  have subL : [copyNode T.L (B.ℓ :: oy),cornerNode (T.L.corner t) B.ℓ a a].Subperm m₂.2.2 :=
    (List.sublist_append_left _ _).subperm.trans p.symm.subperm
  have F₁ := T.writerFacts_clearSide ws A A' m wf pre t B B.others _ base K e₀ one hn nd wℓ wn wO wy oldY basedY
    fresh empty helen mates AK hA'
  rw [← hm₂] at F₁
  exact WriterFacts.congrE (F₁.trans (T.writerFacts_deleteLoop ws e₀ A' m₂ wf₂ t B.ℓ a oy subL)) (List.append_nil _)

/-- **The merge of the endpoint `A` without graft into the host identity, then the closing of `B` on its host loop**
(Section 14) keep the facts of `WriterFacts`. -/
theorem digonEnds_mergeClose_facts (ws : WordProgram) (A₀ A₁ : ℕ → Prop) (m : Macro) (tA tB : Bool) (A B : GraftSide)
    (a b : ℕ) (X : List MacroVertex) (base e₀ k : ℕ) (E : T.DigonEnds m tA tB A B a b X base e₀ k)
    (bareA : A.others = []) (oneB : B.others ≠ []) (pre : ∃ more, m.1 = ws ++ more)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (AK : ∀ j, A₀ (sweepName base k j)) (hA' : ∀ x, A₁ x → A₀ x ∧ ∀ j, x ≠ sweepName base k j) :
    T.WriterFacts ws e₀ A₀ A₁ m
      (T.closeLoopSide (m.mergeRegion (T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)])
        (linkLegs A.n [(A.y₁,A.y₂,A.ℓ,false)]) (stemPairs a b [(A.y₁,A.y₂,A.ℓ,false)])) tB B a base k e₀)
      (clearStepEvents (m.mergeRegion (T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)])
        (linkLegs A.n [(A.y₁,A.y₂,A.ℓ,false)]) (stemPairs a b [(A.y₁,A.y₂,A.ℓ,false)])) base k B.others
        [(B.y₁,B.y₂,B.ℓ,false)]) := by
  obtain ⟨-,wf₁,hn₁,keep₁,names₁,prog₁,-⟩ := T.digonEnds_mergeA m tA tB A B a b X base e₀ k E bareA
  obtain ⟨ndB,-,-,apart,othApart⟩ := E.loop_facts T
  have names := E.namesIn T
  obtain ⟨vℓ,vn,vy,vold,vbased⟩ := E.wordsA
  have ndAll := E.nd
  have sub : ∀ l : List ℕ, (∀ x, l.count x ≤ (graftNames A ++ graftNames B ++ [a,b]).count x) → l.Nodup :=
    fun l h => nodup_of_count_le ndAll h
  have stemEq : T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)] = T.graftSideNodes tA A a b := by
    simp [stemRegion,graftSideNodes,bareA,linkNodes,linkEnd]
  have hn₀ : m.2.2.Perm (T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)] ++ (T.graftSideNodes tB B b a ++ X)) := by
    rw [stemEq,← List.append_assoc]; exact E.nodes
  have nd₀ : (a :: b :: (linkLegs A.n [(A.y₁,A.y₂,A.ℓ,false)] ++ chainYs [(A.y₁,A.y₂,A.ℓ,false)])).Nodup :=
    sub _ fun x => by
      simp only [linkLegs,chainYs,List.flatMap_cons,List.flatMap_nil,List.append_nil,graftNames,List.count_cons,
        List.count_append,List.count_nil]
      omega
  have cw₀ : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand tA) A.n [(A.y₁,A.y₂,A.ℓ,false)] := by
    refine ⟨fun e he => ?_,fun l hl => ?_⟩
    · simp only [linkLegs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · exact vn
      · exact vℓ
    · rw [List.mem_singleton] at hl
      subst hl
      exact ⟨vy,vold,vbased⟩
  have F₀ := T.writerFacts_mergeStem ws e₀ A₀ m E.wf tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)] _ hn₀ nd₀ cw₀ E.hostA
  set m₁ := m.mergeRegion (T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)]) (linkLegs A.n [(A.y₁,A.y₂,A.ℓ,false)])
    (stemPairs a b [(A.y₁,A.y₂,A.ℓ,false)]) with hm₁
  have kB : ∀ x ∈ [B.n,B.ℓ,B.y₁,B.y₂,a], x ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ x = macroWord m x := fun x hx =>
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
  have pre₁ : ∃ more, m₁.1 = ws ++ more := by rw [prog₁]; exact pre
  have F₁ := T.loopSide_facts ws A₀ A₁ m₁ wf₁ pre₁ tB B a _ base k e₀ hn₁ oneB ndB wB wO fresh₁ emp₁ len₁ mates
    AK hA'
  exact WriterFacts.congrE (F₀.trans F₁) (List.nil_append _)

/-- **Neither endpoint grafted** (Lemmas 14.9 and 14.11): the merge of the endpoint `A`, the contraction of the chain
of `B` and the deletion of its lone corner keep the facts of `WriterFacts`, with no event. -/
theorem digonEnds_none_facts (ws : WordProgram) (A₀ : ℕ → Prop) (m : Macro) (tA tB : Bool) (A B : GraftSide)
    (a b : ℕ) (X : List MacroVertex) (base e₀ k : ℕ) (E : T.DigonEnds m tA tB A B a b X base e₀ k)
    (bareA : A.others = []) (bareB : B.others = []) :
    T.WriterFacts ws e₀ A₀ A₀ m
      (T.deleteLoneCorner (T.dropChain (m.mergeRegion (T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)])
        (linkLegs A.n [(A.y₁,A.y₂,A.ℓ,false)]) (stemPairs a b [(A.y₁,A.y₂,A.ℓ,false)])) tB B.n
        [(B.y₁,B.y₂,B.ℓ,false)]) tB B.ℓ a) [] := by
  obtain ⟨-,wf₁,hn₁,keep₁,-,-,-⟩ := T.digonEnds_mergeA m tA tB A B a b X base e₀ k E bareA
  obtain ⟨-,-,-,apart,-⟩ := E.loop_facts T
  have names := E.namesIn T
  obtain ⟨vℓ,vn,vy,vold,vbased⟩ := E.wordsA
  have ndAll := E.nd
  have sub : ∀ l : List ℕ, (∀ x, l.count x ≤ (graftNames A ++ graftNames B ++ [a,b]).count x) → l.Nodup :=
    fun l h => nodup_of_count_le ndAll h
  have stemEq : T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)] = T.graftSideNodes tA A a b := by
    simp [stemRegion,graftSideNodes,bareA,linkNodes,linkEnd]
  have hn₀ : m.2.2.Perm (T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)] ++ (T.graftSideNodes tB B b a ++ X)) := by
    rw [stemEq,← List.append_assoc]; exact E.nodes
  have nd₀ : (a :: b :: (linkLegs A.n [(A.y₁,A.y₂,A.ℓ,false)] ++ chainYs [(A.y₁,A.y₂,A.ℓ,false)])).Nodup :=
    sub _ fun x => by
      simp only [linkLegs,chainYs,List.flatMap_cons,List.flatMap_nil,List.append_nil,graftNames,List.count_cons,
        List.count_append,List.count_nil]
      omega
  have cw₀ : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand tA) A.n [(A.y₁,A.y₂,A.ℓ,false)] := by
    refine ⟨fun e he => ?_,fun l hl => ?_⟩
    · simp only [linkLegs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · exact vn
      · exact vℓ
    · rw [List.mem_singleton] at hl
      subst hl
      exact ⟨vy,vold,vbased⟩
  have F₀ := T.writerFacts_mergeStem ws e₀ A₀ m E.wf tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)] _ hn₀ nd₀ cw₀ E.hostA
  set m₁ := m.mergeRegion (T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)]) (linkLegs A.n [(A.y₁,A.y₂,A.ℓ,false)])
    (stemPairs a b [(A.y₁,A.y₂,A.ℓ,false)]) with hm₁
  have kB : ∀ x ∈ [B.n,B.ℓ,B.y₁,B.y₂,a], x ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ x = macroWord m x := fun x hx =>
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
  have F₁ := T.writerFacts_dropChain ws e₀ A₀ m₁ wf₁ tB B.n links _ Y hnD hC ndD cwD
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
  have F₂ := T.writerFacts_deleteLoneCorner ws e₀ A₀ _ wfD tB B.ℓ a subL
  exact WriterFacts.congrE ((F₀.trans F₁).trans F₂) (by simp)

/-- **Both endpoints grafted** (Lemma 14.9): the clearings of the two stems and the deletion of the face keep the facts
of `WriterFacts`. -/
theorem closeDigonBoth_facts (ws : WordProgram) (A₀ : ℕ → Prop) (m : Macro) (s : Bool) (U V : GraftSide)
    (uIn w base e₀ k : ℕ) (X : List MacroVertex) (St : T.SweepStateT m s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (oneU : U.others ≠ []) (oneV : V.others ≠ []) (pre : ∃ more, m.1 = ws ++ more)
    (AK : ∀ k' j, k ≤ k' → A₀ (sweepName base k' j)) :
    T.WriterFacts ws e₀ A₀ (fun x => ∃ k' j, x = sweepName base k' j ∧ k + 2 ≤ k') m
      (T.closeDigonBoth m s U V uIn w base k e₀)
      (clearStepEvents m base k V.others [(V.y₁,V.y₂,V.ℓ,false)] ++
        clearStepEvents (T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
          (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀) base (k+1)
          U.others [(U.y₁,U.y₂,U.ℓ,false)]) := by
  have E := St.ends_vu
  obtain ⟨uℓ,un,uy,uold,ubased⟩ := E.wordsB
  obtain ⟨vℓ,vn,vy,vold,vbased⟩ := E.wordsA
  have names := E.namesIn T
  have ndAll := E.nd
  have sub : ∀ l : List ℕ, (∀ x, l.count x ≤ (graftNames V ++ graftNames U ++ [w,uIn]).count x) → l.Nodup :=
    fun l h => nodup_of_count_le ndAll h
  have inN : ∀ x ∈ [V.n,V.ℓ,V.y₁,V.y₂,U.n,U.ℓ,U.y₁,U.y₂,w,uIn], x ∈ m.2.1.map Prod.fst := fun x hx =>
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
  have hnV : m.2.2.Perm ([copyNode T.L ((GraftSide.asSide V).n :: V.others),
      stripNode (T.strip (!s)) (GraftSide.asSide V).ℓ (GraftSide.asSide V).y₁ (GraftSide.asSide V).y₂
        (GraftSide.asSide V).n] ++ ([cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ T.graftSideNodes s U uIn w ++ X)) := by
    refine E.nodes.trans ?_
    simp only [graftSideNodes,GraftSide.asSide,List.cons_append,List.nil_append]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]
  have st₁ := fun (R : RouteTyping) (P : T.PhysicalOne R) => T.clearSide_typed R P m E.wf (!s) (GraftSide.asSide V)
    V.others _ base k e₀ oneV hnV ndV vℓ vn vy vold
    vbased E.fresh E.empty.1 E.empty.2
  have spec₁ := T.clearSide_spec m E.wf (!s) (GraftSide.asSide V) V.others _ base k e₀ oneV hnV ndV vℓ vn
    E.othersA vy vold vbased E.fresh E.empty.1 E.empty.2 mates
  simp only [GraftSide.asSide] at spec₁ st₁
  have val₁ := spec₁.1
  obtain ⟨-,wf₁,⟨J₁,n₁⟩,keep₁,fresh₁,legs₁,legsJ₁,ndox,legsNe₁,emp₁,len₁⟩ := spec₁
  obtain ⟨m₁,hm₁⟩ : ∃ m₁, m₁ = T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀ := ⟨_,rfl⟩
  rw [← hm₁] at wf₁ n₁ keep₁ fresh₁ legs₁ emp₁ len₁ val₁
  obtain ⟨ox,hox⟩ : ∃ ox, ox = (clearChain base k V.others 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hox] at n₁ legs₁ legsJ₁ legsNe₁ ndox
  have newK : ∀ j, sweepName base k j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base k E.fresh
  have newK₁ : ∀ j, sweepName base (k+1) j ∉ m.2.1.map Prod.fst :=
    sweepName_not_mem m base (k+1) fun e he => (E.fresh e he).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
  have vnOut : ∀ x ∈ [U.n,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w], x ≠ V.n := by
    have h₁ := sub [V.n,U.n,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w] fun x => by
      simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    exact fun x hx e => (List.nodup_cons.mp h₁).1 (e ▸ hx)
  have k₁ : ∀ x ∈ [U.n,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w], x ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ x = macroWord m x := by
    intro x hx
    refine keep₁ x ?_ (vnOut x hx)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact inN _ (by simp)
  have kO₁ : ∀ o ∈ U.others, macroWord m₁ o = macroWord m o := fun o ho =>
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
  have k₂ : ∀ x ∈ [V.ℓ,uIn,w], macroWord m₂ x = macroWord m x := fun x hx => by
    have hx' : x ∈ [U.n,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp
    rw [(keep₂ x (k₁ x hx').1 (unOut x hx)).2,(k₁ x hx').2]
  have kℓU : macroWord m₂ U.ℓ = macroWord m U.ℓ := by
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
  have unIn : U.n ∈ m.2.1.map Prod.fst := inN U.n (by simp)
  have wox : ∀ o ∈ ox, macroWord m₂ o = [(T.L.strand (!s),false)] := fun o ho => by
    rw [(keep₂ o (oxIn o ho) fun e => by
      obtain ⟨j,hj⟩ := legsJ₁ o ho
      exact newK j (hj ▸ e ▸ unIn)).2]
    exact legs₁ o ho
  have woy : ∀ o ∈ oy, macroWord m₂ o = [(T.L.strand (!!s),false)] := fun o ho => by
    rw [Bool.not_not]; exact legs₂ o ho
  have four : ∀ x ∈ [V.ℓ,U.ℓ,uIn,w], x ∈ m.2.1.map Prod.fst := fun x hx => by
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
  have F₁ := T.writerFacts_clearSide ws A₀ (fun x => ∃ k' j, x = sweepName base k' j ∧ k + 1 ≤ k') m E.wf pre (!s)
    V V.others _ base k e₀ oneV hnV ndV vℓ vn E.othersA vy vold vbased E.fresh E.empty.1 E.empty.2 mates
    (fun j => AK k j le_rfl) (by
      rintro x ⟨k',j,rfl,hk⟩
      exact ⟨AK k' j (by omega),fun j' h => by have := (sweepName_injective base h).1; omega⟩)
  rw [← hm₁] at F₁
  have pre₁ : ∃ more, m₁.1 = ws ++ more := by
    obtain ⟨σ,o⟩ := F₁.old
    exact o.pre T pre
  have F₂ := T.writerFacts_clearSide ws (fun x => ∃ k' j, x = sweepName base k' j ∧ k + 1 ≤ k')
    (fun x => ∃ k' j, x = sweepName base k' j ∧ k + 2 ≤ k') m₁ wf₁ pre₁ s U U.others _ base (k+1) e₀ oneU hnU ndU'
    uℓ₁ un₁ wOU' uy₁ uold₁ ubased₁ fresh₁ emp₁ len₁ mates (fun j => ⟨k+1,j,rfl,le_rfl⟩) (by
      rintro x ⟨k',j,rfl,hk⟩
      exact ⟨⟨k',j,rfl,by omega⟩,fun j' h => by have := (sweepName_injective base h).1; omega⟩)
  rw [← hm₂] at F₂
  have F₃ := T.writerFacts_deleteFace ws e₀ (fun x => ∃ k' j, x = sweepName base k' j ∧ k + 2 ≤ k') m₂ wf₂ (!s)
    V.ℓ U.ℓ uIn w ox oy (X ++ J₁ ++ J₂) pF legsNe₁ legsNe₂
  have e : T.closeDigonBoth m s U V uIn w base k e₀ = T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w ox oy := by
    rw [hm₂,hm₁,hox,hoy]; rfl
  rw [e]
  refine WriterFacts.congrE ((F₁.trans F₂).trans F₃) ?_
  rw [hm₁,List.append_nil]

/-- **The closing of the digon keeps the facts of `WriterFacts`** (Lemmas 14.9 and 14.11), with the events of
`closeDigonEvents`, at the steps `k` and `k + 1`. -/
theorem closeDigon_facts (ws : WordProgram) (A₀ : ℕ → Prop) (m : Macro) (s : Bool) (U V : GraftSide)
    (uIn w base e₀ k : ℕ) (X : List MacroVertex) (St : T.SweepStateT m s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (pre : ∃ more, m.1 = ws ++ more)
    (AK : ∀ k' j, k ≤ k' → A₀ (sweepName base k' j))
    (hA : ∀ x, (∃ k' j, x = sweepName base k' j ∧ k + 2 ≤ k') → A₀ x) :
    T.WriterFacts ws e₀ A₀ (fun x => ∃ k' j, x = sweepName base k' j ∧ k + 2 ≤ k') m
      (T.closeDigon m s U V uIn w base k e₀) (T.closeDigonEvents m s U V uIn w base k e₀) := by
  have hA' : ∀ x, (∃ k' j, x = sweepName base k' j ∧ k + 2 ≤ k') → A₀ x ∧ ∀ j, x ≠ sweepName base k j := by
    rintro x ⟨k',j,rfl,hk⟩
    exact ⟨hA _ ⟨k',j,rfl,hk⟩,fun j' h => by have := (sweepName_injective base h).1; omega⟩
  unfold closeDigon closeDigonEvents
  by_cases hU : U.others = []
  · by_cases hV : V.others = []
    · simp only [hU,hV,↓reduceIte]
      exact (T.digonEnds_none_facts ws A₀ m (!s) s V U w uIn X base e₀ k St.ends_vu hV hU).weaken (fun _ h => h)
        (fun x h => hA x h)
    · simp only [hU,hV,↓reduceIte]
      exact T.digonEnds_mergeClose_facts ws A₀ _ m s (!s) U V uIn w X base e₀ k St.ends_uv hU hV pre mates
        (fun j => AK k j le_rfl) hA'
  · by_cases hV : V.others = []
    · simp only [hU,hV,↓reduceIte]
      exact T.digonEnds_mergeClose_facts ws A₀ _ m (!s) s V U w uIn X base e₀ k St.ends_vu hV hU pre mates
        (fun j => AK k j le_rfl) hA'
    · simp only [hU,hV,↓reduceIte]
      exact T.closeDigonBoth_facts ws A₀ m s U V uIn w base e₀ k X St mates hU hV pre AK

/-- **The preparation of the digon only extends the word program.** -/
theorem progExtends_tag2PrepareT (M : LiveMap) (hostIn : ℕ → ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    ProgExtends m (T.tag2PrepareT M hostIn root stem fringe d b m) := by
  unfold tag2PrepareT
  refine ProgExtends.trans ?_ (T.progExtends_leafPrepare _ _ _ _ _ _ _)
  refine ProgExtends.trans ?_ (T.progExtends_leafPrepare _ _ _ _ _ _ _)
  refine ProgExtends.trans ?_ (T.progExtends_passOpt _ _ _ _ _ _ _ _ _ _ _ _)
  exact ⟨[.empty],rfl⟩

/-- **The writer of the digon keeps the facts of `WriterFacts`** (for Lemma 14.13): on a written
state at a black leaf petal whose hub has degree two, with a base above every name of the drawing, the drawing written
by `tag2WriteDigon` has old steps from the word program of the state, is plane, based and with opposite old ends when
the state is, and the events of `tag2EventsDigon` replay its old ribbons from labelled words empty on the names of the
steps above the base, ending empty on the names of the steps after the closing. -/
theorem tag2WriteDigon_facts (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (rr : M.rot (M.rot (M.face d)) = M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    T.WriterFacts m.1 m.1.length (fun x => ∃ k j, x = sweepName b k j)
      (fun x => ∃ k j, x = sweepName b k j ∧ 8 + 2 * (tag1Interval M hostIn fringe d b).length + 2 ≤ k) m
      (T.tag2WriteDigon M hostIn root stem fringe d b m) (T.tag2EventsDigon M hostIn root stem fringe d b m) := by
  have F₁ := T.digonPrepare_facts M m hostIn legs physical old root stem fringe W d bl rr b hb mates
  obtain ⟨-,⟨X,St⟩,-⟩ := T.digonPrepare_state M m hostIn legs physical old root stem fringe W d bl rr b hb mates
  have pre₈ := T.progExtends_tag2PrepareT M hostIn root stem fringe d b m
  have F₂ := T.sweepT_facts (M.shore (M.face d)) b m.1.length mates m.1 (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) _ _ _ _ _ _ X le_rfl St pre₈
  obtain ⟨-,X',St'⟩ := T.sweepT_spec (M.shore (M.face d)) b m.1.length mates
    (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b) _ _ _ _ _ _ X le_rfl St
  have pre₁₀ := pre₈.trans (T.progExtends_sweepT (M.shore (M.face d)) b m.1.length
    (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
    (T.tag2PrepareT M hostIn root stem fringe d b m) (leafSide (root (M.face d)) (stem (M.face d)) b 4)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (hostIn (M.face d)) (passIn (fringe d) (hostIn d) (hostName (M.name d))))
  have F₃ := T.closeDigon_facts m.1
    (fun x => ∃ k' j, x = sweepName b k' j ∧ 8 + 2 * (tag1Interval M hostIn fringe d b).length ≤ k') _ _ _ _ _ _ b
    m.1.length _ X' St' mates pre₁₀ (fun k' j hk => ⟨k',j,rfl,hk⟩) (fun x ⟨k',j,e,hk⟩ => ⟨k',j,e,by omega⟩)
  exact (F₁.trans (F₂.weaken (fun x ⟨k',j,e,hk⟩ => ⟨k',j,e,by omega⟩) (fun _ h => h))).trans F₃

end ReplayTable

end SymPlGH.Record.Direct
