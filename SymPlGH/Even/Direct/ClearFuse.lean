module

public import SymPlGH.Even.Direct.ClearOpt
public import SymPlGH.Even.Direct.WriterPlanar

/-!
# Clearing both stems of the connection and fusing the two corners

See Section 14. Two corners of one shore next to each other on a host path, `(ℓ; c → b)` at the end of the
stem of the vertex `x` and `(ℓ'; b → h')` at the end of the stem of `x'`, are joined into one vertex:
the stem of each is cleared through its COPY node (when it carries strips), then the two COPY nodes and
the two corners fuse into one COPY node and the corner `(ℓ; c → h')`, and the leg `ℓ` takes the name
`ℓ'` (`ReplayTable.clearFuse`).

* `ReplayTable.clearFuse`, `ReplayTable.clearFuse_spec`.
* `ReplayTable.ClearOptHyps`, `ReplayTable.ClearFuseHyps`, `ReplayTable.clearFuse_hyps`: the hypotheses of a clearing
  and of the clearing and fusion, and those of the two clearings derived from the latter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The removed ribbons of a clearing are legs of the chain. -/
theorem clearRemoved_sub (root : ℕ) (links : List StripLink) :
    ∀ e ∈ clearRemoved root links, e ∈ linkLegs root links := by
  intro e he
  unfold clearRemoved at he
  split at he
  · exact absurd he List.not_mem_nil
  · rcases List.mem_cons.mp he with rfl | h
    · exact head_mem_linkLegs _ _
    · rw [linkLegs_eq_cons_tail]
      exact List.mem_cons_of_mem _ (List.dropLast_subset _ h)

/-- The fresh ribbons of a clearing are the bundle names, the new chain names and the middles. -/
theorem clearFresh_sub (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' : ℕ) :
    ∀ e ∈ clearFresh links ts B B', e ∈ B :: B' :: (ts.map (·.2.1) ++ chainMiddles ts) := by
  intro e he
  unfold clearFresh at he
  split at he
  · exact absurd he List.not_mem_nil
  · exact he

/-- The other ribbons after a clearing are old others or new chain names. -/
theorem clearOthers_sub (links : List StripLink) (others : List ℕ) (ts : List (ℕ × ℕ × ℕ)) :
    ∀ e ∈ clearOthers links others ts, e ∈ others ∨ e ∈ ts.map (·.2.1) := by
  intro e he
  unfold clearOthers at he
  split at he
  · exact Or.inl he
  · exact Or.inr he


/-- **The connection of two adjacent corners of one shore is cleared and fused**: the stem of `x` and
that of `x'` are cleared, the two corners and COPY nodes fuse, and the leg of `x` takes the name of the
leg of `x'`. -/
def clearFuse (m : Macro) (s : Bool) (rx : ℕ) (Ox : List ℕ) (Lx : List StripLink) (cin bx : ℕ)
    (rx' : ℕ) (Ox' : List ℕ) (Lx' : List StripLink) (hx' : ℕ)
    (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ)) (By By' e₀ : ℕ) : Macro :=
  let m₂ := T.clearOpt m s rx Lx tx Bx Bx' e₀
  let m₃ := T.clearOpt m₂ s rx' Lx' tx' By By' e₀
  (T.permCopy (m₃.replaceRegion
    [copyNode T.L (linkEnd rx Lx :: clearOthers Lx Ox tx),copyNode T.L (linkEnd rx' Lx' :: clearOthers Lx' Ox' tx'),
      cornerNode (T.L.corner s) (linkEnd rx Lx) cin bx,cornerNode (T.L.corner s) (linkEnd rx' Lx') bx hx']
    [copyNode T.L (linkEnd rx Lx :: (clearOthers Lx Ox tx ++ clearOthers Lx' Ox' tx')),
      cornerNode (T.L.corner s) (linkEnd rx Lx) cin hx']
    [linkEnd rx Lx,linkEnd rx' Lx',bx] [(linkEnd rx Lx,(m₃.2.1.lookup (linkEnd rx Lx)).getD 0)])
    (linkEnd rx Lx :: (clearOthers Lx Ox tx ++ clearOthers Lx' Ox' tx'))
    (linkEnd rx Lx :: (clearOthers Lx' Ox' tx' ++ clearOthers Lx Ox tx))).rename
    (Equiv.swap (linkEnd rx Lx) (linkEnd rx' Lx'))

/-- **The hypotheses of an optional clearing** (Lemma 14.7, those of `clearOpt_spec`): the COPY node of the root and the
strips of the stem among the nodes, the legs and `Y` ribbons distinct, the words of the chain and of the other legs, the
bundle names, the new legs and the middles fresh, and the empty word. -/
structure ClearOptHyps (m : Macro) (s : Bool) (root : ℕ) (others : List ℕ) (links : List StripLink)
    (X : List MacroVertex) (B B' e₀ : ℕ) (ts : List (ℕ × ℕ × ℕ)) : Prop where
  wf : m.WellFormed
  hn : m.2.2.Perm ((copyNode T.L (root :: others) :: linkNodes (T.strip s) root links) ++ X)
  nd : (others ++ (linkLegs root links ++ chainYs links)).Nodup
  cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) root links
  wOthers : ∀ o ∈ others, macroWord m o = [(T.L.strand s,false)]
  BNew : B ∉ m.2.1.map Prod.fst
  B'New : B' ∉ m.2.1.map Prod.fst
  BB' : B ≠ B'
  empty : m.1.word e₀ = []
  helen : e₀ < m.1.length
  tsne : ts ≠ []
  tsOthers : ts.map (·.1) = others
  tsOut : chainOut B ts = B'
  tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst ∧ x ≠ B ∧ x ≠ B'
  ndts : (ts.map (·.2.1) ++ chainMiddles ts).Nodup

/-- **The hypotheses of the clearing and fusion of a connection** (Lemma 14.8, those of `clearFuse_spec_full`): the
COPY nodes and strips of the two stems and the two corners among the nodes, their legs and `Y` ribbons distinct and
apart, the words of the chains, the other legs and the host ribbons, the names of the clearings fresh, and the empty
word. -/
structure ClearFuseHyps (m : Macro) (s : Bool) (rx : ℕ) (Ox : List ℕ) (Lx : List StripLink) (cin bx : ℕ) (rx' : ℕ)
    (Ox' : List ℕ) (Lx' : List StripLink) (hx' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ))
    (By By' e₀ : ℕ) (X : List MacroVertex) : Prop where
  wf : m.WellFormed
  hn : m.2.2.Perm ((copyNode T.L (rx :: Ox) :: linkNodes (T.strip s) rx Lx) ++
    ((copyNode T.L (rx' :: Ox') :: linkNodes (T.strip s) rx' Lx') ++
      ([cornerNode (T.L.corner s) (linkEnd rx Lx) cin bx,cornerNode (T.L.corner s) (linkEnd rx' Lx') bx hx'] ++ X)))
  ndx : (Ox ++ (linkLegs rx Lx ++ chainYs Lx)).Nodup
  ndx' : (Ox' ++ (linkLegs rx' Lx' ++ chainYs Lx')).Nodup
  phys : (Ox ++ linkLegs rx Lx ++ (Ox' ++ linkLegs rx' Lx') ++ [bx,cin,hx']).Nodup
  ysOut : ∀ y ∈ chainYs Lx', y ∉ linkLegs rx Lx
  cwx : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) rx Lx
  cwx' : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) rx' Lx'
  wOx : ∀ o ∈ Ox, macroWord m o = [(T.L.strand s,false)]
  wOx' : ∀ o ∈ Ox', macroWord m o = [(T.L.strand s,false)]
  wcin : macroWord m cin = [(T.L.host,false)]
  wbx : macroWord m bx = [(T.L.host,false)]
  whx' : macroWord m hx' = [(T.L.host,false)]
  fresh : (Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx) ++
    (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles tx'))).Nodup
  freshOut : ∀ x ∈ Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx) ++
    (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles tx')), x ∉ m.2.1.map Prod.fst
  txne : tx ≠ []
  txO : tx.map (·.1) = Ox
  txOut : chainOut Bx tx = Bx'
  txne' : tx' ≠ []
  txO' : tx'.map (·.1) = Ox'
  txOut' : chainOut By tx' = By'
  empty : m.1.word e₀ = []
  helen : e₀ < m.1.length

/-- **The two clearings and the fusion of a connection** (Section 14): from the hypotheses of the connection, the
hypotheses of the first clearing at the drawing and of the second after the first, the nodes after both with the
region of the fusion first, the names the fusion reads distinct and apart from the other legs, the words of the two legs
of the corners and of the host ribbons there, and the nodes after the region of the fusion is replaced. -/
theorem clearFuse_hyps {m : Macro} {s : Bool} {rx : ℕ} {Ox : List ℕ} {Lx : List StripLink} {cin bx rx' : ℕ}
    {Ox' : List ℕ} {Lx' : List StripLink} {hx' : ℕ} {tx : List (ℕ × ℕ × ℕ)} {Bx Bx' : ℕ} {tx' : List (ℕ × ℕ × ℕ)}
    {By By' e₀ : ℕ} {X : List MacroVertex}
    (H : T.ClearFuseHyps m s rx Ox Lx cin bx rx' Ox' Lx' hx' tx Bx Bx' tx' By By' e₀ X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    T.ClearOptHyps m s rx Ox Lx ((copyNode T.L (rx' :: Ox') :: linkNodes (T.strip s) rx' Lx') ++
        ([cornerNode (T.L.corner s) (linkEnd rx Lx) cin bx,cornerNode (T.L.corner s) (linkEnd rx' Lx') bx hx'] ++ X))
      Bx Bx' e₀ tx ∧
    T.ClearOptHyps (T.clearOpt m s rx Lx tx Bx Bx' e₀) s rx' Ox' Lx'
      ([cornerNode (T.L.corner s) (linkEnd rx Lx) cin bx,cornerNode (T.L.corner s) (linkEnd rx' Lx') bx hx'] ++
        (X ++ (T.clearExtra m s Lx tx Bx Bx' e₀ ++ [copyNode T.L (linkEnd rx Lx :: clearOthers Lx Ox tx)])))
      By By' e₀ tx' ∧
    (T.clearOpt (T.clearOpt m s rx Lx tx Bx Bx' e₀) s rx' Lx' tx' By By' e₀).2.2.Perm
      ([copyNode T.L (linkEnd rx Lx :: clearOthers Lx Ox tx),copyNode T.L (linkEnd rx' Lx' :: clearOthers Lx' Ox' tx'),
          cornerNode (T.L.corner s) (linkEnd rx Lx) cin bx,cornerNode (T.L.corner s) (linkEnd rx' Lx') bx hx'] ++
        (X ++ T.clearExtra m s Lx tx Bx Bx' e₀ ++
          T.clearExtra (T.clearOpt m s rx Lx tx Bx Bx' e₀) s Lx' tx' By By' e₀)) ∧
    [linkEnd rx Lx,linkEnd rx' Lx',bx,cin,hx'].Nodup ∧
    (∀ e ∈ clearOthers Lx Ox tx ++ clearOthers Lx' Ox' tx', e ∉ [linkEnd rx Lx,linkEnd rx' Lx',bx]) ∧
    macroWord (T.clearOpt (T.clearOpt m s rx Lx tx Bx Bx' e₀) s rx' Lx' tx' By By' e₀) (linkEnd rx Lx) =
      [(T.L.strand s,false)] ∧
    macroWord (T.clearOpt (T.clearOpt m s rx Lx tx Bx Bx' e₀) s rx' Lx' tx' By By' e₀) (linkEnd rx' Lx') =
      [(T.L.strand s,false)] ∧
    (∀ y ∈ [bx,cin,hx'], macroWord (T.clearOpt (T.clearOpt m s rx Lx tx Bx Bx' e₀) s rx' Lx' tx' By By' e₀) y =
      macroWord m y) ∧
    ((T.clearOpt (T.clearOpt m s rx Lx tx Bx Bx' e₀) s rx' Lx' tx' By By' e₀).replaceRegion
        [copyNode T.L (linkEnd rx Lx :: clearOthers Lx Ox tx),copyNode T.L (linkEnd rx' Lx' :: clearOthers Lx' Ox' tx'),
          cornerNode (T.L.corner s) (linkEnd rx Lx) cin bx,cornerNode (T.L.corner s) (linkEnd rx' Lx') bx hx']
        [copyNode T.L (linkEnd rx Lx :: (clearOthers Lx Ox tx ++ clearOthers Lx' Ox' tx')),
          cornerNode (T.L.corner s) (linkEnd rx Lx) cin hx']
        [linkEnd rx Lx,linkEnd rx' Lx',bx]
        [(linkEnd rx Lx,((T.clearOpt (T.clearOpt m s rx Lx tx Bx Bx' e₀) s rx' Lx' tx' By By' e₀).2.1.lookup
          (linkEnd rx Lx)).getD 0)]).2.2.Perm
      ([copyNode T.L (linkEnd rx Lx :: (clearOthers Lx Ox tx ++ clearOthers Lx' Ox' tx'))] ++
        ((X ++ T.clearExtra m s Lx tx Bx Bx' e₀ ++
          T.clearExtra (T.clearOpt m s rx Lx tx Bx Bx' e₀) s Lx' tx' By By' e₀) ++
          [cornerNode (T.L.corner s) (linkEnd rx Lx) cin hx'])) := by
  obtain ⟨wf,hn,ndx,ndx',phys,ysOut,cwx,cwx',wOx,wOx',wcin,wbx,whx',fresh,freshOut,txne,txO,txOut,txne',txO',txOut',
    empty,helen⟩ := H
  set m₂ := T.clearOpt m s rx Lx tx Bx Bx' e₀ with hm₂
  set m₃ := T.clearOpt m₂ s rx' Lx' tx' By By' e₀ with hm₃
  -- names and words of the original drawing
  have inM : ∀ v ∈ m.2.2, ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst := fun v hv p hp => wf.ports v hv p hp
  have memNodes : ∀ v, v ∈ (copyNode T.L (rx :: Ox) :: linkNodes (T.strip s) rx Lx) ++
      ((copyNode T.L (rx' :: Ox') :: linkNodes (T.strip s) rx' Lx') ++
        ([cornerNode (T.L.corner s) (linkEnd rx Lx) cin bx,cornerNode (T.L.corner s) (linkEnd rx' Lx') bx hx'] ++ X))
            → v ∈ m.2.2 :=
    fun v hv => hn.symm.subset hv
  have cornerIn : ∀ x ∈ [linkEnd rx Lx,cin,bx,(linkEnd rx' Lx'),hx'], x ∈ m.2.1.map Prod.fst := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    have c₁ := memNodes (cornerNode (T.L.corner s) (linkEnd rx Lx) cin bx) (by simp)
    have c₂ := memNodes (cornerNode (T.L.corner s) (linkEnd rx' Lx') bx hx') (by simp)
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact inM _ c₁ (_,false) (by simp [cornerNode])
    · exact inM _ c₁ (_,false) (by simp [cornerNode])
    · exact inM _ c₁ (_,false) (by simp [cornerNode])
    · exact inM _ c₂ (_,false) (by simp [cornerNode])
    · exact inM _ c₂ (_,false) (by simp [cornerNode])
  have copyIn' : ∀ x ∈ rx' :: Ox', x ∈ m.2.1.map Prod.fst := fun x hx =>
    inM _ (memNodes (copyNode T.L (rx' :: Ox')) (by simp)) (x,false) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have legsIn' : ∀ x ∈ linkLegs rx' Lx', x ∈ m.2.1.map Prod.fst := by
    intro x hx
    by_cases hL : Lx' = []
    · subst hL; simp only [linkLegs,List.mem_singleton] at hx; subst hx; exact copyIn' _ List.mem_cons_self
    · have sub : (linkNodes (T.strip s) rx' Lx').Subperm m.2.2 := by
        refine List.Sublist.subperm ?_ |>.trans hn.symm.subperm
        exact (List.sublist_cons_self _ _).trans ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _))
      exact m.portList_mem wf sub (linkLegs_mem_portList _ _ _ hL x hx)
  have ysIn' : ∀ x ∈ chainYs Lx', x ∈ m.2.1.map Prod.fst := by
    intro x hx
    have sub : (linkNodes (T.strip s) rx' Lx').Subperm m.2.2 := by
      refine List.Sublist.subperm ?_ |>.trans hn.symm.subperm
      exact (List.sublist_cons_self _ _).trans ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _))
    exact m.portList_mem wf sub ((linkNodes_portList (T.strip s) rx' Lx').symm.subset
      (List.mem_append_right _ (List.mem_append_right _ hx)))
  -- the first clearing
  have FL₁ : ∀ x ∈ Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx), x ∉ m.2.1.map Prod.fst :=
    fun x hx => freshOut x (List.mem_append_left _ hx)
  have ndF := List.nodup_append.mp fresh
  have nd₁ := List.nodup_cons.mp ndF.1
  have nd₂ := List.nodup_cons.mp nd₁.2
  have hn₁ : m.2.2.Perm ((copyNode T.L (rx :: Ox) :: linkNodes (T.strip s) rx Lx) ++
      ((copyNode T.L (rx' :: Ox') :: linkNodes (T.strip s) rx' Lx') ++
        ([cornerNode (T.L.corner s) (linkEnd rx Lx) cin bx,cornerNode (T.L.corner s) (linkEnd rx' Lx') bx hx'] ++
            X))) := hn
  have s₁ := T.clearOpt_spec m wf s rx Ox Lx _ hn₁ ndx cwx wOx Bx Bx' e₀ (FL₁ Bx (by simp)) (FL₁ Bx' (by simp))
    (fun h => nd₁.1 (h ▸ List.mem_cons_self)) empty helen mates tx txne txO txOut
    (fun x hx => ⟨FL₁ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)),
      fun h => nd₁.1 (h ▸ List.mem_cons_of_mem _ hx),fun h => nd₂.1 (h ▸ hx)⟩) nd₂.2
  obtain ⟨-,wf₂,nodes₂,keep₂,names₂,len₂,word₂⟩ := s₁
  have physNd := phys
  simp only [List.append_assoc] at physNd
  have disX : ∀ y ∈ Ox' ++ (linkLegs rx' Lx' ++ [bx,cin,hx']), y ∉ linkLegs rx Lx := by
    intro y hy h
    have := List.nodup_append.mp physNd
    have := List.nodup_append.mp this.2.1
    exact this.2.2 _ h _ hy rfl
  have wfx := ndx
  have legsNd : (linkLegs rx Lx).Nodup := (List.nodup_append.mp (List.nodup_append.mp ndx).2.1).1
  have legsNd' : (linkLegs rx' Lx').Nodup := (List.nodup_append.mp (List.nodup_append.mp ndx').2.1).1
  -- names created by the first clearing are fresh for the second
  have FL₂ : ∀ x ∈ By :: By' :: (tx'.map (·.2.1) ++ chainMiddles tx'), x ∉ m₂.2.1.map Prod.fst := by
    intro x hx h
    rcases names₂ x h with h | h
    · exact freshOut x (List.mem_append_right _ hx) h
    · exact ndF.2.2 x (clearFresh_sub Lx tx Bx Bx' x h) x hx rfl
  have nd₃ := List.nodup_cons.mp ndF.2.1
  have nd₄ := List.nodup_cons.mp nd₃.2
  have keepX : ∀ e ∈ m.2.1.map Prod.fst, e ∉ linkLegs rx Lx → e ∈ m₂.2.1.map Prod.fst ∧ macroWord m₂ e = macroWord m
      e :=
    fun e he hL => keep₂ e he fun h => hL (clearRemoved_sub rx Lx e h)
  have legs'Out : ∀ e ∈ linkLegs rx' Lx', e ∉ linkLegs rx Lx := fun e he =>
    disX e (List.mem_append_right _ (List.mem_append_left _ he))
  have cwx₂ : ChainWords (macroWord m₂) T.oldLetters T.letterPath (T.L.strand s) rx' Lx' := by
    refine ⟨fun e he => by rw [(keepX e (legsIn' e he) (legs'Out e he)).2]; exact cwx'.1 e he,fun l hl => ?_⟩
    have y₁ : l.1 ∈ chainYs Lx' := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    have y₂ : l.2.1 ∈ chainYs Lx' := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    rw [(keepX _ (ysIn' _ y₁) (ysOut _ y₁)).2,(keepX _ (ysIn' _ y₂) (ysOut _ y₂)).2]
    exact cwx'.2 l hl
  have Ox'Out : ∀ o ∈ Ox', o ∉ linkLegs rx Lx := fun o ho => disX o (List.mem_append_left _ ho)
  have hn₂ : m₂.2.2.Perm ((copyNode T.L (rx' :: Ox') :: linkNodes (T.strip s) rx' Lx') ++
      ([cornerNode (T.L.corner s) (linkEnd rx Lx) cin bx,cornerNode (T.L.corner s) (linkEnd rx' Lx') bx hx'] ++
        (X ++ (T.clearExtra m s Lx tx Bx Bx' e₀ ++ [copyNode T.L (linkEnd rx Lx :: clearOthers Lx Ox tx)])))) := by
    refine nodes₂.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]
    omega
  have s₂ := T.clearOpt_spec m₂ wf₂ s rx' Ox' Lx' _ hn₂ ndx' cwx₂
    (fun o ho => by rw [(keepX o (copyIn' o (List.mem_cons_of_mem _ ho)) (Ox'Out o ho)).2]; exact wOx' o ho)
    By By' e₀ (FL₂ By (by simp)) (FL₂ By' (by simp)) (fun h => nd₃.1 (h ▸ List.mem_cons_self))
    (by rw [word₂ e₀ helen]; exact empty) (by rw [len₂]; omega) mates tx' txne' txO' txOut'
    (fun x hx => ⟨FL₂ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)),
      fun h => nd₃.1 (h ▸ List.mem_cons_of_mem _ hx),fun h => nd₄.1 (h ▸ hx)⟩) nd₄.2
  obtain ⟨-,-,nodes₃,keep₃,-,-,-⟩ := s₂
  -- the fusion
  have ℓmem := linkEnd_mem rx Lx
  have ℓ'mem := linkEnd_mem rx' Lx'
  have keepAll : ∀ e ∈ m.2.1.map Prod.fst, e ∉ linkLegs rx Lx → e ∉ clearRemoved rx' Lx' →
      macroWord m₃ e = macroWord m e := by
    intro e he h₁ h₂
    have k := keepX e he h₁
    rw [(keep₃ e k.1 h₂).2,k.2]
  have endOut : ∀ (root : ℕ) (links : List StripLink), (linkLegs root links).Nodup →
      linkEnd root links ∉ clearRemoved root links := by
    intro root links ndl h
    unfold clearRemoved at h
    split at h
    · exact absurd h List.not_mem_nil
    · rename_i hl
      have tailNe : (linkLegs root links).tail ≠ [] := by rw [linkLegs_tail_map]; simpa using hl
      have dropEq : (linkLegs root links).dropLast = root :: (linkLegs root links).tail.dropLast := by
        conv_lhs => rw [linkLegs_eq_cons_tail]
        exact List.dropLast_cons_of_ne_nil tailNe
      have e := linkLegs_dropLast_end root links
      rw [e] at ndl
      rw [← dropEq] at h
      exact (List.nodup_append.mp ndl).2.2 _ h _ (List.mem_singleton_self _) rfl
  have physDis := List.nodup_append.mp physNd
  have physDis₂ := List.nodup_append.mp physDis.2.1
  have physDis₃ := List.nodup_append.mp physDis₂.2.1
  have physDis₄ := List.nodup_append.mp physDis₃.2.1
  have tri : ∀ y ∈ [bx,cin,hx'], y ∉ linkLegs rx Lx ∧ y ∉ linkLegs rx' Lx' := fun y hy =>
    ⟨fun h => disX y (by simp only [List.mem_append]; exact Or.inr (Or.inr hy)) h,
      fun h => physDis₄.2.2 _ h _ hy rfl⟩
  have outRem' : ∀ e ∈ linkLegs rx Lx, e ∉ clearRemoved rx' Lx' := fun e he h =>
    legs'Out e (clearRemoved_sub rx' Lx' e h) he
  have w₁ : macroWord m₃ (linkEnd rx Lx) = [(T.L.strand s,false)] := by
    have k₂ := keep₂ _ (cornerIn _ (by simp)) (endOut rx Lx legsNd)
    rw [(keep₃ _ k₂.1 (outRem' _ ℓmem)).2,k₂.2]
    exact cwx.1 _ ℓmem
  have w₂ : macroWord m₃ (linkEnd rx' Lx') = [(T.L.strand s,false)] := by
    have k₂ := keepX _ (cornerIn _ (by simp)) (legs'Out _ ℓ'mem)
    rw [(keep₃ _ k₂.1 (endOut rx' Lx' legsNd')).2,k₂.2]
    exact cwx'.1 _ ℓ'mem
  have wTri : ∀ y ∈ [bx,cin,hx'], macroWord m₃ y = macroWord m y := fun y hy =>
    keepAll y (cornerIn y (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hy ⊢; tauto)) (tri y hy).1
      (fun h => (tri y hy).2 (clearRemoved_sub rx' Lx' y h))
  set R := [copyNode T.L (linkEnd rx Lx :: clearOthers Lx Ox tx),copyNode T.L (linkEnd rx' Lx' :: clearOthers Lx' Ox'
      tx'),
      cornerNode (T.L.corner s) (linkEnd rx Lx) cin bx,cornerNode (T.L.corner s) (linkEnd rx' Lx') bx hx'] with hR
  have hn₃ : m₃.2.2.Perm (R ++ (X ++ T.clearExtra m s Lx tx Bx Bx' e₀ ++ T.clearExtra m₂ s Lx' tx' By By' e₀)) := by
    refine nodes₃.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [hR,List.count_append,List.count_cons,List.count_nil]
    omega
  have ℓℓ' : linkEnd rx Lx ≠ linkEnd rx' Lx' := fun h => legs'Out _ ℓ'mem (h ▸ ℓmem)
  have triNd := physDis₄.2.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at triNd
  have distinct : [linkEnd rx Lx,linkEnd rx' Lx',bx,cin,hx'].Nodup := by
    have t₁ := tri bx (by simp)
    have t₂ := tri cin (by simp)
    have t₃ := tri hx' (by simp)
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
    refine ⟨⟨ℓℓ',fun h => t₁.1 (h ▸ ℓmem),fun h => t₂.1 (h ▸ ℓmem),fun h => t₃.1 (h ▸ ℓmem)⟩,
      ⟨fun h => t₁.2 (h ▸ ℓ'mem),fun h => t₂.2 (h ▸ ℓ'mem),fun h => t₃.2 (h ▸ ℓ'mem)⟩,⟨triNd.1.1,triNd.1.2⟩,triNd.2⟩
  have namesTri : ∀ y ∈ [linkEnd rx Lx,linkEnd rx' Lx',bx], y ∈ m.2.1.map Prod.fst := fun y hy =>
    cornerIn y (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hy ⊢; tauto)
  have OxLegs : ∀ o ∈ Ox, o ∉ linkLegs rx Lx := fun o ho h =>
    (List.nodup_append.mp ndx).2.2 _ ho _ (List.mem_append_left _ h) rfl
  have Ox'Legs : ∀ o ∈ Ox', o ∉ linkLegs rx' Lx' := fun o ho h =>
    (List.nodup_append.mp ndx').2.2 _ ho _ (List.mem_append_left _ h) rfl
  have OxLegs' : ∀ o ∈ Ox, o ∉ linkLegs rx' Lx' := fun o ho h =>
    physDis.2.2 _ ho _ (by simp [h]) rfl
  have OxTri : ∀ o ∈ Ox, o ∉ [bx,cin,hx'] := fun o ho h => physDis.2.2 _ ho _ (by simp [h]) rfl
  have Ox'Tri : ∀ o ∈ Ox', o ∉ [bx,cin,hx'] := fun o ho h => physDis₃.2.2 _ ho _ (by simp [h]) rfl
  have apart : ∀ e ∈ clearOthers Lx Ox tx ++ clearOthers Lx' Ox' tx', e ∉ [linkEnd rx Lx,linkEnd rx' Lx',bx] := by
    intro e he hT
    have hT' : e = linkEnd rx Lx ∨ e = linkEnd rx' Lx' ∨ e = bx := by simpa using hT
    rcases List.mem_append.mp he with he | he
    · rcases clearOthers_sub Lx Ox tx e he with h | h
      · rcases hT' with rfl | rfl | rfl
        · exact OxLegs _ h ℓmem
        · exact OxLegs' _ h ℓ'mem
        · exact OxTri _ h (by simp)
      · exact freshOut e (by simp [h]) (namesTri e hT)
    · rcases clearOthers_sub Lx' Ox' tx' e he with h | h
      · rcases hT' with rfl | rfl | rfl
        · exact Ox'Out _ h ℓmem
        · exact Ox'Legs _ h ℓ'mem
        · exact Ox'Tri _ h (by simp)
      · exact freshOut e (by simp [h]) (namesTri e hT)
  set m₄ := m₃.replaceRegion R
      [copyNode T.L (linkEnd rx Lx :: (clearOthers Lx Ox tx ++ clearOthers Lx' Ox' tx')),
        cornerNode (T.L.corner s) (linkEnd rx Lx) cin hx']
      [linkEnd rx Lx,linkEnd rx' Lx',bx] [(linkEnd rx Lx,(m₃.2.1.lookup (linkEnd rx Lx)).getD 0)] with hm₄
  have hn₄ : m₄.2.2.Perm ([copyNode T.L (linkEnd rx Lx :: (clearOthers Lx Ox tx ++ clearOthers Lx' Ox' tx'))] ++
      ((X ++ T.clearExtra m s Lx tx Bx Bx' e₀ ++ T.clearExtra m₂ s Lx' tx' By By' e₀) ++
        [cornerNode (T.L.corner s) (linkEnd rx Lx) cin hx'])) := by
    refine (Macro.replaceRegion_nodes m₃ R _ _ _ _ hn₃).trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.append_assoc,List.count_append,List.count_cons,List.count_nil]
    omega
  refine ⟨⟨wf,hn₁,ndx,cwx,wOx,FL₁ Bx (by simp),FL₁ Bx' (by simp),fun h => nd₁.1 (h ▸ List.mem_cons_self),empty,helen,
      txne,txO,txOut,fun x hx => ⟨FL₁ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)),
        fun h => nd₁.1 (h ▸ List.mem_cons_of_mem _ hx),fun h => nd₂.1 (h ▸ hx)⟩,nd₂.2⟩,
    ⟨wf₂,hn₂,ndx',cwx₂,
      fun o ho => by rw [(keepX o (copyIn' o (List.mem_cons_of_mem _ ho)) (Ox'Out o ho)).2]; exact wOx' o ho,
      FL₂ By (by simp),FL₂ By' (by simp),fun h => nd₃.1 (h ▸ List.mem_cons_self),by rw [word₂ e₀ helen]; exact empty,
      by rw [len₂]; omega,txne',txO',txOut',fun x hx => ⟨FL₂ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)),
        fun h => nd₃.1 (h ▸ List.mem_cons_of_mem _ hx),fun h => nd₄.1 (h ▸ hx)⟩,nd₄.2⟩,
    hn₃,distinct,apart,w₁,w₂,wTri,hn₄⟩

/-- **The connection is cleared and fused** (Section 14): value, well-formedness, nodes and planarity. -/
theorem clearFuse_spec_full (m : Macro) (wf : m.WellFormed) (s : Bool) (rx : ℕ) (Ox : List ℕ) (Lx : List StripLink)
    (cin bx : ℕ) (rx' : ℕ) (Ox' : List ℕ) (Lx' : List StripLink) (hx' : ℕ)
    (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ)) (By By' e₀ : ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm ((copyNode T.L (rx :: Ox) :: linkNodes (T.strip s) rx Lx) ++
      ((copyNode T.L (rx' :: Ox') :: linkNodes (T.strip s) rx' Lx') ++
        ([cornerNode (T.L.corner s) (linkEnd rx Lx) cin bx,cornerNode (T.L.corner s) (linkEnd rx' Lx') bx hx'] ++ X))))
    (ndx : (Ox ++ (linkLegs rx Lx ++ chainYs Lx)).Nodup) (ndx' : (Ox' ++ (linkLegs rx' Lx' ++ chainYs Lx')).Nodup)
    (phys : (Ox ++ linkLegs rx Lx ++ (Ox' ++ linkLegs rx' Lx') ++ [bx,cin,hx']).Nodup)
    (ysOut : ∀ y ∈ chainYs Lx', y ∉ linkLegs rx Lx)
    (cwx : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) rx Lx)
    (cwx' : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) rx' Lx')
    (wOx : ∀ o ∈ Ox, macroWord m o = [(T.L.strand s,false)]) (wOx' : ∀ o ∈ Ox', macroWord m o = [(T.L.strand s,false)])
    (wcin : macroWord m cin = [(T.L.host,false)]) (wbx : macroWord m bx = [(T.L.host,false)])
    (whx' : macroWord m hx' = [(T.L.host,false)])
    (fresh : (Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx) ++ (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles
        tx'))).Nodup)
    (freshOut : ∀ x ∈ Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx) ++ (By :: By' :: (tx'.map (·.2.1) ++
        chainMiddles tx')),
      x ∉ m.2.1.map Prod.fst)
    (txne : tx ≠ []) (txO : tx.map (·.1) = Ox) (txOut : chainOut Bx tx = Bx')
    (txne' : tx' ≠ []) (txO' : tx'.map (·.1) = Ox') (txOut' : chainOut By tx' = By')
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.clearFuse m s rx Ox Lx cin bx rx' Ox' Lx' hx' tx Bx Bx' tx'
        By By' e₀) ∧
      (T.clearFuse m s rx Ox Lx cin bx rx' Ox' Lx' hx' tx Bx Bx' tx' By By' e₀).WellFormed ∧
      (T.clearFuse m s rx Ox Lx cin bx rx' Ox' Lx' hx' tx Bx Bx' tx' By By' e₀).2.2.Perm
        ((X ++ T.clearExtra m s Lx tx Bx Bx' e₀ ++ T.clearExtra (T.clearOpt m s rx Lx tx Bx Bx' e₀) s Lx' tx' By By'
            e₀ ++
          [copyNode T.L (linkEnd rx Lx :: (clearOthers Lx' Ox' tx' ++ clearOthers Lx Ox tx)),
            cornerNode (T.L.corner s) (linkEnd rx Lx) cin hx']).map
          (renameNode (Equiv.swap (linkEnd rx Lx) (linkEnd rx' Lx')))) ∧
      (m.toMap.IsPlanar →
        (T.clearFuse m s rx Ox Lx cin bx rx' Ox' Lx' hx' tx Bx Bx' tx' By By' e₀).toMap.IsPlanar) := by
  obtain ⟨H₁,H₂,hn₃,distinct,apart,w₁,w₂,wTri,hn₄⟩ := T.clearFuse_hyps ⟨wf,hn,ndx,ndx',phys,ysOut,cwx,cwx',wOx,wOx',
    wcin,wbx,whx',fresh,freshOut,txne,txO,txOut,txne',txO',txOut',empty,helen⟩ mates
  set m₂ := T.clearOpt m s rx Lx tx Bx Bx' e₀ with hm₂
  set m₃ := T.clearOpt m₂ s rx' Lx' tx' By By' e₀ with hm₃
  obtain ⟨v₁,wf₂,nodes₂,-,-,-,-⟩ := T.clearOpt_spec m wf s rx Ox Lx _ H₁.hn H₁.nd H₁.cw H₁.wOthers Bx Bx' e₀ H₁.BNew
    H₁.B'New H₁.BB' H₁.empty H₁.helen mates tx H₁.tsne H₁.tsOthers H₁.tsOut H₁.tsFresh H₁.ndts
  obtain ⟨v₂,wf₃,nodes₃,-,-,-,-⟩ := T.clearOpt_spec m₂ H₂.wf s rx' Ox' Lx' _ H₂.hn H₂.nd H₂.cw H₂.wOthers By By' e₀
    H₂.BNew H₂.B'New H₂.BB' H₂.empty H₂.helen mates tx' H₂.tsne H₂.tsOthers H₂.tsOut H₂.tsFresh H₂.ndts
  set R := [copyNode T.L (linkEnd rx Lx :: clearOthers Lx Ox tx),copyNode T.L (linkEnd rx' Lx' :: clearOthers Lx' Ox'
      tx'),
      cornerNode (T.L.corner s) (linkEnd rx Lx) cin bx,cornerNode (T.L.corner s) (linkEnd rx' Lx') bx hx'] with hR
  have sub₃ : R.Subperm m₃.2.2 := (List.sublist_append_left _ _).subperm.trans hn₃.symm.subperm
  have v₄ := T.macroDenote_fuse m₃ wf₃ s (linkEnd rx Lx) (linkEnd rx' Lx') bx cin hx' _ _ sub₃ distinct apart w₁ w₂
    (by rw [wTri bx (by simp)]; exact wbx) (by rw [wTri cin (by simp)]; exact wcin)
    (by rw [wTri hx' (by simp)]; exact whx')
  have wf₄ := T.wellFormed_fuse m₃ wf₃ s (linkEnd rx Lx) (linkEnd rx' Lx') bx cin hx' _ _ sub₃ distinct apart
  set m₄ := m₃.replaceRegion R
      [copyNode T.L (linkEnd rx Lx :: (clearOthers Lx Ox tx ++ clearOthers Lx' Ox' tx')),
        cornerNode (T.L.corner s) (linkEnd rx Lx) cin hx']
      [linkEnd rx Lx,linkEnd rx' Lx',bx] [(linkEnd rx Lx,(m₃.2.1.lookup (linkEnd rx Lx)).getD 0)] with hm₄
  obtain ⟨v₅,wf₅,n₅⟩ := T.permCopy_spec m₄ wf₄ _ (linkEnd rx Lx :: (clearOthers Lx' Ox' tx' ++ clearOthers Lx Ox tx))
    (List.Perm.cons _ List.perm_append_comm) _ hn₄
  refine ⟨?_,?_,?_,?_⟩
  · show macroDenote T.alphabet m = macroDenote T.alphabet ((T.permCopy m₄ _ _).rename
      (Equiv.swap (linkEnd rx Lx) (linkEnd rx' Lx')))
    rw [macroDenote_rename T.alphabet (Equiv.swap _ _).injective,v₁,v₂,v₄,v₅]
    rfl
  · exact Macro.wellFormed_rename _ wf₅ _ (Equiv.swap _ _).injective
  · show ((T.permCopy m₄ _ _).2.2.map _).Perm _
    refine (n₅.map _).trans ?_
    refine List.Perm.map _ ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.append_assoc,List.count_append,List.count_cons,List.count_nil]
    omega

  · intro pl
    have pl₂ := clearOpt_isPlanar T m wf s rx Ox Lx _ H₁.hn H₁.nd Bx Bx' e₀ H₁.BNew H₁.B'New H₁.BB' tx H₁.tsne
      H₁.tsOthers H₁.tsOut H₁.tsFresh H₁.ndts nodes₂ pl
    have pl₃ := clearOpt_isPlanar T m₂ wf₂ s rx' Ox' Lx' _ H₂.hn H₂.nd By By' e₀ H₂.BNew H₂.B'New H₂.BB' tx' H₂.tsne
      H₂.tsOthers H₂.tsOut H₂.tsFresh H₂.ndts nodes₃ pl₂
    have pl₄ : (T.permCopy m₄ (linkEnd rx Lx :: (clearOthers Lx Ox tx ++ clearOthers Lx' Ox' tx'))
        (linkEnd rx Lx :: (clearOthers Lx' Ox' tx' ++ clearOthers Lx Ox tx))).toMap.IsPlanar := by
      refine Macro.isPlanar_fuseRegion m₃ _ wf₃ _ _ _ _
        (copyNode T.L (linkEnd rx Lx :: (clearOthers Lx' Ox' tx' ++ clearOthers Lx Ox tx)))
        (cornerNode (T.L.corner s) (linkEnd rx Lx) cin hx') (linkEnd rx Lx) (linkEnd rx' Lx') cin bx hx'
        (clearOthers Lx Ox tx) (clearOthers Lx' Ox' tx') _ (by simp [copyNode, Function.comp_def]) (by simp [copyNode,
            Function.comp_def])
        (by simp [cornerNode]) (by simp [cornerNode]) (by simp [copyNode, Function.comp_def]) (by simp [cornerNode])
            hn₃ ?_ pl₃
      refine n₅.trans ?_
      rw [List.perm_iff_count]; intro v
      simp only [List.append_assoc,List.count_append,List.count_cons,List.count_nil]
      omega
    exact Macro.rename_isPlanar _ wf₅ _ (Equiv.swap _ _).injective pl₄

end ReplayTable

end SymPlGH.Record.Direct
