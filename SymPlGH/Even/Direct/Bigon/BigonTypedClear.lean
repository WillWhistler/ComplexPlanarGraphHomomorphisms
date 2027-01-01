module

public import SymPlGH.Even.Direct.Bigon.BigonTyped

/-!
# The clearing of a stem and the corner pass keep the route typing

See Section 14. The clearing
of a stem appends the concatenated word of the crossings, bundles the chain into one strip between two grouping
junctions, and moves the strip through the COPY node; the corner pass appends the concatenated word of the crossings
of the path and passes the corner with one bundled strip. The junctions are cups on that word: the bundle wires and
the renamed ribbons are fresh at the addresses of the word and of the old ribbons, and the crossed ribbons are kept.
All other new nodes are physical coupons. No owner recipe written has a coupon, so the one-strand clause of COPY
holds with nothing to check.

* `typedStep_clearOpt`, `typedStep_passOpt`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A region replacement on a drawing whose nodes are the region and the others `X` is a typed step when every new
node is carried from a node of the region (the same kind, the same words at its ports) or written at the listed
types. -/
theorem typedStep_replaceRegion_perm' (R : RouteTyping) (m : Macro) (wf : m.WellFormed) (Rg Rg' X : List MacroVertex)
    (I : List ℕ) (fresh : List (ℕ × ℕ)) (hn : m.2.2.Perm (Rg ++ X)) (two : ∀ e ∈ I, (portList Rg).count e = 2)
    (freshOut : ∀ e ∈ fresh.map Prod.fst, e ∈ m.2.1.map Prod.fst → e ∈ I)
    (new : ∀ v ∈ Rg', (∃ u ∈ Rg, v.1 = u.1 ∧ portWords (m.replaceRegion Rg Rg' I fresh) v = portWords m u) ∨
      NodeTypedIn T R (m.replaceRegion Rg Rg' I fresh) v) :
    TypedStep T R m (m.replaceRegion Rg Rg' I fresh) :=
  typedStep_of_perm' T R wf ⟨[],by simp [Macro.replaceRegion]⟩ hn (Macro.replaceRegion_nodes m _ _ _ _ X hn) two
    (fun e he hI => macroWord_replaceRegion m Rg Rg' I fresh e hI fun hf => hI (freshOut e hf he)) new

/-- A region replacement on a drawing whose nodes are the region and the others `X` is a typed step. -/
theorem typedStep_replaceRegion_perm (R : RouteTyping) (m : Macro) (wf : m.WellFormed) (Rg Rg' X : List MacroVertex)
    (I : List ℕ) (fresh : List (ℕ × ℕ)) (hn : m.2.2.Perm (Rg ++ X)) (two : ∀ e ∈ I, (portList Rg).count e = 2)
    (freshOut : ∀ e ∈ fresh.map Prod.fst, e ∈ m.2.1.map Prod.fst → e ∈ I)
    (new : ∀ v ∈ Rg', NodeTypedIn T R (m.replaceRegion Rg Rg' I fresh) v) :
    TypedStep T R m (m.replaceRegion Rg Rg' I fresh) :=
  typedStep_replaceRegion_perm' T R m wf Rg Rg' X I fresh hn two freshOut fun v hv => Or.inr (new v hv)

/-- **The clearing step of a stem is a typed step** (Section 14): the junctions are cups on the concatenated
word of the crossings, the bundle wires `B`, `B'` read that word, and the partner of every crossed ribbon carries its
word (`ChainWords`). -/
theorem typedStep_clearStep (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (root : ℕ) (others : List ℕ) (links : List StripLink) (ne : links ≠ []) (X : List MacroVertex)
    (hn : m.2.2.Perm ((copyNode T.L (root :: others) :: linkNodes (T.strip s) root links) ++ X))
    (nd : (others ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) root links)
    (B B' e₀ : ℕ) (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (ts : List (ℕ × ℕ × ℕ)) (tsOthers : ts.map (·.1) = others) (tsOut : chainOut B ts = B')
    (tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst ∧ x ≠ B ∧ x ≠ B') :
    TypedStep T R m (T.clearStep m s root links ts B B' e₀) := by
  set ξ := chainCross links with hξ
  set m₀ := m.withCross ξ with hm₀
  set w := m.crossAt ξ with hw
  have wf₀ : m₀.WellFormed := m.wellFormed_extendWords wf _
  have hn₀m : m₀.2.2.Perm ((copyNode T.L (root :: others) :: linkNodes (T.strip s) root links) ++ X) := hn
  have sub : (copyNode T.L (root :: others) :: linkNodes (T.strip s) root links).Subperm m₀.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn₀m.symm.subperm
  have subR : (linkNodes (T.strip s) root links).Subperm m₀.2.2 := (List.sublist_cons_self _ _).subperm.trans sub
  have chainIn : ∀ x ∈ linkLegs root links, x ∈ m.2.1.map Prod.fst := fun x hx =>
    m₀.portList_mem wf₀ subR (linkLegs_mem_portList _ _ _ ne x hx)
  have ysIn : ∀ x ∈ chainYs links, x ∈ m.2.1.map Prod.fst := fun x hx =>
    m₀.portList_mem wf₀ subR ((linkNodes_portList (T.strip s) root links).symm.subset
      (List.mem_append_right _ (List.mem_append_right _ hx)))
  have lY : ∀ l ∈ links, l.1 ∈ chainYs links ∧ l.2.1 ∈ chainYs links := fun l hl =>
    ⟨List.mem_flatMap.mpr ⟨l,hl,by simp⟩,List.mem_flatMap.mpr ⟨l,hl,by simp⟩⟩
  have outerY : ∀ l ∈ links, linkOuter l ∈ chainYs links := fun l hl => by
    rcases linkOuter_mem l with h | h <;> rw [h]
    · exact (lY l hl).1
    · exact (lY l hl).2
  have innerY : ∀ l ∈ links, linkInner l ∈ chainYs links := fun l hl => by
    rcases linkInner_mem l with h | h <;> rw [h]
    · exact (lY l hl).1
    · exact (lY l hl).2
  have crossY : ∀ e ∈ ξ.map Prod.fst, e ∈ chainYs links := by
    intro e he
    simp only [hξ,chainCross,List.map_map,Function.comp_def,List.mem_map] at he
    obtain ⟨l,hl,rfl⟩ := he
    exact outerY l hl
  have crossIn : ∀ e ∈ ξ.map Prod.fst, e ∈ m.2.1.map Prod.fst := fun e he => ysIn e (crossY e he)
  -- the legs of the chain
  obtain ⟨ndO,ndC,-⟩ := List.nodup_append.mp nd
  obtain ⟨ndL,ndY,-⟩ := List.nodup_append.mp ndC
  have disLY := nodup_append_disj ndC
  have disOC := nodup_append_disj nd
  set L := linkLegs root links with hL
  set I := L.tail.dropLast with hI
  set ℓ := linkEnd root links with hℓ
  have Ltail : L = root :: L.tail := linkLegs_eq_cons_tail root links
  have tailNe : L.tail ≠ [] := by rw [hL,linkLegs_tail_map]; simpa using ne
  have tailEq : L.tail = I ++ [ℓ] := by
    have e := linkEnd_getLastD root links
    rw [← hL,Ltail,List.getLastD_cons] at e
    obtain ⟨g₀,gs₀,eq⟩ := List.exists_cons_of_ne_nil tailNe
    rw [hI,hℓ,e,eq]
    exact cons_eq_dropLast_getLastD g₀ gs₀ root
  have Lfull : L = root :: (I ++ [ℓ]) := by rw [Ltail,tailEq]
  have ndL' := ndL
  rw [Lfull] at ndL'
  have rootI : root ∉ I := fun h => (List.nodup_cons.mp ndL').1 (List.mem_append_left _ h)
  have rootℓ : root ≠ ℓ := fun h => (List.nodup_cons.mp ndL').1 (by rw [h]; simp)
  have ndI : I.Nodup := (List.nodup_append.mp (List.nodup_cons.mp ndL').2).1
  have ℓI : ℓ ∉ I := fun h => (List.nodup_append.mp (List.nodup_cons.mp ndL').2).2.2 ℓ h ℓ (by simp) rfl
  have rootN := chainIn root (by rw [Lfull]; exact List.mem_cons_self)
  have ℓN := chainIn ℓ (by rw [Lfull]; simp)
  have IL : ∀ x ∈ I, x ∈ L := fun x hx => by rw [Lfull]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
  -- step 1: the crossing word
  have st₀ : TypedStep T R m m₀ := typedStep_extendWords T R m wf _
  -- step 2: the bundled chain
  have hn₀ : m₀.2.2.Perm (linkNodes (T.strip s) root links ++ (copyNode T.L (root :: others) :: X)) := by
    refine hn₀m.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons]
    omega
  have portsC : (portList (linkNodes (T.strip s) root links)).Perm (I ++ (I ++ (root :: ℓ :: chainYs links))) := by
    refine (linkNodes_portList (T.strip s) root links).trans ?_
    have dl : L.dropLast = root :: I := by
      rw [Lfull,← List.cons_append,List.dropLast_concat]
    rw [← hL,dl,tailEq,List.perm_iff_count]; intro x
    simp only [chainYs,List.count_append,List.count_cons,List.count_nil]
    omega
  have outC : ∀ x ∈ I, x ∉ root :: ℓ :: chainYs links := by
    intro x hx h
    simp only [List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact rootI hx
    · exact ℓI hx
    · exact disLY (IL x hx) h rfl
  have keep₁ : ∀ e ∈ m.2.1.map Prod.fst, e ∉ I →
      macroWord (m₀.replaceRegion (linkNodes (T.strip s) root links)
        [bundleNode e₀ w B' ξ,stripNode (T.strip s) root B B' ℓ,unbundleNode e₀ w B (chainPartner links) ξ] I
        [(B,w),(B',w)]) e = macroWord m e := by
    intro e he hI'
    rw [macroWord_replaceRegion _ _ _ _ _ e hI' (by
      simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl | rfl)
      · exact BNew he
      · exact B'New he)]
    exact m.macroWord_withCross wf _ e he
  have YI : ∀ y ∈ chainYs links, y ∉ I := fun y hy h => disLY (IL y h) hy rfl
  have crossW : crossWord (macroWord (m₀.replaceRegion (linkNodes (T.strip s) root links)
        [bundleNode e₀ w B' ξ,stripNode (T.strip s) root B B' ℓ,unbundleNode e₀ w B (chainPartner links) ξ] I
        [(B,w),(B',w)])) ξ = crossWord (macroWord m) ξ :=
    crossWord_congr _ _ ξ fun e he => keep₁ e (crossIn e he) (YI e (crossY e he))
  have hwWord : m₀.1.word w = crossWord (macroWord m) ξ := m.word_crossAt wf _ crossIn
  have ndBB : ([(B,w),(B',w)].map Prod.fst).Nodup := by simp [BB']
  have wBB : ∀ y ∈ [B,B'], macroWord (m₀.replaceRegion (linkNodes (T.strip s) root links)
        [bundleNode e₀ w B' ξ,stripNode (T.strip s) root B B' ℓ,unbundleNode e₀ w B (chainPartner links) ξ] I
        [(B,w),(B',w)]) y = crossWord (macroWord m) ξ := by
    intro y hy
    rw [macroWord_replaceRegion_fresh _ _ _ _ _ ndBB y w (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy ⊢; rcases hy with rfl | rfl <;> simp)
      (fun h => by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        rcases hy with rfl | rfl
        · exact absurd h BNew
        · exact absurd h B'New)]
    exact hwWord
  have outerNd : (links.map linkOuter).Nodup :=
    ((chainYs_outer_inner links).nodup_iff.mp ndY).sublist (List.sublist_append_left _ _)
  have empty₀ : m₀.1.word e₀ = [] := by rw [m.word_withCross_lt _ e₀ helen]; exact empty
  have helen₀ : e₀ < m₀.1.length := lt_of_lt_of_le helen (m.length_le_withCross _)
  have st₁ := typedStep_replaceRegion_perm T R m₀ wf₀ (linkNodes (T.strip s) root links)
    [bundleNode e₀ w B' ξ,stripNode (T.strip s) root B B' ℓ,unbundleNode e₀ w B (chainPartner links) ξ]
    (copyNode T.L (root :: others) :: X) I [(B,w),(B',w)] hn₀ (count_two_of_perm portsC ndI outC)
    (fun e he hm => by
      simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · exact absurd hm BNew
      · exact absurd hm B'New) (fun v hv => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact nodeTypedIn_bundle T R _ e₀ w B' ξ empty₀ helen₀ (m.crossAt_lt _) (by rw [crossW]; exact hwWord)
          (by rw [crossW]; exact wBB B' (by simp))
      · exact P.strip _ _ _ _ _ _
      · refine nodeTypedIn_unbundle T R _ e₀ w B (chainPartner links) ξ empty₀ helen₀ (m.crossAt_lt _)
          (by rw [crossW]; exact hwWord) (by rw [crossW]; exact wBB B (by simp)) fun e he => ?_
        simp only [hξ,chainCross,List.map_map,Function.comp_def,List.mem_map] at he
        obtain ⟨l,hl,rfl⟩ := he
        rw [chainPartner_outer links outerNd l hl,keep₁ _ (ysIn _ (innerY l hl)) (YI _ (innerY l hl)),
          keep₁ _ (ysIn _ (outerY l hl)) (YI _ (outerY l hl))]
        have c := (cw.2 l hl).1
        unfold linkInner linkOuter
        split_ifs
        · exact c.symm
        · exact c)
  -- step 3: the strip through the COPY node
  set m₁ := m₀.replaceRegion (linkNodes (T.strip s) root links)
    [bundleNode e₀ w B' ξ,stripNode (T.strip s) root B B' ℓ,unbundleNode e₀ w B (chainPartner links) ξ] I
    [(B,w),(B',w)] with hm₁
  have m₁eq : m₁ = T.bundleChainStep m s root links B B' e₀ := rfl
  have nodes₁ := Macro.replaceRegion_nodes m₀ _ [bundleNode e₀ w B' ξ,
      stripNode (T.strip s) root B B' ℓ,unbundleNode e₀ w B (chainPartner links) ξ] I [(B,w),(B',w)] _ hn₀
  have hn₁ : m₁.2.2.Perm ([copyNode T.L (root :: ts.map (·.1)),stripNode (T.strip s) root B (chainOut B ts) ℓ] ++
      (X ++ [bundleNode e₀ w B' ξ,unbundleNode e₀ w B (chainPartner links) ξ])) := by
    refine nodes₁.trans ?_
    rw [tsOthers,tsOut,List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]
    omega
  have rootOthers : root ∉ others := fun h => disOC h (List.mem_append_left _ (by rw [Lfull]; exact List.mem_cons_self)) rfl
  have two₂ : ∀ e ∈ [root], (portList [copyNode T.L (root :: ts.map (·.1)),
      stripNode (T.strip s) root B (chainOut B ts) ℓ]).count e = 2 := by
    intro e he
    rw [List.mem_singleton] at he; subst he
    have rB : e ≠ B := fun h => BNew (h ▸ rootN)
    have rB' : e ≠ B' := fun h => B'New (h ▸ rootN)
    rw [tsOthers,tsOut]
    simp only [portList,List.flatMap_cons,List.flatMap_nil,ports_copyNode,stripNode,List.map_cons,List.map_nil,
      List.append_nil,List.count_append,List.count_cons,List.count_nil,beq_self_eq_true,↓reduceIte,
      List.count_eq_zero_of_not_mem rootOthers,beq_iff_eq,Ne.symm rB,Ne.symm rB',Ne.symm rootℓ]
  have st₂ := typedStep_replaceRegion_perm T R m₁ (show m₁.WellFormed from
      T.wellFormed_chainBundle m₀ wf₀ s root B B' e₀ w links ne subR ndC BNew B'New BB' (m.crossAt_lt _) helen₀)
    [copyNode T.L (root :: ts.map (·.1)),stripNode (T.strip s) root B (chainOut B ts) ℓ]
    (copyNode T.L (ℓ :: ts.map (·.2.1)) :: stripChain (T.strip s) B ts)
    (X ++ [bundleNode e₀ w B' ξ,unbundleNode e₀ w B (chainPartner links) ξ]) [root]
    (moveStripFresh m₁ root B ts) hn₁ two₂ (fun e he hm => by
      rw [moveStripFresh_names] at he
      have tf := tsFresh e he
      rcases (mem_names_replaceRegion _ _ _ _ _ e).mp hm with ⟨h,-⟩ | h
      · exact absurd h tf.1
      · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h
        · exact absurd h tf.2.1
        · exact absurd h tf.2.2) (fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact P.copy _ _
      · exact P.chain _ s B ts v hv)
  exact (st₀.trans T st₁).trans T st₂

/-- **The reordering of the legs of a COPY node is a typed step** on every drawing: the words are kept and the new
COPY node is a physical coupon of list `1`. -/
theorem typedStep_permCopy_any (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (l l' : List ℕ) :
    TypedStep T R m (T.permCopy m l l') := by
  refine ⟨⟨[],by simp [permCopy,Macro.replaceRegion]⟩,fun v hv => ?_⟩
  simp only [permCopy,Macro.replaceRegion,List.mem_append,List.mem_singleton] at hv
  rcases hv with hv | rfl
  · simp only [eraseAll] at hv
    exact Or.inl ⟨v,(@List.erase_sublist _ instBEqOfDecidableEq _ _).subset hv,rfl,
      portWords_congr v fun p _ => T.permCopy_word m l l' p.1⟩
  · exact Or.inr (P.copy _ _)

/-- **The clearing of a stem is a typed step** (Section 14): the COPY node is read from its last other leg, the
stem is cleared through it (`typedStep_clearStep`), and the new legs are read in the order of the old ones. -/
theorem typedStep_clearOpt (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (root : ℕ) (others : List ℕ) (links : List StripLink) (X : List MacroVertex)
    (hn : m.2.2.Perm ((copyNode T.L (root :: others) :: linkNodes (T.strip s) root links) ++ X))
    (nd : (others ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) root links)
    (B B' e₀ : ℕ) (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (ts : List (ℕ × ℕ × ℕ)) (tsOthers : ts.map (·.1) = others) (tsOut : chainOut B ts = B')
    (tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst ∧ x ≠ B ∧ x ≠ B') :
    TypedStep T R m (T.clearOpt m s root links ts B B' e₀) := by
  by_cases ne : links = []
  · simp only [clearOpt,ne,↓reduceIte]; exact typedStep_refl T R m
  have hc : T.clearOpt m s root links ts B B' e₀ = T.permCopy (T.clearStep (T.permCopy m (root :: ts.map (·.1))
      (root :: (ts.map (·.1)).reverse)) s root links (revChain ts) B B' e₀)
      (linkEnd root links :: (ts.map (·.2.1)).reverse) (linkEnd root links :: ts.map (·.2.1)) := by
    simp only [clearOpt,ne,↓reduceIte]
  rw [hc]
  subst tsOthers
  obtain ⟨-,wf₁,n₁⟩ := T.permCopy_spec m wf (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse)
    (List.Perm.cons _ (List.reverse_perm _).symm) (linkNodes (T.strip s) root links ++ X) (hn.trans (by simp))
  have m₁eq : m.replaceRegion [copyNode T.L (root :: ts.map (·.1))] [copyNode T.L (root :: (ts.map (·.1)).reverse)]
      [] [] = T.permCopy m (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse) := rfl
  rw [m₁eq] at wf₁ n₁
  have hn₁ : (T.permCopy m (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse)).2.2.Perm
      ((copyNode T.L (root :: (revChain ts).map (·.1)) :: linkNodes (T.strip s) root links) ++ X) := by
    rw [revChain_fst]
    refine n₁.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.cons_append,List.count_append,List.count_cons,List.count_nil]
    omega
  have w₁ : ∀ e, macroWord (T.permCopy m (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse)) e =
      macroWord m e := T.permCopy_word m _ _
  have names₁ : (T.permCopy m (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse)).2.1 = m.2.1 :=
    T.permCopy_names_eq m _ _
  have nd₁ : ((revChain ts).map (·.1) ++ (linkLegs root links ++ chainYs links)).Nodup := by
    rw [revChain_fst]; exact ((List.reverse_perm _).append_right _).nodup_iff.mpr nd
  have outs := revChain_out ts
  have st₂ := T.typedStep_clearStep R P _ wf₁ s root ((revChain ts).map (·.1)) links ne X hn₁ nd₁
    ⟨fun e he => by rw [w₁]; exact cw.1 e he,fun l hl' => by rw [w₁,w₁]; exact cw.2 l hl'⟩ B B' e₀
    (by rw [names₁]; exact BNew) (by rw [names₁]; exact B'New) BB' (by rw [T.permCopy_prog]; exact empty)
    (by rw [T.permCopy_prog]; exact helen) (revChain ts) rfl (by rw [chainOut_of_outs B _ _ outs]; exact tsOut)
    (fun x hx => by
      rw [names₁]
      rw [revChain_new,chainMiddles_of_outs _ _ outs] at hx
      refine tsFresh x ?_
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ (List.mem_reverse.mp h)
      · exact List.mem_append_right _ h)
  exact ((T.typedStep_permCopy_any R P m _ _).trans T st₂).trans T (T.typedStep_permCopy_any R P _ _ _)

/-- A host path moved and renamed keeps the decoders and the legs of its leaves, at the renamed inputs. -/
theorem shiftPath_rename_mem (σ : ℕ → ℕ) (a h : ℕ) (fs : List FringeLeaf) :
    ∀ f' ∈ shiftPath a h (fs.map (renameLeaf σ)), ∃ f ∈ fs,
      f'.decoder = f.decoder ∧ f'.input = σ f.input ∧ f'.leg = f.leg := by
  have gen : ∀ (gs : List FringeLeaf) (a : ℕ), ∀ f' ∈ shiftPath a h gs, ∃ g ∈ gs,
      f'.decoder = g.decoder ∧ f'.input = g.input ∧ f'.leg = g.leg := by
    intro gs
    induction gs with
    | nil => intro a f' hf'; exact absurd hf' List.not_mem_nil
    | cons g rest ih =>
        intro a f' hf'
        cases rest with
        | nil =>
            simp only [shiftPath,List.mem_singleton] at hf'
            subst hf'
            exact ⟨g,List.mem_cons_self,rfl,rfl,rfl⟩
        | cons g' rest' =>
            simp only [shiftPath,List.mem_cons] at hf'
            rcases hf' with rfl | hf'
            · exact ⟨g,List.mem_cons_self,rfl,rfl,rfl⟩
            · obtain ⟨k,hk,h₁,h₂,h₃⟩ := ih g'.hostIn f' (by simpa [shiftPath] using hf')
              exact ⟨k,List.mem_cons_of_mem _ hk,h₁,h₂,h₃⟩
  intro f' hf'
  obtain ⟨g,hg,h₁,h₂,h₃⟩ := gen _ a f' hf'
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  exact ⟨f,hf,h₁,h₂,h₃⟩

/-- **The corner pass is a typed step** (Section 14): the junctions are cups on the concatenated word of the
crossings of the path; the bundle wires read that word, the renamed ribbons `σ e` the words of the old ribbons `e`,
which stay on the junctions with their words; the moved leaves keep their decoders, whose nodes are carried with the
words of their renamed inputs and of their legs. -/
theorem typedStep_passOpt (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ : ℕ) (Y : List MacroVertex)
    (hn : m.2.2.Perm ((cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)) ++ Y))
    (path : HostPath h₀ fs b) (ndPath : (h₀ :: fs.flatMap leafRibbons).Nodup)
    (_member : ∀ f ∈ fs, f.decoder ∈ T.decoders f.shore)
    (ℓOld : ℓ ∉ h₀ :: fs.flatMap leafRibbons) (aOld : a ∉ h₀ :: fs.flatMap leafRibbons)
    (freshNew : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'], x ∉ m.2.1.map Prod.fst)
    (ndFresh : ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (h₀ :: pathInternal fs))).Nodup)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) :
    TypedStep T R m (T.passOpt m s σ fs ℓ a b h₀ g B B' e₀) := by
  by_cases fsne : fs = []
  · simp only [passOpt,fsne,↓reduceIte]; exact typedStep_refl T R m
  have hp : T.passOpt m s σ fs ℓ a b h₀ g B B' e₀ = T.passStep m s σ fs ℓ a b h₀ g B B' e₀ := by
    simp only [passOpt,fsne,↓reduceIte]
  rw [hp]
  set ξ := pathCrossings fs with hξ
  set m₀ := m.withCross ξ with hm₀
  set w := m.crossAt ξ with hw
  set I := h₀ :: pathInternal fs with hI
  set fr := bundlePassFresh m₀ σ (fs.flatMap leafOld) ℓ g B B' w I with hfr
  have wf₀ : m₀.WellFormed := m.wellFormed_extendWords wf _
  have hn₀ : m₀.2.2.Perm ((cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)) ++ Y) := hn
  have sub : (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)).Subperm m₀.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn₀.symm.subperm
  have regionIn : ∀ x ∈ portList (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)),
      x ∈ m.2.1.map Prod.fst := fun x hx => m₀.portList_mem wf₀ sub hx
  have ribIn : ∀ x ∈ h₀ :: fs.flatMap leafRibbons, x ∈ m.2.1.map Prod.fst := by
    intro x hx
    refine regionIn x ?_
    rw [portList_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [cornerNode]
    · obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp hx
      refine List.mem_append_right _ ?_
      obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T f x hx)
      exact List.mem_flatMap.mpr ⟨v,List.mem_flatMap.mpr ⟨f,hf,hv⟩,hp⟩
  have oldsIn : ∀ e ∈ fs.flatMap leafOld, e ∈ m.2.1.map Prod.fst := fun e he => by
    obtain ⟨f,hf,he'⟩ := List.mem_flatMap.mp he
    exact ribIn e (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f e he'⟩))
  have crossOld : ∀ e ∈ ξ.map Prod.fst, e ∈ fs.flatMap leafOld := fun e he => (pathCrossings_perm fs).subset he
  have crossIn : ∀ e ∈ ξ.map Prod.fst, e ∈ m.2.1.map Prod.fst := fun e he => oldsIn e (crossOld e he)
  -- the old ribbons are not internal
  have perm := leafRibbons_perm fs h₀ fsne
  rw [pathFinish_of_hostPath fs h₀ b path] at perm
  have nd' : (h₀ :: b :: (pathInternal fs ++ fs.flatMap leafOld)).Nodup :=
    List.nodup_cons.mpr ⟨fun h => (List.nodup_cons.mp ndPath).1 (perm.symm.subset h),
      perm.nodup_iff.mp (List.nodup_cons.mp ndPath).2⟩
  have oldI : ∀ e ∈ fs.flatMap leafOld, e ∉ I := by
    intro e he hI'
    rcases List.mem_cons.mp hI' with h | h
    · subst h
      exact (List.nodup_cons.mp nd').1 (List.mem_cons_of_mem _ (List.mem_append_right _ he))
    · exact nodup_append_disj (List.nodup_cons.mp (List.nodup_cons.mp nd').2).2 h he rfl
  have internalIn : ∀ e ∈ I, e ∈ m.2.1.map Prod.fst := by
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact ribIn _ List.mem_cons_self
    · exact ribIn e (List.mem_cons_of_mem _ ((pathInternal_sublist fs).subset h))
  have ℓIn : ℓ ∈ m.2.1.map Prod.fst := regionIn ℓ (by simp [portList,cornerNode])
  obtain ⟨wI,wσ,-,keep⟩ := T.passStep_words m wf s σ fs ℓ a b h₀ g B B' e₀ ndFresh freshNew internalIn ℓIn oldsIn
  have prog : (T.passStep m s σ fs ℓ a b h₀ g B B' e₀).1 = m₀.1 := rfl
  have crossW : crossWord (macroWord (T.passStep m s σ fs ℓ a b h₀ g B B' e₀)) ξ = crossWord (macroWord m) ξ :=
    crossWord_congr _ _ ξ fun e he => keep e (crossIn e he) (oldI e (crossOld e he))
  have hwWord : m₀.1.word w = crossWord (macroWord m) ξ := m.word_crossAt wf _ crossIn
  have ndF : (fr.map Prod.fst).Nodup := by rw [hfr,bundlePassFresh_names]; exact ndFresh
  have hpe : T.passStep m s σ fs ℓ a b h₀ g B B' e₀ = m₀.replaceRegion
      (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
      (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ w) I fr := rfl
  have wBB : ∀ y ∈ [B,B'], macroWord (T.passStep m s σ fs ℓ a b h₀ g B B' e₀) y = crossWord (macroWord m) ξ := by
    intro y hy
    rw [hpe,macroWord_replaceRegion_fresh m₀ _ _ _ _ ndF y w (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      simp only [hfr,bundlePassFresh,List.mem_append,List.mem_cons,List.mem_map,List.not_mem_nil,or_false]
      rcases hy with rfl | rfl <;> simp)
      (fun h => absurd h (freshNew y (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        rcases hy with rfl | rfl <;> simp)))]
    exact hwWord
  have empty₀ : m₀.1.word e₀ = [] := by rw [m.word_withCross_lt _ e₀ helen]; exact empty
  have helen₀ : e₀ < m₀.1.length := lt_of_lt_of_le helen (m.length_le_withCross _)
  have st₁ := typedStep_replaceRegion_perm' T R m₀ wf₀
    (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
    (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ w) Y I fr hn₀
    (cornerPath_internal_count T (T.L.corner s) ℓ a h₀ b fs path fsne ndPath ℓOld aOld)
    (fun e he hm => by
      rw [hfr,bundlePassFresh_names] at he
      rcases List.mem_append.mp he with h | h
      · exact absurd hm (freshNew e (List.mem_append_left _ h))
      rcases List.mem_cons.mp h with h | h
      · exact absurd hm (freshNew e (by simp [h]))
      rcases List.mem_cons.mp h with h | h
      · exact absurd hm (freshNew e (by simp [h]))
      rcases List.mem_cons.mp h with h | h
      · exact absurd hm (freshNew e (by simp [h]))
      · exact h) (fun v hv => by
      rw [← hpe]
      simp only [bundlePassNodes,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with (rfl | rfl | rfl) | hv | rfl
      · exact Or.inr (nodeTypedIn_bundle T R _ e₀ w B' ξ (by rw [prog]; exact empty₀) (by rw [prog]; exact helen₀)
          (by rw [prog]; exact m.crossAt_lt _) (by rw [prog,crossW]; exact hwWord)
          (by rw [crossW]; exact wBB B' (by simp)))
      · exact Or.inr (P.strip _ _ _ _ _ _)
      · refine Or.inr (nodeTypedIn_unbundle T R _ e₀ w B σ ξ (by rw [prog]; exact empty₀) (by rw [prog]; exact helen₀)
          (by rw [prog]; exact m.crossAt_lt _) (by rw [prog,crossW]; exact hwWord)
          (by rw [crossW]; exact wBB B (by simp)) fun e he => ?_)
        rw [wσ e (crossOld e he),keep e (crossIn e he) (oldI e (crossOld e he))]
      · obtain ⟨f',hf',hv'⟩ := List.mem_flatMap.mp hv
        by_cases hne : v = decoderNode f'.decoder f'.input f'.leg
        · obtain ⟨f,hf,hd,hi,hl⟩ := shiftPath_rename_mem σ a h₀ fs f' hf'
          have inOld : f.input ∈ fs.flatMap leafOld := List.mem_flatMap.mpr ⟨f,hf,List.mem_cons_self⟩
          have legIn : f.leg ∈ m.2.1.map Prod.fst := ribIn f.leg (List.mem_cons_of_mem _
            (List.mem_flatMap.mpr ⟨f,hf,by simp [leafRibbons,head_mem_linkLegs]⟩))
          have wLeg : macroWord (T.passStep m s σ fs ℓ a b h₀ g B B' e₀) f.leg = macroWord m f.leg := by
            by_cases hI' : f.leg ∈ I
            · exact wI f.leg hI'
            · exact keep f.leg legIn hI'
          have w₀In : macroWord m₀ f.input = macroWord m f.input :=
            m.macroWord_withCross wf _ f.input (oldsIn f.input inOld)
          have w₀Leg : macroWord m₀ f.leg = macroWord m f.leg := m.macroWord_withCross wf _ f.leg legIn
          refine Or.inl ⟨decoderNode f.decoder f.input f.leg,
            List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,hf,by simp [FringeLeaf.nodes]⟩),by rw [hne,hd]; rfl,?_⟩
          rw [hne,hd,hi,hl]
          simp only [portWords,decoderNode,List.flatMap_cons,List.flatMap_nil,List.append_nil,portWord,
            Bool.false_eq_true,↓reduceIte]
          rw [wσ f.input inOld,wLeg,w₀In,w₀Leg]
        · exact Or.inr (P.leaf_body _ f' v hv' hne)
      · exact Or.inr (P.corner _ _ _ _ _))
  exact (typedStep_extendWords T R m wf _).trans T (hpe ▸ st₁)

end ReplayTable

end SymPlGH.Record.Direct
