module

public import SymPlGH.Even.Direct.Bigon.BigonCloseTyped
public import SymPlGH.Even.Direct.Bigon.BigonSides

/-!
# The preparation of the endpoints keeps the route typing

See Section 14. The clearing of a stem along a chain
of the fresh names of one step (`clearChainGen_typed`) and the two halves of the preparation of one endpoint of the
black face (`sideA_typed`: the strip on the empty word and the first clearing; `sideBY_typed`, `sideBX_typed`: the
second clearing between two readings of the COPY node from other legs) are typed steps. No step writes an owner recipe
with a coupon, so the one-strand clause of COPY holds with nothing to check.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The clearing of a stem along a chain of the fresh names of one step is a typed step** (Section 14). -/
theorem clearChainGen_typed (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (t : Bool)
    (root : ℕ) (others : List ℕ) (links : List StripLink) (Y : List MacroVertex) (base K e₀ : ℕ)
    (ts : List (ℕ × ℕ × ℕ)) (sc : StepChain base K others ts)
    (hn : m.2.2.Perm ((copyNode T.L (root :: others) :: linkNodes (T.strip t) root links) ++ Y))
    (nd : (others ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) root links)
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) :
    TypedStep T R m (T.clearOpt m t root links ts (sweepName base K 0) (chainOut (sweepName base K 0) ts) e₀) := by
  obtain ⟨-,tsO,BB',tsNe,-,tsJ,outJ⟩ := sc
  have new : ∀ j, sweepName base K j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base K fresh
  have B'New : chainOut (sweepName base K 0) ts ∉ m.2.1.map Prod.fst := by
    obtain ⟨j,e⟩ := outJ; rw [e]; exact new j
  exact T.typedStep_clearOpt R P m wf t root others links Y hn nd cw (sweepName base K 0) _ e₀ (new 0) B'New
    BB'.symm empty helen _ tsO rfl fun x hx =>
      ⟨by obtain ⟨j,e⟩ := tsJ x hx; rw [e]; exact new j,(tsNe x hx).1,(tsNe x hx).2⟩

/-- **The first half of the preparation of one endpoint is a typed step** (Section 14). -/
theorem sideA_typed (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (t : Bool) (ra : ℕ)
    (others : List ℕ) (La : List StripLink) (Y : List MacroVertex) (base K e₀ : ℕ) (one : others ≠ [])
    (hn : m.2.2.Perm ((copyNode T.L (ra :: others) :: linkNodes (T.strip t) ra La) ++ Y))
    (nd : (others ++ linkLegs ra La ++ chainYs La).Nodup)
    (cwA : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) :
    TypedStep T R m (T.sideA m t ra others La base K e₀) := by
  -- the ribbons of the region
  have inM : ∀ x ∈ portList (copyNode T.L (ra :: others) :: linkNodes (T.strip t) ra La),
      x ∈ m.2.1.map Prod.fst := fun x hx => by
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact wf.ports v (hn.symm.subset (List.mem_append_left _ hv)) p hp'
  have copyIn : ∀ x ∈ ra :: others, x ∈ m.2.1.map Prod.fst := fun x hx =>
    inM x (by rw [portList_cons]; exact List.mem_append_left _ (by simpa [ports_copyNode] using hx))
  have AIn : ∀ x ∈ linkLegs ra La ++ chainYs La, x ∈ m.2.1.map Prod.fst := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · by_cases hL : La = []
      · subst hL; simp only [linkLegs,List.mem_singleton] at hx; rw [hx]; exact copyIn ra List.mem_cons_self
      · obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (linkLegs_mem_portList (T.strip t) ra La hL x hx)
        exact inM x (List.mem_flatMap.mpr ⟨v,List.mem_cons_of_mem _ hv,hp⟩)
    · obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (chainYs_mem_portList (T.strip t) ra La x hx)
      exact inM x (List.mem_flatMap.mpr ⟨v,List.mem_cons_of_mem _ hv,hp⟩)
  have oldIn : ∀ x ∈ others ++ linkLegs ra La ++ chainYs La, x ∈ m.2.1.map Prod.fst := by
    intro x hx
    rw [List.append_assoc] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact copyIn x (List.mem_cons_of_mem _ hx)
    · exact AIn x hx
  -- the insertion
  have newK : ∀ j, sweepName base K j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base K fresh
  have nd3 : [sweepName base K 0,sweepName base K 1,sweepName base K 2].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.not_mem_nil,not_false_eq_true,
      List.nodup_nil,and_true]
    refine ⟨⟨fun h => ?_,fun h => ?_⟩,fun h => ?_⟩ <;> have := (sweepName_injective base h).2 <;> omega
  have wra : macroWord m ra = [(T.L.strand t,false)] := cwA.1 ra (by cases La <;> simp [linkLegs])
  obtain ⟨v₁,wf₁,n₁,keep₁,names₁,wra',wy,wy',prog₁⟩ := T.insertStrip_spec m wf t ra (sweepName base K 0)
    (sweepName base K 1) (sweepName base K 2) e₀ others (linkNodes (T.strip t) ra La ++ Y) hn wra (fun e he => by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl | rfl | rfl <;> exact newK _) nd3 empty helen
  -- the clearing of the stem of `ra`
  have hLA : linkNodes (T.strip t) (sweepName base K 0) ((sweepName base K 1,sweepName base K 2,ra,false) :: La) =
      stripNode (T.strip t) ra (sweepName base K 1) (sweepName base K 2) (sweepName base K 0) ::
        linkNodes (T.strip t) ra La := by simp [linkNodes]
  have hn₁ : (T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀ others).2.2.Perm
      ((copyNode T.L (sweepName base K 0 :: others) :: linkNodes (T.strip t) (sweepName base K 0)
        ((sweepName base K 1,sweepName base K 2,ra,false) :: La)) ++ (Y ++
          [bundleNode e₀ e₀ (sweepName base K 2) [],unbundleNode e₀ e₀ (sweepName base K 1) (fun e => e) []])) := by
    refine n₁.trans ?_
    rw [hLA,List.perm_iff_count]; intro v
    simp only [List.cons_append,List.nil_append,List.append_assoc,List.count_append,List.count_cons,List.count_nil]
    omega
  have oldNd : ([sweepName base K 0,sweepName base K 1,sweepName base K 2] ++
      (others ++ linkLegs ra La ++ chainYs La)).Nodup :=
    List.nodup_append.mpr ⟨nd3,nd,fun a ha b hb e => by
      subst e
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact newK _ (oldIn _ hb)⟩
  have nd₁ : (others ++ (linkLegs (sweepName base K 0) ((sweepName base K 1,sweepName base K 2,ra,false) :: La) ++
      chainYs ((sweepName base K 1,sweepName base K 2,ra,false) :: La))).Nodup := by
    refine nodup_of_count_le oldNd fun x => ?_
    simp only [linkLegs,chainYs,List.flatMap_cons,List.cons_append,List.nil_append,List.append_assoc,List.count_append,
      List.count_cons,List.count_nil]
    omega
  have k₁ : ∀ e ∈ m.2.1.map Prod.fst, macroWord (T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1)
      (sweepName base K 2) e₀ others) e = macroWord m e := fun e he => (keep₁ e he).2
  have cw₁ : ChainWords (macroWord (T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2)
      e₀ others)) T.oldLetters T.letterPath (T.L.strand t) (sweepName base K 0)
      ((sweepName base K 1,sweepName base K 2,ra,false) :: La) := by
    refine ⟨fun e he => ?_,fun l hl => ?_⟩
    · rcases List.mem_cons.mp (by simpa [linkLegs] using he) with rfl | he
      · exact wra'
      · rw [k₁ e (AIn e (List.mem_append_left _ he))]; exact cwA.1 e he
    · rcases List.mem_cons.mp hl with rfl | hl
      · refine ⟨by rw [wy,wy'],fun a ha => by rw [wy] at ha; simp at ha,by rw [wy]; simp [PathChain]⟩
      · have y₁ := AIn l.1 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))
        have y₂ := AIn l.2.1 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))
        rw [k₁ _ y₁,k₁ _ y₂]; exact cwA.2 l hl
  have fresh₁ : ∀ e ∈ (T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀
      others).2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K + 1 ∧ e = sweepName base k' j := fun e he => by
    rcases names₁ e he with h | h
    · exact (fresh e h).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl <;> exact Or.inr ⟨K,_,Nat.lt_succ_self K,rfl⟩
  have st₁ := T.typedStep_insertStrip R P m wf t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀
    others (List.singleton_sublist.mpr (hn.symm.subset (by simp))).subperm
    (fun e he => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl <;> exact newK _) nd3 empty helen
  have st₂ := T.clearChainGen_typed R P _ wf₁ t (sweepName base K 0) others
    ((sweepName base K 1,sweepName base K 2,ra,false) :: La) _ base (K+1) e₀ (clearChainRev base (K+1) others)
    (stepChain_rev base (K+1) others one) hn₁ nd₁ cw₁ fresh₁ (by rw [prog₁]; exact empty) (by rw [prog₁]; exact helen)
  exact st₁.trans T st₂

/-- **The second half of the preparation of the endpoint `y` is a typed step** (Section 14). -/
theorem sideBY_typed (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (t : Bool) (ℓ f : ℕ)
    (rest : List ℕ) (L : List StripLink) (Z : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L (ℓ :: f :: rest) :: linkNodes (T.strip t) f L) ++ Z))
    (nd : ((ℓ :: rest) ++ (linkLegs f L ++ chainYs L)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) f L)
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) :
    TypedStep T R m (T.sideBY m t ℓ f rest L base K e₀) := by
  obtain ⟨-,wf₁,n₁⟩ := T.permCopy_spec m wf (ℓ :: f :: rest) (f :: (rest ++ [ℓ]))
    (List.perm_append_singleton ℓ (f :: rest)).symm (linkNodes (T.strip t) f L ++ Z) hn
  have m₁eq : m.replaceRegion [copyNode T.L (ℓ :: f :: rest)] [copyNode T.L (f :: (rest ++ [ℓ]))] [] [] =
    T.permCopy m (ℓ :: f :: rest) (f :: (rest ++ [ℓ])) := rfl
  rw [m₁eq] at wf₁ n₁
  have hn₁ : (T.permCopy m (ℓ :: f :: rest) (f :: (rest ++ [ℓ]))).2.2.Perm
      ((copyNode T.L (f :: (rest ++ [ℓ])) :: linkNodes (T.strip t) f L) ++ Z) := by
    refine n₁.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.cons_append,List.count_append,List.count_cons,List.count_nil]
    omega
  have w₁ := T.permCopy_word m (ℓ :: f :: rest) (f :: (rest ++ [ℓ]))
  have st₂ := T.clearChainGen_typed R P _ wf₁ t f (rest ++ [ℓ]) L Z base K e₀ (clearChainRev base K (rest ++ [ℓ]))
    (stepChain_rev base K (rest ++ [ℓ]) (by simp)) hn₁ (((List.perm_append_singleton ℓ rest).append_right _).nodup_iff.mpr nd)
    ⟨fun e he => by rw [w₁]; exact cw.1 e he,fun l hl => by rw [w₁,w₁]; exact cw.2 l hl⟩
    (fun e he => fresh e (T.permCopy_names' m _ _ e he)) (by rw [T.permCopy_prog]; exact empty)
    (by rw [T.permCopy_prog]; exact helen)
  exact ((T.typedStep_permCopy_any R P m _ _).trans T st₂).trans T (T.typedStep_permCopy_any R P _ _ _)

/-- **The second half of the preparation of the endpoint `x` is a typed step** (Section 14). -/
theorem sideBX_typed (R : RouteTyping) (P : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (t : Bool) (ℓ f : ℕ)
    (rest : List ℕ) (L : List StripLink) (Z : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L (ℓ :: (rest ++ [f])) :: linkNodes (T.strip t) f L) ++ Z))
    (nd : ((ℓ :: rest) ++ (linkLegs f L ++ chainYs L)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) f L)
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) :
    TypedStep T R m (T.sideBX m t ℓ f rest L base K e₀) := by
  obtain ⟨-,wf₁,n₁⟩ := T.permCopy_spec m wf (ℓ :: (rest ++ [f])) (f :: ℓ :: rest)
    (List.perm_append_singleton f (ℓ :: rest)) (linkNodes (T.strip t) f L ++ Z) hn
  have m₁eq : m.replaceRegion [copyNode T.L (ℓ :: (rest ++ [f]))] [copyNode T.L (f :: ℓ :: rest)] [] [] =
    T.permCopy m (ℓ :: (rest ++ [f])) (f :: ℓ :: rest) := rfl
  rw [m₁eq] at wf₁ n₁
  have hn₁ : (T.permCopy m (ℓ :: (rest ++ [f])) (f :: ℓ :: rest)).2.2.Perm
      ((copyNode T.L (f :: ℓ :: rest) :: linkNodes (T.strip t) f L) ++ Z) := by
    refine n₁.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.cons_append,List.count_append,List.count_cons,List.count_nil]
    omega
  have w₁ := T.permCopy_word m (ℓ :: (rest ++ [f])) (f :: ℓ :: rest)
  have st₂ := T.clearChainGen_typed R P _ wf₁ t f (ℓ :: rest) L Z base K e₀ (clearChainRev base K (ℓ :: rest))
    (stepChain_rev base K (ℓ :: rest) (List.cons_ne_nil _ _)) hn₁ nd
    ⟨fun e he => by rw [w₁]; exact cw.1 e he,fun l hl => by rw [w₁,w₁]; exact cw.2 l hl⟩
    (fun e he => fresh e (T.permCopy_names' m _ _ e he)) (by rw [T.permCopy_prog]; exact empty)
    (by rw [T.permCopy_prog]; exact helen)
  exact ((T.typedStep_permCopy_any R P m _ _).trans T st₂).trans T (T.typedStep_permCopy_any R P _ _ _)

end ReplayTable

end SymPlGH.Record.Direct
