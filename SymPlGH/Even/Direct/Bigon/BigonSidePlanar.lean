module

public import SymPlGH.Even.Direct.Bigon.BigonStepPlanar
public import SymPlGH.Even.Direct.Bigon.BigonSides
public import SymPlGH.Even.Direct.Bigon.BigonClose
public import SymPlGH.Even.Direct.WriterPlanar

/-!
# The clearings of the black bigon move keep the drawing plane

See Section 14. A clearing named at one step keeps
a plane drawing plane (`clearChainGen_isPlanar`, from `clearOpt_isPlanar`); so do the preparations of the endpoints, a
strip on the empty word followed by a clearing (`sideA_isPlanar`) and a clearing between two rotations of the COPY node
(`sideBX_isPlanar`, `sideBY_isPlanar`), and both preparations together (`sidesX_isPlanar`, `sidesY_isPlanar`); so does
the clearing of one side at the closing of the face (`clearSide_isPlanar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A clearing named at one step keeps the drawing plane** (Section 14). -/
theorem clearChainGen_isPlanar (m : Macro) (wf : m.WellFormed) (t : Bool) (root : ℕ) (others : List ℕ)
    (links : List StripLink) (Y : List MacroVertex) (base K e₀ : ℕ) (lne : links ≠ []) (ts : List (ℕ × ℕ × ℕ))
    (sc : StepChain base K others ts)
    (hn : m.2.2.Perm ((copyNode T.L (root :: others) :: linkNodes (T.strip t) root links) ++ Y))
    (nd : (others ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) root links)
    (wO : ∀ o ∈ others, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (planar : m.toMap.IsPlanar) :
    (T.clearOpt m t root links ts (sweepName base K 0) (chainOut (sweepName base K 0) ts) e₀).toMap.IsPlanar := by
  obtain ⟨-,-,nodes,-⟩ := T.clearChainGen_spec m wf t root others links Y base K e₀ lne ts sc hn nd cw wO fresh empty
    helen mates
  obtain ⟨tsne,tsO,outNe,tsNe,ndts,tsJ,outJ⟩ := sc
  have new : ∀ j, sweepName base K j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base K fresh
  have B'New : chainOut (sweepName base K 0) ts ∉ m.2.1.map Prod.fst := by
    obtain ⟨j,e⟩ := outJ; rw [e]; exact new j
  refine clearOpt_isPlanar T m wf t root others links Y hn nd _ _ e₀ (new 0) B'New outNe.symm ts tsne tsO rfl
    (fun x hx => ⟨by obtain ⟨j,e⟩ := tsJ x hx; rw [e]; exact new j,(tsNe x hx).1,(tsNe x hx).2⟩) ndts ?_ planar
  simpa [clearOthers,lne] using nodes

/-- **A clearing between two rotations of the COPY node keeps the drawing plane** (Section 14): the COPY node is
read from the cleared leg, and after the clearing from another of its legs. -/
theorem clearRot_isPlanar (m : Macro) (wf : m.WellFormed) (t : Bool) (f : ℕ) (l₀ others : List ℕ)
    (L : List StripLink) (Z : List MacroVertex) (base K e₀ : ℕ) (lne : L ≠ []) (ts : List (ℕ × ℕ × ℕ))
    (sc : StepChain base K others ts) (rot₀ : l₀.IsRotated (f :: others))
    (hn : m.2.2.Perm ((copyNode T.L l₀ :: linkNodes (T.strip t) f L) ++ Z))
    (nd : (others ++ (linkLegs f L ++ chainYs L)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) f L)
    (wO : ∀ o ∈ others, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (l₂ : List ℕ)
    (rot₂ : (linkEnd f L :: ts.map (·.2.1)).IsRotated l₂) (planar : m.toMap.IsPlanar) :
    (T.permCopy (T.clearOpt (T.permCopy m l₀ (f :: others)) t f L ts (sweepName base K 0)
      (chainOut (sweepName base K 0) ts) e₀) (linkEnd f L :: ts.map (·.2.1)) l₂).toMap.IsPlanar := by
  obtain ⟨-,wf₁,hn₁,cw₁,fresh₁,w₁⟩ := T.clearRot_steps m wf t f l₀ others L Z base K rot₀.perm hn cw fresh
  set m₁ := T.permCopy m l₀ (f :: others) with hm₁
  have wO₁ : ∀ o ∈ others, macroWord m₁ o = [(T.L.strand t,false)] := fun o ho => (w₁ o).trans (wO o ho)
  have p₁ : m₁.toMap.IsPlanar :=
    T.permCopy_isPlanar m wf l₀ (f :: others) (linkNodes (T.strip t) f L ++ Z) hn rot₀ planar
  have p₂ := T.clearChainGen_isPlanar m₁ wf₁ t f others L Z base K e₀ lne ts sc hn₁ nd cw₁ wO₁ fresh₁ empty helen
    mates p₁
  obtain ⟨-,wf₂,n₂,-⟩ := T.clearChainGen_spec m₁ wf₁ t f others L Z base K e₀ lne ts sc hn₁ nd cw₁ wO₁ fresh₁ empty
    helen mates
  refine T.permCopy_isPlanar _ wf₂ _ l₂ (Z ++ T.clearExtra m₁ t L ts (sweepName base K 0)
    (chainOut (sweepName base K 0) ts) e₀) (n₂.trans ?_) rot₂ p₂
  rw [List.perm_iff_count]; intro v
  simp only [List.count_append,List.count_cons,List.count_nil]
  omega

/-- **The second half of the preparation of `x` keeps the drawing plane** (Section 14). -/
theorem sideBX_isPlanar (m : Macro) (wf : m.WellFormed) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink)
    (Z : List MacroVertex) (base K e₀ : ℕ) (lne : L ≠ [])
    (hn : m.2.2.Perm ((copyNode T.L (ℓ :: (rest ++ [f])) :: linkNodes (T.strip t) f L) ++ Z))
    (nd : ((ℓ :: rest) ++ (linkLegs f L ++ chainYs L)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) f L)
    (wO : ∀ o ∈ ℓ :: rest, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (planar : m.toMap.IsPlanar) :
    (T.sideBX m t ℓ f rest L base K e₀).toMap.IsPlanar := by
  have e : linkEnd f L :: (clearChainRev base K (ℓ :: rest)).map (·.2.1) = [linkEnd f L] ++
      (sweepName base K (2 * rest.length + 1) :: ((clearChain base K rest.reverse 0).map (·.2.1)).reverse) := by
    rw [clearChainRev_new,List.reverse_cons,clearChain_append_single]
    simp
  have rot₂ : (linkEnd f L :: (clearChainRev base K (ℓ :: rest)).map (·.2.1)).IsRotated
      (sweepName base K (2 * rest.length + 1) :: (((clearChain base K rest.reverse 0).map (·.2.1)).reverse ++
        [linkEnd f L])) := by
    rw [e]; exact List.isRotated_append
  unfold sideBX
  exact T.clearRot_isPlanar m wf t f (ℓ :: (rest ++ [f])) (ℓ :: rest) L Z base K e₀ lne _
    (stepChain_rev base K (ℓ :: rest) (List.cons_ne_nil _ _)) (List.isRotated_append (l := ℓ :: rest) (l' := [f])) hn
    nd cw wO fresh empty helen mates _ rot₂ planar

/-- **The second half of the preparation of `y` keeps the drawing plane** (Section 14). -/
theorem sideBY_isPlanar (m : Macro) (wf : m.WellFormed) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink)
    (Z : List MacroVertex) (base K e₀ : ℕ) (lne : L ≠ [])
    (hn : m.2.2.Perm ((copyNode T.L (ℓ :: f :: rest) :: linkNodes (T.strip t) f L) ++ Z))
    (nd : ((ℓ :: rest) ++ (linkLegs f L ++ chainYs L)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) f L)
    (wO : ∀ o ∈ ℓ :: rest, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (planar : m.toMap.IsPlanar) :
    (T.sideBY m t ℓ f rest L base K e₀).toMap.IsPlanar := by
  have pe : (rest ++ [ℓ]).Perm (ℓ :: rest) := List.perm_append_singleton ℓ rest
  have nd' : ((rest ++ [ℓ]) ++ (linkLegs f L ++ chainYs L)).Nodup := (pe.append_right _).nodup_iff.mpr nd
  have e : linkEnd f L :: (clearChainRev base K (rest ++ [ℓ])).map (·.2.1) =
      (linkEnd f L :: ((clearChain base K rest.reverse 2).map (·.2.1)).reverse) ++ [sweepName base K 1] := by
    rw [clearChainRev_new,List.reverse_append,List.reverse_singleton,List.singleton_append]
    simp [clearChain]
  have rot₂ : (linkEnd f L :: (clearChainRev base K (rest ++ [ℓ])).map (·.2.1)).IsRotated
      (sweepName base K 1 :: linkEnd f L :: ((clearChain base K rest.reverse 2).map (·.2.1)).reverse) := by
    rw [e]; exact List.isRotated_append
  unfold sideBY
  exact T.clearRot_isPlanar m wf t f (ℓ :: f :: rest) (rest ++ [ℓ]) L Z base K e₀ lne _
    (stepChain_rev base K (rest ++ [ℓ]) (by simp)) (List.isRotated_append (l := [ℓ]) (l' := f :: rest)) hn nd' cw
    (fun o ho => wO o (pe.subset ho)) fresh empty helen mates _ rot₂ planar

/-- **The first half of the preparation of an endpoint keeps the drawing plane** (Section 14): the strip on the
empty word, then the clearing of the stem of the corner of the face. -/
theorem sideA_isPlanar (m : Macro) (wf : m.WellFormed) (t : Bool) (ra : ℕ) (others : List ℕ) (La : List StripLink)
    (Y : List MacroVertex) (base K e₀ : ℕ) (one : others ≠ [])
    (hn : m.2.2.Perm ((copyNode T.L (ra :: others) :: linkNodes (T.strip t) ra La) ++ Y))
    (nd : (others ++ linkLegs ra La ++ chainYs La).Nodup)
    (cwA : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (wO : ∀ o ∈ others, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (planar : m.toMap.IsPlanar) :
    (T.sideA m t ra others La base K e₀).toMap.IsPlanar := by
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
  have newK : ∀ j, sweepName base K j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base K fresh
  have nd3 : [sweepName base K 0,sweepName base K 1,sweepName base K 2].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,not_false_eq_true,List.nodup_nil,
      and_true]
    refine ⟨⟨fun h => ?_,fun h => ?_⟩,fun h => ?_⟩ <;> have := (sweepName_injective base h).2 <;> omega
  have wra : macroWord m ra = [(T.L.strand t,false)] := cwA.1 ra (by cases La <;> simp [linkLegs])
  have new3 : ∀ e ∈ [sweepName base K 0,sweepName base K 1,sweepName base K 2], e ∉ m.2.1.map Prod.fst := by
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl <;> exact newK _
  obtain ⟨-,wf₁,n₁,keep₁,names₁,wra',wy,wy',prog₁⟩ := T.insertStrip_spec m wf t ra (sweepName base K 0)
    (sweepName base K 1) (sweepName base K 2) e₀ others (linkNodes (T.strip t) ra La ++ Y) hn wra new3 nd3 empty helen
  have p₁ := T.insertStrip_isPlanar m wf t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀ others
    (linkNodes (T.strip t) ra La ++ Y) hn new3 nd3 planar
  set m₁ := T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀ others with hm₁
  have hLA : linkNodes (T.strip t) (sweepName base K 0) ((sweepName base K 1,sweepName base K 2,ra,false) :: La) =
      stripNode (T.strip t) ra (sweepName base K 1) (sweepName base K 2) (sweepName base K 0) ::
        linkNodes (T.strip t) ra La := by simp [linkNodes]
  have hn₁ : m₁.2.2.Perm ((copyNode T.L (sweepName base K 0 :: others) :: linkNodes (T.strip t) (sweepName base K 0)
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
  have k₁ : ∀ e ∈ m.2.1.map Prod.fst, macroWord m₁ e = macroWord m e := fun e he => (keep₁ e he).2
  have cw₁ : ChainWords (macroWord m₁) T.oldLetters T.letterPath (T.L.strand t) (sweepName base K 0)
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
  have wO₁ : ∀ o ∈ others, macroWord m₁ o = [(T.L.strand t,false)] := fun o ho => by
    rw [k₁ o (copyIn o (List.mem_cons_of_mem _ ho))]; exact wO o ho
  have fresh₁ : ∀ e ∈ m₁.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K + 1 ∧ e = sweepName base k' j := fun e he => by
    rcases names₁ e he with h | h
    · exact (fresh e h).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl <;> exact Or.inr ⟨K,_,Nat.lt_succ_self K,rfl⟩
  unfold sideA
  rw [← hm₁]
  exact T.clearChainGen_isPlanar m₁ wf₁ t (sweepName base K 0) others
    ((sweepName base K 1,sweepName base K 2,ra,false) :: La) _ base (K+1) e₀ (List.cons_ne_nil _ _)
    (clearChainRev base (K+1) others) (stepChain_rev base (K+1) others one) hn₁ nd₁ cw₁ wO₁ fresh₁
    (by rw [prog₁]; exact empty) (by rw [prog₁]; exact helen) mates p₁

/-- **The preparation of the endpoint `x` keeps the drawing plane** (Section 14). -/
theorem sidesX_isPlanar (m : Macro) (wf : m.WellFormed) (t : Bool) (ra rb : ℕ) (os : List ℕ) (La Lb : List StripLink)
    (Y : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L (ra :: (os ++ [rb])) :: linkNodes (T.strip t) ra La) ++
      (linkNodes (T.strip t) rb Lb ++ Y)))
    (ndL₁ : (os ++ linkLegs ra La ++ chainYs La ++ linkLegs rb Lb).Nodup)
    (ndL₂ : (os ++ linkLegs ra La ++ linkLegs rb Lb ++ chainYs Lb).Nodup)
    (cwA : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (cwB : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) rb Lb)
    (wO : ∀ o ∈ os, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (planar : m.toMap.IsPlanar) :
    (T.sideBX (T.sideA m t ra (os ++ [rb]) La base K e₀) t (linkEnd ra La)
      (sweepName base (K+1) 1) (((clearChain base (K+1) os.reverse 2).map (·.2.1)).reverse)
      ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb) base (K+2) e₀).toMap.IsPlanar := by
  have nd : ((os ++ [rb]) ++ linkLegs ra La ++ chainYs La).Nodup := nodup_of_count_le ndL₁ fun x => by
    rw [linkLegs_eq_cons_tail rb Lb]
    simp only [List.count_append,List.count_cons,List.count_nil]
    omega
  have wO' : ∀ o ∈ os ++ [rb], macroWord m o = [(T.L.strand t,false)] := fun o ho => by
    rcases List.mem_append.mp ho with ho | ho
    · exact wO o ho
    · rw [List.mem_singleton.mp ho]; exact cwB.1 rb (by cases Lb <;> simp [linkLegs])
  have pA := T.sideA_isPlanar m wf t ra (os ++ [rb]) La (linkNodes (T.strip t) rb Lb ++ Y) base K e₀ (by simp) hn nd
    cwA wO' fresh empty helen mates planar
  obtain ⟨-,wf₅,⟨J₅,n₅⟩,-,fresh₅,cwLB,wleg₅,ndOut₅,-,emp₅,len₅⟩ :=
    T.sideAX_spec m wf t ra rb os La Lb Y base K e₀ hn ndL₁ ndL₂ cwA cwB wO fresh empty helen mates
  exact T.sideBX_isPlanar _ wf₅ t (linkEnd ra La) (sweepName base (K+1) 1) _ _ _ base (K+2) e₀ (List.cons_ne_nil _ _)
    n₅ ndOut₅ cwLB wleg₅ fresh₅ emp₅ len₅ mates pA

/-- **The preparation of the endpoint `y` keeps the drawing plane** (Section 14). -/
theorem sidesY_isPlanar (m : Macro) (wf : m.WellFormed) (t : Bool) (ra rb : ℕ) (os : List ℕ) (La Lb : List StripLink)
    (Y : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L (ra :: rb :: os) :: linkNodes (T.strip t) ra La) ++
      (linkNodes (T.strip t) rb Lb ++ Y)))
    (ndL₁ : (os ++ linkLegs ra La ++ chainYs La ++ linkLegs rb Lb).Nodup)
    (ndL₂ : (os ++ linkLegs ra La ++ linkLegs rb Lb ++ chainYs Lb).Nodup)
    (cwA : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (cwB : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) rb Lb)
    (wO : ∀ o ∈ os, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (planar : m.toMap.IsPlanar) :
    (T.sideBY (T.sideA m t ra (rb :: os) La base K e₀) t (linkEnd ra La)
      (sweepName base (K+1) (2 * os.length + 1)) (((clearChain base (K+1) os.reverse 0).map (·.2.1)).reverse)
      ((sweepName base (K+1) (2 * os.length),sweepName base (K+1) (2 * os.length + 2),rb,false) :: Lb) base (K+2)
      e₀).toMap.IsPlanar := by
  have nd : ((rb :: os) ++ linkLegs ra La ++ chainYs La).Nodup := nodup_of_count_le ndL₁ fun x => by
    rw [linkLegs_eq_cons_tail rb Lb]
    simp only [List.cons_append,List.count_append,List.count_cons,List.count_nil]
    omega
  have wO' : ∀ o ∈ rb :: os, macroWord m o = [(T.L.strand t,false)] := fun o ho => by
    rcases List.mem_cons.mp ho with h | ho
    · rw [h]; exact cwB.1 rb (by cases Lb <;> simp [linkLegs])
    · exact wO o ho
  have pA := T.sideA_isPlanar m wf t ra (rb :: os) La (linkNodes (T.strip t) rb Lb ++ Y) base K e₀
    (List.cons_ne_nil _ _) hn nd cwA wO' fresh empty helen mates planar
  obtain ⟨-,wf₅,⟨J₅,n₅⟩,-,fresh₅,cwLB,wleg₅,ndOut₅,-,emp₅,len₅⟩ :=
    T.sideAY_spec m wf t ra rb os La Lb Y base K e₀ hn ndL₁ ndL₂ cwA cwB wO fresh empty helen mates
  exact T.sideBY_isPlanar _ wf₅ t (linkEnd ra La) _ _ _ _ base (K+2) e₀ (List.cons_ne_nil _ _) n₅ ndOut₅ cwLB wleg₅
    fresh₅ emp₅ len₅ mates pA

/-- **The clearing of the one strip of one side keeps the drawing plane** (Section 14). -/
theorem clearSide_isPlanar (m : Macro) (wf : m.WellFormed) (t : Bool) (W : SlideSide) (os : List ℕ)
    (Y : List MacroVertex) (base K e₀ : ℕ) (one : os ≠ [])
    (hn : m.2.2.Perm ([copyNode T.L (W.n :: os),stripNode (T.strip t) W.ℓ W.y₁ W.y₂ W.n] ++ Y))
    (nd : (os ++ [W.n,W.ℓ,W.y₁,W.y₂]).Nodup)
    (wℓ : macroWord m W.ℓ = [(T.L.strand t,false)]) (wn : macroWord m W.n = [(T.L.strand t,false)])
    (wO : ∀ o ∈ os, macroWord m o = [(T.L.strand t,false)])
    (wy : macroWord m W.y₂ = macroWord m W.y₁) (oldY : ∀ a ∈ macroWord m W.y₁, a.1 ∈ T.oldLetters)
    (basedY : PathChain T.letterPath 1 (macroWord m W.y₁))
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (planar : m.toMap.IsPlanar) :
    (T.clearOpt m t W.n [(W.y₁,W.y₂,W.ℓ,false)] (clearChain base K os 0)
      (sweepName base K 0) (chainOut (sweepName base K 0) (clearChain base K os 0)) e₀).toMap.IsPlanar := by
  obtain ⟨nd',cw⟩ := T.clearSide_link m t W os nd wℓ wn wy oldY basedY
  exact T.clearChainGen_isPlanar m wf t W.n os [(W.y₁,W.y₂,W.ℓ,false)] Y base K e₀ (List.cons_ne_nil _ _)
    (clearChain base K os 0) (stepChain_clearChain base K os one) hn nd' cw wO fresh empty helen mates planar

end ReplayTable

end SymPlGH.Record.Direct
