module

public import SymPlGH.Even.Direct.OldBasedSteps
public import SymPlGH.Even.Direct.Bigon.BigonSides
public import SymPlGH.Even.Direct.Bigon.BigonClose

/-!
# The clearings of the black bigon move keep the based words of the old ribbons

See Section 14 (the moves write whole based words between
junctions). The legs of a COPY node and the legs and wires of a stem on one of its legs are ribbons of the drawing
(`stem_names`). A clearing of that stem keeps the based words of the old ribbons (`clearStem_based`), so do a clearing
between two readings of the COPY node (`clearRot_based`), the preparations of the endpoints (`sideA_based`,
`sideBX_based`, `sideBY_based`, `sidesX_based`, `sidesY_based`) and the clearing of one side at the closing of the face
(`clearSide_based`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- The crossings of a chain are among its `Y` ribbons. -/
theorem chainCross_names {m : Macro} {root : ℕ} {links : List StripLink}
    (inM : ∀ x ∈ linkLegs root links ++ chainYs links, x ∈ m.2.1.map Prod.fst) :
    ∀ e ∈ (chainCross links).map Prod.fst, e ∈ m.2.1.map Prod.fst := by
  intro e he
  simp only [chainCross,List.map_map,List.mem_map,Function.comp_def] at he
  obtain ⟨l,hl,rfl⟩ := he
  refine inM _ (List.mem_append_right _ ?_)
  rcases linkOuter_mem l with h | h <;> rw [h] <;> exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩

/-- The first leg of a chain with distinct legs is none of its inner legs. -/
theorem root_not_inner {root : ℕ} {links : List StripLink} (nd : (linkLegs root links).Nodup) :
    root ∉ (linkLegs root links).tail.dropLast := by
  rw [linkLegs_eq_cons_tail root links] at nd
  exact fun h => (List.nodup_cons.mp nd).1 (List.dropLast_subset _ h)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The legs of a COPY node and the legs and wires of a stem on one of its legs are ribbons of the drawing. -/
theorem stem_names (m : Macro) (wf : m.WellFormed) (t : Bool) (root : ℕ) (legs : List ℕ) (links : List StripLink)
    (Y : List MacroVertex) (hn : m.2.2.Perm ((copyNode T.L legs :: linkNodes (T.strip t) root links) ++ Y))
    (hroot : root ∈ legs) :
    (∀ x ∈ legs, x ∈ m.2.1.map Prod.fst) ∧ ∀ x ∈ linkLegs root links ++ chainYs links, x ∈ m.2.1.map Prod.fst := by
  have inM : ∀ x ∈ portList (copyNode T.L legs :: linkNodes (T.strip t) root links), x ∈ m.2.1.map Prod.fst :=
    fun x hx => by
      obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
      exact wf.ports v (hn.symm.subset (List.mem_append_left _ hv)) p hp'
  have copyIn : ∀ x ∈ legs, x ∈ m.2.1.map Prod.fst := fun x hx =>
    inM x (by rw [portList_cons]; exact List.mem_append_left _ (by simpa [ports_copyNode] using hx))
  refine ⟨copyIn,fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · by_cases hL : links = []
    · subst hL
      simp only [linkLegs,List.mem_singleton] at hx
      rw [hx]
      exact copyIn root hroot
    · obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (linkLegs_mem_portList (T.strip t) root links hL x hx)
      exact inM x (List.mem_flatMap.mpr ⟨v,List.mem_cons_of_mem _ hv,hp⟩)
  · obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (chainYs_mem_portList (T.strip t) root links x hx)
    exact inM x (List.mem_flatMap.mpr ⟨v,List.mem_cons_of_mem _ hv,hp⟩)

/-- **A clearing of a stem keeps the based words of the old ribbons** (Section 14): the stem on a leg `root` of a COPY
node, with distinct legs. -/
theorem clearStem_based (m : Macro) (wf : m.WellFormed) (t : Bool) (root : ℕ) (legs : List ℕ)
    (links : List StripLink) (Y : List MacroVertex) (hroot : root ∈ legs)
    (hn : m.2.2.Perm ((copyNode T.L legs :: linkNodes (T.strip t) root links) ++ Y))
    (nd : (linkLegs root links).Nodup) (based : T.OldBased m) (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) :
    T.OldBased (T.clearOpt m t root links ts B B' e₀) := by
  obtain ⟨legsIn,AIn⟩ := T.stem_names m wf t root legs links Y hn hroot
  exact based.clearOpt (NamesOK.of_wellFormed wf) t root links ts B B' e₀ (legsIn root hroot) (root_not_inner nd)
    (chainCross_names AIn)

/-- **A clearing between two readings of the COPY node keeps the based words of the old ribbons** (Section 14): the
COPY node is read from the cleared leg, and after the clearing from another of its legs. -/
theorem clearRot_based (m : Macro) (wf : m.WellFormed) (t : Bool) (f : ℕ) (l₀ l₁ : List ℕ) (L : List StripLink)
    (Z : List MacroVertex) (hf : f ∈ l₀) (hn : m.2.2.Perm ((copyNode T.L l₀ :: linkNodes (T.strip t) f L) ++ Z))
    (nd : (linkLegs f L).Nodup) (based : T.OldBased m) (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) (l₂ l₃ : List ℕ) :
    T.OldBased (T.permCopy (T.clearOpt (T.permCopy m l₀ l₁) t f L ts B B' e₀) l₂ l₃) := by
  obtain ⟨legsIn,AIn⟩ := T.stem_names m wf t f l₀ L Z hn hf
  have names₁ : (T.permCopy m l₀ l₁).2.1 = m.2.1 := T.permCopy_names_eq m _ _
  have h₁ : NamesOK (T.permCopy m l₀ l₁) := (NamesOK.of_wellFormed wf).replaceRegion _ _ [] [] List.nodup_nil
    (fun _ h' => absurd h' List.not_mem_nil) (fun _ h' => absurd h' List.not_mem_nil)
  refine ((based.permCopy l₀ l₁).clearOpt h₁ t f L ts B B' e₀ ?_ (root_not_inner nd) ?_).permCopy l₂ l₃
  · rw [names₁]; exact legsIn f hf
  · rw [names₁]; exact chainCross_names AIn

/-- **The second half of the preparation of `x` keeps the based words of the old ribbons** (Section 14). -/
theorem sideBX_based (m : Macro) (wf : m.WellFormed) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink)
    (Z : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L (ℓ :: (rest ++ [f])) :: linkNodes (T.strip t) f L) ++ Z))
    (nd : ((ℓ :: rest) ++ (linkLegs f L ++ chainYs L)).Nodup) (based : T.OldBased m) :
    T.OldBased (T.sideBX m t ℓ f rest L base K e₀) :=
  T.clearRot_based m wf t f _ _ L Z (by simp) hn (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1 based _ _ _
    e₀ _ _

/-- **The second half of the preparation of `y` keeps the based words of the old ribbons** (Section 14). -/
theorem sideBY_based (m : Macro) (wf : m.WellFormed) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink)
    (Z : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L (ℓ :: f :: rest) :: linkNodes (T.strip t) f L) ++ Z))
    (nd : ((ℓ :: rest) ++ (linkLegs f L ++ chainYs L)).Nodup) (based : T.OldBased m) :
    T.OldBased (T.sideBY m t ℓ f rest L base K e₀) :=
  T.clearRot_based m wf t f _ _ L Z (by simp) hn (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1 based _ _ _
    e₀ _ _

/-- **The first half of the preparation of an endpoint keeps the based words of the old ribbons**
(Section 14): the strip on the empty word, then the clearing of the stem of the corner of the face. -/
theorem sideA_based (m : Macro) (wf : m.WellFormed) (t : Bool) (ra : ℕ) (others : List ℕ) (La : List StripLink)
    (Y : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L (ra :: others) :: linkNodes (T.strip t) ra La) ++ Y))
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) (based : T.OldBased m) :
    T.OldBased (T.sideA m t ra others La base K e₀) := by
  obtain ⟨legsIn,AIn⟩ := T.stem_names m wf t ra (ra :: others) La Y hn List.mem_cons_self
  have raIn := legsIn ra List.mem_cons_self
  have newK : ∀ j, sweepName base K j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base K fresh
  have h := NamesOK.of_wellFormed wf
  have inOld : ∀ x ∈ m.2.1.map Prod.fst, x ∈ (T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1)
      (sweepName base K 2) e₀ others).2.1.map Prod.fst := fun x hx =>
    (mem_names_replaceRegion _ _ _ _ _ x).mpr (Or.inl ⟨hx,List.not_mem_nil⟩)
  have inNew : ∀ x ∈ [sweepName base K 0,sweepName base K 1,sweepName base K 2], x ∈ (T.insertStrip m t ra
      (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀ others).2.1.map Prod.fst := fun x hx =>
    (mem_names_replaceRegion _ _ _ _ _ x).mpr (Or.inr (by simpa using hx))
  have nd3 : [sweepName base K 0,sweepName base K 1,sweepName base K 2].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,not_false_eq_true,List.nodup_nil,
      and_true]
    refine ⟨⟨fun h => ?_,fun h => ?_⟩,fun h => ?_⟩ <;> have := (sweepName_injective base h).2 <;> omega
  have h₁ : NamesOK (T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀
      others) := by
    refine h.replaceRegion _ _ [] _ (by simpa using nd3) (fun x hx hm => ?_) (fun p hp => ?_)
    · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact absurd hm (newK _)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact h.address_lt raIn
      · exact helen
      · exact helen
  unfold sideA
  refine (based.insertStrip t ra _ _ _ e₀ others raIn empty).clearOpt h₁ t _ _ _ _ _ e₀ ?_ ?_ ?_
  · exact inNew _ (by simp)
  · exact fun h' => newK 0 (AIn _ (List.mem_append_left _ (List.dropLast_subset _ h')))
  · intro e he
    simp only [chainCross,List.map_cons,List.map_map,List.mem_cons,List.mem_map,Function.comp_def] at he
    rcases he with rfl | ⟨l,hl,rfl⟩
    · exact inNew _ (by simp [linkOuter])
    · refine inOld _ (AIn _ (List.mem_append_right _ ?_))
      rcases linkOuter_mem l with h' | h' <;> rw [h'] <;> exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩

/-- **The preparation of the endpoint `x` keeps the based words of the old ribbons** (Section 14). -/
theorem sidesX_based (m : Macro) (wf : m.WellFormed) (t : Bool) (ra rb : ℕ) (os : List ℕ) (La Lb : List StripLink)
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
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (based : T.OldBased m) :
    T.OldBased (T.sideBX (T.sideA m t ra (os ++ [rb]) La base K e₀) t (linkEnd ra La)
      (sweepName base (K+1) 1) (((clearChain base (K+1) os.reverse 2).map (·.2.1)).reverse)
      ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb) base (K+2) e₀) := by
  have bA := T.sideA_based m wf t ra (os ++ [rb]) La (linkNodes (T.strip t) rb Lb ++ Y) base K e₀ hn fresh empty
    helen based
  obtain ⟨-,wf₅,⟨J₅,n₅⟩,-,-,-,-,ndOut₅,-,-,-⟩ :=
    T.sideAX_spec m wf t ra rb os La Lb Y base K e₀ hn ndL₁ ndL₂ cwA cwB wO fresh empty helen mates
  exact T.sideBX_based _ wf₅ t (linkEnd ra La) (sweepName base (K+1) 1) _ _ _ base (K+2) e₀ n₅ ndOut₅ bA

/-- **The preparation of the endpoint `y` keeps the based words of the old ribbons** (Section 14). -/
theorem sidesY_based (m : Macro) (wf : m.WellFormed) (t : Bool) (ra rb : ℕ) (os : List ℕ) (La Lb : List StripLink)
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
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (based : T.OldBased m) :
    T.OldBased (T.sideBY (T.sideA m t ra (rb :: os) La base K e₀) t (linkEnd ra La)
      (sweepName base (K+1) (2 * os.length + 1)) (((clearChain base (K+1) os.reverse 0).map (·.2.1)).reverse)
      ((sweepName base (K+1) (2 * os.length),sweepName base (K+1) (2 * os.length + 2),rb,false) :: Lb) base (K+2)
      e₀) := by
  have bA := T.sideA_based m wf t ra (rb :: os) La (linkNodes (T.strip t) rb Lb ++ Y) base K e₀ hn fresh empty helen
    based
  obtain ⟨-,wf₅,⟨J₅,n₅⟩,-,-,-,-,ndOut₅,-,-,-⟩ :=
    T.sideAY_spec m wf t ra rb os La Lb Y base K e₀ hn ndL₁ ndL₂ cwA cwB wO fresh empty helen mates
  exact T.sideBY_based _ wf₅ t (linkEnd ra La) _ _ _ _ base (K+2) e₀ n₅ ndOut₅ bA

/-- **The clearing of the one strip of one side keeps the based words of the old ribbons** (Section 14). -/
theorem clearSide_based (m : Macro) (wf : m.WellFormed) (t : Bool) (W : SlideSide) (os : List ℕ)
    (Y : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ([copyNode T.L (W.n :: os),stripNode (T.strip t) W.ℓ W.y₁ W.y₂ W.n] ++ Y))
    (nd : (os ++ [W.n,W.ℓ,W.y₁,W.y₂]).Nodup) (based : T.OldBased m) :
    T.OldBased (T.clearOpt m t W.n [(W.y₁,W.y₂,W.ℓ,false)] (clearChain base K os 0)
      (sweepName base K 0) (chainOut (sweepName base K 0) (clearChain base K os 0)) e₀) := by
  have lk : linkNodes (T.strip t) W.n [(W.y₁,W.y₂,W.ℓ,false)] = [stripNode (T.strip t) W.ℓ W.y₁ W.y₂ W.n] := rfl
  have hn' : m.2.2.Perm ((copyNode T.L (W.n :: os) :: linkNodes (T.strip t) W.n [(W.y₁,W.y₂,W.ℓ,false)]) ++ Y) := by
    rw [lk]; exact hn
  have nd' : (linkLegs W.n [(W.y₁,W.y₂,W.ℓ,false)]).Nodup := by
    have h₁ := (List.nodup_append.mp nd).2.1
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at h₁
    simp only [linkLegs,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,
      not_false_eq_true]
    exact h₁.1.1
  exact T.clearStem_based m wf t W.n (W.n :: os) [(W.y₁,W.y₂,W.ℓ,false)] Y List.mem_cons_self hn' nd' based _ _ _ e₀

end ReplayTable

end SymPlGH.Record.Direct
