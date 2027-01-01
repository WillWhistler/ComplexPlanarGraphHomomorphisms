module

public import SymPlGH.Even.Direct.White.WhitePetalFoldStep

/-!
# The petal with a transparent interior

Lemma 14.11 with Lemma 14.20. When the interior of the petal holds no
vacuum of the strand of the hub, it is transparent for the passage of that strand, and the loop around it is the
identity: one region replacement removes the two ends `ℓ₁`, `la` of the loop from the COPY node of the hub together with
the loop strip, and the interior `O` reads the outer ribbon `vo` of the strip in place of its loop ribbon `u`
(`transparentLoop_region`). The constant decoder of Lemma 14.20 is the unit of COPY and writes no node.

* `ReplayTable.clearRegion`, `ReplayTable.clearOut`, `ReplayTable.petalClear`.
* `ReplayTable.petalClear_spec`, `ReplayTable.petalClear_typed`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The region of the loop around a transparent interior: the COPY node of the hub with the two ends `la`, `ℓ₁` of the
loop, the loop strip from `la` to `ℓ₁` (`Y in` on `vo`, `Y out` on `u`) and the interior `O`. -/
def clearRegion (s : Bool) (ℓ₁ ℓ₂ la u vo : ℕ) (X₁ X₂ : List ℕ) (O : List MacroVertex) : List MacroVertex :=
  [copyNode T.L (ℓ₁ :: ℓ₂ :: (X₁ ++ la :: X₂))] ++ (stripNode (T.strip s) la vo u ℓ₁ :: O)

/-- The region written in its place: the interior reading `vo` in place of `u` and the COPY node without the loop. -/
def clearOut (ℓ₂ u vo : ℕ) (X₁ X₂ : List ℕ) (O : List MacroVertex) : List MacroVertex :=
  O.map (renameNode (loopRename u vo)) ++ [copyNode T.L (ℓ₂ :: (X₁ ++ X₂))]

/-- **The loop around a transparent interior leaves** (Section 14): the region replacement, the internal
ribbons `IO` of the interior written again at their addresses. -/
def petalClear (m : Macro) (s : Bool) (ℓ₁ ℓ₂ la u vo : ℕ) (X₁ X₂ IO : List ℕ) (O : List MacroVertex) : Macro :=
  m.replaceRegion (T.clearRegion s ℓ₁ ℓ₂ la u vo X₁ X₂ O) (T.clearOut ℓ₂ u vo X₁ X₂ O) ([ℓ₁,la] ++ ([u] ++ IO))
    (IO.map fun e => (e,m.address e))

/-- The port list of the cleared region, in closed form. -/
theorem portList_clearRegion (s : Bool) (ℓ₁ ℓ₂ la u vo : ℕ) (X₁ X₂ : List ℕ) (O : List MacroVertex) :
    portList (T.clearRegion s ℓ₁ ℓ₂ la u vo X₁ X₂ O) =
      (ℓ₁ :: ℓ₂ :: (X₁ ++ la :: X₂)) ++ [la,vo,ℓ₁,u] ++ portList O := by
  simp only [clearRegion,portList_append,portList_cons,ports_copyNode,stripNode,List.map_cons,List.map_nil]
  simp [portList,List.append_assoc]

/-- The port list of the cleared output, in closed form. -/
theorem portList_clearOut (ℓ₂ u vo : ℕ) (X₁ X₂ : List ℕ) (O : List MacroVertex) :
    portList (T.clearOut ℓ₂ u vo X₁ X₂ O) = (portList O).map (loopRename u vo) ++ (ℓ₂ :: (X₁ ++ X₂)) := by
  simp only [clearOut,portList_append,portList_map_renameNode,portList_cons,ports_copyNode]
  simp [portList]

/-- **The loop around a transparent interior leaves, on the drawing** (Section 14): value, well-formedness,
nodes, ribbons and words. The interior `O` has internal ribbons `IO` and the one outer port `u` on the loop strip, and
it is natural as a state for the passage of the strand of the hub. -/
theorem petalClear_spec (m : Macro) (wf : m.WellFormed) (s : Bool) (ℓ₁ ℓ₂ la u vo : ℕ) (X₁ X₂ IO : List ℕ)
    (O Z : List MacroVertex) (Y : Word)
    (hn : m.2.2.Perm (T.clearRegion s ℓ₁ ℓ₂ la u vo X₁ X₂ O ++ Z))
    (distinct : [ℓ₁,la,u,vo,ℓ₂].Nodup)
    (apart : ∀ e ∈ X₁ ++ X₂, e ∉ [ℓ₁,la,u] ∧ e ∉ IO)
    (ioApart : ∀ e ∈ IO, e ∉ [ℓ₁,la,u,vo,ℓ₂]) (ioNd : IO.Nodup)
    (oPorts : (portList O).Perm (IO ++ (IO ++ [u])))
    (w₁ : macroWord m ℓ₁ = [(T.L.strand s,false)]) (wla : macroWord m la = [(T.L.strand s,false)])
    (w₂ : macroWord m ℓ₂ = [(T.L.strand s,false)])
    (wu : macroWord m u = Y) (wvo : macroWord m vo = Y) (oldY : ∀ x ∈ Y, x.1 ∈ T.oldLetters)
    (natural : ∀ c : ℕ → List ℕ, IsNaturalState T.old.dim T.q (T.pass s) Y
      (fun y => regionValue T.alphabet m.1 (macroWord m) IO O (Function.update c u y))) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.petalClear m s ℓ₁ ℓ₂ la u vo X₁ X₂ IO O) ∧
      (T.petalClear m s ℓ₁ ℓ₂ la u vo X₁ X₂ IO O).WellFormed ∧
      (T.petalClear m s ℓ₁ ℓ₂ la u vo X₁ X₂ IO O).2.2.Perm (Z ++ T.clearOut ℓ₂ u vo X₁ X₂ O) ∧
      (T.petalClear m s ℓ₁ ℓ₂ la u vo X₁ X₂ IO O).1 = m.1 ∧
      (∀ e, e ∈ (T.petalClear m s ℓ₁ ℓ₂ la u vo X₁ X₂ IO O).2.1.map Prod.fst ↔
        e ∈ m.2.1.map Prod.fst ∧ e ∉ [ℓ₁,la,u]) ∧
      (∀ e, e ∉ [ℓ₁,la,u] → macroWord (T.petalClear m s ℓ₁ ℓ₂ la u vo X₁ X₂ IO O) e = macroWord m e) := by
  set R := T.clearRegion s ℓ₁ ℓ₂ la u vo X₁ X₂ O with hR
  set R' := T.clearOut ℓ₂ u vo X₁ X₂ O with hR'
  set I := [ℓ₁,la] ++ ([u] ++ IO) with hI
  set fresh := IO.map (fun e => (e,m.address e)) with hfresh
  set m' := T.petalClear m s ℓ₁ ℓ₂ la u vo X₁ X₂ IO O with hm'
  have sub : R.Subperm m.2.2 := (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have regionPorts : ∀ x ∈ portList R, x ∈ m.2.1.map Prod.fst := fun x hx => m.portList_mem wf sub hx
  have cntO := List.perm_iff_count.mp oPorts
  have ioNe : ∀ e ∈ IO, ∀ x ∈ [ℓ₁,la,u,vo,ℓ₂], e ≠ x := fun e he x hx h' => ioApart e he (h' ▸ hx)
  have freshMap : fresh.map Prod.fst = IO := by simp [hfresh,Function.comp_def]
  have inPorts : ∀ x ∈ I, x ∈ portList R := by
    intro x hx
    rw [hR,portList_clearRegion]
    simp only [hI,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (h' | h') | h' | h'
    · simp [h']
    · simp [h']
    · simp [h']
    · exact List.mem_append_right _ (oPorts.symm.subset (List.mem_append_left _ h'))
  have ℓ₁la : ℓ₁ ≠ la := fun e => by simp [e] at distinct
  have ℓ₁u : ℓ₁ ≠ u := fun e => by simp [e] at distinct
  have lau : la ≠ u := fun e => by simp [e] at distinct
  have uvo : u ≠ vo := fun e => by simp [e] at distinct
  have ℓ₂u : ℓ₂ ≠ u := fun e => by simp [e] at distinct
  -- the counts of the ports
  have portsR : (portList R).Perm (I ++ (I ++ ((ℓ₂ :: (X₁ ++ X₂)) ++ [vo]))) := by
    rw [hR,portList_clearRegion,List.perm_iff_count]; intro x
    have := cntO x
    simp only [hI,List.count_append,List.count_cons,List.count_nil] at this ⊢
    omega
  have σO : ((portList O).map (loopRename u vo)).Perm (IO ++ (IO ++ [vo])) := by
    refine (oPorts.map _).trans (List.Perm.of_eq ?_)
    have fix : ∀ e ∈ IO, loopRename u vo e = e := fun e he => by
      simp [loopRename,ioNe e he u (by simp)]
    simp only [List.map_append,List.map_cons,List.map_nil,List.map_congr_left fix,List.map_id']
    simp [loopRename]
  have portsR' : (portList R').Perm (fresh.map Prod.fst ++ (fresh.map Prod.fst ++ ((ℓ₂ :: (X₁ ++ X₂)) ++ [vo]))) := by
    rw [hR',portList_clearOut,freshMap,List.perm_iff_count]; intro x
    have := List.perm_iff_count.mp σO x
    simp only [List.count_append,List.count_cons,List.count_nil] at this ⊢
    omega
  have ndI : I.Nodup := by
    have ndFirst : [ℓ₁,la,u].Nodup := distinct.sublist (List.sublist_append_left [ℓ₁,la,u] [vo,ℓ₂])
    have e : I = [ℓ₁,la,u] ++ IO := by simp [hI]
    rw [e]
    refine List.nodup_append.mpr ⟨ndFirst,ioNd,fun x hx y hy he => ?_⟩
    subst he
    exact ioNe x hy x (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢; rcases hx with h' | h' | h' <;>
      simp [h']) rfl
  have ndFresh : (fresh.map Prod.fst).Nodup := by rw [freshMap]; exact ioNd
  have bdMem : ∀ x ∈ (ℓ₂ :: (X₁ ++ X₂)) ++ [vo], x ∈ X₁ ++ X₂ ∨ x = ℓ₂ ∨ x = vo := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (h' | h') | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inl (List.mem_append.mpr h')
    · exact Or.inr (Or.inr h')
  have IBd : ∀ x ∈ I, x ∉ (ℓ₂ :: (X₁ ++ X₂)) ++ [vo] := by
    intro x hx hb
    simp only [hI,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases bdMem x hb with h₁ | h₁ | h₁
    · rcases hx with (h' | h') | h' | h'
      · exact (apart x h₁).1 (by simp [h'])
      · exact (apart x h₁).1 (by simp [h'])
      · exact (apart x h₁).1 (by simp [h'])
      · exact (apart x h₁).2 h'
    all_goals
      rcases hx with (h' | h') | h' | h'
      all_goals first
        | exact ioNe x h' _ (by simp) h₁
        | (rw [h'] at h₁; simp [h₁] at distinct)
  have FBd : ∀ x ∈ fresh.map Prod.fst, x ∉ (ℓ₂ :: (X₁ ++ X₂)) ++ [vo] := by
    rw [freshMap]
    intro x hx hb
    rcases bdMem x hb with h₁ | h₁ | h₁
    · exact (apart x h₁).2 hx
    · exact ioNe x hx ℓ₂ (by simp) h₁
    · exact ioNe x hx vo (by simp) h₁
  have freshOut' : ∀ e ∈ fresh.map Prod.fst, e ∈ m.2.1.map Prod.fst → e ∈ I := by
    rw [freshMap]
    intro e he _
    simp [hI,he]
  have addresses : ∀ q ∈ fresh, q.2 < m.1.length := by
    intro q hq
    simp only [hfresh,List.mem_map] at hq
    obtain ⟨e,he,rfl⟩ := hq
    exact m.address_lt wf e (regionPorts e (inPorts e (by simp [hI,he])))
  have recipes' : ∀ v ∈ R', ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length := by
    intro v hv recipe hr
    simp only [hR',clearOut,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with ⟨v₀,hv₀,rfl⟩ | rfl
    · exact wf.recipes v₀ (sub.subset (by rw [hR]; simp [clearRegion,hv₀])) recipe hr
    · simp [copyNode] at hr
  have wf' : m'.WellFormed :=
    Macro.wellFormed_replaceRegion_ports m wf R R' I fresh sub _ portsR portsR' ndI ndFresh IBd FBd freshOut' addresses
      recipes'
  have count2 : ∀ x ∈ I, (portList R).count x = 2 := by
    intro x hx
    rw [List.perm_iff_count.mp portsR x,List.count_append (l₁ := I),List.count_append (l₁ := I),
      List.count_eq_one_of_mem ndI hx,List.count_eq_zero_of_not_mem (IBd x hx)]
  have ioN : ∀ e ∈ IO, e ∈ m.2.1.map Prod.fst := fun e he => regionPorts e (inPorts e (by simp [hI,he]))
  have m'fresh : ∀ e ∈ IO, macroWord (m.replaceRegion R R' I fresh) e = macroWord m e := fun e he =>
    macroWord_replaceRegion_fresh m R R' I fresh ndFresh e (m.address e) (by simp [hfresh,he])
      (fun _ => by simp [hI,he])
  have words' : ∀ e, e ∉ [ℓ₁,la,u] → macroWord m' e = macroWord m e := by
    intro e he
    show macroWord (m.replaceRegion R R' I fresh) e = _
    by_cases eIO : e ∈ IO
    · exact m'fresh e eIO
    · have eI : e ∉ I := by
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at he
        simp only [hI,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or]
        exact ⟨⟨he.1,he.2.1⟩,he.2.2,eIO⟩
      exact macroWord_replaceRegion m R R' I fresh e eI (by rw [freshMap]; exact eIO)
  have names' : ∀ e, e ∈ m'.2.1.map Prod.fst ↔ e ∈ m.2.1.map Prod.fst ∧ e ∉ [ℓ₁,la,u] := by
    intro e
    show e ∈ (m.replaceRegion R R' I fresh).2.1.map Prod.fst ↔ _
    rw [mem_names_replaceRegion,freshMap]
    simp only [hI,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or]
    constructor
    · rintro (⟨hN,⟨e1,e2⟩,e3,-⟩ | eIO)
      · exact ⟨hN,e1,e2,e3⟩
      · exact ⟨ioN e eIO,fun h' => ioApart e eIO (by simp [h']),fun h' => ioApart e eIO (by simp [h']),
          fun h' => ioApart e eIO (by simp [h'])⟩
    · rintro ⟨hN,e1,e2,e3⟩
      by_cases eIO : e ∈ IO
      · exact Or.inr eIO
      · exact Or.inl ⟨hN,⟨e1,e2⟩,e3,eIO⟩
  refine ⟨?_,wf',Macro.replaceRegion_nodes m R R' I fresh Z hn,rfl,names',words'⟩
  rw [← one_mul (macroDenote T.alphabet m')]
  refine macroDenote_replaceRegion T.alphabet m R R' I fresh _ sub wf.names
    (fun x hx => regionPorts x (inPorts x hx)) ndI freshOut' ndFresh
    (fun v hv p hp => ⟨wf.ports v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) p hp,
      fun hI' => eraseAll_away m wf R sub p.1 (count2 p.1 hI') v hv (List.mem_map_of_mem hp)⟩)
    (fun v hv recipe hr => wf.recipes v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) recipe hr)
    ?_
  intro c valid
  rw [one_mul,freshMap]
  have right : regionValue T.alphabet m.1 (macroWord (m.replaceRegion R R' I fresh)) IO R' c =
      regionValue T.alphabet m.1 (macroWord m) IO R' c := by
    refine regionValue_congr_word T.alphabet m.1 _ _ IO R' (fun e he => words' e ?_) c
    intro hk
    have ek : e ∈ I := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with h' | h' | h' <;> simp [hI,h']
    have eIO : e ∉ IO := fun h' => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with h'' | h'' | h'' <;> exact ioNe e h' _ (by simp) h''
    rcases he with he | he
    · exact eIO he
    · have := List.perm_iff_count.mp portsR' e
      have pos : 0 < (portList R').count e := List.count_pos_iff.mpr he
      rw [freshMap,List.count_append,List.count_append,List.count_eq_zero_of_not_mem eIO,
        List.count_eq_zero_of_not_mem (IBd e ek)] at this
      omega
  rw [right]
  have vW : ∀ e ∈ portList R, e ∉ I → Valid T.alphabet.dim (macroWord m e) (c e) := fun e he hI' =>
    valid e (List.mem_filter.mpr ⟨regionPorts e he,by simpa using hI'⟩)
  have ℓ₂R : ℓ₂ ∈ portList R := by rw [hR,portList_clearRegion]; simp
  have voR : vo ∈ portList R := by rw [hR,portList_clearRegion]; simp
  have ℓ₂I : ℓ₂ ∉ I := fun h' => IBd ℓ₂ h' (by simp)
  have voI : vo ∉ I := fun h' => IBd vo h' (by simp)
  exact T.transparentLoop_region s m.1 (macroWord m) ℓ₁ ℓ₂ la u vo X₁ X₂ IO O Y distinct apart ioApart
    (fun e he => by
      have := oPorts.subset he
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at this
      rcases this with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inl h'
      · exact Or.inr h')
    w₁ wla w₂ wu wvo oldY natural c (vW ℓ₂ ℓ₂R ℓ₂I) (vW vo voR voI)

/-- **The loop around a transparent interior leaves, keeping the typing of the route** (Lemma 14.34): the rest
of the drawing and the interior are carried (the interior reads the word `Y` of its loop ribbon on `vo`), and the COPY
node is a physical coupon of list `1`. -/
theorem petalClear_typed (R : RouteTyping) (one : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (ℓ₁ ℓ₂ la u vo : ℕ) (X₁ X₂ IO : List ℕ) (O Z : List MacroVertex) (Y : Word)
    (hn : m.2.2.Perm (T.clearRegion s ℓ₁ ℓ₂ la u vo X₁ X₂ O ++ Z))
    (distinct : [ℓ₁,la,u,vo,ℓ₂].Nodup)
    (apart : ∀ e ∈ X₁ ++ X₂, e ∉ [ℓ₁,la,u] ∧ e ∉ IO)
    (ioApart : ∀ e ∈ IO, e ∉ [ℓ₁,la,u,vo,ℓ₂]) (ioNd : IO.Nodup)
    (oPorts : (portList O).Perm (IO ++ (IO ++ [u])))
    (w₁ : macroWord m ℓ₁ = [(T.L.strand s,false)]) (wla : macroWord m la = [(T.L.strand s,false)])
    (w₂ : macroWord m ℓ₂ = [(T.L.strand s,false)])
    (wu : macroWord m u = Y) (wvo : macroWord m vo = Y) (oldY : ∀ x ∈ Y, x.1 ∈ T.oldLetters)
    (natural : ∀ c : ℕ → List ℕ, IsNaturalState T.old.dim T.q (T.pass s) Y
      (fun y => regionValue T.alphabet m.1 (macroWord m) IO O (Function.update c u y))) :
    TypedStep T R m (T.petalClear m s ℓ₁ ℓ₂ la u vo X₁ X₂ IO O) := by
  obtain ⟨-,wf',nodes,ws,names,words⟩ := T.petalClear_spec m wf s ℓ₁ ℓ₂ la u vo X₁ X₂ IO O Z Y hn distinct apart
    ioApart ioNd oPorts w₁ wla w₂ wu wvo oldY natural
  set pc := T.petalClear m s ℓ₁ ℓ₂ la u vo X₁ X₂ IO O with hpc
  refine ⟨⟨[],by rw [ws]; simp⟩,fun v' hv' => ?_⟩
  rcases List.mem_append.mp (nodes.subset hv') with hZ | hNew
  · have hm : v' ∈ m.2.2 := hn.symm.subset (List.mem_append_right _ hZ)
    refine Or.inl ⟨v',hm,rfl,portWords_congr v' fun p hp => words p.1 ?_⟩
    exact ((names p.1).mp (wf'.ports v' hv' p hp)).2
  · simp only [clearOut,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hNew
    rcases hNew with ⟨v,hv,rfl⟩ | rfl
    · refine Or.inl ⟨v,hn.symm.subset (List.mem_append_left _ (by simp [clearRegion,hv])),rfl,?_⟩
      simp only [portWords,renameNode,List.flatMap_map]
      refine List.flatMap_congr fun p hp => ?_
      have key : macroWord pc (loopRename u vo p.1) = macroWord m p.1 := by
        have pO : p.1 ∈ portList O := List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hp⟩
        have := oPorts.subset pO
        simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at this
        have io : ∀ e ∈ IO, macroWord pc (loopRename u vo e) = macroWord m e := by
          intro e he
          have e1 : e ≠ u := fun h' => ioApart e he (by simp [h'])
          simp only [loopRename,e1,↓reduceIte]
          refine words e fun hk => ioApart e he ?_
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hk ⊢
          rcases hk with h' | h' | h' <;> simp [h']
        rcases this with h' | h' | h'
        · exact io _ h'
        · exact io _ h'
        · rw [h']
          simp only [loopRename,↓reduceIte]
          rw [words vo (fun hk => by
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
            rcases hk with h'' | h'' | h'' <;> (rw [h''] at distinct; simp at distinct)),wvo,wu]
      simp only [Function.comp_apply,portWord,key]
    · exact Or.inr (one.copy _ _)

end ReplayTable

end SymPlGH.Record.Direct
