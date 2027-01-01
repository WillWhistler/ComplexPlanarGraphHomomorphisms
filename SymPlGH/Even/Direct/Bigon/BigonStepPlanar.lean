module

public import SymPlGH.Even.Direct.RegionPlanar
public import SymPlGH.Even.Direct.PassRegion
public import SymPlGH.Even.Direct.StemChain
public import SymPlGH.Even.Direct.StemSteps
public import SymPlGH.Even.Direct.Bigon.BigonHostCopy
public import SymPlGH.Even.Direct.Bigon.BigonSetup
public import SymPlGH.Even.Direct.StemInsertPlanar
public import SymPlGH.Even.Direct.Bigon.BigonDelete
public import SymPlGH.Even.Direct.SlideJunction

/-!
# Steps of the black bigon move that keep the drawing plane

See Section 14. On the port label rows each
of these steps replaces a region by rows that reduce to the same row, or to its split:
* the two-leg COPY node before a corner subdivides the host ribbon it reads (`insertHostCopy_isPlanar`);
* the deletion of a black face with two bare corners contracts the corner legs and the host ribbon `h₁`, and the
  host ribbon `h₂` is then a loop that splits the row into the legs of the two COPY nodes (`deleteFace_isPlanar`);
* a COPY node read from another of its legs rotates its row (`permCopy_isPlanar`);
* merging away a two-leg COPY node contracts it along one leg into the node at the other end of that leg
  (`removeHostCopy_isPlanar`);
* the grouping junction after a visit subdivides the outgoing wire of the strip (`Macro.junctionAfter_isPlanar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The two-leg COPY node before a corner keeps the drawing plane** (Section 14). -/
theorem insertHostCopy_isPlanar (m : Macro) (wf : m.WellFormed) (label r bin bout u : ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm (cornerNode label r bin bout :: X)) (new : u ∉ m.2.1.map Prod.fst)
    (planar : m.toMap.IsPlanar) : (T.insertHostCopy m label r bin bout u).toMap.IsPlanar := by
  have hn₁ : m.2.2.Perm ([cornerNode label r bin bout] ++ X) := hn
  refine Macro.isPlanar_of_regionSteps m _ wf [cornerNode label r bin bout]
    [cornerNode label r u bout,copyNode T.L [bin,u]] X hn₁
    ((Macro.replaceRegion_nodes m _ _ _ _ X hn₁).trans List.perm_append_comm) ?_ planar
  intro labR labX hR hX nd mate
  have portName := labels_portName m wf _ X hn₁ labR labX hR hX
  obtain ⟨row,rest,rfl,hrow,hrest⟩ := List.map_eq_cons_iff.mp hR
  obtain rfl : rest = [] := List.map_eq_nil_iff.mp hrest
  obtain ⟨c₀,c₁,c₂,rfl,h₀,h₁,h₂⟩ := three_of_map_fst (by simpa [cornerNode] using hrow)
  -- the fresh ribbon names no label
  have uOut : ∀ y ∈ ([[c₀,c₁,c₂]] ++ labX).flatten, y.1 ≠ u := fun y hy e =>
    new (by rw [← e]; exact portName y hy)
  refine ⟨[[c₀,(u,false),c₂],[c₁,(u,true)]],[c₂,c₀,c₁],?_,?_,?_,?_,?_⟩
  · simp [cornerNode,copyNode,h₀,h₁,h₂]
  · -- no label twice
    have nd' : ([(u,false),(u,true)] ++ ([[c₀,c₁,c₂]] ++ labX).flatten).Nodup := by
      refine List.nodup_append.mpr ⟨by simp,nd,fun a ha b hb e => ?_⟩
      subst e
      simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl <;> exact uOut _ hb rfl
    refine (SymPlGH.Record.Direct.nodup_of_count_le_of_nodup (nd := nd')) fun z => ?_
    simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.count_append,List.count_cons,
      List.count_nil,List.append_nil]
    omega
  · -- every label has its mate
    intro n f h
    have toNew : ∀ y ∈ ([[c₀,c₁,c₂]] ++ labX).flatten,
        y ∈ ([[c₀,(u,false),c₂],[c₁,(u,true)]] ++ labX).flatten := by
      intro y hy
      simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_append,
        List.mem_cons,List.not_mem_nil,or_false] at hy ⊢
      tauto
    by_cases hu : n = u
    · subst hu
      cases f <;> simp
    · have h' : (n,f) ∈ ([[c₀,c₁,c₂]] ++ labX).flatten := by
        simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_append,
          List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,hu,false_and] at h ⊢
        tauto
      exact toNew _ (mate n f h')
  · exact .rotate _ _ _ _ ⟨2,rfl⟩ (.refl _)
  · refine .rotate _ [(u,false),c₂,c₀] _ _ ⟨1,rfl⟩ ?_
    refine .perm _ [[c₁,(u,true)],[(u,false),c₂,c₀]] _ (List.Perm.swap _ _ _) ?_
    refine .rotate _ [(u,true),c₁] _ _ ⟨1,rfl⟩ ?_
    refine .perm _ [[(u,false),c₂,c₀],[(u,true),c₁]] _ (List.Perm.swap _ _ _) ?_
    exact .contract (u,false) [c₂,c₀] [c₁] [] _ (.refl _)

/-- **The deletion of a black face with two bare corners keeps the drawing plane** (Lemmas 14.9 and 14.23): on the port
label rows, the two corner legs contract into the two COPY nodes, the host ribbon `h₁` joins the two rows, and the host
ribbon `h₂` is then a loop that splits the row into the legs of the two COPY nodes. -/
theorem deleteFace_isPlanar (m : Macro) (wf : m.WellFormed) (s : Bool) (ℓA ℓQ h₁ h₂ : ℕ) (ox oy : List ℕ)
    (X : List MacroVertex) (hn : m.2.2.Perm (T.deleteFaceNodes s ℓA ℓQ h₁ h₂ ox oy ++ X))
    (oxne : ox ≠ []) (oyne : oy ≠ []) (planar : m.toMap.IsPlanar) :
    (T.deleteFace m s ℓA ℓQ h₁ h₂ ox oy).toMap.IsPlanar := by
  refine Macro.isPlanar_of_regionSplit m _ wf _ [copyNode T.L ox,copyNode T.L oy] X hn
    ((Macro.replaceRegion_nodes m _ _ _ _ X hn).trans List.perm_append_comm) ?_ planar
  intro labR labX hR hX nd mate
  simp only [deleteFaceNodes,copyNode,cornerNode,List.map_cons,List.map_nil,List.map_map,Function.comp_def] at hR
  obtain ⟨Xr,l₁,rfl,eX,h₁'⟩ := List.map_eq_cons_iff.mp hR
  obtain ⟨Ka,l₂,rfl,eA,h₂'⟩ := List.map_eq_cons_iff.mp h₁'
  obtain ⟨Kq,l₃,rfl,eQ,h₃'⟩ := List.map_eq_cons_iff.mp h₂'
  obtain ⟨Yr,l₄,rfl,eY,h₄'⟩ := List.map_eq_cons_iff.mp h₃'
  obtain rfl : l₄ = [] := List.map_eq_nil_iff.mp h₄'
  obtain ⟨a₀,a₁,a₂,rfl,ea₀,ea₁,ea₂⟩ := three_of_map_fst eA
  obtain ⟨q₀,q₁,q₂,rfl,eq₀,eq₁,eq₂⟩ := three_of_map_fst eQ
  obtain ⟨cx,xs,rfl,ecx,exs⟩ : ∃ cx xs, Xr = cx :: xs ∧ cx.1 = ℓA ∧ xs.map Prod.fst = ox := by
    match Xr, eX with
    | cx :: xs, h =>
        simp only [List.map_cons,List.cons.injEq] at h
        exact ⟨cx,xs,rfl,h.1,by simpa using h.2⟩
  obtain ⟨cy,ys,rfl,ecy,eys⟩ : ∃ cy ys, Yr = cy :: ys ∧ cy.1 = ℓQ ∧ ys.map Prod.fst = oy := by
    match Yr, eY with
    | cy :: ys, h =>
        simp only [List.map_cons,List.cons.injEq] at h
        exact ⟨cy,ys,rfl,h.1,by simpa using h.2⟩
  -- the labels of the region are distinct, so the two ends of each inner ribbon are mates
  have ndR : ((cx :: xs) ++ ([a₀,a₁,a₂] ++ ([q₀,q₁,q₂] ++ (cy :: ys)))).Nodup := by
    have h := nd
    rw [List.flatten_append] at h
    simpa using (List.nodup_append.mp h).1
  have dA := List.disjoint_of_nodup_append ndR
  have ndBCD := (List.nodup_append.mp ndR).2.1
  have dB := List.disjoint_of_nodup_append ndBCD
  have dC := List.disjoint_of_nodup_append (List.nodup_append.mp ndBCD).2.1
  have fa₀ : a₀ = flipEnd' cx := eq_flipEnd'_of_name (by rw [ea₀,ecx]) fun e =>
    dA List.mem_cons_self (by rw [← e]; simp)
  have fq₀ : q₀ = flipEnd' cy := eq_flipEnd'_of_name (by rw [eq₀,ecy]) fun e =>
    dC (List.mem_cons_self) (by rw [e]; exact List.mem_cons_self)
  have fq₁ : q₁ = flipEnd' a₂ := eq_flipEnd'_of_name (by rw [eq₁,ea₂]) fun e =>
    dB (show a₂ ∈ [a₀,a₁,a₂] by simp) (show a₂ ∈ [q₀,q₁,q₂] ++ cy :: ys by rw [← e]; simp)
  have fq₂ : q₂ = flipEnd' a₁ := eq_flipEnd'_of_name (by rw [eq₂,ea₁]) fun e =>
    dB (show a₁ ∈ [a₀,a₁,a₂] by simp) (show a₁ ∈ [q₀,q₁,q₂] ++ cy :: ys by rw [← e]; simp)
  subst fa₀ fq₀ fq₁ fq₂
  -- the labels of the region against the labels kept
  have pOld : ([cx :: xs,[flipEnd' cx,a₁,a₂],[flipEnd' cy,flipEnd' a₂,flipEnd' a₁],cy :: ys] ++ labX).flatten.Perm
      ([cx,flipEnd' cx,a₁,a₂,cy,flipEnd' cy,flipEnd' a₂,flipEnd' a₁] ++ ([xs,ys] ++ labX).flatten) := by
    rw [List.perm_iff_count]; intro z
    simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.count_append,List.count_cons,
      List.count_nil,List.append_nil,List.cons_append,List.nil_append]
    omega
  have ndSplit := pOld.nodup_iff.mp nd
  have closed : ∀ r ∈ [cx,flipEnd' cx,a₁,a₂,cy,flipEnd' cy,flipEnd' a₂,flipEnd' a₁],
      flipEnd' r ∈ [cx,flipEnd' cx,a₁,a₂,cy,flipEnd' cy,flipEnd' a₂,flipEnd' a₁] := by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [flipEnd'_flipEnd']
  refine ⟨[xs,ys],ys,xs,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [copyNode,exs,eys,List.map_map,Function.comp_def]
  · exact (List.nodup_append.mp ndSplit).2.1
  · -- every kept label has its mate among the kept labels
    intro n f h
    have notRem : (n,f) ∉ [cx,flipEnd' cx,a₁,a₂,cy,flipEnd' cy,flipEnd' a₂,flipEnd' a₁] := fun hr =>
      List.disjoint_of_nodup_append ndSplit hr h
    rcases List.mem_append.mp (pOld.subset (mate n f (pOld.symm.subset (List.mem_append_right _ h)))) with hr | hk
    · exact absurd (by simpa [flipEnd'] using closed _ hr) notRem
    · exact hk
  · intro h; exact oyne (by rw [← eys,h]; rfl)
  · intro h; exact oxne (by rw [← exs,h]; rfl)
  · -- the corner legs contract, then `h₁`; `h₂` is left as a loop
    refine .contract cx xs [a₁,a₂] _ _ ?_
    refine .perm _ [cy :: ys,[flipEnd' cy,flipEnd' a₂,flipEnd' a₁],xs ++ [a₁,a₂]] _
      (by rw [List.perm_iff_count]; intro z; simp only [List.count_cons,List.count_nil]; omega) ?_
    refine .contract cy ys [flipEnd' a₂,flipEnd' a₁] _ _ ?_
    refine .perm _ [xs ++ [a₁,a₂],ys ++ [flipEnd' a₂,flipEnd' a₁]] _ (List.Perm.swap _ _ _) ?_
    refine .rotate _ (a₂ :: (xs ++ [a₁])) _ _ ?_ ?_
    · have e : xs ++ [a₁,a₂] = (xs ++ [a₁]) ++ [a₂] := by simp
      rw [e]
      exact List.isRotated_append
    refine .perm _ [ys ++ [flipEnd' a₂,flipEnd' a₁],a₂ :: (xs ++ [a₁])] _ (List.Perm.swap _ _ _) ?_
    refine .rotate _ ([flipEnd' a₂,flipEnd' a₁] ++ ys) _ _ List.isRotated_append ?_
    refine .perm _ [a₂ :: (xs ++ [a₁]),flipEnd' a₂ :: (flipEnd' a₁ :: ys)] _ (List.Perm.swap _ _ _) ?_
    refine .contract a₂ (xs ++ [a₁]) (flipEnd' a₁ :: ys) [] _ ?_
    refine .rotate _ (a₁ :: flipEnd' a₁ :: (ys ++ xs)) _ _ ?_ (.loop a₁ (ys ++ xs) [] _ (.refl _))
    have e : (xs ++ [a₁]) ++ (flipEnd' a₁ :: ys) = xs ++ (a₁ :: flipEnd' a₁ :: ys) := by simp
    rw [e]
    simpa using (List.isRotated_append (l := xs) (l' := a₁ :: flipEnd' a₁ :: ys))
  · exact .perm _ [ys,xs] _ (List.Perm.swap _ _ _) (.refl _)

/-- **A COPY node read from another of its legs keeps the drawing plane** (Section 14): its legs are rotated. -/
theorem permCopy_isPlanar (m : Macro) (wf : m.WellFormed) (l l' : List ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm (copyNode T.L l :: X)) (rot : l.IsRotated l') (planar : m.toMap.IsPlanar) :
    (T.permCopy m l l').toMap.IsPlanar :=
  Macro.isPlanar_rotateNode m wf _ _ X hn (rot.map _) planar

/-- **Merging away a two-leg COPY node keeps the drawing plane** (Section 14): on the port label rows the node
contracts along its leg `u` into the node at the other end of `u`, which then reads `a` at that place. -/
theorem removeHostCopy_isPlanar (m : Macro) (wf : m.WellFormed) (a u : ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm (copyNode T.L [a,u] :: X)) (au : a ≠ u) (planar : m.toMap.IsPlanar) :
    (m.mergeRegion [copyNode T.L [a,u]] [] [(a,u)]).toMap.IsPlanar := by
  -- the drawing with the COPY node first
  set m₀ : Macro := (m.1,(m.2.1,copyNode T.L [a,u] :: X)) with hm₀
  obtain ⟨lab,-,pl₀,planar₀⟩ := Macro.isPlanar_of_perm (m.portLabels_canon wf) (show m₀.2.2.Perm m.2.2 from hn.symm)
    planar
  have rows₀ := (m₀.isPlanar_iff_rowsPlanar pl₀).mp planar₀
  have names := pl₀.names
  simp only [hm₀,List.map_cons] at names
  obtain ⟨c,Xlab,rfl,hc,hX⟩ := List.map_eq_cons_iff.mp names
  obtain ⟨ca,cu,rfl,hca,hcu⟩ : ∃ ca cu : ℕ × Bool, c = [ca,cu] ∧ ca.1 = a ∧ cu.1 = u := by
    match c, hc with
    | [ca,cu], h =>
        simp only [copyNode,List.map_cons,List.map_nil,List.cons.injEq,and_true] at h
        exact ⟨ca,cu,rfl,h.1,h.2⟩
  have nd := pl₀.nodup
  rw [List.flatten_cons] at nd
  have ndX : Xlab.flatten.Nodup := (List.nodup_append.mp nd).2.1
  have outX : ∀ z ∈ Xlab.flatten, z ≠ ca ∧ z ≠ cu := fun z hz =>
    ⟨fun e => (List.nodup_append.mp nd).2.2 ca (by simp) z hz e.symm,
      fun e => (List.nodup_append.mp nd).2.2 cu (by simp) z hz e.symm⟩
  -- the other end of `u` lies in the rest, and is its only label named `u`
  have mu : flipEnd' cu ∈ Xlab.flatten := by
    have h := pl₀.mate cu.1 cu.2 (by simp)
    simp only [List.flatten_cons,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (h | h) | h
    · exact absurd (by rw [← hca,← hcu,← h]) au
    · exact absurd (congrArg Prod.snd h) (by cases cu.2 <;> simp)
    · exact h
  have only : ∀ z ∈ Xlab.flatten, z.1 = (flipEnd' cu).1 → z = flipEnd' cu := fun z hz e => by
    have ne : z ≠ cu := (outX z hz).2
    exact eq_flipEnd'_of_name e ne
  obtain ⟨before,left,right,after,hsplit⟩ := exists_split_of_mem mu
  -- the labels of the merged drawing: `ca` in the place of the other end of `u`
  set lab' := Xlab.map (List.map (substLabel (flipEnd' cu) ca)) with hlab'
  have lab'eq : lab' = before ++ (left ++ ca :: right) :: after := by
    rw [hlab',hsplit]
    exact map_substLabel _ _ _ _ _ _ (by rw [← hsplit]; exact ndX)
  -- the labels kept
  set Kl := before.flatten ++ left ++ right ++ after.flatten with hKl
  have pX : Xlab.flatten.Perm (flipEnd' cu :: Kl) := by
    rw [hsplit,List.perm_iff_count]; intro z
    simp only [hKl,List.flatten_append,List.flatten_cons,List.count_append,List.count_cons,List.append_assoc]
    omega
  have p' : lab'.flatten.Perm (ca :: Kl) := by
    rw [lab'eq,List.perm_iff_count]; intro z
    simp only [hKl,List.flatten_append,List.flatten_cons,List.count_append,List.count_cons,List.append_assoc]
    omega
  have ndK : (flipEnd' cu :: Kl).Nodup := pX.nodup_iff.mp ndX
  have caK : ca ∉ Kl := fun h => (outX ca (pX.symm.subset (List.mem_cons_of_mem _ h))).1 rfl
  have cuK : cu ∉ Kl := fun h => (outX cu (pX.symm.subset (List.mem_cons_of_mem _ h))).2 rfl
  have fK : flipEnd' cu ∉ Kl := (List.nodup_cons.mp ndK).1
  have old : ∀ z ∈ ([ca,cu] :: Xlab).flatten, z = ca ∨ z = cu ∨ z = flipEnd' cu ∨ z ∈ Kl := by
    intro z hz
    rw [List.flatten_cons] at hz
    rcases List.mem_append.mp hz with h | h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      tauto
    · rcases List.mem_cons.mp (pX.subset h) with h | h <;> tauto
  have toNew : ∀ z, z = ca ∨ z ∈ Kl → z ∈ lab'.flatten := fun z hz => p'.symm.subset (by
    rcases hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ hz)
  have nameU : ∀ {n : ℕ} {f : Bool}, (n,f) = cu ∨ (n,f) = flipEnd' cu → n = u := fun h => by
    rcases h with h | h
    · rw [← hcu,← h]
    · rw [← hcu,show cu.1 = (flipEnd' cu).1 from rfl,← h]
  have ρu : mergeRename [(a,u)] u = a := by simp [mergeRename,List.find?]
  have ρne : ∀ e, e ≠ u → mergeRename [(a,u)] e = e := fun e h => by
    have h' : (u = e) = False := propext ⟨fun x => h x.symm,False.elim⟩
    simp [mergeRename,List.find?,h']
  set mX : Macro := ((m.mergeRegion [copyNode T.L [a,u]] [] [(a,u)]).1,
    ((m.mergeRegion [copyNode T.L [a,u]] [] [(a,u)]).2.1,X.map (renameNode (mergeRename [(a,u)])))) with hmX
  have plX : mX.PortLabels lab' := by
    refine ⟨?_,?_,?_⟩
    · rw [hlab',names_substLabel _ _ _ only,hX]
      simp only [hmX,List.map_map]
      refine List.map_congr_left fun v _ => ?_
      simp only [Function.comp_apply,renameNode,List.map_map]
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply,flipEnd',hcu,hca]
      by_cases hp : p.1 = u
      · rw [hp,ρu]; simp
      · rw [ρne _ hp]; simp [hp]
    · exact p'.nodup_iff.mpr (List.nodup_cons.mpr ⟨caK,(List.nodup_cons.mp ndK).2⟩)
    · intro n f h
      have hn' : (n,f) ∈ ([ca,cu] :: Xlab).flatten → (n,!f) ∈ ([ca,cu] :: Xlab).flatten := pl₀.mate n f
      rcases List.mem_cons.mp (p'.subset h) with e | hK
      · -- the label `ca`: its mate is a kept label
        have hm := hn' (by rw [e]; simp)
        rcases old _ hm with e' | e' | e' | e'
        · have := e'.trans e.symm
          simp at this
        · exact absurd (by rw [← hca,← congrArg Prod.fst e,nameU (Or.inl e')]) au
        · exact absurd (by rw [← hca,← congrArg Prod.fst e,nameU (Or.inr e')]) au
        · exact toNew _ (Or.inr e')
      · -- a kept label: its mate is `ca` or a kept label
        have hm := hn' (by rw [List.flatten_cons]; exact List.mem_append_right _ (pX.symm.subset
          (List.mem_cons_of_mem _ hK)))
        rcases old _ hm with e' | e' | e' | e'
        · exact toNew _ (Or.inl e')
        · have : (n,f) = flipEnd' cu := by rw [← e']; simp [flipEnd']
          exact absurd (this ▸ hK) fK
        · have : (n,f) = cu := by
            have := congrArg flipEnd' e'
            simpa [flipEnd',flipEnd'_flipEnd'] using this
          exact absurd (this ▸ hK) cuK
        · exact toNew _ (Or.inr e')
  have rowsX : RowsPlanar flipEnd' lab' := by
    refine rows₀.steps ?_
    rw [lab'eq,hsplit]
    refine .perm _ ([ca,cu] :: (left ++ flipEnd' cu :: right) :: (before ++ after)) _
      (List.Perm.cons _ List.perm_middle) ?_
    refine .rotate _ [cu,ca] _ _ ⟨1,rfl⟩ ?_
    refine .perm _ ((left ++ flipEnd' cu :: right) :: [cu,ca] :: (before ++ after)) _ (List.Perm.swap _ _ _) ?_
    refine .rotate _ (flipEnd' cu :: (right ++ left)) _ _ ?_ ?_
    · simpa using (List.isRotated_append (l := left) (l' := flipEnd' cu :: right))
    refine .perm _ ([cu,ca] :: (flipEnd' cu :: (right ++ left)) :: (before ++ after)) _ (List.Perm.swap _ _ _) ?_
    refine .contract cu [ca] (right ++ left) _ _ ?_
    refine .rotate _ (left ++ ca :: right) _ _ ?_ ?_
    · simpa using (List.isRotated_append (l := ca :: right) (l' := left))
    exact .perm _ _ _ List.perm_middle.symm (.refl _)
  obtain ⟨-,-,-,done⟩ := Macro.isPlanar_of_perm plX
    (Macro.mergeRegion_nodes m [copyNode T.L [a,u]] [] [(a,u)] X hn) ((mX.isPlanar_iff_rowsPlanar plX).mpr rowsX)
  exact done

end ReplayTable

/-- **The grouping junction after a visit keeps the drawing plane** (Section 14): it subdivides the outgoing wire of
the strip. -/
theorem Macro.junctionAfter_isPlanar (m : Macro) (wf : m.WellFormed) (label legIn yIn y legOut yo e₀ : ℕ)
    (X : List MacroVertex) (hn : m.2.2.Perm (stripNode label legIn yIn y legOut :: X))
    (new : yo ∉ m.2.1.map Prod.fst) (planar : m.toMap.IsPlanar) :
    (m.junctionAfter label legIn yIn y legOut yo e₀).toMap.IsPlanar := by
  have hn₁ : m.2.2.Perm ([stripNode label legIn yIn y legOut] ++ X) := hn
  refine Macro.isPlanar_of_regionSteps m _ wf [stripNode label legIn yIn y legOut]
    [stripNode label legIn yIn yo legOut,bundleNode e₀ (m.address y) yo [(y,false)]] X hn₁
    ((Macro.replaceRegion_nodes m _ _ _ _ X hn₁).trans List.perm_append_comm) ?_ planar
  intro labR labX hR hX nd mate
  have portName := labels_portName m wf _ X hn₁ labR labX hR hX
  obtain ⟨row,rest,rfl,hrow,hrest⟩ := List.map_eq_cons_iff.mp hR
  obtain rfl : rest = [] := List.map_eq_nil_iff.mp hrest
  obtain ⟨c₀,c₁,c₂,c₃,rfl,h₀,h₁,h₂,h₃⟩ : ∃ c₀ c₁ c₂ c₃ : ℕ × Bool, row = [c₀,c₁,c₂,c₃] ∧ c₀.1 = legIn ∧
      c₁.1 = yIn ∧ c₂.1 = legOut ∧ c₃.1 = y := by
    match row, hrow with
    | [c₀,c₁,c₂,c₃], h =>
        simp only [stripNode,List.map_cons,List.map_nil,List.cons.injEq,and_true] at h
        exact ⟨c₀,c₁,c₂,c₃,rfl,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  have yoOut : ∀ q ∈ ([[c₀,c₁,c₂,c₃]] ++ labX).flatten, q.1 ≠ yo := fun q hq e =>
    new (by rw [← e]; exact portName q hq)
  refine ⟨[[c₀,c₁,c₂,(yo,false)],[(yo,true),c₃]],[c₃,c₀,c₁,c₂],?_,?_,?_,?_,?_⟩
  · simp [stripNode,bundleNode,h₀,h₁,h₂,h₃]
  · -- no label twice
    have nd' : ([(yo,false),(yo,true)] ++ ([[c₀,c₁,c₂,c₃]] ++ labX).flatten).Nodup := by
      refine List.nodup_append.mpr ⟨by simp,nd,fun a ha b hb e => ?_⟩
      subst e
      simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl <;> exact yoOut _ hb rfl
    refine (SymPlGH.Record.Direct.nodup_of_count_le_of_nodup (nd := nd')) fun z => ?_
    simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.count_append,List.count_cons,
      List.count_nil,List.append_nil]
    omega
  · -- every label has its mate
    intro n f h
    have toNew : ∀ q ∈ ([[c₀,c₁,c₂,c₃]] ++ labX).flatten,
        q ∈ ([[c₀,c₁,c₂,(yo,false)],[(yo,true),c₃]] ++ labX).flatten := by
      intro q hq
      simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_append,
        List.mem_cons,List.not_mem_nil,or_false] at hq ⊢
      tauto
    by_cases hy : n = yo
    · subst hy
      cases f <;> simp
    · have h' : (n,f) ∈ ([[c₀,c₁,c₂,c₃]] ++ labX).flatten := by
        simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_append,
          List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,hy,false_and] at h ⊢
        tauto
      exact toNew _ (mate n f h')
  · exact .rotate _ _ _ _ ⟨3,rfl⟩ (.refl _)
  · refine .rotate _ [(yo,false),c₀,c₁,c₂] _ _ ⟨3,rfl⟩ ?_
    refine .perm _ [[(yo,true),c₃],[(yo,false),c₀,c₁,c₂]] _ (List.Perm.swap _ _ _) ?_
    exact .contract (yo,true) [c₃] [c₀,c₁,c₂] [] _ (.refl _)

end SymPlGH.Record.Direct
