module

public import SymPlGH.Even.Direct.White.WhitePetalConnectSteps
public import SymPlGH.Even.Direct.White.WhitePetalShapeLoop
public import SymPlGH.Even.Direct.RegionPlanar
public import SymPlGH.Even.Direct.PassRegion
public import SymPlGH.Even.Direct.StemChain
public import SymPlGH.Even.Direct.StemPlanar
public import SymPlGH.Even.Direct.StemBundlePlanar
public import SymPlGH.Even.Direct.Bigon.BigonStepPlanar
public import SymPlGH.Even.Direct.WriterPlanar

/-!
# The front of the move of a white petal keeps the drawing plane

See Lemmas 14.11 and 14.23. The fusion of the two corners of the hub into
the loop (`loopFuse`) replaces the hub COPY node, the corner `P_i` and the corner `P_j` by the COPY node with the end
leg of the loop first and one corner: both regions contract along their internal ribbons to the row of the outer legs of
the COPY node, the end leg of the loop and the two outer host ribbons (`loopFuseOld_steps`, `loopFuseNew_steps`). When
the loop is bare (`bareLoop`) the corner `P_i` sits on the last leg of the COPY node, the regions contract to the row of
the other legs and the two outer host ribbons (`bareLoopOld_steps`, `bareLoopNew_steps`). So the loop passage keeps the
drawing plane (`PetalConnectHyps.isPlanar`, through `PetalConnectHyps.induction` with the pass `passOpt_isPlanar` and
the clearing `clearOpt_isPlanar`), and so do the front of the move (`PetalFrontHyps.isPlanar`, after the contraction of
the stem of the leaf, `mergeStem_isPlanar`), the swept front on a written state (`tag4WriteSwept_isPlanar`, after the
hub COPY node is read from the root of `P_j`, `permCopy_isPlanar`) and the bundled front (`tag4WriteLoop_isPlanar`,
`bundleChainStep_isPlanar`).

* `eq_or_flipEnd'_of_name`, `ne_flipEnd'`, `fresh_of_flipClosed`.
* `loopFuseOld_steps`, `loopFuseNew_steps`, `bareLoopOld_steps`, `bareLoopNew_steps`.
* `ReplayTable.loopFuse_isPlanar`, `ReplayTable.bareLoop_isPlanar`, `ReplayTable.PetalConnectHyps.isPlanar`,
  `ReplayTable.PetalFrontHyps.isPlanar`, `ReplayTable.tag4WriteSwept_isPlanar`, `ReplayTable.tag4WriteLoop_isPlanar`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- A label with the name of another label is that label or its other end. -/
theorem eq_or_flipEnd'_of_name {x y : ℕ × Bool} (h : y.1 = x.1) : y = x ∨ y = flipEnd' x := by
  obtain ⟨n,b⟩ := x; obtain ⟨n',b'⟩ := y
  simp only at h; subst h
  cases b <;> cases b' <;> simp [flipEnd']

/-- A label is not its other end. -/
theorem ne_flipEnd' (x : ℕ × Bool) : x ≠ flipEnd' x := by
  obtain ⟨n,b⟩ := x; cases b <;> simp [flipEnd']

/-- **New labels of the internal ribbons of a region are apart from the boundary and the outside** when they are
internal labels of the old region, closed under the other end: a label of the boundary or the outside with the name of
an internal label would be that label or its other end, an internal label. -/
theorem fresh_of_flipClosed {Bnd Int Int' : List (ℕ × Bool)} {labX : List (List (ℕ × Bool))}
    (nd : ((Bnd ++ Int) ++ labX.flatten).Nodup) (sub : ∀ x ∈ Int', x ∈ Int)
    (cl : ∀ x ∈ Int, flipEnd' x ∈ Int) : ∀ x ∈ Int', ∀ y ∈ Bnd ++ labX.flatten, x.1 ≠ y.1 := by
  intro x hx y hy e
  have dis := List.nodup_append.mp nd
  have notInt : ∀ z ∈ Int, z ∉ Bnd ++ labX.flatten := by
    intro z hz hz'
    rcases List.mem_append.mp hz' with h | h
    · exact (List.nodup_append.mp dis.1).2.2 z h z hz rfl
    · exact dis.2.2 z (List.mem_append_right _ hz) z h rfl
  rcases eq_or_flipEnd'_of_name e.symm with rfl | rfl
  · exact notInt y (sub y hx) hy
  · exact notInt _ (cl x (sub x hx)) hy

section Steps

variable {α : Type} [DecidableEq α] {p : α → α}

/-- **The hub before the loop fusion contracts to its boundary row** (Lemma 14.11): the COPY node `[x₂, cX]`, the corner
`P_i` `[u₁, ua, uh]` and the corner `P_j` `[p x₂, p uh, vb]` contract along the host ribbon between the corners and the
leg of `P_j` to the row `cX ++ [u₁, ua, vb]`. -/
theorem loopFuseOld_steps (x₂ u₁ ua uh vb : α) (cX : List α) :
    LabelSteps p [x₂ :: cX,[u₁,ua,uh],[p x₂,p uh,vb]] [cX ++ [u₁,ua,vb]] := by
  refine .perm _ ([u₁,ua,uh] :: [p x₂,p uh,vb] :: [x₂ :: cX]) _ ?_ ?_
  · rw [List.perm_iff_count]; intro z
    simp only [List.count_cons,List.count_nil]
    omega
  refine .rotate _ [uh,u₁,ua] _ _ ⟨2,rfl⟩ ?_
  refine .perm _ ([p x₂,p uh,vb] :: [uh,u₁,ua] :: [x₂ :: cX]) _ (List.Perm.swap _ _ _) ?_
  refine .rotate _ [p uh,vb,p x₂] _ _ ⟨1,rfl⟩ ?_
  refine .perm _ ([uh,u₁,ua] :: [p uh,vb,p x₂] :: [x₂ :: cX]) _ (List.Perm.swap _ _ _) ?_
  refine .contract uh [u₁,ua] [vb,p x₂] _ _ ?_
  refine .rotate _ [p x₂,u₁,ua,vb] _ _ ⟨3,rfl⟩ ?_
  refine .perm _ [x₂ :: cX,[p x₂,u₁,ua,vb]] _ (List.Perm.swap _ _ _) ?_
  exact .contract x₂ cX [u₁,ua,vb] [] _ (.refl _)

/-- **The hub after the loop fusion contracts to the same row** (Lemma 14.11): the COPY node `[u₁, x₂, cX]` with the end
leg of the loop first and the corner `[p x₂, ua, vb]` contract along the leg of the corner to `cX ++ [u₁, ua, vb]`. -/
theorem loopFuseNew_steps (x₂ u₁ ua vb : α) (cX : List α) :
    LabelSteps p [u₁ :: x₂ :: cX,[p x₂,ua,vb]] [cX ++ [u₁,ua,vb]] := by
  refine .rotate _ (x₂ :: (cX ++ [u₁])) _ _ ?_ ?_
  · have := List.isRotated_append (l := [u₁]) (l' := x₂ :: cX)
    simpa using this
  refine .contract x₂ (cX ++ [u₁]) [ua,vb] [] _ ?_
  simpa using LabelSteps.refl (p := p) [cX ++ [u₁,ua,vb]]

/-- **The hub before the bare loop contracts to its boundary row** (Lemma 14.11 with a bare stem): the COPY node
`[p y₂, cX, y₁]` with the leg of `P_i` last, the corner `P_i` `[p y₁, ua, uh]` and the corner `P_j` `[y₂, p uh, vb]`
contract along the host ribbon between the corners, the leg of `P_i` and the leg of `P_j` (a loop) to the row
`cX ++ [ua, vb]`. -/
theorem bareLoopOld_steps (y₂ y₁ ua uh vb : α) (cX : List α) :
    LabelSteps p [p y₂ :: (cX ++ [y₁]),[p y₁,ua,uh],[y₂,p uh,vb]] [cX ++ [ua,vb]] := by
  refine .perm _ ([p y₁,ua,uh] :: [y₂,p uh,vb] :: [p y₂ :: (cX ++ [y₁])]) _ ?_ ?_
  · rw [List.perm_iff_count]; intro z
    simp only [List.count_cons,List.count_nil]
    omega
  refine .rotate _ [uh,p y₁,ua] _ _ ⟨2,rfl⟩ ?_
  refine .perm _ ([y₂,p uh,vb] :: [uh,p y₁,ua] :: [p y₂ :: (cX ++ [y₁])]) _ (List.Perm.swap _ _ _) ?_
  refine .rotate _ [p uh,vb,y₂] _ _ ⟨1,rfl⟩ ?_
  refine .perm _ ([uh,p y₁,ua] :: [p uh,vb,y₂] :: [p y₂ :: (cX ++ [y₁])]) _ (List.Perm.swap _ _ _) ?_
  refine .contract uh [p y₁,ua] [vb,y₂] _ _ ?_
  refine .perm _ [p y₂ :: (cX ++ [y₁]),[p y₁,ua,vb,y₂]] _ (List.Perm.swap _ _ _) ?_
  refine .rotate _ (y₁ :: p y₂ :: cX) _ _ ?_ ?_
  · have := List.isRotated_append (l := p y₂ :: cX) (l' := [y₁])
    simpa using this
  refine .contract y₁ (p y₂ :: cX) [ua,vb,y₂] [] _ ?_
  refine .rotate _ (y₂ :: p y₂ :: (cX ++ [ua,vb])) _ _ ?_ ?_
  · have := List.isRotated_append (l := p y₂ :: (cX ++ [ua,vb])) (l' := [y₂])
    simpa using this
  exact .loop y₂ (cX ++ [ua,vb]) [] _ (.refl _)

/-- **The hub after the bare loop contracts to the same row**: the COPY node `[p y₂, cX]` and the corner `[y₂, ua, vb]`
contract along the leg of the corner to `cX ++ [ua, vb]`. -/
theorem bareLoopNew_steps (y₂ ua vb : α) (cX : List α) :
    LabelSteps p [p y₂ :: cX,[y₂,ua,vb]] [cX ++ [ua,vb]] := by
  refine .perm _ [[y₂,ua,vb],p y₂ :: cX] _ (List.Perm.swap _ _ _) ?_
  refine .contract y₂ [ua,vb] cX [] _ ?_
  refine .rotate _ (cX ++ [ua,vb]) _ _ List.isRotated_append ?_
  exact .refl _

end Steps

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The fusion of the two corners of the hub into the loop keeps the drawing plane** (Lemma 14.11). -/
theorem loopFuse_isPlanar (m : Macro) (wf : m.WellFormed) (s : Bool) (ℓ₁ ℓ₂ h a b : ℕ) (X : List ℕ)
    (Y : List MacroVertex)
    (hn : m.2.2.Perm ([copyNode T.L (ℓ₂ :: X),cornerNode (T.L.corner s) ℓ₁ a h,cornerNode (T.L.corner s) ℓ₂ h b] ++
      Y))
    (planar : m.toMap.IsPlanar) : (T.loopFuse m s ℓ₁ ℓ₂ h a b X).toMap.IsPlanar := by
  have nodes := Macro.replaceRegion_nodes m _ [copyNode T.L (ℓ₁ :: ℓ₂ :: X),cornerNode (T.L.corner s) ℓ₂ a b] [h]
    [] Y hn
  refine Macro.isPlanar_of_regionSteps m _ wf _ _ Y hn (nodes.trans List.perm_append_comm) ?_ planar
  intro labR labX hR hX nd mate
  have hR₁ : labR.map (List.map Prod.fst) = [ℓ₂ :: X,[ℓ₁,a,h],[ℓ₂,h,b]] := by
    rw [hR]; simp [copyNode,cornerNode,Function.comp_def]
  obtain ⟨c,l₁,rfl,hc,hl₁⟩ := List.map_eq_cons_iff.mp hR₁
  obtain ⟨k₁,l₂,rfl,hk₁,hl₂⟩ := List.map_eq_cons_iff.mp hl₁
  obtain ⟨k₂,l₃,rfl,hk₂,hl₃⟩ := List.map_eq_cons_iff.mp hl₂
  obtain rfl : l₃ = [] := List.map_eq_nil_iff.mp hl₃
  obtain ⟨x₂,cX,rfl,hx₂,hcX⟩ := List.map_eq_cons_iff.mp hc
  obtain ⟨u₁,ua,uh,rfl,hu₁,hua,huh⟩ := three_of_map_fst hk₁
  obtain ⟨v₂,vh,vb,rfl,hv₂,hvh,hvb⟩ := three_of_map_fst hk₂
  have flat : ([x₂ :: cX,[u₁,ua,uh],[v₂,vh,vb]] ++ labX).flatten =
      x₂ :: (cX ++ (u₁ :: ua :: uh :: v₂ :: vh :: vb :: labX.flatten)) := by
    simp [List.flatten_append]
  have nd₀ := nd
  rw [flat] at nd₀
  have nd₁ := List.nodup_cons.mp nd₀
  have nd₂ := (List.nodup_append.mp nd₁.2).2.1
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd₂
  have e₁ : v₂ = flipEnd' x₂ := eq_flipEnd'_of_name (by rw [hv₂,hx₂]) fun e => nd₁.1 (by rw [← e]; simp)
  have e₂ : vh = flipEnd' uh := eq_flipEnd'_of_name (by rw [hvh,huh]) fun e => nd₂.2.2.1.2.1 e.symm
  subst e₁ e₂
  set Int := [x₂,flipEnd' x₂,uh,flipEnd' uh] with hInt
  set Bnd := u₁ :: ua :: vb :: cX with hBnd
  have pR : [x₂ :: cX,[u₁,ua,uh],[flipEnd' x₂,flipEnd' uh,vb]].flatten.Perm (Bnd ++ Int) := by
    rw [List.perm_iff_count]; intro z
    simp only [hBnd,hInt,List.flatten_cons,List.flatten_nil,List.count_append,List.count_cons,List.count_nil,
      List.append_nil,List.cons_append,List.nil_append]
    omega
  have pR' : [u₁ :: x₂ :: cX,[flipEnd' x₂,ua,vb]].flatten.Perm (Bnd ++ [x₂,flipEnd' x₂]) := by
    rw [List.perm_iff_count]; intro z
    simp only [hBnd,List.flatten_cons,List.flatten_nil,List.count_append,List.count_cons,List.count_nil,
      List.append_nil,List.cons_append,List.nil_append]
    omega
  have ndBI : ((Bnd ++ Int) ++ labX.flatten).Nodup := by
    have := (pR.append_right labX.flatten).nodup_iff.mp (by simpa only [List.flatten_append] using nd)
    exact this
  have cl : ∀ x ∈ Int, flipEnd' x ∈ Int := by
    intro x hx
    simp only [hInt,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> simp [flipEnd'_flipEnd']
  obtain ⟨nd',mate'⟩ := regionLabels_ok' _ [u₁ :: x₂ :: cX,[flipEnd' x₂,ua,vb]] labX Bnd Int [x₂,flipEnd' x₂] pR pR'
    nd mate cl
    (fun z hz => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
      rcases hz with rfl | rfl <;> simp [flipEnd'_flipEnd'])
    (List.nodup_cons.mpr ⟨by simpa using ne_flipEnd' x₂,List.nodup_singleton _⟩)
    (fresh_of_flipClosed ndBI (fun z hz => by
      simp only [hInt,List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
      rcases hz with rfl | rfl <;> simp) cl)
  refine ⟨[u₁ :: x₂ :: cX,[flipEnd' x₂,ua,vb]],cX ++ [u₁,ua,vb],?_,nd',mate',loopFuseOld_steps _ _ _ _ _ _,
    loopFuseNew_steps _ _ _ _ _⟩
  simp [copyNode,cornerNode,hu₁,hx₂,hcX,hua,hvb,flipEnd',Function.comp_def]

/-- **The corner of the hub on a bare leg leaves the root and keeps the drawing plane** (Lemma 14.11 with a bare stem),
when that leg is the last leg of the COPY node. -/
theorem bareLoop_isPlanar (m : Macro) (wf : m.WellFormed) (s : Bool) (ℓ₁ ℓ₂ h a b : ℕ) (X₁ : List ℕ)
    (Y : List MacroVertex)
    (hn : m.2.2.Perm ([copyNode T.L (ℓ₂ :: (X₁ ++ ℓ₁ :: [])),cornerNode (T.L.corner s) ℓ₁ a h,
      cornerNode (T.L.corner s) ℓ₂ h b] ++ Y))
    (planar : m.toMap.IsPlanar) : (T.bareLoop m s ℓ₁ ℓ₂ h a b X₁ []).toMap.IsPlanar := by
  have nodes := Macro.replaceRegion_nodes m _ [copyNode T.L (ℓ₂ :: (X₁ ++ [])),cornerNode (T.L.corner s) ℓ₂ a b]
    [ℓ₁,h] [] Y hn
  refine Macro.isPlanar_of_regionSteps m _ wf _ _ Y hn (nodes.trans List.perm_append_comm) ?_ planar
  intro labR labX hR hX nd mate
  have hR₁ : labR.map (List.map Prod.fst) = [ℓ₂ :: (X₁ ++ [ℓ₁]),[ℓ₁,a,h],[ℓ₂,h,b]] := by
    rw [hR]; simp [copyNode,cornerNode,Function.comp_def]
  obtain ⟨c,l₁,rfl,hc,hl₁⟩ := List.map_eq_cons_iff.mp hR₁
  obtain ⟨k₁,l₂,rfl,hk₁,hl₂⟩ := List.map_eq_cons_iff.mp hl₁
  obtain ⟨k₂,l₃,rfl,hk₂,hl₃⟩ := List.map_eq_cons_iff.mp hl₂
  obtain rfl : l₃ = [] := List.map_eq_nil_iff.mp hl₃
  obtain ⟨x₂,c',rfl,hx₂,hc'⟩ := List.map_eq_cons_iff.mp hc
  obtain ⟨cX,cL,rfl,hcX,hc_l⟩ := List.map_eq_append_iff.mp hc'
  obtain ⟨y₁,cL',rfl,hy₁,hcL'⟩ := List.map_eq_cons_iff.mp hc_l
  obtain rfl : cL' = [] := List.map_eq_nil_iff.mp hcL'
  obtain ⟨u₁,ua,uh,rfl,hu₁,hua,huh⟩ := three_of_map_fst hk₁
  obtain ⟨v₂,vh,vb,rfl,hv₂,hvh,hvb⟩ := three_of_map_fst hk₂
  have flat : ([x₂ :: (cX ++ [y₁]),[u₁,ua,uh],[v₂,vh,vb]] ++ labX).flatten =
      x₂ :: (cX ++ (y₁ :: u₁ :: ua :: uh :: v₂ :: vh :: vb :: labX.flatten)) := by
    simp [List.flatten_append]
  have nd₀ := nd
  rw [flat] at nd₀
  have nd₁ := List.nodup_cons.mp nd₀
  have nd₂ := (List.nodup_append.mp nd₁.2).2.1
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd₂
  have e₁ : x₂ = flipEnd' v₂ := eq_flipEnd'_of_name (by rw [hv₂,hx₂]) fun e => nd₁.1 (by rw [e]; simp)
  have e₂ : u₁ = flipEnd' y₁ := eq_flipEnd'_of_name (by rw [hu₁,hy₁]) fun e => nd₂.1.1 e.symm
  have e₃ : vh = flipEnd' uh := eq_flipEnd'_of_name (by rw [hvh,huh]) fun e => nd₂.2.2.2.1.2.1 e.symm
  subst e₁ e₂ e₃
  set Int := [v₂,flipEnd' v₂,y₁,flipEnd' y₁,uh,flipEnd' uh] with hInt
  set Bnd := ua :: vb :: cX with hBnd
  have pR : [flipEnd' v₂ :: (cX ++ [y₁]),[flipEnd' y₁,ua,uh],[v₂,flipEnd' uh,vb]].flatten.Perm (Bnd ++ Int) := by
    rw [List.perm_iff_count]; intro z
    simp only [hBnd,hInt,List.flatten_cons,List.flatten_nil,List.count_append,List.count_cons,List.count_nil,
      List.append_nil,List.cons_append,List.nil_append]
    omega
  have pR' : [flipEnd' v₂ :: cX,[v₂,ua,vb]].flatten.Perm (Bnd ++ [v₂,flipEnd' v₂]) := by
    rw [List.perm_iff_count]; intro z
    simp only [hBnd,List.flatten_cons,List.flatten_nil,List.count_append,List.count_cons,List.count_nil,
      List.append_nil,List.cons_append,List.nil_append]
    omega
  have ndBI : ((Bnd ++ Int) ++ labX.flatten).Nodup := by
    have := (pR.append_right labX.flatten).nodup_iff.mp (by simpa only [List.flatten_append] using nd)
    exact this
  have cl : ∀ x ∈ Int, flipEnd' x ∈ Int := by
    intro x hx
    simp only [hInt,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [flipEnd'_flipEnd']
  obtain ⟨nd',mate'⟩ := regionLabels_ok' _ [flipEnd' v₂ :: cX,[v₂,ua,vb]] labX Bnd Int [v₂,flipEnd' v₂] pR pR' nd
    mate cl
    (fun z hz => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
      rcases hz with rfl | rfl <;> simp [flipEnd'_flipEnd'])
    (List.nodup_cons.mpr ⟨by simpa using ne_flipEnd' v₂,List.nodup_singleton _⟩)
    (fresh_of_flipClosed ndBI (fun z hz => by
      simp only [hInt,List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
      rcases hz with rfl | rfl <;> simp) cl)
  refine ⟨[flipEnd' v₂ :: cX,[v₂,ua,vb]],cX ++ [ua,vb],?_,nd',mate',bareLoopOld_steps _ _ _ _ _ _,
    bareLoopNew_steps _ _ _ _⟩
  simp [copyNode,cornerNode,hv₂,hx₂,hcX,hua,hvb,flipEnd',Function.comp_def]

variable {T} in
/-- **The loop passage keeps the drawing plane** (Lemma 14.11), when the leg of `P_i` is the last leg of the hub COPY
node. -/
theorem PetalConnectHyps.isPlanar {m : Macro} {s : Bool} {rx : ℕ} {Lx : List StripLink} {ax hx : ℕ}
    {fs : List FringeLeaf} {bx rb : ℕ} {Ob : List ℕ} {Lb : List StripLink} {hb : ℕ} {σ : ℕ → ℕ} {g B B' : ℕ}
    {tb : List (ℕ × ℕ × ℕ)} {Bc Bc' e₀ : ℕ} {X₀ : List MacroVertex}
    (H : T.PetalConnectHyps m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀ X₀)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (last : Ob.drop (Ob.idxOf rx + 1) = [])
    (planar : m.toMap.IsPlanar) :
    (T.petalConnect m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀).toMap.IsPlanar := by
  have FA := List.nodup_append.mp H.fresh
  refine H.induction mates (fun a b => a.toMap.IsPlanar → b.toMap.IsPlanar) (fun a b c h₁ h₂ p => h₂ (h₁ p))
    ?_ ?_ ?_ ?_ planar
  · intro _ _ _ _ hn' _ _ _ _ pl
    rw [last] at hn' ⊢
    exact T.bareLoop_isPlanar m H.wf s rx rb bx ax hb _ X₀ hn' pl
  · intro Y hn ℓOld aOld _ _ pl
    exact T.passOpt_isPlanar m H.wf s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀ Y hn H.path H.ndPath
      (fun f hf => (H.shapes f hf).flags) ℓOld aOld (fun x hx' => H.freshOut x (List.mem_append_left _ hx')) FA.1 pl
  · intro m₁ _ X wf₁ hn₁ cw₁ wO₁ BNew B'New BB' empty₁ helen₁ tsne tsFresh ndts pl
    have nodes := (T.clearOpt_spec m₁ wf₁ s rb Ob Lb X hn₁ H.ndb cw₁ wO₁ Bc Bc' e₀ BNew B'New BB' empty₁ helen₁ mates
      tb tsne H.tbO H.tbOut tsFresh ndts).2.2.1
    exact clearOpt_isPlanar T m₁ wf₁ s rb Ob Lb X hn₁ H.ndb Bc Bc' e₀ BNew B'New BB' tb tsne H.tbO H.tbOut tsFresh
      ndts nodes pl
  · intro m₂ _ Y wf₂ hn₂ _ _ _ _ _ _ _ pl
    exact T.loopFuse_isPlanar m₂ wf₂ s _ _ bx _ hb _ Y hn₂ pl

variable {T} in
/-- **The front of the move of a petal keeps the drawing plane** (Lemma 14.11): the contraction of the stem of the
leaf, then the loop passage, when the leg of `P_i` is the last leg of the hub COPY node. -/
theorem PetalFrontHyps.isPlanar {m : Macro} {s : Bool} {rv : ℕ} {Lv : List StripLink} {av bv : ℕ} {rx : ℕ}
    {Lx : List StripLink} {ax hx : ℕ} {fx fv : List FringeLeaf} {bx rb : ℕ} {Ob : List ℕ} {Lb : List StripLink}
    {hb : ℕ} {σ : ℕ → ℕ} {g B B' : ℕ} {tb : List (ℕ × ℕ × ℕ)} {Bc Bc' e₀ : ℕ} {X₀ : List MacroVertex}
    (H : T.PetalFrontHyps m s rv Lv av bv rx Lx ax hx fx fv bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀ X₀)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (last : Ob.drop (Ob.idxOf rx + 1) = [])
    (planar : m.toMap.IsPlanar) :
    (T.petalFront m s rv Lv av bv rx Lx ax hx fx fv bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀).toMap.IsPlanar :=
  H.connect.2.2.isPlanar mates last (mergeStem_isPlanar T m H.wf (!s) rv av bv Lv _ H.hn H.ndv planar)

/-- The last element of a list without repetition is dropped with everything before it. -/
theorem drop_idxOf_concat {α : Type} [DecidableEq α] {a : α} : ∀ {l : List α}, a ∉ l →
    (l ++ [a]).drop ((l ++ [a]).idxOf a + 1) = []
  | [], _ => by simp
  | b :: l, h => by
      have hb : b ≠ a := fun e => h (e ▸ List.mem_cons_self)
      have ih := drop_idxOf_concat (l := l) fun h' => h (List.mem_cons_of_mem _ h')
      simpa [List.idxOf_cons_ne _ hb] using ih

/-- **The swept front of the move of a petal keeps the drawing plane on a written state** (Lemmas 14.11 and 14.23): the
hub COPY node read from the root of `P_j`, the leg of `P_i` last, then the front of the move. -/
theorem tag4WriteSwept_isPlanar (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (planar : m.toMap.IsPlanar) :
    (T.tag4WriteSwept M hostIn legs root stem fringe d base m).toMap.IsPlanar := by
  have col := W.coloured
  obtain ⟨-,-,blt,-,-,bb,-,-,-,-,-,-,-,-,-,-,-⟩ := w.facts col W.shored
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  obtain ⟨fresh,freshOut,-⟩ := T.tag4Swept_fresh M m hostIn legs physical old root stem fringe W d w hub base hbase
  obtain ⟨-,-,-,-,-,-,HF⟩ := T.tag4Front_hyps R Pone M m hostIn legs physical old root stem fringe W d w hub
    (tag4Rename M fringe d base) (sweepName base 0 0) (sweepName base 0 1) (sweepName base 0 2)
    (tag4Chain M legs root d base) (sweepName base 2 0) (chainOut (sweepName base 2 0) (tag4Chain M legs root d base))
    fresh freshOut (clearChain_fst base 2 _ 0) rfl
  -- the hub COPY node read from the root of `P_j`
  set b := M.face (M.rot d) with hb
  have rbIn : root b ∈ legs (M.vertex b) := by
    have p := W.copyLegs (M.vertex b) (col.vertex_mem_reps _ blt)
    exact p.symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨bB,by simp⟩))
  have rot : (legs (M.vertex b)).IsRotated (root b :: (rotateAt (root b) (legs (M.vertex b))).tail) := by
    refine ⟨(legs (M.vertex b)).idxOf (root b),?_⟩
    rw [rotateAt_eq_cons rbIn,List.tail_cons,← rotateAt_eq_cons rbIn]; rfl
  have cIn : copyNode T.L (legs (M.vertex b)) ∈ m.2.2 :=
    W.nodes.symm.subset (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (col.vertex_mem_reps _ blt))))))
  have pl₁ := T.permCopy_isPlanar (m.extendWords [.empty]) (m.wellFormed_extendWords W.wf _) _ _ _
    (List.perm_cons_erase cIn) rot planar
  -- the leg of `P_i` is the last leg
  have ndOb := (List.nodup_append.mp HF.ndb).1
  rw [order] at ndOb
  have last : (Ob₁ ++ [root (M.pair d)]).drop ((Ob₁ ++ [root (M.pair d)]).idxOf (root (M.pair d)) + 1) = [] :=
    drop_idxOf_concat fun h => List.disjoint_of_nodup_append ndOb h (List.mem_singleton_self _)
  rw [← order] at last
  exact HF.isPlanar mates last pl₁

/-- **The bundled front of the move of a petal keeps the drawing plane on a written state** (for Lemma 14.13). -/
theorem tag4WriteLoop_isPlanar (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (planar : m.toMap.IsPlanar) :
    (T.tag4WriteLoop M hostIn legs root stem fringe d base m).toMap.IsPlanar := by
  obtain ⟨-,wf,-,nodes,ne,nd,cw,names,⟨more,hmore⟩⟩ := T.tag4WriteSwept_loop R Pone M m hostIn legs physical old
    root stem fringe W d w hub mates base hbase Ob₁ order nb
  have out : ∀ j, sweepName base 4 j ∉ (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.1.map Prod.fst := by
    intro j h
    rcases names _ h with h | h
    · exact sweepName_out m base hbase 4 j h
    · obtain ⟨k,j',hk,e⟩ := h
      have := (sweepName_injective base e).1
      rcases hk with rfl | rfl <;> omega
  have BB' : sweepName base 4 0 ≠ sweepName base 4 1 := fun h => by
    have := (sweepName_injective base h).2; omega
  have empty : (T.tag4WriteSwept M hostIn legs root stem fringe d base m).1.word m.1.length = [] := by
    rw [hmore,WordProgram.word_append (m.1 ++ [WordNode.empty]) more (by simp),word_snoc]
    rfl
  have helen : m.1.length < (T.tag4WriteSwept M hostIn legs root stem fringe d base m).1.length := by
    rw [hmore]; simp
  exact T.bundleChainStep_isPlanar _ wf _ _ _ ne _ nodes nd cw _ _ _ (out 0) (out 1) BB' empty helen
    (T.tag4WriteSwept_isPlanar R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
      order planar)

end ReplayTable

/-- **The leg of `P_i` is the last leg of the hub COPY node read from the root of `P_j`** (for Lemma 14.13): the legs of
a COPY node follow the black darts around its vertex, and the black dart after `a = pair d` around the hub is
`b = face (rot d) = rot (rot a)`. -/
theorem WrittenData.tag4_order {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : Macro}
    {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ}
    {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ} (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) :
    ∃ Ob₁ : List ℕ, (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)] := by
  have col := W.coloured
  obtain ⟨alt,-,blt,ab,-,bb,-,bEq,-,-,-,-,-,vb,-,-,-⟩ := w.facts col W.shored
  have aB : M.pair d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨alt,ab⟩
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  obtain ⟨bs,nd,p,hl,fol⟩ := copyRot_nodup W.copy_rot (M.vertex (M.face (M.rot d))) (col.vertex_mem_reps _ blt)
  have hbs : ∀ i ∈ bs, i ∈ M.blackDarts := fun i hi => (List.mem_filter.mp (p.subset hi)).1
  have bIn : M.face (M.rot d) ∈ bs := p.symm.subset (List.mem_filter.mpr ⟨bB,by simp⟩)
  have aIn : M.pair d ∈ bs := p.symm.subset (List.mem_filter.mpr ⟨aB,by simp [vb]⟩)
  have two : 2 ≤ bs.length := by
    have sp : [M.face (M.rot d),M.pair d].Subperm bs :=
      (List.nodup_cons.mpr ⟨by simpa using hub,List.nodup_singleton _⟩).subperm fun x hx => by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl <;> assumption
    simpa using sp.length_le
  obtain ⟨mid,hm⟩ := rotateAt_last nd (fun i => M.rot (M.rot i)) fol bIn (M.pair d) aIn bEq.symm two
  refine ⟨mid.map root,?_⟩
  rw [hl,rotateAt_map (fun i hi j hj e => W.root_inj (hbs i hi) (hbs j hj) e) bIn,hm]
  simp

end SymPlGH.Record.Direct
