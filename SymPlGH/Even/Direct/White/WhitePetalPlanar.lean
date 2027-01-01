module

public import SymPlGH.Even.Direct.White.WhitePetalClear
public import SymPlGH.Even.Direct.RegionPlanar
public import SymPlGH.Even.Direct.TreePlanar

/-!
# The fold of the petal keeps the drawing plane

See Lemmas 14.11 and 14.23. The interior `O` of the petal is a disk
(`DiskOn`): every labelling of its ports by distinct labels reduces by label steps to one row on its outer ribbons. Then
the region of the fold, the disk with the COPY node of the hub, the vacuum, the bare corner and the loop strip, contracts
to the row of its boundary (`petalFoldOld_steps`), and so does the region written by the fold, the disk reading the outer
ribbon of the loop strip, the COPY node, the decoder and the two corners (`petalFoldNew_steps`): `petalFold_isPlanar`. With a
transparent interior the boundary row splits into the row of the COPY node and the row of the disk
(`petalClear_isPlanar`).

The disk is read through the relabelling `renameLabel` of the ends of the loop ribbon as ends of the outer ribbon; label
steps survive any relabelling compatible with the pairing of the two ends of a ribbon (`LabelSteps.relabel`).

* `SymPlGH.Source.MapCode.LabelSteps.relabel`.
* `DiskOn`, `renameLabel`, `petalFoldOld_steps`, `petalFoldNew_steps`, `petalClearOld_steps`.
* `ReplayTable.petalFold_isPlanar`, `ReplayTable.petalClear_isPlanar`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Source.MapCode

variable {α : Type} [DecidableEq α] {p : α → α}

/-- **Label steps survive a relabelling compatible with the pairing**: the image of a run of label steps under a map
`f` with `f (p a) = p (f a)` is a run of label steps. -/
theorem LabelSteps.relabel (f : α → α) (hf : ∀ a, f (p a) = p (f a)) {rows rows' : List (List α)}
    (h : LabelSteps p rows rows') : LabelSteps p (rows.map (List.map f)) (rows'.map (List.map f)) := by
  induction h with
  | refl rows => exact .refl _
  | contract a left right rest r _ ih =>
      simp only [List.map_cons,List.map_append,hf] at ih ⊢
      exact .contract (f a) _ _ _ _ ih
  | loop a after rest r _ ih =>
      simp only [List.map_cons,hf] at ih ⊢
      exact .loop (f a) _ _ _ ih
  | digon x c L R rest r _ ih =>
      simp only [List.map_cons,List.map_append,List.map_nil,hf] at ih ⊢
      exact .digon (f x) (f c) _ _ _ _ ih
  | perm rows rows' r hp _ ih => exact .perm _ _ _ (hp.map _) ih
  | rotate row row' rest r hr _ ih =>
      simp only [List.map_cons] at ih ⊢
      exact .rotate _ _ _ _ (hr.map f) ih

end SymPlGH.Source.MapCode

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner

/-- **A disk with outer ribbons `bd`** (Lemmas 14.11 and 14.23): every labelling of the ports of the
nodes `O` by distinct
labels reduces by label steps to one row of labels of `O` reading the names `bd` in this order. -/
def DiskOn (O : List MacroVertex) (bd : List ℕ) : Prop :=
  ∀ labO : List (List (ℕ × Bool)), labO.map (List.map Prod.fst) = O.map (fun v => v.2.map Prod.fst) →
    labO.flatten.Nodup → ∃ BO : List (ℕ × Bool), BO.map Prod.fst = bd ∧ (∀ x ∈ BO, x ∈ labO.flatten) ∧
      LabelSteps flipEnd' labO [BO]

/-- A node reading two ribbons is a disk on them. -/
theorem diskOn_single (v : MacroVertex) (x y : ℕ) (hv : v.2.map Prod.fst = [x,y]) : DiskOn [v] [x,y] := by
  intro labO hO _
  obtain ⟨row,rfl⟩ : ∃ row, labO = [row] := by
    match labO, hO with
    | [row], _ => exact ⟨row,rfl⟩
    | [], h => simp at h
    | _ :: _ :: _, h => simp at h
  refine ⟨row,?_,fun z hz => by simpa using hz,.refl _⟩
  simpa [hv] using hO

/-- The ends of the ribbon `u` read as ends of the ribbon `vo`, the flags shifted by `δ`. -/
def renameLabel (u vo : ℕ) (δ : Bool) (x : ℕ × Bool) : ℕ × Bool := if x.1 = u then (vo,xor x.2 δ) else x

/-- Renaming a label commutes with flipping it. -/
theorem renameLabel_flip (u vo : ℕ) (δ : Bool) (x : ℕ × Bool) :
    renameLabel u vo δ (flipEnd' x) = flipEnd' (renameLabel u vo δ x) := by
  obtain ⟨n,b⟩ := x
  by_cases hn : n = u
  · simp only [renameLabel,flipEnd',hn,↓reduceIte,Prod.mk.injEq,true_and]
    cases b <;> cases δ <;> rfl
  · simp [renameLabel,flipEnd',hn]

/-- The name of a renamed label is the loop renamed name. -/
theorem renameLabel_fst (u vo : ℕ) (δ : Bool) (x : ℕ × Bool) :
    (renameLabel u vo δ x).1 = ReplayTable.loopRename u vo x.1 := by
  unfold renameLabel ReplayTable.loopRename
  split_ifs <;> rfl

/-- Renaming the outer ribbon end gives the matching end of `vo`. -/
theorem renameLabel_self (u vo : ℕ) (x y : ℕ × Bool) (hx : x.1 = u) (hy : y.1 = vo) :
    renameLabel u vo (xor x.2 y.2) x = y := by
  obtain ⟨n,b⟩ := x
  obtain ⟨n',b'⟩ := y
  simp only at hx hy
  subst hx hy
  simp only [renameLabel,↓reduceIte,Prod.mk.injEq,true_and]
  cases b <;> cases b' <;> rfl

/-- Renaming a label not at the outer ribbon leaves it unchanged. -/
theorem renameLabel_off (u vo : ℕ) (δ : Bool) (x : ℕ × Bool) (hx : x.1 ≠ u) : renameLabel u vo δ x = x := by
  simp [renameLabel,hx]

/-- In a list without repetitions, a label is the only one of its name when the name occurs once. -/
theorem eq_of_name_once {L : List (ℕ × Bool)} (nd : L.Nodup) {x y : ℕ × Bool} (hx : x ∈ L) (hy : y ∈ L)
    (hxy : x.1 = y.1) (once : (L.map Prod.fst).count x.1 = 1) : x = y := by
  by_contra ne
  have hy' : y ∈ L.erase x := (List.Nodup.mem_erase_iff nd).mpr ⟨Ne.symm ne,hy⟩
  have := ((List.perm_cons_erase hx).map Prod.fst).count_eq x.1
  simp only [List.map_cons,List.count_cons_self] at this
  have pos : 0 < ((L.erase x).map Prod.fst).count x.1 :=
    List.count_pos_iff.mpr (List.mem_map.mpr ⟨y,hy',hxy.symm⟩)
  omega

section Steps

variable {α : Type} [DecidableEq α] (p : α → α)

/-- **The region of the fold contracts to its boundary row** (Lemma 14.11): the row `[ou, orv]` of the disk, the
COPY node `[p y, x₂, X₁, xla]` of the hub, the vacuum `[p orv]`, the bare corner `[p x₂, k₁, k₂]` and the loop strip
`[p xla, s₁, y, p ou]` contract along the vacuum ribbon, the loop ribbon, the leg `la`, the loop leg `ℓ₁` (a loop) and
the leg `ℓ₂` to the row `X₁ ++ [s₁, k₁, k₂]`. -/
theorem petalFoldOld_steps (ou orv y x₂ xla s₁ k₁ k₂ : α) (cX : List α) :
    LabelSteps p [[ou,orv],p y :: x₂ :: (cX ++ [xla]),[p orv],[p x₂,k₁,k₂],[p xla,s₁,y,p ou]]
      [cX ++ [s₁,k₁,k₂]] := by
  -- the vacuum ribbon
  refine .rotate _ [orv,ou] _ _ ⟨1,rfl⟩ ?_
  refine .perm _ ([orv,ou] :: [p orv] :: (p y :: x₂ :: (cX ++ [xla])) :: [[p x₂,k₁,k₂],[p xla,s₁,y,p ou]]) _
    (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
  refine .contract orv [ou] [] _ _ ?_
  -- the loop ribbon
  refine .perm _ ([p xla,s₁,y,p ou] :: [ou] :: (p y :: x₂ :: (cX ++ [xla])) :: [[p x₂,k₁,k₂]]) _
    (((List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))).trans
      (List.Perm.cons _ (List.Perm.swap _ _ _))).trans (List.Perm.swap _ _ _)) ?_
  refine .rotate _ [p ou,p xla,s₁,y] _ _ ⟨3,rfl⟩ ?_
  refine .perm _ ([ou] :: [p ou,p xla,s₁,y] :: (p y :: x₂ :: (cX ++ [xla])) :: [[p x₂,k₁,k₂]]) _
    (List.Perm.swap _ _ _) ?_
  refine .contract ou [] [p xla,s₁,y] _ _ ?_
  -- the leg `la`
  refine .perm _ ((p y :: x₂ :: (cX ++ [xla])) :: [p xla,s₁,y] :: [[p x₂,k₁,k₂]]) _ (List.Perm.swap _ _ _) ?_
  refine .rotate _ (xla :: p y :: x₂ :: cX) _ _ ?_ ?_
  · have := List.isRotated_append (l := p y :: x₂ :: cX) (l' := [xla])
    simpa using this
  refine .contract xla (p y :: x₂ :: cX) [s₁,y] _ _ ?_
  -- the loop leg `ℓ₁`
  refine .rotate _ (y :: p y :: (x₂ :: (cX ++ [s₁]))) _ _ ?_ ?_
  · have := List.isRotated_append (l := p y :: x₂ :: (cX ++ [s₁])) (l' := [y])
    simpa using this
  refine .loop y (x₂ :: (cX ++ [s₁])) _ _ ?_
  -- the leg `ℓ₂`
  refine .contract x₂ (cX ++ [s₁]) [k₁,k₂] [] _ ?_
  simpa using LabelSteps.refl (p := p) [cX ++ [s₁,k₁,k₂]]

/-- **The region written by the fold contracts to the same row** (Lemma 14.11): the row `[s₁, orv]` of the disk reading
the outer ribbon, the COPY node `[x₂, X₁]`, the decoder `[p orv, d₀]`, the corner `[p d₀, k₁, h₀]` of the decoder and
the bare corner `[p x₂, p h₀, k₂]` contract along the vacuum ribbon, the leg of the decoder, the new host ribbon and the
leg `ℓ₂` to the row `X₁ ++ [s₁, k₁, k₂]`. -/
theorem petalFoldNew_steps (orv s₁ x₂ d₀ h₀ k₁ k₂ : α) (cX : List α) :
    LabelSteps p [[s₁,orv],x₂ :: cX,[p orv,d₀],[p d₀,k₁,h₀],[p x₂,p h₀,k₂]] [cX ++ [s₁,k₁,k₂]] := by
  -- the vacuum ribbon
  refine .rotate _ [orv,s₁] _ _ ⟨1,rfl⟩ ?_
  refine .perm _ ([orv,s₁] :: [p orv,d₀] :: (x₂ :: cX) :: [[p d₀,k₁,h₀],[p x₂,p h₀,k₂]]) _
    (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
  refine .contract orv [s₁] [d₀] _ _ ?_
  -- the leg of the decoder
  refine .rotate _ [d₀,s₁] _ _ ⟨1,rfl⟩ ?_
  refine .perm _ ([d₀,s₁] :: [p d₀,k₁,h₀] :: (x₂ :: cX) :: [[p x₂,p h₀,k₂]]) _
    (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
  refine .contract d₀ [s₁] [k₁,h₀] _ _ ?_
  -- the new host ribbon
  refine .rotate _ [h₀,s₁,k₁] _ _ ⟨2,rfl⟩ ?_
  refine .perm _ ([p x₂,p h₀,k₂] :: [h₀,s₁,k₁] :: [x₂ :: cX]) _
    ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)) ?_
  refine .rotate _ [p h₀,k₂,p x₂] _ _ ⟨1,rfl⟩ ?_
  refine .perm _ ([h₀,s₁,k₁] :: [p h₀,k₂,p x₂] :: [x₂ :: cX]) _ (List.Perm.swap _ _ _) ?_
  refine .contract h₀ [s₁,k₁] [k₂,p x₂] _ _ ?_
  -- the leg `ℓ₂`
  refine .rotate _ [p x₂,s₁,k₁,k₂] _ _ ⟨3,rfl⟩ ?_
  refine .perm _ ((x₂ :: cX) :: [[p x₂,s₁,k₁,k₂]]) _ (List.Perm.swap _ _ _) ?_
  refine .contract x₂ cX [s₁,k₁,k₂] [] _ ?_
  simpa using LabelSteps.refl (p := p) [cX ++ [s₁,k₁,k₂]]

/-- **The region of a loop around a transparent interior contracts to its boundary row** (Section 14): the
row `[ou]` of the disk, the COPY node `[p y, x₂, X₁, xla]` of the hub and the loop strip `[p xla, s₁, y, p ou]` contract
along the loop ribbon, the leg `la` and the loop leg `ℓ₁` (a loop) to the row `x₂ :: X₁ ++ [s₁]`. -/
theorem petalClearOld_steps (ou y x₂ xla s₁ : α) (cX : List α) :
    LabelSteps p [[ou],p y :: x₂ :: (cX ++ [xla]),[p xla,s₁,y,p ou]] [x₂ :: (cX ++ [s₁])] := by
  -- the loop ribbon
  refine .perm _ ([p xla,s₁,y,p ou] :: [ou] :: [p y :: x₂ :: (cX ++ [xla])]) _
    ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)) ?_
  refine .rotate _ [p ou,p xla,s₁,y] _ _ ⟨3,rfl⟩ ?_
  refine .perm _ ([ou] :: [p ou,p xla,s₁,y] :: [p y :: x₂ :: (cX ++ [xla])]) _ (List.Perm.swap _ _ _) ?_
  refine .contract ou [] [p xla,s₁,y] _ _ ?_
  -- the leg `la`
  refine .perm _ ((p y :: x₂ :: (cX ++ [xla])) :: [[p xla,s₁,y]]) _ (List.Perm.swap _ _ _) ?_
  refine .rotate _ (xla :: p y :: x₂ :: cX) _ _ ?_ ?_
  · have := List.isRotated_append (l := p y :: x₂ :: cX) (l' := [xla])
    simpa using this
  refine .contract xla (p y :: x₂ :: cX) [s₁,y] _ _ ?_
  -- the loop leg `ℓ₁`
  refine .rotate _ (y :: p y :: (x₂ :: (cX ++ [s₁]))) _ _ ?_ ?_
  · have := List.isRotated_append (l := p y :: x₂ :: (cX ++ [s₁])) (l' := [y])
    simpa using this
  exact .loop y (x₂ :: (cX ++ [s₁])) _ _ (.refl _)

end Steps

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The names of the labels of a list of nodes are the ports of the nodes. -/
theorem names_flatten {labO : List (List (ℕ × Bool))} {O : List MacroVertex}
    (hO : labO.map (List.map Prod.fst) = O.map (fun v => v.2.map Prod.fst)) :
    labO.flatten.map Prod.fst = portList O := by
  rw [List.map_flatten,hO]
  simp [portList,List.flatMap]

/-- **The fold of the petal keeps the drawing plane** (Lemmas 14.11 and 14.23): the hub COPY node reads the two ends
of the loop next to each other (`X₂ = []`), and the interior is a disk on the loop ribbon `u` and the vacuum ribbon
`r`. -/
theorem petalFold_isPlanar (m : Macro) (wf : m.WellFormed) (s : Bool) (X : T.FoldedExtraction)
    (ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h : ℕ) (X₁ IO : List ℕ) (O Z : List MacroVertex)
    (hn : m.2.2.Perm (T.foldRegion s ω ℓ₁ ℓ₂ la u vo r a b X₁ [] O ++ Z))
    (distinct : [ℓ₁,la,r,u,ℓd,h,rs,vo,ℓ₂,a,b].Nodup)
    (apart : ∀ e ∈ X₁, e ∉ [ℓ₁,la,r,u,ℓd,h,rs] ∧ e ∉ IO)
    (ioApart : ∀ e ∈ IO, e ∉ [ℓ₁,la,r,u,ℓd,h,rs,vo,ℓ₂,a,b])
    (oPorts : (portList O).Perm (IO ++ (IO ++ [u,r])))
    (freshOut : ∀ e ∈ [rs,ℓd,h], e ∉ m.2.1.map Prod.fst)
    (disk : DiskOn O [u,r]) (planar : m.toMap.IsPlanar) :
    (T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ [] IO O).toMap.IsPlanar := by
  have nodes := T.petalFold_nodes m wf s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ [] IO O Z hn distinct
    (by simpa using apart) ioApart oPorts freshOut
  have sub : (T.foldRegion s ω ℓ₁ ℓ₂ la u vo r a b X₁ [] O).Subperm m.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have uIO : u ∉ IO := fun h' => ioApart u h' (by simp)
  have ur : u ≠ r := fun e => by simp [e] at distinct
  have ℓdh : ℓd ≠ h := fun e => by simp [e] at distinct
  have countU : (portList O).count u = 1 := by
    rw [List.perm_iff_count.mp oPorts u]
    simp [List.count_append,List.count_eq_zero_of_not_mem uIO,ur]
  have ℓdN : ℓd ∉ m.2.1.map Prod.fst := freshOut ℓd (by simp)
  have hN : h ∉ m.2.1.map Prod.fst := freshOut h (by simp)
  refine Macro.isPlanar_of_regionSteps m _ wf _ _ Z hn (nodes.trans List.perm_append_comm) ?_ planar
  intro labR labX hR hX nd mate
  -- the names of all labels are ribbons of the drawing
  have nameIn : ∀ y ∈ (labR ++ labX).flatten, y.1 ∈ m.2.1.map Prod.fst := by
    intro y hy
    have hy' : y.1 ∈ ((labR ++ labX).map (List.map Prod.fst)).flatten := by
      rw [← List.map_flatten]; exact List.mem_map_of_mem hy
    rw [List.map_append,hR,hX,← List.map_append] at hy'
    obtain ⟨l,hl,hyl⟩ := List.mem_flatten.mp hy'
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    obtain ⟨q,hq,e⟩ := List.mem_map.mp hyl
    rw [← e]
    exact wf.ports v (hn.symm.subset hv) q hq
  -- the rows of the region
  have hR₁ : labR.map (List.map Prod.fst) =
      [ℓ₁ :: ℓ₂ :: (X₁ ++ [la]),[r],[ℓ₂,a,b],[la,vo,ℓ₁,u]] ++ O.map (fun v => v.2.map Prod.fst) := by
    rw [hR]; simp [foldRegion,copyNode,vacuumNode,cornerNode,stripNode,Function.comp_def]
  obtain ⟨lab₄,labO,rfl,h₄,hO⟩ := List.map_eq_append_iff.mp hR₁
  obtain ⟨c,l₁,rfl,hc,hl₁⟩ := List.map_eq_cons_iff.mp h₄
  obtain ⟨v,l₂,rfl,hv,hl₂⟩ := List.map_eq_cons_iff.mp hl₁
  obtain ⟨k,l₃,rfl,hk,hl₃⟩ := List.map_eq_cons_iff.mp hl₂
  obtain ⟨st,l₄,rfl,hst,hl₄⟩ := List.map_eq_cons_iff.mp hl₃
  obtain rfl : l₄ = [] := List.map_eq_nil_iff.mp hl₄
  obtain ⟨x₁,c₁,rfl,hx₁,hc₁⟩ := List.map_eq_cons_iff.mp hc
  obtain ⟨x₂,c₂,rfl,hx₂,hc₂⟩ := List.map_eq_cons_iff.mp hc₁
  obtain ⟨cX,cL,rfl,hcX,hc_l⟩ := List.map_eq_append_iff.mp hc₂
  obtain ⟨xla,cL',rfl,hxla,hcL'⟩ := List.map_eq_cons_iff.mp hc_l
  obtain rfl : cL' = [] := List.map_eq_nil_iff.mp hcL'
  obtain ⟨v₀,v',rfl,hv₀,hv'⟩ := List.map_eq_cons_iff.mp hv
  obtain rfl : v' = [] := List.map_eq_nil_iff.mp hv'
  obtain ⟨k₀,k₁,k₂,rfl,hk₀,hk₁,hk₂⟩ := three_of_map_fst hk
  obtain ⟨s₀,s₁,s₂,s₃,rfl,hs₀,hs₁,hs₂,hs₃⟩ := four_of_map_fst hst
  -- the labels without repetitions
  have flat : ([x₁ :: x₂ :: (cX ++ [xla]),[v₀],[k₀,k₁,k₂],[s₀,s₁,s₂,s₃]] ++ labO ++ labX).flatten =
      x₁ :: x₂ :: (cX ++ (xla :: v₀ :: k₀ :: k₁ :: k₂ :: s₀ :: s₁ :: s₂ :: s₃ :: (labO.flatten ++ labX.flatten))) := by
    simp [List.flatten_append]
  have nd₀ := nd
  rw [flat] at nd₀
  have nd₁ := (List.nodup_cons.mp nd₀)
  have nd₂ := (List.nodup_cons.mp nd₁.2)
  have nd₃ := (List.nodup_append.mp nd₂.2).2.1
  have ndO : labO.flatten.Nodup := by
    have := nd₃
    simp only [List.nodup_cons] at this
    exact (List.nodup_append.mp this.2.2.2.2.2.2.2.2.2).1
  -- the disk
  obtain ⟨BO,hBO,BOsub,stepsO⟩ := disk labO hO ndO
  obtain ⟨ou,orv,rfl,hou,hor⟩ := two_of_map_fst hBO
  have ouMem : ou ∈ labO.flatten := BOsub ou (by simp)
  have orMem : orv ∈ labO.flatten := BOsub orv (by simp)
  -- the two ends of the ribbons of the region
  have e₁ : x₁ = flipEnd' s₂ := eq_flipEnd'_of_name (by rw [hx₁,hs₂]) fun e => nd₁.1 (by rw [e]; simp)
  have e₂ : k₀ = flipEnd' x₂ := eq_flipEnd'_of_name (by rw [hk₀,hx₂]) fun e => nd₂.1 (by rw [← e]; simp)
  have e₃ : s₀ = flipEnd' xla := eq_flipEnd'_of_name (by rw [hs₀,hxla]) fun e => by
    have := (List.nodup_cons.mp nd₃).1
    exact this (by rw [← e]; simp)
  have ndV : (v₀ :: k₀ :: k₁ :: k₂ :: s₀ :: s₁ :: s₂ :: s₃ :: (labO.flatten ++ labX.flatten)).Nodup :=
    (List.nodup_cons.mp nd₃).2
  have e₄ : v₀ = flipEnd' orv := eq_flipEnd'_of_name (by rw [hv₀,hor]) fun e => by
    have := (List.nodup_cons.mp ndV).1
    exact this (by rw [e]; simp [orMem])
  have ndS : (s₃ :: (labO.flatten ++ labX.flatten)).Nodup := by
    have := ndV
    simp only [List.nodup_cons] at this
    exact List.nodup_cons.mpr ⟨this.2.2.2.2.2.2.2.1,this.2.2.2.2.2.2.2.2⟩
  have e₅ : s₃ = flipEnd' ou := eq_flipEnd'_of_name (by rw [hs₃,hou]) fun e => by
    have := (List.nodup_cons.mp ndS).1
    exact this (by rw [e]; simp [ouMem])
  subst e₁ e₂ e₃ e₄ e₅
  -- the only label of the disk on the loop ribbon
  have countO : (labO.flatten.map Prod.fst).count ou.1 = 1 := by rw [names_flatten hO,hou]; exact countU
  have onlyU : ∀ z ∈ labO.flatten, z ≠ ou → z.1 ≠ u := fun z hz hne e =>
    hne (eq_of_name_once ndO hz ouMem (by rw [e,hou]) (by rw [e,← hou]; exact countO)).symm.symm
  set g := renameLabel u vo (xor ou.2 s₁.2) with hg
  have gou : g ou = s₁ := renameLabel_self u vo ou s₁ hou hs₁
  have gor : g orv = orv := renameLabel_off u vo _ orv (by rw [hor]; exact Ne.symm ur)
  set E := labO.flatten.erase ou with hE
  have permO : labO.flatten.Perm (ou :: E) := List.perm_cons_erase ouMem
  have fixE : E.map g = E := by
    conv_rhs => rw [← List.map_id E]
    refine List.map_congr_left fun z hz => ?_
    obtain ⟨hne,hmem⟩ := (List.Nodup.mem_erase_iff ndO).mp hz
    exact renameLabel_off u vo _ z (onlyU z hmem hne)
  -- the labels of the written region
  set d₀ : ℕ × Bool := (ℓd,false) with hd₀
  set h₀ : ℕ × Bool := (h,false) with hh₀
  set labO' := labO.map (List.map g) with hlabO'
  set rest' : List (List (ℕ × Bool)) :=
    [x₂ :: cX,[flipEnd' orv,d₀],[flipEnd' d₀,k₁,h₀],[flipEnd' x₂,flipEnd' h₀,k₂]] with hrest'
  have permO' : labO'.flatten.Perm (s₁ :: E) := by
    rw [hlabO',← List.map_flatten]
    have := permO.map g
    rwa [List.map_cons,gou,fixE] at this
  set Common := x₂ :: (cX ++ [flipEnd' orv,flipEnd' x₂,k₁,k₂,s₁] ++ E) with hCommon
  have pR : ([flipEnd' s₂ :: x₂ :: (cX ++ [xla]),[flipEnd' orv],[flipEnd' x₂,k₁,k₂],
      [flipEnd' xla,s₁,s₂,flipEnd' ou]] ++ labO).flatten.Perm
      (Common ++ [flipEnd' s₂,xla,flipEnd' xla,s₂,flipEnd' ou,ou]) := by
    rw [List.perm_iff_count]; intro z
    have := permO.count_eq z
    simp only [hCommon,List.flatten_append,List.flatten_cons,List.flatten_nil,List.count_append,List.count_cons,
      List.count_nil,List.append_nil,List.cons_append,List.nil_append] at this ⊢
    omega
  have pR' : (labO' ++ rest').flatten.Perm (Common ++ [d₀,flipEnd' d₀,h₀,flipEnd' h₀]) := by
    rw [List.perm_iff_count]; intro z
    have := permO'.count_eq z
    simp only [hCommon,hrest',List.flatten_append,List.flatten_cons,List.flatten_nil,List.count_append,
      List.count_cons,List.count_nil,List.append_nil,List.cons_append,List.nil_append] at this ⊢
    omega
  obtain ⟨nd',mate'⟩ := regionLabels_ok _ (labO' ++ rest') labX Common _ _ pR pR' nd mate
    (fun z hz => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [flipEnd'_flipEnd'])
    (fun z hz => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl <;> simp [flipEnd'_flipEnd'])
    (by simp [hd₀,hh₀,flipEnd',ℓdh])
    (fun z hz y hy e => by
      have yN := nameIn y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ℓdN (by rw [show ℓd = y.1 from e]; exact yN)
      · exact ℓdN (by rw [show ℓd = y.1 from e]; exact yN)
      · exact hN (by rw [show h = y.1 from e]; exact yN)
      · exact hN (by rw [show h = y.1 from e]; exact yN))
  refine ⟨labO' ++ rest',cX ++ [s₁,k₁,k₂],?_,nd',mate',?_,?_⟩
  · -- the names of the written region
    have e₁ : (O.map (renameNode (loopRename u vo))).map (fun v => v.2.map Prod.fst) =
        (O.map (fun v => v.2.map Prod.fst)).map (List.map (loopRename u vo)) := by
      simp [renameNode,List.map_map,Function.comp_def]
    have e₂ : labO'.map (List.map Prod.fst) = (labO.map (List.map Prod.fst)).map (List.map (loopRename u vo)) := by
      simp only [hlabO',List.map_map]
      refine List.map_congr_left fun l _ => ?_
      simp only [Function.comp_apply,List.map_map]
      refine List.map_congr_left fun z _ => ?_
      simp only [Function.comp_apply,hg]
      exact renameLabel_fst u vo _ z
    have e₃ : rest'.map (List.map Prod.fst) =
        [copyNode T.L (ℓ₂ :: (X₁ ++ [])),decoderNode (X.vacDecoder ω) r ℓd,cornerNode (T.L.corner s) ℓd a h,
          cornerNode (T.L.corner s) ℓ₂ h b].map (fun v => v.2.map Prod.fst) := by
      simp [hrest',hd₀,hh₀,flipEnd',copyNode,decoderNode,cornerNode,hx₂,hcX,hor,hk₁,hk₂,Function.comp_def]
    show (labO' ++ rest').map (List.map Prod.fst) =
      (O.map (renameNode (loopRename u vo)) ++ [copyNode T.L (ℓ₂ :: (X₁ ++ [])),decoderNode (X.vacDecoder ω) r ℓd,
        cornerNode (T.L.corner s) ℓd a h,cornerNode (T.L.corner s) ℓ₂ h b]).map (fun v => v.2.map Prod.fst)
    rw [List.map_append,List.map_append,e₂,hO,← e₁,e₃]
  · -- the region of the fold contracts
    refine .perm _ (labO ++ [flipEnd' s₂ :: x₂ :: (cX ++ [xla]),[flipEnd' orv],[flipEnd' x₂,k₁,k₂],
      [flipEnd' xla,s₁,s₂,flipEnd' ou]]) _ List.perm_append_comm ?_
    exact (stepsO.append_rows _).trans (petalFoldOld_steps flipEnd' ou orv s₂ x₂ xla s₁ k₁ k₂ cX)
  · -- the written region contracts
    have stepsO' := stepsO.relabel g (fun z => renameLabel_flip u vo _ z)
    simp only [List.map_cons,List.map_nil,gou,gor] at stepsO'
    exact (stepsO'.append_rows rest').trans (petalFoldNew_steps flipEnd' orv s₁ x₂ d₀ h₀ k₁ k₂ cX)

/-- **The loop around a transparent interior leaves the drawing plane** (Section 14): the hub COPY
node reads the two ends of the loop next to each other (`X₂ = []`), and the interior is a disk on the loop ribbon `u`;
the boundary row of the region splits into the row of the COPY node and the row of the interior. -/
theorem petalClear_isPlanar (m : Macro) (wf : m.WellFormed) (s : Bool) (ℓ₁ ℓ₂ la u vo : ℕ) (X₁ IO : List ℕ)
    (O Z : List MacroVertex)
    (hn : m.2.2.Perm (T.clearRegion s ℓ₁ ℓ₂ la u vo X₁ [] O ++ Z))
    (ioApart : ∀ e ∈ IO, e ∉ [ℓ₁,la,u,vo,ℓ₂])
    (oPorts : (portList O).Perm (IO ++ (IO ++ [u])))
    (disk : DiskOn O [u]) (planar : m.toMap.IsPlanar) :
    (T.petalClear m s ℓ₁ ℓ₂ la u vo X₁ [] IO O).toMap.IsPlanar := by
  have nodes := Macro.replaceRegion_nodes m (T.clearRegion s ℓ₁ ℓ₂ la u vo X₁ [] O) (T.clearOut ℓ₂ u vo X₁ [] O)
    ([ℓ₁,la] ++ ([u] ++ IO)) (IO.map fun e => (e,m.address e)) Z hn
  have uIO : u ∉ IO := fun h' => ioApart u h' (by simp)
  have countU : (portList O).count u = 1 := by
    rw [List.perm_iff_count.mp oPorts u]
    simp [List.count_append,List.count_eq_zero_of_not_mem uIO]
  refine Macro.isPlanar_of_regionSplit m _ wf _ _ Z hn (nodes.trans List.perm_append_comm) ?_ planar
  intro labR labX hR hX nd mate
  have hR₁ : labR.map (List.map Prod.fst) =
      [ℓ₁ :: ℓ₂ :: (X₁ ++ [la]),[la,vo,ℓ₁,u]] ++ O.map (fun v => v.2.map Prod.fst) := by
    rw [hR]; simp [clearRegion,copyNode,stripNode,Function.comp_def]
  obtain ⟨lab₂,labO,rfl,h₂,hO⟩ := List.map_eq_append_iff.mp hR₁
  obtain ⟨c,l₁,rfl,hc,hl₁⟩ := List.map_eq_cons_iff.mp h₂
  obtain ⟨st,l₂,rfl,hst,hl₂⟩ := List.map_eq_cons_iff.mp hl₁
  obtain rfl : l₂ = [] := List.map_eq_nil_iff.mp hl₂
  obtain ⟨x₁,c₁,rfl,hx₁,hc₁⟩ := List.map_eq_cons_iff.mp hc
  obtain ⟨x₂,c₂,rfl,hx₂,hc₂⟩ := List.map_eq_cons_iff.mp hc₁
  obtain ⟨cX,cL,rfl,hcX,hc_l⟩ := List.map_eq_append_iff.mp hc₂
  obtain ⟨xla,cL',rfl,hxla,hcL'⟩ := List.map_eq_cons_iff.mp hc_l
  obtain rfl : cL' = [] := List.map_eq_nil_iff.mp hcL'
  obtain ⟨s₀,s₁,s₂,s₃,rfl,hs₀,hs₁,hs₂,hs₃⟩ := four_of_map_fst hst
  have flat : ([x₁ :: x₂ :: (cX ++ [xla]),[s₀,s₁,s₂,s₃]] ++ labO ++ labX).flatten =
      x₁ :: x₂ :: (cX ++ (xla :: s₀ :: s₁ :: s₂ :: s₃ :: (labO.flatten ++ labX.flatten))) := by
    simp [List.flatten_append]
  have nd₀ := nd
  rw [flat] at nd₀
  have nd₁ := (List.nodup_cons.mp nd₀)
  have nd₂ := (List.nodup_cons.mp nd₁.2)
  have nd₃ := (List.nodup_append.mp nd₂.2).2.1
  have ndS : (s₃ :: (labO.flatten ++ labX.flatten)).Nodup := by
    have := nd₃
    simp only [List.nodup_cons] at this
    exact List.nodup_cons.mpr ⟨this.2.2.2.2.1,this.2.2.2.2.2⟩
  have ndO : labO.flatten.Nodup := (List.nodup_append.mp (List.nodup_cons.mp ndS).2).1
  obtain ⟨BO,hBO,BOsub,stepsO⟩ := disk labO hO ndO
  obtain ⟨ou,rfl,hou⟩ : ∃ ou : ℕ × Bool, BO = [ou] ∧ ou.1 = u := by
    match BO, hBO with
    | [ou], h => exact ⟨ou,rfl,by simpa using h⟩
  have ouMem : ou ∈ labO.flatten := BOsub ou (by simp)
  have e₁ : x₁ = flipEnd' s₂ := eq_flipEnd'_of_name (by rw [hx₁,hs₂]) fun e => nd₁.1 (by rw [e]; simp)
  have e₃ : s₀ = flipEnd' xla := eq_flipEnd'_of_name (by rw [hs₀,hxla]) fun e => by
    have := (List.nodup_cons.mp nd₃).1
    exact this (by rw [← e]; simp)
  have e₅ : s₃ = flipEnd' ou := eq_flipEnd'_of_name (by rw [hs₃,hou]) fun e => by
    have := (List.nodup_cons.mp ndS).1
    exact this (by rw [e]; simp [ouMem])
  subst e₁ e₃ e₅
  have countO : (labO.flatten.map Prod.fst).count ou.1 = 1 := by rw [names_flatten hO,hou]; exact countU
  have onlyU : ∀ z ∈ labO.flatten, z ≠ ou → z.1 ≠ u := fun z hz hne e =>
    hne (eq_of_name_once ndO hz ouMem (by rw [e,hou]) (by rw [e,← hou]; exact countO)).symm.symm
  set g := renameLabel u vo (xor ou.2 s₁.2) with hg
  have gou : g ou = s₁ := renameLabel_self u vo ou s₁ hou hs₁
  set E := labO.flatten.erase ou with hE
  have permO : labO.flatten.Perm (ou :: E) := List.perm_cons_erase ouMem
  have fixE : E.map g = E := by
    conv_rhs => rw [← List.map_id E]
    refine List.map_congr_left fun z hz => ?_
    obtain ⟨hne,hmem⟩ := (List.Nodup.mem_erase_iff ndO).mp hz
    exact renameLabel_off u vo _ z (onlyU z hmem hne)
  set labO' := labO.map (List.map g) with hlabO'
  have permO' : labO'.flatten.Perm (s₁ :: E) := by
    rw [hlabO',← List.map_flatten]
    have := permO.map g
    rwa [List.map_cons,gou,fixE] at this
  set Common := x₂ :: (cX ++ [s₁] ++ E) with hCommon
  have pR : ([flipEnd' s₂ :: x₂ :: (cX ++ [xla]),[flipEnd' xla,s₁,s₂,flipEnd' ou]] ++ labO).flatten.Perm
      (Common ++ [flipEnd' s₂,xla,flipEnd' xla,s₂,flipEnd' ou,ou]) := by
    rw [List.perm_iff_count]; intro z
    have := permO.count_eq z
    simp only [hCommon,List.flatten_append,List.flatten_cons,List.flatten_nil,List.count_append,List.count_cons,
      List.count_nil,List.append_nil,List.cons_append,List.nil_append] at this ⊢
    omega
  have pR' : (labO' ++ [x₂ :: cX]).flatten.Perm (Common ++ []) := by
    rw [List.perm_iff_count]; intro z
    have := permO'.count_eq z
    simp only [hCommon,List.flatten_append,List.flatten_cons,List.flatten_nil,List.count_append,
      List.count_cons,List.count_nil,List.append_nil,List.cons_append,List.nil_append] at this ⊢
    omega
  obtain ⟨nd',mate'⟩ := regionLabels_ok _ (labO' ++ [x₂ :: cX]) labX Common _ [] pR pR' nd mate
    (fun z hz => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [flipEnd'_flipEnd'])
    (fun z hz => absurd hz List.not_mem_nil) List.nodup_nil (fun z hz => absurd hz List.not_mem_nil)
  refine ⟨labO' ++ [x₂ :: cX],x₂ :: cX,[s₁],?_,nd',mate',List.cons_ne_nil _ _,List.cons_ne_nil _ _,?_,?_⟩
  · have e₁ : (O.map (renameNode (loopRename u vo))).map (fun v => v.2.map Prod.fst) =
        (O.map (fun v => v.2.map Prod.fst)).map (List.map (loopRename u vo)) := by
      simp [renameNode,List.map_map,Function.comp_def]
    have e₂ : labO'.map (List.map Prod.fst) = (labO.map (List.map Prod.fst)).map (List.map (loopRename u vo)) := by
      simp only [hlabO',List.map_map]
      refine List.map_congr_left fun l _ => ?_
      simp only [Function.comp_apply,List.map_map]
      refine List.map_congr_left fun z _ => ?_
      simp only [Function.comp_apply,hg]
      exact renameLabel_fst u vo _ z
    have e₃ : [x₂ :: cX].map (List.map Prod.fst) = [copyNode T.L (ℓ₂ :: (X₁ ++ []))].map (fun v => v.2.map Prod.fst) := by
      simp [copyNode,hx₂,hcX,Function.comp_def]
    show (labO' ++ [x₂ :: cX]).map (List.map Prod.fst) =
      (O.map (renameNode (loopRename u vo)) ++ [copyNode T.L (ℓ₂ :: (X₁ ++ []))]).map (fun v => v.2.map Prod.fst)
    rw [List.map_append,List.map_append,e₂,hO,← e₁,e₃]
  · refine .perm _ (labO ++ [flipEnd' s₂ :: x₂ :: (cX ++ [xla]),[flipEnd' xla,s₁,s₂,flipEnd' ou]]) _
      List.perm_append_comm ?_
    exact (stepsO.append_rows _).trans (by simpa using petalClearOld_steps flipEnd' ou s₂ x₂ xla s₁ cX)
  · have stepsO' := stepsO.relabel g (fun z => renameLabel_flip u vo _ z)
    simp only [List.map_cons,List.map_nil,gou] at stepsO'
    exact (stepsO'.append_rows [x₂ :: cX]).trans (.perm _ _ _ (List.Perm.swap _ _ _) (.refl _))

end ReplayTable

end SymPlGH.Record.Direct
