module

public import SymPlGH.Decision.Even.Open.StateWBClear

/-!
# The two bigon vertices cleared one after the other (proof of Theorem 14.10, `Clearing`)

The cleared state of a white bigon makes the root trees of both vertices bare before it moves the grafts of either
into the host. Making the root tree of one vertex bare and moving the grafts of the other vertex commute
(`graftOutNext_bigonRootNext_comm`): they change disjoint records, the white corners of disjoint vertices and the
fringes of an edge whose entry keeps its legs, so the readings seen by the cups of the bare root tree are the same in
both orders. The new white corners of a bare root tree are determined by its contour (`distrib_unique`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The split of a list without repetition at a member** is the one given. -/
theorem listSplit_eq {α : Type} {l A B : List α} {a : α} (hnd : l.Nodup) (h : l = A ++ a :: B) :
    listSplit l a = (A, B) := by
  have hmem : a ∈ l := by rw [h]; exact List.mem_append_right _ List.mem_cons_self
  have hs := listSplit_spec hmem
  have hnd' := hnd
  rw [h] at hnd
  rw [hs] at hnd'
  have h₁ : a ∉ A := fun ha => (List.nodup_append.mp hnd).2.2 a ha a List.mem_cons_self rfl
  have h₂ : a ∉ (listSplit l a).1 := fun ha => (List.nodup_append.mp hnd').2.2 a ha a List.mem_cons_self rfl
  obtain ⟨e₁, e₂⟩ := split_unique (hs.symm.trans h) h₂ h₁
  exact Prod.ext e₁ e₂

/-- **Replacing a member of a list without repetition** at its split is replacing it everywhere. -/
theorem listSplit_replace {α : Type} [DecidableEq α] {l : List α} {a : α} (hnd : l.Nodup) (ha : a ∈ l) (b : α) :
    (listSplit l a).1 ++ b :: (listSplit l a).2 = l.map fun v => if v = a then b else v := by
  obtain ⟨A, B, h⟩ := List.append_of_mem ha
  rw [listSplit_eq hnd h, h]
  rw [h] at hnd
  have h₁ : a ∉ A := fun h' => (List.nodup_append.mp hnd).2.2 a h' a List.mem_cons_self rfl
  have h₂ : a ∉ B := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  simp only [List.map_append, List.map_cons, ite_true]
  have k₁ : A.map (fun v => if v = a then b else v) = A := by
    conv_rhs => rw [← List.map_id A]
    exact List.map_congr_left fun v hv => if_neg fun (e : v = a) => h₁ (e ▸ hv)
  have k₂ : B.map (fun v => if v = a then b else v) = B := by
    conv_rhs => rw [← List.map_id B]
    exact List.map_congr_left fun v hv => if_neg fun (e : v = a) => h₂ (e ▸ hv)
  rw [k₁, k₂]

/-- An item of a contour with cups inserted is an item of the old contour or a leg. -/
theorem CupsIn.mem_old_or_leg : ∀ {o n : List Item} {c : List (List ℕ × List ℕ)}, CupsIn o n c →
    ∀ x ∈ n, x ∈ o ∨ ∃ m, x = Sum.inl m
  | _, _, _, .nil, x, hx => absurd hx List.not_mem_nil
  | _, _, _, .item y h, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl List.mem_cons_self
    · rcases h.mem_old_or_leg x hx with h' | h'
      · exact Or.inl (List.mem_cons_of_mem _ h')
      · exact Or.inr h'
  | _, _, _, .cup yf ys h, x, hx => by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨m, -, rfl⟩ := List.mem_map.mp hx
      exact Or.inr ⟨m, rfl⟩
    · exact h.mem_old_or_leg x hx

omit [Fintype D] [DecidableEq D] in
/-- **The white corners of an alternating contour are determined by the contour**, when its black corners are single
leaves that the white corners do not hold. -/
theorem distrib_unique {black : D → Bool} {f g : D → List Item} :
    ∀ (ds : List D), ds.Nodup → AltDarts black ds →
      (∀ x ∈ ds, black x = true → f x = g x ∧ ∃ c, f x = [Sum.inr c] ∧
        ∀ y ∈ ds, black y = false → Sum.inr c ∉ f y ∧ Sum.inr c ∉ g y) →
      (ds.map f).flatten = (ds.map g).flatten → ∀ x ∈ ds, f x = g x
  | [], _, h, _, _, _, _ => absurd h id
  | [w], _, _, _, he, x, hx => by
    rw [List.mem_singleton.mp hx]
    simpa using he
  | w :: b :: rest, hnd, ⟨hw, hb, halt⟩, hsep, he, x, hx => by
    obtain ⟨hfg, c, hc, hns⟩ := hsep b (List.mem_cons_of_mem _ List.mem_cons_self) hb
    obtain ⟨h₁, h₂⟩ := hns w List.mem_cons_self hw
    have he' : f w ++ Sum.inr c :: (rest.map f).flatten = g w ++ Sum.inr c :: (rest.map g).flatten := by
      have := he
      simp only [List.map_cons, List.flatten_cons, ← hfg, hc] at this
      simpa using this
    obtain ⟨e₁, e₂⟩ := split_unique he' h₁ h₂
    rcases List.mem_cons.mp hx with rfl | hx
    · exact e₁
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hfg
    have hnd' : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
    refine distrib_unique rest hnd' halt (fun y hy hby => ?_) e₂ x hx
    obtain ⟨h₃, c', h₄, h₅⟩ := hsep y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)) hby
    exact ⟨h₃, c', h₄, fun z hz hbz => h₅ z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)) hbz⟩

section Comm

/-- Two states with the same fields are equal. -/
theorem OState.ext_fields {s t : OState D} (hb : s.base = t.base) (hv : s.verts = t.verts) (hbl : s.blacks = t.blacks)
    (hw : s.whites = t.whites) (hp : s.pieces = t.pieces) (ho : s.outerMap = t.outerMap) (hc : s.cname = t.cname)
    (hs : s.seg = t.seg) (hf : s.fringes = t.fringes) (hl : s.ltr = t.ltr) (hlg : s.legs = t.legs)
    (hco : s.corners = t.corners) : s = t := by
  cases s; cases t
  simp only [OState.base, Sigma.mk.injEq] at hb
  obtain ⟨rfl, hC⟩ := hb
  cases hC
  simp_all

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

include Kt letters decs PM in
theorem StateInv.verts_nodup' {st : OState D} (inv : StateInv Kt letters decs PM st) : st.verts.Nodup := by
  have h := inv.records.vertNodup
  have hp := (List.nodup_flatMap.mp h).2
  have h' : (st.verts.map fun v => (v.root, v.ds)).Nodup := hp.imp fun {a b} hab e => by
    subst e; exact hab List.mem_cons_self List.mem_cons_self
  exact h'.of_map _

open Classical in
theorem outerReading_of_deco {s t : OState D} (hd : s.deco = t.deco) (hp : s.pieces = t.pieces) :
    s.frame.outerReading = t.frame.outerReading := by
  have e₁ : s.frame.dc = t.frame.dc := hd
  have e₂ : s.frame.pieces = t.frame.pieces := hp
  unfold Frame.outerReading
  rw [e₁, e₂]

open Classical in
/-- **Making the root tree of one vertex bare and moving the grafts of another commute.** -/
theorem graftOutNext_bigonRootNext_comm {Y : OState D} (inv : StateInv Kt letters decs PM Y) {x y : D}
    {dsx dsy : List D} {gs rest : List CTree} {Ty : CTree} {blk : StripStack → List ℕ → List (List ℕ × List ℕ)}
    (hx : (⟨x, dsx, .copy (CForest.ofList (gs ++ rest))⟩ : VRec D) ∈ Y.verts)
    (hy : (⟨y, dsy, Ty⟩ : VRec D) ∈ Y.verts) (hxy : x ≠ y) (hleaf : ∀ g ∈ gs, g.leaves = [])
    (hb : BlockFresh Y.ltr Y.rootBareAvoid blk)
    (hb' : BlockFresh Y.ltr (Y.graftOutNext x dsx gs rest).rootBareAvoid blk) :
    (Y.bigonRootNext y dsy Ty blk).graftOutNext x dsx gs rest =
      (Y.graftOutNext x dsx gs rest).bigonRootNext y dsy Ty blk := by
  set vx : VRec D := ⟨x, dsx, .copy (CForest.ofList (gs ++ rest))⟩ with hvx
  set vy : VRec D := ⟨y, dsy, Ty⟩ with hvy
  set T' : CTree := .copy (CForest.ofList (Ty.pushNF blk [] []).1) with hT'
  set cups := cupPairs (Ty.pushNF blk [] []).2 with hcups
  set vx' : VRec D := ⟨x, dsx, .copy (CForest.ofList rest)⟩ with hvx'
  set vy' : VRec D := ⟨y, dsy, T'⟩ with hvy'
  set Z := Y.bigonRootNext y dsy Ty blk with hZ
  set G := Y.graftOutNext x dsx gs rest with hG
  have hndY := StateInv.verts_nodup' inv
  have hne : vx ≠ vy := fun e => hxy (congrArg VRec.root e)
  -- the bare root tree first
  obtain ⟨-, -, dZ, -⟩ := inv.rootBareNext_data hb (listSplit_spec hy)
  have invZ : StateInv Kt letters decs PM Z := inv.vertCups dZ
  have hZv : Z.verts = Y.verts.map fun v => if v = vy then vy' else v := listSplit_replace hndY hy vy'
  have hxZ : vx ∈ Z.verts := by
    rw [hZv]; exact List.mem_map.mpr ⟨vx, hx, if_neg hne⟩
  have gdZ : GraftData Z (listSplit Z.verts vx).1 (listSplit Z.verts vx).2 x dsx gs rest :=
    ⟨listSplit_spec hxZ, hleaf⟩
  -- the grafts first
  have gdY : GraftData Y (listSplit Y.verts vx).1 (listSplit Y.verts vx).2 x dsx gs rest := ⟨listSplit_spec hx, hleaf⟩
  have invG : StateInv Kt letters decs PM G := inv.graftOut gdY
  have hGv : G.verts = Y.verts.map fun v => if v = vx then vx' else v := listSplit_replace hndY hx vx'
  have hyG : vy ∈ G.verts := by
    rw [hGv]; exact List.mem_map.mpr ⟨vy, hy, if_neg (Ne.symm hne)⟩
  obtain ⟨-, -, dG, -⟩ := invG.rootBareNext_data hb' (listSplit_spec hyG)
  -- the corner after the root of `x` is white, off the vertex of `y`
  obtain ⟨dsx', hdsx, hwx, -⟩ := gdY.ds_head inv
  have hwy : Y.S.left⁻¹ x ∉ dsy := by
    intro h
    have hyp : vy ∈ (listSplit Y.verts vx).1 ++ (listSplit Y.verts vx).2 :=
      mem_of_mem_split (by rw [← listSplit_spec hx]; exact hy) (Ne.symm hne)
    exact gdY.disjoint inv hyp (List.mem_cons_of_mem _ h)
      (List.mem_cons_of_mem _ (by rw [hdsx]; exact List.mem_cons_self))
  -- the new white corners agree
  set ciA := (Y.rootBareCorners dsy T' cups).1 with hciA
  set ciB := (G.rootBareCorners dsy T' cups).1 with hciB
  have hci : ∀ e, Y.black e = false → e ≠ Y.S.left⁻¹ x → ciA e = ciB e := by
    intro e he hex
    by_cases hed : e ∈ dsy
    · have hndy : dsy.Nodup := (List.nodup_cons.mp (inv.vert_nodup hy)).2
      refine distrib_unique (black := Y.black) dsy hndy (inv.alt_darts hy) (fun z _ hz => ?_)
        (dZ.contour.symm.trans dG.contour) e hed
      have hA : ciA z = Y.cornerItems z := (dZ.corners_off z (Or.inr hz)).1
      have hB : ciB z = G.cornerItems z := (dG.corners_off z (Or.inr hz)).1
      have hcz : Y.cornerItems z = [Sum.inr (Y.cname z)] := by simp [OState.cornerItems, hz]
      refine ⟨by rw [hA, hB, hcz]; simp [OState.cornerItems, show G.black z = true from hz]; rfl,
        Y.cname z, by rw [hA, hcz], fun w hw hbw => ⟨fun h => ?_, fun h => ?_⟩⟩
      · rcases (dZ.corners_in w hw).mem_old_or_leg _ h with h' | ⟨m, hm⟩
        · simp only [OState.cornerItems, hbw] at h'
          rcases inv.seg_items w hbw _ h' with ⟨m, hm⟩ | hm | hm
          · exact absurd hm (by simp)
          · exact (inv.cname_mark z hz).1 (Sum.inr.inj hm)
          · exact (inv.cname_mark z hz).2 (Sum.inr.inj hm)
        · exact absurd hm (by simp)
      · rcases (dG.corners_in w hw).mem_old_or_leg _ h with h' | ⟨m, hm⟩
        · have hbw' : G.black w = false := hbw
          simp only [OState.cornerItems, hbw'] at h'
          rcases invG.seg_items w hbw' _ h' with ⟨m, hm⟩ | hm | hm
          · exact absurd hm (by simp)
          · exact (inv.cname_mark z hz).1 (Sum.inr.inj hm)
          · exact (inv.cname_mark z hz).2 (Sum.inr.inj hm)
        · exact absurd hm (by simp)
    · have hA : ciA e = Y.cornerItems e := (dZ.corners_off e (Or.inl hed)).1
      have hB : ciB e = G.cornerItems e := (dG.corners_off e (Or.inl hed)).1
      rw [hA, hB]
      have hbe : G.black e = false := he
      simp only [OState.cornerItems, he, hbe]
      show Y.seg e = Function.update Y.seg (Y.S.left⁻¹ x) _ e
      rw [Function.update_of_ne hex]
  -- the white corners
  have hseg : ((Z.graftOutNext x dsx gs rest).seg : D → List Item) =
      (G.vertCups (listSplit G.verts vy).1 (listSplit G.verts vy).2 y dsy T' ciB cups).seg := by
    funext e
    show Function.update Z.seg (Y.S.left⁻¹ x) ((Z.seg (Y.S.left⁻¹ x)).drop (gs.flatMap CTree.legs).length) e =
      if Y.black e then Function.update Y.seg (Y.S.left⁻¹ x)
        ((Y.seg (Y.S.left⁻¹ x)).drop (gs.flatMap CTree.legs).length) e else ciB e
    have hZs : ∀ e', Z.seg e' = if Y.black e' then Y.seg e' else ciA e' := fun _ => rfl
    have hAw : ciA (Y.S.left⁻¹ x) = Y.seg (Y.S.left⁻¹ x) := by
      rw [(dZ.corners_off _ (Or.inl hwy)).1]
      simp only [OState.cornerItems, hwx, Bool.false_eq_true, ite_false]
    have hBw : ciB (Y.S.left⁻¹ x) = G.seg (Y.S.left⁻¹ x) := by
      rw [(dG.corners_off _ (Or.inl hwy)).1]
      have hbw' : G.black (Y.S.left⁻¹ x) = false := hwx
      simp only [OState.cornerItems, hbw', Bool.false_eq_true, ite_false]
    by_cases hex : e = Y.S.left⁻¹ x
    · subst hex
      rw [Function.update_self, hZs, if_neg (by rw [hwx]; decide), hAw, if_neg (by rw [hwx]; decide), hBw]
      show _ = Function.update Y.seg (Y.S.left⁻¹ x) _ (Y.S.left⁻¹ x)
      rw [Function.update_self]
    · rw [Function.update_of_ne hex, hZs, Function.update_of_ne hex]
      cases hbe : Y.black e
      · simp only [Bool.false_eq_true, ite_false]
        exact hci e hbe hex
      · rfl
  have hfr : (Z.graftOutNext x dsx gs rest).fringes =
      (G.vertCups (listSplit G.verts vy).1 (listSplit G.verts vy).2 y dsy T' ciB cups).fringes := rfl
  have hdeco : (G.vertCups₁ (listSplit G.verts vy).1 (listSplit G.verts vy).2 y dsy T' ciB cups).deco =
      (Z.graftOutNext x dsx gs rest).deco := by
    unfold OState.deco
    have e₁ : (G.vertCups₁ (listSplit G.verts vy).1 (listSplit G.verts vy).2 y dsy T' ciB cups).seg =
        (Z.graftOutNext x dsx gs rest).seg := hseg.symm
    rw [e₁]
    rfl
  have hread : ∀ L, IsCycleList (facePerm Y.S) L →
      (G.vertCups₁ (listSplit G.verts vy).1 (listSplit G.verts vy).2 y dsy T' ciB cups).deco.reading L =
        (Y.vertCups₁ (listSplit Y.verts vy).1 (listSplit Y.verts vy).2 y dsy T' ciA cups).deco.reading L := by
    intro L hL
    rw [hdeco]
    exact gdZ.reading invZ hL
  have hout : (G.vertCups₁ (listSplit G.verts vy).1 (listSplit G.verts vy).2 y dsy T' ciB cups).frame.outerReading =
      (Y.vertCups₁ (listSplit Y.verts vy).1 (listSplit Y.verts vy).2 y dsy T' ciA cups).frame.outerReading := by
    rw [outerReading_of_deco hdeco rfl]
    exact (gdZ.outerReading invZ).trans (outerReading_of_deco rfl rfl)
  refine OState.ext_fields rfl ?_ rfl ?_ rfl ?_ rfl hseg hfr rfl rfl rfl
  · -- the records
    have hnZ := StateInv.verts_nodup' invZ
    have hnG := StateInv.verts_nodup' invG
    show (listSplit Z.verts vx).1 ++ vx' :: (listSplit Z.verts vx).2 =
      (listSplit G.verts vy).1 ++ vy' :: (listSplit G.verts vy).2
    rw [listSplit_replace hnZ hxZ vx', listSplit_replace hnG hyG vy', hZv, hGv, List.map_map, List.map_map]
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp_apply]
    have a1 : vy' ≠ vx := fun e => hxy (congrArg VRec.root e).symm
    have a2 : vx' ≠ vy := fun e => hxy (congrArg VRec.root e)
    by_cases h₁ : v = vy
    · subst h₁
      simp [a1, Ne.symm hne]
    · by_cases h₂ : v = vx
      · subst h₂
        simp [a2, hne]
      · simp [h₁, h₂]
  · -- the inner white faces
    show Y.whites.map (fun w => (⟨w.ds, insertCupsAt (orderCups (itemLegs
        ((Y.vertCups₁ (listSplit Y.verts vy).1 (listSplit Y.verts vy).2 y dsy T' ciA cups).deco.reading w.ds)) cups)
        (itemLegs ((Y.vertCups₁ (listSplit Y.verts vy).1 (listSplit Y.verts vy).2 y dsy T' ciA cups).deco.reading
          w.ds)) w.R⟩ : WRec D)) =
      Y.whites.map (fun w => (⟨w.ds, insertCupsAt (orderCups (itemLegs
        ((G.vertCups₁ (listSplit G.verts vy).1 (listSplit G.verts vy).2 y dsy T' ciB cups).deco.reading w.ds)) cups)
        (itemLegs ((G.vertCups₁ (listSplit G.verts vy).1 (listSplit G.verts vy).2 y dsy T' ciB cups).deco.reading
          w.ds)) w.R⟩ : WRec D))
    refine List.map_congr_left fun w hw => ?_
    rw [hread w.ds (inv.records.whiteCycle w.ds (List.mem_map_of_mem hw)).1]
  · -- the outer map
    show insertCupsAt (orderCups (itemLegs
        (Y.vertCups₁ (listSplit Y.verts vy).1 (listSplit Y.verts vy).2 y dsy T' ciA cups).frame.outerReading) cups)
        (itemLegs (Y.vertCups₁ (listSplit Y.verts vy).1 (listSplit Y.verts vy).2 y dsy T' ciA cups).frame.outerReading)
        Y.outerMap =
      insertCupsAt (orderCups (itemLegs
        (G.vertCups₁ (listSplit G.verts vy).1 (listSplit G.verts vy).2 y dsy T' ciB cups).frame.outerReading) cups)
        (itemLegs (G.vertCups₁ (listSplit G.verts vy).1 (listSplit G.verts vy).2 y dsy T' ciB cups).frame.outerReading)
        Y.outerMap
    rw [hout]

/-- **Fresh names for the gaps stay fresh** after the grafts of a vertex move into the host: the legs of the grafts
are legs of the state. -/
theorem blockFresh_graftOutNext {Y : OState D} (inv : StateInv Kt letters decs PM Y) {x : D} {dsx : List D}
    {gs rest : List CTree} (hx : (⟨x, dsx, .copy (CForest.ofList (gs ++ rest))⟩ : VRec D) ∈ Y.verts)
    {blk : StripStack → List ℕ → List (List ℕ × List ℕ)} (hb : BlockFresh Y.ltr Y.rootBareAvoid blk) :
    BlockFresh Y.ltr (Y.graftOutNext x dsx gs rest).rootBareAvoid blk := by
  intro ps u hu
  obtain ⟨h₁, h₂, h₃⟩ := hb ps u hu
  refine ⟨h₁, h₂, fun n hn => h₃ n ?_⟩
  have hleg : ∀ m ∈ gs.flatMap CTree.legs, m ∈ Y.legs := by
    intro m hm
    refine inv.tree_legs hx m ?_
    show m ∈ (CTree.copy (CForest.ofList (gs ++ rest))).legs
    simp only [CTree.legs, CForest.legs_ofList, List.flatMap_append]
    exact List.mem_append_left _ hm
  unfold OState.rootBareAvoid at hn ⊢
  rcases List.mem_append.mp hn with h | h
  · exact List.mem_append_left _ h
  · obtain ⟨e, -, he⟩ := List.mem_flatMap.mp h
    change n ∈ intervalLegs (Function.update Y.fringes (Y.S.right x)
      (Y.fringes (Y.S.right x) ++ gs.map fun g => (Y.C.shore x, g)) e) at he
    have hall : n ∈ intervalLegs (Y.fringes e) ∨ n ∈ gs.flatMap CTree.legs := by
      by_cases hex : e = Y.S.right x
      · subst hex
        rw [Function.update_self] at he
        unfold intervalLegs at he
        rw [List.flatMap_append, List.mem_append] at he
        rcases he with he | he
        · exact Or.inl he
        · right
          obtain ⟨f, hf, hnf⟩ := List.mem_flatMap.mp he
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
          exact List.mem_flatMap.mpr ⟨g, hg, hnf⟩
      · rw [Function.update_of_ne hex] at he
        exact Or.inl he
    rcases hall with h' | h'
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_univ e), h'⟩)
    · exact List.mem_append_left _ (hleg n h')

end Comm

end SymPlGH.Decision.Even.Open
