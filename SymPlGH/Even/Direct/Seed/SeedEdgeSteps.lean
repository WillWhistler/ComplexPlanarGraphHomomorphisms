module

public import SymPlGH.Even.Direct.Seed.SeedSiteRows

/-!
# The edge coupons of the seed close empty digons

Lemmas 14.23 and 14.13: after the gadgets are contracted, the row of a vertex lists
for every black dart in rotation order the host ribbon it reads, the host ribbon it writes and its
dropped letter (`SeedPlan.siteRow_rotated`). The coupon of an edge of `E_-` joins the dropped letter
after the black dart `b` (shore R) and after the black dart `p` (shore L). Contracting its half at
`p` brings the dropped letter of `b` next to the host ribbon read by the black dart after `p`; this
host ribbon is the one written after `b`, so the two form an empty digon between the rows of the
two ends, and the dropped letter is deleted (`SeedPlan.edge_step`). After all edges, the row of a
vertex lists the host ribbons read and written by its black darts (`SeedPlan.edges_steps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode

/-- Rotations are preserved by flat maps. -/
theorem isRotated_flatMap {α β : Type} {l l' : List α} (h : l.IsRotated l') (f : α → List β) :
    (l.flatMap f).IsRotated (l'.flatMap f) := by
  obtain ⟨n,rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod]
  conv_lhs => rw [← List.take_append_drop (n % l.length) l]
  rw [List.flatMap_append,List.flatMap_append]
  exact List.isRotated_append

/-- Rotating each row of a list of rows. -/
theorem LabelSteps.rotate_all {α : Type} [DecidableEq α] {p : α → α} :
    ∀ (rows rows' : List (List α)), List.Forall₂ List.IsRotated rows rows' → ∀ extra : List (List α),
      MapCode.LabelSteps p (rows ++ extra) (rows' ++ extra)
  | [], [], _, extra => .refl _
  | r :: rs, r' :: rs', h, extra => by
      obtain ⟨h1,h2⟩ := List.forall₂_cons.mp h
      refine .rotate r r' _ _ h1 ?_
      refine .perm _ (rs ++ (extra ++ [r'])) _ ?_ ?_
      · have := List.perm_append_comm (l₁ := [r']) (l₂ := rs ++ extra)
        simpa [List.append_assoc] using this
      refine (LabelSteps.rotate_all rs rs' h2 (extra ++ [r'])).trans ?_
      refine .perm _ (r' :: (rs' ++ extra)) _ ?_ (.refl _)
      have := List.perm_append_comm (l₁ := rs' ++ extra) (l₂ := [r'])
      simpa [List.append_assoc] using this

variable (nm : ℕ → ℕ → ℕ) (S : SeedPlan)

/-- The ports of the row of a vertex at a black dart: the host ribbon it reads, the host ribbon it
writes and, unless its dropped letter is already deleted (`d ∈ P`), the dropped letter. -/
def SeedPlan.seg (P : List ℕ) (d : ℕ) : List (ℕ × Bool) :=
  [(S.hin d,false),(S.hout nm d,true)] ++ if d ∈ P then [] else [(S.dropOf nm d,false)]

/-- The row of a vertex with black darts `ds`. -/
def SeedPlan.rowOf (P : List ℕ) (ds : List ℕ) : List (ℕ × Bool) := ds.flatMap (S.seg nm P)

/-- The row of a list of darts depends only on membership in the given sets. -/
theorem SeedPlan.rowOf_congr {P Q : List ℕ} {ds : List ℕ} (h : ∀ d ∈ ds, (d ∈ P ↔ d ∈ Q)) :
    S.rowOf nm P ds = S.rowOf nm Q ds := by
  unfold SeedPlan.rowOf
  refine List.flatMap_congr fun d hd => ?_
  simp only [SeedPlan.seg,h d hd]

/-- Rotating the darts rotates the row. -/
theorem SeedPlan.rowOf_rotated {P ds ds' : List ℕ} (h : ds.IsRotated ds') :
    (S.rowOf nm P ds).IsRotated (S.rowOf nm P ds') :=
  isRotated_flatMap h _

/-- **One edge of `E_-`**: the coupon on the dropped letters after `b` and after `p` is contracted
at `p` and deleted at `b` as one edge of an empty digon. -/
theorem SeedPlan.edge_step (P : List ℕ) (b p : ℕ) (m1 m2 ds1 ds2 : List ℕ) (h1 : ds1.IsRotated (b :: m1))
    (h2 : ds2.IsRotated (p :: m2)) (nd1 : (b :: m1).Nodup) (nd2 : (p :: m2).Nodup) (pm1 : p ∉ m1) (bm2 : b ∉ m2)
    (bP : b ∉ P) (pP : p ∉ P) (link : S.hin (m2.headD p) = S.hout nm b) (others : List (List (ℕ × Bool))) :
    LabelSteps flipEnd (S.rowOf nm P ds2 :: [(S.dropOf nm b,true),(S.dropOf nm p,true)] :: S.rowOf nm P ds1 :: others)
      (S.rowOf nm (b :: p :: P) ds2 :: S.rowOf nm (b :: p :: P) ds1 :: others) := by
  set P' := b :: p :: P
  set X1 := S.rowOf nm P m1
  set X2 := S.rowOf nm P m2
  have X1' : S.rowOf nm P' m1 = X1 := by
    refine S.rowOf_congr nm fun d hd => ?_
    have db : d ≠ b := fun e => (List.nodup_cons.mp nd1).1 (e ▸ hd)
    have dp : d ≠ p := fun e => pm1 (e ▸ hd)
    simp [P',db,dp]
  have X2' : S.rowOf nm P' m2 = X2 := by
    refine S.rowOf_congr nm fun d hd => ?_
    have db : d ≠ b := fun e => bm2 (e ▸ hd)
    have dp : d ≠ p := fun e => (List.nodup_cons.mp nd2).1 (e ▸ hd)
    simp [P',db,dp]
  have row1 : S.rowOf nm P (b :: m1) = [(S.hin b,false),(S.hout nm b,true),(S.dropOf nm b,false)] ++ X1 := by
    simp [SeedPlan.rowOf,SeedPlan.seg,bP,X1]
  have row2 : S.rowOf nm P (p :: m2) = [(S.hin p,false),(S.hout nm p,true),(S.dropOf nm p,false)] ++ X2 := by
    simp [SeedPlan.rowOf,SeedPlan.seg,pP,X2]
  have row1' : S.rowOf nm P' (b :: m1) = [(S.hin b,false),(S.hout nm b,true)] ++ X1 := by
    rw [← X1']; simp [SeedPlan.rowOf,SeedPlan.seg,P']
  have row2' : S.rowOf nm P' (p :: m2) = [(S.hin p,false),(S.hout nm p,true)] ++ X2 := by
    rw [← X2']; simp [SeedPlan.rowOf,SeedPlan.seg,P']
  -- the host ribbon read after `p`
  obtain ⟨L,hL⟩ : ∃ L, X2 ++ [(S.hin p,false),(S.hout nm p,true)] = (S.hin (m2.headD p),false) :: L := by
    cases m2 with
    | nil => exact ⟨[(S.hout nm p,true)],by simp [X2,SeedPlan.rowOf]⟩
    | cons q m =>
        exact ⟨_,by simp [X2,SeedPlan.rowOf,SeedPlan.seg]; rfl⟩
  set c := (S.hin (m2.headD p),false)
  -- the row of `p`, from its dropped letter
  refine .rotate _ ((S.dropOf nm p,false) :: c :: L) _ _ ?_ ?_
  · refine (S.rowOf_rotated nm h2).trans ?_
    rw [row2,← hL]
    have := List.isRotated_append (l := [(S.hin p,false),(S.hout nm p,true)]) (l' := (S.dropOf nm p,false) :: X2)
    simpa using this
  -- the coupon, from the end at `p`
  refine LabelSteps.rotate_second (row' := [(S.dropOf nm p,true),(S.dropOf nm b,true)]) (rotated_first _ _) ?_
  refine LabelSteps.contract (S.dropOf nm p,false) (c :: L) [(S.dropOf nm b,true)] _ _ ?_
  refine .rotate _ ((S.dropOf nm b,true) :: c :: L) _ _ (rotated_last _ _) ?_
  -- the row of `b`, from the host ribbon it writes
  refine LabelSteps.rotate_second (row' := (S.hout nm b,true) :: (S.dropOf nm b,false) :: (X1 ++ [(S.hin b,false)])) ?_ ?_
  · refine (S.rowOf_rotated nm h1).trans ?_
    rw [row1]
    have := rotated_first ((S.hout nm b,true) :: (S.dropOf nm b,false) :: X1) (S.hin b,false)
    simpa using this
  rw [← link]
  refine LabelSteps.digon (S.dropOf nm b,true) c L (X1 ++ [(S.hin b,false)]) _ _ ?_
  refine .rotate _ (S.rowOf nm P' ds2) _ _ ?_ ?_
  · rw [← hL]
    refine List.IsRotated.trans ?_ (S.rowOf_rotated nm h2).symm
    rw [row2']
    exact List.isRotated_append
  refine LabelSteps.rotate_second (row' := S.rowOf nm P' ds1) ?_ (.refl _)
  refine List.IsRotated.trans ?_ (S.rowOf_rotated nm h1).symm
  have fc : flipEnd c = (S.hout nm b,true) := by simp only [flipEnd,c,Bool.not_false,link]
  rw [row1',fc]
  have := List.isRotated_append (l := X1) (l' := [(S.hin b,false),(S.hout nm b,true)])
  simpa [flipEnd,List.append_assoc] using this

/-- The ends of the edge `e` of `E_-` lie at distinct vertices, and the black dart after `e.2` in the
rotation of its vertex reads the host ribbon written after `e.1`. -/
def SeedPlan.EdgeAt (e : ℕ × ℕ) : Prop :=
  ∃ v1 ∈ S.verts, ∃ v2 ∈ S.verts, v1 ≠ v2 ∧ e.1 ∈ v1.darts ∧ ∃ m2 : List ℕ, v2.darts.IsRotated (e.2 :: m2) ∧
    S.hin (m2.headD e.2) = S.hout nm e.1

/-- A member of a list starts some rotation of the list. -/
theorem rotated_of_mem {α : Type} {l : List α} {a : α} (h : a ∈ l) : ∃ m, l.IsRotated (a :: m) := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem h
  exact ⟨post ++ pre,List.isRotated_append (l := pre) (l' := a :: post)⟩

/-- **All edges of `E_-`**: their coupons are deleted one by one, and the rows of the vertices lose
their dropped letters. -/
theorem SeedPlan.edges_steps (nd : (S.verts.flatMap SeedVertex.darts).Nodup) :
    ∀ (es : List (ℕ × ℕ)) (P : List ℕ), (∀ e ∈ es, S.EdgeAt nm e) →
      ((es.flatMap fun e => [e.1,e.2]) ++ P).Nodup →
      LabelSteps flipEnd (S.verts.map (fun v => S.rowOf nm P v.darts) ++
          es.map fun e => [(S.dropOf nm e.1,true),(S.dropOf nm e.2,true)])
        (S.verts.map fun v => S.rowOf nm ((es.flatMap fun e => [e.1,e.2]) ++ P) v.darts)
  | [], P, _, _ => by simpa using LabelSteps.refl _
  | e :: es, P, hat, ndP => by
      classical
      obtain ⟨v1,hv1,v2,hv2,ne,b1,m2,h2,link⟩ := hat e List.mem_cons_self
      have vnd : S.verts.Nodup := S.verts_nodup nd
      have dnd : ∀ v ∈ S.verts, v.darts.Nodup := fun v hv => (List.nodup_flatMap.mp nd).1 v hv
      have disj : ∀ v ∈ S.verts, ∀ w ∈ S.verts, v ≠ w → ∀ d ∈ v.darts, d ∉ w.darts := fun v hv w hw vw d hdv hdw =>
        vw (S.owner_unique nd hv hw hdv hdw)
      obtain ⟨m1,h1⟩ := rotated_of_mem b1
      have p2 : e.2 ∈ v2.darts := h2.symm.mem_iff.mp List.mem_cons_self
      have nd1 : (e.1 :: m1).Nodup := h1.nodup_iff.mp (dnd v1 hv1)
      have nd2 : (e.2 :: m2).Nodup := h2.nodup_iff.mp (dnd v2 hv2)
      have pm1 : e.2 ∉ m1 := fun h => disj v2 hv2 v1 hv1 (Ne.symm ne) _ p2 (h1.symm.mem_iff.mp (List.mem_cons_of_mem _ h))
      have bm2 : e.1 ∉ m2 := fun h => disj v1 hv1 v2 hv2 ne _ b1 (h2.symm.mem_iff.mp (List.mem_cons_of_mem _ h))
      have ndP' : (e.1 :: e.2 :: ((es.flatMap fun e => [e.1,e.2]) ++ P)).Nodup := by simpa using ndP
      have bP : e.1 ∉ P := fun h => (List.nodup_cons.mp ndP').1 (by simp [h])
      have pP : e.2 ∉ P := fun h => (List.nodup_cons.mp (List.nodup_cons.mp ndP').2).1 (by simp [h])
      set f := fun v : SeedVertex => S.rowOf nm P v.darts
      set f' := fun v : SeedVertex => S.rowOf nm (e.1 :: e.2 :: P) v.darts
      set ers := es.map fun e => [(S.dropOf nm e.1,true),(S.dropOf nm e.2,true)]
      set rest := (S.verts.erase v2).erase v1
      have hperm : S.verts.Perm (v2 :: v1 :: rest) :=
        (List.perm_cons_erase hv2).trans ((List.perm_cons_erase ((List.mem_erase_of_ne ne).mpr hv1)).cons v2)
      have restEq : rest.map f = rest.map f' := by
        refine List.map_congr_left fun v hv => S.rowOf_congr nm fun d hd => ?_
        have hv' := ((vnd.erase v2).mem_erase_iff).mp hv
        have hv'' := (vnd.mem_erase_iff).mp hv'.2
        have d1 : d ≠ e.1 := fun h => disj v hv''.2 v1 hv1 hv'.1 d hd (h ▸ b1)
        have d2 : d ≠ e.2 := fun h => disj v hv''.2 v2 hv2 hv''.1 d hd (h ▸ p2)
        simp [d1,d2]
      refine .perm _ (f v2 :: [(S.dropOf nm e.1,true),(S.dropOf nm e.2,true)] :: f v1 :: (rest.map f ++ ers)) _ ?_ ?_
      · refine ((hperm.map f).append_right _).trans ?_
        simp only [List.map_cons,List.cons_append]
        exact List.Perm.cons _ (List.perm_middle (l₁ := f v1 :: rest.map f))
      refine (S.edge_step nm P e.1 e.2 m1 m2 v1.darts v2.darts h1 h2 nd1 nd2 pm1 bm2 bP pP link _).trans ?_
      rw [restEq]
      refine .perm _ (S.verts.map f' ++ ers) _ ?_ ?_
      · have := ((hperm.map f').append_right ers).symm
        simpa using this
      have ih := SeedPlan.edges_steps nd es (e.1 :: e.2 :: P) (fun e he => hat e (List.mem_cons_of_mem _ he)) (by
        refine (List.Perm.nodup_iff ?_).mpr ndP'
        exact List.perm_middle.trans (List.Perm.cons _ List.perm_middle))
      convert ih using 2
      funext v
      refine S.rowOf_congr nm fun d _ => ?_
      simp only [List.flatMap_cons,List.mem_append,List.mem_cons,List.mem_flatMap,List.not_mem_nil,or_false]
      generalize (∃ a ∈ es, d = a.1 ∨ d = a.2) = X
      tauto

/-- The last entry of a list headed by `e` is the last entry of the tail with default `e`. -/
theorem getLast_cons_getD (e prev : ℕ) (ds : List ℕ) : ((e :: ds).getLast?).getD prev = (ds.getLast?).getD e := by
  cases ds with
  | nil => simp
  | cons a as =>
      rw [List.getLast?_cons_cons,List.getLast?_eq_some_getLast (List.cons_ne_nil a as)]
      rfl

/-- The tail accumulator of the seed plan, in closed form. -/
theorem SeedPlan.tailAcc_eq : ∀ (prev : ℕ) (ds : List ℕ), (∀ e ∈ ds, S.hout nm e = nm 8 e) →
    (∀ d ∈ prev :: ds, S.dropOf nm d = if d = (ds.getLast?).getD prev then nm 0 d else nm 1 d) → (prev :: ds).Nodup →
    tailAcc nm S.hin prev ds ++ [(nm 0 ((ds.getLast?).getD prev),false)] = (S.dropOf nm prev,false) :: S.rowOf nm [] ds
  | prev, [], _, drop, _ => by simp [tailAcc,SeedPlan.rowOf,drop prev List.mem_cons_self]
  | prev, e :: ds, hout8, drop, nd => by
      have same := getLast_cons_getD e prev ds
      have lastMem : (ds.getLast?).getD e ∈ e :: ds := by
        cases h : ds.getLast? with
        | none => exact List.mem_cons_self
        | some a => exact List.mem_cons_of_mem _ (List.mem_of_getLast? h)
      have prevNe : prev ≠ (ds.getLast?).getD e := fun h => (List.nodup_cons.mp nd).1 (h ▸ lastMem)
      have ih := SeedPlan.tailAcc_eq e ds (fun d hd => hout8 d (List.mem_cons_of_mem _ hd))
        (fun d hd => by rw [drop d (List.mem_cons_of_mem _ hd),same]) (List.nodup_cons.mp nd).2
      have dp := drop prev List.mem_cons_self
      rw [same] at dp ⊢
      simp only [prevNe,ite_false] at dp
      simp only [tailAcc,List.append_assoc,ih,dp,SeedPlan.rowOf,List.flatMap_cons,SeedPlan.seg,
        hout8 e List.mem_cons_self,List.not_mem_nil,ite_false]
      simp

/-- **The row of a vertex after its gadget is contracted** lists, for every black dart in rotation
order, the host ribbon it reads, the host ribbon it writes and its dropped letter. -/
theorem SeedPlan.siteRow_rotated (nd : (S.verts.flatMap SeedVertex.darts).Nodup) (v : SeedVertex) (hv : v ∈ S.verts) :
    (S.siteRow nm v).IsRotated (S.rowOf nm [] v.darts) := by
  have vnd : v.darts.Nodup := (List.nodup_flatMap.mp nd).1 v hv
  have tail := S.tailAcc_eq nm v.first v.rest (fun e he => by simp [SeedPlan.hout,S.isFirst_rest nd v hv e he])
    (fun d hd => S.dropOf_dart nd v hv d hd) vnd
  unfold SeedPlan.siteRow
  refine (rotated_first _ _).trans ?_
  rw [List.append_assoc,tail]
  have h : [(S.hin v.first,false),(nm 7 v.first,true)] ++ ((S.dropOf nm v.first,false) :: S.rowOf nm [] v.rest) =
      S.rowOf nm [] v.darts := by
    simp [SeedPlan.rowOf,SeedVertex.darts,SeedPlan.seg,SeedPlan.hout,S.isFirst_first v hv]
  rw [h]

/-- **The seed drawing reduces to the rows of host ribbons** (Lemmas 14.23 and 14.13): with every black
dart at one end of one edge of `E_-`, the labelled rows of the seed drawing reduce to one row per
vertex listing, for every black dart in rotation order, the host ribbon it reads and the one it
writes. -/
theorem SeedPlan.seed_steps (nd : (S.verts.flatMap SeedVertex.darts).Nodup) (hat : ∀ e ∈ S.edges, S.EdgeAt nm e)
    (endsNd : (S.edges.flatMap fun e => [e.1,e.2]).Nodup)
    (cover : ∀ v ∈ S.verts, ∀ d ∈ v.darts, d ∈ S.edges.flatMap fun e => [e.1,e.2]) :
    LabelSteps flipEnd (S.labels nm)
      (S.verts.map fun v => v.darts.flatMap fun d => [(S.hin d,false),(S.hout nm d,true)]) := by
  refine .perm _ _ _ (S.labels_perm nm) ?_
  refine (S.verts_steps nm S.verts (S.edgeRows nm)).trans ?_
  refine (LabelSteps.rotate_all (S.verts.map (S.siteRow nm)) (S.verts.map fun v => S.rowOf nm [] v.darts) ?_
    (S.edgeRows nm)).trans ?_
  · rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
    exact fun v hv => S.siteRow_rotated nm nd v hv
  have := S.edges_steps nm nd S.edges [] hat (by simpa using endsNd)
  have fin : (S.verts.map fun v => S.rowOf nm ((S.edges.flatMap fun e => [e.1,e.2]) ++ []) v.darts) =
      S.verts.map fun v => v.darts.flatMap fun d => [(S.hin d,false),(S.hout nm d,true)] := by
    refine List.map_congr_left fun v hv => ?_
    unfold SeedPlan.rowOf
    refine List.flatMap_congr fun d hd => ?_
    simp [SeedPlan.seg,cover v hv d hd]
  rw [fin] at this
  exact this

end SymPlGH.Record.Direct
