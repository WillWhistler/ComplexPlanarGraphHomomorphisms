module

public import SymPlGH.Even.Direct.Seed.SeedShapeClause

/-!
# The faces of the old ribbons of the seed

Lemma 14.23 (the physical graph) and Lemma 14.13: every old ribbon of the seed lies in a
white face of the public map (`seedFace`): the piece, the dropped letter and the decoder input of a
black dart `d` in the white face of `pair d` (the white angle after `d`), the string entering the
strip of a further black dart `e` in the white face of the dart `w` with `rot w = e`. The black dart
after `d` at its site is `rot (rot d)` (`seed_next`), and `rot d` is the face successor of `pair d`,
so a junction lies in one face; an edge coupon joins the white angles after `b` and after
`p = rot⁻¹ (pair b)`, and `pair b` is the face successor of `pair p`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.Rows SymPlGH.Source.MapCode SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Record.Direct.SeedMap

/-- Two rotations of a list with distinct entries that start at the same entry are equal. -/
theorem rotated_head_unique {α : Type} {l : List α} {a : α} {x y : List α} (nd : l.Nodup)
    (hx : l.IsRotated (a :: x)) (hy : l.IsRotated (a :: y)) : x = y := by
  have nd' : (a :: x).Nodup := hx.nodup_iff.mp nd
  obtain ⟨n,hn⟩ := hx.symm.trans hy
  have len : 0 < (a :: x).length := by simp
  have hd := congrArg (fun l => l[0]?) hn
  simp only [List.getElem?_rotate len,List.getElem?_cons_zero] at hd
  have hmod : (0 + n) % (a :: x).length < (a :: x).length := Nat.mod_lt _ len
  rw [List.getElem?_eq_getElem hmod] at hd
  have e0 : (a :: x)[(0 + n) % (a :: x).length] = (a :: x)[0] := Option.some.inj hd
  have := (List.Nodup.getElem_inj_iff nd').mp e0
  rw [← List.rotate_mod,← Nat.zero_add n,this,List.rotate_zero] at hn
  exact (List.cons.inj hn).2

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  (shoreBit : Input D → ℕ → Bool) (x : Input D) (well : (board D x).WellFormed) (state : PublicExteriorSite (seedGraph x) → ℕ)

/-- **The black dart after a black dart of a site** is `rot (rot d)`. -/
theorem seed_next {v : SeedVertex} (hv : v ∈ (seedPlanOf x well seedName state).verts) (A B : List ℕ) (d e : ℕ)
    (split : v.darts = A ++ d :: e :: B) :
    ∃ h : d < (board D x).dartCount, e = ((board D x).rotation ((board D x).rotation ⟨d,h⟩)).val := by
  obtain ⟨u,rfl⟩ := mem_seedPlanOf_verts seedName x well state hv
  rw [seedVertexOf_darts x state u (seed_live x u)] at split
  have hd : d ∈ siteBlacks x u := by rw [split]; simp
  obtain ⟨h,black,host⟩ := (mem_siteBlacks x u d).mp hd
  refine ⟨h,?_⟩
  obtain ⟨m,hm,hhead⟩ := filter_next (computedCheckerboardBit (board D x)) (black_rotation x)
    (boardRow_nodup x well u) (boardRow_follows x well u) ((mem_boardRow x u ⟨d,h⟩).mpr host) black
  have r1 : (siteBlacks x u).IsRotated (d :: m.map Fin.val) := by
    rw [siteBlacks_eq]
    simpa using hm.map Fin.val
  have r2 : (siteBlacks x u).IsRotated (d :: e :: (B ++ A)) := by
    rw [split]
    have := List.isRotated_append (l := A) (l' := d :: e :: B)
    simpa using this
  have eq := rotated_head_unique (siteBlacks_nodup x u) r2 r1
  cases m with
  | nil => simp at eq
  | cons e' m =>
      simp only [List.map_cons,List.cons.injEq] at eq
      rw [eq.1]
      simp only [List.headD_cons] at hhead
      rw [hhead]

/-- The white face of an old ribbon of the seed, read from its name: the string entering the strip
of `d` (tag `2`) lies in the face of `rot⁻¹ d`, the other old ribbons of `d` in the face of `pair d`. -/
def seedFace (r : ℕ) : ℕ :=
  if ((r - 2) / 3) % 8 = 2 then rotPred (board D x) well (((r - 2) / 3) / 8)
  else pairOf (board D x) (((r - 2) / 3) / 8)

/-- The seed name code recovers the tag and the dart. -/
theorem seedName_code (t d : ℕ) (ht : t < 8) (h4 : t ≠ 4) :
    ((seedName t d - 2) / 3) % 8 = t ∧ ((seedName t d - 2) / 3) / 8 = d := by
  have e : seedName t d = 3 * (8 * d + t) + 2 := by
    simp only [seedName,legName,hostName,h4,ite_false]
    split_ifs <;> omega
  rw [e]
  omega

/-- The face of a seed name of tag two is the rotation predecessor. -/
theorem seedFace_two (d : ℕ) : seedFace x well (seedName 2 d) = rotPred (board D x) well d := by
  obtain ⟨h1,h2⟩ := seedName_code 2 d (by norm_num) (by norm_num)
  simp only [seedFace,h1,h2,ite_true]

/-- The face of a seed name of tag zero, one or six is the pair. -/
theorem seedFace_other (t d : ℕ) (ht : t = 0 ∨ t = 1 ∨ t = 6) : seedFace x well (seedName t d) = pairOf (board D x) d := by
  obtain ⟨h1,h2⟩ := seedName_code t d (by omega) (by omega)
  have h3 : t ≠ 2 := by omega
  simp only [seedFace,h1,h2,h3,ite_false]

/-- The pairing of the live map at clock zero is the table pair. -/
theorem zero_pair_val (d : Fin (board D x).dartCount) :
    (liveMapAt shoreBit x 0).pair d.val = pairOf (board D x) d.val := by
  rw [liveMapAt_zero_pair]
  simp [pairOf]

include well in
/-- The white face after a black dart and the white face before the next black dart coincide. -/
theorem sameFace_pair_rot (d : Fin (board D x).dartCount) :
    (liveMapAt shoreBit x 0).SameFace (pairOf (board D x) d.val) ((board D x).rotation d).val ∧
      (liveMapAt shoreBit x 0).SameFace ((board D x).rotation d).val (pairOf (board D x) d.val) := by
  have e : ((board D x).faceRotation^[1] ((board D x).pairing d)) = (board D x).rotation d := by
    simp only [Function.iterate_one,SeedMap.faceRotation_eq,well.2.1 d]
  have p : pairOf (board D x) d.val = ((board D x).pairing d).val := by simp [pairOf]
  rw [p]
  have h1 := zero_sameFace shoreBit x ((board D x).pairing d) 1
  have h2 := zero_sameFace_symm shoreBit x well ((board D x).pairing d) 1
  rw [e] at h1 h2
  exact ⟨h1,h2⟩

/-- Every dart lies on its own face. -/
theorem sameFace_refl (a : ℕ) : (liveMapAt shoreBit x 0).SameFace a a := ⟨0,rfl⟩

/-- The junctions of the tail of a vertex sit between consecutive black darts. -/
theorem tailJns_consec {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
    {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
    (E : EntranceCoupons T ι block field) (s : Bool) (darts : List ℕ) :
    ∀ (g d : ℕ) (ds A : List ℕ), darts = A ++ d :: ds → ∀ u ∈ tailJns T E seedName s g d ds,
      ∃ A' d' e B', darts = A' ++ d' :: e :: B' ∧ ∃ r, u = junctionNode r (seedName 0 d') (seedName 1 d') (seedName 2 e)
  | _, _, [], _, _, u, hu => by simp [tailJns] at hu
  | g, d, e :: rest, A, split, u, hu => by
      simp only [tailJns,List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact ⟨A,d,e,rest,split,_,rfl⟩
      · exact tailJns_consec T E s darts _ e rest (A ++ [d]) (by simp [split]) u hu

set_option maxHeartbeats 1000000 in
/-- The two ends of an edge coupon lie in one white face: `pair b` is the face successor of
`pair p`, `p = rot⁻¹ (pair b)`. -/
theorem edge_sameFace (b : ℕ) (hb : b ∈ shoreBlacks x true) :
    (liveMapAt shoreBit x 0).SameFace (pairOf (board D x) (rotPred (board D x) well (pairOf (board D x) b)))
        (pairOf (board D x) b) ∧
      (liveMapAt shoreBit x 0).SameFace (pairOf (board D x) b)
        (pairOf (board D x) (rotPred (board D x) well (pairOf (board D x) b))) := by
  obtain ⟨h,_,_⟩ := (mem_shoreBlacks x true b).mp hb
  obtain ⟨hp2,_,_⟩ := (mem_shoreBlacks x false _).mp (partner_mem x well hb)
  have rotP : (board D x).rotation ⟨_,hp2⟩ = (board D x).pairing ⟨b,h⟩ := by
    rw [← pairOf_eq x h]
    exact SeedMap.rotation_rotPred (board D x) well (pairOf_lt (board D x) h)
  have e1 : ((board D x).faceRotation^[1] ((board D x).pairing ⟨_,hp2⟩)) = (board D x).pairing ⟨b,h⟩ := by
    rw [Function.iterate_one,SeedMap.faceRotation_eq,well.2.1 ⟨_,hp2⟩,rotP]
  have h1 := zero_sameFace shoreBit x ((board D x).pairing ⟨_,hp2⟩) 1
  have h2 := zero_sameFace_symm shoreBit x well ((board D x).pairing ⟨_,hp2⟩) 1
  rw [e1] at h1 h2
  have pb : pairOf (board D x) b = ((board D x).pairing ⟨b,h⟩).val := congrArg Fin.val (pairOf_eq x h)
  have pp : pairOf (board D x) (rotPred (board D x) well (pairOf (board D x) b)) =
      ((board D x).pairing ⟨_,hp2⟩).val := congrArg Fin.val (pairOf_eq x hp2)
  rw [← pp,← pb] at h1 h2
  exact ⟨h1,h2⟩

section Faces

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field)

/-- The tail ribbons are named from the darts of the tail. -/
theorem tailRibbons_names (s : Bool) : ∀ (g d : ℕ) (ds : List ℕ), ∀ p ∈ tailRibbons T E seedName s g d ds,
    (∃ c ∈ d :: ds, p.1 = seedName 0 c ∨ p.1 = seedName 1 c) ∨ ∃ c ∈ ds, p.1 = seedName 2 c
  | _, d, [], p, hp => by
      simp only [tailRibbons,List.mem_singleton] at hp
      subst hp
      exact Or.inl ⟨d,List.mem_cons_self,Or.inl rfl⟩
  | g, d, e :: rest, p, hp => by
      simp only [tailRibbons,List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | hp
      · exact Or.inl ⟨d,List.mem_cons_self,Or.inl rfl⟩
      · exact Or.inl ⟨d,List.mem_cons_self,Or.inr rfl⟩
      · exact Or.inr ⟨e,List.mem_cons_self,rfl⟩
      · rcases tailRibbons_names s _ e rest p hp with ⟨c,hc,h⟩ | ⟨c,hc,h⟩
        · exact Or.inl ⟨c,List.mem_cons_of_mem _ hc,h⟩
        · exact Or.inr ⟨c,List.mem_cons_of_mem _ hc,h⟩

/-- The face of a drop is the pair of its dart. -/
theorem seedFace_drop (c : ℕ) :
    seedFace x well ((seedPlanOf x well seedName state).dropOf seedName c) = pairOf (board D x) c := by
  unfold SeedPlan.dropOf
  split_ifs
  · exact seedFace_other x well 0 c (Or.inl rfl)
  · exact seedFace_other x well 1 c (Or.inr (Or.inl rfl))

/-- Every dart of the seed plan is a black dart of the board. -/
theorem black_lt {c : ℕ} (hc : c ∈ (seedPlanOf x well seedName state).allDarts) :
    ∃ h : c < (board D x).dartCount, computedCheckerboardBit (board D x) ⟨c,h⟩ = true :=
  (mem_allDarts_seed x well seedName state (seed_live x) c).mp hc

/-- The colour of a dart of the live map at clock zero is its dart colour. -/
theorem zero_black_eq {c : ℕ} (h : c < (board D x).dartCount) :
    (liveMapAt shoreBit x 0).black c = dartBlack x c := by
  rw [zero_black shoreBit x h,dartBlack_of_lt x h]

set_option maxHeartbeats 2000000 in
/-- **The face assignment of the seed** (the last clause of `Shape.physicalClause` at the clock `0`). -/
theorem seed_faces (inj : NamesInj seedName) (statesV : ∀ v ∈ (seedPlanOf x well seedName state).verts,
      v.state < E.fieldCount v.shore) :
    ∃ ribbonFace : ℕ → ℕ,
      ((liveMapAt shoreBit x 0).count ≠ 0 → ∀ e ∈ ((seedPlanOf x well seedName state).macro T E seedName).ribbonNames,
        (∃ a ∈ macroWord ((seedPlanOf x well seedName state).macro T E seedName) e, a.1 ∈ T.oldLetters) →
          ribbonFace e ∈ (liveMapAt shoreBit x 0).darts ∧ (liveMapAt shoreBit x 0).black (ribbonFace e) = false) ∧
      (∀ u ∈ (seedPlanOf x well seedName state).oldNodes T E seedName, ∀ p ∈ u.2, ∀ p' ∈ u.2,
        (liveMapAt shoreBit x 0).SameFace (ribbonFace p.1) (ribbonFace p'.1)) ∧
      (∀ i ∈ (liveMapAt shoreBit x 0).blackDarts, ∀ f ∈ seedFringe T E x well state i,
        (liveMapAt shoreBit x 0).SameFace ((liveMapAt shoreBit x 0).pair i) (ribbonFace f.input) ∧
        ∀ link ∈ f.links, (liveMapAt shoreBit x 0).SameFace ((liveMapAt shoreBit x 0).pair i) (ribbonFace link.1) ∧
          (liveMapAt shoreBit x 0).SameFace ((liveMapAt shoreBit x 0).pair i) (ribbonFace link.2.1)) ∧
      (∀ i ∈ (liveMapAt shoreBit x 0).blackDarts, ∀ link ∈ seedStem x well state i,
        ∃ w ∈ (liveMapAt shoreBit x 0).darts, (liveMapAt shoreBit x 0).rot w = i ∧
          (liveMapAt shoreBit x 0).SameFace ((liveMapAt shoreBit x 0).pair i)
            (ribbonFace (if link.2.2.2 then link.2.1 else link.1)) ∧
          (liveMapAt shoreBit x 0).SameFace w (ribbonFace (if link.2.2.2 then link.1 else link.2.1))) := by
  set S := seedPlanOf x well seedName state
  set M := liveMapAt shoreBit x 0
  have nd := seedPlanOf_darts_nodup x well seedName state (seed_live x)
  have mDarts : ∀ c, c < (board D x).dartCount → c ∈ M.darts := fun c h => by
    rw [zero_darts]; exact List.mem_range.mpr h
  have whitePair : ∀ c ∈ S.allDarts, pairOf (board D x) c ∈ M.darts ∧ M.black (pairOf (board D x) c) = false := by
    intro c hc
    obtain ⟨h,b⟩ := black_lt x well state hc
    have hp := pairOf_lt (board D x) h
    refine ⟨mDarts _ hp,?_⟩
    rw [zero_black_eq shoreBit x hp,dartBlack_pairOf x c h,dartBlack_of_lt x h,b]; rfl
  have whiteRot : ∀ c ∈ S.allDarts, rotPred (board D x) well c ∈ M.darts ∧ M.black (rotPred (board D x) well c) = false := by
    intro c hc
    obtain ⟨h,b⟩ := black_lt x well state hc
    have hp := rotPred_lt (board D x) well h
    refine ⟨mDarts _ hp,?_⟩
    rw [zero_black_eq shoreBit x hp,dartBlack_rotPred x well c h,dartBlack_of_lt x h,b]; rfl
  refine ⟨seedFace x well,fun _ e he old => ?_,fun u hu p hp p' hp' => ?_,fun i hi f hf => ?_,fun i hi link hlink => ?_⟩
  · -- the white faces of the old ribbons
    rw [S.ribbonNames_eq T E seedName] at he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    obtain ⟨a,ha,olda⟩ := old
    rw [S.word_of_mem T E seedName inj nd statesV hp] at ha
    obtain ⟨v,hv,hpv⟩ := List.mem_flatMap.mp hp
    have in_all : ∀ c ∈ v.darts, c ∈ S.allDarts := fun c hc => List.mem_flatMap.mpr ⟨v,hv,hc⟩
    have physS : ∀ s : Bool, a ∈ [(T.L.strand s,false)] → False := fun s h => by
      simp only [List.mem_singleton] at h
      subst h
      cases s
      · exact T.physicalLetters.1 olda
      · exact T.physicalLetters.2.1 olda
    have physH : a ∈ [(T.L.host,false)] → False := fun h => by
      simp only [List.mem_singleton] at h
      subst h
      exact T.physicalLetters.2.2 olda
    simp only [gadgetRibbons,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hpv
    rcases hpv with ((((⟨d,_,rfl⟩ | ⟨d,_,rfl⟩) | (rfl | rfl | rfl)) | ⟨d,_,rfl⟩) | hpv)
    · exact (physS _ ha).elim
    · exact (physH ha).elim
    · exact (physH ha).elim
    · exact (physS _ ha).elim
    · simp only
      rw [seedFace_other x well 6 _ (Or.inr (Or.inr rfl))]
      exact whitePair _ (in_all _ List.mem_cons_self)
    · exact (physS _ ha).elim
    · rcases tailRibbons_names T E v.shore _ _ _ p hpv with ⟨c,hc,h | h⟩ | ⟨c,hc,h⟩
      · rw [h,seedFace_other x well 0 c (Or.inl rfl)]; exact whitePair c (in_all c hc)
      · rw [h,seedFace_other x well 1 c (Or.inr (Or.inl rfl))]; exact whitePair c (in_all c hc)
      · rw [h,seedFace_two x well c]; exact whiteRot c (in_all c (List.mem_cons_of_mem _ hc))
  · -- the ports of an old node lie in one face
    have oneFace : ∀ (A : List ℕ), (∀ q ∈ A, q = A.headD 0) → ∀ y ∈ A, ∀ y' ∈ A, M.SameFace y y' := by
      intro A hA y hy y' hy'
      rw [hA y hy,hA y' hy']
      exact sameFace_refl shoreBit x _
    unfold SeedPlan.oldNodes at hu
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨v,hv,hu⟩ := List.mem_flatMap.mp hu
      rcases List.mem_cons.mp hu with rfl | hu
      · simp only [vstateNode,List.mem_cons,List.not_mem_nil,or_false] at hp hp'
        have f0 := seedFace_other x well 0 v.first (Or.inl rfl)
        have f6 := seedFace_other x well 6 v.first (Or.inr (Or.inr rfl))
        rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl <;> simp only [f0,f6] <;>
          exact sameFace_refl shoreBit x _
      · obtain ⟨A',d',e,B',split,r,rfl⟩ := tailJns_consec T E v.shore v.darts _ _ _ [] (by rfl) u hu
        obtain ⟨h,enext⟩ := seed_next x well state hv A' B' d' e split
        have rp : rotPred (board D x) well e = ((board D x).rotation ⟨d',h⟩).val := by
          rw [enext,rotPred_rot]
        have f0 := seedFace_other x well 0 d' (Or.inl rfl)
        have f1 := seedFace_other x well 1 d' (Or.inr (Or.inl rfl))
        have f2 := seedFace_two x well e
        obtain ⟨s1,s2⟩ := sameFace_pair_rot shoreBit x well ⟨d',h⟩
        have key : ∀ a ∈ [pairOf (board D x) d',((board D x).rotation ⟨d',h⟩).val],
            ∀ b ∈ [pairOf (board D x) d',((board D x).rotation ⟨d',h⟩).val], M.SameFace a b := by
          intro a ha b hb
          simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact sameFace_refl shoreBit x _
          · exact s1
          · exact s2
          · exact sameFace_refl shoreBit x _
        have inKey : ∀ q ∈ (junctionNode r (seedName 0 d') (seedName 1 d') (seedName 2 e)).2,
            seedFace x well q.1 ∈ [pairOf (board D x) d',((board D x).rotation ⟨d',h⟩).val] := by
          intro q hq
          simp only [junctionNode,List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl | rfl | rfl
          · rw [f0]; exact List.mem_cons_self
          · rw [f1]; exact List.mem_cons_self
          · rw [f2,rp]; exact List.mem_cons_of_mem _ List.mem_cons_self
        exact key _ (inKey p hp) _ (inKey p' hp')
    · simp only [SeedPlan.edgeNodes,List.mem_map] at hu
      obtain ⟨ed,hed,rfl⟩ := hu
      rw [seedPlanOf_edges] at hed
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hed
      obtain ⟨h1,h2⟩ := edge_sameFace shoreBit x well b hb
      simp only [SeedPlan.edgeNode,List.mem_cons,List.not_mem_nil,or_false] at hp hp'
      rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl
      · exact sameFace_refl shoreBit x _
      · rw [seedFace_drop x well state,seedFace_drop x well state]; exact h2
      · rw [seedFace_drop x well state,seedFace_drop x well state]; exact h1
      · exact sameFace_refl shoreBit x _
  · -- the fringe leaf of the first black dart
    unfold seedFringe at hf
    split_ifs at hf
    · simp only [List.mem_singleton] at hf
      subst hf
      obtain ⟨h,_⟩ := (zero_mem_blackDarts shoreBit x i).mp hi
      refine ⟨?_,by simp⟩
      simp only
      rw [seedFace_other x well 6 i (Or.inr (Or.inr rfl)),← zero_pair_val shoreBit x ⟨i,h⟩]
      exact sameFace_refl shoreBit x _
    · simp at hf
  · -- the strip on the stem of a further black dart
    unfold seedStem at hlink
    split_ifs at hlink
    · simp at hlink
    · simp only [List.mem_singleton] at hlink
      subst hlink
      obtain ⟨h,_⟩ := (zero_mem_blackDarts shoreBit x i).mp hi
      have hw := rotPred_lt (board D x) well h
      refine ⟨rotPred (board D x) well i,mDarts _ hw,?_,?_,?_⟩
      · have := liveMapAt_zero_rot shoreBit x ⟨_,hw⟩
        rw [this]
        exact rot_rotPred (board D x) well ⟨i,h⟩
      · simp only [↓reduceIte]
        rw [seedFace_other x well 0 i (Or.inl rfl),← zero_pair_val shoreBit x ⟨i,h⟩]
        exact sameFace_refl shoreBit x _
      · simp only [↓reduceIte]
        rw [seedFace_two x well i]
        exact sameFace_refl shoreBit x _

end Faces

end SymPlGH.Record.Direct
