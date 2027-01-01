module

public import SymPlGH.Even.Direct.TreeRetire
public import SymPlGH.Even.Direct.StemChain
public import SymPlGH.Even.Direct.ReplacePlanar
public import SymPlGH.Even.Direct.PlaneNesting

/-!
# The retirement of a pure closed root tree keeps the drawing plane

Lemma 14.22 (a small regular neighbourhood of the physical nodes and edges of the tree
is a disk, and the cut ports are read in their cyclic order), Lemma 14.23. On label rows (labels
`(ribbon, end)`), the rows of a pure closed root tree contract along its leg ribbons into one row, the labels of its
contour ports in the order of `RootTree.ports`: the chain of a graft contracts strip by strip into the row holding
the end of its root leg (`graftSteps`), and the grafts contract one after another into the row of the COPY node
(`treeSteps`). The owner written by the retirement carries exactly this row, so the drawing with the owner is plane
when the drawing with the tree is (`RootTree.retire_isPlanar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode

/-- A list whose first components are `[n₀, n₁]` has two entries with those first components. -/
theorem two_of_map_fst {S : List (ℕ × Bool)} {n₀ n₁ : ℕ} (h : S.map Prod.fst = [n₀,n₁]) :
    ∃ u₀ u₁ : ℕ × Bool, S = [u₀,u₁] ∧ u₀.1 = n₀ ∧ u₁.1 = n₁ := by
  match S, h with
  | [u₀,u₁], h =>
      simp only [List.map_cons,List.map_nil,List.cons.injEq] at h
      exact ⟨u₀,u₁,rfl,h.1,h.2.1⟩

/-- A row rotated to start at one of its labels. -/
theorem isRotated_mid (L R : List (ℕ × Bool)) (x : ℕ × Bool) : (L ++ x :: R).IsRotated (x :: (R ++ L)) := by
  have := List.isRotated_append (l := L) (l' := x :: R)
  simpa using this

/-- The names of the rows of a chain with its decoder are its legs, its `Y` ribbons and its input. -/
theorem graftRows_names (label dec input prev : ℕ) (links : List StripLink) :
    ∀ v ∈ linkNodes label prev links ++ [decoderNode dec input (linkEnd prev links)], ∀ q ∈ v.2,
      q.1 ∈ linkLegs prev links ∨ q.1 ∈ chainYs links ∨ q.1 = input := by
  intro v hv q hq
  rcases List.mem_append.mp hv with hv | hv
  · have := linkNodes_names label prev links v hv q hq
    rcases List.mem_append.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · simp only [List.mem_singleton] at hv
    subst hv
    simp only [decoderNode,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (ReplayTable.linkEnd_mem prev links)

/-- A name of a label of rows whose names are the port names of some nodes is a port name of one of them. -/
theorem name_of_rows {labs : List (List (ℕ × Bool))} {vs : List MacroVertex}
    (hn : labs.map (List.map Prod.fst) = vs.map fun v => v.2.map Prod.fst) {a : ℕ × Bool} (ha : a ∈ labs.flatten) :
    ∃ v ∈ vs, ∃ q ∈ v.2, q.1 = a.1 := by
  have : a.1 ∈ (labs.map (List.map Prod.fst)).flatten := by
    rw [← List.map_flatten]; exact List.mem_map_of_mem ha
  rw [hn,List.mem_flatten] at this
  obtain ⟨names,hnames,ha'⟩ := this
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hnames
  obtain ⟨q,hq,hqa⟩ := List.mem_map.mp ha'
  exact ⟨v,hv,q,hq,hqa⟩

/-- **The rows of a graft contract into the row of its root end** (Lemmas 14.22 and 14.23): the row
`L ++ x:: R` holding the
end `x` of the root leg, followed by the rows of the strips and of the decoder of the chain, contracts along the leg
ribbons of the chain into `L ++ C ++ R`, `C` the labels of the contour ports of the chain (in the order of
`graftPorts`); the other rows stay. -/
theorem graftSteps (label dec input : ℕ) :
    ∀ (links : List StripLink) (prev : ℕ) (x : ℕ × Bool) (labs : List (List (ℕ × Bool)))
      (L R : List (ℕ × Bool)) (rest : List (List (ℕ × Bool))),
      labs.map (List.map Prod.fst) =
        (linkNodes label prev links ++ [decoderNode dec input (linkEnd prev links)]).map (fun v => v.2.map Prod.fst) →
      x.1 = prev → (linkLegs prev links).Nodup → input ∉ linkLegs prev links →
      (∀ l ∈ links, l.1 ∉ linkLegs prev links ∧ l.2.1 ∉ linkLegs prev links) →
      ((L ++ x :: R) :: labs).flatten.Nodup →
      ∃ C : List (ℕ × Bool), C.map Prod.fst = (graftPorts links input).map Prod.fst ∧
        C.Perm (labs.flatten.filter fun a => decide (a.1 ∉ linkLegs prev links)) ∧
        LabelSteps flipEnd' ((L ++ x :: R) :: (labs ++ rest)) ((L ++ C ++ R) :: rest)
  | [], prev, x, labs, L, R, rest, hn, hx, _, inL, _, nd => by
      simp only [linkNodes,linkEnd,List.nil_append,List.map_cons,List.map_nil,decoderNode] at hn
      obtain ⟨d,labs',rfl,hd,hrest⟩ := List.map_eq_cons_iff.mp hn
      obtain rfl : labs' = [] := List.map_eq_nil_iff.mp hrest
      obtain ⟨i',p',rfl,hi',hp'⟩ := two_of_map_fst hd
      have px : p' = flipEnd' x := eq_flipEnd'_of_name (hp'.trans hx.symm) (fun e => by
        subst e
        simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at nd
        have := List.nodup_append.mp nd
        exact this.2.2 p' (by simp) p' (by simp) rfl)
      have inPrev : input ≠ prev := fun e => inL (by rw [e]; simp [linkLegs])
      refine ⟨[i'],?_,?_,?_⟩
      · simp [graftPorts,hi']
      · have : ([i',p'].filter fun a => decide (a.1 ∉ linkLegs prev [])) = [i'] := by
          simp [linkLegs,hi',hp',inPrev]
        simp only [List.flatten_cons,List.flatten_nil,List.append_nil,this]
        exact List.Perm.refl _
      · rw [px]
        refine .rotate _ (x :: (R ++ L)) _ _ (isRotated_mid L R x) ?_
        refine LabelSteps.rotate_second (row' := [flipEnd' x,i']) ?_ ?_
        · exact List.isRotated_append (l := [i']) (l' := [flipEnd' x])
        refine .contract x (R ++ L) [i'] rest _ ?_
        refine .rotate _ (L ++ [i'] ++ R) rest _ ?_ (.refl _)
        have := List.isRotated_append (l := R) (l' := L ++ [i'])
        simpa [List.append_assoc] using this
  | (y₁,y₂,nx,fr) :: links, prev, x, labs, L, R, rest, hn, hx, legsNd, inL, ysL, nd => by
      obtain ⟨S,labs',rfl,hS,hrest⟩ : ∃ S labs', labs = S :: labs' ∧
          S.map Prod.fst = (if fr then [prev,y₁,nx,y₂] else [nx,y₁,prev,y₂]) ∧
          labs'.map (List.map Prod.fst) =
            (linkNodes label nx links ++ [decoderNode dec input (linkEnd nx links)]).map (fun v => v.2.map Prod.fst) := by
        cases labs with
        | nil => simp [linkNodes] at hn
        | cons S labs' =>
            simp only [linkNodes,linkEnd,List.cons_append,List.map_cons,List.cons.injEq] at hn
            refine ⟨S,labs',rfl,?_,hn.2⟩
            cases fr <;> simpa [stripNode] using hn.1
      -- the names of the chain
      have legsEq : linkLegs prev ((y₁,y₂,nx,fr) :: links) = prev :: linkLegs nx links := rfl
      rw [legsEq] at legsNd inL
      have prevN : prev ∉ linkLegs nx links := (List.nodup_cons.mp legsNd).1
      have ndRest : (linkLegs nx links).Nodup := (List.nodup_cons.mp legsNd).2
      have inRest : input ∉ linkLegs nx links := fun h => inL (List.mem_cons_of_mem _ h)
      have ys := ysL (y₁,y₂,nx,fr) List.mem_cons_self
      rw [legsEq] at ys
      have ys₁ : y₁ ∉ prev :: linkLegs nx links := ys.1
      have ys₂ : y₂ ∉ prev :: linkLegs nx links := ys.2
      have ysRest : ∀ l ∈ links, l.1 ∉ linkLegs nx links ∧ l.2.1 ∉ linkLegs nx links := fun l hl => by
        have := ysL l (List.mem_cons_of_mem _ hl)
        rw [legsEq] at this
        exact ⟨fun h => this.1 (List.mem_cons_of_mem _ h),fun h => this.2 (List.mem_cons_of_mem _ h)⟩
      have nxIn : nx ∈ linkLegs nx links := ReplayTable.head_mem_linkLegs nx links
      have prevYs : ∀ l ∈ links, l.1 ≠ prev ∧ l.2.1 ≠ prev := fun l hl => by
        have := ysL l (List.mem_cons_of_mem _ hl)
        rw [legsEq] at this
        exact ⟨fun h => this.1 (h ▸ List.mem_cons_self),fun h => this.2 (h ▸ List.mem_cons_self)⟩
      -- no label of the later rows is named `prev`
      have notPrev : ∀ a ∈ labs'.flatten, a.1 ≠ prev := by
        intro a ha e
        obtain ⟨v,hv,q,hq,hqa⟩ := name_of_rows hrest ha
        rcases graftRows_names label dec input nx links v hv q hq with h | h | h
        · exact prevN (by rw [← e,← hqa]; exact h)
        · obtain ⟨l,hl,hlq⟩ := List.mem_flatMap.mp h
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hlq
          rcases hlq with h' | h'
          · exact (prevYs l hl).1 (by rw [← h',hqa,e])
          · exact (prevYs l hl).2 (by rw [← h',hqa,e])
        · exact inL (by rw [← e,← hqa,h]; exact List.mem_cons_self)
      have filterRest : (labs'.flatten.filter fun a => decide (a.1 ∉ prev :: linkLegs nx links)) =
          labs'.flatten.filter fun a => decide (a.1 ∉ linkLegs nx links) := by
        refine List.filter_congr fun a ha => ?_
        simp [notPrev a ha]
      have ndFlat : ((L ++ x :: R) ++ (S ++ labs'.flatten)).Nodup := by simpa using nd
      -- the strip row, rotated to start at the other end of `x`
      obtain ⟨first,nxl,last,rot,hfirst,hnxl,hlast⟩ : ∃ first nxl last : ℕ × Bool,
          S.IsRotated (flipEnd' x :: [first,nxl,last]) ∧ first.1 = (if fr then y₁ else y₂) ∧ nxl.1 = nx ∧
            last.1 = (if fr then y₂ else y₁) := by
        have xS : ∀ u ∈ S, u ≠ x := fun u hu e => by
          subst e
          have := List.nodup_append.mp ndFlat
          exact this.2.2 u (by simp) u (List.mem_append_left _ hu) rfl
        cases fr
        · obtain ⟨u₀,u₁,u₂,u₃,rfl,h₀,h₁,h₂,h₃⟩ := four_of_map_fst (by simpa using hS)
          have px : u₂ = flipEnd' x := eq_flipEnd'_of_name (h₂.trans hx.symm) (xS u₂ (by simp))
          refine ⟨u₃,u₀,u₁,?_,by simpa using h₃,h₀,by simpa using h₁⟩
          rw [← px]
          have := List.isRotated_append (l := [u₀,u₁]) (l' := [u₂,u₃])
          simpa using this
        · obtain ⟨u₀,u₁,u₂,u₃,rfl,h₀,h₁,h₂,h₃⟩ := four_of_map_fst (by simpa using hS)
          have px : u₀ = flipEnd' x := eq_flipEnd'_of_name (h₀.trans hx.symm) (xS u₀ (by simp))
          refine ⟨u₁,u₂,u₃,?_,by simpa using h₁,h₂,by simpa using h₃⟩
          rw [← px]
      have permS : S.Perm (flipEnd' x :: [first,nxl,last]) := rot.perm
      -- the rest of the chain contracts
      have ndNew : (((L ++ [first]) ++ nxl :: (last :: R)) :: labs').flatten.Nodup := by
        have ndO : ((L ++ x :: R) ++ ((flipEnd' x :: [first,nxl,last]) ++ labs'.flatten)).Nodup :=
          (((permS.append_right labs'.flatten).append_left (L ++ x :: R)).nodup_iff).mp ndFlat
        have sub : ((L ++ R) ++ ([first,nxl,last] ++ labs'.flatten)).Sublist
            ((L ++ x :: R) ++ ((flipEnd' x :: [first,nxl,last]) ++ labs'.flatten)) :=
          List.Sublist.append ((List.sublist_cons_self x R).append_left L) (List.sublist_cons_self _ _)
        have perm : ((((L ++ [first]) ++ nxl :: (last :: R)) :: labs').flatten).Perm
            ((L ++ R) ++ ([first,nxl,last] ++ labs'.flatten)) :=
          List.perm_iff_count.mpr fun a => by
            simp only [List.flatten_cons,List.count_append,List.count_cons,List.count_nil]
            omega
        exact (perm.nodup_iff).mpr (ndO.sublist sub)
      obtain ⟨C',hC'n,hC'p,steps'⟩ := graftSteps label dec input links nx nxl labs' (L ++ [first]) (last :: R) rest
        hrest hnxl ndRest inRest ysRest ndNew
      refine ⟨first :: (C' ++ [last]),?_,?_,?_⟩
      · cases fr <;> simp [graftPorts,hC'n,hfirst,hlast]
      · have d0 : decide ((flipEnd' x).1 ∉ prev :: linkLegs nx links) = false := by simp [flipEnd',hx]
        have d1 : decide (first.1 ∉ prev :: linkLegs nx links) = true := decide_eq_true (by
          rw [hfirst]; cases fr
          · exact ys₂
          · exact ys₁)
        have d2 : decide (nxl.1 ∉ prev :: linkLegs nx links) = false := by simp [hnxl,nxIn]
        have d3 : decide (last.1 ∉ prev :: linkLegs nx links) = true := decide_eq_true (by
          rw [hlast]; cases fr
          · exact ys₁
          · exact ys₂)
        have filtS : ((flipEnd' x :: [first,nxl,last]).filter fun a => decide (a.1 ∉ prev :: linkLegs nx links)) =
            [first,last] := by
          simp only [List.filter_cons,d0,d1,d2,d3,List.filter_nil,Bool.false_eq_true,↓reduceIte]
        have e1 : ((S :: labs').flatten.filter fun a => decide (a.1 ∉ linkLegs prev ((y₁,y₂,nx,fr) :: links))) =
            S.filter (fun a => decide (a.1 ∉ prev :: linkLegs nx links)) ++
              labs'.flatten.filter (fun a => decide (a.1 ∉ linkLegs nx links)) := by
          rw [List.flatten_cons,List.filter_append,legsEq,filterRest]
        rw [e1]
        have p1 : (S.filter fun a => decide (a.1 ∉ prev :: linkLegs nx links)).Perm [first,last] := by
          rw [← filtS]; exact permS.filter _
        have p2 : (first :: (C' ++ [last])).Perm ([first,last] ++ C') :=
          List.perm_iff_count.mpr fun a => by
            simp only [List.cons_append,List.count_cons,List.count_append,List.count_nil,List.nil_append]
            omega
        exact p2.trans (p1.append hC'p.symm).symm
      · have hrot : ((R ++ L) ++ [first,nxl,last]).IsRotated ((L ++ [first]) ++ nxl :: (last :: R)) := by
          have := List.isRotated_append (l := R) (l' := L ++ [first,nxl,last])
          simpa [List.append_assoc] using this
        have fin : (L ++ [first]) ++ C' ++ (last :: R) = L ++ (first :: (C' ++ [last])) ++ R := by simp
        rw [← fin]
        refine .rotate _ (x :: (R ++ L)) _ _ (isRotated_mid L R x) ?_
        refine LabelSteps.rotate_second rot ?_
        refine .contract x (R ++ L) [first,nxl,last] (labs' ++ rest) _ ?_
        exact .rotate _ _ _ _ hrot steps'

/-- **The rows of a root tree contract into its contour row** (Lemmas 14.22 and 14.23): the row `L ++ xs` holding the
ends of
the legs at the roots of the grafts `gs`, followed by the rows of the nodes of the grafts, contracts into `L ++ C`, `C`
the labels of the contour ports of the grafts in order. The labels of `C` are those of the graft rows whose names are
not legs (`Λ` holds the legs and no input or `Y` ribbon). -/
theorem treeSteps {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (Λ : List ℕ) :
    ∀ (gs : List GraftedDecoder) (L xs : List (ℕ × Bool)) (labs rest : List (List (ℕ × Bool))),
      xs.map Prod.fst = gs.map GraftedDecoder.root →
      labs.map (List.map Prod.fst) = (gs.flatMap (GraftedDecoder.nodes T)).map (fun v => v.2.map Prod.fst) →
      (∀ g ∈ gs, (linkLegs g.root g.links).Nodup ∧ g.input ∉ linkLegs g.root g.links ∧
        ∀ l ∈ g.links, l.1 ∉ linkLegs g.root g.links ∧ l.2.1 ∉ linkLegs g.root g.links) →
      (∀ g ∈ gs, ∀ e ∈ linkLegs g.root g.links, e ∈ Λ) →
      (∀ g ∈ gs, g.input ∉ Λ ∧ ∀ e ∈ chainYs g.links, e ∉ Λ) →
      ((L ++ xs) :: labs).flatten.Nodup →
      ∃ C : List (ℕ × Bool), C.map Prod.fst = (gs.flatMap fun g => graftPorts g.links g.input).map Prod.fst ∧
        C.Perm (labs.flatten.filter fun a => decide (a.1 ∉ Λ)) ∧
        LabelSteps flipEnd' ((L ++ xs) :: (labs ++ rest)) ((L ++ C) :: rest)
  | [], L, xs, labs, rest, hx, hn, _, _, _, _ => by
      have xs0 : xs = [] := by simpa using hx
      have labs0 : labs = [] := by simpa using hn
      subst xs0; subst labs0
      refine ⟨[],rfl,by simp,?_⟩
      simpa using (LabelSteps.refl (L :: rest) : LabelSteps flipEnd' (L :: rest) (L :: rest))
  | g :: gs, L, xs, labs, rest, hx, hn, chains, Λin, Λout, nd => by
      obtain ⟨x,xs',rfl,hx₀,hx'⟩ := List.map_eq_cons_iff.mp hx
      rw [List.flatMap_cons,List.map_append] at hn
      obtain ⟨labsG,labs',rfl,hG,hrest⟩ := List.map_eq_append_iff.mp hn
      obtain ⟨cNd,cIn,cYs⟩ := chains g List.mem_cons_self
      have ndG : ((L ++ x :: xs') :: labsG).flatten.Nodup := by
        refine nd.sublist ?_
        simp only [List.flatten_cons,List.flatten_append]
        exact List.Sublist.append_left (List.sublist_append_left _ _) _
      obtain ⟨Cg,hCgn,hCgp,stepsG⟩ := graftSteps (T.strip g.shore) g.decoder g.input g.links g.root x labsG L xs'
        (labs' ++ rest) hG hx₀ cNd cIn cYs ndG
      -- the filter of the graft is the filter by `Λ`
      have filtG : (labsG.flatten.filter fun a => decide (a.1 ∉ linkLegs g.root g.links)) =
          labsG.flatten.filter fun a => decide (a.1 ∉ Λ) := by
        refine List.filter_congr fun a ha => ?_
        obtain ⟨v,hv,q,hq,hqa⟩ := name_of_rows hG ha
        rcases graftRows_names (T.strip g.shore) g.decoder g.input g.root g.links v hv q hq with h | h | h
        · rw [← hqa]
          simp [h,Λin g List.mem_cons_self q.1 h]
        · rw [← hqa]
          have nl : q.1 ∉ linkLegs g.root g.links := by
            obtain ⟨l,hl,hlq⟩ := List.mem_flatMap.mp h
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hlq
            rcases hlq with h' | h' <;> rw [h']
            · exact (cYs l hl).1
            · exact (cYs l hl).2
          simp [nl,(Λout g List.mem_cons_self).2 q.1 h]
        · rw [← hqa,h]
          simp [cIn,(Λout g List.mem_cons_self).1]
      rw [filtG] at hCgp
      have ndRest : (((L ++ Cg) ++ xs') :: labs').flatten.Nodup := by
        have permN : ((((L ++ Cg) ++ xs') :: labs').flatten).Perm
            ((L ++ xs') ++ (Cg ++ labs'.flatten)) :=
          List.perm_iff_count.mpr fun a => by
            simp only [List.flatten_cons,List.count_append]
            omega
        have permF : ((L ++ xs') ++ (Cg ++ labs'.flatten)).Perm
            ((L ++ xs') ++ ((labsG.flatten.filter fun a => decide (a.1 ∉ Λ)) ++ labs'.flatten)) :=
          (hCgp.append_right _).append_left _
        have sub : ((L ++ xs') ++ ((labsG.flatten.filter fun a => decide (a.1 ∉ Λ)) ++ labs'.flatten)).Sublist
            ((L ++ x :: xs') ++ (labsG.flatten ++ labs'.flatten)) :=
          List.Sublist.append ((List.sublist_cons_self x xs').append_left L)
            (List.Sublist.append List.filter_sublist (List.Sublist.refl _))
        have nd' : ((L ++ x :: xs') ++ (labsG.flatten ++ labs'.flatten)).Nodup := by
          simpa [List.flatten_append] using nd
        exact ((permN.trans permF).nodup_iff).mpr (nd'.sublist sub)
      obtain ⟨C',hC'n,hC'p,steps'⟩ := treeSteps T Λ gs (L ++ Cg) xs' labs' rest hx' hrest
        (fun g' hg' => chains g' (List.mem_cons_of_mem _ hg')) (fun g' hg' => Λin g' (List.mem_cons_of_mem _ hg'))
        (fun g' hg' => Λout g' (List.mem_cons_of_mem _ hg')) ndRest
      refine ⟨Cg ++ C',?_,?_,?_⟩
      · simp [List.flatMap_cons,hCgn,hC'n]
      · rw [List.flatten_append,List.filter_append]
        exact hCgp.append hC'p
      · simpa only [List.append_assoc] using stepsG.trans steps'

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (lab : IslandShape → ℕ)

/-- The leg ribbons of the grafts of a root tree are the ribbons summed inside it. -/
theorem RootTree.mem_allLegs_iff {t : RootTree} {word : ℕ → Word} (good : t.Good T word) {e : ℕ} :
    e ∈ t.allLegs ↔ e ∈ t.inner := by
  have legsEq : t.legs = t.grafts.map GraftedDecoder.root := good.roots.symm
  constructor
  · intro h
    obtain ⟨g,hg,he⟩ := List.mem_flatMap.mp h
    rw [linkLegs_eq_cons_tail g.root g.links] at he
    rcases List.mem_cons.mp he with rfl | he
    · exact List.mem_append_left _ (by rw [legsEq]; exact List.mem_map_of_mem hg)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,hg,he⟩)
  · intro h
    rcases List.mem_append.mp h with h | h
    · rw [legsEq] at h
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
      exact List.mem_flatMap.mpr ⟨g,hg,ReplayTable.head_mem_linkLegs g.root g.links⟩
    · obtain ⟨g,hg,he⟩ := List.mem_flatMap.mp h
      exact List.mem_flatMap.mpr ⟨g,hg,List.mem_of_mem_tail he⟩

/-- **The retirement keeps the drawing plane** (Lemmas 14.22 and 14.23): the rows of the tree contract to the row of
its
contour ports, the row of the owner, and the other rows stay. -/
theorem RootTree.retire_isPlanar (t : RootTree) (m : Macro) (wf : m.WellFormed) (good : t.Good T (macroWord m))
    (sub : (t.nodes T).Subperm m.2.2) (planar : m.toMap.IsPlanar) (N chartL ω ℓ : ℕ) :
    (t.retire T lab m N chartL ω ℓ).toMap.IsPlanar := by
  set word := macroWord m with hword
  set X := eraseAll m.2.2 (t.nodes T) with hX
  have hperm : m.2.2.Perm (t.nodes T ++ X) :=
    (eraseAll_append_perm m.2.2 (t.nodes T) sub).symm.trans List.perm_append_comm
  set m₀ : Macro := (m.1,(m.2.1,t.nodes T ++ X)) with hm₀
  obtain ⟨lab₀,-,pl₀,planar₀⟩ := Macro.isPlanar_of_perm (m.portLabels_canon wf)
    (show m₀.2.2.Perm m.2.2 from hperm.symm) planar
  have rows₀ := (m₀.isPlanar_iff_rowsPlanar pl₀).mp planar₀
  have names := pl₀.names
  simp only [hm₀,RootTree.nodes,List.cons_append,List.map_cons,List.map_append] at names
  obtain ⟨cr,rest₁,rfl,hcr,hrest₁⟩ := List.map_eq_cons_iff.mp names
  obtain ⟨labG,labX,rfl,hG,hXn⟩ := List.map_eq_append_iff.mp hrest₁
  -- the facts of the tree
  have legsEq : t.legs = t.grafts.map GraftedDecoder.root := good.roots.symm
  have hcr' : cr.map Prod.fst = t.grafts.map GraftedDecoder.root := by rw [hcr,ports_copyNode,legsEq]
  have legWordAll : ∀ g ∈ t.grafts, ∀ e ∈ linkLegs g.root g.links, word e = [(T.L.strand t.shore,false)] :=
    fun g hg e he => good.legWord T hg he
  have oldNotLeg : ∀ e, (∀ a ∈ word e, a.1 ∈ T.oldLetters) → e ∉ t.allLegs := by
    intro e old he
    obtain ⟨g,hg,he⟩ := List.mem_flatMap.mp he
    exact T.old_ne_strand t.shore old (legWordAll g hg e he) rfl
  have chains : ∀ g ∈ t.grafts, (linkLegs g.root g.links).Nodup ∧ g.input ∉ linkLegs g.root g.links ∧
      ∀ l ∈ g.links, l.1 ∉ linkLegs g.root g.links ∧ l.2.1 ∉ linkLegs g.root g.links := by
    intro g hg
    have in_all : ∀ e, e ∉ t.allLegs → e ∉ linkLegs g.root g.links := fun e h h' =>
      h (List.mem_flatMap.mpr ⟨g,hg,h'⟩)
    refine ⟨(List.nodup_flatMap.mp good.legsDistinct).1 g hg,in_all _ (oldNotLeg _ (good.inputsOld g hg)),
      fun l hl => ⟨in_all _ (oldNotLeg _ (good.y_old T hg hl).1),in_all _ (oldNotLeg _ (good.y_old T hg hl).2)⟩⟩
  have Λin : ∀ g ∈ t.grafts, ∀ e ∈ linkLegs g.root g.links, e ∈ t.allLegs :=
    fun g hg e he => List.mem_flatMap.mpr ⟨g,hg,he⟩
  have Λout : ∀ g ∈ t.grafts, g.input ∉ t.allLegs ∧ ∀ e ∈ chainYs g.links, e ∉ t.allLegs := by
    intro g hg
    refine ⟨oldNotLeg _ (good.inputsOld g hg),fun e he => ?_⟩
    obtain ⟨l,hl,hel⟩ := List.mem_flatMap.mp he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hel
    rcases hel with rfl | rfl
    · exact oldNotLeg _ (good.y_old T hg hl).1
    · exact oldNotLeg _ (good.y_old T hg hl).2
  have nd₀ := pl₀.nodup
  have ndTree : (([] ++ cr) :: labG).flatten.Nodup := by
    refine nd₀.sublist ?_
    simp only [List.nil_append,List.flatten_cons,List.flatten_append]
    exact List.Sublist.append_left (List.sublist_append_left _ _) _
  obtain ⟨C,hCn,hCp,steps⟩ := treeSteps T t.allLegs t.grafts [] cr labG labX hcr' hG chains Λin Λout ndTree
  have rows₁ : RowsPlanar flipEnd' (C :: labX) := by
    have := rows₀.steps steps
    simpa using this
  -- the drawing with the owner first
  set owner := t.owner T lab m N chartL ω ℓ with howner
  set m' := t.retire T lab m N chartL ω ℓ with hm'
  set m'₀ : Macro := (m'.1,(m'.2.1,owner :: X)) with hm'₀
  -- the ribbons of the other nodes are not legs
  have count := fun e (he : e ∈ t.inner) => good.count_inner T he
  have xNotLeg : ∀ v ∈ X, ∀ q ∈ v.2, q.1 ∉ t.allLegs := by
    intro v hv q hq hl
    rw [RootTree.mem_allLegs_iff T good] at hl
    exact eraseAll_away m wf (t.nodes T) sub q.1 (count q.1 hl) v hv (List.mem_map_of_mem hq)
  have labXNotLeg : ∀ a ∈ labX.flatten, a.1 ∉ t.allLegs := by
    intro a ha
    obtain ⟨v,hv,q,hq,hqa⟩ := name_of_rows hXn ha
    rw [← hqa]
    exact xNotLeg v hv q hq
  have CNotLeg : ∀ a ∈ C, a.1 ∉ t.allLegs := by
    intro a ha
    have := (hCp.subset ha)
    simpa using (List.mem_filter.mp this).2
  have pl' : m'₀.PortLabels (C :: labX) := by
    refine ⟨?_,?_,?_⟩
    · simp only [hm'₀,List.map_cons]
      refine congrArg₂ _ ?_ hXn
      rw [hCn]
      rfl
    · have permN : ((C :: labX).flatten).Perm
          ((labG.flatten.filter fun a => decide (a.1 ∉ t.allLegs)) ++ labX.flatten) := by
        rw [List.flatten_cons]; exact hCp.append_right _
      have sub' : ((labG.flatten.filter fun a => decide (a.1 ∉ t.allLegs)) ++ labX.flatten).Sublist
          ((cr :: (labG ++ labX)).flatten) := by
        simp only [List.flatten_cons,List.flatten_append]
        exact (List.Sublist.append List.filter_sublist (List.Sublist.refl _)).trans
          (List.sublist_append_right _ _)
      exact (permN.nodup_iff).mpr (nd₀.sublist sub')
    · intro r b hrb
      have inOld : (r,b) ∈ (cr :: (labG ++ labX)).flatten := by
        rw [List.flatten_cons] at hrb ⊢
        rcases List.mem_append.mp hrb with h | h
        · have := (List.mem_filter.mp (hCp.subset h)).1
          simp [List.flatten_append,this]
        · simp [List.flatten_append,h]
      have notLeg : r ∉ t.allLegs := by
        rw [List.flatten_cons] at hrb
        rcases List.mem_append.mp hrb with h | h
        · exact CNotLeg _ h
        · exact labXNotLeg _ h
      have mate := pl₀.mate r b inOld
      simp only [List.flatten_cons,List.flatten_append,List.mem_append] at mate
      rw [List.flatten_cons]
      rcases mate with h | h | h
      · exfalso
        have hn : r ∈ cr.map Prod.fst := List.mem_map.mpr ⟨(r,!b),h,rfl⟩
        rw [hcr'] at hn
        obtain ⟨g,hg,hgr⟩ := List.mem_map.mp hn
        exact notLeg (List.mem_flatMap.mpr ⟨g,hg,hgr ▸ ReplayTable.head_mem_linkLegs g.root g.links⟩)
      · exact List.mem_append_left _ (hCp.symm.subset (List.mem_filter.mpr ⟨h,by simpa using notLeg⟩))
      · exact List.mem_append_right _ h
  have planar'₀ : m'₀.toMap.IsPlanar := (m'₀.isPlanar_iff_rowsPlanar pl').mpr rows₁
  have perm' : m'.2.2.Perm m'₀.2.2 := by
    show (eraseAll m.2.2 (t.nodes T) ++ [owner]).Perm (owner :: X)
    exact List.perm_append_comm
  obtain ⟨-,-,-,done⟩ := Macro.isPlanar_of_perm pl' perm' planar'₀
  exact done

end SymPlGH.Record.Direct
