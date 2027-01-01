module

public import SymPlGH.Even.Direct.StemSteps
public import SymPlGH.Even.Direct.ChainStep
public import SymPlGH.Even.Direct.Degree.DegreeTwo

/-!
# Contracting a whole stem on plane label rows

Lemmas 14.8 and 14.23. On plane label rows whose first rows are the
COPY node of one leg, the chain of strips and the corner of a stem (labels named as the ports of these nodes), the
whole stem contracts (`stemChain`, `stemContract`): the remaining rows stay plane, and their names are renamed by the
identifications of the contraction (`mergeRename (stemPairs a b links)`): every `Y₂` ribbon becomes its `Y₁`, the host
ribbon written by the corner becomes the one it reads. This holds for strips of both orientations.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode

/-- The merge renaming of a list headed by `p` sends the second component of `p` to its first. -/
theorem mergeRename_cons (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) (e : ℕ) :
    mergeRename (p :: ps) e = if p.2 = e then p.1 else mergeRename ps e := by
  unfold mergeRename
  rw [List.find?_cons]
  by_cases h : p.2 = e <;> simp [h]

/-- Ports whose names are a four-element list are four ports with those names. -/
theorem four_of_map_fst {S : List (ℕ × Bool)} {n₀ n₁ n₂ n₃ : ℕ} (h : S.map Prod.fst = [n₀,n₁,n₂,n₃]) :
    ∃ u₀ u₁ u₂ u₃ : ℕ × Bool, S = [u₀,u₁,u₂,u₃] ∧ u₀.1 = n₀ ∧ u₁.1 = n₁ ∧ u₂.1 = n₂ ∧ u₃.1 = n₃ := by
  match S, h with
  | [u₀,u₁,u₂,u₃], h =>
      simp only [List.map_cons,List.map_nil,List.cons.injEq] at h
      exact ⟨u₀,u₁,u₂,u₃,rfl,h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

/-- Ports whose names are a three-element list are three ports with those names. -/
theorem three_of_map_fst {S : List (ℕ × Bool)} {n₀ n₁ n₂ : ℕ} (h : S.map Prod.fst = [n₀,n₁,n₂]) :
    ∃ u₀ u₁ u₂ : ℕ × Bool, S = [u₀,u₁,u₂] ∧ u₀.1 = n₀ ∧ u₁.1 = n₁ ∧ u₂.1 = n₂ := by
  match S, h with
  | [u₀,u₁,u₂], h =>
      simp only [List.map_cons,List.map_nil,List.cons.injEq] at h
      exact ⟨u₀,u₁,u₂,rfl,h.1,h.2.1,h.2.2.1⟩

/-- The names after replacing the one label `t` of its name by `s`. -/
theorem names_substLabel (t s : ℕ × Bool) (X : List (List (ℕ × Bool)))
    (only : ∀ z ∈ X.flatten, z.1 = t.1 → z = t) :
    (X.map (List.map (substLabel t s))).map (List.map Prod.fst) =
      (X.map (List.map Prod.fst)).map (List.map fun n => if n = t.1 then s.1 else n) := by
  simp only [List.map_map]
  refine List.map_congr_left fun row hrow => ?_
  simp only [Function.comp_apply,List.map_map]
  refine List.map_congr_left fun z hz => ?_
  have hzX : z ∈ X.flatten := List.mem_flatten.mpr ⟨row,hrow,hz⟩
  simp only [Function.comp_apply,substLabel]
  by_cases e : z = t
  · subst e; simp
  · have : z.1 ≠ t.1 := fun h => e (only z hzX h)
    simp [e,this]

/-- Substituting a label absent from the rows changes nothing. -/
theorem map_substLabel_absent (t s : ℕ × Bool) (rs : List (List (ℕ × Bool))) (h : t ∉ rs.flatten) :
    rs.map (List.map (substLabel t s)) = rs := by
  conv_rhs => rw [← List.map_id rs]
  refine List.map_congr_left fun l hl => ?_
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun z hz => ?_
  have : z ≠ t := fun e => h (List.mem_flatten.mpr ⟨l,hl,e ▸ hz⟩)
  simp [substLabel,this]

/-- The port names of a chain of strips are its legs and its `Y` ribbons. -/
theorem linkNodes_names (label : ℕ) : ∀ (prev : ℕ) (links : List StripLink), ∀ v ∈ linkNodes label prev links,
    ∀ q ∈ v.2, q.1 ∈ linkLegs prev links ++ chainYs links
  | _, [], v, hv, _, _ => by simp [linkNodes] at hv
  | prev, (y₁,y₂,next,fromRoot) :: rest, v, hv, q, hq => by
      simp only [linkNodes,List.mem_cons] at hv
      rcases hv with rfl | hv
      · have hn : next ∈ linkLegs next rest := by
          rw [linkLegs_eq_cons_tail]; exact List.mem_cons_self
        cases fromRoot <;>
          simp only [stripNode,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hq <;>
          rcases hq with h | h | h | h <;> rw [h] <;> simp [linkLegs,chainYs,hn]
      · have := linkNodes_names label next rest v hv q hq
        simp only [linkLegs,chainYs,List.flatMap_cons,List.mem_append,List.mem_cons] at this ⊢
        rcases this with h | h <;> simp [h]

/-- **Contracting a chain of strips** (Section 14): the current leg end `x` with the strips of the chain and the corner
row `cl` before the remaining rows `X`; the strips contract and their `Y` ribbons dissolve. The result is the end of
the last leg before the corner row and the remaining rows with every `Y₂` renamed to its `Y₁`. -/
theorem stemChain (label : ℕ) (cl : List (ℕ × Bool)) :
    ∀ (links : List StripLink) (prev : ℕ) (x : ℕ × Bool) (labs X : List (List (ℕ × Bool))),
      labs.map (List.map Prod.fst) = (linkNodes label prev links).map (fun v => v.2.map Prod.fst) →
      x.1 = prev → (∀ n ∈ cl.map Prod.fst, n ∉ chainYs links) →
      (linkLegs prev links ++ chainYs links).Nodup →
      RowsPlanar flipEnd' ([x] :: (labs ++ cl :: X)) →
      ∃ (x' : ℕ × Bool) (X' : List (List (ℕ × Bool))), x'.1 = linkEnd prev links ∧
        RowsPlanar flipEnd' ([x'] :: cl :: X') ∧
        X'.map (List.map Prod.fst) = (X.map (List.map Prod.fst)).map
          (List.map (mergeRename (links.map fun l => (l.1,l.2.1))))
  | [], prev, x, labs, X, hn, hx, _, _, h => by
      have : labs = [] := by simpa [linkNodes] using hn
      subst this
      refine ⟨x,X,hx,by simpa using h,?_⟩
      simp [mergeRename]
  | (y₁,y₂,next,fromRoot) :: rest, prev, x, labs, X, hn, hx, hcl, nd, h => by
      -- the strip row and the rest
      obtain ⟨S,labs',rfl,hS,hrest⟩ : ∃ S labs', labs = S :: labs' ∧
          S.map Prod.fst = (if fromRoot then [prev,y₁,next,y₂] else [next,y₁,prev,y₂]) ∧
          labs'.map (List.map Prod.fst) = (linkNodes label next rest).map (fun v => v.2.map Prod.fst) := by
        cases labs with
        | nil => simp [linkNodes] at hn
        | cons S labs' =>
            simp only [linkNodes,List.map_cons,List.cons.injEq] at hn
            refine ⟨S,labs',rfl,?_,hn.2⟩
            cases fromRoot <;> simpa [stripNode] using hn.1
      -- the names of the chain are distinct
      have legs : linkLegs next rest = next :: (linkLegs next rest).tail := linkLegs_eq_cons_tail next rest
      have nd' : (prev :: (linkLegs next rest ++ (y₁ :: y₂ :: chainYs rest))).Nodup := by
        simpa [linkLegs,chainYs] using nd
      have ndRest : (linkLegs next rest ++ chainYs rest).Nodup :=
        (List.nodup_cons.mp nd').2.sublist (List.Sublist.append (List.Sublist.refl _)
          ((List.sublist_cons_self y₂ (chainYs rest)).trans (List.sublist_cons_self y₁ _)))
      have four : [prev,next,y₁,y₂].Nodup := by
        refine nd'.sublist ?_
        rw [legs]
        simp only [List.cons_append]
        exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.trans
          (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))) (List.sublist_append_right _ _)))
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at four
      obtain ⟨⟨pn,py₁,py₂⟩,⟨ny₁,ny₂⟩,y₁₂⟩ := four
      have y₂Rest : y₂ ∉ linkLegs next rest ++ chainYs rest := by
        have hm := (List.nodup_cons.mp nd').2
        obtain ⟨-,hR,hdisj⟩ := List.nodup_append.mp hm
        intro hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hdisj _ hy _ (by simp) rfl
        · exact (List.nodup_cons.mp (List.nodup_cons.mp hR).2).1 hy
      have y₁Rest : y₁ ∉ chainYs rest := by
        have hm := (List.nodup_cons.mp nd').2
        obtain ⟨-,hR,-⟩ := List.nodup_append.mp hm
        exact fun hy => (List.nodup_cons.mp hR).1 (List.mem_cons_of_mem _ hy)
      rw [List.cons_append] at h
      set R := labs' ++ cl :: X with hR
      have nd := h.nodup
      simp only [List.flatten_cons,List.cons_append,List.singleton_append] at nd
      have notLabs : ∀ z ∈ (labs' ++ [cl]).flatten, z.1 ≠ y₂ := by
        intro z hz e
        rw [List.flatten_append,List.mem_append] at hz
        rcases hz with hz | hz
        · have : z.1 ∈ (labs'.map (List.map Prod.fst)).flatten := by
            rw [← List.map_flatten]; exact List.mem_map_of_mem hz
          rw [hrest,List.mem_flatten] at this
          obtain ⟨names,hnames,hzn⟩ := this
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hnames
          obtain ⟨q,hq,hqz⟩ := List.mem_map.mp hzn
          exact y₂Rest (e ▸ hqz ▸ linkNodes_names label next rest v hv q hq)
        · have : z.1 ∈ cl.map Prod.fst := List.mem_map_of_mem (by simpa using hz)
          exact hcl _ this (by rw [e]; simp [chainYs])
      -- one strip contracts and its Y ribbons dissolve
      obtain ⟨w,u₁,u₃,hw,hu₁,hu₃,u₃S,h'⟩ : ∃ w u₁ u₃ : ℕ × Bool, w.1 = next ∧ u₁.1 = y₁ ∧ u₃.1 = y₂ ∧ u₃ ∈ S ∧
          RowsPlanar flipEnd' ([w] :: R.map (List.map (substLabel (flipEnd' u₃) u₁))) := by
        have allS : ∀ u ∈ S, u ≠ x := fun u hu e => (List.nodup_cons.mp nd).1 (by simp [← e,hu])
        have mate := h.mate
        have part : ∀ u ∈ S, u.1 = y₂ → (∀ u' ∈ S, u'.1 = y₂ → u' = u) → flipEnd' u ∈ R.flatten := by
          intro u hu hy only
          have hm : flipEnd' u ∈ ([x] :: S :: R).flatten := mate u (by simp [hu])
          simp only [List.flatten_cons,List.mem_append,List.mem_singleton,List.singleton_append,List.mem_cons] at hm
          rcases hm with hm | hm | hm
          · exact absurd (congrArg Prod.fst hm) (by simp [flipEnd',hy,hx]; exact Ne.symm py₂)
          · have := only _ hm (by simp [flipEnd',hy])
            obtain ⟨n,b⟩ := u
            simp [flipEnd'] at this
          · exact hm
        cases fromRoot
        · obtain ⟨u₀,u₁,u₂,u₃,rfl,h₀,h₁,h₂,h₃⟩ := four_of_map_fst (by simpa using hS)
          have hx₂ : u₂ = flipEnd' x := eq_flipEnd'_of_name (h₂.trans hx.symm) (allS _ (by simp))
          have only : ∀ u' ∈ [u₀,u₁,u₂,u₃], u'.1 = y₂ → u' = u₃ := by
            intro u' hu' e
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hu'
            rcases hu' with rfl | rfl | rfl | rfl
            · exact absurd (h₀.symm.trans e) ny₂
            · exact absurd (h₁.symm.trans e) y₁₂.1
            · exact absurd (h₂.symm.trans e) py₂
            · rfl
          exact ⟨u₀,u₁,u₃,h₀,h₁,h₃,by simp,stripStep_away h hx₂ (part u₃ (by simp) h₃ only)⟩
        · obtain ⟨u₀,u₁,u₂,u₃,rfl,h₀,h₁,h₂,h₃⟩ := four_of_map_fst (by simpa using hS)
          have hx₀ : u₀ = flipEnd' x := eq_flipEnd'_of_name (h₀.trans hx.symm) (allS _ (by simp))
          have only : ∀ u' ∈ [u₀,u₁,u₂,u₃], u'.1 = y₂ → u' = u₃ := by
            intro u' hu' e
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hu'
            rcases hu' with rfl | rfl | rfl | rfl
            · exact absurd (h₀.symm.trans e) py₂
            · exact absurd (h₁.symm.trans e) y₁₂.1
            · exact absurd (h₂.symm.trans e) ny₂
            · rfl
          exact ⟨u₂,u₁,u₃,h₂,h₁,h₃,by simp,stripStep_root h hx₀ (part u₃ (by simp) h₃ only)⟩
      -- the substitution touches only the remaining rows
      have absent : flipEnd' u₃ ∉ (labs' ++ [cl]).flatten := fun hm => notLabs _ hm (by simp [flipEnd',hu₃])
      have splitR : R.map (List.map (substLabel (flipEnd' u₃) u₁)) =
          labs' ++ cl :: X.map (List.map (substLabel (flipEnd' u₃) u₁)) := by
        rw [hR,List.map_append,List.map_cons]
        have e := map_substLabel_absent (flipEnd' u₃) u₁ (labs' ++ [cl]) absent
        rw [List.map_append,List.map_cons,List.map_nil] at e
        obtain ⟨e₁,e₂⟩ := List.append_inj' e (by simp)
        rw [e₁]
        simp only [List.cons.injEq] at e₂
        rw [e₂.1]
      rw [splitR] at h'
      obtain ⟨x',X',hx',h'',hX'⟩ := stemChain label cl rest next w labs' _ hrest hw
        (fun n hn hy => hcl n hn (by unfold chainYs; rw [List.flatMap_cons]; exact List.mem_append_right _ hy)) ndRest h'
      refine ⟨x',X',hx',h'',?_⟩
      -- the names
      have only : ∀ z ∈ X.flatten, z.1 = (flipEnd' u₃).1 → z = flipEnd' u₃ := by
        intro z hz e
        by_contra ne
        have := eq_flipEnd'_of_name e ne
        rw [flipEnd'_flipEnd'] at this
        subst this
        have ndS : (S ++ R.flatten).Nodup := by
          have := h.nodup
          simp only [List.flatten_cons,List.singleton_append] at this
          exact (List.nodup_cons.mp this).2
        exact (List.nodup_append.mp ndS).2.2 _ u₃S _ (by
          rw [hR]; simp only [List.flatten_append,List.flatten_cons,List.mem_append]; exact Or.inr (Or.inr hz)) rfl
      rw [hX',names_substLabel _ _ X only,List.map_map]
      refine List.map_congr_left fun row _ => ?_
      simp only [Function.comp_apply,List.map_map]
      refine List.map_congr_left fun n _ => ?_
      simp only [Function.comp_apply,List.map_cons,mergeRename_cons]
      have fy : (flipEnd' u₃).1 = y₂ := by simp [flipEnd',hu₃]
      rw [fy,hu₁]
      by_cases hn : n = y₂
      · subst hn
        have off : y₁ ∉ (rest.map fun l => (l.1,l.2.1)).map Prod.snd := by
          intro hm
          simp only [List.map_map,List.mem_map,Function.comp_def] at hm
          obtain ⟨l,hl,e⟩ := hm
          exact y₁Rest (by rw [← e]; exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
        simp only [ite_true]
        exact mergeRename_off_snd _ _ off
      · simp [hn,Ne.symm hn]

/-- **Contracting a whole stem** (Section 14): the COPY row of one leg `c₀`, the strips of the chain and the
corner row `cl` (leg, host in `a`, host out `b`) before the remaining rows `X`; the stem contracts, its `Y` ribbons
and its host ribbons dissolve, and the remaining rows stay plane with the names renamed by the identifications of the
contraction. -/
theorem stemContract (label r₀ a b : ℕ) (links : List StripLink) (c₀ : ℕ × Bool) (labs : List (List (ℕ × Bool)))
    (cl : List (ℕ × Bool)) (X : List (List (ℕ × Bool))) (hc₀ : c₀.1 = r₀)
    (hn : labs.map (List.map Prod.fst) = (linkNodes label r₀ links).map (fun v => v.2.map Prod.fst))
    (hcl : cl.map Prod.fst = [linkEnd r₀ links,a,b])
    (nd : (a :: b :: (linkLegs r₀ links ++ chainYs links)).Nodup)
    (h : RowsPlanar flipEnd' ([c₀] :: (labs ++ cl :: X))) :
    ∃ X' : List (List (ℕ × Bool)), RowsPlanar flipEnd' X' ∧
      X'.map (List.map Prod.fst) = (X.map (List.map Prod.fst)).map (List.map (mergeRename (stemPairs a b links))) := by
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at nd
  obtain ⟨⟨ab,aL,aY⟩,⟨bL,bY⟩,ndL⟩ := nd
  have endL : linkEnd r₀ links ∈ linkLegs r₀ links := ReplayTable.linkEnd_mem _ _
  have disj := (List.nodup_append.mp ndL).2.2
  have clY : ∀ n ∈ cl.map Prod.fst, n ∉ chainYs links := by
    rw [hcl]
    intro n hn hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact disj _ endL _ hy rfl
    · exact aY hy
    · exact bY hy
  obtain ⟨x',X',hx',h',hX'⟩ := stemChain label cl links r₀ c₀ labs X hn hc₀ clY ndL h
  obtain ⟨c₀',c₁,c₂,hceq,h₀,h₁,h₂⟩ := three_of_map_fst hcl
  subst hceq
  have nd := h'.nodup
  simp only [List.flatten_cons,List.singleton_append,List.cons_append,List.nil_append] at nd
  have ndx := List.nodup_cons.mp nd
  have hc' : c₀' = flipEnd' x' := eq_flipEnd'_of_name (h₀.trans hx'.symm) (fun e => ndx.1 (by simp [e]))
  have part : flipEnd' c₂ ∈ X'.flatten := by
    have hm := h'.mate c₂ (by simp)
    rw [List.flatten_cons,List.flatten_cons] at hm
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with hm | (hm | hm | hm) | hm
    · exact absurd (congrArg Prod.fst hm) (by simp [flipEnd',h₂,hx']; exact fun e => bL (e ▸ endL))
    · exact absurd (congrArg Prod.fst hm) (by simp [flipEnd',h₂,h₀]; exact fun e => bL (e ▸ endL))
    · exact absurd (congrArg Prod.fst hm) (by simp [flipEnd',h₂,h₁]; exact fun e => ab e.symm)
    · obtain ⟨n,f⟩ := c₂; simp [flipEnd'] at hm
    · exact hm
  have hX'' := corner_step h' hc' part
  refine ⟨_,hX'',?_⟩
  have only : ∀ z ∈ X'.flatten, z.1 = (flipEnd' c₂).1 → z = flipEnd' c₂ := by
    intro z hz e
    by_contra ne
    have := eq_flipEnd'_of_name e ne
    rw [flipEnd'_flipEnd'] at this
    subst this
    have := (List.nodup_cons.mp (List.nodup_cons.mp ndx.2).2).2
    exact (List.nodup_cons.mp this).1 hz |>.elim
  rw [names_substLabel _ _ X' only,hX',List.map_map]
  refine List.map_congr_left fun row _ => ?_
  simp only [Function.comp_apply,List.map_map]
  refine List.map_congr_left fun n _ => ?_
  simp only [Function.comp_apply,stemPairs,mergeRename_cons]
  have fb : (flipEnd' c₂).1 = b := by simp [flipEnd',h₂]
  rw [fb,h₁]
  have offB : b ∉ (links.map fun l => (l.1,l.2.1)).map Prod.snd := by
    intro hm
    simp only [List.map_map,List.mem_map,Function.comp_def] at hm
    obtain ⟨l,hl,e⟩ := hm
    exact bY (by rw [← e]; exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
  by_cases hnb : n = b
  · subst hnb
    rw [mergeRename_off_snd _ _ offB]
  · have : mergeRename (links.map fun l => (l.1,l.2.1)) n ≠ b := by
      intro e
      rcases mergeRename_mem (links.map fun l => (l.1,l.2.1)) n with h | ⟨q,hq,_,hq1⟩
      · exact hnb (h.symm.trans e)
      · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
        exact bY (by rw [← e,hq1]; exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
    simp [Ne.symm hnb,this]

end SymPlGH.Record.Direct
