module

public import SymPlGH.Even.Direct.RegionPlanar
public import SymPlGH.Even.Direct.ClearPlanar
public import SymPlGH.Even.Direct.PassPlanar
public import SymPlGH.Even.Direct.StemChain
public import SymPlGH.Even.Direct.ChainStep
public import SymPlGH.Even.Direct.ClearOpt
public import SymPlGH.Even.Direct.Leaf.LeafPlanar

/-!
# The writer steps of the degree-two move keep the drawing plane

See Section 14. Each writer step replaces a region of the drawing by
a filling with the same boundary (`Macro.isPlanar_of_regionSteps`): the fusion of the COPY nodes and corners of `x`
and `x'` (`Macro.isPlanar_fuseRegion`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Record.Direct.ReplayTable

/-- **The fusion keeps the drawing plane** (Section 14): the COPY nodes `[ℓx, Ox]`, `[ℓx', Ox']` and the corners
`[ℓx, c, b]`, `[ℓx', b, h']` are replaced by the COPY node `[ℓx, Ox' ++ Ox]` and the corner `[ℓx, c, h']`. -/
theorem Macro.isPlanar_fuseRegion (m m' : Macro) (wf : m.WellFormed) (v₁ v₂ v₃ v₄ w₁ w₂ : MacroVertex)
    (lx lx' cin bx hx' : ℕ) (Ox Ox' : List ℕ) (X : List MacroVertex)
    (h₁ : v₁.2.map Prod.fst = lx :: Ox) (h₂ : v₂.2.map Prod.fst = lx' :: Ox')
    (h₃ : v₃.2.map Prod.fst = [lx, cin, bx]) (h₄ : v₄.2.map Prod.fst = [lx', bx, hx'])
    (g₁ : w₁.2.map Prod.fst = lx :: (Ox' ++ Ox)) (g₂ : w₂.2.map Prod.fst = [lx, cin, hx'])
    (hn : m.2.2.Perm ([v₁, v₂, v₃, v₄] ++ X)) (hn' : m'.2.2.Perm ([w₁, w₂] ++ X))
    (planar : m.toMap.IsPlanar) : m'.toMap.IsPlanar := by
  refine Macro.isPlanar_of_regionSteps m m' wf _ _ X hn hn' ?_ planar
  intro labR labX hR hX nd mate
  simp only [List.map_cons, List.map_nil, h₁, h₂, h₃, h₄] at hR
  obtain ⟨r₁, l₁, rfl, e₁, hR₁⟩ := List.map_eq_cons_iff.mp hR
  obtain ⟨r₂, l₂, rfl, e₂, hR₂⟩ := List.map_eq_cons_iff.mp hR₁
  obtain ⟨r₃, l₃, rfl, e₃, hR₃⟩ := List.map_eq_cons_iff.mp hR₂
  obtain ⟨r₄, l₄, rfl, e₄, hR₄⟩ := List.map_eq_cons_iff.mp hR₃
  obtain rfl : l₄ = [] := List.map_eq_nil_iff.mp hR₄
  obtain ⟨x₀, OL, rfl, ex₀, eOL⟩ := List.map_eq_cons_iff.mp e₁
  obtain ⟨y₀, OL', rfl, ey₀, eOL'⟩ := List.map_eq_cons_iff.mp e₂
  obtain ⟨k₀, k₁, k₂, rfl, ek₀, ek₁, ek₂⟩ := three_of_map_fst e₃
  obtain ⟨q₀, q₁, q₂, rfl, eq₀, eq₁, eq₂⟩ := three_of_map_fst e₄
  -- the two ends of `ℓx`, `ℓx'` and `b` are mates
  have ndR : [x₀ :: OL, y₀ :: OL', [k₀, k₁, k₂], [q₀, q₁, q₂]].flatten.Nodup := by
    rw [List.flatten_append] at nd
    exact (List.nodup_append.mp nd).1
  have ne₁ : k₀ ≠ x₀ := fun e => by subst e; simp [List.nodup_append, List.nodup_cons] at ndR
  have ne₂ : q₀ ≠ y₀ := fun e => by subst e; simp [List.nodup_append, List.nodup_cons] at ndR
  have ne₃ : q₁ ≠ k₂ := fun e => by subst e; simp [List.nodup_append, List.nodup_cons] at ndR
  have fk₀ : k₀ = flipEnd' x₀ := eq_flipEnd'_of_name (by rw [ek₀, ex₀]) ne₁
  have fq₀ : q₀ = flipEnd' y₀ := eq_flipEnd'_of_name (by rw [eq₀, ey₀]) ne₂
  have fq₁ : q₁ = flipEnd' k₂ := eq_flipEnd'_of_name (by rw [eq₁, ek₂]) ne₃
  set labR : List (List (ℕ × Bool)) := [x₀ :: OL, y₀ :: OL', [k₀, k₁, k₂], [q₀, q₁, q₂]] with hlabR
  set labR' : List (List (ℕ × Bool)) := [x₀ :: (OL' ++ OL), [k₀, k₁, q₂]] with hlabR'
  have pR : labR.flatten.Perm ((x₀ :: k₀ :: k₁ :: q₂ :: (OL' ++ OL)) ++ [y₀, q₀, k₂, q₁]) := by
    rw [List.perm_iff_count]; intro z
    simp only [hlabR, List.flatten_cons, List.flatten_nil, List.count_append, List.count_cons, List.count_nil,
      List.append_nil, List.cons_append, List.nil_append]
    omega
  have pR' : labR'.flatten.Perm ((x₀ :: k₀ :: k₁ :: q₂ :: (OL' ++ OL)) ++ []) := by
    rw [List.perm_iff_count]; intro z
    simp only [hlabR', List.flatten_cons, List.flatten_nil, List.count_append, List.count_cons, List.count_nil,
      List.append_nil, List.cons_append, List.nil_append]
    omega
  obtain ⟨nd', mate'⟩ := regionLabels_ok labR labR' labX _ _ [] pR pR' nd mate
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl fq₀.symm)
      · exact Or.inl (by rw [fq₀, flipEnd'_flipEnd'])
      · exact Or.inr (Or.inr (Or.inr fq₁.symm))
      · exact Or.inr (Or.inr (Or.inl (by rw [fq₁, flipEnd'_flipEnd']))))
    (fun x hx => absurd hx List.not_mem_nil) List.nodup_nil (fun x hx => absurd hx List.not_mem_nil)
  refine ⟨labR', OL' ++ OL ++ [k₁, q₂], ?_, nd', mate', ?_, ?_⟩
  · simp [hlabR', g₁, g₂, ex₀, eOL, eOL', ek₀, ek₁, eq₂]
  · refine .perm _ [x₀ :: OL, [k₀, k₁, k₂], y₀ :: OL', [q₀, q₁, q₂]] _
      (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
    rw [fk₀, fq₀, fq₁]
    exact fuseOld_steps flipEnd' x₀ y₀ k₁ k₂ q₂ OL OL' []
  · rw [hlabR', fk₀]
    exact fuseNew_steps flipEnd' x₀ k₁ q₂ OL OL' []

/-- **A stem contracts into the row of its root** (Section 14): the row `Q ++ I ++ [n] ++ O`, `n` the end of the leg
`prev` before the stem, takes in the strips of the stem one by one, each adding its inner ribbon behind `I` and its
outer ribbon in front of `O`. The labels of the strips are the new inner and outer labels, the end `e` of the last leg
and labels closed under mates. -/
theorem linkRows_steps (label : ℕ) : ∀ (links : List StripLink) (prev : ℕ) (n : ℕ × Bool)
    (Q I O : List (ℕ × Bool)) (labs rest : List (List (ℕ × Bool))),
    labs.map (List.map Prod.fst) = (linkNodes label prev links).map (fun v => v.2.map Prod.fst) →
    n.1 = prev → ((Q ++ I ++ [n] ++ O) :: labs).flatten.Nodup →
    ∃ (In On Int : List (ℕ × Bool)) (e : ℕ × Bool), e.1 = linkEnd prev links ∧
      In.map Prod.fst = links.map linkInner ∧ On.map Prod.fst = (links.map linkOuter).reverse ∧
      (n :: labs.flatten).Perm (In ++ [e] ++ On ++ Int) ∧ (∀ x ∈ Int, flipEnd' x ∈ Int) ∧
      LabelSteps flipEnd' ((Q ++ I ++ [n] ++ O) :: (labs ++ rest)) ((Q ++ (I ++ In) ++ [e] ++ (On ++ O)) :: rest)
  | [], prev, n, Q, I, O, labs, rest, hn, hx, _ => by
      have : labs = [] := by simpa [linkNodes] using hn
      subst this
      refine ⟨[], [], [], n, hx, rfl, rfl, by simp, fun x hx => absurd hx List.not_mem_nil, ?_⟩
      simpa using LabelSteps.refl (p := flipEnd') ((Q ++ I ++ [n] ++ O) :: rest)
  | (y₁, y₂, next, fr) :: tail, prev, n, Q, I, O, labs, rest, hn, hx, nd => by
      obtain ⟨S, labs', rfl, hS, hrest⟩ : ∃ S labs', labs = S :: labs' ∧
          S.map Prod.fst = (if fr then [prev, y₁, next, y₂] else [next, y₁, prev, y₂]) ∧
          labs'.map (List.map Prod.fst) = (linkNodes label next tail).map (fun v => v.2.map Prod.fst) := by
        cases labs with
        | nil => simp [linkNodes] at hn
        | cons S labs' =>
            simp only [linkNodes, List.map_cons, List.cons.injEq] at hn
            refine ⟨S, labs', rfl, ?_, hn.2⟩
            cases fr <;> simpa [stripNode] using hn.1
      -- the strip read from the leg `prev`: its end of `prev`, inner, next leg and outer labels
      obtain ⟨u₀, i, nn, o, hrot, hu₀, hi, hnn, ho⟩ : ∃ u₀ i nn o : ℕ × Bool, S.IsRotated [u₀, i, nn, o] ∧
          u₀.1 = prev ∧ i.1 = linkInner (y₁, y₂, next, fr) ∧ nn.1 = next ∧ o.1 = linkOuter (y₁, y₂, next, fr) := by
        cases fr
        · obtain ⟨s₀, s₁, s₂, s₃, rfl, h₀, h₁, h₂, h₃⟩ := four_of_map_fst (by simpa using hS)
          exact ⟨s₂, s₃, s₀, s₁, ⟨2, rfl⟩, h₂, by simp [linkInner, h₃], h₀, by simp [linkOuter, h₁]⟩
        · obtain ⟨s₀, s₁, s₂, s₃, rfl, h₀, h₁, h₂, h₃⟩ := four_of_map_fst (by simpa using hS)
          exact ⟨s₀, s₁, s₂, s₃, ⟨0, rfl⟩, h₀, by simp [linkInner, h₁], h₂, by simp [linkOuter, h₃]⟩
      have pS := hrot.perm
      have ndAll : (Q ++ I ++ O ++ (n :: u₀ :: i :: nn :: o :: labs'.flatten)).Nodup := by
        refine (List.Perm.nodup_iff ?_).mp nd
        rw [List.perm_iff_count]; intro z
        have := pS.count_eq z
        simp only [List.flatten_cons, List.count_append, List.count_cons, List.count_nil] at this ⊢
        omega
      have nu : u₀ ≠ n := fun e => by
        subst e
        have := (List.nodup_append.mp ndAll).2.1
        simp at this
      have fu : u₀ = flipEnd' n := eq_flipEnd'_of_name (by rw [hu₀, hx]) nu
      have nd' : ((Q ++ (I ++ [i]) ++ [nn] ++ (o :: O)) :: labs').flatten.Nodup := by
        have sub : (Q ++ I ++ O ++ (i :: nn :: o :: labs'.flatten)).Nodup :=
          ndAll.sublist (List.Sublist.append_left
            ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _)) _)
        refine (List.Perm.nodup_iff ?_).mpr sub
        rw [List.perm_iff_count]; intro z
        simp only [List.flatten_cons, List.count_append, List.count_cons, List.count_nil]
        omega
      obtain ⟨In, On, Int, e, he, hIn, hOn, hp, hc, steps⟩ :=
        linkRows_steps label tail next nn Q (I ++ [i]) (o :: O) labs' rest hrest hnn nd'
      refine ⟨i :: In, On ++ [o], n :: u₀ :: Int, e, by simpa [linkEnd] using he, by simp [hi, hIn],
        by simp [ho, hOn], ?_, ?_, ?_⟩
      · rw [List.perm_iff_count]; intro z
        have c₁ := pS.count_eq z
        have c₂ := hp.count_eq z
        simp only [List.flatten_cons, List.count_append, List.count_cons, List.count_nil] at c₁ c₂ ⊢
        omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl fu.symm))
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons.mpr (Or.inl (by rw [fu, flipEnd'_flipEnd']))
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hc x hx))
      · simp only [List.cons_append]
        refine .rotate _ (n :: (O ++ Q ++ I)) _ _ ?_ ?_
        · have := List.isRotated_append (l := Q ++ I) (l' := n :: O)
          simpa [List.append_assoc] using this
        refine LabelSteps.rotate_second hrot ?_
        rw [fu]
        refine .contract n (O ++ Q ++ I) [i, nn, o] _ _ ?_
        refine .rotate _ (Q ++ (I ++ [i]) ++ [nn] ++ (o :: O)) _ _ ?_ ?_
        · have := List.isRotated_append (l := O) (l' := Q ++ I ++ [i, nn, o])
          simpa [List.append_assoc] using this
        simpa [List.append_assoc] using steps

/-- The labels of a clearing chain on the names of `ts`: the legs read from `Os`, fresh labels on the new legs and
outgoing ribbons. -/
def clearLabels (Os : List (ℕ × Bool)) (ts : List (ℕ × ℕ × ℕ)) : List ((ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :=
  Os.zip (ts.map fun t => ((t.2.1, false), (t.2.2, false)))

/-- The last label of the cleared labels started at `y` is the unflipped output of the chain from
    `y`. -/
theorem clearLabels_last : ∀ (Os : List (ℕ × Bool)) (ts : List (ℕ × ℕ × ℕ)) (y : ℕ), Os.length = ts.length →
    clearLast ((y, false) : ℕ × Bool) (clearLabels Os ts) = (chainOut y ts, false)
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | _ :: Os, (o, f, w) :: ts, y, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [clearLabels, List.map_cons, List.zip_cons_cons, clearLast, chainOut]
      exact clearLabels_last Os ts w h

/-- The names of the cleared strip rows are the port names of the nodes of the strip chain. -/
theorem clearLabels_names (label : ℕ) : ∀ (Os : List (ℕ × Bool)) (ts : List (ℕ × ℕ × ℕ)) (y : ℕ),
    Os.map Prod.fst = ts.map (·.1) → ∀ b : Bool,
    (clearStripRows flipEnd' (y, b) (clearLabels Os ts)).map (List.map Prod.fst) =
      (stripChain label y ts).map (fun v => v.2.map Prod.fst)
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | O :: Os, (o, f, w) :: ts, y, h, b => by
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [clearLabels, List.map_cons, List.zip_cons_cons, clearStripRows, stripChain, stripNode]
      have := clearLabels_names label Os ts w h.2 true
      simp only [clearLabels] at this
      simp [flipEnd', h.1, this]

/-- The ports of the cleared labels are `Os`, and their two further labels are the unflipped middle
    and last names of the triples. -/
theorem clearLabels_map (Os : List (ℕ × Bool)) (ts : List (ℕ × ℕ × ℕ)) (h : Os.length = ts.length) :
    (clearLabels Os ts).map (·.1) = Os ∧
      (clearLabels Os ts).map (·.2.1) = ts.map (fun t => ((t.2.1, false) : ℕ × Bool)) ∧
      (clearLabels Os ts).map (·.2.2) = ts.map (fun t => ((t.2.2, false) : ℕ × Bool)) := by
  have h' : Os.length = (ts.map fun t => (((t.2.1, false) : ℕ × Bool), ((t.2.2, false) : ℕ × Bool))).length := by
    simp [h]
  refine ⟨List.map_fst_zip (le_of_eq h'), ?_, ?_⟩
  · rw [show (fun x : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool) => x.2.1) = Prod.fst ∘ Prod.snd from rfl,
      ← List.map_map, clearLabels, List.map_snd_zip (le_of_eq h'.symm)]
    simp [List.map_map, Function.comp_def]
  · rw [show (fun x : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool) => x.2.2) = Prod.snd ∘ Prod.snd from rfl,
      ← List.map_map, clearLabels, List.map_snd_zip (le_of_eq h'.symm)]
    simp [List.map_map, Function.comp_def]

/-- **The clearing of a stem keeps the drawing plane** (Section 14): the COPY node `root :: others` with
the stem of `root` is replaced by the two junctions of the bundled stem, the chain of strips crossing the other legs in
the reverse of their order (`revChain`) and the COPY node `c :: fs` of the new legs. -/
theorem Macro.isPlanar_clearRegion (m m' : Macro) (wf : m.WellFormed) (L : PhysicalLabels) (label root : ℕ)
    (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ w : ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm ((copyNode L (root :: ts.map (·.1)) :: linkNodes label root links) ++ X))
    (hn' : m'.2.2.Perm (([bundleNode e₀ w B' (chainCross links),
      unbundleNode e₀ w B (chainPartner links) (chainCross links)] ++ stripChain label B (revChain ts) ++
        [copyNode L (linkEnd root links :: ts.map (·.2.1))]) ++ X))
    (tsne : ts ≠ []) (tsOut : chainOut B ts = B') (ndOut : (links.map linkOuter).Nodup)
    (fresh : ∀ x ∈ B :: (ts.map (·.2.1) ++ ts.map (·.2.2)), x ∉ m.ribbonNames)
    (ndFresh : (B :: (ts.map (·.2.1) ++ ts.map (·.2.2))).Nodup)
    (planar : m.toMap.IsPlanar) : m'.toMap.IsPlanar := by
  refine Macro.isPlanar_of_regionSteps m m' wf _ _ X hn hn' ?_ planar
  intro labR labX hR hX nd mate
  -- the labels of the COPY node and of the stem
  obtain ⟨cRow, labs, rfl, hc, hlabs⟩ := List.map_eq_cons_iff.mp hR
  obtain ⟨x, Q, rfl, hx, hQ⟩ := List.map_eq_cons_iff.mp (by simpa [copyNode] using hc)
  have hQ' : Q.map Prod.fst = ts.map (·.1) := hQ
  have nd₀ : ((Q ++ [] ++ [x] ++ []) :: labs).flatten.Nodup := by
    have nd₁ := nd
    rw [List.flatten_append] at nd₁
    refine (List.Perm.nodup_iff ?_).mpr (List.nodup_append.mp nd₁).1
    rw [List.perm_iff_count]; intro z
    simp only [List.flatten_cons, List.count_append, List.count_cons, List.count_nil, List.append_nil]
    omega
  obtain ⟨In, On, Int, e, he, hIn, hOn, hp, hcl, steps⟩ :=
    linkRows_steps label links root x Q [] [] labs [] hlabs hx nd₀
  -- the new labels
  have lenQ : Q.length = ts.length := by rw [← List.length_map Prod.fst, hQ', List.length_map]
  set sB : ℕ × Bool := (B, false) with hsB
  set tsL := clearLabels Q.reverse (revChain ts) with htsL
  have lenR : Q.reverse.length = (revChain ts).length := by
    have := congrArg List.length (revChain_fst ts)
    simp only [List.length_map, List.length_reverse] at this
    rw [List.length_reverse, lenQ, this]
  obtain ⟨m₁, m₂, m₃⟩ := clearLabels_map Q.reverse (revChain ts) lenR
  set fL : List (ℕ × Bool) := ts.map fun t => (t.2.1, false) with hfL
  set wL : List (ℕ × Bool) := ts.map fun t => (t.2.2, false) with hwL
  have hf : tsL.map (·.2.1) = fL.reverse := by
    rw [m₂, hfL]
    have := revChain_new ts
    simpa [List.map_map, Function.comp_def, List.map_reverse] using congrArg (List.map fun f => ((f, false) : ℕ × Bool)) this
  have hw : tsL.map (·.2.2) = wL := by
    rw [m₃, hwL]
    have := revChain_out ts
    simpa [List.map_map, Function.comp_def] using congrArg (List.map fun f => ((f, false) : ℕ × Bool)) this
  have hlast : clearLast sB tsL = ((B', false) : ℕ × Bool) := by
    rw [hsB, htsL, clearLabels_last _ _ _ lenR, chainOut_of_outs B (revChain ts) ts (revChain_out ts), tsOut]
  set labR' : List (List (ℕ × Bool)) := [flipEnd' (B', false) :: On, In ++ [flipEnd' sB]] ++
    clearStripRows flipEnd' sB tsL ++ [e :: fL] with hlabR'
  -- the port names of the drawing are ribbon names
  have portName : ∀ y ∈ ((x :: Q) :: labs ++ labX).flatten, y.1 ∈ m.ribbonNames := by
    intro y hy
    have h₁ : y.1 ∈ ((x :: Q) :: labs ++ labX).flatten.map Prod.fst := List.mem_map_of_mem hy
    have names : ((x :: Q) :: labs ++ labX).flatten.map Prod.fst =
        ((copyNode L (root :: ts.map (·.1)) :: linkNodes label root links) ++ X).flatMap
          (fun v => v.2.map Prod.fst) := by
      rw [List.map_flatten, List.flatMap, List.map_append, List.map_cons, hc, hlabs, hX]
      simp [List.map_append]
    rw [names] at h₁
    obtain ⟨v, hv, hyv⟩ := List.mem_flatMap.mp h₁
    obtain ⟨q, hq, hqy⟩ := List.mem_map.mp hyv
    rw [← hqy]
    exact wf.ports v (hn.symm.subset hv) q hq
  -- the fresh labels: both ends of `B`, the new legs and the outgoing ribbons
  set N : List ℕ := B :: (ts.map (·.2.1) ++ ts.map (·.2.2)) with hN
  set A : List (ℕ × Bool) := N.map fun n => (n, false) with hA
  have hAflip : A.map flipEnd' = N.map fun n => (n, true) := by simp [hA, List.map_map, Function.comp_def, flipEnd']
  have hAeq : A = sB :: (fL ++ wL) := by simp [hA, hN, hsB, hfL, hwL, List.map_map, Function.comp_def]
  have ndA : (A ++ A.map flipEnd').Nodup := by
    rw [hAflip, hA]
    refine List.nodup_append.mpr ⟨ndFresh.map fun a b h => by simpa using h, ndFresh.map fun a b h => by simpa using h,
      fun a ha b hb e => ?_⟩
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨n', -, rfl⟩ := List.mem_map.mp hb
    simp at e
  have cA : ∀ y ∈ A ++ A.map flipEnd', flipEnd' y ∈ A ++ A.map flipEnd' := by
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact List.mem_append_right _ (List.mem_map_of_mem h)
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
      rw [flipEnd'_flipEnd']; exact List.mem_append_left _ hz
  have freshA : ∀ a ∈ A ++ A.map flipEnd', ∀ y ∈ ((x :: Q) :: labs ++ labX).flatten, a.1 ≠ y.1 := by
    intro a ha y hy e
    have : a.1 ∈ N := by
      rw [hAflip, hA] at ha
      rcases List.mem_append.mp ha with h | h <;> obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h <;> exact hn
    exact fresh _ this (e ▸ portName y hy)
  -- the counts of the labels of the chain
  have hne : tsL ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [htsL, clearLabels, List.length_zip, List.length_map, ← lenR, List.length_reverse, lenQ, List.length_nil,
      min_self] at this
    exact tsne (List.length_eq_zero_iff.mp this)
  have e₁ : tsL.map (fun t => flipEnd' t.2.1) = fL.reverse.map flipEnd' := by rw [← hf, List.map_map]; rfl
  have e₂ : tsL.map (fun t => flipEnd' t.2.2) = wL.map flipEnd' := by rw [← hw, List.map_map]; rfl
  have pOld : ((x :: Q) :: labs).flatten.Perm ((Q ++ In ++ [e] ++ On) ++ Int) := by
    rw [List.perm_iff_count]; intro z
    have c := hp.count_eq z
    simp only [List.flatten_cons, List.count_append, List.count_cons, List.count_nil] at c ⊢
    omega
  have pNew : labR'.flatten.Perm ((Q ++ In ++ [e] ++ On) ++ (A ++ A.map flipEnd')) := by
    rw [List.perm_iff_count]; intro z
    have c := clearStripRows_count flipEnd' z sB tsL
    simp only [hne, ↓reduceIte] at c
    rw [hlast, m₁, e₁, e₂, hw] at c
    have r₁ := (List.reverse_perm Q).count_eq z
    have r₂ := ((List.reverse_perm fL).map flipEnd').count_eq z
    rw [hAeq]
    simp only [hlabR', List.flatten_append, List.flatten_cons, List.flatten_nil, List.count_append,
      List.count_cons, List.count_nil, List.map_cons, List.map_append, List.append_nil] at c r₁ r₂ ⊢
    omega
  obtain ⟨nd', mate'⟩ := regionLabels_ok ((x :: Q) :: labs) labR' labX _ Int _ pOld pNew nd mate hcl cA ndA freshA
  refine ⟨labR', Q ++ In ++ [e] ++ On, ?_, nd', mate', ?_, ?_⟩
  · -- the names of the new rows
    have hQr : Q.reverse.map Prod.fst = (revChain ts).map (·.1) := by
      rw [List.map_reverse, hQ', revChain_fst]
    have chainNames := clearLabels_names label Q.reverse (revChain ts) B hQr false
    have inner : (links.map fun l => chainPartner links (linkOuter l)) = links.map linkInner :=
      List.map_congr_left fun l hl => chainPartner_outer links ndOut l hl
    simp only [hlabR', List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.singleton_append]
    rw [← htsL] at chainNames
    rw [chainNames]
    simp [bundleNode, unbundleNode, copyNode, chainCross, flipEnd', hOn, hIn, he, hfL, hsB, List.map_reverse,
      List.map_map, Function.comp_def, inner]
  · refine .rotate _ (Q ++ [x]) _ _ (List.isRotated_concat x Q).symm ?_
    simpa [List.append_assoc] using steps
  · obtain ⟨t, ts', htt⟩ := List.exists_cons_of_ne_nil hne
    have key := clearNew_steps flipEnd' sB e t ts' [In ++ [flipEnd' sB], flipEnd' (B', false) :: On]
    rw [← htt, hf, m₁, hlast, List.reverse_reverse, List.reverse_reverse] at key
    refine .perm _ ((e :: fL) :: (clearStripRows flipEnd' sB tsL ++
      [In ++ [flipEnd' sB], flipEnd' (B', false) :: On])) _ ?_ (key.trans ?_)
    · rw [hlabR', List.perm_iff_count]; intro z
      simp only [List.count_append, List.count_cons, List.count_nil, List.cons_append, List.nil_append,
        List.singleton_append]
      omega
    · exact clearJoin_steps flipEnd' Q In On sB e (B', false) []

/-- The crossing names are the reversed second `y`-names of the links, then `ns`, then the first
    `y`-names of the links. -/
theorem crossNames_eq : ∀ (ns : List ℕ) (links : List StripLink),
    crossNames ns links = (links.map (·.2.1)).reverse ++ ns ++ links.map (·.1)
  | _, [] => by simp [crossNames]
  | ns, l :: links => by
      have := crossNames_eq (l.2.1 :: (ns ++ [l.1])) links
      simp only [crossNames, List.foldl_cons] at this ⊢
      rw [this]
      simp [List.append_assoc]

/-- **A fringe leaf reduces to one row** (Lemma 14.23): its decoder, the strips of its leg chain and its corner contract
along the legs to the row `C ++ [u, v]` of its crossings (`crossNames`) and its two host ends; its other labels are
closed under mates. -/
theorem leafRows_steps {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (f : FringeLeaf)
    (flags : ∀ l ∈ f.links, l.2.2.2 = true) (labs rest : List (List (ℕ × Bool)))
    (hn : labs.map (List.map Prod.fst) = (FringeLeaf.nodes T f).map fun v => v.2.map Prod.fst)
    (nd : labs.flatten.Nodup) :
    ∃ (C Int : List (ℕ × Bool)) (u v : ℕ × Bool), C.map Prod.fst = crossNames [f.input] f.links ∧
      u.1 = f.hostIn ∧ v.1 = f.hostOut ∧ labs.flatten.Perm (C ++ [u, v] ++ Int) ∧ (∀ x ∈ Int, flipEnd' x ∈ Int) ∧
      (∃ labs₀ k, labs = labs₀ ++ [[k, u, v]]) ∧
      LabelSteps flipEnd' (labs ++ rest) ((C ++ [u, v]) :: rest) := by
  simp only [FringeLeaf.nodes, List.map_cons, List.map_append] at hn
  obtain ⟨D, labs₁, rfl, hD, hrest⟩ := List.map_eq_cons_iff.mp hn
  obtain ⟨labsC, labsK, rfl, hC, hK⟩ := List.map_eq_append_iff.mp hrest
  obtain ⟨Kr, labsK', rfl, hK₀, hK'⟩ := List.map_eq_cons_iff.mp hK
  obtain rfl : labsK' = [] := List.map_eq_nil_iff.mp hK'
  have hD' : D.map Prod.fst = [f.input, f.leg] := by simpa [decoderNode] using hD
  obtain ⟨d₀, t, rfl, hd₀, ht⟩ := List.map_eq_cons_iff.mp hD'
  obtain ⟨d₁, t', rfl, hd₁, ht'⟩ := List.map_eq_cons_iff.mp ht
  obtain rfl : t' = [] := List.map_eq_nil_iff.mp ht'
  obtain ⟨k₀, k₁, k₂, rfl, hk₀, hk₁, hk₂⟩ := three_of_map_fst (by simpa [cornerNode] using hK₀)
  have ndC : ((([d₀] ++ [] ++ [d₁] ++ []) :: labsC)).flatten.Nodup := by
    refine nd.sublist ?_
    simp only [List.flatten_cons, List.flatten_append, List.flatten_nil, List.append_nil, List.nil_append,
      List.cons_append]
    exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_append_left _ _))
  obtain ⟨In, On, Int, e, he, hIn, hOn, hp, hcl, steps⟩ :=
    linkRows_steps (T.strip f.shore) f.links f.leg d₁ [d₀] [] [] labsC ([[k₀, k₁, k₂]] ++ rest) hC hd₁ ndC
  have ndAll : (d₀ :: (In ++ [e] ++ On ++ Int) ++ [k₀, k₁, k₂]).Nodup := by
    refine (List.Perm.nodup_iff ?_).mp nd
    rw [List.perm_iff_count]; intro z
    have c := hp.count_eq z
    simp only [List.flatten_cons, List.flatten_append, List.flatten_nil, List.count_append, List.count_cons,
      List.count_nil, List.append_nil] at c ⊢
    omega
  have ne : k₀ ≠ e := fun h => by
    subst h
    simp [List.nodup_append, List.nodup_cons] at ndAll
  have fk : k₀ = flipEnd' e := eq_flipEnd'_of_name (by rw [hk₀, he]) ne
  refine ⟨On ++ [d₀] ++ In, [e, k₀] ++ Int, k₁, k₂, ?_, hk₁, hk₂, ?_, ?_, ⟨[d₀, d₁] :: labsC, k₀, by simp⟩, ?_⟩
  · have fl : ∀ l ∈ f.links, linkOuter l = l.2.1 ∧ linkInner l = l.1 := fun l hl => by
      simp [linkOuter, linkInner, flags l hl]
    rw [crossNames_eq]
    simp only [List.map_append, hOn, hIn, List.map_cons, List.map_nil, hd₀]
    rw [List.map_congr_left fun l hl => (fl l hl).1, List.map_congr_left fun l hl => (fl l hl).2]
  · rw [List.perm_iff_count]; intro z
    have c := hp.count_eq z
    simp only [List.flatten_cons, List.flatten_append, List.flatten_nil, List.count_append, List.count_cons,
      List.count_nil, List.append_nil] at c ⊢
    omega
  · intro x hx
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl fk.symm))
    · exact List.mem_cons.mpr (Or.inl (by rw [fk, flipEnd'_flipEnd']))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hcl x hx))
  · have st : LabelSteps flipEnd' ([d₀, d₁] :: (labsC ++ ([[k₀, k₁, k₂]] ++ rest)))
        ((d₀ :: (In ++ [e] ++ On)) :: ([[k₀, k₁, k₂]] ++ rest)) := by
      simpa [List.append_assoc] using steps
    refine (by simpa [List.append_assoc] using st : LabelSteps flipEnd' _ _).trans ?_
    refine .rotate _ (e :: (On ++ [d₀] ++ In)) _ _ ?_ ?_
    · have := List.isRotated_append (l := d₀ :: In) (l' := e :: On)
      simpa [List.append_assoc] using this
    rw [fk]
    have := LabelSteps.contract (p := flipEnd') e (On ++ [d₀] ++ In) [k₁, k₂] rest _ (.refl _)
    simpa [List.append_assoc] using this

/-- **The fringe leaves of a host path reduce to their rows** (Lemma 14.23): the label rows of the leaves `fs`, leaf by
leaf, reduce to one row `C ++ [u, v]` per leaf; the other labels are closed under mates. -/
theorem leavesRows_steps {K : Type} [Field K] [StarRing K] (T : ReplayTable K) :
    ∀ (fs : List FringeLeaf) (labss : List (List (List (ℕ × Bool)))) (rest : List (List (ℕ × Bool))),
    (∀ f ∈ fs, ∀ l ∈ f.links, l.2.2.2 = true) →
    List.Forall₂ (fun labs f => labs.map (List.map Prod.fst) =
      (FringeLeaf.nodes T f).map fun v => v.2.map Prod.fst) labss fs →
    labss.flatten.flatten.Nodup →
    ∃ (rs : List (List (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))) (Int : List (ℕ × Bool)),
      List.Forall₂ (fun r f => r.1.map Prod.fst = crossNames [f.input] f.links ∧ r.2.1.1 = f.hostIn ∧
        r.2.2.1 = f.hostOut) rs fs ∧
      List.Forall₂ (fun r labs => ∃ labs₀ k, labs = labs₀ ++ [[k, r.2.1, r.2.2]]) rs labss ∧
      labss.flatten.flatten.Perm ((rs.map fun r => r.1 ++ [r.2.1, r.2.2]).flatten ++ Int) ∧
      (∀ x ∈ Int, flipEnd' x ∈ Int) ∧
      LabelSteps flipEnd' (labss.flatten ++ rest) ((rs.map fun r => r.1 ++ [r.2.1, r.2.2]) ++ rest)
  | [], labss, rest, _, hn, _ => by
      obtain rfl := List.forall₂_nil_right_iff.mp hn
      exact ⟨[], [], List.Forall₂.nil, List.Forall₂.nil, by simp, fun x hx => absurd hx List.not_mem_nil,
        by simpa using LabelSteps.refl (p := flipEnd') rest⟩
  | f :: fs, labss, rest, flags, hn, nd => by
      obtain ⟨labs, labss', hn₀, hn', rfl⟩ := List.forall₂_cons_right_iff.mp hn
      have nd₀ : labs.flatten.Nodup := by
        rw [List.flatten_cons, List.flatten_append] at nd
        exact (List.nodup_append.mp nd).1
      have nd₁ : labss'.flatten.flatten.Nodup := by
        rw [List.flatten_cons, List.flatten_append] at nd
        exact (List.nodup_append.mp nd).2.1
      obtain ⟨C, Int, u, v, hC, hu, hv, hp, hc, hlast, st⟩ := leafRows_steps T f (flags f List.mem_cons_self) labs
        (labss'.flatten ++ rest) hn₀ nd₀
      obtain ⟨rs, Int', hrs, hrl, hp', hc', steps'⟩ := leavesRows_steps T fs labss' (rest ++ [C ++ [u, v]])
        (fun g hg => flags g (List.mem_cons_of_mem _ hg)) hn' nd₁
      refine ⟨(C, u, v) :: rs, Int ++ Int', List.Forall₂.cons ⟨hC, hu, hv⟩ hrs, List.Forall₂.cons hlast hrl,
        ?_, ?_, ?_⟩
      · rw [List.perm_iff_count]; intro z
        have c₁ := hp.count_eq z
        have c₂ := hp'.count_eq z
        simp only [List.flatten_cons, List.flatten_append, List.map_cons, List.count_append] at c₁ c₂ ⊢
        omega
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact List.mem_append_left _ (hc x h)
        · exact List.mem_append_right _ (hc' x h)
      · rw [List.flatten_cons, List.append_assoc]
        refine st.trans (.perm _ (labss'.flatten ++ (rest ++ [C ++ [u, v]])) _ ?_
          (steps'.trans (.perm _ _ _ ?_ (.refl _))))
        · rw [List.perm_iff_count]; intro z
          simp only [List.count_cons, List.count_append, List.count_nil]
          omega
        · rw [List.perm_iff_count]; intro z
          simp only [List.map_cons, List.count_cons, List.count_append, List.count_nil, List.cons_append]
          omega

/-- The outgoing `Y` ribbons of a non-empty chain are its middles and its last output. -/
theorem outs_perm_middles : ∀ (y : ℕ) (ts : List (ℕ × ℕ × ℕ)), ts ≠ [] →
    (ts.map (·.2.2)).Perm (chainOut y ts :: chainMiddles ts)
  | _, [], h => absurd rfl h
  | _, [(_, _, w)], _ => by simp [chainOut, chainMiddles]
  | _, (_, _, w) :: t :: rest, _ => by
      have ih := outs_perm_middles w (t :: rest) (List.cons_ne_nil _ _)
      simp only [List.map_cons, chainOut, chainMiddles] at ih ⊢
      exact (List.Perm.cons w ih).trans (List.Perm.swap _ _ _)

/-- The outer ribbons of a chain are distinct when its `Y` ribbons are. -/
theorem outer_nodup : ∀ links : List StripLink, (chainYs links).Nodup → (links.map linkOuter).Nodup
  | [], _ => List.nodup_nil
  | l :: ls, nd => by
      simp only [chainYs, List.flatMap_cons] at nd
      have nd' := List.nodup_append.mp nd
      refine List.nodup_cons.mpr ⟨fun h => ?_, outer_nodup ls nd'.2.1⟩
      obtain ⟨l', hl', e⟩ := List.mem_map.mp h
      have m₁ : linkOuter l ∈ [l.1, l.2.1] := by unfold linkOuter; split <;> simp
      have m₂ : linkOuter l' ∈ chainYs ls := by
        refine List.mem_flatMap.mpr ⟨l', hl', ?_⟩
        unfold linkOuter; split <;> simp
      exact nd'.2.2 _ m₁ _ (e ▸ m₂) rfl

/-- **The clearing of a stem keeps the drawing plane**, on the nodes given by `clearOpt_spec` (Section 14). -/
theorem clearOpt_isPlanar {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (wf : m.WellFormed)
    (s : Bool) (root : ℕ) (others : List ℕ) (links : List StripLink) (X : List MacroVertex)
    (hn : m.2.2.Perm ((copyNode T.L (root :: others) :: linkNodes (T.strip s) root links) ++ X))
    (nd : (others ++ (linkLegs root links ++ chainYs links)).Nodup) (B B' e₀ : ℕ)
    (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (ts : List (ℕ × ℕ × ℕ)) (tsne : ts ≠ []) (tsOthers : ts.map (·.1) = others) (tsOut : chainOut B ts = B')
    (tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst ∧ x ≠ B ∧ x ≠ B')
    (ndts : (ts.map (·.2.1) ++ chainMiddles ts).Nodup)
    (nodes : (T.clearOpt m s root links ts B B' e₀).2.2.Perm
      (X ++ (T.clearExtra m s links ts B B' e₀ ++ [copyNode T.L (linkEnd root links :: clearOthers links others ts)])))
    (planar : m.toMap.IsPlanar) : (T.clearOpt m s root links ts B B' e₀).toMap.IsPlanar := by
  by_cases hl : links = []
  · subst hl; simpa [clearOpt] using planar
  have outs := outs_perm_middles B ts tsne
  rw [tsOut] at outs
  have chainYsNd : (chainYs links).Nodup := (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.1
  refine Macro.isPlanar_clearRegion m _ wf T.L (T.strip s) root links ts B B' e₀ (m.crossAt (chainCross links)) X
    (by rw [tsOthers]; exact hn) ?_ tsne tsOut (outer_nodup links chainYsNd) ?_ ?_ planar
  · refine nodes.trans ?_
    simp only [clearExtra, clearOthers, hl, ↓reduceIte]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append, List.count_cons, List.count_nil, List.cons_append, List.nil_append]
    omega
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact BNew
    rcases List.mem_append.mp hx with h | h
    · exact (tsFresh x (List.mem_append_left _ h)).1
    · rcases List.mem_cons.mp (outs.subset h) with rfl | h
      · exact B'New
      · exact (tsFresh x (List.mem_append_right _ h)).1
  · have p : (B :: (ts.map (·.2.1) ++ ts.map (·.2.2))).Perm (B :: B' :: (ts.map (·.2.1) ++ chainMiddles ts)) := by
      refine List.Perm.cons _ ?_
      refine ((List.Perm.append_left _ outs).trans ?_)
      exact List.perm_middle
    refine p.nodup_iff.mpr ?_
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨fun h => (tsFresh _ h).2.2 rfl, ndts⟩⟩
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact BB' h
    · exact (tsFresh _ h).2.1 rfl

end SymPlGH.Record.Direct
