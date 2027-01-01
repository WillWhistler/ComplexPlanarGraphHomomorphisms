module

public import SymPlGH.Even.Direct.StemBundleStep
public import SymPlGH.Even.Direct.PassRegion

/-!
# The bundling of a chain of strips keeps the drawing plane

See Theorem 14.10 and Lemma 14.23 (consecutive strips on a physical edge are merged by a junction on each
side). The chain of strips on a leg, with the node `v₀` at the other end of its first leg (the
COPY node of a root, the corner of a corner leg), is replaced by one strip and the two junctions; the node `v₀` stays.
On port labels the old region contracts along the chain to the row `Q ++ In ++ [e] ++ On` (`linkRows_steps`: the other
labels of `v₀`, the inner ribbons, the last leg, the outer ribbons reversed); the new region contracts along the first
leg and the two bundles to the same row (`clearJoin_steps`). So the step refills a region by a plane filling of its
boundary (`Macro.isPlanar_of_regionSteps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- **Bundling a chain keeps the drawing plane** (Theorem 14.10 and Lemma 14.23): the node `v₀`
reading the first leg `r` of a
chain of strips, and the chain, are replaced by `v₀`, one strip `[r, B, end, B']` and the two junctions of the bundle. -/
theorem Macro.isPlanar_bundleRegion (m m' : Macro) (wf : m.WellFormed) (label r : ℕ) (links : List StripLink)
    (ne : links ≠ []) (v₀ : MacroVertex) (Q₁ Q₂ : List ℕ) (hv₀ : v₀.2.map Prod.fst = Q₁ ++ r :: Q₂)
    (B B' e₀ w : ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm ((v₀ :: linkNodes label r links) ++ X))
    (hn' : m'.2.2.Perm ((v₀ :: stripNode label r B B' (linkEnd r links) ::
      [bundleNode e₀ w B' (chainCross links), unbundleNode e₀ w B (chainPartner links) (chainCross links)]) ++ X))
    (nd : (linkLegs r links ++ chainYs links).Nodup)
    (BNew : B ∉ m.ribbonNames) (B'New : B' ∉ m.ribbonNames) (BB' : B ≠ B')
    (planar : m.toMap.IsPlanar) : m'.toMap.IsPlanar := by
  have ndL := (List.nodup_append.mp nd).1
  have ndOut : (links.map linkOuter).Nodup := outer_nodup links (List.nodup_append.mp nd).2.1
  have rY : r ∉ chainYs links := fun h => (List.nodup_append.mp nd).2.2 r (head_mem_linkLegs r links) r h rfl
  have rEnd : linkEnd r links ≠ r := by
    intro h
    have mem := linkEnd_mem_tail r links ne
    rw [h, ← linkLegs_tail_map r links] at mem
    rw [linkLegs_eq_cons_tail r links] at ndL
    exact (List.nodup_cons.mp ndL).1 mem
  have innerY : ∀ l ∈ links, linkInner l ∈ chainYs links := fun l hl =>
    List.mem_flatMap.mpr ⟨l, hl, by rcases linkInner_mem l with h | h <;> rw [h] <;> simp⟩
  have outerY : ∀ l ∈ links, linkOuter l ∈ chainYs links := fun l hl =>
    List.mem_flatMap.mpr ⟨l, hl, by rcases linkOuter_mem l with h | h <;> rw [h] <;> simp⟩
  have nameNe : ∀ a b : ℕ × Bool, a.1 ≠ b.1 → a ≠ b := fun a b h e => h (congrArg Prod.fst e)
  have flipNe : ∀ a : ℕ × Bool, a ≠ flipEnd' a := by
    rintro ⟨a₁, a₂⟩ e
    cases a₂ <;> simp [flipEnd'] at e
  refine Macro.isPlanar_of_regionSteps m m' wf _ _ X hn hn' ?_ planar
  intro labR labX hR hX ndLab mate
  have portName := labels_portName m wf _ X hn labR labX hR hX
  rw [List.map_cons] at hR
  obtain ⟨row₀, labs, rfl, h₀, hlabs⟩ := List.map_eq_cons_iff.mp hR
  rw [hv₀] at h₀
  obtain ⟨L₁, rest₁, rfl, hL₁, hrest⟩ := List.map_eq_append_iff.mp h₀
  obtain ⟨x, L₂, rfl, hx, hL₂⟩ := List.map_eq_cons_iff.mp hrest
  have rName : r ∈ m.ribbonNames := hx ▸ portName x (by simp)
  have Brx : B ≠ r := fun h => BNew (h ▸ rName)
  have B'rx : B' ≠ r := fun h => B'New (h ▸ rName)
  -- the rows of the old region
  have rot₀ : (L₁ ++ x :: L₂).IsRotated (L₂ ++ L₁ ++ [x]) := by
    have := List.isRotated_append (l := L₁ ++ [x]) (l' := L₂)
    simpa [List.append_assoc] using this
  have nd₁ : ((L₁ ++ x :: L₂) :: labs).flatten.Nodup := by
    have := ndLab
    rw [List.flatten_append] at this
    exact (List.nodup_append.mp this).1
  have nd₀ : ((L₂ ++ L₁ ++ [] ++ [x] ++ []) :: labs).flatten.Nodup := by
    refine (List.Perm.nodup_iff ?_).mp nd₁
    rw [List.perm_iff_count]; intro z
    simp only [List.flatten_cons, List.count_append, List.count_cons, List.count_nil, List.append_nil]
    omega
  obtain ⟨In, On, Int, e, he, hIn, hOn, hp, hcl, steps⟩ :=
    linkRows_steps label links r x (L₂ ++ L₁) [] [] labs [] hlabs hx nd₀
  -- the label `x` of the first leg is internal
  have xIn : x ∉ In := by
    intro h
    have hm : x.1 ∈ In.map Prod.fst := List.mem_map_of_mem h
    rw [hIn, hx] at hm
    obtain ⟨l, hl, el⟩ := List.mem_map.mp hm
    exact rY (el ▸ innerY l hl)
  have xOn : x ∉ On := by
    intro h
    have hm : x.1 ∈ On.map Prod.fst := List.mem_map_of_mem h
    rw [hOn, hx, List.mem_reverse] at hm
    obtain ⟨l, hl, el⟩ := List.mem_map.mp hm
    exact rY (el ▸ outerY l hl)
  have xe : x ≠ e := fun h => rEnd (by rw [← he, ← h, hx])
  have xInt : x ∈ Int := by
    have := hp.subset (List.mem_cons_self : x ∈ x :: labs.flatten)
    simp only [List.mem_append, List.mem_singleton] at this
    rcases this with ((h | h) | h) | h
    · exact absurd h xIn
    · exact absurd h xe
    · exact absurd h xOn
    · exact h
  have xInt' : flipEnd' x ∈ Int := hcl x xInt
  -- the new labels
  obtain ⟨labR', hlabR'⟩ : ∃ l : List (List (ℕ × Bool)), l =
      [L₁ ++ x :: L₂, [flipEnd' x, (B, false), e, (B', false)], flipEnd' (B', false) :: On,
        In ++ [flipEnd' (B, false)]] := ⟨_, rfl⟩
  obtain ⟨Bnd, hBnd⟩ : ∃ l : List (ℕ × Bool), l = L₁ ++ L₂ ++ In ++ [e] ++ On := ⟨_, rfl⟩
  obtain ⟨Int', hInt'⟩ : ∃ l : List (ℕ × Bool), l =
      [x, flipEnd' x, (B, false), flipEnd' (B, false), (B', false), flipEnd' (B', false)] := ⟨_, rfl⟩
  have pOld : ((L₁ ++ x :: L₂) :: labs).flatten.Perm (Bnd ++ Int) := by
    rw [List.perm_iff_count]; intro z
    have c := hp.count_eq z
    simp only [hBnd, List.flatten_cons, List.count_append, List.count_cons, List.count_nil] at c ⊢
    omega
  have pNew : labR'.flatten.Perm (Bnd ++ Int') := by
    rw [List.perm_iff_count]; intro z
    simp only [hlabR', hBnd, hInt', List.flatten_cons, List.flatten_nil, List.count_append, List.count_cons,
      List.count_nil, List.append_nil]
    omega
  have cInt' : ∀ y ∈ Int', flipEnd' y ∈ Int' := by
    intro y hy
    rw [hInt'] at hy ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
    rcases hy with h | h | h | h | h | h <;> rw [h] <;> simp [flipEnd'_flipEnd']
  have ndInt' : Int'.Nodup := by
    have f₁ : (flipEnd' x).1 = r := hx
    rw [hInt']
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or,
      not_false_eq_true]
    refine ⟨⟨flipNe x, nameNe _ _ (by rw [hx]; exact Brx.symm), nameNe _ _ (by rw [hx]; exact Brx.symm),
      nameNe _ _ (by rw [hx]; exact B'rx.symm), nameNe _ _ (by rw [hx]; exact B'rx.symm)⟩,
      ⟨nameNe _ _ (by rw [f₁]; exact Brx.symm), nameNe _ _ (by rw [f₁]; exact Brx.symm),
        nameNe _ _ (by rw [f₁]; exact B'rx.symm), nameNe _ _ (by rw [f₁]; exact B'rx.symm)⟩,
      ⟨flipNe _, nameNe _ _ BB', nameNe _ _ BB'⟩, ⟨nameNe _ _ BB', nameNe _ _ BB'⟩, flipNe _⟩
  have eqAll : (((L₁ ++ x :: L₂) :: labs) ++ labX).flatten.Perm ((Bnd ++ Int) ++ labX.flatten) := by
    rw [List.flatten_append]; exact pOld.append_right _
  have ndAll : ((Bnd ++ Int) ++ labX.flatten).Nodup := eqAll.nodup_iff.mp ndLab
  have inOld : ∀ z ∈ Bnd ++ labX.flatten, z ∈ (((L₁ ++ x :: L₂) :: labs) ++ labX).flatten := by
    intro z hz
    refine eqAll.symm.subset ?_
    rcases List.mem_append.mp hz with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ h
  have offInt : ∀ z ∈ Bnd ++ labX.flatten, z ∉ Int := by
    intro z hz hi
    rcases List.mem_append.mp hz with h | h
    · exact (List.nodup_append.mp (List.nodup_append.mp ndAll).1).2.2 z h z hi rfl
    · exact (List.nodup_append.mp ndAll).2.2 z (List.mem_append_right _ hi) z h rfl
  have offX : ∀ z ∈ Bnd ++ labX.flatten, z.1 ≠ x.1 := by
    intro z hz e'
    by_cases hzx : z = x
    · exact offInt z hz (hzx ▸ xInt)
    · exact offInt z hz (eq_flipEnd'_of_name e' hzx ▸ xInt')
  have fresh : ∀ y ∈ Int', ∀ z ∈ Bnd ++ labX.flatten, y.1 ≠ z.1 := by
    intro y hy z hz e'
    rw [hInt'] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h | h | h | h | h <;> rw [h] at e'
    · exact offX z hz e'.symm
    · exact offX z hz e'.symm
    · exact BNew (by rw [show B = z.1 from e']; exact portName z (inOld z hz))
    · exact BNew (by rw [show B = z.1 from e']; exact portName z (inOld z hz))
    · exact B'New (by rw [show B' = z.1 from e']; exact portName z (inOld z hz))
    · exact B'New (by rw [show B' = z.1 from e']; exact portName z (inOld z hz))
  have hcl' : ∀ y ∈ Int, flipEnd' y ∈ Int := hcl
  obtain ⟨nd', mate'⟩ := regionLabels_ok' ((L₁ ++ x :: L₂) :: labs) labR' labX Bnd Int Int' pOld pNew ndLab mate
    hcl' cInt' ndInt' fresh
  refine ⟨labR', L₂ ++ L₁ ++ In ++ [e] ++ On, ?_, nd', mate', ?_, ?_⟩
  · -- the names of the new rows
    have inner : (links.map fun l => chainPartner links (linkOuter l)) = links.map linkInner :=
      List.map_congr_left fun l hl => chainPartner_outer links ndOut l hl
    rw [hlabR']
    simp only [List.map_cons, List.map_nil, List.map_append]
    simp [bundleNode, unbundleNode, chainCross, stripNode, flipEnd', hv₀, hL₁, hx, hL₂, hOn, hIn, he,
      List.map_reverse, List.map_map, Function.comp_def, inner]
  · refine .rotate _ (L₂ ++ L₁ ++ [x]) _ _ rot₀ ?_
    simpa [List.append_assoc] using steps
  · rw [hlabR']
    refine .rotate _ (x :: (L₂ ++ L₁)) _ _ ?_ ?_
    · have := List.isRotated_append (l := L₁) (l' := x :: L₂)
      simpa [List.append_assoc] using this
    refine .contract x (L₂ ++ L₁) [(B, false), e, (B', false)] _ _ ?_
    refine .perm _ (((L₂ ++ L₁) ++ [(B, false), e, (B', false)]) :: (In ++ [flipEnd' (B, false)]) ::
      (flipEnd' (B', false) :: On) :: []) _ (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
    have := clearJoin_steps flipEnd' (L₂ ++ L₁) In On (B, false) e (B', false) []
    simpa [List.append_assoc] using this

/-- **The other end of the first leg of a chain** (Section 14): in a well-formed drawing whose nodes
are a chain of strips
from the leg `r` and the nodes `X`, some node of `X` reads `r`. -/
theorem exists_firstLeg_node (m : Macro) (wf : m.WellFormed) (label r : ℕ) (links : List StripLink) (ne : links ≠ [])
    (X : List MacroVertex) (hn : m.2.2.Perm (linkNodes label r links ++ X))
    (nd : (linkLegs r links ++ chainYs links).Nodup) : ∃ v₀ ∈ X, r ∈ v₀.2.map Prod.fst := by
  have ndL := (List.nodup_append.mp nd).1
  have rY : r ∉ chainYs links := fun h => (List.nodup_append.mp nd).2.2 r (head_mem_linkLegs r links) r h rfl
  obtain ⟨⟨y₁, y₂, next, fr⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil ne
  have first : (if fr then stripNode label r y₁ y₂ next else stripNode label next y₁ y₂ r) ∈ m.2.2 :=
    hn.symm.subset (List.mem_append_left _ (by simp [linkNodes]))
  have rPort : r ∈ (if fr then stripNode label r y₁ y₂ next else stripNode label next y₁ y₂ r).2.map Prod.fst := by
    cases fr <;> simp [stripNode]
  obtain ⟨q, hq, hqr⟩ := List.mem_map.mp rPort
  have rName : r ∈ m.ribbonNames := hqr ▸ wf.ports _ first q hq
  have two := wf.twice r rName
  have split : (m.2.2.flatMap fun v => v.2.map Prod.fst).count r =
      ((linkNodes label r ((y₁, y₂, next, fr) :: rest)).flatMap fun v => v.2.map Prod.fst).count r +
        (X.flatMap fun v => v.2.map Prod.fst).count r := by
    rw [(hn.flatMap_right _).count_eq, List.flatMap_append, List.count_append]
  have chainCount : ((linkNodes label r ((y₁, y₂, next, fr) :: rest)).flatMap fun v => v.2.map Prod.fst).count r ≤ 1 := by
    have p := (linkNodes_portList label r ((y₁, y₂, next, fr) :: rest)).count_eq r
    have hp : ((linkNodes label r ((y₁, y₂, next, fr) :: rest)).flatMap fun v => v.2.map Prod.fst) =
        portList (linkNodes label r ((y₁, y₂, next, fr) :: rest)) := rfl
    have hc := linkLegs_eq_cons_tail r ((y₁, y₂, next, fr) :: rest)
    have c₂ : r ∉ (linkLegs r ((y₁, y₂, next, fr) :: rest)).tail := by
      intro h
      rw [hc] at ndL
      exact (List.nodup_cons.mp ndL).1 h
    have c₃ : r ∉ ((y₁, y₂, next, fr) :: rest).flatMap fun l => [l.1, l.2.1] := rY
    rw [hp, p, List.count_append, List.count_append, List.count_eq_zero.mpr c₂, List.count_eq_zero.mpr c₃,
      Nat.add_zero]
    exact ((List.dropLast_sublist _).count_le r).trans (List.count_eq_one_of_mem ndL (head_mem_linkLegs r _)).le
  have pos : 0 < (X.flatMap fun v => v.2.map Prod.fst).count r := by omega
  obtain ⟨v, hv, hrv⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp pos)
  exact ⟨v, hv, hrv⟩

/-- **Bundling a chain keeps the drawing plane** (Theorem 14.10 and Lemma 14.23), for the nodes after the bundling. -/
theorem Macro.isPlanar_bundleChain (m m' : Macro) (wf : m.WellFormed) (label r : ℕ) (links : List StripLink)
    (ne : links ≠ []) (B B' e₀ w : ℕ) (X : List MacroVertex) (hn : m.2.2.Perm (linkNodes label r links ++ X))
    (hn' : m'.2.2.Perm (X ++ (stripNode label r B B' (linkEnd r links) ::
      [bundleNode e₀ w B' (chainCross links), unbundleNode e₀ w B (chainPartner links) (chainCross links)])))
    (nd : (linkLegs r links ++ chainYs links).Nodup)
    (BNew : B ∉ m.ribbonNames) (B'New : B' ∉ m.ribbonNames) (BB' : B ≠ B')
    (planar : m.toMap.IsPlanar) : m'.toMap.IsPlanar := by
  obtain ⟨v₀, hv, hr⟩ := exists_firstLeg_node m wf label r links ne X hn nd
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hv
  obtain ⟨Q₁, Q₂, hQ⟩ := List.append_of_mem hr
  refine Macro.isPlanar_bundleRegion m m' wf label r links ne v₀ Q₁ Q₂ hQ B B' e₀ w (s ++ t) (hn.trans ?_)
    (hn'.trans ?_) nd BNew B'New BB' planar
  · rw [List.perm_iff_count]; intro z
    simp only [List.count_append, List.count_cons]
    omega
  · rw [List.perm_iff_count]; intro z
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The bundling step keeps the drawing plane** (Theorem 14.10 and Lemma 14.23). -/
theorem bundleChainStep_isPlanar (m : Macro) (wf : m.WellFormed) (s : Bool) (r : ℕ) (links : List StripLink)
    (ne : links ≠ []) (X : List MacroVertex) (hn : m.2.2.Perm (linkNodes (T.strip s) r links ++ X))
    (nd : (linkLegs r links ++ chainYs links).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) r links)
    (B B' e₀ : ℕ) (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) (planar : m.toMap.IsPlanar) :
    (T.bundleChainStep m s r links B B' e₀).toMap.IsPlanar := by
  obtain ⟨-, -, n', -⟩ := T.bundleChain_layout m wf s r links ne X hn nd cw B B' e₀ BNew B'New BB' empty helen
  exact Macro.isPlanar_bundleChain m _ wf (T.strip s) r links ne B B' e₀ _ X hn n' nd BNew B'New BB' planar

end ReplayTable

end SymPlGH.Record.Direct
