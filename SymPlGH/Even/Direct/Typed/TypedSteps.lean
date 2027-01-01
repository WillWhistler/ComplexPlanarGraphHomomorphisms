module

public import SymPlGH.Even.Direct.Typed.TypedCarried
public import SymPlGH.Even.Direct.White.WhiteBigonWriter
public import SymPlGH.Even.Direct.JunctionTyped

/-!
# Writer steps that keep the route typing

Lemmas 14.23 and 14.34. A step of a writer keeps the typing
of the route (`TypedStep`) when it extends the word program and every node of the new drawing is carried from the
old drawing (the same kind, the same words at its ports) or is a new node written at the listed types whose recipe
reads addresses of the word program (`NodeTypedIn`). Typed steps compose without any well-formedness of the middle
drawing (`TypedStep.trans`), and a typed step from a route-typed well-formed state gives a route-typed state
(`routeTyped_of_typedStep`).

* `typedStep_of_perm`: the nodes outside a region `R` are kept, the ribbons with both ports in `R` are the only ones
  whose words change; `typedStep_of_perm'`: a new node may also be carried from a node of `R`.
* `typedStep_replaceRegion`, `typedStep_replaceRegion'`, `typedStep_rename`, `typedStep_extendWords`,
  `typedStep_mergeRegion`.
* `nodeTypedIn_coupon`: a coupon of list `1`; `nodeTypedIn_decoder`: a decoder at the type of its input word and its
  leg; `nodeTypedIn_bundle`, `nodeTypedIn_unbundle`: the grouping junctions.
* `ReplayTable.PhysicalOne`: the physical labels COPY, the corners and the strips are of list `1`. A decoder is no
  such label: in an island core it is a completed local map of kind (F) with its own list variables (Section 14), and
  the nodes of a fringe leaf are typed when its decoder node is (`ReplayTable.PhysicalOne.leaf`), or carried with it
  (`ReplayTable.PhysicalOne.leaf_carried`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A node written at the listed types whose recipe reads addresses of the word program of `d`. -/
def NodeTypedIn (R : RouteTyping) (d : Macro) (v : MacroVertex) : Prop :=
  NodeTypedAt T R d v ∧ ∀ recipe, v.1 = .inr recipe → recipe.Within d.1.length

/-- **A step keeps the typing of the route** (for Lemma 14.13): the word program of `d'` extends that of `d`, and
every node of `d'` is carried from `d` or written at the listed types. -/
def TypedStep (R : RouteTyping) (d d' : Macro) : Prop :=
  (∃ more : WordProgram, d'.1 = d.1 ++ more) ∧ CarriedFrom d d' (NodeTypedIn T R d')

/-- Every datum is a typed step of itself. -/
theorem typedStep_refl (R : RouteTyping) (d : Macro) : TypedStep T R d d :=
  ⟨⟨[],by simp⟩,fun v hv => Or.inl ⟨v,hv,rfl,rfl⟩⟩

/-- **Typed steps compose** (Lemma 14.34). -/
theorem TypedStep.trans {R : RouteTyping} {d₁ d₂ d₃ : Macro} (h₁ : TypedStep T R d₁ d₂) (h₂ : TypedStep T R d₂ d₃) :
    TypedStep T R d₁ d₃ := by
  obtain ⟨⟨more₁,e₁⟩,c₁⟩ := h₁
  obtain ⟨⟨more₂,e₂⟩,c₂⟩ := h₂
  refine ⟨⟨more₁ ++ more₂,by rw [e₂,e₁,List.append_assoc]⟩,(c₁.trans c₂).mono fun v h => h.elim id ?_⟩
  rintro ⟨u,-,⟨hn,hin⟩,hk,hw⟩
  have le : d₂.1.length ≤ d₃.1.length := by rw [e₂]; simp
  refine ⟨nodeTypedAt_carried T R d₂ d₃ more₂ e₂ u v hn hk hw hin,fun recipe hr =>
    Expr.Within.mono le (hin recipe (hk.symm.trans hr))⟩

/-- **A typed step from a route-typed state** (for Lemma 14.13). -/
theorem routeTyped_of_typedStep (R : RouteTyping) (s s' : MacroState) (h : s.RouteTyped T R) (wf : s.1.WellFormed)
    (step : TypedStep T R s.1 s'.1) : s'.RouteTyped T R := by
  obtain ⟨⟨more,ext⟩,c⟩ := step
  exact routeTyped_of_nodes T R s s' h wf more ext fun v' hv' => (c v' hv').imp id fun h => h.1

/-- **The nodes outside a region are carried, and a new node is carried from the region or written at the listed
types** (Section 14): when the nodes of `d` are those of a region `R` and others `X`, the nodes of `d'` are `X` and new
nodes `N`, and the words change only on ribbons with both ports in `R`. -/
theorem typedStep_of_perm' (R : RouteTyping) {m m' : Macro} (wf : m.WellFormed) {Rg X N : List MacroVertex}
    {Rm : List ℕ} (ext : ∃ more : WordProgram, m'.1 = m.1 ++ more)
    (hn : m.2.2.Perm (Rg ++ X)) (hn' : m'.2.2.Perm (X ++ N)) (two : ∀ e ∈ Rm, (portList Rg).count e = 2)
    (keep : ∀ e ∈ m.2.1.map Prod.fst, e ∉ Rm → macroWord m' e = macroWord m e)
    (new : ∀ v ∈ N, (∃ u ∈ Rg, v.1 = u.1 ∧ portWords m' v = portWords m u) ∨ NodeTypedIn T R m' v) :
    TypedStep T R m m' := by
  refine ⟨ext,fun v' hv' => ?_⟩
  rcases List.mem_append.mp (hn'.subset hv') with hx | hN
  · have hm : v' ∈ m.2.2 := hn.symm.subset (List.mem_append_right _ hx)
    refine Or.inl ⟨v',hm,rfl,portWords_congr v' fun p hp => keep p.1 (wf.ports v' hm p hp) fun hR => ?_⟩
    have total : (portList m.2.2).count p.1 = (portList Rg).count p.1 + (portList X).count p.1 := by
      have := (hn.flatMap_right (fun v : MacroVertex => v.2.map Prod.fst)).count_eq p.1
      simp only [List.flatMap_append,List.count_append] at this
      exact this
    have twice : (portList m.2.2).count p.1 = 2 := wf.twice p.1 (wf.ports v' hm p hp)
    have pos : 1 ≤ (portList X).count p.1 :=
      one_le_count (List.mem_flatMap.mpr ⟨v',hx,List.mem_map_of_mem hp⟩)
    have := two p.1 hR
    omega
  · rcases new v' hN with ⟨u,hu,hk,hw⟩ | h
    · exact Or.inl ⟨u,hn.symm.subset (List.mem_append_left _ hu),hk,hw⟩
    · exact Or.inr h

/-- **A region replacement is a typed step** when the internal ribbons have both ports in the region, a fresh name
already in the drawing is internal, and every new node is carried from a node of the region (the same kind, the same
words at its ports) or written at the listed types. -/
theorem typedStep_replaceRegion' (R : RouteTyping) (m : Macro) (wf : m.WellFormed) (Rg Rg' : List MacroVertex)
    (I : List ℕ) (fresh : List (ℕ × ℕ)) (sub : Rg.Subperm m.2.2) (two : ∀ e ∈ I, (portList Rg).count e = 2)
    (freshOut : ∀ e ∈ fresh.map Prod.fst, e ∈ m.2.1.map Prod.fst → e ∈ I)
    (new : ∀ v ∈ Rg', (∃ u ∈ Rg, v.1 = u.1 ∧ portWords (m.replaceRegion Rg Rg' I fresh) v = portWords m u) ∨
      NodeTypedIn T R (m.replaceRegion Rg Rg' I fresh) v) :
    TypedStep T R m (m.replaceRegion Rg Rg' I fresh) := by
  have hn : m.2.2.Perm (Rg ++ eraseAll m.2.2 Rg) :=
    (List.perm_append_comm.trans (eraseAll_append_perm m.2.2 Rg sub)).symm
  exact typedStep_of_perm' T R wf ⟨[],by simp [Macro.replaceRegion]⟩ hn (List.Perm.refl _) two
    (fun e he hI => macroWord_replaceRegion m Rg Rg' I fresh e hI fun hf => hI (freshOut e hf he)) new

/-- **A region replacement is a typed step** when the internal ribbons have both ports in the region, a fresh name
already in the drawing is internal, and the new nodes are written at the listed types. -/
theorem typedStep_replaceRegion (R : RouteTyping) (m : Macro) (wf : m.WellFormed) (Rg Rg' : List MacroVertex)
    (I : List ℕ) (fresh : List (ℕ × ℕ)) (sub : Rg.Subperm m.2.2) (two : ∀ e ∈ I, (portList Rg).count e = 2)
    (freshOut : ∀ e ∈ fresh.map Prod.fst, e ∈ m.2.1.map Prod.fst → e ∈ I)
    (new : ∀ v ∈ Rg', NodeTypedIn T R (m.replaceRegion Rg Rg' I fresh) v) :
    TypedStep T R m (m.replaceRegion Rg Rg' I fresh) :=
  typedStep_replaceRegion' T R m wf Rg Rg' I fresh sub two freshOut fun v hv => Or.inr (new v hv)

/-- **A renaming by an injective map is a typed step.** -/
theorem typedStep_rename (R : RouteTyping) (m : Macro) (σ : ℕ → ℕ) (inj : Function.Injective σ) :
    TypedStep T R m (m.rename σ) :=
  ⟨⟨[],by simp [Macro.rename]⟩,carriedFrom_rename m σ inj _⟩

/-- **An extension of the word program is a typed step.** -/
theorem typedStep_extendWords (R : RouteTyping) (m : Macro) (wf : m.WellFormed) (more : WordProgram) :
    TypedStep T R m (m.extendWords more) :=
  ⟨⟨more,rfl⟩,carriedFrom_extendWords m wf more _⟩

/-- **A merge of ribbons with equal words is a typed step** when the internal ribbons have both ports in the
merged region. -/
theorem typedStep_mergeRegion (R : RouteTyping) (m : Macro) (wf : m.WellFormed) (Rg : List MacroVertex) (I : List ℕ)
    (pairs : List (ℕ × ℕ)) (sub : Rg.Subperm m.2.2) (two : ∀ e ∈ I, (portList Rg).count e = 2)
    (words : ∀ p ∈ pairs, macroWord m p.2 = macroWord m p.1)
    (fstKept : ∀ p ∈ pairs, p.1 ∉ I ∧ p.1 ∉ pairs.map Prod.snd)
    (ndP : (pairs.map Prod.fst ++ pairs.map Prod.snd).Nodup) :
    TypedStep T R m (m.mergeRegion Rg I pairs) :=
  ⟨⟨[],by simp [Macro.mergeRegion]⟩,carriedFrom_mergeRegion m Rg I pairs sub
    (fun v hv p hp hI => eraseAll_away m wf Rg sub p.1 (two p.1 hI) v hv (List.mem_map_of_mem hp))
    words fstKept ndP _⟩

/-- **A coupon of list `1` is written at the listed types**: a coupon node is no owner, so only its own label is
read. -/
theorem nodeTypedIn_coupon (R : RouteTyping) (d : Macro) (v : MacroVertex) (l : ℕ) (hv : v.1 = .inl l)
    (one : R.listOne l = true) : NodeTypedIn T R d v := by
  refine ⟨⟨fun l' hl' hlo => ?_,fun recipe hr => by rw [hv] at hr; cases hr⟩,fun recipe hr => by
    rw [hv] at hr; cases hr⟩
  rw [hv] at hl'
  cases hl'
  rw [one] at hlo
  cases hlo

/-- **A decoder node is written at the listed types** (Lemmas 14.13 and 14.37) when its label, if not of list `1`, is
an
old or a further label whose listed types contain the type of its input word followed by its leg. -/
theorem nodeTypedIn_decoder (R : RouteTyping) (d : Macro) (δ input leg : ℕ)
    (listed : R.listOne δ = false →
      (([] : Word), macroWord d input ++ macroWord d leg) ∈ R.types δ ∧ (δ ∈ T.oldLabels ∨ δ ∈ R.extraLabels)) :
    NodeTypedIn T R d (decoderNode δ input leg) := by
  refine ⟨⟨fun l hl hlo => ?_,fun recipe hr => by simp [decoderNode] at hr⟩,fun recipe hr => by
    simp [decoderNode] at hr⟩
  simp only [decoderNode,Sum.inl.injEq] at hl
  subst hl
  simpa [decoderNode,portWord] using listed hlo

/-- **The bundling junction is written at the listed types** (Lemma 14.23): its recipe is the cup of the concatenated
word of the crossings, with no coupon, so the clauses on the coupons of owners (among them the one-strand clause of
COPY) hold with nothing to check. -/
theorem nodeTypedIn_bundle (R : RouteTyping) (d : Macro) (e₀ w B : ℕ) (ξ : List (ℕ × Bool))
    (empty : d.1.word e₀ = []) (he₀ : e₀ < d.1.length) (hwl : w < d.1.length)
    (hw : d.1.word w = crossWord (macroWord d) ξ) (wB : macroWord d B = crossWord (macroWord d) ξ) :
    NodeTypedIn T R d (bundleNode e₀ w B ξ) := by
  refine ⟨⟨fun l hl => by simp [bundleNode] at hl,fun recipe hr => ?_⟩,fun recipe hr => ?_⟩
  · simp only [bundleNode,Sum.inr.injEq] at hr
    subst hr
    exact ⟨bundleNode_typed d.1 (macroWord d) e₀ w B ξ empty hw wB,fun c hc => by
      simp [junctionRecipe,recipeTriples] at hc⟩
  · simp only [bundleNode,Sum.inr.injEq] at hr
    subst hr
    exact ⟨⟨he₀,he₀⟩,hwl⟩

/-- **The unbundling junction is written at the listed types** (Lemma 14.23); its recipe has no coupon, as for the
bundling junction. -/
theorem nodeTypedIn_unbundle (R : RouteTyping) (d : Macro) (e₀ w B' : ℕ) (σ : ℕ → ℕ) (ξ : List (ℕ × Bool))
    (empty : d.1.word e₀ = []) (he₀ : e₀ < d.1.length) (hwl : w < d.1.length)
    (hw : d.1.word w = crossWord (macroWord d) ξ) (wB' : macroWord d B' = crossWord (macroWord d) ξ)
    (wσ : ∀ e ∈ ξ.map Prod.fst, macroWord d (σ e) = macroWord d e) :
    NodeTypedIn T R d (unbundleNode e₀ w B' σ ξ) := by
  refine ⟨⟨fun l hl => by simp [unbundleNode] at hl,fun recipe hr => ?_⟩,fun recipe hr => ?_⟩
  · simp only [unbundleNode,Sum.inr.injEq] at hr
    subst hr
    exact ⟨unbundleNode_typed d.1 (macroWord d) e₀ w B' σ ξ empty hw wB' wσ,fun c hc => by
      simp [junctionRecipe,recipeTriples] at hc⟩
  · simp only [unbundleNode,Sum.inr.injEq] at hr
    subst hr
    exact ⟨⟨he₀,he₀⟩,hwl⟩

namespace ReplayTable

/-- **The physical labels are of list `1`** (for Lemma 14.13): COPY, the corners and the strips. A
decoder is no such label:
in an island core it is a completed local map of kind (F) with its own list variables (Lemma 14.37). -/
def PhysicalOne (R : RouteTyping) : Prop :=
  R.listOne T.L.copy = true ∧ (∀ s, R.listOne (T.L.corner s) = true) ∧ ∀ s, R.listOne (T.strip s) = true

variable {T}

/-- Copy nodes are typed in the route for physical letters of weight one. -/
theorem PhysicalOne.copy {R : RouteTyping} (h : T.PhysicalOne R) (d : Macro) (legs : List ℕ) :
    NodeTypedIn T R d (copyNode T.L legs) :=
  nodeTypedIn_coupon T R d _ T.L.copy rfl h.1

/-- Corner nodes are typed in the route for physical letters of weight one. -/
theorem PhysicalOne.corner {R : RouteTyping} (h : T.PhysicalOne R) (d : Macro) (s : Bool) (ℓ a b : ℕ) :
    NodeTypedIn T R d (cornerNode (T.L.corner s) ℓ a b) :=
  nodeTypedIn_coupon T R d _ (T.L.corner s) rfl (h.2.1 s)

/-- Strip nodes are typed in the route for physical letters of weight one. -/
theorem PhysicalOne.strip {R : RouteTyping} (h : T.PhysicalOne R) (d : Macro) (s : Bool) (a b c e : ℕ) :
    NodeTypedIn T R d (stripNode (T.strip s) a b c e) :=
  nodeTypedIn_coupon T R d _ (T.strip s) rfl (h.2.2 s)

/-- Link nodes are typed in the route for physical letters of weight one. -/
theorem PhysicalOne.links {R : RouteTyping} (h : T.PhysicalOne R) (d : Macro) (s : Bool) :
    ∀ (prev : ℕ) (links : List StripLink), ∀ v ∈ linkNodes (T.strip s) prev links, NodeTypedIn T R d v
  | _, [], v, hv => absurd hv List.not_mem_nil
  | prev, (y₁,y₂,next,fr) :: rest, v, hv => by
      simp only [linkNodes,List.mem_cons] at hv
      rcases hv with rfl | hv
      · split_ifs <;> exact h.strip d s _ _ _ _
      · exact h.links d s next rest v hv

/-- Strip chain nodes are typed in the route for physical letters of weight one. -/
theorem PhysicalOne.chain {R : RouteTyping} (h : T.PhysicalOne R) (d : Macro) (s : Bool) :
    ∀ (y : ℕ) (ts : List (ℕ × ℕ × ℕ)), ∀ v ∈ stripChain (T.strip s) y ts, NodeTypedIn T R d v
  | _, [], v, hv => absurd hv List.not_mem_nil
  | y, (o,f,w) :: rest, v, hv => by
      change v ∈ stripNode (T.strip s) o y w f :: stripChain (T.strip s) w rest at hv
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact h.strip d s _ _ _ _
      · exact h.chain d s w rest v hv

/-- **The strips and the corner of a fringe leaf are written at the listed types.** -/
theorem PhysicalOne.leaf_body {R : RouteTyping} (h : T.PhysicalOne R) (d : Macro) (f : FringeLeaf) :
    ∀ v ∈ FringeLeaf.nodes T f, v ≠ decoderNode f.decoder f.input f.leg → NodeTypedIn T R d v := by
  intro v hv hne
  simp only [FringeLeaf.nodes,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | hv | rfl
  · exact absurd rfl hne
  · exact h.links d f.shore f.leg f.links v hv
  · exact h.corner d _ _ _ _

/-- **The nodes of a fringe leaf are written at the listed types** when its decoder node is. -/
theorem PhysicalOne.leaf {R : RouteTyping} (h : T.PhysicalOne R) (d : Macro) (f : FringeLeaf)
    (hdec : NodeTypedIn T R d (decoderNode f.decoder f.input f.leg)) :
    ∀ v ∈ FringeLeaf.nodes T f, NodeTypedIn T R d v := by
  intro v hv
  by_cases hne : v = decoderNode f.decoder f.input f.leg
  · rw [hne]
    exact hdec
  · exact h.leaf_body d f v hv hne

/-- The nodes of a fringe path are typed in the route for physical letters of weight one. -/
theorem PhysicalOne.path {R : RouteTyping} (h : T.PhysicalOne R) (d : Macro) (fs : List FringeLeaf)
    (hdec : ∀ f ∈ fs, NodeTypedIn T R d (decoderNode f.decoder f.input f.leg)) :
    ∀ v ∈ fs.flatMap (FringeLeaf.nodes T), NodeTypedIn T R d v := by
  intro v hv
  obtain ⟨f,hf,hv⟩ := List.mem_flatMap.mp hv
  exact h.leaf d f (hdec f hf) v hv

/-- **The nodes of a fringe leaf are carried or written at the listed types** when its decoder node is a node of a
region with the same words at its ports: the decoder node is carried, the strips and the corner are of list `1`. -/
theorem PhysicalOne.leaf_carried {R : RouteTyping} (h : T.PhysicalOne R) (m m' : Macro) (Rg : List MacroVertex)
    (f : FringeLeaf) (hmem : decoderNode f.decoder f.input f.leg ∈ Rg)
    (hw : portWords m' (decoderNode f.decoder f.input f.leg) = portWords m (decoderNode f.decoder f.input f.leg)) :
    ∀ v ∈ FringeLeaf.nodes T f, (∃ u ∈ Rg, v.1 = u.1 ∧ portWords m' v = portWords m u) ∨ NodeTypedIn T R m' v := by
  intro v hv
  by_cases hne : v = decoderNode f.decoder f.input f.leg
  · subst hne
    exact Or.inl ⟨_,hmem,rfl,hw⟩
  · exact Or.inr (h.leaf_body m' f v hv hne)

end ReplayTable

end SymPlGH.Record.Direct
