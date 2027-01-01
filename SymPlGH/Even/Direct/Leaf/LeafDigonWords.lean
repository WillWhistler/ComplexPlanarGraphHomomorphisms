module

public import SymPlGH.Even.Direct.Leaf.LeafDigonGrafts
public import SymPlGH.Even.Direct.Leaf.LeafDigonFrame
public import SymPlGH.Even.Direct.StemBundleStep
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextADrawing

/-!
# The words of the grafted decoders of the digon

See Section 14. A graft writes the cut piece `y_m` of the wire
of the strip of its endpoint with the word of the wire and the new leg `g` with the word of the leg of the leaf; the
legs of the leaf keep their words (`graftAfter_freshWords`, `graftBefore_freshWords`). So the decoder grafted from a
leaf of the interval has its strand letter on its legs and one old word based at the source one on the two `Y` ribbons
of each strip of its chain, its input old and based (`GraftWords`). For a graft just before the corner of a leaf this
holds at every drawing whose named ribbons are distinct (`graftBefore_graftWords`), and the ribbons of the grafted
decoder lie outside every frame among the other ribbons (`graftBefore_frame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The words of a grafted decoder** (Section 14): a decoder of its shore whose chain carries its strand letter
on its legs and one old word based at the source one on the two `Y` ribbons of each strip, and whose input word is old
and based at the source one. -/
def GraftWords (word : ℕ → Word) (g : GraftedDecoder) : Prop :=
  g.decoder ∈ T.decoders g.shore ∧
    ChainWords word T.oldLetters T.letterPath (T.L.strand g.shore) g.root g.links ∧
    (∀ a ∈ word g.input, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (word g.input)

/-- The words of a grafted decoder depend only on the words of its ribbons. -/
theorem GraftWords.congr {word word' : ℕ → Word} {g : GraftedDecoder} (h : T.GraftWords word g)
    (e : ∀ x ∈ g.input :: (linkLegs g.root g.links ++ g.links.flatMap fun l => [l.1,l.2.1]), word' x = word x) :
    T.GraftWords word' g := by
  obtain ⟨dec,⟨legs,ys⟩,oi,ob⟩ := h
  refine ⟨dec,⟨fun x hx => ?_,fun l hl => ?_⟩,?_,?_⟩
  · rw [e x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))]; exact legs x hx
  · have e₁ := e l.1 (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)))
    have e₂ := e l.2.1 (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)))
    rw [e₁,e₂]; exact ys l hl
  · rw [e g.input List.mem_cons_self]; exact oi
  · rw [e g.input List.mem_cons_self]; exact ob

/-- **The words written by a graft after the corner of `A`** (Lemma 14.9): the cut piece `y_m` carries the word of the
wire `y₁`, the new leg `g` that of the leg of the leaf, and the legs of the leaf keep theirs. -/
theorem graftAfter_freshWords (m : Macro) (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ)
    (others : List ℕ) (nd : (nA :: ℓA :: ym :: (linkLegs f.leg f.links ++ [g])).Nodup)
    (ymNew : ym ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst) :
    macroWord (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others) ym = macroWord m y₁ ∧
      macroWord (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others) g = macroWord m f.leg ∧
      ∀ e ∈ linkLegs f.leg f.links,
        macroWord (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others) e = macroWord m e := by
  have ndF : ((graftFresh m f nA ℓA ym y₁ g).map Prod.fst).Nodup := by rw [graftFresh_names]; exact nd
  refine ⟨?_,?_,fun e he => ?_⟩
  · exact macroWord_replaceRegion_fresh m _ _ _ _ ndF ym (m.address y₁) (by simp [graftFresh])
      (fun h => absurd h ymNew)
  · exact macroWord_replaceRegion_fresh m _ _ _ _ ndF g (m.address f.leg) (by simp [graftFresh])
      (fun h => absurd h gNew)
  · exact macroWord_replaceRegion_fresh m _ _ _ _ ndF e (m.address e) (by simp [graftFresh,he])
      (fun _ => by simp [he])

/-- **The words written by a graft before the corner of `A`** (Lemma 14.9): the cut piece `y_m` carries the word of the
wire `y₂`, the new leg `g` that of the leg of the leaf, and the legs of the leaf keep theirs. -/
theorem graftBefore_freshWords (m : Macro) (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ)
    (others : List ℕ) (nd : (nA :: ℓA :: ym :: (linkLegs f.leg f.links ++ [g])).Nodup)
    (ymNew : ym ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst) :
    macroWord (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others) ym = macroWord m y₂ ∧
      macroWord (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others) g = macroWord m f.leg ∧
      ∀ e ∈ linkLegs f.leg f.links,
        macroWord (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others) e = macroWord m e := by
  have ndF : ((graftFresh m f nA ℓA ym y₂ g).map Prod.fst).Nodup := by rw [graftFresh_names]; exact nd
  refine ⟨?_,?_,fun e he => ?_⟩
  · exact macroWord_replaceRegion_fresh m _ _ _ _ ndF ym (m.address y₂) (by simp [graftFresh])
      (fun h => absurd h ymNew)
  · exact macroWord_replaceRegion_fresh m _ _ _ _ ndF g (m.address f.leg) (by simp [graftFresh])
      (fun h => absurd h gNew)
  · exact macroWord_replaceRegion_fresh m _ _ _ _ ndF e (m.address e) (by simp [graftFresh,he])
      (fun _ => by simp [he])

/-- The chain of a grafted decoder read from its new leg is that of the leaf extended by the strip of the graft. -/
theorem graftOf_graftWords (word : ℕ → Word) (f : FringeLeaf) (y y' g : ℕ) (dec : f.decoder ∈ T.decoders f.shore)
    (cw : ChainWords word T.oldLetters T.letterPath (T.L.strand f.shore) f.leg (f.links ++ [(y,y',g,true)]))
    (oi : ∀ a ∈ word f.input, a.1 ∈ T.oldLetters) (ob : PathChain T.letterPath 1 (word f.input)) :
    T.GraftWords word (graftOf f y y' g) := by
  have r := revLinks_chainWords cw
  rw [linkEnd_append'] at r
  exact ⟨dec,r,oi,ob⟩

/-- **The decoder grafted just after the corner of the hub has the words of a grafted decoder** (Lemma 14.9). -/
theorem sweepStateT_after_graftWords (m : Macro) (s : Bool) (U V : GraftSide) (uIn vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn f.hostIn vIn (f :: rest) base e₀ k X) :
    T.GraftWords (macroWord (T.graftAfter m s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut
      (sweepName base k 1) U.others)) (graftOf f U.y₁ (sweepName base k 0) (sweepName base k 1)) := by
  have C := St.core
  obtain ⟨nd,-,-⟩ := T.sweepStateT_after_data m s U V uIn vIn f rest base e₀ k X St
  have new := sweepName_not_mem m base k C.fresh
  obtain ⟨L,bi⟩ := C.leaves f List.mem_cons_self
  obtain ⟨-,-,-,uold,ubased⟩ := St.wordsU
  have names := C.namesIn T
  have ndF : (U.n :: U.ℓ :: sweepName base k 0 :: (linkLegs f.leg f.links ++ [sweepName base k 1])).Nodup :=
    nodup_of_count_le nd fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have ndI : ((U.n :: U.ℓ :: f.hostIn :: linkLegs f.leg f.links) ++ (U.y₁ :: f.input :: chainYs f.links)).Nodup :=
    nodup_of_count_le nd fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have notI : ∀ y ∈ U.y₁ :: f.input :: chainYs f.links, y ∉ U.n :: U.ℓ :: f.hostIn :: linkLegs f.leg f.links :=
    fun y hy h => List.disjoint_of_nodup_append ndI h hy
  have in_names : ∀ y ∈ U.y₁ :: f.input :: chainYs f.links, y ∈ m.2.1.map Prod.fst := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact names _ (List.mem_append_left _ (by simp [digonNames,graftNames]))
    · exact names _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,List.mem_cons_self,by
        rcases List.mem_cons.mp hy with rfl | hy
        · simp [leafRibbons]
        · simp only [leafRibbons,List.mem_cons,List.mem_append]
          exact Or.inr (Or.inr (Or.inr (by simpa [chainYs] using hy)))⟩)))
  obtain ⟨wym,wg,wlegs⟩ := T.graftAfter_freshWords m s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn
    f.hostOut (sweepName base k 1) U.others ndF (new 0) (new 1)
  have keep : ∀ y ∈ U.y₁ :: f.input :: chainYs f.links, macroWord (T.graftAfter m s f U.ℓ U.n U.y₁ U.y₂
      (sweepName base k 0) uIn f.hostIn f.hostOut (sweepName base k 1) U.others) y = macroWord m y := fun y hy =>
    (T.graftAfter_keep m s f U.ℓ U.n U.y₁ U.y₂ _ uIn f.hostIn f.hostOut _ U.others y (in_names y hy) (notI y hy)
      (new 0) (new 1)).2
  refine T.graftOf_graftWords _ f _ _ _ L.member ⟨fun e he => ?_,fun l hl => ?_⟩ ?_ ?_
  · rw [linkLegs_append_single] at he
    rcases List.mem_append.mp he with he | he
    · rw [wlegs e he]; exact L.chain.1 e he
    · rw [List.mem_singleton.mp he,wg]; exact L.chain.1 f.leg (head_mem_linkLegs _ _)
  · rcases List.mem_append.mp hl with hl | hl
    · have y₁ : l.1 ∈ U.y₁ :: f.input :: chainYs f.links :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))
      have y₂ : l.2.1 ∈ U.y₁ :: f.input :: chainYs f.links :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))
      rw [keep _ y₁,keep _ y₂]
      exact L.chain.2 l hl
    · rw [List.mem_singleton.mp hl]
      simp only
      rw [wym,keep U.y₁ List.mem_cons_self]
      exact ⟨rfl,uold,ubased⟩
  · rw [keep f.input (by simp)]; exact L.oldInput
  · rw [keep f.input (by simp)]; exact bi

/-- **A decoder grafted just before the corner of a leaf has the words of a grafted decoder** (Lemma 14.9): the cut
piece carries the word of the wire `y₂` of the endpoint, the new leg that of the leg of the leaf, and the other ribbons
keep theirs. -/
theorem graftBefore_graftWords (m : Macro) (s : Bool) (V : GraftSide) (uIn : ℕ) (f : FringeLeaf) (base k : ℕ)
    (nd : (V.n :: V.ℓ :: V.y₁ :: V.y₂ :: sweepName base k 0 :: uIn :: sweepName base k 1 :: f.hostIn :: f.hostOut ::
      f.input :: (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (new : ∀ j, sweepName base k j ∉ m.2.1.map Prod.fst) (L : T.LeafShape (macroWord m) f)
    (bi : PathChain T.letterPath 1 (macroWord m f.input)) (wordsV : T.GraftSideWords (macroWord m) (!s) V)
    (yIn : V.y₂ ∈ m.2.1.map Prod.fst) (ribIn : ∀ y ∈ leafRibbons f, y ∈ m.2.1.map Prod.fst) :
    T.GraftWords (macroWord (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn f.hostOut uIn
      (sweepName base k 1) V.others)) (graftOf f (sweepName base k 0) V.y₂ (sweepName base k 1)) := by
  obtain ⟨-,-,vy,vold,vbased⟩ := wordsV
  have ndF : (V.n :: V.ℓ :: sweepName base k 0 :: (linkLegs f.leg f.links ++ [sweepName base k 1])).Nodup :=
    nodup_of_count_le nd fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have ndI : ((V.n :: V.ℓ :: f.hostOut :: linkLegs f.leg f.links) ++ (V.y₂ :: f.input :: chainYs f.links)).Nodup :=
    nodup_of_count_le nd fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have notI : ∀ y ∈ V.y₂ :: f.input :: chainYs f.links, y ∉ V.n :: V.ℓ :: f.hostOut :: linkLegs f.leg f.links :=
    fun y hy h => List.disjoint_of_nodup_append ndI h hy
  have in_names : ∀ y ∈ V.y₂ :: f.input :: chainYs f.links, y ∈ m.2.1.map Prod.fst := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact yIn
    · refine ribIn y ?_
      rcases List.mem_cons.mp hy with rfl | hy
      · simp [leafRibbons]
      · simp only [leafRibbons,List.mem_cons,List.mem_append]
        exact Or.inr (Or.inr (Or.inr (by simpa [chainYs] using hy)))
  obtain ⟨wym,wg,wlegs⟩ := T.graftBefore_freshWords m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn
    f.hostOut uIn (sweepName base k 1) V.others ndF (new 0) (new 1)
  have keep : ∀ y ∈ V.y₂ :: f.input :: chainYs f.links, macroWord (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂
      (sweepName base k 0) f.hostIn f.hostOut uIn (sweepName base k 1) V.others) y = macroWord m y := fun y hy =>
    (T.graft_keep m (!s) f V.ℓ V.n V.y₁ V.y₂ _ f.hostIn f.hostOut uIn _ V.others y (in_names y hy) (notI y hy)
      (new 0) (new 1)).2
  refine T.graftOf_graftWords _ f _ _ _ L.member ⟨fun e he => ?_,fun l hl => ?_⟩ ?_ ?_
  · rw [linkLegs_append_single] at he
    rcases List.mem_append.mp he with he | he
    · rw [wlegs e he]; exact L.chain.1 e he
    · rw [List.mem_singleton.mp he,wg]; exact L.chain.1 f.leg (head_mem_linkLegs _ _)
  · rcases List.mem_append.mp hl with hl | hl
    · have y₁ : l.1 ∈ V.y₂ :: f.input :: chainYs f.links :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))
      have y₂ : l.2.1 ∈ V.y₂ :: f.input :: chainYs f.links :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))
      rw [keep _ y₁,keep _ y₂]
      exact L.chain.2 l hl
    · rw [List.mem_singleton.mp hl]
      simp only
      rw [wym,keep V.y₂ List.mem_cons_self]
      refine ⟨rfl,?_,?_⟩
      · rw [vy]; exact vold
      · rw [vy]; exact vbased
  · rw [keep f.input (by simp)]; exact L.oldInput
  · rw [keep f.input (by simp)]; exact bi

/-- **The decoder grafted just before the corner of the leaf has the words of a grafted decoder** (Lemma 14.9). -/
theorem sweepStateT_graft_graftWords (m : Macro) (s : Bool) (U V : GraftSide) (uIn uOut : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn uOut f.hostOut (fs ++ [f]) base e₀ k X) :
    T.GraftWords (macroWord (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn f.hostOut uIn
      (sweepName base k 1) V.others)) (graftOf f (sweepName base k 0) V.y₂ (sweepName base k 1)) := by
  have C := St.core
  obtain ⟨L,bi⟩ := C.leaves f (List.mem_append_right _ List.mem_cons_self)
  exact T.graftBefore_graftWords m s V uIn f base k (T.sweepStateT_graft_data m s U V uIn uOut fs f base e₀ k X St).1
    (sweepName_not_mem m base k C.fresh) L bi St.wordsV
    (C.namesIn T _ (List.mem_append_left _ (by simp [digonNames,graftNames])))
    fun y hy => C.namesIn T y (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨f,List.mem_append_right _ List.mem_cons_self,hy⟩)))

/-- The ribbons of the decoder grafted from the leaf `f` with the strip `(y, y', g)`: its input, its legs and the `Y`
ribbons of its chain. -/
theorem graftOf_ribbons (f : FringeLeaf) (y y' g : ℕ) :
    ∀ x ∈ (graftOf f y y' g).input :: (linkLegs (graftOf f y y' g).root (graftOf f y y' g).links ++
      (graftOf f y y' g).links.flatMap fun l => [l.1,l.2.1]),
      x = f.input ∨ x ∈ linkLegs f.leg f.links ∨ x = g ∨ x ∈ chainYs f.links ∨ x = y ∨ x = y' := by
  intro x hx
  simp only [graftOf] at hx
  rcases List.mem_cons.mp hx with h | hx
  · exact Or.inl h
  rcases List.mem_append.mp hx with hx | hx
  · have e : linkEnd f.leg (f.links ++ [(y,y',g,true)]) = g := by rw [linkEnd_append']; rfl
    have hx' : x ∈ linkLegs (linkEnd f.leg (f.links ++ [(y,y',g,true)]))
        (revLinks f.leg (f.links ++ [(y,y',g,true)])) := by rw [e]; exact hx
    rw [revLinks_legs,List.mem_reverse,linkLegs_append_single] at hx'
    rcases List.mem_append.mp hx' with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (List.mem_singleton.mp h)))
  · have hy : x ∈ chainYs (revLinks f.leg (f.links ++ [(y,y',g,true)])) := hx
    have := (revLinks_ys f.leg (f.links ++ [(y,y',g,true)])).subset hy
    simp only [chainYs,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
      List.mem_cons,List.not_mem_nil,or_false] at this
    rcases this with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa [chainYs] using h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- **The ribbons of the decoder grafted just after the corner of the hub lie outside the frame of the next state of
the sweep** (Lemma 14.9): they are ribbons of the drawing after the graft, and none of them is a
COPY leg or a corner leg
of an endpoint, a host ribbon at an end of the interval or a ribbon of a later leaf. -/
theorem sweepStateT_after_frame (m : Macro) (s : Bool) (U V : GraftSide) (uIn vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn f.hostIn vIn (f :: rest) base e₀ k X) :
    ∀ x ∈ (graftOf f U.y₁ (sweepName base k 0) (sweepName base k 1)).input ::
      (linkLegs (graftOf f U.y₁ (sweepName base k 0) (sweepName base k 1)).root
        (graftOf f U.y₁ (sweepName base k 0) (sweepName base k 1)).links ++
      (graftOf f U.y₁ (sweepName base k 0) (sweepName base k 1)).links.flatMap fun l => [l.1,l.2.1]),
      x ∈ (T.graftAfter m s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut (sweepName base k 1)
        U.others).2.1.map Prod.fst ∧ x ∉ digonFrameNames (graftNextAfter U base k) V f.hostOut vIn rest := by
  have C := St.core
  have new := sweepName_not_mem m base k C.fresh
  have names := C.namesIn T
  have nd := C.nd
  simp only [digonNames,graftNames,List.flatMap_cons,leafRibbons,List.cons_append,List.nil_append,
    List.append_assoc] at nd
  have P : ((U.y₁ :: f.input :: (linkLegs f.leg f.links ++ f.links.flatMap fun l => [l.1,l.2.1])) ++
      (f.hostIn :: U.n :: U.ℓ :: V.n :: V.ℓ :: f.hostOut :: rest.flatMap leafRibbons)).Nodup :=
    nodup_of_count_le nd fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have vInIn : vIn ∈ f.hostIn :: U.n :: U.ℓ :: V.n :: V.ℓ :: f.hostOut :: rest.flatMap leafRibbons := by
    rcases hostPath_end (f :: rest) f.hostIn vIn C.path with h | ⟨r,hr,h⟩
    · rw [h]; exact List.mem_cons_self
    · rcases List.mem_cons.mp hr with rfl | hr
      · rw [h]; simp
      · rw [h]; simp only [List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_flatMap.mpr ⟨r,hr,by simp [leafRibbons]⟩))))))
  have frameSub : ∀ y ∈ digonFrameNames (graftNextAfter U base k) V f.hostOut vIn rest,
      y ∈ f.hostIn :: U.n :: U.ℓ :: V.n :: V.ℓ :: f.hostOut :: rest.flatMap leafRibbons := by
    intro y hy
    simp only [digonFrameNames,graftNextAfter,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with (rfl | rfl | rfl | rfl | rfl | rfl) | hy
    · simp
    · simp
    · simp
    · simp
    · simp
    · exact vInIn
    · simp only [List.mem_cons]
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))
      obtain ⟨r,hr,h'⟩ := List.mem_flatMap.mp hy
      exact List.mem_flatMap.mpr ⟨r,hr,by rcases List.mem_cons.mp h' with e | e <;> simp [leafRibbons,e]⟩
  have frameNames : ∀ y ∈ f.hostIn :: U.n :: U.ℓ :: V.n :: V.ℓ :: f.hostOut :: rest.flatMap leafRibbons,
      y ∈ m.2.1.map Prod.fst := by
    intro y hy
    refine names y ?_
    clear * - hy
    simp only [digonNames,graftNames,List.flatMap_cons,leafRibbons,List.mem_cons,List.mem_append] at hy ⊢
    tauto
  intro x hx
  have hxI : x ∈ m.2.1.map Prod.fst → x ∉ U.n :: U.ℓ :: f.hostIn :: linkLegs f.leg f.links →
      x ∈ (T.graftAfter m s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut (sweepName base k 1)
        U.others).2.1.map Prod.fst := fun h₁ h₂ => (mem_names_replaceRegion m _ _ _ _ x).mpr (Or.inl ⟨h₁,h₂⟩)
  have hxF : x ∈ U.n :: U.ℓ :: sweepName base k 0 :: (linkLegs f.leg f.links ++ [sweepName base k 1]) →
      x ∈ (T.graftAfter m s f U.ℓ U.n U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut (sweepName base k 1)
        U.others).2.1.map Prod.fst := fun h => (mem_names_replaceRegion m _ _ _ _ x).mpr (Or.inr (by
          rw [graftFresh_names]; exact h))
  have notF : ∀ y ∈ U.y₁ :: f.input :: (linkLegs f.leg f.links ++ f.links.flatMap fun l => [l.1,l.2.1]),
      y ∉ f.hostIn :: U.n :: U.ℓ :: V.n :: V.ℓ :: f.hostOut :: rest.flatMap leafRibbons :=
    fun y hy h => List.disjoint_of_nodup_append P hy h
  have ribIn : ∀ y ∈ U.y₁ :: f.input :: (linkLegs f.leg f.links ++ f.links.flatMap fun l => [l.1,l.2.1]),
      y ∈ m.2.1.map Prod.fst := by
    intro y hy
    refine names y ?_
    clear * - hy
    simp only [digonNames,graftNames,List.flatMap_cons,leafRibbons,List.mem_cons,List.mem_append] at hy ⊢
    tauto
  rcases graftOf_ribbons f _ _ _ x hx with h | h | h | h | h | h
  · subst h
    have m₁ : f.input ∈ U.y₁ :: f.input :: (linkLegs f.leg f.links ++ f.links.flatMap fun l => [l.1,l.2.1]) := by
      simp
    refine ⟨hxI (ribIn _ m₁) fun hI => notF _ m₁ ?_,fun hF => notF _ m₁ (frameSub _ hF)⟩
    simp only [List.mem_cons] at hI ⊢
    rcases hI with h' | h' | h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inl h'
    · exact absurd (List.disjoint_of_nodup_append (nodup_of_count_le P fun z => by
        simp only [List.count_cons,List.count_append,List.count_nil]; omega :
          ([f.input] ++ linkLegs f.leg f.links).Nodup) (List.mem_singleton_self _) h') id
  · have m₁ : x ∈ U.y₁ :: f.input :: (linkLegs f.leg f.links ++ f.links.flatMap fun l => [l.1,l.2.1]) := by simp [h]
    exact ⟨hxF (by simp [h]),fun hF => notF _ m₁ (frameSub _ hF)⟩
  · subst h
    exact ⟨hxF (by simp),fun hF => new 1 (frameNames _ (frameSub _ hF))⟩
  · have m₁ : x ∈ U.y₁ :: f.input :: (linkLegs f.leg f.links ++ f.links.flatMap fun l => [l.1,l.2.1]) := by
      simp only [chainYs] at h; simp [h]
    refine ⟨hxI (ribIn _ m₁) fun hI => ?_,fun hF => notF _ m₁ (frameSub _ hF)⟩
    have ndY : ((U.n :: U.ℓ :: f.hostIn :: linkLegs f.leg f.links) ++ (f.links.flatMap fun l => [l.1,l.2.1])).Nodup :=
      nodup_of_count_le P fun z => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
    exact List.disjoint_of_nodup_append ndY hI (by simpa [chainYs] using h)
  · subst h
    have m₁ : U.y₁ ∈ U.y₁ :: f.input :: (linkLegs f.leg f.links ++ f.links.flatMap fun l => [l.1,l.2.1]) :=
      List.mem_cons_self
    refine ⟨hxI (ribIn _ m₁) fun hI => ?_,fun hF => notF _ m₁ (frameSub _ hF)⟩
    have ndY : ((U.n :: U.ℓ :: f.hostIn :: linkLegs f.leg f.links) ++ [U.y₁]).Nodup :=
      nodup_of_count_le P fun z => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
    exact List.disjoint_of_nodup_append ndY hI (List.mem_singleton_self _)
  · subst h
    exact ⟨hxF (by simp),fun hF => new 0 (frameNames _ (frameSub _ hF))⟩

/-- **The ribbons of a decoder grafted just before the corner of a leaf lie outside every frame among the other
ribbons** (Lemma 14.9): for a list `Q` of ribbons of the drawing apart from the wire `y₂` of the endpoint and the
ribbons of the leaf, each ribbon of the grafted decoder is a ribbon of the drawing after the graft outside every
frame `F` within `Q`. -/
theorem graftBefore_frame (m : Macro) (s : Bool) (V : GraftSide) (uIn : ℕ) (f : FringeLeaf) (base k : ℕ)
    {Q F : List ℕ} (new : ∀ j, sweepName base k j ∉ m.2.1.map Prod.fst)
    (P : ((V.y₂ :: f.input :: (linkLegs f.leg f.links ++ f.links.flatMap fun l => [l.1,l.2.1])) ++ Q).Nodup)
    (ndQ : ((V.n :: V.ℓ :: f.hostOut :: linkLegs f.leg f.links) ++
      (V.y₂ :: f.input :: f.links.flatMap fun l => [l.1,l.2.1])).Nodup)
    (ribIn : ∀ y ∈ V.y₂ :: f.input :: (linkLegs f.leg f.links ++ f.links.flatMap fun l => [l.1,l.2.1]),
      y ∈ m.2.1.map Prod.fst)
    (QIn : ∀ y ∈ Q, y ∈ m.2.1.map Prod.fst) (frameSub : ∀ y ∈ F, y ∈ Q) :
    ∀ x ∈ (graftOf f (sweepName base k 0) V.y₂ (sweepName base k 1)).input ::
      (linkLegs (graftOf f (sweepName base k 0) V.y₂ (sweepName base k 1)).root
        (graftOf f (sweepName base k 0) V.y₂ (sweepName base k 1)).links ++
      (graftOf f (sweepName base k 0) V.y₂ (sweepName base k 1)).links.flatMap fun l => [l.1,l.2.1]),
      x ∈ (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn f.hostOut uIn (sweepName base k 1)
        V.others).2.1.map Prod.fst ∧ x ∉ F := by
  intro x hx
  have hxI : x ∈ m.2.1.map Prod.fst → x ∉ V.n :: V.ℓ :: f.hostOut :: linkLegs f.leg f.links →
      x ∈ (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn f.hostOut uIn (sweepName base k 1)
        V.others).2.1.map Prod.fst := fun h₁ h₂ => (mem_names_replaceRegion m _ _ _ _ x).mpr (Or.inl ⟨h₁,h₂⟩)
  have hxF : x ∈ V.n :: V.ℓ :: sweepName base k 0 :: (linkLegs f.leg f.links ++ [sweepName base k 1]) →
      x ∈ (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn f.hostOut uIn (sweepName base k 1)
        V.others).2.1.map Prod.fst := fun h => (mem_names_replaceRegion m _ _ _ _ x).mpr (Or.inr (by
          rw [graftFresh_names]; exact h))
  have notF : ∀ y ∈ V.y₂ :: f.input :: (linkLegs f.leg f.links ++ f.links.flatMap fun l => [l.1,l.2.1]), y ∉ Q :=
    fun y hy h => List.disjoint_of_nodup_append P hy h
  have notI : ∀ y ∈ V.y₂ :: f.input :: f.links.flatMap (fun l => [l.1,l.2.1]),
      y ∉ V.n :: V.ℓ :: f.hostOut :: linkLegs f.leg f.links := fun y hy h => List.disjoint_of_nodup_append ndQ h hy
  rcases graftOf_ribbons f _ _ _ x hx with h | h | h | h | h | h
  · subst h
    have m₁ : f.input ∈ V.y₂ :: f.input :: (linkLegs f.leg f.links ++ f.links.flatMap fun l => [l.1,l.2.1]) := by
      simp
    exact ⟨hxI (ribIn _ m₁) (notI _ (by simp)),fun hF => notF _ m₁ (frameSub _ hF)⟩
  · have m₁ : x ∈ V.y₂ :: f.input :: (linkLegs f.leg f.links ++ f.links.flatMap fun l => [l.1,l.2.1]) := by simp [h]
    exact ⟨hxF (by simp [h]),fun hF => notF _ m₁ (frameSub _ hF)⟩
  · subst h
    exact ⟨hxF (by simp),fun hF => new 1 (QIn _ (frameSub _ hF))⟩
  · have m₁ : x ∈ V.y₂ :: f.input :: (linkLegs f.leg f.links ++ f.links.flatMap fun l => [l.1,l.2.1]) := by
      simp only [chainYs] at h; simp [h]
    have h' : x ∈ f.links.flatMap fun l => [l.1,l.2.1] := by simpa [chainYs] using h
    exact ⟨hxI (ribIn _ m₁) (notI _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))),
      fun hF => notF _ m₁ (frameSub _ hF)⟩
  · subst h
    exact ⟨hxF (by simp),fun hF => new 0 (QIn _ (frameSub _ hF))⟩
  · subst h
    exact ⟨hxI (ribIn _ List.mem_cons_self) (notI _ List.mem_cons_self),
      fun hF => notF _ List.mem_cons_self (frameSub _ hF)⟩

/-- **The ribbons of the decoder grafted just before the corner of the leaf lie outside the frame of the next state of
the sweep** (Lemma 14.9). -/
theorem sweepStateT_graft_frame (m : Macro) (s : Bool) (U V : GraftSide) (uIn uOut : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn uOut f.hostOut (fs ++ [f]) base e₀ k X) :
    ∀ x ∈ (graftOf f (sweepName base k 0) V.y₂ (sweepName base k 1)).input ::
      (linkLegs (graftOf f (sweepName base k 0) V.y₂ (sweepName base k 1)).root
        (graftOf f (sweepName base k 0) V.y₂ (sweepName base k 1)).links ++
      (graftOf f (sweepName base k 0) V.y₂ (sweepName base k 1)).links.flatMap fun l => [l.1,l.2.1]),
      x ∈ (T.graftBefore m (!s) f V.ℓ V.n V.y₁ V.y₂ (sweepName base k 0) f.hostIn f.hostOut uIn (sweepName base k 1)
        V.others).2.1.map Prod.fst ∧ x ∉ digonFrameNames U (graftNext V base k) uOut f.hostIn fs := by
  have C := St.core
  have names := C.namesIn T
  have nd := C.nd
  simp only [digonNames,graftNames,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    leafRibbons,List.cons_append,List.nil_append,List.append_assoc] at nd
  have P : ((V.y₂ :: f.input :: (linkLegs f.leg f.links ++ f.links.flatMap fun l => [l.1,l.2.1])) ++
      (uOut :: U.n :: U.ℓ :: V.n :: V.ℓ :: f.hostOut :: fs.flatMap leafRibbons)).Nodup :=
    nodup_of_count_le nd fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have path := ((hostPath_append_single fs f uOut f.hostOut).mp C.path).1
  have hInIn : f.hostIn ∈ uOut :: U.n :: U.ℓ :: V.n :: V.ℓ :: f.hostOut :: fs.flatMap leafRibbons := by
    rcases hostPath_end fs uOut f.hostIn path with h | ⟨r,hr,h⟩
    · rw [h]; exact List.mem_cons_self
    · rw [h]; simp only [List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_flatMap.mpr ⟨r,hr,by simp [leafRibbons]⟩))))))
  have frameSub : ∀ y ∈ digonFrameNames U (graftNext V base k) uOut f.hostIn fs,
      y ∈ uOut :: U.n :: U.ℓ :: V.n :: V.ℓ :: f.hostOut :: fs.flatMap leafRibbons := by
    intro y hy
    simp only [digonFrameNames,graftNext,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with (rfl | rfl | rfl | rfl | rfl | rfl) | hy
    · simp
    · simp
    · simp
    · simp
    · simp
    · exact hInIn
    · simp only [List.mem_cons]
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))
      obtain ⟨r,hr,h'⟩ := List.mem_flatMap.mp hy
      exact List.mem_flatMap.mpr ⟨r,hr,by rcases List.mem_cons.mp h' with e | e <;> simp [leafRibbons,e]⟩
  have frameNames : ∀ y ∈ uOut :: U.n :: U.ℓ :: V.n :: V.ℓ :: f.hostOut :: fs.flatMap leafRibbons,
      y ∈ m.2.1.map Prod.fst := by
    intro y hy
    refine names y ?_
    clear * - hy
    simp only [digonNames,graftNames,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      leafRibbons,List.mem_cons,List.mem_append] at hy ⊢
    tauto
  have ribIn : ∀ y ∈ V.y₂ :: f.input :: (linkLegs f.leg f.links ++ f.links.flatMap fun l => [l.1,l.2.1]),
      y ∈ m.2.1.map Prod.fst := by
    intro y hy
    refine names y ?_
    clear * - hy
    simp only [digonNames,graftNames,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      leafRibbons,List.mem_cons,List.mem_append] at hy ⊢
    tauto
  exact T.graftBefore_frame m s V uIn f base k (sweepName_not_mem m base k C.fresh) P
    (nodup_of_count_le P fun z => by simp only [List.count_cons,List.count_append,List.count_nil]; omega)
    ribIn frameNames frameSub

/-- **The decoders grafted by the sweep of the digon have the words of grafted decoders at the end of the sweep**
(Lemma 14.9): each has them just after its graft, and the rest of the sweep keeps the words of its ribbons. -/
theorem sweepT_graftWords (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : GraftSide) (uIn uOut vIn : ℕ) (X : List MacroVertex),
      fs.length ≤ n → T.SweepStateT m s U V uIn uOut vIn fs base e₀ k X →
      ∀ g ∈ sweepGraftsU s base n k fs U.y₁ ++ sweepGraftsV s base n k fs V.y₂ vIn,
        T.GraftWords (macroWord (T.sweepT s base e₀ n k fs m U V uIn vIn)) g := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn uOut vIn X _ _ g hg; simp [sweepGraftsU,sweepGraftsV] at hg
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St g hg
      rcases fs with _ | ⟨f,rest⟩
      · simp [sweepGraftsU,sweepGraftsV] at hg
      have lenRest : rest.length ≤ n := by simpa using len
      have C := St.core
      have uOutEq : f.hostIn = uOut := C.path.1
      subst uOutEq
      simp only [sweepT,sweepGraftsU,sweepGraftsV] at hg ⊢
      split_ifs at hg ⊢ with hf
      · have St' := T.sweepStateT_after_next m s U V uIn f.hostIn vIn f rest base e₀ k X St hf
        have r := ih (k+1) rest _ (graftNextAfter U base k) V uIn f.hostOut vIn _ lenRest St'
        rcases List.mem_append.mp hg with hg | hg
        · rcases List.mem_append.mp hg with hg | hg
          · exact r g (List.mem_append_left _ hg)
          · rw [List.mem_singleton.mp hg]
            refine (T.sweepStateT_after_graftWords m s U V uIn vIn f rest base e₀ k X St).congr T fun x hx => ?_
            obtain ⟨xIn,xOut⟩ := T.sweepStateT_after_frame m s U V uIn vIn f rest base e₀ k X St x hx
            exact (T.sweepT_frame s base e₀ mates n (k+1) rest _ (graftNextAfter U base k) V uIn f.hostOut vIn _
              lenRest St' x xIn xOut).2
        · exact r g (List.mem_append_right _ hg)
      · have hf' : f.shore = !s := by cases hs : f.shore <;> cases s <;> simp_all
        by_cases ne : rest = []
        · subst ne
          have hv : vIn = f.hostOut := C.path.2
          subst hv
          have p0 : T.passOpt m (!s) (sweepPassName base k []) [] (linkEnd f.leg f.links) f.hostIn f.hostOut
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ = m := by
            simp [passOpt]
          simp only [p0,passedLeaf_nil,List.map_nil,shiftPath,sweepGraftsU_nil,sweepGraftsV_nil,List.nil_append,
            List.append_nil] at hg ⊢
          have St₁ : T.SweepStateT m s U V uIn f.hostIn f.hostOut ([] ++ [f]) base e₀ (k+1) X :=
            St.mono T (Nat.le_succ k)
          have St₂ := T.sweepStateT_graft_next m s U V uIn f.hostIn f.hostOut [] f base e₀ (k+1) X St₁ hf'
          rw [List.mem_singleton.mp hg]
          refine (T.sweepStateT_graft_graftWords m s U V uIn f.hostIn [] f base e₀ (k+1) X St₁).congr T
            fun x hx => ?_
          obtain ⟨xIn,xOut⟩ := T.sweepStateT_graft_frame m s U V uIn f.hostIn [] f base e₀ (k+1) X St₁ x hx
          exact (T.sweepT_frame s base e₀ mates n (k+2) [] _ U (graftNext V base (k+1)) uIn f.hostIn f.hostIn _
            (Nat.zero_le _) St₂ x xIn xOut).2
        · have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          simp only [p0]
          obtain ⟨-,St₁⟩ := T.sweepStateT_pass_next m s U V uIn f.hostIn vIn f rest base e₀ k X St hf' ne mates
          have hfp : (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).shore =
              !s := hf'
          have St₂ := T.sweepStateT_graft_next _ s U V uIn f.hostIn vIn _ _ base e₀ (k+1) _ St₁ hfp
          have r := ih (k+2) _ _ U (graftNext V base (k+1)) uIn f.hostIn _ _ (by
            rw [shiftPath_length,List.length_map]; exact lenRest) St₂
          rcases List.mem_append.mp hg with hg | hg
          · exact r g (List.mem_append_left _ hg)
          rcases List.mem_cons.mp hg with rfl | hg
          · refine (T.sweepStateT_graft_graftWords _ s U V uIn f.hostIn _ _ base e₀ (k+1) _ St₁).congr T
              fun x hx => ?_
            obtain ⟨xIn,xOut⟩ := T.sweepStateT_graft_frame _ s U V uIn f.hostIn _ _ base e₀ (k+1) _ St₁ x hx
            exact (T.sweepT_frame s base e₀ mates n (k+2) _ _ U (graftNext V base (k+1)) uIn f.hostIn _ _ (by
              rw [shiftPath_length,List.length_map]; exact lenRest) St₂ x xIn xOut).2
          · exact r g (List.mem_append_right _ hg)

/-- **The wires of the clearing of an endpoint** (Section 14): the bundle wire and the wires between
the moved strips are
ribbons of the cleared drawing carrying the crossing word of the strip of the endpoint. -/
theorem clearOpt_wiresAt (m : Macro) (wf : m.WellFormed) (t : Bool) (B : GraftSide) (os : List ℕ) (base K e₀ : ℕ)
    (one : os ≠ []) (nIn : B.n ∈ m.2.1.map Prod.fst) (yIn : B.y₁ ∈ m.2.1.map Prod.fst)
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j) :
    ∀ y ∈ sweepName base K 0 :: (clearChain base K os 0).map (·.2.2),
      y ∈ (T.clearOpt m t B.n [(B.y₁,B.y₂,B.ℓ,false)] (clearChain base K os 0) (sweepName base K 0)
        (chainOut (sweepName base K 0) (clearChain base K os 0)) e₀).2.1.map Prod.fst ∧
      macroWord (T.clearOpt m t B.n [(B.y₁,B.y₂,B.ℓ,false)] (clearChain base K os 0) (sweepName base K 0)
        (chainOut (sweepName base K 0) (clearChain base K os 0)) e₀) y =
        crossWord (macroWord m) (chainCross [(B.y₁,B.y₂,B.ℓ,false)]) := by
  have new : ∀ j, sweepName base K j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base K fresh
  obtain ⟨tsne,-,BB',tsNe,ndts,tsJ,outJ⟩ := clearChain_props base K os one
  have B'New : chainOut (sweepName base K 0) (clearChain base K os 0) ∉ m.2.1.map Prod.fst := by
    obtain ⟨j,e⟩ := outJ; rw [e]; exact new j
  have wires := T.clearOpt_wires m wf t B.n [(B.y₁,B.y₂,B.ℓ,false)] (List.cons_ne_nil _ _) _ (sweepName base K 0) _ e₀
    tsne rfl (new 0) B'New BB'.symm nIn (by simpa [chainCross,linkOuter] using yIn)
    (fun x hx => ⟨by obtain ⟨j,e⟩ := tsJ x hx; rw [e]; exact new j,(tsNe x hx).1,(tsNe x hx).2⟩) ndts
  have names := (T.clearOpt_names m t B.n [(B.y₁,B.y₂,B.ℓ,false)] (clearChain base K os 0) (sweepName base K 0)
    (chainOut (sweepName base K 0) (clearChain base K os 0)) e₀ (fun h => new 0 (by rw [h]; exact nIn))
    (fun h => B'New (by rw [h]; exact nIn))).2 (List.cons_ne_nil _ _)
  intro y hy
  exact ⟨names y (chainWires_mem _ _ tsne y hy),wires y hy⟩

/-- **The wires of an endpoint closed on its own host loop** (Lemma 14.9): after its clearing at the step `K` and the
deletion of its corner, the bundle wire and the wires between the moved strips carry the crossing word of its strip. -/
theorem closeLoopSide_wires (m : Macro) (wf : m.WellFormed) (t : Bool) (B : GraftSide) (a base K e₀ : ℕ)
    (one : B.others ≠ []) (nIn : B.n ∈ m.2.1.map Prod.fst) (yIn : B.y₁ ∈ m.2.1.map Prod.fst)
    (aIn : a ∈ m.2.1.map Prod.fst) (ℓIn : B.ℓ ∈ m.2.1.map Prod.fst)
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j) :
    ∀ y ∈ sweepName base K 0 :: (clearChain base K B.others 0).map (·.2.2),
      y ∈ (T.closeLoopSide m t B a base K e₀).2.1.map Prod.fst ∧
      macroWord (T.closeLoopSide m t B a base K e₀) y =
        crossWord (macroWord m) (chainCross [(B.y₁,B.y₂,B.ℓ,false)]) := by
  have new : ∀ j, sweepName base K j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base K fresh
  intro y hy
  obtain ⟨yi,yw⟩ := T.clearOpt_wiresAt m wf t B B.others base K e₀ one nIn yIn fresh y hy
  obtain ⟨j,rfl⟩ := clearChain_wiresNamed base K _ y hy
  have yI : sweepName base K j ∉ [B.ℓ,a] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨fun h => new j (h ▸ ℓIn),fun h => new j (h ▸ aIn)⟩
  unfold closeLoopSide deleteLoop
  exact ⟨(mem_names_replaceRegion _ _ _ _ _ _).mpr (Or.inl ⟨yi,yI⟩),
    (macroWord_replaceRegion _ _ _ _ [] _ yI (by simp)).trans yw⟩

/-- **The words written by the closing with both endpoints grafted** (Lemma 14.9): the new legs of each clearing carry
the strand letter of its shore, its bundle wire and the wires between its moved strips the crossing word of the strip
of its endpoint. -/
theorem closeDigonBoth_words (m : Macro) (s : Bool) (U V : GraftSide) (uIn w base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (oneU : U.others ≠ []) (oneV : V.others ≠ []) :
    (∀ x ∈ (clearChain base k V.others 0).map (·.2.1),
      macroWord (T.closeDigonBoth m s U V uIn w base k e₀) x = [(T.L.strand (!s),false)]) ∧
    (∀ y ∈ sweepName base k 0 :: (clearChain base k V.others 0).map (·.2.2),
      macroWord (T.closeDigonBoth m s U V uIn w base k e₀) y =
        crossWord (macroWord m) (chainCross [(V.y₁,V.y₂,V.ℓ,false)])) ∧
    (∀ x ∈ (clearChain base (k+1) U.others 0).map (·.2.1),
      macroWord (T.closeDigonBoth m s U V uIn w base k e₀) x = [(T.L.strand s,false)]) ∧
    (∀ y ∈ sweepName base (k+1) 0 :: (clearChain base (k+1) U.others 0).map (·.2.2),
      macroWord (T.closeDigonBoth m s U V uIn w base k e₀) y =
        crossWord (macroWord m) (chainCross [(U.y₁,U.y₂,U.ℓ,false)])) := by
  have E := St.ends_vu
  obtain ⟨uℓ,un,uy,uold,ubased⟩ := E.wordsB
  obtain ⟨vℓ,vn,vy,vold,vbased⟩ := E.wordsA
  have names := E.namesIn T
  have ndAll := E.nd
  have sub : ∀ l : List ℕ, (∀ x, l.count x ≤ (graftNames V ++ graftNames U ++ [w,uIn]).count x) → l.Nodup :=
    fun l h => nodup_of_count_le ndAll h
  have inN : ∀ x ∈ [V.n,V.ℓ,V.y₁,V.y₂,U.n,U.ℓ,U.y₁,U.y₂,w,uIn], x ∈ m.2.1.map Prod.fst := fun x hx =>
    names x (List.mem_append_left _ (by simpa [graftNames] using hx))
  have othOut : ∀ o ∈ V.others ++ U.others, o ∉ graftNames V ++ graftNames U ++ [w,uIn] := E.others
  have ndOV : V.others.Nodup := (List.nodup_append.mp E.othersNd).1
  have ndOU : U.others.Nodup := (List.nodup_append.mp E.othersNd).2.1
  have ndV : (V.others ++ [V.n,V.ℓ,V.y₁,V.y₂]).Nodup := by
    have h₁ := sub [V.n,V.ℓ,V.y₁,V.y₂] fun x => by
      simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    refine List.nodup_append.mpr ⟨ndOV,h₁,fun a ha b hb e => ?_⟩
    subst e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    exact othOut a (List.mem_append_left _ ha) (by
      rcases hb with rfl | rfl | rfl | rfl <;> simp [graftNames])
  have ndU : (U.others ++ [U.n,U.ℓ,U.y₁,U.y₂]).Nodup := by
    have h₁ := sub [U.n,U.ℓ,U.y₁,U.y₂] fun x => by
      simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    refine List.nodup_append.mpr ⟨ndOU,h₁,fun a ha b hb e => ?_⟩
    subst e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    exact othOut a (List.mem_append_right _ ha) (by
      rcases hb with rfl | rfl | rfl | rfl <;> simp [graftNames])
  -- the clearing of the stem of `V`
  have hnV : m.2.2.Perm ([copyNode T.L ((GraftSide.asSide V).n :: V.others),
      stripNode (T.strip (!s)) (GraftSide.asSide V).ℓ (GraftSide.asSide V).y₁ (GraftSide.asSide V).y₂
        (GraftSide.asSide V).n] ++ ([cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ T.graftSideNodes s U uIn w ++ X)) := by
    refine E.nodes.trans ?_
    simp only [graftSideNodes,GraftSide.asSide,List.cons_append,List.nil_append]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]
  have spec₁ := T.clearSide_spec m E.wf (!s) (GraftSide.asSide V) V.others _ base k e₀ oneV hnV ndV vℓ vn
    E.othersA vy vold vbased E.fresh E.empty.1 E.empty.2 mates
  simp only [GraftSide.asSide] at spec₁
  obtain ⟨-,wf₁,⟨J₁,n₁⟩,keep₁,fresh₁,legs₁,legsJ₁,-,-,emp₁,len₁⟩ := spec₁
  have wiresV := T.clearOpt_wiresAt m E.wf (!s) V V.others base k e₀ oneV (inN V.n (by simp)) (inN V.y₁ (by simp))
    E.fresh
  obtain ⟨m₁,hm₁⟩ : ∃ m₁, m₁ = T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k V.others 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k V.others 0)) e₀ := ⟨_,rfl⟩
  rw [← hm₁] at wf₁ n₁ keep₁ fresh₁ legs₁ emp₁ len₁ wiresV
  obtain ⟨ox,hox⟩ : ∃ ox, ox = (clearChain base k V.others 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hox] at n₁ legs₁ legsJ₁
  have newK : ∀ j, sweepName base k j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base k E.fresh
  have newK₁ : ∀ j, sweepName base (k+1) j ∉ m.2.1.map Prod.fst :=
    sweepName_not_mem m base (k+1) fun e he => (E.fresh e he).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
  have vnOut : ∀ x ∈ [U.n,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w], x ≠ V.n := by
    have h₁ := sub [V.n,U.n,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w] fun x => by
      simp only [graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    exact fun x hx e => (List.nodup_cons.mp h₁).1 (e ▸ hx)
  have k₁ : ∀ x ∈ [U.n,U.ℓ,U.y₁,U.y₂,V.ℓ,uIn,w], x ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ x = macroWord m x := by
    intro x hx
    refine keep₁ x ?_ (vnOut x hx)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact inN _ (by simp)
  have kO₁ : ∀ o ∈ U.others, macroWord m₁ o = macroWord m o := fun o ho =>
    (keep₁ o (names o (List.mem_append_right _ (List.mem_append_right _ ho))) fun e =>
      othOut o (List.mem_append_right _ ho) (by rw [e]; simp [graftNames])).2
  -- the clearing of the stem of `U`
  have hnU : m₁.2.2.Perm ([copyNode T.L ((GraftSide.asSide U).n :: U.others),
      stripNode (T.strip s) (GraftSide.asSide U).ℓ (GraftSide.asSide U).y₁ (GraftSide.asSide U).y₂
        (GraftSide.asSide U).n] ++
      ([cornerNode (T.L.corner (!s)) V.ℓ w uIn,cornerNode (T.L.corner s) U.ℓ uIn w] ++ X ++
        (J₁ ++ [copyNode T.L (V.ℓ :: ox)]))) := by
    refine n₁.trans ?_
    simp only [graftSideNodes,GraftSide.asSide,List.cons_append,List.nil_append,List.append_assoc]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]; omega
  have w₁ := fun x hx => (k₁ x hx).2
  have wOU' : ∀ o ∈ U.others, macroWord m₁ o = [(T.L.strand s,false)] := fun o ho => by
    rw [kO₁ o ho]; exact E.othersB o ho
  have uℓ₁ : macroWord m₁ (GraftSide.asSide U).ℓ = [(T.L.strand s,false)] := by
    show macroWord m₁ U.ℓ = _; rw [w₁ U.ℓ (by simp)]; exact uℓ
  have un₁ : macroWord m₁ (GraftSide.asSide U).n = [(T.L.strand s,false)] := by
    show macroWord m₁ U.n = _; rw [w₁ U.n (by simp)]; exact un
  have uy₁ : macroWord m₁ (GraftSide.asSide U).y₂ = macroWord m₁ (GraftSide.asSide U).y₁ := by
    show macroWord m₁ U.y₂ = macroWord m₁ U.y₁; rw [w₁ U.y₂ (by simp),w₁ U.y₁ (by simp)]; exact uy
  have uold₁ : ∀ a ∈ macroWord m₁ (GraftSide.asSide U).y₁, a.1 ∈ T.oldLetters := by
    show ∀ a ∈ macroWord m₁ U.y₁, _; rw [w₁ U.y₁ (by simp)]; exact uold
  have ubased₁ : PathChain T.letterPath 1 (macroWord m₁ (GraftSide.asSide U).y₁) := by
    show PathChain _ _ (macroWord m₁ U.y₁); rw [w₁ U.y₁ (by simp)]; exact ubased
  have ndU' : (U.others ++ [(GraftSide.asSide U).n,(GraftSide.asSide U).ℓ,(GraftSide.asSide U).y₁,
      (GraftSide.asSide U).y₂]).Nodup := ndU
  have spec₂ := T.clearSide_spec m₁ wf₁ s (GraftSide.asSide U) U.others _ base (k+1) e₀ oneU hnU ndU' uℓ₁ un₁ wOU'
    uy₁ uold₁ ubased₁ fresh₁ emp₁ len₁ mates
  simp only [GraftSide.asSide] at spec₂
  obtain ⟨-,wf₂,⟨J₂,n₂⟩,keep₂,-,legs₂,legsJ₂,-,-,-,-⟩ := spec₂
  have wiresU := T.clearOpt_wiresAt m₁ wf₁ s U U.others base (k+1) e₀ oneU (k₁ U.n (by simp)).1
    (k₁ U.y₁ (by simp)).1 fresh₁
  obtain ⟨m₂,hm₂⟩ : ∃ m₂, m₂ = T.clearOpt m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base (k+1) U.others 0)
      (sweepName base (k+1) 0) (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) U.others 0)) e₀ :=
    ⟨_,rfl⟩
  rw [← hm₂] at wf₂ n₂ keep₂ legs₂ wiresU
  obtain ⟨oy,hoy⟩ : ∃ oy, oy = (clearChain base (k+1) U.others 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hoy] at n₂ legs₂ legsJ₂
  -- the deletion of the face keeps the new names
  have four : ∀ x ∈ [V.ℓ,U.ℓ,uIn,w], x ∈ m.2.1.map Prod.fst := fun x hx => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact inN _ (by simp)
  have e : T.closeDigonBoth m s U V uIn w base k e₀ = T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w ox oy := by
    rw [hm₂,hm₁,hox,hoy]; rfl
  have del : ∀ x ∈ m₂.2.1.map Prod.fst, x ∉ [V.ℓ,U.ℓ,uIn,w] →
      macroWord (T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w ox oy) x = macroWord m₂ x := fun x _ xI => by
    rw [show T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w ox oy = m₂.replaceRegion (T.deleteFaceNodes (!s) V.ℓ U.ℓ uIn w ox oy)
      [copyNode T.L ox,copyNode T.L oy] [V.ℓ,U.ℓ,uIn,w] [] from rfl,
      macroWord_replaceRegion m₂ _ _ _ [] x xI (by simp)]
  have unIn : U.n ∈ m.2.1.map Prod.fst := inN U.n (by simp)
  rw [e]
  refine ⟨fun x hx => ?_,fun y hy => ?_,fun x hx => ?_,fun y hy => ?_⟩
  · rw [← hox] at hx
    obtain ⟨j,rfl⟩ := legsJ₁ x hx
    have xIn₁ : sweepName base k j ∈ m₁.2.1.map Prod.fst := by
      have hv : copyNode T.L (V.ℓ :: ox) ∈ m₁.2.2 :=
        n₁.symm.subset (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
      have hx' : sweepName base k j ∈ (copyNode T.L (V.ℓ :: ox)).2.map Prod.fst := by
        rw [ports_copyNode]; exact List.mem_cons_of_mem _ hx
      obtain ⟨p,hp,hp'⟩ := List.mem_map.mp hx'
      rw [← hp']; exact wf₁.ports _ hv p hp
    have a₂ := keep₂ _ xIn₁ fun h => newK j (h ▸ unIn)
    rw [del _ a₂.1 fun h => newK j (four _ h),a₂.2]
    exact legs₁ _ hx
  · obtain ⟨j,rfl⟩ := clearChain_wiresNamed base k _ y hy
    have a₂ := keep₂ _ (wiresV _ hy).1 fun h => newK j (h ▸ unIn)
    rw [del _ a₂.1 fun h => newK j (four _ h),a₂.2]
    exact (wiresV _ hy).2
  · rw [← hoy] at hx
    obtain ⟨j,rfl⟩ := legsJ₂ x hx
    have xIn₂ : sweepName base (k+1) j ∈ m₂.2.1.map Prod.fst := by
      have hv : copyNode T.L (U.ℓ :: oy) ∈ m₂.2.2 :=
        n₂.symm.subset (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
      have hx' : sweepName base (k+1) j ∈ (copyNode T.L (U.ℓ :: oy)).2.map Prod.fst := by
        rw [ports_copyNode]; exact List.mem_cons_of_mem _ hx
      obtain ⟨p,hp,hp'⟩ := List.mem_map.mp hx'
      rw [← hp']; exact wf₂.ports _ hv p hp
    rw [del _ xIn₂ fun h => newK₁ j (four _ h)]
    exact legs₂ _ hx
  · obtain ⟨j,rfl⟩ := clearChain_wiresNamed base (k+1) _ y hy
    rw [del _ (wiresU _ hy).1 fun h => newK₁ j (four _ h),(wiresU _ hy).2]
    refine crossWord_congr _ _ _ fun e he => ?_
    have he' : e = U.y₁ := by simpa [chainCross,linkOuter] using he
    rw [he']; exact w₁ U.y₁ (by simp)

/-- **A grafted decoder after the clearing of its COPY node has the words of a grafted decoder**
(Section 14): its new root carries the strand letter of its shore and the moved strip at its old root one old word based
at the source one on its two wires. -/
theorem clearGraft_graftWords (word : ℕ → Word) (B : ℕ) (ts : List (ℕ × ℕ × ℕ)) (g : GraftedDecoder) (W₀ : Word)
    (hg : T.GraftWords word g) (mem : g.root ∈ ts.map (·.1))
    (legs : ∀ x ∈ ts.map (·.2.1), word x = [(T.L.strand g.shore,false)])
    (wires : ∀ y ∈ B :: ts.map (·.2.2), word y = W₀) (old : ∀ a ∈ W₀, a.1 ∈ T.oldLetters)
    (based : PathChain T.letterPath 1 W₀) :
    T.GraftWords word (clearGraft B (revChain ts) g) := by
  obtain ⟨dec,⟨gl,gy⟩,oi,ob⟩ := hg
  have mem' : g.root ∈ (revChain ts).map (·.1) := by rw [revChain_fst]; exact List.mem_reverse.mpr mem
  obtain ⟨⟨y,w',r',fr⟩,hl,e₁,e₂,m₁,m₂,m₃,-⟩ := clearLinks_lookup B (revChain ts) g.root mem'
  simp only at e₁ e₂ m₁ m₂
  subst e₁ e₂
  rw [revChain_out] at m₁ m₂
  rw [revChain_new,List.mem_reverse] at m₃
  refine ⟨dec,⟨fun e he => ?_,fun l hl' => ?_⟩,oi,ob⟩
  · simp only [clearGraft,hl,Option.toList_some,List.singleton_append,linkLegs,List.mem_cons] at he
    rcases he with rfl | he
    · exact legs _ m₃
    · exact gl e he
  · simp only [clearGraft,hl,Option.toList_some,List.singleton_append,List.mem_cons] at hl'
    rcases hl' with rfl | hl'
    · simp only
      rw [wires _ (List.mem_cons_of_mem _ m₂),wires _ m₁]
      exact ⟨rfl,old,based⟩
    · exact gy l hl'

/-- Every ribbon of a grafted decoder is a port of one of its nodes. -/
theorem graftRibbons_ports (g : GraftedDecoder) :
    ∀ x ∈ g.input :: (linkLegs g.root g.links ++ g.links.flatMap fun l => [l.1,l.2.1]),
      x ∈ portList (g.nodes T) := by
  intro x hx
  have pn : portList (g.nodes T) = portList (linkNodes (T.strip g.shore) g.root g.links) ++
      [g.input,linkEnd g.root g.links] := by
    simp [GraftedDecoder.nodes,portList_append,portList,decoderNode]
  have pl := linkNodes_portList (T.strip g.shore) g.root g.links
  rw [pn]
  rcases List.mem_cons.mp hx with rfl | hx
  · simp
  rcases List.mem_append.mp hx with hx | hx
  · rcases hl : g.links with _ | ⟨l,ls⟩
    · rw [hl] at hx
      simp only [linkLegs,List.mem_singleton] at hx
      subst hx
      simp [hl,linkEnd]
    · rw [hl] at hx pl
      refine List.mem_append_left _ (pl.symm.subset ?_)
      rcases l with ⟨y₁,y₂,next,fr⟩
      simp only [linkLegs] at hx ⊢
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_append_left _ (by
          rcases ls with _ | ⟨l',ls'⟩ <;> simp [linkLegs,List.dropLast])
      · exact List.mem_append_right _ (List.mem_append_left _ (by simpa using hx))
  · exact List.mem_append_left _ (pl.symm.subset (List.mem_append_right _ (List.mem_append_right _ hx)))

/-- **The grafts of the endpoint closed after the merge of the bare one** (Lemma 14.9): a decoder grafted onto the COPY
node of `B`, with the words of a grafted decoder before the closing and its ribbons away from the named ribbons of the
two endpoints, has them after the closing, cleared onto the new legs of `B`. -/
theorem digonEnds_mergeClose_graftWords (m : Macro) (tA tB : Bool) (A B : GraftSide) (a b : ℕ) (X : List MacroVertex)
    (base e₀ k : ℕ) (E : T.DigonEnds m tA tB A B a b X base e₀ k) (bareA : A.others = []) (oneB : B.others ≠ [])
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (g : GraftedDecoder)
    (hg : T.GraftWords (macroWord m) g) (shore : g.shore = tB) (root : g.root ∈ B.others)
    (names : ∀ x ∈ g.input :: (linkLegs g.root g.links ++ g.links.flatMap fun l => [l.1,l.2.1]),
      x ∈ m.2.1.map Prod.fst)
    (away : ∀ x ∈ g.input :: (linkLegs g.root g.links ++ g.links.flatMap fun l => [l.1,l.2.1]),
      x ∉ [A.n,A.ℓ,b,A.y₂,B.n,B.ℓ,a]) :
    T.GraftWords (macroWord (T.closeLoopSide (m.mergeRegion (T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)])
      (linkLegs A.n [(A.y₁,A.y₂,A.ℓ,false)]) (stemPairs a b [(A.y₁,A.y₂,A.ℓ,false)])) tB B a base k e₀))
      (clearGraft (sweepName base k 0) (revChain (clearChain base k B.others 0)) g) := by
  obtain ⟨-,wf₁,hn₁,keep₁,names₁,prog₁,-⟩ := T.digonEnds_mergeA m tA tB A B a b X base e₀ k E bareA
  obtain ⟨ndB,ℓa,na,apart,othApart⟩ := E.loop_facts T
  have namesE := E.namesIn T
  set m₁ := m.mergeRegion (T.stemRegion tA A.n a b [(A.y₁,A.y₂,A.ℓ,false)]) (linkLegs A.n [(A.y₁,A.y₂,A.ℓ,false)])
    (stemPairs a b [(A.y₁,A.y₂,A.ℓ,false)]) with hm₁
  have kB : ∀ x ∈ [B.n,B.ℓ,B.y₁,B.y₂,a], x ∈ m₁.2.1.map Prod.fst ∧ macroWord m₁ x = macroWord m x := fun x hx =>
    keep₁ x (namesE x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [graftNames])) (apart x hx)
  obtain ⟨bℓ,bn,by',bold,bbased⟩ := E.wordsB
  have wB : T.GraftSideWords (macroWord m₁) tB B :=
    ⟨by rw [(kB B.ℓ (by simp)).2]; exact bℓ,by rw [(kB B.n (by simp)).2]; exact bn,
      by rw [(kB B.y₂ (by simp)).2,(kB B.y₁ (by simp)).2]; exact by',by rw [(kB B.y₁ (by simp)).2]; exact bold,
      by rw [(kB B.y₁ (by simp)).2]; exact bbased⟩
  have wO : ∀ o ∈ B.others, macroWord m₁ o = [(T.L.strand tB,false)] := fun o ho => by
    rw [(keep₁ o (namesE o (List.mem_append_right _ (List.mem_append_right _ ho))) (othApart o ho)).2]
    exact E.othersB o ho
  have fresh₁ : ∀ e ∈ m₁.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < k ∧ e = sweepName base k' j := fun e he =>
    E.fresh e (names₁ e he)
  have emp₁ : m₁.1.word e₀ = [] := by rw [prog₁]; exact E.empty.1
  have len₁ : e₀ < m₁.1.length := by rw [prog₁]; exact E.empty.2
  obtain ⟨-,-,-,keep₂,-,legs₂,-⟩ := T.loopSide_close m₁ wf₁ T.q_nonzero tB B a _ base k e₀ hn₁ oneB ndB ℓa na
    (kB a (by simp)).1 wB wO (by rw [(kB a (by simp)).2]; exact E.hostA) fresh₁ emp₁ len₁ mates
  have wires := T.closeLoopSide_wires m₁ wf₁ tB B a base k e₀ oneB (kB B.n (by simp)).1 (kB B.y₁ (by simp)).1
    (kB a (by simp)).1 (kB B.ℓ (by simp)).1 fresh₁
  -- the grafted decoder keeps its words through the merge and the closing
  have hg' : T.GraftWords (macroWord (T.closeLoopSide m₁ tB B a base k e₀)) g := by
    refine hg.congr T fun x hx => ?_
    have ax := away x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ax
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := ax
    have a₁ := keep₁ x (names x hx) (by simp [h₁,h₂,h₃,h₄])
    have a₂ := keep₂ x a₁.1 (by simp [h₅,h₆,h₇])
    exact a₂.2.trans a₁.2
  refine T.clearGraft_graftWords _ _ _ g _ hg' (by rw [clearChain_fst]; exact root) (fun x hx => ?_)
    (fun y hy => (wires y hy).2) ?_ ?_
  · rw [shore]; exact legs₂ x hx
  · refine old_crossWord _ _ _ fun e he => ?_
    simp [chainCross,linkOuter] at he
    rw [he]; exact wB.2.2.2.1
  · refine pathChain_crossWord _ _ _ fun e he => ?_
    simp [chainCross,linkOuter] at he
    rw [he]; exact wB.2.2.2.2

/-- **The grafts of the two endpoints closed together** (Lemma 14.9): a decoder grafted onto the COPY node of the leaf
or of the hub, with the words of a grafted decoder before the closing and its ribbons away from the named ribbons of
the two endpoints, has them after the closing, cleared onto the new legs of its endpoint. -/
theorem closeDigonBoth_graftWords (m : Macro) (s : Bool) (U V : GraftSide) (uIn w base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepStateT m s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (oneU : U.others ≠ []) (oneV : V.others ≠ []) (g : GraftedDecoder) (hg : T.GraftWords (macroWord m) g)
    (names : ∀ x ∈ g.input :: (linkLegs g.root g.links ++ g.links.flatMap fun l => [l.1,l.2.1]),
      x ∈ m.2.1.map Prod.fst)
    (away : ∀ x ∈ g.input :: (linkLegs g.root g.links ++ g.links.flatMap fun l => [l.1,l.2.1]),
      x ∉ [V.n,U.n,V.ℓ,U.ℓ,uIn,w]) :
    (g.shore = !s → g.root ∈ V.others → T.GraftWords (macroWord (T.closeDigonBoth m s U V uIn w base k e₀))
      (clearGraft (sweepName base k 0) (revChain (clearChain base k V.others 0)) g)) ∧
    (g.shore = s → g.root ∈ U.others → T.GraftWords (macroWord (T.closeDigonBoth m s U V uIn w base k e₀))
      (clearGraft (sweepName base (k+1) 0) (revChain (clearChain base (k+1) U.others 0)) g)) := by
  obtain ⟨-,-,-,keep,-⟩ := T.closeDigonBoth_spec m s U V uIn w base e₀ k X St mates oneU oneV
  obtain ⟨lV,wV,lU,wU⟩ := T.closeDigonBoth_words m s U V uIn w base e₀ k X St mates oneU oneV
  obtain ⟨-,-,-,vold,vbased⟩ := St.wordsV
  obtain ⟨-,-,-,uold,ubased⟩ := St.wordsU
  have hg' : T.GraftWords (macroWord (T.closeDigonBoth m s U V uIn w base k e₀)) g :=
    hg.congr T fun x hx => (keep x (names x hx) (away x hx)).2
  refine ⟨fun sh rt => ?_,fun sh rt => ?_⟩
  · refine T.clearGraft_graftWords _ _ _ g _ hg' (by rw [clearChain_fst]; exact rt) (fun x hx => ?_)
      (fun y hy => wV y hy) ?_ ?_
    · rw [sh]; exact lV x hx
    · refine old_crossWord _ _ _ fun e he => ?_
      simp [chainCross,linkOuter] at he
      rw [he]; exact vold
    · refine pathChain_crossWord _ _ _ fun e he => ?_
      simp [chainCross,linkOuter] at he
      rw [he]; exact vbased
  · refine T.clearGraft_graftWords _ _ _ g _ hg' (by rw [clearChain_fst]; exact rt) (fun x hx => ?_)
      (fun y hy => wU y hy) ?_ ?_
    · rw [sh]; exact lU x hx
    · refine old_crossWord _ _ _ fun e he => ?_
      simp [chainCross,linkOuter] at he
      rw [he]; exact uold
    · refine pathChain_crossWord _ _ _ fun e he => ?_
      simp [chainCross,linkOuter] at he
      rw [he]; exact ubased

/-- **The grafted decoders after the digon** (Lemmas 14.9, 14.11 and 14.22): when the nodes outside the region of
the petal are not physical, the legs of the detached COPY nodes are the roots of the grafted decoders, the grafted
decoders have the words of grafted decoders, and the grafts at one detached COPY node have one shore. -/
theorem tag2WriteDigon_grafts (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (rr : M.rot (M.rot (M.face d)) = M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (rest : T.physOf (blackDigonRest T M hostIn legs old root stem fringe d) = []) :
    (detachedDigon M hostIn root stem fringe d b).flatten.Perm
      ((graftsDigon M hostIn root stem fringe d b).map GraftedDecoder.root) ∧
    (∀ g ∈ graftsDigon M hostIn root stem fringe d b,
      T.GraftWords (macroWord (T.tag2WriteDigon M hostIn root stem fringe d b m)) g) ∧
    (∀ ls ∈ detachedDigon M hostIn root stem fringe d b, ∀ g ∈ graftsDigon M hostIn root stem fringe d b,
      ∀ g' ∈ graftsDigon M hostIn root stem fringe d b, g.root ∈ ls → g'.root ∈ ls → g.shore = g'.shore) := by
  obtain ⟨-,⟨X,St,pX,bV,bU⟩,-⟩ := T.digonPrepare_state_rest M m hostIn legs physical old root stem fringe W d bl rr b
    hb mates
  rw [rest,List.map_nil,List.map_nil] at pX
  obtain ⟨X',St',sub,pX'⟩ := T.sweepT_phys (M.shore (M.face d)) b m.1.length mates
    (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b) _ _ _ _ _ _ X le_rfl St
  have GW := T.sweepT_graftWords (M.shore (M.face d)) b m.1.length mates
    (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b) _ _ _ _ _ _ X le_rfl St
  rw [pX,List.nil_append] at pX'
  have DE := St'.ends_uv
  set s := M.shore (M.face d) with hs
  set n := (tag1Interval M hostIn fringe d b).length with hn
  set E := sweepEndT s b n 8 (tag1Interval M hostIn fringe d b) (leafSide (root (M.face d)) (stem (M.face d)) b 4)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d))) with hE
  set Ug := sweepGraftsU s b n 8 (tag1Interval M hostIn fringe d b) (sweepName b 4 1) with hUg
  set Vg := sweepGraftsV s b n 8 (tag1Interval M hostIn fringe d b) (sweepName b 1 2)
    (passIn (fringe d) (hostIn d) (hostName (M.name d))) with hVg
  set uIn := hostIn (M.face d) with huIn
  set ms := T.sweepT s b m.1.length n 8 (tag1Interval M hostIn fringe d b)
    (T.tag2PrepareT M hostIn root stem fringe d b m)
    (leafSide (root (M.face d)) (stem (M.face d)) b 4)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1) uIn
    (passIn (fringe d) (hostIn d) (hostName (M.name d))) with hms
  replace pX' : (T.physOf X').Perm (Ug.flatMap (GraftedDecoder.nodes T) ++ Vg.flatMap (GraftedDecoder.nodes T)) := pX'
  replace GW : ∀ g ∈ Ug ++ Vg, T.GraftWords (macroWord ms) g := GW
  have oU : E.1.others = Ug.map GraftedDecoder.root := by
    rw [hE,sweepEndT_othersU_roots]; simp [leafSide,hUg]
  have oV : E.2.1.others = Vg.map GraftedDecoder.root := by
    rw [hE,sweepEndT_othersV_roots]; simp [leafSide,hVg]
  have ndO : (E.1.others ++ E.2.1.others).Nodup := DE.othersNd
  have ndV : (E.2.1.others).Nodup := (List.nodup_append.mp ndO).2.1
  have ndU : (E.1.others).Nodup := (List.nodup_append.mp ndO).1
  have shV := sweepGraftsV_shore s b n 8 (tag1Interval M hostIn fringe d b) (sweepName b 1 2)
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  have shU := sweepGraftsU_shore s b n 8 (tag1Interval M hostIn fringe d b) (sweepName b 4 1)
  -- the ribbons of the grafted decoders: ports of the physical other nodes, ribbons of the drawing
  have names := DE.namesIn
  have avoid : ∀ (x : ℕ) (J : List MacroVertex), (∀ v ∈ J, v ∈ X' ∧ T.physNode v = false) → J.Nodup →
      2 ≤ (portList (T.graftSideNodes s E.1 uIn E.2.2 ++ T.graftSideNodes (!s) E.2.1 E.2.2 uIn ++ J)).count x →
      ∀ v ∈ T.physOf X', ∀ p ∈ v.2, p.1 ≠ x := by
    intro x J hJ ndJ two v hv p hp e
    have vX : v ∈ X' := (List.mem_filter.mp hv).1
    have vP : T.physNode v = true := by simpa [physOf] using (List.mem_filter.mp hv).2
    have hx : x ∈ ms.ribbonNames := by
      rw [← e]; exact DE.wf.ports v (DE.nodes.symm.subset (List.mem_append_right _ vX)) p hp
    have sub' : J.Subperm X' := List.subperm_of_subset ndJ fun u hu => (hJ u hu).1
    obtain ⟨Y,hY⟩ : ∃ Y, X'.Perm (J ++ Y) :=
      ⟨eraseAll X' J,(eraseAll_append_perm X' J sub').symm.trans List.perm_append_comm⟩
    have vY : v ∈ Y := by
      rcases List.mem_append.mp (hY.subset vX) with h | h
      · have := (hJ v h).2; rw [vP] at this; exact absurd this (by simp)
      · exact h
    exact notPort_of_twice ms DE.wf _ Y (DE.nodes.trans ((hY.append_left _).trans
      (List.Perm.of_eq (List.append_assoc _ _ _).symm))) x hx two v vY p hp e
  have ribs : ∀ g ∈ Ug ++ Vg, ∀ x ∈ g.input :: (linkLegs g.root g.links ++ g.links.flatMap fun l => [l.1,l.2.1]),
      ∃ v ∈ T.physOf X', ∃ p ∈ v.2, p.1 = x := by
    intro g hg x hx
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (T.graftRibbons_ports g x hx)
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    refine ⟨v,pX'.symm.subset ?_,p,hp',rfl⟩
    rcases List.mem_append.mp hg with hg | hg
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨g,hg,hv⟩)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,hg,hv⟩)
  have ribNames : ∀ g ∈ Ug ++ Vg, ∀ x ∈ g.input :: (linkLegs g.root g.links ++ g.links.flatMap fun l => [l.1,l.2.1]),
      x ∈ ms.2.1.map Prod.fst := by
    intro g hg x hx
    obtain ⟨v,hv,p,hp,rfl⟩ := ribs g hg x hx
    exact DE.wf.ports v (DE.nodes.symm.subset (List.mem_append_right _ (List.mem_filter.mp hv).1)) p hp
  have ribOut : ∀ (y : ℕ) (J : List MacroVertex), (∀ v ∈ J, v ∈ X' ∧ T.physNode v = false) → J.Nodup →
      2 ≤ (portList (T.graftSideNodes s E.1 uIn E.2.2 ++ T.graftSideNodes (!s) E.2.1 E.2.2 uIn ++ J)).count y →
      ∀ g ∈ Ug ++ Vg, ∀ x ∈ g.input :: (linkLegs g.root g.links ++ g.links.flatMap fun l => [l.1,l.2.1]), x ≠ y := by
    intro y J hJ ndJ two g hg x hx
    obtain ⟨v,hv,p,hp,rfl⟩ := ribs g hg x hx
    exact avoid y J hJ ndJ two v hv p hp
  have gU := T.portList_graftSideNodes s E.1 uIn E.2.2
  have gV := T.portList_graftSideNodes (!s) E.2.1 E.2.2 uIn
  have c₂ : ∀ (x : ℕ) (J : List MacroVertex), (x ∈ portList (T.graftSideNodes s E.1 uIn E.2.2) ∧
      x ∈ portList (T.graftSideNodes (!s) E.2.1 E.2.2 uIn ++ J)) ∨
      2 ≤ (portList (T.graftSideNodes s E.1 uIn E.2.2)).count x ∨
      2 ≤ (portList (T.graftSideNodes (!s) E.2.1 E.2.2 uIn)).count x →
      2 ≤ (portList (T.graftSideNodes s E.1 uIn E.2.2 ++ T.graftSideNodes (!s) E.2.1 E.2.2 uIn ++ J)).count x := by
    intro x J h
    rw [portList_append,portList_append,List.count_append,List.count_append]
    rcases h with ⟨h₁,h₂⟩ | h | h
    · rw [portList_append,List.mem_append] at h₂
      have := List.count_pos_iff.mpr h₁
      rcases h₂ with h₂ | h₂
      · have := List.count_pos_iff.mpr h₂; omega
      · have := List.count_pos_iff.mpr h₂; omega
    · omega
    · omega
  have twiceSelf : ∀ (x : ℕ) (l : List ℕ), x ∈ l → 2 ≤ (x :: l).count x := fun x l h => by
    rw [List.count_cons_self]; have := List.count_pos_iff.mpr h; omega
  have nilJ : ∀ v ∈ ([] : List MacroVertex), v ∈ X' ∧ T.physNode v = false := fun v h => absurd h List.not_mem_nil
  have bundleJ : ∀ y, bundleNode m.1.length m.1.length y [] ∈ X' →
      ∀ v ∈ [bundleNode m.1.length m.1.length y []], v ∈ X' ∧ T.physNode v = false := fun y hy v hv => by
    rw [List.mem_singleton.mp hv]; exact ⟨hy,rfl⟩
  -- the named ribbons with two ports on the endpoints
  have oVn := ribOut E.2.1.n [] nilJ List.nodup_nil
    (c₂ _ _ (Or.inr (Or.inr (by rw [gV]; exact twiceSelf _ _ (by simp)))))
  have oUn := ribOut E.1.n [] nilJ List.nodup_nil (c₂ _ _ (Or.inr (Or.inl (by rw [gU]; exact twiceSelf _ _ (by simp)))))
  have twiceApp : ∀ (x : ℕ) (A B : List ℕ), x ∈ A → x ∈ B → 2 ≤ (A ++ B).count x := fun x A B ha hb => by
    rw [List.count_append]; have := List.count_pos_iff.mpr ha; have := List.count_pos_iff.mpr hb; omega
  have oVℓ := ribOut E.2.1.ℓ [] nilJ List.nodup_nil (c₂ _ _ (Or.inr (Or.inr (by
    have e : E.2.1.n :: (E.2.1.others ++ [E.2.1.ℓ,E.2.1.y₁,E.2.1.n,E.2.1.y₂,E.2.1.ℓ,E.2.2,uIn]) =
        (E.2.1.n :: E.2.1.others ++ [E.2.1.ℓ,E.2.1.y₁,E.2.1.n,E.2.1.y₂]) ++ [E.2.1.ℓ,E.2.2,uIn] := by simp
    rw [gV,e]; exact twiceApp _ _ _ (by simp) (by simp)))))
  have oUℓ := ribOut E.1.ℓ [] nilJ List.nodup_nil (c₂ _ _ (Or.inr (Or.inl (by
    have e : E.1.n :: (E.1.others ++ [E.1.ℓ,E.1.y₁,E.1.n,E.1.y₂,E.1.ℓ,uIn,E.2.2]) =
        (E.1.n :: E.1.others ++ [E.1.ℓ,E.1.y₁,E.1.n,E.1.y₂]) ++ [E.1.ℓ,uIn,E.2.2] := by simp
    rw [gU,e]; exact twiceApp _ _ _ (by simp) (by simp)))))
  have ouIn := ribOut uIn [] nilJ List.nodup_nil (c₂ _ _ (Or.inl ⟨by rw [gU]; simp,by rw [List.append_nil,gV]; simp⟩))
  have ow := ribOut E.2.2 [] nilJ List.nodup_nil (c₂ _ _ (Or.inl ⟨by rw [gU]; simp,by rw [List.append_nil,gV]; simp⟩))
  show (((if E.2.1.others = [] then [] else [(clearChain b (8 + 2 * n) E.2.1.others 0).map (·.2.1)]) ++
      (if E.1.others = [] then [] else [(clearChain b (if E.2.1.others = [] then 8 + 2 * n else 8 + 2 * n + 1)
        E.1.others 0).map (·.2.1)])).flatten.Perm
      ((Vg.map (clearGraft (sweepName b (8 + 2 * n) 0) (revChain (clearChain b (8 + 2 * n) E.2.1.others 0))) ++
        Ug.map (clearGraft (sweepName b (if E.2.1.others = [] then 8 + 2 * n else 8 + 2 * n + 1) 0)
          (revChain (clearChain b (if E.2.1.others = [] then 8 + 2 * n else 8 + 2 * n + 1) E.1.others 0)))).map
        GraftedDecoder.root)) ∧
    (∀ g ∈ Vg.map (clearGraft (sweepName b (8 + 2 * n) 0) (revChain (clearChain b (8 + 2 * n) E.2.1.others 0))) ++
        Ug.map (clearGraft (sweepName b (if E.2.1.others = [] then 8 + 2 * n else 8 + 2 * n + 1) 0)
          (revChain (clearChain b (if E.2.1.others = [] then 8 + 2 * n else 8 + 2 * n + 1) E.1.others 0))),
      T.GraftWords (macroWord (T.closeDigon ms s E.1 E.2.1 uIn E.2.2 b (8 + 2 * n) m.1.length)) g) ∧
    (∀ ls ∈ (if E.2.1.others = [] then [] else [(clearChain b (8 + 2 * n) E.2.1.others 0).map (·.2.1)]) ++
      (if E.1.others = [] then [] else [(clearChain b (if E.2.1.others = [] then 8 + 2 * n else 8 + 2 * n + 1)
        E.1.others 0).map (·.2.1)]),
      ∀ g ∈ Vg.map (clearGraft (sweepName b (8 + 2 * n) 0) (revChain (clearChain b (8 + 2 * n) E.2.1.others 0))) ++
        Ug.map (clearGraft (sweepName b (if E.2.1.others = [] then 8 + 2 * n else 8 + 2 * n + 1) 0)
          (revChain (clearChain b (if E.2.1.others = [] then 8 + 2 * n else 8 + 2 * n + 1) E.1.others 0))),
      ∀ g' ∈ Vg.map (clearGraft (sweepName b (8 + 2 * n) 0) (revChain (clearChain b (8 + 2 * n) E.2.1.others 0))) ++
        Ug.map (clearGraft (sweepName b (if E.2.1.others = [] then 8 + 2 * n else 8 + 2 * n + 1) 0)
          (revChain (clearChain b (if E.2.1.others = [] then 8 + 2 * n else 8 + 2 * n + 1) E.1.others 0))),
      g.root ∈ ls → g'.root ∈ ls → g.shore = g'.shore)
  -- the roots of the cleared grafts are the new legs of the clearing
  have rootsEq : ∀ (K : ℕ) (os : List ℕ) (G : List GraftedDecoder), G.map GraftedDecoder.root = os → os.Nodup →
      (G.map (clearGraft (sweepName b K 0) (revChain (clearChain b K os 0)))).map GraftedDecoder.root =
        (clearChain b K os 0).map (·.2.1) := by
    intro K os G hG ndos
    have ndts : ((clearChain b K os 0).map (·.1)).Nodup := by rw [clearChain_fst]; exact ndos
    rw [revChain_legs _ ndts,clearChain_fst,← hG,List.map_map,List.map_map]
    rfl
  have rootIn : ∀ (K : ℕ) (os : List ℕ) (g : GraftedDecoder), g.root ∈ os → os.Nodup →
      (clearGraft (sweepName b K 0) (revChain (clearChain b K os 0)) g).root ∈ (clearChain b K os 0).map (·.2.1) := by
    intro K os g hg ndos
    have ndts : ((clearChain b K os 0).map (·.1)).Nodup := by rw [clearChain_fst]; exact ndos
    rw [revChain_legs _ ndts]
    exact List.mem_map_of_mem (by rw [clearChain_fst]; exact hg)
  unfold closeDigon
  by_cases hU : E.1.others = []
  · have Ug0 : Ug = [] := List.map_eq_nil_iff.mp (oU.symm.trans hU)
    by_cases hV : E.2.1.others = []
    · have Vg0 : Vg = [] := List.map_eq_nil_iff.mp (oV.symm.trans hV)
      simp only [hU,hV,↓reduceIte,Ug0,Vg0,List.map_nil,List.append_nil,List.flatten_nil,List.not_mem_nil,
        IsEmpty.forall_iff,implies_true,and_self,List.Perm.refl]
    · -- the hub without graft, the leaf grafted
      have EU : E.1 = leafSide (root (M.face d)) (stem (M.face d)) b 4 := sweepEndT_U_of_nil s b n 8 _ _ _ _ _ Ug0
      have EUy : E.1.y₂ = sweepName b 4 2 := by rw [EU]; rfl
      have oUy := ribOut E.1.y₂ [bundleNode m.1.length m.1.length E.1.y₂ []] (bundleJ _ (by rw [EUy]; exact sub _ bU))
        (List.nodup_singleton _)
        (c₂ _ _ (Or.inl ⟨by rw [gU]; simp,by rw [portList_append]; simp [portList,bundleNode]⟩))
      simp only [hU,hV,↓reduceIte,Ug0,List.map_nil,List.append_nil,List.nil_append,List.flatten_cons,
        List.flatten_nil,List.mem_singleton,List.mem_cons,List.not_mem_nil,or_false]
      refine ⟨List.Perm.of_eq (rootsEq _ _ _ oV.symm ndV).symm,fun g hg => ?_,?_⟩
      · obtain ⟨g₀,hg₀,rfl⟩ := List.mem_map.mp hg
        have hg₀' : g₀ ∈ Ug ++ Vg := List.mem_append_right _ hg₀
        exact T.digonEnds_mergeClose_graftWords ms s (!s) E.1 E.2.1 uIn E.2.2 X' b m.1.length (8 + 2 * n) DE hU hV
          mates g₀ (GW g₀ hg₀') (shV g₀ hg₀) (by rw [oV]; exact List.mem_map_of_mem hg₀) (ribNames g₀ hg₀')
          (fun x hx h => by
            simp only [List.mem_cons,List.not_mem_nil,or_false] at h
            rcases h with h | h | h | h | h | h | h
            · exact oUn g₀ hg₀' x hx h
            · exact oUℓ g₀ hg₀' x hx h
            · exact ow g₀ hg₀' x hx h
            · exact oUy g₀ hg₀' x hx h
            · exact oVn g₀ hg₀' x hx h
            · exact oVℓ g₀ hg₀' x hx h
            · exact ouIn g₀ hg₀' x hx h)
      · intro ls hls g hg g' hg' _ _
        obtain ⟨g₀,hg₀,rfl⟩ := List.mem_map.mp hg
        obtain ⟨g₀',hg₀',rfl⟩ := List.mem_map.mp hg'
        exact (shV g₀ hg₀).trans (shV g₀' hg₀').symm
  · have Ugn : Ug ≠ [] := fun h => hU (by rw [oU,h]; rfl)
    by_cases hV : E.2.1.others = []
    · -- the leaf without graft, the hub grafted
      have Vg0 : Vg = [] := List.map_eq_nil_iff.mp (oV.symm.trans hV)
      have EV : E.2.1 = leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
          (sweepName b 0 2)) b 1 := sweepEndT_V_of_nil s b n 8 _ _ _ _ _ Vg0
      have EVy : E.2.1.y₂ = sweepName b 1 2 := by rw [EV]; rfl
      have oVy := ribOut E.2.1.y₂ [bundleNode m.1.length m.1.length E.2.1.y₂ []]
        (bundleJ _ (by rw [EVy]; exact sub _ bV)) (List.nodup_singleton _) (by
          rw [portList_append,List.count_append]
          have h₁ : 0 < (portList (T.graftSideNodes s E.1 uIn E.2.2 ++ T.graftSideNodes (!s) E.2.1 E.2.2 uIn)).count
              E.2.1.y₂ := List.count_pos_iff.mpr (by rw [portList_append,gV]; simp)
          have h₂ : 0 < (portList [bundleNode m.1.length m.1.length E.2.1.y₂ []]).count E.2.1.y₂ :=
            List.count_pos_iff.mpr (by simp [portList,bundleNode])
          omega)
      simp only [hU,hV,↓reduceIte,Vg0,List.map_nil,List.append_nil,List.nil_append,List.flatten_cons,
        List.flatten_nil,List.mem_singleton,List.mem_cons,List.not_mem_nil,or_false]
      refine ⟨List.Perm.of_eq (rootsEq _ _ _ oU.symm ndU).symm,fun g hg => ?_,?_⟩
      · obtain ⟨g₀,hg₀,rfl⟩ := List.mem_map.mp hg
        have hg₀' : g₀ ∈ Ug ++ Vg := List.mem_append_left _ hg₀
        have DE' := St'.ends_vu
        exact T.digonEnds_mergeClose_graftWords ms (!s) s E.2.1 E.1 E.2.2 uIn X' b m.1.length (8 + 2 * n) DE' hV hU
          mates g₀ (GW g₀ hg₀') (shU g₀ hg₀) (by rw [oU]; exact List.mem_map_of_mem hg₀) (ribNames g₀ hg₀')
          (fun x hx h => by
            simp only [List.mem_cons,List.not_mem_nil,or_false] at h
            rcases h with h | h | h | h | h | h | h
            · exact oVn g₀ hg₀' x hx h
            · exact oVℓ g₀ hg₀' x hx h
            · exact ouIn g₀ hg₀' x hx h
            · exact oVy g₀ hg₀' x hx h
            · exact oUn g₀ hg₀' x hx h
            · exact oUℓ g₀ hg₀' x hx h
            · exact ow g₀ hg₀' x hx h)
      · intro ls hls g hg g' hg' _ _
        obtain ⟨g₀,hg₀,rfl⟩ := List.mem_map.mp hg
        obtain ⟨g₀',hg₀',rfl⟩ := List.mem_map.mp hg'
        exact (shU g₀ hg₀).trans (shU g₀' hg₀').symm
    · -- both endpoints grafted
      simp only [hU,hV,↓reduceIte,List.flatten_cons,List.flatten_nil,List.append_nil,List.map_append,
        List.mem_cons,List.not_mem_nil,or_false,List.singleton_append]
      have BW := fun g hg => T.closeDigonBoth_graftWords ms s E.1 E.2.1 uIn E.2.2 b m.1.length (8 + 2 * n) X' St'
        mates hU hV g (GW g hg) (ribNames g hg) (fun x hx h => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with h | h | h | h | h | h
          · exact oVn g hg x hx h
          · exact oUn g hg x hx h
          · exact oVℓ g hg x hx h
          · exact oUℓ g hg x hx h
          · exact ouIn g hg x hx h
          · exact ow g hg x hx h)
      refine ⟨List.Perm.of_eq ?_,fun g hg => ?_,?_⟩
      · rw [rootsEq _ _ _ oV.symm ndV,rootsEq _ _ _ oU.symm ndU]
      · rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨g₀,hg₀,rfl⟩ := List.mem_map.mp hg
          exact (BW g₀ (List.mem_append_right _ hg₀)).1 (shV g₀ hg₀) (by rw [oV]; exact List.mem_map_of_mem hg₀)
        · obtain ⟨g₀,hg₀,rfl⟩ := List.mem_map.mp hg
          exact (BW g₀ (List.mem_append_left _ hg₀)).2 (shU g₀ hg₀) (by rw [oU]; exact List.mem_map_of_mem hg₀)
      · -- the new legs of the two clearings are apart
        have apart : ∀ x ∈ (clearChain b (8 + 2 * n) E.2.1.others 0).map (·.2.1),
            x ∉ (clearChain b (8 + 2 * n + 1) E.1.others 0).map (·.2.1) := by
          intro x hx hx'
          obtain ⟨j,-,e⟩ := (clearChain_fresh b _ _ 0).2 x (List.mem_append_left _ hx)
          obtain ⟨j',-,e'⟩ := (clearChain_fresh b _ _ 0).2 x (List.mem_append_left _ hx')
          have := (sweepName_injective b (e.symm.trans e')).1
          omega
        have side : ∀ g ∈ Vg.map (clearGraft (sweepName b (8 + 2 * n) 0)
              (revChain (clearChain b (8 + 2 * n) E.2.1.others 0))) ++
            Ug.map (clearGraft (sweepName b (8 + 2 * n + 1) 0) (revChain (clearChain b (8 + 2 * n + 1) E.1.others 0))),
            (g.root ∈ (clearChain b (8 + 2 * n) E.2.1.others 0).map (·.2.1) ∧ g.shore = !s) ∨
            (g.root ∈ (clearChain b (8 + 2 * n + 1) E.1.others 0).map (·.2.1) ∧ g.shore = s) := by
          intro g hg
          rcases List.mem_append.mp hg with hg | hg
          · obtain ⟨g₀,hg₀,rfl⟩ := List.mem_map.mp hg
            exact Or.inl ⟨rootIn _ _ g₀ (by rw [oV]; exact List.mem_map_of_mem hg₀) ndV,shV g₀ hg₀⟩
          · obtain ⟨g₀,hg₀,rfl⟩ := List.mem_map.mp hg
            exact Or.inr ⟨rootIn _ _ g₀ (by rw [oU]; exact List.mem_map_of_mem hg₀) ndU,shU g₀ hg₀⟩
        intro ls hls g hg g' hg' r r'
        rcases hls with rfl | rfl
        · rcases side g hg with ⟨-,sg⟩ | ⟨rg,-⟩
          · rcases side g' hg' with ⟨-,sg'⟩ | ⟨rg',-⟩
            · rw [sg,sg']
            · exact absurd rg' (apart _ r')
          · exact absurd rg (apart _ r)
        · rcases side g hg with ⟨rg,-⟩ | ⟨-,sg⟩
          · exact absurd r (apart _ rg)
          · rcases side g' hg' with ⟨rg',-⟩ | ⟨-,sg'⟩
            · exact absurd r' (apart _ rg')
            · rw [sg,sg']

end ReplayTable

end SymPlGH.Record.Direct
