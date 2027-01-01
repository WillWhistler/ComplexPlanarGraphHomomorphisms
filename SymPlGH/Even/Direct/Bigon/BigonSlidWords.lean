module

public import SymPlGH.Even.Direct.Bigon.BigonSweepFrame
public import SymPlGH.Even.Direct.Bigon.BigonSweepJunction

/-!
# The words of a slid leaf

See Section 14. The leaf slid by a step of the sweep keeps the structure
of
a fringe leaf (`LeafShape`) in the drawing after the slide and the junction after its visit: its decoder, legs and old
ribbons keep their words, its new leg reads the strand word of its first leg, and the strip of the visit writes, through
the junction, the word of the wire it was cut from (`sweepCore_afterJ_slidShape`, `sweepState_beforeJ_slidShape`).

* `Macro.junctionAfter_word_yo`: the fresh ribbon of a junction reads the word of the wire it passes the word on to.
* `ChainWords.last_y`: a chain whose last outer `Y` ribbon is replaced by one of the same word.
* `slide_freshWord`: a reused leg or a fresh ribbon of a plane slide reads the word of its source.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The fresh ribbon of a junction reads the word of the wire it passes the word on to. -/
theorem Macro.junctionAfter_word_yo (m : Macro) (label legIn yIn y legOut yo e₀ : ℕ)
    (new : yo ∉ m.2.1.map Prod.fst) :
    macroWord (m.junctionAfter label legIn yIn y legOut yo e₀) yo = macroWord m y := by
  unfold Macro.junctionAfter
  rw [macroWord_replaceRegion_fresh m _ _ [] [(yo,m.address y)] (by simp) yo (m.address y) (by simp)
    (fun h => absurd h new)]
  rfl

/-- **A chain of strips whose last outer `Y` ribbon is replaced** by a ribbon of the same word keeps its words, when its
other ribbons keep theirs. -/
theorem ChainWords.last_y {word word' : ℕ → Word} {oldLetters : List ℕ} {letterPath : ℕ → ℕ × ℕ} {x prev : ℕ}
    {links : List StripLink} {y₁ y g : ℕ} (yo : ℕ)
    (h : ChainWords word oldLetters letterPath x prev (links ++ [(y₁,y,g,true)]))
    (legs : ∀ e ∈ linkLegs prev links ++ [g], word' e = word e)
    (ys : ∀ e ∈ chainYs links ++ [y₁], word' e = word e) (hyo : word' yo = word y) :
    ChainWords word' oldLetters letterPath x prev (links ++ [(y₁,yo,g,true)]) := by
  obtain ⟨hl,hk⟩ := h
  rw [linkLegs_append_single] at hl
  refine ⟨fun e he => ?_,fun l hl' => ?_⟩
  · rw [linkLegs_append_single] at he
    rw [legs e he]; exact hl e he
  · rcases List.mem_append.mp hl' with hl' | hl'
    · obtain ⟨e₁,e₂,e₃⟩ := hk l (List.mem_append_left _ hl')
      have m₁ : l.1 ∈ chainYs links ++ [y₁] := List.mem_append_left _ (List.mem_flatMap.mpr ⟨l,hl',by simp⟩)
      have m₂ : l.2.1 ∈ chainYs links ++ [y₁] := List.mem_append_left _ (List.mem_flatMap.mpr ⟨l,hl',by simp⟩)
      rw [ys _ m₁,ys _ m₂]
      exact ⟨e₁,e₂,e₃⟩
    · rw [List.mem_singleton.mp hl']
      obtain ⟨e₁,e₂,e₃⟩ := hk (y₁,y,g,true) (List.mem_append_right _ List.mem_cons_self)
      have m₁ : y₁ ∈ chainYs links ++ [y₁] := List.mem_append_right _ List.mem_cons_self
      refine ⟨?_,?_,?_⟩
      · show word' yo = word' y₁
        rw [hyo,ys _ m₁]; exact e₁
      · show ∀ a ∈ word' y₁, a.1 ∈ oldLetters
        rw [ys _ m₁]; exact e₂
      · show PathChain letterPath 1 (word' y₁)
        rw [ys _ m₁]; exact e₃

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A reused leg or a fresh ribbon of a plane slide reads the word of its source.** -/
theorem slide_freshWord (m : Macro) (R R' : List MacroVertex) (f : FringeLeaf) (nA rB ℓA ym src b₀ hmid g bx : ℕ)
    (nd : ((slideFresh m f nA rB ℓA ym src b₀ hmid g).map Prod.fst).Nodup) (e a : ℕ)
    (mem : (e,a) ∈ slideFresh m f nA rB ℓA ym src b₀ hmid g) (eb : e ≠ b₀) (ebx : e ≠ bx)
    (notKept : e ∈ m.2.1.map Prod.fst → e ∈ nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links) :
    macroWord ((m.replaceRegion R R' (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links)
      (slideFresh m f nA rB ℓA ym src b₀ hmid g)).rename (Equiv.swap b₀ bx)) e = m.1.word a := by
  rw [macroWord_rename_swap,Equiv.swap_apply_of_ne_of_ne eb ebx]
  exact macroWord_replaceRegion_fresh m R R' _ _ nd e a mem notKept

/-- **The leaf slid after the corner of `U` keeps the structure of a fringe leaf** (Lemma 14.9): in
the drawing after the
plane slide its legs and old ribbons keep their words, its new leg reads the strand word of its first leg, and the strip
of the visit writes the word of the wire `U.y₁`. -/
theorem sweepCore_after_slidShape (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex)
    (VNames VOthers : List ℕ) (uIn uOut vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepCore m s U VN VNames VOthers uIn uOut vIn (f :: rest) base e₀ k X) :
    let m' := T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin U.bout
      (sweepName base k 1) (sweepName base k 2) U.others
    T.LeafShape (macroWord m') (slideLeafBefore f U.y₁ (sweepName base k 0) (sweepName base k 2) (sweepName base k 1)
      U.bin) ∧ PathChain T.letterPath 1 (macroWord m' f.input) ∧
      macroWord m' (sweepName base k 1) = [(T.L.host,false)] ∧ macroWord m' U.bin = [(T.L.host,false)] := by
  intro m'
  obtain ⟨fin,-⟩ := St.path
  subst fin
  obtain ⟨nd,-,-⟩ := T.sweepCore_after_data m s U VN VNames VOthers uIn vIn f rest base e₀ k X St
  have new := sweepName_not_mem m base k St.fresh
  have names := St.namesIn T
  obtain ⟨shape,based⟩ := St.leaves f List.mem_cons_self
  obtain ⟨-,-,-,-,oldW,basedW,binW₀,-⟩ := St.wordsU
  have hm' : m' = (m.replaceRegion (T.slideAfterOld s f U.ℓ U.n U.r U.y₁ U.y₂ uIn f.hostIn U.bin U.bout U.others)
      (T.slideNewNodesAfterPlane s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostOut U.bin U.bout
        (sweepName base k 1) (sweepName base k 2) U.others)
      (U.n :: U.r :: U.ℓ :: f.hostIn :: linkLegs f.leg f.links)
      (slideFresh m f U.n U.r U.ℓ (sweepName base k 0) U.y₁ (sweepName base k 1) f.hostIn
        (sweepName base k 2))).rename (Equiv.swap (sweepName base k 1) U.bin) := rfl
  -- the names of the leaf are names of the drawing, apart from the region and the exchanged ribbons
  have fRib : ∀ x ∈ leafRibbons f, x ∈ m.2.1.map Prod.fst := fun x hx =>
    names x (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,List.mem_cons_self,hx⟩)))
  have ndF : ((slideFresh m f U.n U.r U.ℓ (sweepName base k 0) U.y₁ (sweepName base k 1) f.hostIn
      (sweepName base k 2)).map Prod.fst).Nodup := by
    rw [slideFresh_names,linkLegs_append_single]
    exact nodup_of_count_le nd fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
  -- the old ribbons of the leaf and the wire `U.y₁` keep their words
  have keepOld : ∀ x ∈ f.input :: chainYs f.links ++ [U.y₁], macroWord m' x = macroWord m x := by
    intro x hx
    have xName : x ∈ m.2.1.map Prod.fst := by
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact fRib _ (by simp [leafRibbons])
        · exact fRib _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx)))
      · rw [List.mem_singleton.mp hx]; exact names _ (by simp [coreNames])
    have cnt : ∀ z, (x :: (U.n :: U.r :: U.ℓ :: f.hostIn :: linkLegs f.leg f.links) ++ [U.bin]).count z ≤
        (U.n :: U.r :: U.ℓ :: U.y₁ :: U.y₂ :: sweepName base k 0 :: f.hostOut :: U.bin :: U.bout ::
          sweepName base k 1 :: sweepName base k 2 :: uIn :: f.hostIn :: f.input ::
          (linkLegs f.leg f.links ++ chainYs f.links)).count z := by
      intro z
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · simp only [List.count_cons,List.count_append,List.count_nil]; omega
        · obtain ⟨ys,ys',e⟩ := List.append_of_mem hx
          rw [e]
          simp only [List.count_cons,List.count_append,List.count_nil]; omega
      · rw [List.mem_singleton.mp hx]
        simp only [List.count_cons,List.count_append,List.count_nil]; omega
    have ndx := nodup_of_count_le nd cnt
    rw [List.cons_append,List.nodup_cons] at ndx
    have xI : x ∉ U.n :: U.r :: U.ℓ :: f.hostIn :: linkLegs f.leg f.links := fun h => ndx.1 (List.mem_append_left _ h)
    have xb : x ≠ U.bin := fun h => ndx.1 (List.mem_append_right _ (by simp [h]))
    exact (slide_keep m (T.slideAfterOld s f U.ℓ U.n U.r U.y₁ U.y₂ uIn f.hostIn U.bin U.bout U.others)
      (T.slideNewNodesAfterPlane s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostOut U.bin U.bout
        (sweepName base k 1) (sweepName base k 2) U.others) f U.n U.r U.ℓ (sweepName base k 0) U.y₁ (sweepName base k 1)
      f.hostIn
      (sweepName base k 2) U.bin x xName xI (new 0) (new 1) (new 2) xb).2
  -- the legs of the leaf, reused at their own addresses, and the new leg at the address of the first leg
  have legW : ∀ e ∈ linkLegs f.leg f.links, macroWord m' e = macroWord m e := by
    intro e he
    have eName := fRib e (by simp [leafRibbons,he])
    have eb : e ≠ U.bin := fun h => by
      have := nodup_of_count_le nd (l' := [e,U.bin]) fun z => by
        obtain ⟨ys,ys',eq⟩ := List.append_of_mem he
        rw [h] at eq ⊢
        simp only [eq,List.count_cons,List.count_append,List.count_nil]; omega
      simp [h] at this
    rw [hm']
    exact slide_freshWord m _ _ f _ _ _ _ _ _ _ _ _ ndF e (m.address e)
      (by simp only [slideFresh,List.mem_append,List.mem_map]; exact Or.inl (Or.inr ⟨e,he,rfl⟩))
      (fun h => new 1 (h ▸ eName)) eb (fun _ => by simp [he])
  have gW : macroWord m' (sweepName base k 2) = macroWord m f.leg := by
    rw [hm']
    exact slide_freshWord m _ _ f _ _ _ _ _ _ _ _ _ ndF _ (m.address f.leg) (by simp [slideFresh])
      (fun h => by have := (sweepName_injective base h).2; omega)
      (fun h => by simp [h] at nd) (fun h => absurd h (new 2))
  have ymW : macroWord m' (sweepName base k 0) = macroWord m U.y₁ := by
    rw [hm']
    exact slide_freshWord m _ _ f _ _ _ _ _ _ _ _ _ ndF _ (m.address U.y₁) (by simp [slideFresh])
      (fun h => by have := (sweepName_injective base h).2; omega)
      (fun h => by simp [h] at nd) (fun h => absurd h (new 0))
  have strand : macroWord m f.leg = [(T.L.strand f.shore,false)] := shape.chain.1 f.leg (head_mem_linkLegs _ _)
  -- the two host ribbons of the slid leaf: the old ribbon `U.bin` renamed, and the fresh one named `U.bin`
  have s1W : macroWord m' (sweepName base k 1) = [(T.L.host,false)] := by
    have hbI : U.bin ∉ U.n :: U.r :: U.ℓ :: f.hostIn :: linkLegs f.leg f.links := by
      have := nodup_of_count_le nd (l' := U.bin :: (U.n :: U.r :: U.ℓ :: f.hostIn :: linkLegs f.leg f.links))
        fun z => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
      exact (List.nodup_cons.mp this).1
    have hbF : U.bin ∉ (slideFresh m f U.n U.r U.ℓ (sweepName base k 0) U.y₁ (sweepName base k 1) f.hostIn
        (sweepName base k 2)).map Prod.fst := by
      rw [slideFresh_names,linkLegs_append_single]
      have := nodup_of_count_le nd (l' := U.bin :: U.n :: U.r :: U.ℓ :: sweepName base k 0 :: sweepName base k 1 ::
        (linkLegs f.leg f.links ++ [sweepName base k 2]))
        fun z => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
      exact (List.nodup_cons.mp this).1
    rw [hm',macroWord_rename_swap,Equiv.swap_apply_left,macroWord_replaceRegion _ _ _ _ _ U.bin hbI hbF]
    exact binW₀
  have binW : macroWord m' U.bin = [(T.L.host,false)] := by
    rw [hm',macroWord_rename_swap,Equiv.swap_apply_right,
      macroWord_replaceRegion_fresh m _ _ _ _ ndF _ (m.address f.hostIn) (by simp [slideFresh])
        (fun h => absurd h (new 1)),← macroWord_eq_address]
    exact St.hosts _ (by simp)
  refine ⟨⟨shape.member,fun l hl => ?_,⟨fun e he => ?_,fun l hl => ?_⟩,fun a ha => ?_⟩,?_,s1W,binW⟩
  · change l ∈ f.links ++ [(U.y₁,sweepName base k 0,sweepName base k 2,true)] at hl
    rcases List.mem_append.mp hl with hl | hl
    · exact shape.flags l hl
    · rw [List.mem_singleton.mp hl]
  · show macroWord m' e = [(T.L.strand f.shore,false)]
    change e ∈ linkLegs f.leg (f.links ++ [(U.y₁,sweepName base k 0,sweepName base k 2,true)]) at he
    rw [linkLegs_append_single] at he
    rcases List.mem_append.mp he with he | he
    · rw [legW e he]; exact shape.chain.1 e he
    · rw [List.mem_singleton.mp he,gW]; exact strand
  · change l ∈ f.links ++ [(U.y₁,sweepName base k 0,sweepName base k 2,true)] at hl
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨e₁,e₂,e₃⟩ := shape.chain.2 l hl
      have m₁ : l.1 ∈ f.input :: chainYs f.links ++ [U.y₁] :=
        List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))
      have m₂ : l.2.1 ∈ f.input :: chainYs f.links ++ [U.y₁] :=
        List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))
      rw [keepOld _ m₁,keepOld _ m₂]
      exact ⟨e₁,e₂,e₃⟩
    · rw [List.mem_singleton.mp hl]
      have my : U.y₁ ∈ f.input :: chainYs f.links ++ [U.y₁] := List.mem_append_right _ List.mem_cons_self
      refine ⟨?_,?_,?_⟩
      · show macroWord m' (sweepName base k 0) = macroWord m' U.y₁
        rw [ymW,keepOld _ my]
      · show ∀ a ∈ macroWord m' U.y₁, a.1 ∈ T.oldLetters
        rw [keepOld _ my]; exact oldW
      · show PathChain T.letterPath 1 (macroWord m' U.y₁)
        rw [keepOld _ my]; exact basedW
  · have mi : f.input ∈ f.input :: chainYs f.links ++ [U.y₁] := List.mem_append_left _ List.mem_cons_self
    change a ∈ macroWord m' f.input at ha
    rw [keepOld _ mi] at ha
    exact shape.oldInput a ha
  · rw [keepOld f.input (List.mem_append_left _ List.mem_cons_self)]; exact based

/-- **The leaf slid after the corner of `U` keeps the structure of a fringe leaf through the junction after its visit**
(Section 14): it ends on the fresh ribbon `sweepName base k 3`, which reads the word of the cut wire. -/
theorem sweepCore_afterJ_slidShape (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex)
    (VNames VOthers : List ℕ) (uIn uOut vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepCore m s U VN VNames VOthers uIn uOut vIn (f :: rest) base e₀ k X) :
    T.LeafShape (macroWord (T.slideAfterJ m s f U uIn base k e₀))
      (slideLeafBefore f U.y₁ (sweepName base k 3) (sweepName base k 2) (sweepName base k 1) U.bin) ∧
      PathChain T.letterPath 1 (macroWord (T.slideAfterJ m s f U uIn base k e₀) f.input) ∧
      macroWord (T.slideAfterJ m s f U uIn base k e₀) (sweepName base k 1) = [(T.L.host,false)] ∧
      macroWord (T.slideAfterJ m s f U uIn base k e₀) U.bin = [(T.L.host,false)] := by
  obtain ⟨shape,based,s1W,binW⟩ :=
    T.sweepCore_after_slidShape m s U VN VNames VOthers uIn uOut vIn f rest base e₀ k X St
  have new := sweepName_not_mem m base k St.fresh
  have names := St.namesIn T
  have newJ := T.sweepCore_afterJ_new m s U VN VNames VOthers uIn uOut vIn f rest base e₀ k X St
  have fRib : ∀ x ∈ leafRibbons f, x ∈ m.2.1.map Prod.fst := fun x hx =>
    names x (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,List.mem_cons_self,hx⟩)))
  -- the junction keeps the words of every ribbon other than its fresh one
  have same : ∀ x, x ≠ sweepName base k 3 → macroWord (T.slideAfterJ m s f U uIn base k e₀) x =
      macroWord (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin
        U.bout (sweepName base k 1) (sweepName base k 2) U.others) x := fun x hx =>
    Macro.junctionAfter_word _ _ _ _ _ _ _ _ x hx
  have notK3 : ∀ x ∈ m.2.1.map Prod.fst, x ≠ sweepName base k 3 := fun x hx e => new 3 (e ▸ hx)
  have hyo : macroWord (T.slideAfterJ m s f U uIn base k e₀) (sweepName base k 3) =
      macroWord (T.slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut U.bin
        U.bout (sweepName base k 1) (sweepName base k 2) U.others) (sweepName base k 0) :=
    Macro.junctionAfter_word_yo _ _ _ _ _ _ _ _ newJ
  have s3 : sweepName base k 1 ≠ sweepName base k 3 := fun h => by have := (sweepName_injective base h).2; omega
  refine ⟨⟨shape.member,fun l hl => ?_,ChainWords.last_y (sweepName base k 3) shape.chain (fun e he => same e ?_)
    (fun e he => same e ?_) hyo,fun a ha => ?_⟩,?_,(same _ s3).trans s1W,
    (same _ (notK3 _ (names _ (by simp [coreNames])))).trans binW⟩
  · change l ∈ f.links ++ [(U.y₁,sweepName base k 3,sweepName base k 2,true)] at hl
    rcases List.mem_append.mp hl with hl | hl
    · exact shape.flags l (List.mem_append_left _ hl)
    · rw [List.mem_singleton.mp hl]
  · rcases List.mem_append.mp he with he | he
    · exact notK3 e (fRib e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ he))))
    · rw [List.mem_singleton.mp he]; intro h; have := (sweepName_injective base h).2; omega
  · rcases List.mem_append.mp he with he | he
    · exact notK3 e (fRib e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ he))))
    · rw [List.mem_singleton.mp he]; exact notK3 _ (names _ (by simp [coreNames]))
  · change a ∈ macroWord (T.slideAfterJ m s f U uIn base k e₀) f.input at ha
    rw [same f.input (notK3 _ (fRib _ (by simp [leafRibbons])))] at ha
    exact shape.oldInput a ha
  · rw [same f.input (notK3 _ (fRib _ (by simp [leafRibbons])))]; exact based

/-- **The last leaf slid before the corner of `V` keeps the structure of a fringe leaf** (Lemma 14.9): in the drawing
after the plane slide its legs and old ribbons keep their words, its new leg reads the strand word of its first leg, and
the strip of the visit reads the copy of the word of the wire `V.y₂`. -/
theorem sweepState_before_slidShape (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut f.hostOut (fs ++ [f]) base e₀ k X) :
    let m' := T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base k 0) f.hostIn f.hostOut uIn V.bin
      V.bout (sweepName base k 1) (sweepName base k 2) V.others
    T.LeafShape (macroWord m') (slideLeaf f (sweepName base k 0) V.y₂ (sweepName base k 2) V.bout
      (sweepName base k 1)) ∧ PathChain T.letterPath 1 (macroWord m' f.input) ∧
      macroWord m' V.bout = [(T.L.host,false)] ∧ macroWord m' (sweepName base k 1) = [(T.L.host,false)] := by
  intro m'
  obtain ⟨nd,-,-⟩ := T.sweepState_before_data m s U V uIn uOut fs f base e₀ k X St
  have new := sweepName_not_mem m base k St.fresh
  have names := St.namesIn T
  obtain ⟨shape,based⟩ := St.leaves f (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨-,-,-,wy,oldW,basedW,-,boutW₀⟩ := St.wordsV
  have hm' : m' = (m.replaceRegion (T.slideBeforeOldPlane (!s) f V.ℓ V.n V.r V.y₁ V.y₂ f.hostOut uIn V.bin V.bout
        V.others)
      (T.slideNewNodesPlane (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base k 0) f.hostIn uIn V.bin V.bout
        (sweepName base k 1) (sweepName base k 2) V.others)
      (V.n :: V.r :: V.ℓ :: f.hostOut :: linkLegs f.leg f.links)
      (slideFresh m f V.n V.r V.ℓ (sweepName base k 0) V.y₂ (sweepName base k 1) f.hostOut
        (sweepName base k 2))).rename (Equiv.swap (sweepName base k 1) V.bout) := rfl
  have fRib : ∀ x ∈ leafRibbons f, x ∈ m.2.1.map Prod.fst := fun x hx =>
    names x (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨f,List.mem_append_right _ List.mem_cons_self,hx⟩)))
  have ndF : ((slideFresh m f V.n V.r V.ℓ (sweepName base k 0) V.y₂ (sweepName base k 1) f.hostOut
      (sweepName base k 2)).map Prod.fst).Nodup := by
    rw [slideFresh_names,linkLegs_append_single]
    exact nodup_of_count_le nd fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have keepOld : ∀ x ∈ f.input :: chainYs f.links ++ [V.y₂], macroWord m' x = macroWord m x := by
    intro x hx
    have xName : x ∈ m.2.1.map Prod.fst := by
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact fRib _ (by simp [leafRibbons])
        · exact fRib _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx)))
      · rw [List.mem_singleton.mp hx]; exact names _ (by simp [sideNames])
    have cnt : ∀ z, (x :: (V.n :: V.r :: V.ℓ :: f.hostOut :: linkLegs f.leg f.links) ++ [V.bout]).count z ≤
        (V.n :: V.r :: V.ℓ :: V.y₁ :: V.y₂ :: sweepName base k 0 :: uIn :: V.bin :: V.bout :: sweepName base k 1 ::
          sweepName base k 2 :: f.hostIn :: f.hostOut :: f.input ::
          (linkLegs f.leg f.links ++ chainYs f.links)).count z := by
      intro z
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · simp only [List.count_cons,List.count_append,List.count_nil]; omega
        · obtain ⟨ys,ys',e⟩ := List.append_of_mem hx
          rw [e]
          simp only [List.count_cons,List.count_append,List.count_nil]; omega
      · rw [List.mem_singleton.mp hx]
        simp only [List.count_cons,List.count_append,List.count_nil]; omega
    have ndx := nodup_of_count_le nd cnt
    rw [List.cons_append,List.nodup_cons] at ndx
    have xI : x ∉ V.n :: V.r :: V.ℓ :: f.hostOut :: linkLegs f.leg f.links :=
      fun h => ndx.1 (List.mem_append_left _ h)
    have xb : x ≠ V.bout := fun h => ndx.1 (List.mem_append_right _ (by simp [h]))
    exact (slide_keep m (T.slideBeforeOldPlane (!s) f V.ℓ V.n V.r V.y₁ V.y₂ f.hostOut uIn V.bin V.bout V.others)
      (T.slideNewNodesPlane (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base k 0) f.hostIn uIn V.bin V.bout
        (sweepName base k 1) (sweepName base k 2) V.others) f V.n V.r V.ℓ (sweepName base k 0) V.y₂ (sweepName base k 1)
      f.hostOut
      (sweepName base k 2) V.bout x xName xI (new 0) (new 1) (new 2) xb).2
  have legW : ∀ e ∈ linkLegs f.leg f.links, macroWord m' e = macroWord m e := by
    intro e he
    have eName := fRib e (by simp [leafRibbons,he])
    have eb : e ≠ V.bout := fun h => by
      have := nodup_of_count_le nd (l' := [e,V.bout]) fun z => by
        obtain ⟨ys,ys',eq⟩ := List.append_of_mem he
        rw [h] at eq ⊢
        simp only [eq,List.count_cons,List.count_append,List.count_nil]; omega
      simp [h] at this
    rw [hm']
    exact slide_freshWord m _ _ f _ _ _ _ _ _ _ _ _ ndF e (m.address e)
      (by simp only [slideFresh,List.mem_append,List.mem_map]; exact Or.inl (Or.inr ⟨e,he,rfl⟩))
      (fun h => new 1 (h ▸ eName)) eb (fun _ => by simp [he])
  have gW : macroWord m' (sweepName base k 2) = macroWord m f.leg := by
    rw [hm']
    exact slide_freshWord m _ _ f _ _ _ _ _ _ _ _ _ ndF _ (m.address f.leg) (by simp [slideFresh])
      (fun h => by have := (sweepName_injective base h).2; omega)
      (fun h => by simp [h] at nd) (fun h => absurd h (new 2))
  have ymW : macroWord m' (sweepName base k 0) = macroWord m V.y₂ := by
    rw [hm']
    exact slide_freshWord m _ _ f _ _ _ _ _ _ _ _ _ ndF _ (m.address V.y₂) (by simp [slideFresh])
      (fun h => by have := (sweepName_injective base h).2; omega)
      (fun h => by simp [h] at nd) (fun h => absurd h (new 0))
  have strand : macroWord m f.leg = [(T.L.strand f.shore,false)] := shape.chain.1 f.leg (head_mem_linkLegs _ _)
  have my : V.y₂ ∈ f.input :: chainYs f.links ++ [V.y₂] := List.mem_append_right _ List.mem_cons_self
  -- the two host ribbons of the slid leaf: the fresh one named `V.bout`, and the old ribbon `V.bout` renamed
  have boutW : macroWord m' V.bout = [(T.L.host,false)] := by
    rw [hm',macroWord_rename_swap,Equiv.swap_apply_right,
      macroWord_replaceRegion_fresh m _ _ _ _ ndF _ (m.address f.hostOut) (by simp [slideFresh])
        (fun h => absurd h (new 1)),← macroWord_eq_address]
    exact St.leafHosts f (List.mem_append_right _ List.mem_cons_self)
  have s1W : macroWord m' (sweepName base k 1) = [(T.L.host,false)] := by
    have hbI : V.bout ∉ V.n :: V.r :: V.ℓ :: f.hostOut :: linkLegs f.leg f.links := by
      have := nodup_of_count_le nd (l' := V.bout :: (V.n :: V.r :: V.ℓ :: f.hostOut :: linkLegs f.leg f.links))
        fun z => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
      exact (List.nodup_cons.mp this).1
    have hbF : V.bout ∉ (slideFresh m f V.n V.r V.ℓ (sweepName base k 0) V.y₂ (sweepName base k 1) f.hostOut
        (sweepName base k 2)).map Prod.fst := by
      rw [slideFresh_names,linkLegs_append_single]
      have := nodup_of_count_le nd (l' := V.bout :: V.n :: V.r :: V.ℓ :: sweepName base k 0 :: sweepName base k 1 ::
        (linkLegs f.leg f.links ++ [sweepName base k 2]))
        fun z => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
      exact (List.nodup_cons.mp this).1
    rw [hm',macroWord_rename_swap,Equiv.swap_apply_left,macroWord_replaceRegion _ _ _ _ _ V.bout hbI hbF]
    exact boutW₀
  refine ⟨⟨shape.member,fun l hl => ?_,⟨fun e he => ?_,fun l hl => ?_⟩,fun a ha => ?_⟩,?_,boutW,s1W⟩
  · change l ∈ f.links ++ [(sweepName base k 0,V.y₂,sweepName base k 2,true)] at hl
    rcases List.mem_append.mp hl with hl | hl
    · exact shape.flags l hl
    · rw [List.mem_singleton.mp hl]
  · show macroWord m' e = [(T.L.strand f.shore,false)]
    change e ∈ linkLegs f.leg (f.links ++ [(sweepName base k 0,V.y₂,sweepName base k 2,true)]) at he
    rw [linkLegs_append_single] at he
    rcases List.mem_append.mp he with he | he
    · rw [legW e he]; exact shape.chain.1 e he
    · rw [List.mem_singleton.mp he,gW]; exact strand
  · change l ∈ f.links ++ [(sweepName base k 0,V.y₂,sweepName base k 2,true)] at hl
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨e₁,e₂,e₃⟩ := shape.chain.2 l hl
      have m₁ : l.1 ∈ f.input :: chainYs f.links ++ [V.y₂] :=
        List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))
      have m₂ : l.2.1 ∈ f.input :: chainYs f.links ++ [V.y₂] :=
        List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))
      rw [keepOld _ m₁,keepOld _ m₂]
      exact ⟨e₁,e₂,e₃⟩
    · rw [List.mem_singleton.mp hl]
      refine ⟨?_,?_,?_⟩
      · show macroWord m' V.y₂ = macroWord m' (sweepName base k 0)
        rw [ymW,keepOld _ my]
      · show ∀ a ∈ macroWord m' (sweepName base k 0), a.1 ∈ T.oldLetters
        rw [ymW,wy]; exact oldW
      · show PathChain T.letterPath 1 (macroWord m' (sweepName base k 0))
        rw [ymW,wy]; exact basedW
  · have mi : f.input ∈ f.input :: chainYs f.links ++ [V.y₂] := List.mem_append_left _ List.mem_cons_self
    change a ∈ macroWord m' f.input at ha
    rw [keepOld _ mi] at ha
    exact shape.oldInput a ha
  · rw [keepOld f.input (List.mem_append_left _ List.mem_cons_self)]; exact based

/-- **The last leaf slid before the corner of `V` keeps the structure of a fringe leaf through the junction after its
visit** (Section 14): it ends on the fresh ribbon `sweepName base k 0`, which reads the word of the wire
`V.y₂`. -/
theorem sweepState_beforeJ_slidShape (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut f.hostOut (fs ++ [f]) base e₀ (k+1) X)
    (yoNew : sweepName base k 0 ∉ m.2.1.map Prod.fst) :
    T.LeafShape (macroWord (T.slideBeforeJ m s f V uIn f.hostOut base k e₀))
      (slideLeaf f (sweepName base (k+1) 0) (sweepName base k 0) (sweepName base (k+1) 2) V.bout
        (sweepName base (k+1) 1)) ∧
      PathChain T.letterPath 1 (macroWord (T.slideBeforeJ m s f V uIn f.hostOut base k e₀) f.input) ∧
      macroWord (T.slideBeforeJ m s f V uIn f.hostOut base k e₀) V.bout = [(T.L.host,false)] ∧
      macroWord (T.slideBeforeJ m s f V uIn f.hostOut base k e₀) (sweepName base (k+1) 1) = [(T.L.host,false)] := by
  obtain ⟨shape,based,boutW,s1W⟩ := T.sweepState_before_slidShape m s U V uIn uOut fs f base e₀ (k+1) X St
  have names := St.namesIn T
  have newJ := T.sweepState_beforeJ_new m s U V uIn uOut f.hostOut fs f base e₀ k X St yoNew
  have fRib : ∀ x ∈ leafRibbons f, x ∈ m.2.1.map Prod.fst := fun x hx =>
    names x (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨f,List.mem_append_right _ List.mem_cons_self,hx⟩)))
  have same : ∀ x, x ≠ sweepName base k 0 → macroWord (T.slideBeforeJ m s f V uIn f.hostOut base k e₀) x =
      macroWord (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) f.hostIn f.hostOut uIn
        V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others) x := fun x hx =>
    Macro.junctionAfter_word _ _ _ _ _ _ _ _ x hx
  have notK0 : ∀ x ∈ m.2.1.map Prod.fst, x ≠ sweepName base k 0 := fun x hx e => yoNew (e ▸ hx)
  have hyo : macroWord (T.slideBeforeJ m s f V uIn f.hostOut base k e₀) (sweepName base k 0) =
      macroWord (T.slideBeforePlane m (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) f.hostIn f.hostOut uIn
        V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others) V.y₂ :=
    Macro.junctionAfter_word_yo _ _ _ _ _ _ _ _ newJ
  have s0 : sweepName base (k+1) 1 ≠ sweepName base k 0 := fun h => by have := (sweepName_injective base h).1; omega
  refine ⟨⟨shape.member,fun l hl => ?_,ChainWords.last_y (sweepName base k 0) shape.chain (fun e he => same e ?_)
    (fun e he => same e ?_) hyo,fun a ha => ?_⟩,?_,(same _ (notK0 _ (names _ (by simp [sideNames])))).trans boutW,
    (same _ s0).trans s1W⟩
  · change l ∈ f.links ++ [(sweepName base (k+1) 0,sweepName base k 0,sweepName base (k+1) 2,true)] at hl
    rcases List.mem_append.mp hl with hl | hl
    · exact shape.flags l (List.mem_append_left _ hl)
    · rw [List.mem_singleton.mp hl]
  · rcases List.mem_append.mp he with he | he
    · exact notK0 e (fRib e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ he))))
    · rw [List.mem_singleton.mp he]; intro h; have := (sweepName_injective base h).1; omega
  · rcases List.mem_append.mp he with he | he
    · exact notK0 e (fRib e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ he))))
    · rw [List.mem_singleton.mp he]; intro h; have := (sweepName_injective base h).1; omega
  · change a ∈ macroWord (T.slideBeforeJ m s f V uIn f.hostOut base k e₀) f.input at ha
    rw [same f.input (notK0 _ (fRib _ (by simp [leafRibbons])))] at ha
    exact shape.oldInput a ha
  · rw [same f.input (notK0 _ (fRib _ (by simp [leafRibbons])))]; exact based

end ReplayTable

end SymPlGH.Record.Direct
