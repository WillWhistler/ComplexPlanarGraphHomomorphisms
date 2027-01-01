module

public import SymPlGH.Even.Direct.BundlePass
public import SymPlGH.Even.Direct.MoveStrip
public import SymPlGH.Even.Direct.RenamedPath

/-!
# A corner passes a host path: one step of a writer

See Section 14. On the whole drawing, the corner of the shore `s` with the host path after it is
replaced by the bundling junction, one strip on the concatenated word of the crossings, the
unbundling junction, the renamed path and the corner after it (`bundlePass_region`). The leaf parts
`σ e` of the crossed ribbons take the word addresses of the ribbons `e`, the new leg `g` that of the
old leg `ℓ`, the two bundles the address `w` of the concatenated word, and the internal ribbons of
the old region keep their addresses.

* `bundlePassFresh`, `bundlePassNodes`: the new ribbons and nodes.
* `macroWord_replaceRegion_fresh`: the word of a new ribbon.
* `ReplayTable.macroDenote_bundlePass`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable
open scoped BigOperators

/-- The word address of a ribbon of a drawing. -/
def Macro.address (m : Macro) (e : ℕ) : ℕ := (m.2.1.lookup e).getD 0

/-- The word of a ribbon is the word at its address. -/
theorem macroWord_eq_address (m : Macro) (e : ℕ) : macroWord m e = m.1.word (m.address e) := rfl

/-- The word of a new ribbon of a rewritten drawing: the word at its address. -/
theorem macroWord_replaceRegion_fresh (m : Macro) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ))
    (nd : (fresh.map Prod.fst).Nodup) (e a : ℕ) (mem : (e,a) ∈ fresh) (notKept : e ∈ m.2.1.map Prod.fst → e ∈ I) :
    macroWord (m.replaceRegion R R' I fresh) e = m.1.word a := by
  unfold macroWord Macro.replaceRegion
  simp only
  have none : (m.2.1.filter fun r => decide (r.1 ∉ I)).lookup e = none := by
    refine lookup_eq_none_of_not_mem _ e fun h => ?_
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    have keep := (List.mem_filter.mp hr).2
    have inI := notKept (List.mem_map_of_mem (List.mem_filter.mp hr).1)
    simp only [decide_not,Bool.not_eq_eq_eq_not,Bool.not_true,decide_eq_false_iff_not] at keep
    exact keep inI
  rw [lookup_append_of_none _ _ e none,lookup_of_mem_nodup _ nd e a mem]
  rfl

/-- The new ribbons of a corner pass: the leaf parts of the crossed ribbons `es`, the new leg `g`, the
two bundles, and the internal ribbons `I` of the old region again, each with its word address. -/
def bundlePassFresh (m : Macro) (σ : ℕ → ℕ) (es : List ℕ) (ℓ g B B' w : ℕ) (I : List ℕ) : List (ℕ × ℕ) :=
  es.map (fun e => (σ e,m.address e)) ++ ([(g,m.address ℓ),(B,w),(B',w)] ++ I.map fun e => (e,m.address e))

/-- The fresh ribbons of a bundled pass are named by the renamed `es`, followed by `g`, `B`, `B'`
    and the names `I`. -/
theorem bundlePassFresh_names (m : Macro) (σ : ℕ → ℕ) (es : List ℕ) (ℓ g B B' w : ℕ) (I : List ℕ) :
    (bundlePassFresh m σ es ℓ g B B' w I).map Prod.fst = es.map σ ++ (g :: B :: B' :: I) := by
  simp [bundlePassFresh,Function.comp_def]

/-- The new nodes of a corner pass. -/
def bundlePassNodes {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (s : Bool) (σ : ℕ → ℕ)
    (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ w : ℕ) : List MacroVertex :=
  [bundleNode e₀ w B' (pathCrossings fs),stripNode (T.strip s) ℓ B B' g,unbundleNode e₀ w B σ (pathCrossings fs)] ++
    ((shiftPath a h₀ (fs.map (renameLeaf σ))).flatMap (FringeLeaf.nodes T) ++ [cornerNode (T.L.corner s) g h₀ b])

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The structure of a fringe leaf, without the validity of an assignment (`LeafGood`). -/
structure LeafShape (word : ℕ → Word) (f : FringeLeaf) : Prop where
  member : f.decoder ∈ T.decoders f.shore
  flags : ∀ l ∈ f.links, l.2.2.2 = true
  chain : ChainWords word T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links
  oldInput : ∀ a ∈ word f.input, a.1 ∈ T.oldLetters

/-- A leaf of the right shape is good. -/
theorem LeafShape.good {word : ℕ → Word} {f : FringeLeaf} (h : T.LeafShape word f) (c : ℕ → List ℕ)
    (valid : ∀ e ∈ leafOld f, Valid T.alphabet.dim (word e) (c e)) : T.LeafGood word c f :=
  ⟨h.member,h.flags,h.chain,fun l hl => by
    have m₁ : l.1 ∈ leafOld f := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
    have m₂ : l.2.1 ∈ leafOld f := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
    refine ⟨valid _ m₁,?_⟩
    rw [← (h.chain.2 l hl).1]
    exact valid _ m₂,h.oldInput⟩

/-- A leaf keeps its structure when its leg ribbons keep their words and its old ribbons are renamed
to ribbons of the same words; its host ribbons may change. -/
theorem LeafShape.rename {word word' : ℕ → Word} {f : FringeLeaf} (h : T.LeafShape word f) (σ : ℕ → ℕ) (x y : ℕ)
    (legs : ∀ e ∈ linkLegs f.leg f.links, word' e = word e) (olds : ∀ e ∈ leafOld f, word' (σ e) = word e) :
    T.LeafShape word' { renameLeaf σ f with hostIn := x, hostOut := y } := by
  have oldIn : f.input ∈ leafOld f := List.mem_cons_self
  have oldY : ∀ l ∈ f.links, l.1 ∈ leafOld f ∧ l.2.1 ∈ leafOld f := fun l hl =>
    ⟨List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩),
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)⟩
  refine ⟨h.member,fun l hl => ?_,⟨fun e he => ?_,fun l hl => ?_⟩,fun a ha => ?_⟩
  · simp only [renameLeaf,List.mem_map] at hl
    obtain ⟨l₀,hl₀,rfl⟩ := hl
    exact h.flags l₀ hl₀
  · simp only [renameLeaf,linkLegs_rename] at he
    rw [legs e he]
    exact h.chain.1 e he
  · simp only [renameLeaf,List.mem_map] at hl
    obtain ⟨l₀,hl₀,rfl⟩ := hl
    simp only
    rw [olds _ (oldY l₀ hl₀).1,olds _ (oldY l₀ hl₀).2]
    exact h.chain.2 l₀ hl₀
  · simp only [renameLeaf] at ha
    rw [olds _ oldIn] at ha
    exact h.oldInput a ha

end ReplayTable

/-- The crossing word depends only on the words of the ribbons it crosses. -/
theorem crossWord_congr (word word' : ℕ → Word) :
    ∀ ξ : List (ℕ × Bool), (∀ e ∈ ξ.map Prod.fst, word' e = word e) → crossWord word' ξ = crossWord word ξ
  | [], _ => rfl
  | (e,b) :: ξ, same => by
      have ih := crossWord_congr word word' ξ fun e' he' => same e' (by simp [he'])
      have he := same e (by simp)
      simp only [crossWord,List.flatMap_cons] at ih ⊢
      rw [ih]
      simp [portWord,he]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The leaf shape depends only on the words of its ribbons. -/
theorem LeafShape.congr {word word' : ℕ → Word} {f : FringeLeaf} (h : T.LeafShape word f)
    (same : ∀ x ∈ leafRibbons f, word' x = word x) : T.LeafShape word' f := by
  have legs : ∀ e ∈ linkLegs f.leg f.links, word' e = word e := fun e he =>
    same e (by simp [leafRibbons,he])
  have olds : ∀ e ∈ leafOld f, word' e = word e := fun e he => same e (leafOld_mem_ribbons f e he)
  refine ⟨h.member,h.flags,⟨fun e he => by rw [legs e he]; exact h.chain.1 e he,fun l hl => ?_⟩,fun a ha => ?_⟩
  · have m₁ : l.1 ∈ leafOld f := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
    have m₂ : l.2.1 ∈ leafOld f := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
    rw [olds _ m₁,olds _ m₂]
    exact h.chain.2 l hl
  · rw [olds _ List.mem_cons_self] at ha
    exact h.oldInput a ha

/-- **A corner passes a host path, on the drawing** (Section 14): in a
well-formed drawing with the corner `C (ℓ; a → h₀)` of the shore `s` before a host path `fs` from `h₀`
to `b`, whose internal ribbons have both ports in the region, the drawing equals the drawing with the
bundling junction, one strip of the strand of `s` on the concatenated word of the crossings (at the
address `w`) from `ℓ` to the new leg `g`, the unbundling junction, the path renamed by `σ` and shifted
to run from `a` to `h₀`, and the corner `C (g; h₀ → b)`. -/
theorem macroDenote_bundlePass (m : Macro) (wf : m.WellFormed) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf)
    (ℓ a b h₀ g B B' e₀ w : ℕ)
    (sub : (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)).Subperm m.2.2)
    (internal : ∀ x ∈ h₀ :: pathInternal fs,
      (portList (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))).count x = 2)
    (fsne : fs ≠ []) (pathOld : HostPath h₀ fs b) (ndOld : (h₀ :: fs.flatMap leafRibbons).Nodup)
    (shapes : ∀ f ∈ fs, T.LeafShape (macroWord m) f)
    (hostsOld : ∀ f ∈ fs, macroWord m f.hostOut = [(T.L.host,false)])
    (wh₀ : macroWord m h₀ = [(T.L.host,false)]) (wa : macroWord m a = [(T.L.host,false)])
    (ℓOld : ℓ ∉ h₀ :: fs.flatMap leafRibbons) (aOld : a ∉ h₀ :: fs.flatMap leafRibbons)
    (freshNew : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'], x ∉ m.2.1.map Prod.fst)
    (ndFresh : ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (h₀ :: pathInternal fs))).Nodup)
    (wℓ : macroWord m ℓ = [(T.L.strand s,false)])
    (hw : m.1.word w = crossWord (macroWord m) (pathCrossings fs)) (empty : m.1.word e₀ = [])
    (mates : ∀ e ∈ fs.flatMap leafOld, T.MatesOn (macroWord m e)) :
    macroDenote T.alphabet m = macroDenote T.alphabet (m.replaceRegion
      (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T))
      (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ w) (h₀ :: pathInternal fs)
      (bundlePassFresh m σ (fs.flatMap leafOld) ℓ g B B' w (h₀ :: pathInternal fs))) := by
  set R := cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T) with hR
  set I := h₀ :: pathInternal fs with hI
  set es := fs.flatMap leafOld with hes
  set fresh := bundlePassFresh m σ es ℓ g B B' w I with hfresh
  set fs' := shiftPath a h₀ (fs.map (renameLeaf σ)) with hfs'
  set m' := m.replaceRegion R (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ w) I fresh with hm'
  set N := m.2.1.map Prod.fst with hN
  set ξ := pathCrossings fs with hξ
  have permξ : (ξ.map Prod.fst).Perm es := pathCrossings_perm fs
  have names : fresh.map Prod.fst = es.map σ ++ (g :: B :: B' :: I) := bundlePassFresh_names m σ es ℓ g B B' w I
  have ndF : (fresh.map Prod.fst).Nodup := names ▸ ndFresh
  have inM : ∀ v ∈ m.2.2, ∀ p ∈ v.2, p.1 ∈ N := fun v hv p hp => wf.ports v hv p hp
  have regionPorts : ∀ x ∈ portList R, x ∈ N := by
    intro x hx
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact inM v (sub.subset hv) p hp'
  have cornerIn : ∀ x ∈ [ℓ,a,h₀], x ∈ N := fun x hx => regionPorts x (by
    simp only [hR,portList,List.flatMap_cons,List.mem_append]
    left; simpa [cornerNode] using hx)
  have ribIn : ∀ x ∈ fs.flatMap leafRibbons, x ∈ N := fun x hx => by
    obtain ⟨f,hf,hx'⟩ := List.mem_flatMap.mp hx
    refine regionPorts x ?_
    simp only [hR,portList,List.flatMap_cons,List.mem_append]
    right
    have := leafRibbons_ports T f x hx'
    simp only [portList,List.mem_flatMap] at this ⊢
    obtain ⟨v,hv,hp⟩ := this
    exact ⟨v,⟨f,hf,hv⟩,hp⟩
  have finish : pathFinish h₀ fs = b := pathFinish_of_hostPath fs h₀ b pathOld
  have permOld := leafRibbons_perm fs h₀ fsne
  rw [finish] at permOld
  have ndRib : (h₀ :: (b :: (pathInternal fs ++ es))).Nodup :=
    List.nodup_cons.mpr ⟨fun h => (List.nodup_cons.mp ndOld).1 (permOld.symm.subset h),
      permOld.nodup_iff.mp (List.nodup_cons.mp ndOld).2⟩
  have inRib : ∀ x ∈ b :: (pathInternal fs ++ es), x ∈ fs.flatMap leafRibbons := fun x hx => permOld.symm.subset hx
  have esIn : ∀ e ∈ es, e ∈ N := fun e he => ribIn e (inRib e (by simp [he]))
  have IIn : ∀ x ∈ I, x ∈ N := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact cornerIn _ (by simp)
    · exact ribIn x (inRib x (by simp [hx]))
  have bIn : b ∈ N := ribIn b (inRib b (by simp))
  have ℓIn : ℓ ∈ N := cornerIn ℓ (by simp)
  have aIn : a ∈ N := cornerIn a (by simp)
  have σNew : ∀ e ∈ es, σ e ∉ N := fun e he => freshNew _ (List.mem_append_left _ (List.mem_map_of_mem he))
  have gNew : g ∉ N := freshNew g (by simp)
  have BNew : B ∉ N := freshNew B (by simp)
  have B'New : B' ∉ N := freshNew B' (by simp)
  obtain ⟨ndσ,ndRest,disσ⟩ := List.nodup_append.mp ndFresh
  have σinj : ∀ e ∈ es, ∀ e' ∈ es, σ e = σ e' → e = e' := fun e he e' he' h =>
    List.inj_on_of_nodup_map ndσ he he' h
  have σNotRest : ∀ e ∈ es, σ e ∉ g :: B :: B' :: I := fun e he h => disσ _ (List.mem_map_of_mem he) _ h rfl
  simp only [List.nodup_cons,List.mem_cons,not_or] at ndRest
  obtain ⟨⟨gB,gB',gI⟩,⟨BB',BI⟩,B'I,ndI⟩ := ndRest
  -- the words of the rewritten drawing
  have W1 : ∀ x ∈ N, macroWord m' x = macroWord m x := by
    intro x hx
    by_cases xI : x ∈ I
    · exact macroWord_replaceRegion_fresh m R _ I fresh ndF x (m.address x)
        (by simp [hfresh,bundlePassFresh,xI]) fun _ => xI
    · refine macroWord_replaceRegion m R _ I fresh x xI ?_
      rw [names]
      intro h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
        exact σNew e he hx
      · simp only [List.mem_cons] at h
        rcases h with rfl | rfl | rfl | h
        · exact gNew hx
        · exact BNew hx
        · exact B'New hx
        · exact xI h
  have Wσ : ∀ e ∈ es, macroWord m' (σ e) = macroWord m e := fun e he =>
    macroWord_replaceRegion_fresh m R _ I fresh ndF (σ e) (m.address e)
      (by simp only [hfresh,bundlePassFresh,List.mem_append,List.mem_map]; exact Or.inl ⟨e,he,rfl⟩)
      fun h => absurd h (σNew e he)
  have Wg : macroWord m' g = macroWord m ℓ :=
    macroWord_replaceRegion_fresh m R _ I fresh ndF g (m.address ℓ) (by simp [hfresh,bundlePassFresh])
      fun h => absurd h gNew
  have WB : macroWord m' B = m.1.word w :=
    macroWord_replaceRegion_fresh m R _ I fresh ndF B w (by simp [hfresh,bundlePassFresh])
      fun h => absurd h BNew
  have WB' : macroWord m' B' = m.1.word w :=
    macroWord_replaceRegion_fresh m R _ I fresh ndF B' w (by simp [hfresh,bundlePassFresh])
      fun h => absurd h B'New
  set W := macroWord m' with hW
  have crossW : crossWord W ξ = crossWord (macroWord m) ξ :=
    crossWord_congr _ _ ξ fun e he => W1 e (esIn e (permξ.subset he))
  -- the renamed path
  have pathNew : HostPath a fs' h₀ :=
    hostPath_shift h₀ (fs.map (renameLeaf σ)) h₀ b a (by simpa using fsne) (hostPath_rename σ fs h₀ b pathOld)
  have fs'ne : fs' ≠ [] := shiftPath_ne_nil h₀ a _ (by simpa using fsne)
  have internal' : pathInternal fs' = pathInternal fs := by
    rw [hfs',pathInternal_shift,pathInternal_rename]
  have old' : fs'.flatMap leafOld = es.map σ := by
    rw [hfs',leafOld_shift,leafOld_rename]
  have perm' := leafRibbons_perm fs' a fs'ne
  rw [pathFinish_shift h₀ _ a (by simpa using fsne),internal',old'] at perm'
  have ribNew : ∀ x ∈ fs'.flatMap leafRibbons, x ∈ I ∨ x ∈ es.map σ := fun x hx => by
    have := perm'.subset hx
    simp only [List.mem_cons,List.mem_append] at this
    rcases this with h | h | h
    · left; rw [h]; exact List.mem_cons_self
    · left; exact List.mem_cons_of_mem _ h
    · right; exact h
  have newApart : ∀ x ∈ [a,b,ℓ,g,B,B'], x ≠ h₀ → x ∉ fs'.flatMap leafRibbons := by
    intro x hx xh hmem
    rcases ribNew x hmem with hxI | hxσ
    · have hxI' : x = h₀ ∨ x ∈ pathInternal fs := by rw [hI] at hxI; exact List.mem_cons.mp hxI
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hxI' with h' | h'
        · exact xh h'
        · exact aOld (List.mem_cons_of_mem _ (inRib _ (List.mem_cons_of_mem _ (List.mem_append_left _ h'))))
      · rcases hxI' with h' | h'
        · exact xh h'
        · exact (List.nodup_cons.mp (List.nodup_cons.mp ndRib).2).1 (List.mem_append_left _ h')
      · rcases hxI' with h' | h'
        · exact xh h'
        · exact ℓOld (List.mem_cons_of_mem _ (inRib _ (List.mem_cons_of_mem _ (List.mem_append_left _ h'))))
      · exact gI hxI
      · exact BI hxI
      · exact B'I hxI
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hxσ
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with h' | h' | h' | h' | h' | h'
      · exact σNew e he (h' ▸ aIn)
      · exact σNew e he (h' ▸ bIn)
      · exact σNew e he (h' ▸ ℓIn)
      · exact σNotRest e he (by simp [h'])
      · exact σNotRest e he (by simp [h'])
      · exact σNotRest e he (by simp [h'])
  -- the step
  have sub' := sub
  have count2 : ∀ x ∈ I, ∀ v ∈ eraseAll m.2.2 R, x ∉ v.2.map Prod.fst := fun x hx =>
    eraseAll_away m wf R sub x (internal x hx)
  rw [← one_mul (macroDenote T.alphabet m')]
  refine macroDenote_replaceRegion T.alphabet m R _ I fresh 1 sub wf.names IIn ndI (by
      rw [names]; intro x hx xN
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
        exact absurd xN (σNew e he)
      · simp only [List.mem_cons] at h
        rcases h with rfl | rfl | rfl | h
        · exact absurd xN gNew
        · exact absurd xN BNew
        · exact absurd xN B'New
        · exact h) ndF
    (fun v hv p hp => ⟨inM v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) p hp,
      fun h => count2 p.1 h v hv (List.mem_map_of_mem hp)⟩)
    (fun v hv recipe hr => wf.recipes v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) recipe hr)
    ?_
  intro c valid
  rw [one_mul,names]
  have validN : ∀ x ∈ N, x ∉ I → Valid T.alphabet.dim (macroWord m x) (c x) := fun x hx h =>
    valid x (List.mem_filter.mpr ⟨hx,by simpa using h⟩)
  have left : regionValue T.alphabet m.1 (macroWord m) I R c = regionValue T.alphabet m.1 W I R c := by
    refine (regionValue_congr_word T.alphabet m.1 _ _ I R (fun x hx => ?_) c).symm
    rcases hx with hx | hx
    · exact W1 x (IIn x hx)
    · exact W1 x (regionPorts x hx)
  rw [left]
  have hIn : h₀ ∈ N := cornerIn h₀ (by simp)
  have ℓI : ℓ ∉ I := fun h => ℓOld (by
    rcases List.mem_cons.mp h with h | h
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (inRib _ (by simp [h])))
  have aI : a ∉ I := fun h => aOld (by
    rcases List.mem_cons.mp h with h | h
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (inRib _ (by simp [h])))
  have bI : b ∉ I := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact (List.nodup_cons.mp ndRib).1 (by simp [h])
    · exact (List.nodup_cons.mp (List.nodup_cons.mp ndRib).2).1 (by simp [h])
  obtain ⟨i,ci,hi⟩ := valid_single T.alphabet.dim (wℓ ▸ validN ℓ ℓIn ℓI)
  obtain ⟨a₀,ca,ha₀⟩ := valid_single T.alphabet.dim (wa ▸ validN a aIn aI)
  have wb : macroWord m b = [(T.L.host,false)] := by
    have := pathFinish_of_hostPath fs h₀ b pathOld
    obtain ⟨f,hf,fl⟩ : ∃ f ∈ fs, f.hostOut = b := by
      obtain ⟨f,hf⟩ := List.getLast?_isSome.mpr fsne |> Option.isSome_iff_exists.mp
      refine ⟨f,List.mem_of_getLast? hf,?_⟩
      simp [pathFinish,hf] at this
      exact this
    rw [← fl]; exact hostsOld f hf
  obtain ⟨b₀,cb,hb₀⟩ := valid_single T.alphabet.dim (wb ▸ validN b bIn bI)
  rw [T.dim_strand] at hi
  rw [T.dim_host] at ha₀ hb₀
  have esI : ∀ e ∈ es, e ∉ I := fun e he h => by
    rcases List.mem_cons.mp h with h | h
    · exact (List.nodup_cons.mp ndRib).1 (by simp [← h,he])
    · exact List.disjoint_of_nodup_append (List.nodup_cons.mp (List.nodup_cons.mp ndRib).2).2 h he
  have validOld : ∀ e ∈ es, Valid T.alphabet.dim (W e) (c e) := fun e he => by
    rw [W1 e (esIn e he)]; exact validN e (esIn e he) (esI e he)
  have shapesW : ∀ f ∈ fs, T.LeafShape W f := fun f hf => (shapes f hf).congr T fun x hx =>
    W1 x (ribIn x (List.mem_flatMap.mpr ⟨f,hf,hx⟩))
  have I' : (es.map σ ++ (g :: B :: B' :: I)) = (es.map σ ++ (g :: ([B,B'] ++ (h₀ :: pathInternal fs')))) := by
    rw [internal']; rfl
  rw [I']
  exact T.bundlePass_region s m.1 W σ fs fs' ℓ a b h₀ g B B' e₀ w c i a₀ b₀ hi ha₀ hb₀ ci ca cb fs'ne pathOld ndOld
    (fun f hf => (shapesW f hf).good T c fun e he => validOld e (List.mem_flatMap.mpr ⟨f,hf,he⟩))
    (fun f hf => by rw [W1 _ (ribIn _ (List.mem_flatMap.mpr ⟨f,hf,List.mem_cons_self⟩))]; exact hostsOld f hf)
    (by rw [W1 h₀ hIn]; exact wh₀) ℓOld aOld
    (fun h => (List.nodup_cons.mp ndRib).1 (by simp [h]))
    (by have := (List.nodup_cons.mp (List.nodup_cons.mp ndRib).2).2
        exact (List.nodup_append.mp this).2.1)
    validOld pathNew
    (by
      refine (perm'.cons a).nodup_iff.mpr (List.nodup_cons.mpr ⟨?_,?_⟩)
      · intro h
        simp only [List.mem_cons,List.mem_append] at h
        rcases h with h | h | h
        · exact aOld (h ▸ List.mem_cons_self)
        · exact aI (List.mem_cons_of_mem _ h)
        · obtain ⟨e,he,eq⟩ := List.mem_map.mp h
          exact σNew e he (eq ▸ aIn)
      · refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨(List.nodup_cons.mp ndI).2,ndσ,?_⟩⟩
        · intro h
          rcases List.mem_append.mp h with h | h
          · exact (List.nodup_cons.mp ndI).1 h
          · obtain ⟨e,he,eq⟩ := List.mem_map.mp h
            exact σNew e he (eq ▸ hIn)
        · intro x hx y hy e
          subst e
          obtain ⟨e,he,eq⟩ := List.mem_map.mp hy
          have xI : x ∈ I := by rw [hI]; exact List.mem_cons_of_mem _ hx
          exact σNotRest e he (by rw [eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ xI))))
    (fun c₁ v₁ f' hf' => by
      obtain ⟨f₁,hf₁,x,y,rfl,_⟩ := mem_shiftPath h₀ _ a f' hf'
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hf₁
      have sh := (shapes f hf).rename T σ x y (fun e he => W1 e (ribIn e (List.mem_flatMap.mpr ⟨f,hf,by simp [leafRibbons,he]⟩)))
        (fun e he => Wσ e (List.mem_flatMap.mpr ⟨f,hf,he⟩))
      refine sh.good T c₁ fun e he => ?_
      have he' : e ∈ (leafOld f).map σ := by rw [← leafOld_renameLeaf]; exact he
      exact v₁ e (by
        obtain ⟨e₀,he₀,rfl⟩ := List.mem_map.mp he'
        exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨f,hf,he₀⟩)))
    (fun f' hf' => by
      obtain ⟨f₁,hf₁,x,y,rfl,hy⟩ := mem_shiftPath h₀ _ a f' hf'
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hf₁
      rcases hy with rfl | rfl
      · rw [W1 _ hIn]; exact wh₀
      · simp only [renameLeaf]
        rw [W1 _ (ribIn _ (List.mem_flatMap.mpr ⟨f,hf,List.mem_cons_self⟩))]
        exact hostsOld f hf)
    (by rw [internal']; exact (List.nodup_cons.mp ndI).1)
    (fun f' hf' e he h => by
      have : e ∈ es.map σ := old' ▸ List.mem_flatMap.mpr ⟨f',hf',he⟩
      obtain ⟨e₀,he₀,rfl⟩ := List.mem_map.mp this
      exact σNew e₀ he₀ (h ▸ hIn))
    (fun c₁ => T.renamedPath_mats W σ fs a h₀ (fun e he => by rw [Wσ e he,W1 e (esIn e he)]) c₁)
    (fun h => by
      rcases List.mem_cons.mp h with h | h
      · exact gNew (h ▸ aIn)
      · exact newApart g (by simp) (fun e => gNew (e ▸ hIn)) h)
    (fun h => by
      rcases List.mem_cons.mp h with h | h
      · exact aOld (by rw [← h]; exact List.mem_cons_of_mem _ (inRib b (by simp)))
      · exact newApart b (by simp) (fun e => (List.nodup_cons.mp ndRib).1 (by rw [e]; exact List.mem_cons_self)) h)
    (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
        exact ⟨⟨fun h => gNew (h ▸ ℓIn),fun h => BNew (h ▸ ℓIn),fun h => B'New (h ▸ ℓIn)⟩,⟨gB,gB'⟩,by simpa using BB'⟩)
    (fun e he => by
      have eN := esIn e he
      have eℓ : e ≠ ℓ := fun h => ℓOld (List.mem_cons_of_mem _ (h ▸ inRib e (List.mem_cons_of_mem _ (List.mem_append_right _ he))))
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      refine ⟨⟨eℓ,fun h => gNew (h ▸ eN),fun h => BNew (h ▸ eN),fun h => B'New (h ▸ eN)⟩,
        ⟨fun h => σNew e he (h ▸ ℓIn),fun h => σNotRest e he (by simp [h]),fun h => σNotRest e he (by simp [h]),
          fun h => σNotRest e he (by simp [h])⟩⟩)
    σinj (fun e he e' he' h => σNew e he (h ▸ esIn e' he'))
    (by rw [W1 ℓ ℓIn]; exact wℓ) (by rw [Wg]; exact wℓ) (fun e he => by rw [Wσ e he,W1 e (esIn e he)])
    (by rw [hw,crossW]) empty (by rw [WB,hw,crossW]) (by rw [WB',hw,crossW])
    (fun e he => by rw [W1 e (esIn e he)]; exact mates e he)
    (fun x hx => by
      have xI : x ∈ I := by rw [internal'] at hx; exact hx
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      refine ⟨⟨fun h => ℓI (h ▸ xI),fun h => gI (h ▸ xI),fun h => BI (h ▸ xI),fun h => B'I (h ▸ xI)⟩,
        fun h => esI x h xI,fun h => ?_⟩
      obtain ⟨e,he,eq⟩ := List.mem_map.mp h
      exact σNotRest e he (by rw [eq]; simp [xI]))
    (fun x hx => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨fun h => by
          rcases List.mem_cons.mp h with h | h
          · exact BNew (h ▸ aIn)
          · exact newApart x (by simp) (fun e => BNew (e ▸ hIn)) h,
          fun h => BNew (h ▸ bIn),fun h => BNew (h ▸ hIn)⟩
      · exact ⟨fun h => by
          rcases List.mem_cons.mp h with h | h
          · exact B'New (h ▸ aIn)
          · exact newApart x (by simp) (fun e => B'New (e ▸ hIn)) h,
          fun h => B'New (h ▸ bIn),fun h => B'New (h ▸ hIn)⟩)
    (fun x hx => by
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
      refine ⟨fun h => σNotRest e he (by simp [h]),fun h => ?_,fun h => σNew e he (h ▸ ℓIn),
        fun h => σNew e he (h ▸ aIn),fun h => σNew e he (h ▸ bIn)⟩
      rw [internal'] at h
      have xI : σ e ∈ I := by
        rcases List.mem_cons.mp h with h | h
        · rw [h,hI]; exact List.mem_cons_self
        · rw [hI]; exact List.mem_cons_of_mem _ h
      exact σNotRest e he (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ xI))))
    (fun h => gNew (h ▸ bIn))

end ReplayTable

end SymPlGH.Record.Direct
