module

public import SymPlGH.Even.Direct.Replay.ReplayGood
public import SymPlGH.Even.Direct.Tag1Names
public import SymPlGH.Even.Direct.RetireKeeps

/-!
# The numbers of a drawing through the steps of a sweep

Lemma 14.23 (the count) and Lemma 14.34. A replay state has its numbers below `B`
(`MacroState.NumbersBelow`) when the codes of its words, the names and addresses of its ribbons, the labels, recipes and
port names of its nodes and the numbers of its record are. The writers keep this bound when what they write is below
it: a replacement of a region (`MacroState.NumbersBelow.replaceRegion`), a renaming that keeps the names below the bound
(`…rename`), new words (`…extendWords`), the concatenated word of a host path (`…withCross`) and new events
(`…record`). So do the steps of a sweep: the grouping junction after a strip (`…junctionAfter`), the plane slides of a
leaf (`…slideAfterPlane`, `…slideBeforePlane`) and the pass of a corner over a host path (`…passStep`, `…passOpt`),
when the labels, the names they write and the addresses of the drawing are below the bound; the pass needs the renaming
below the bound only on the passed old ribbons (`…passStep_on`, `…passOpt_on`). The events of a slide and
of a pass have their names, kinds, starts and lengths below the bound when the names and the lengths of the words they
read are (`slideEvents_numbersBelow`, `passEvents_numbersBelow`). The ports of the nodes the steps write are counted
alongside (`portSum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The numbers of a node: its label or the numbers of its recipe, and the names of its ports. -/
def MacroVertex.NumbersBelow (B : ℕ) (v : MacroVertex) : Prop :=
  (∀ l, v.1 = .inl l → l ≤ B) ∧ (∀ e, v.1 = .inr e → e.NumbersBelow B) ∧ ∀ p ∈ v.2, p.1 ≤ B

/-- The number of ports of a list of nodes. -/
def portSum (l : List MacroVertex) : ℕ := nodeSum (fun v => v.2.length) l

/-- The port sum is additive on concatenations. -/
@[simp] theorem portSum_append (l l' : List MacroVertex) : portSum (l ++ l') = portSum l + portSum l' :=
  nodeSum_append _ l l'

/-- The port sum of a list headed by `v` adds its number of ports. -/
@[simp] theorem portSum_cons (v : MacroVertex) (l : List MacroVertex) : portSum (v :: l) = v.2.length + portSum l :=
  nodeSum_cons _ v l

/-! ## The numbers of the nodes -/

/-- A coupon node with label and ports at most `B` has numbers below `B`. -/
theorem MacroVertex.numbersBelow_inl {B l : ℕ} {ports : List (ℕ × Bool)} (hl : l ≤ B) (hp : ∀ p ∈ ports, p.1 ≤ B) :
    MacroVertex.NumbersBelow B (.inl l, ports) := by
  refine ⟨fun l' h => ?_, fun e h => ?_, hp⟩
  · simp only [Sum.inl.injEq] at h
    omega
  · simp at h

/-- Renaming by a map preserving the bound keeps a node bounded. -/
theorem MacroVertex.NumbersBelow.rename {B : ℕ} {v : MacroVertex} (h : v.NumbersBelow B) {σ : ℕ → ℕ}
    (hσ : ∀ e ≤ B, σ e ≤ B) : (renameNode σ v).NumbersBelow B := by
  refine ⟨h.1, h.2.1, fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact hσ _ (h.2.2 q hq)

/-- A strip node with label and ports at most `B` has numbers below `B`. -/
theorem stripNode_numbersBelow {B label legIn yIn yOut legOut : ℕ} (hl : label ≤ B) (h₁ : legIn ≤ B) (h₂ : yIn ≤ B)
    (h₃ : yOut ≤ B) (h₄ : legOut ≤ B) : (stripNode label legIn yIn yOut legOut).NumbersBelow B :=
  MacroVertex.numbersBelow_inl hl fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption

/-- A corner node with label and ports at most `B` has numbers below `B`. -/
theorem cornerNode_numbersBelow {B label leg hostIn hostOut : ℕ} (hl : label ≤ B) (h₁ : leg ≤ B) (h₂ : hostIn ≤ B)
    (h₃ : hostOut ≤ B) : (cornerNode label leg hostIn hostOut).NumbersBelow B :=
  MacroVertex.numbersBelow_inl hl fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> assumption

/-- A decoder node with label and ports at most `B` has numbers below `B`. -/
theorem decoderNode_numbersBelow {B label input leg : ℕ} (hl : label ≤ B) (h₁ : input ≤ B) (h₂ : leg ≤ B) :
    (decoderNode label input leg).NumbersBelow B :=
  MacroVertex.numbersBelow_inl hl fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> assumption

/-- A copy node with label and legs at most `B` has numbers below `B`. -/
theorem copyNode_numbersBelow {B : ℕ} {L : PhysicalLabels} {legs : List ℕ} (hl : L.copy ≤ B)
    (h : ∀ x ∈ legs, x ≤ B) : (copyNode L legs).NumbersBelow B :=
  MacroVertex.numbersBelow_inl hl fun p hp => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact h x hx

/-- A junction recipe with base and word at most `B` has numbers below `B`. -/
theorem junctionRecipe_numbersBelow {B e₀ w : ℕ} (h5 : 5 ≤ B) (he : e₀ ≤ B) (hw : w ≤ B) :
    (junctionRecipe e₀ w).NumbersBelow B :=
  Expr.numbersBelow_of_le h5 _ (fun l hl => by simp [junctionRecipe, Expr.labels] at hl) fun a ha => by
    simp only [junctionRecipe, Expr.addresses, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at ha
    rcases ha with rfl | rfl | rfl <;> assumption

/-- A bundle node with bounded data has numbers below `B`. -/
theorem bundleNode_numbersBelow {B e₀ w b : ℕ} {ξ : List (ℕ × Bool)} (h5 : 5 ≤ B) (he : e₀ ≤ B) (hw : w ≤ B)
    (hb : b ≤ B) (hξ : ∀ p ∈ ξ, p.1 ≤ B) : (bundleNode e₀ w b ξ).NumbersBelow B := by
  refine ⟨fun l h => by simp [bundleNode] at h, fun e h => ?_, fun p hp => ?_⟩
  · simp only [bundleNode, Sum.inr.injEq] at h
    subst h
    exact junctionRecipe_numbersBelow h5 he hw
  · simp only [bundleNode, List.mem_cons, List.mem_map, List.mem_reverse] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · exact hb
    · exact hξ q hq

/-- An unbundle node with bounded data has numbers below `B`. -/
theorem unbundleNode_numbersBelow {B e₀ w b : ℕ} {σ : ℕ → ℕ} {ξ : List (ℕ × Bool)} (h5 : 5 ≤ B) (he : e₀ ≤ B)
    (hw : w ≤ B) (hb : b ≤ B) (hξ : ∀ p ∈ ξ, σ p.1 ≤ B) : (unbundleNode e₀ w b σ ξ).NumbersBelow B := by
  refine ⟨fun l h => by simp [unbundleNode] at h, fun e h => ?_, fun p hp => ?_⟩
  · simp only [unbundleNode, Sum.inr.injEq] at h
    subst h
    exact junctionRecipe_numbersBelow h5 he hw
  · simp only [unbundleNode, List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with ⟨q, hq, rfl⟩ | rfl
    · exact hξ q hq
    · exact hb

/-- The link nodes of a chain with bounded names have numbers below `B`. -/
theorem linkNodes_numbersBelow {B label : ℕ} (hl : label ≤ B) : ∀ (prev : ℕ) (links : List StripLink), prev ≤ B →
    (∀ l ∈ links, l.1 ≤ B ∧ l.2.1 ≤ B ∧ l.2.2.1 ≤ B) → ∀ v ∈ linkNodes label prev links, v.NumbersBelow B
  | _, [], _, _, v, hv => absurd hv List.not_mem_nil
  | prev, (y₁, y₂, next, fr) :: rest, hp, hls, v, hv => by
      have h₀ := hls _ List.mem_cons_self
      simp only [linkNodes, List.mem_cons] at hv
      rcases hv with rfl | hv
      · split_ifs
        · exact stripNode_numbersBelow hl hp h₀.1 h₀.2.1 h₀.2.2
        · exact stripNode_numbersBelow hl h₀.2.2 h₀.1 h₀.2.1 hp
      · exact linkNodes_numbersBelow hl next rest h₀.2.2 (fun l h => hls l (List.mem_cons_of_mem _ h)) v hv

/-- The nodes of a fringe leaf with bounded names have numbers below `B`. -/
theorem leafNodes_numbersBelow {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {B : ℕ} {f : FringeLeaf}
    (hlab : ∀ t, T.strip t ≤ B ∧ T.L.corner t ≤ B) (hf : LeafNamesLe B f) (hd : f.decoder ≤ B) :
    ∀ v ∈ FringeLeaf.nodes T f, v.NumbersBelow B := by
  obtain ⟨hi, hleg, hin, hout, hl⟩ := hf
  intro v hv
  simp only [FringeLeaf.nodes, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | hv | rfl
  · exact decoderNode_numbersBelow hd hi hleg
  · exact linkNodes_numbersBelow (hlab _).1 _ _ hleg hl v hv
  · exact cornerNode_numbersBelow (hlab _).2 (linkEnd_le _ _ hleg fun l h => (hl l h).2.2) hin hout

/-! ## The numbers of the leaves -/

/-- Extending a leaf by a bounded link keeps its names bounded. -/
theorem LeafNamesLe.extend {X : ℕ} {f : FringeLeaf} (hf : LeafNamesLe X f) {l : StripLink}
    (hl : l.1 ≤ X ∧ l.2.1 ≤ X ∧ l.2.2.1 ≤ X) {a b : ℕ} (ha : a ≤ X) (hb : b ≤ X) :
    LeafNamesLe X { f with links := f.links ++ [l], hostIn := a, hostOut := b } := by
  obtain ⟨h₁, h₂, -, -, h₅⟩ := hf
  refine ⟨h₁, h₂, ha, hb, fun l' hl' => ?_⟩
  rcases List.mem_append.mp hl' with h | h
  · exact h₅ l' h
  · rw [List.mem_singleton] at h
    subst h
    exact hl

/-- Passing a leaf with bounded names keeps its names bounded. -/
theorem LeafNamesLe.passedLeaf {X : ℕ} {f : FringeLeaf} (hf : LeafNamesLe X f) (rest : List FringeLeaf)
    {g B B' b : ℕ} (hg : g ≤ X) (hB : B ≤ X) (hB' : B' ≤ X) (hb : b ≤ X) :
    LeafNamesLe X (passedLeaf rest f g B B' b) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hf
  refine ⟨h₁, h₂, ?_, hb, fun l hl => ?_⟩
  · show passIn rest f.hostIn f.hostOut ≤ X
    unfold passIn
    split_ifs
    · exact h₃
    · exact h₄
  · change l ∈ passLinks rest f.links g B B' at hl
    unfold passLinks at hl
    split_ifs at hl
    · exact h₅ l hl
    · rcases List.mem_append.mp hl with h | h
      · exact h₅ l h
      · rw [List.mem_singleton] at h
        subst h
        exact ⟨hB, hB', hg⟩

/-- Every leaf of a shifted path has the decoder of an original leaf. -/
theorem shiftPath_decoder : ∀ (a h : ℕ) (fs : List FringeLeaf), ∀ f' ∈ shiftPath a h fs, ∃ f ∈ fs,
    f'.decoder = f.decoder
  | _, _, [], _, hf => absurd hf List.not_mem_nil
  | a, h, [f], f', hf => by
      simp only [shiftPath, List.mem_singleton] at hf
      subst hf
      exact ⟨f, List.mem_singleton_self f, rfl⟩
  | a, h, f :: g :: rest, f', hf => by
      simp only [shiftPath, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact ⟨f, List.mem_cons_self, rfl⟩
      · obtain ⟨f₀, hf₀, e⟩ := shiftPath_decoder g.hostIn h (g :: rest) f' hf
        exact ⟨f₀, List.mem_cons_of_mem _ hf₀, e⟩

/-- The leaves of a host path renamed and shifted keep their numbers below `X` when the new ends do and the renaming
does on the old ribbons of the leaves. -/
theorem shiftPath_renameLeaf_numbers_on {X a h : ℕ} {σ : ℕ → ℕ} {fs : List FringeLeaf} (ha : a ≤ X) (hh : h ≤ X)
    (hσ : ∀ e ∈ fs.flatMap leafOld, σ e ≤ X) (hfs : ∀ f ∈ fs, LeafNamesLe X f ∧ f.decoder ≤ X) :
    ∀ f ∈ shiftPath a h (fs.map (renameLeaf σ)), LeafNamesLe X f ∧ f.decoder ≤ X := by
  intro f hf
  refine ⟨shiftPath_leafNames ha hh (fun g hg => ?_) f hf, ?_⟩
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact renameLeaf_leafNamesOn (P := (· ≤ X)) (hfs g' hg').1 fun e he =>
      hσ e (List.mem_flatMap.mpr ⟨g', hg', he⟩)
  · obtain ⟨g, hg, e⟩ := shiftPath_decoder a h _ f hf
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    rw [e]
    exact (hfs g' hg').2

/-- The leaves of a host path renamed and shifted keep their numbers below `X` when the renaming and the new ends do. -/
theorem shiftPath_renameLeaf_numbers {X a h : ℕ} {σ : ℕ → ℕ} {fs : List FringeLeaf} (ha : a ≤ X) (hh : h ≤ X)
    (hσ : ∀ e, σ e ≤ X) (hfs : ∀ f ∈ fs, LeafNamesLe X f ∧ f.decoder ≤ X) :
    ∀ f ∈ shiftPath a h (fs.map (renameLeaf σ)), LeafNamesLe X f ∧ f.decoder ≤ X :=
  shiftPath_renameLeaf_numbers_on ha hh (fun e _ => hσ e) hfs

namespace MacroState.NumbersBelow

variable {B : ℕ} {s : MacroState}

/-- **A replacement of a region keeps the numbers below `B`** when the new nodes and the fresh ribbons are below it. -/
theorem replaceRegion (h : s.NumbersBelow B) {R R' : List MacroVertex} {I : List ℕ} {fresh : List (ℕ × ℕ)}
    (hR' : ∀ v ∈ R', v.NumbersBelow B) (hf : ∀ p ∈ fresh, p.1 ≤ B ∧ p.2 ≤ B) :
    MacroState.NumbersBelow B (s.1.replaceRegion R R' I fresh, s.2) := by
  obtain ⟨hw, hr, hv, he, hs, hp, hn⟩ := h
  refine ⟨hw, fun r hr' => ?_, fun v hv' => ?_, he, hs, hp, hn⟩
  · rcases List.mem_append.mp hr' with h' | h'
    · exact hr r (List.mem_filter.mp h').1
    · exact hf r h'
  · rcases List.mem_append.mp hv' with h' | h'
    · exact hv v ((eraseAll_sublist' _ _).subset h')
    · exact hR' v h'

/-- **A renaming keeps the numbers below `B`** when it keeps the names below `B`. -/
theorem rename (h : s.NumbersBelow B) {σ : ℕ → ℕ} (hσ : ∀ e ≤ B, σ e ≤ B) :
    MacroState.NumbersBelow B (s.1.rename σ, s.2) := by
  obtain ⟨hw, hr, hv, he, hs, hp, hn⟩ := h
  refine ⟨hw, fun r hr' => ?_, fun v hv' => ?_, he, hs, hp, hn⟩
  · obtain ⟨r', hr'', rfl⟩ := List.mem_map.mp hr'
    exact ⟨hσ _ (hr r' hr'').1, (hr r' hr'').2⟩
  · obtain ⟨v', hv'', rfl⟩ := List.mem_map.mp hv'
    obtain ⟨h₁, h₂, h₃⟩ := hv v' hv''
    refine ⟨fun l hl => h₁ l hl, fun e he' => h₂ e he', fun p hp' => ?_⟩
    simp only [renameNode, List.mem_map] at hp'
    obtain ⟨q, hq, rfl⟩ := hp'
    exact hσ _ (h₃ q hq)

/-- **New words keep the numbers below `B`** when their codes are below it. -/
theorem extendWords (h : s.NumbersBelow B) {more : WordProgram}
    (hm : ∀ nd ∈ more, (wordNodeCode nd).1 ≤ B ∧ (wordNodeCode nd).2.1 ≤ B ∧ (wordNodeCode nd).2.2 ≤ B) :
    MacroState.NumbersBelow B (s.1.extendWords more, s.2) := by
  obtain ⟨hw, hr, hv, he, hs, hp, hn⟩ := h
  refine ⟨fun nd hnd => ?_, hr, hv, he, hs, hp, hn⟩
  rcases List.mem_append.mp hnd with h' | h'
  · exact hw nd h'
  · exact hm nd h'

/-- **New events keep the numbers below `B`** when their numbers are below it. -/
theorem record (h : s.NumbersBelow B) {E : List WiringEvent}
    (hE : ∀ ev ∈ E, ev.1 ≤ B ∧ ∀ iv ∈ ev.2, iv.1 ≤ B ∧ iv.2.1 ≤ B ∧ iv.2.2 ≤ B) :
    MacroState.NumbersBelow B (s.1, (s.wiring ++ E, s.2.2)) := by
  obtain ⟨hw, hr, hv, he, hs, hp, hn⟩ := h
  refine ⟨hw, hr, hv, fun ev hev => ?_, hs, hp, hn⟩
  rcases List.mem_append.mp hev with h' | h'
  · exact he ev h'
  · exact hE ev h'

/-- The address of a ribbon of a drawing with its numbers below `B` is below `B`. -/
theorem address_le (h : s.NumbersBelow B) (e : ℕ) : s.1.address e ≤ B := by
  unfold Macro.address
  cases hl : s.1.2.1.lookup e with
  | none => exact Nat.zero_le _
  | some a =>
      obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.mp hl
      exact (h.2.1 (e, a) (by rw [e']; exact List.mem_append_right _ List.mem_cons_self)).2

/-- **The concatenated word of a host path keeps the numbers below `B`** when the words after it are at most `B`. -/
theorem withCross (h : s.NumbersBelow B) (h4 : 4 ≤ B) {ξ : List (ℕ × Bool)}
    (hW : (s.1.withCross ξ).1.length ≤ B) : MacroState.NumbersBelow B (s.1.withCross ξ, s.2) := by
  unfold Macro.withCross at hW ⊢
  simp only [Macro.extendWords, List.length_append] at hW
  exact h.extendWords (crossNodes_codes _ h4 _ ξ (fun e _ => h.address_le e) (by omega))

/-- **The grouping junction after a strip keeps the numbers below `B`.** -/
theorem junctionAfter (h : s.NumbersBelow B) (h5 : 5 ≤ B) {label legIn yIn y legOut yo e₀ : ℕ}
    (hn : ∀ x ∈ [label, legIn, yIn, y, legOut, yo, e₀], x ≤ B) :
    MacroState.NumbersBelow B (s.1.junctionAfter label legIn yIn y legOut yo e₀, s.2) := by
  have hl := hn label (by simp)
  have h₁ := hn legIn (by simp)
  have h₂ := hn yIn (by simp)
  have h₃ := hn y (by simp)
  have h₄ := hn legOut (by simp)
  have h₅ := hn yo (by simp)
  have h₆ := hn e₀ (by simp)
  unfold Macro.junctionAfter
  refine h.replaceRegion (fun v hv => ?_) (fun p hp => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact stripNode_numbersBelow hl h₁ h₂ h₅ h₄
    · refine bundleNode_numbersBelow h5 h₆ (h.address_le y) h₅ fun p hp => ?_
      rw [List.mem_singleton] at hp
      subst hp
      exact h₃
  · rw [List.mem_singleton] at hp
    subst hp
    exact ⟨h₅, h.address_le y⟩

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The fresh ribbons of a slide with bounded names are bounded. -/
theorem slideFresh_numbers (h : s.NumbersBelow B) {f : FringeLeaf} (hf : LeafNamesLe B f)
    {nA rB ℓA ym y₂ b₀ hmid g : ℕ} (hn : ∀ x ∈ [nA, rB, ℓA, ym, b₀, g], x ≤ B) :
    ∀ p ∈ slideFresh s.1 f nA rB ℓA ym y₂ b₀ hmid g, p.1 ≤ B ∧ p.2 ≤ B := by
  intro p hp
  refine ⟨?_, ?_⟩
  · exact slideFresh_le (hn nA (by simp)) (hn rB (by simp)) (hn ℓA (by simp)) (hn ym (by simp)) (hn b₀ (by simp))
      (hn g (by simp)) hf.2.1 (fun l hl => (hf.2.2.2.2 l hl).2.2) p hp
  · simp only [slideFresh, List.cons_append, List.nil_append, List.mem_cons, List.mem_append, List.mem_map,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | ⟨e, -, rfl⟩ | rfl <;> exact h.address_le _

/-- **The plane slide of a leaf after the corner of `A` keeps the numbers below `B`.** -/
theorem slideAfterPlane (h : s.NumbersBelow B) (hlab : T.L.copy ≤ B ∧ ∀ t, T.strip t ≤ B ∧ T.L.corner t ≤ B)
    {t : Bool} {f : FringeLeaf} (hf : LeafNamesLe B f) (hd : f.decoder ≤ B)
    {ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ} {others : List ℕ}
    (hn : ∀ x ∈ [ℓA, nA, rB, y₁, y₂, ym, hin, hout, bin, bout, b₀, g], x ≤ B) (ho : ∀ o ∈ others, o ≤ B) :
    MacroState.NumbersBelow B (T.slideAfterPlane s.1 t f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others,
      s.2) := by
  have hℓ := hn ℓA (by simp)
  have hnA := hn nA (by simp)
  have hrB := hn rB (by simp)
  have hy₁ := hn y₁ (by simp)
  have hy₂ := hn y₂ (by simp)
  have hym := hn ym (by simp)
  have hin' := hn hin (by simp)
  have hout' := hn hout (by simp)
  have hbin := hn bin (by simp)
  have hbout := hn bout (by simp)
  have hb₀ := hn b₀ (by simp)
  have hg := hn g (by simp)
  unfold ReplayTable.slideAfterPlane
  refine (h.replaceRegion (fun v hv => ?_) (slideFresh_numbers h hf (fun x hx => ?_))).rename
    fun e he => swap_le hb₀ hbin he
  · simp only [slideNewNodesAfterPlane, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | hv | rfl
    · refine copyNode_numbersBelow hlab.1 fun x hx => ?_
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact hnA
      · exact hrB
      · exact ho x hx
    · exact stripNode_numbersBelow (hlab.2 t).1 hℓ hym hy₂ hnA
    · exact cornerNode_numbersBelow (hlab.2 t).2 hℓ hin' hout'
    · exact leafNodes_numbersBelow T hlab.2 (hf.extend ⟨hy₁, hym, hg⟩ hbin hb₀) hd v hv
    · exact cornerNode_numbersBelow (hlab.2 t).2 hrB hb₀ hbout
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- **The plane slide of a leaf before the corner of `A` keeps the numbers below `B`.** -/
theorem slideBeforePlane (h : s.NumbersBelow B) (hlab : T.L.copy ≤ B ∧ ∀ t, T.strip t ≤ B ∧ T.L.corner t ≤ B)
    {t : Bool} {f : FringeLeaf} (hf : LeafNamesLe B f) (hd : f.decoder ≤ B)
    {ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ} {others : List ℕ}
    (hn : ∀ x ∈ [ℓA, nA, rB, y₁, y₂, ym, hin, hout, bin, bout, b₀, g], x ≤ B) (ho : ∀ o ∈ others, o ≤ B) :
    MacroState.NumbersBelow B (T.slideBeforePlane s.1 t f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others,
      s.2) := by
  have hℓ := hn ℓA (by simp)
  have hnA := hn nA (by simp)
  have hrB := hn rB (by simp)
  have hy₁ := hn y₁ (by simp)
  have hy₂ := hn y₂ (by simp)
  have hym := hn ym (by simp)
  have hin' := hn hin (by simp)
  have hout' := hn hout (by simp)
  have hbin := hn bin (by simp)
  have hbout := hn bout (by simp)
  have hb₀ := hn b₀ (by simp)
  have hg := hn g (by simp)
  unfold ReplayTable.slideBeforePlane
  refine (h.replaceRegion (fun v hv => ?_) (slideFresh_numbers h hf (fun x hx => ?_))).rename
    fun e he => swap_le hb₀ hbout he
  · simp only [slideNewNodesPlane, List.mem_cons] at hv
    rcases hv with rfl | rfl | rfl | rfl | hv
    · refine copyNode_numbersBelow hlab.1 fun x hx => ?_
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx | rfl
      · exact hnA
      · exact ho x hx
      · exact hrB
    · exact stripNode_numbersBelow (hlab.2 t).1 hℓ hy₁ hym hnA
    · exact cornerNode_numbersBelow (hlab.2 t).2 hℓ hin' hout'
    · exact cornerNode_numbersBelow (hlab.2 t).2 hrB hbin hb₀
    · exact leafNodes_numbersBelow T hlab.2 (hf.extend ⟨hym, hy₂, hg⟩ hb₀ hbout) hd v hv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- **The pass of a corner over a host path keeps the numbers below `B`** when the words after it, the renaming of the
passed old ribbons and the names it writes are below `B`. -/
theorem passStep_on (h : s.NumbersBelow B) (h5 : 5 ≤ B) (hlab : T.L.copy ≤ B ∧ ∀ t, T.strip t ≤ B ∧ T.L.corner t ≤ B)
    {t : Bool} {σ : ℕ → ℕ} {fs : List FringeLeaf} {ℓ a b h₀ g B₁ B₂ e₀ : ℕ}
    (hn : ∀ x ∈ [ℓ, a, b, h₀, g, B₁, B₂, e₀], x ≤ B) (hfs : ∀ f ∈ fs, LeafNamesLe B f ∧ f.decoder ≤ B)
    (hσ : ∀ e ∈ fs.flatMap leafOld, σ e ≤ B) (hW : (s.1.withCross (pathCrossings fs)).1.length ≤ B) :
    MacroState.NumbersBelow B (T.passStep s.1 t σ fs ℓ a b h₀ g B₁ B₂ e₀, s.2) := by
  have hℓ := hn ℓ (by simp)
  have ha := hn a (by simp)
  have hb := hn b (by simp)
  have hh₀ := hn h₀ (by simp)
  have hg := hn g (by simp)
  have hB₁ := hn B₁ (by simp)
  have hB₂ := hn B₂ (by simp)
  have he₀ := hn e₀ (by simp)
  have hw : s.1.crossAt (pathCrossings fs) ≤ B := (Macro.crossAt_lt _ _).le.trans hW
  have hξ : ∀ p ∈ pathCrossings fs, p.1 ≤ B := fun p hp => by
    obtain ⟨f, hf, he⟩ := List.mem_flatMap.mp
      ((pathCrossings_perm fs).subset (List.mem_map_of_mem (f := Prod.fst) hp))
    exact leafOld_le (hfs f hf).1 _ he
  have hc := h.withCross (by omega) hW
  unfold ReplayTable.passStep
  refine hc.replaceRegion (fun v hv => ?_) (fun p hp => ?_)
  · simp only [bundlePassNodes, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap,
      List.not_mem_nil, or_false, List.nil_append] at hv
    rcases hv with rfl | rfl | rfl | ⟨f, hf, hv⟩ | rfl
    · exact bundleNode_numbersBelow h5 he₀ hw hB₂ hξ
    · exact stripNode_numbersBelow (hlab.2 t).1 hℓ hB₁ hB₂ hg
    · exact unbundleNode_numbersBelow h5 he₀ hw hB₁ fun p hp =>
        hσ p.1 ((pathCrossings_perm fs).subset (List.mem_map_of_mem (f := Prod.fst) hp))
    · obtain ⟨hf₁, hf₂⟩ := shiftPath_renameLeaf_numbers_on ha hh₀ hσ hfs f hf
      exact leafNodes_numbersBelow T hlab.2 hf₁ hf₂ v hv
    · exact cornerNode_numbersBelow (hlab.2 t).2 hg hh₀ hb
  · simp only [bundlePassFresh, List.mem_append, List.mem_map, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
      or_false] at hp
    rcases hp with ⟨e, he', rfl⟩ | (rfl | rfl | rfl) | ⟨e, he, rfl⟩
    · exact ⟨hσ e (List.mem_flatMap.mpr he'), hc.address_le e⟩
    · exact ⟨hg, hc.address_le ℓ⟩
    · exact ⟨hB₁, hw⟩
    · exact ⟨hB₂, hw⟩
    · refine ⟨?_, hc.address_le e⟩
      rcases he with rfl | he
      · exact hh₀
      · exact pathInternal_le (fun f hf => (hfs f hf).1) e he

/-- **The pass of a corner over a host path keeps the numbers below `B`** when the words after it, the renaming of the
passed ribbons and the names it writes are below `B`. -/
theorem passStep (h : s.NumbersBelow B) (h5 : 5 ≤ B) (hlab : T.L.copy ≤ B ∧ ∀ t, T.strip t ≤ B ∧ T.L.corner t ≤ B)
    {t : Bool} {σ : ℕ → ℕ} {fs : List FringeLeaf} {ℓ a b h₀ g B₁ B₂ e₀ : ℕ}
    (hn : ∀ x ∈ [ℓ, a, b, h₀, g, B₁, B₂, e₀], x ≤ B) (hfs : ∀ f ∈ fs, LeafNamesLe B f ∧ f.decoder ≤ B)
    (hσ : ∀ e, σ e ≤ B) (hW : (s.1.withCross (pathCrossings fs)).1.length ≤ B) :
    MacroState.NumbersBelow B (T.passStep s.1 t σ fs ℓ a b h₀ g B₁ B₂ e₀, s.2) :=
  h.passStep_on T h5 hlab hn hfs (fun e _ => hσ e) hW

/-- **The optional pass of a corner keeps the numbers below `B`** when the renaming of the passed old ribbons and the
program after the pass are. -/
theorem passOpt_on (h : s.NumbersBelow B) (h5 : 5 ≤ B) (hlab : T.L.copy ≤ B ∧ ∀ t, T.strip t ≤ B ∧ T.L.corner t ≤ B)
    {t : Bool} {σ : ℕ → ℕ} {fs : List FringeLeaf} {ℓ a b h₀ g B₁ B₂ e₀ : ℕ}
    (hn : ∀ x ∈ [ℓ, a, b, h₀, g, B₁, B₂, e₀], x ≤ B) (hfs : ∀ f ∈ fs, LeafNamesLe B f ∧ f.decoder ≤ B)
    (hσ : ∀ e ∈ fs.flatMap leafOld, σ e ≤ B) (hW : (T.passOpt s.1 t σ fs ℓ a b h₀ g B₁ B₂ e₀).1.length ≤ B) :
    MacroState.NumbersBelow B (T.passOpt s.1 t σ fs ℓ a b h₀ g B₁ B₂ e₀, s.2) := by
  unfold ReplayTable.passOpt at hW ⊢
  split_ifs with hfs'
  · exact h
  · rw [ite_eq_right hfs'] at hW
    exact h.passStep_on T h5 hlab hn hfs hσ hW

/-- **The optional pass of a corner keeps the numbers below `B`.** -/
theorem passOpt (h : s.NumbersBelow B) (h5 : 5 ≤ B) (hlab : T.L.copy ≤ B ∧ ∀ t, T.strip t ≤ B ∧ T.L.corner t ≤ B)
    {t : Bool} {σ : ℕ → ℕ} {fs : List FringeLeaf} {ℓ a b h₀ g B₁ B₂ e₀ : ℕ}
    (hn : ∀ x ∈ [ℓ, a, b, h₀, g, B₁, B₂, e₀], x ≤ B) (hfs : ∀ f ∈ fs, LeafNamesLe B f ∧ f.decoder ≤ B)
    (hσ : ∀ e, σ e ≤ B) (hW : (s.1.withCross (pathCrossings fs)).1.length ≤ B) :
    MacroState.NumbersBelow B (T.passOpt s.1 t σ fs ℓ a b h₀ g B₁ B₂ e₀, s.2) := by
  refine h.passOpt_on T h5 hlab hn hfs (fun e _ => hσ e) (le_trans ?_ hW)
  unfold ReplayTable.passOpt
  split_ifs
  · simp only [Macro.withCross, Macro.extendWords, List.length_append]
    omega
  · exact le_rfl

end MacroState.NumbersBelow

/-! ## The numbers of the events -/

/-- Events whose names are below `B` and whose kinds, starts and lengths are below `B` have their numbers below `B`. -/
theorem events_numbersBelow {B : ℕ} {E : List WiringEvent} (hn : ∀ e ∈ recordNames E, e ≤ B)
    (hs : ∀ ev ∈ E, ev.1 ≤ B ∧ ∀ iv ∈ ev.2, iv.2.1 ≤ B ∧ iv.2.2 ≤ B) :
    ∀ ev ∈ E, ev.1 ≤ B ∧ ∀ iv ∈ ev.2, iv.1 ≤ B ∧ iv.2.1 ≤ B ∧ iv.2.2 ≤ B := by
  intro ev hev
  refine ⟨(hs ev hev).1, fun iv hiv => ⟨hn _ ?_, (hs ev hev).2 iv hiv⟩⟩
  exact List.mem_flatMap.mpr ⟨ev, hev, List.mem_map_of_mem (f := fun iv : WiringInterval => iv.1) hiv⟩

/-- The kinds, starts and lengths of the events of the crossed ribbons from the `i`-th on: at most `4`, `0` and the
letters before them and of them. -/
theorem crossSteps_shape (len tmp : ℕ → ℕ) (B : ℕ) : ∀ (ξ : List (ℕ × Bool)) (i acc c : ℕ),
    ∀ ev ∈ crossSteps len tmp B i acc c ξ, ev.1 ≤ 4 ∧ ∀ iv ∈ ev.2, iv.2.1 = 0 ∧ iv.2.2 ≤ c + crossLength len ξ
  | [], i, acc, c, ev, hev => by
      simp only [crossSteps, List.mem_singleton] at hev
      subst hev
      refine ⟨by simp [WiringEvent.continuation], fun iv hiv => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
      rcases hiv with rfl | rfl <;> exact ⟨rfl, Nat.le_add_right _ _⟩
  | p :: ξ, i, acc, c, ev, hev => by
      have hl : crossLength len (p :: ξ) = len p.1 + crossLength len ξ := by simp [crossLength]
      rw [hl]
      simp only [crossSteps, List.mem_append, List.mem_singleton] at hev
      rcases hev with (hev | rfl) | hev
      · unfold turnPart at hev
        split_ifs at hev
        · exact absurd hev List.not_mem_nil
        · rw [List.mem_singleton] at hev
          subst hev
          refine ⟨by simp [WiringEvent.turn], fun iv hiv => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
          rcases hiv with rfl | rfl <;> exact ⟨rfl, by dsimp only; omega⟩
      · refine ⟨by simp [WiringEvent.join], fun iv hiv => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
        rcases hiv with rfl | rfl | rfl <;> exact ⟨rfl, by dsimp only; omega⟩
      · obtain ⟨h₁, h₂⟩ := crossSteps_shape len tmp B ξ (i + 1) _ _ ev hev
        exact ⟨h₁, fun iv hiv => ⟨(h₂ iv hiv).1, by have := (h₂ iv hiv).2; omega⟩⟩

/-- The kinds, starts and lengths of the events of a bundled wire: at most `4`, `0` and the letters of the crossings. -/
theorem bundleEvents_shape (len tmp : ℕ → ℕ) (B : ℕ) (ξ : List (ℕ × Bool)) :
    ∀ ev ∈ bundleEvents len tmp B ξ, ev.1 ≤ 4 ∧ ∀ iv ∈ ev.2, iv.2.1 = 0 ∧ iv.2.2 ≤ crossLength len ξ := by
  intro ev hev
  rcases ξ with _ | ⟨p, ξ⟩
  · simp [bundleEvents] at hev
  have hl : crossLength len (p :: ξ) = len p.1 + crossLength len ξ := by simp [crossLength]
  rw [hl]
  simp only [bundleEvents, List.mem_append] at hev
  rcases hev with hev | hev
  · unfold turnPart at hev
    split_ifs at hev
    · exact absurd hev List.not_mem_nil
    · rw [List.mem_singleton] at hev
      subst hev
      refine ⟨by simp [WiringEvent.turn], fun iv hiv => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
      rcases hiv with rfl | rfl <;> exact ⟨rfl, by dsimp only; omega⟩
  · exact crossSteps_shape len tmp B ξ 1 _ _ ev hev

/-- Continuation events have small tags and intervals inside the word. -/
theorem contEvents_shape (src n : ℕ) (outs : List ℕ) :
    ∀ ev ∈ contEvents src n outs, ev.1 ≤ 4 ∧ ∀ iv ∈ ev.2, iv.2.1 = 0 ∧ iv.2.2 ≤ n := by
  intro ev hev
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp hev
  refine ⟨by simp [WiringEvent.continuation], fun iv hiv => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
  rcases hiv with rfl | rfl <;> exact ⟨rfl, le_rfl⟩

/-- The kinds, starts and lengths of the events of a corner pass: at most `4`, `0` and a bound of the letters of the
crossings and of the passed ribbons. -/
theorem passEvents_shape (len tmp σ : ℕ → ℕ) (fs : List FringeLeaf) (B B' : ℕ) {Λ : ℕ}
    (hc : crossLength len (pathCrossings fs) ≤ Λ) (ho : ∀ e ∈ fs.flatMap leafOld, len e ≤ Λ) :
    ∀ ev ∈ passEvents len tmp σ fs B B', ev.1 ≤ 4 ∧ ∀ iv ∈ ev.2, iv.2.1 = 0 ∧ iv.2.2 ≤ Λ := by
  intro ev hev
  simp only [passEvents, List.mem_append] at hev
  rcases hev with (hev | hev) | hev
  · obtain ⟨h₁, h₂⟩ := bundleEvents_shape len tmp B _ ev hev
    exact ⟨h₁, fun iv hiv => ⟨(h₂ iv hiv).1, (h₂ iv hiv).2.trans hc⟩⟩
  · obtain ⟨h₁, h₂⟩ := contEvents_shape B _ [B'] ev hev
    exact ⟨h₁, fun iv hiv => ⟨(h₂ iv hiv).1, (h₂ iv hiv).2.trans hc⟩⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hev
    refine ⟨by simp [WiringEvent.continuation], fun iv hiv => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
    rcases hiv with rfl | rfl <;> exact ⟨rfl, ho e he⟩

/-- **The event of a slide has its numbers below `B`** when the two wires and the letters of the first are. -/
theorem slideEvents_numbersBelow {B : ℕ} (len : ℕ → ℕ) {y₂ ym : ℕ} (h4 : 4 ≤ B) (hy : y₂ ≤ B) (hm : ym ≤ B)
    (hl : len y₂ ≤ B) :
    ∀ ev ∈ slideEvents len y₂ ym, ev.1 ≤ B ∧ ∀ iv ∈ ev.2, iv.1 ≤ B ∧ iv.2.1 ≤ B ∧ iv.2.2 ≤ B := by
  intro ev hev
  simp only [slideEvents, List.mem_singleton] at hev
  subst hev
  refine ⟨by simp only [WiringEvent.continuation]; omega, fun iv hiv => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
  rcases hiv with rfl | rfl
  · exact ⟨hy, Nat.zero_le _, hl⟩
  · exact ⟨hm, Nat.zero_le _, hl⟩

/-- **The events of a corner pass have their numbers below `B`** when the bundles, the passed ribbons with their
renaming and their letters, the auxiliary ribbons and the letters of the crossings are. -/
theorem passEvents_numbersBelow {B : ℕ} (len tmp σ : ℕ → ℕ) (fs : List FringeLeaf) {b b' : ℕ} (h4 : 4 ≤ B)
    (hb : b ≤ B) (hb' : b' ≤ B) (hold : ∀ e ∈ fs.flatMap leafOld, e ≤ B ∧ σ e ≤ B ∧ len e ≤ B)
    (ht : ∀ j < 2 * (pathCrossings fs).length, tmp j ≤ B) (hc : crossLength len (pathCrossings fs) ≤ B) :
    ∀ ev ∈ passEvents len tmp σ fs b b', ev.1 ≤ B ∧ ∀ iv ∈ ev.2, iv.1 ≤ B ∧ iv.2.1 ≤ B ∧ iv.2.2 ≤ B := by
  have hs := passEvents_shape len tmp σ fs b b' hc fun e he => (hold e he).2.2
  refine events_numbersBelow (passEvents_names_le len tmp σ fs b b' hb hb'
    (fun e he => ⟨(hold e he).1, (hold e he).2.1⟩) ht) fun ev hev => ⟨(hs ev hev).1.trans h4, fun iv hiv => ?_⟩
  rw [((hs ev hev).2 iv hiv).1]
  exact ⟨Nat.zero_le _, ((hs ev hev).2 iv hiv).2⟩

/-- The crossing length is at most the number of crossings times the length bound. -/
theorem crossLength_le {len : ℕ → ℕ} {Λ : ℕ} : ∀ {ξ : List (ℕ × Bool)}, (∀ p ∈ ξ, len p.1 ≤ Λ) →
    crossLength len ξ ≤ ξ.length * Λ
  | [], _ => by simp [crossLength]
  | p :: ξ, h => by
      have ih := crossLength_le (ξ := ξ) fun q hq => h q (List.mem_cons_of_mem _ hq)
      have hp := h p List.mem_cons_self
      simp only [crossLength, List.map_cons, List.sum_cons, List.length_cons, add_one_mul] at ih ⊢
      omega

/-! ## The ports of the steps -/

/-- The port sum of no nodes is zero. -/
@[simp] theorem portSum_nil : portSum [] = 0 := rfl

/-- Replacing a region adds at most the port sum of the new nodes. -/
theorem portSum_replaceRegion_le (m : Macro) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ)) :
    portSum (m.replaceRegion R R' I fresh).2.2 ≤ portSum m.2.2 + portSum R' :=
  nodeSum_replaceRegion_le _ m R R' I fresh

/-- Renaming keeps the port sum. -/
theorem portSum_rename (σ : ℕ → ℕ) (m : Macro) : portSum (m.rename σ).2.2 = portSum m.2.2 :=
  nodeSum_rename _ σ (renameNode_length σ) m

/-- The link nodes of a chain have four ports per link. -/
theorem portSum_linkNodes (label : ℕ) : ∀ (prev : ℕ) (links : List StripLink),
    portSum (linkNodes label prev links) = 4 * links.length
  | _, [] => rfl
  | prev, (y₁, y₂, next, fr) :: rest => by
      simp only [linkNodes, portSum_cons, portSum_linkNodes label next rest, List.length_cons]
      split_ifs <;> simp only [stripNode, List.length_cons, List.length_nil] <;> omega

/-- The nodes of a fringe leaf have four ports per link plus five. -/
theorem portSum_leafNodes {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (f : FringeLeaf) :
    portSum (FringeLeaf.nodes T f) = 4 * f.links.length + 5 := by
  simp only [FringeLeaf.nodes, portSum_cons, portSum_append, portSum_linkNodes, portSum_nil, decoderNode, cornerNode,
    List.length_cons, List.length_nil]
  omega

/-- The port sum of the nodes of a path is the sum over its leaves. -/
theorem portSum_flatMap_leafNodes {K : Type} [Field K] [StarRing K] (T : ReplayTable K) :
    ∀ fs : List FringeLeaf, portSum (fs.flatMap (FringeLeaf.nodes T)) = (fs.map fun f => 4 * f.links.length + 5).sum
  | [] => rfl
  | f :: fs => by
      rw [List.flatMap_cons, portSum_append, portSum_leafNodes, portSum_flatMap_leafNodes T fs, List.map_cons,
        List.sum_cons]

/-- Writing a junction adds at most six ports. -/
theorem portSum_junctionAfter (m : Macro) (label legIn yIn y legOut yo e₀ : ℕ) :
    portSum (m.junctionAfter label legIn yIn y legOut yo e₀).2.2 ≤ portSum m.2.2 + 6 := by
  unfold Macro.junctionAfter
  refine (portSum_replaceRegion_le _ _ _ _ _).trans ?_
  simp only [portSum_cons, portSum_nil, stripNode, bundleNode, List.length_cons, List.length_nil, List.length_map,
    List.length_reverse]
  omega

/-- The ports of a pass are bounded by eight per link plus a constant per leaf. -/
theorem passPorts_le : ∀ fs : List FringeLeaf, 2 * (fs.map fun f => 2 * f.links.length + 1).sum +
    (fs.map fun f => 4 * f.links.length + 5).sum ≤ 8 * (fs.map fun f => f.links.length + 2).sum
  | [] => by simp
  | f :: fs => by
      have := passPorts_le fs
      simp only [List.map_cons, List.sum_cons]
      omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- Sliding after a plane adds a bounded number of ports. -/
theorem portSum_slideAfterPlane (m : Macro) (s : Bool) (f : FringeLeaf)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (others : List ℕ) :
    portSum (T.slideAfterPlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others).2.2 ≤
      portSum m.2.2 + others.length + 4 * f.links.length + 21 := by
  unfold slideAfterPlane
  rw [portSum_rename]
  refine (portSum_replaceRegion_le _ _ _ _ _).trans ?_
  simp only [slideNewNodesAfterPlane, portSum_cons, portSum_append, portSum_nil, portSum_leafNodes, slideLeafBefore,
    copyNode, stripNode, cornerNode, List.length_cons, List.length_map, List.length_append, List.length_nil]
  omega

/-- Sliding before a plane adds a bounded number of ports. -/
theorem portSum_slideBeforePlane (m : Macro) (s : Bool) (f : FringeLeaf)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (others : List ℕ) :
    portSum (T.slideBeforePlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others).2.2 ≤
      portSum m.2.2 + others.length + 4 * f.links.length + 21 := by
  unfold slideBeforePlane
  rw [portSum_rename]
  refine (portSum_replaceRegion_le _ _ _ _ _).trans ?_
  simp only [slideNewNodesPlane, portSum_cons, portSum_leafNodes, slideLeaf, copyNode, stripNode, cornerNode,
    List.length_cons, List.length_map, List.length_append, List.length_nil]
  omega

/-- The port sum of the nodes of a bundled pass is twice the number of crossings of the path, plus
    `9`, plus `4 * links + 5` for each leaf. -/
theorem portSum_bundlePassNodes (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ w : ℕ) :
    portSum (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ w) =
      2 * (pathCrossings fs).length + 9 + (fs.map fun f => 4 * f.links.length + 5).sum := by
  have hs := sum_shiftPath (fun n => 4 * n + 5) a h₀ (fs.map (renameLeaf σ))
  have hr := sum_renameLeaf (fun n => 4 * n + 5) σ fs
  simp only [bundlePassNodes, List.cons_append, List.nil_append, portSum_cons, portSum_append, portSum_nil,
    portSum_flatMap_leafNodes, hs, hr, bundleNode, unbundleNode, stripNode, cornerNode, List.length_cons,
    List.length_nil, List.length_append, List.length_map, List.length_reverse]
  omega

/-- A pass step adds a bounded number of ports. -/
theorem portSum_passStep (m : Macro) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ : ℕ) :
    portSum (T.passStep m s σ fs ℓ a b h₀ g B B' e₀).2.2 ≤
      portSum m.2.2 + 8 * (fs.map fun f => f.links.length + 2).sum + 9 := by
  unfold passStep
  refine (portSum_replaceRegion_le _ _ _ _ _).trans ?_
  rw [T.portSum_bundlePassNodes, length_pathCrossings]
  have := passPorts_le fs
  show portSum m.2.2 + _ ≤ _
  omega

/-- The optional pass adds a bounded number of ports. -/
theorem portSum_passOpt (m : Macro) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ : ℕ) :
    portSum (T.passOpt m s σ fs ℓ a b h₀ g B B' e₀).2.2 ≤
      portSum m.2.2 + 8 * (fs.map fun f => f.links.length + 2).sum + 9 := by
  unfold passOpt
  split_ifs
  · omega
  · exact T.portSum_passStep m s σ fs ℓ a b h₀ g B B' e₀

end ReplayTable

end SymPlGH.Record.Direct
