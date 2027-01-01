module

public import SymPlGH.Even.Direct.Leaf.LeafStepOld
public import SymPlGH.Even.Direct.Bigon.BigonSideReplay
public import SymPlGH.Even.Direct.Bigon.BigonSidePlanar
public import SymPlGH.Even.Direct.Tag1Names
public import SymPlGH.Even.Direct.SweepLeafReplay
public import SymPlGH.Even.Direct.Bigon.BigonSideLeafReplay
public import SymPlGH.Even.Direct.Leaf.LeafStepReplay

/-!
# The facts a writer step keeps on the old ribbons

See Section 14. A step of a writer, from a drawing `m` to a
drawing `m'` with events `E`, keeps (`WriterFacts`): its non-physical nodes are those before, renamed, and grouping
junctions reading old words (`OldSteps`); the drawing stays plane; every ribbon of old letters keeps a word based at
the source one and a port with each flag; labelled words that reproduce the ribbons of old letters, and are empty on
the names the step writes, reproduce those after the step after its events, and so do labelled words that reproduce
the leaf-labelled ribbons of old letters (Section 14). These facts compose along the steps of a
writer (`WriterFacts.trans`), and every step of the writers of the black leaf petal has them: the extension of the word
program, the strip on the empty word, the contraction of a chain at a COPY node of one leg, the grafts, the clearing
of an endpoint, the merge of a stem, and the deletions of a face, of a corner on its own host loop and of a lone
corner.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The facts a writer step keeps** (Section 14): from `m` to `m'` with the events `E`, over the word
program `ws` and the empty word `e₀` of the move: the non-physical nodes renamed and grouping junctions on old words,
the plane drawing, the based words and the two ends of the old ribbons; labelled words that reproduce the ribbons of
old letters and are empty on the names `A` reproduce those after the step after its events, and are empty there on the
names `A'`; and so do labelled words that reproduce the leaf-labelled ribbons of old letters. -/
structure WriterFacts (ws : WordProgram) (e₀ : ℕ) (A A' : ℕ → Prop) (m m' : Macro) (E : List WiringEvent) :
    Prop where
  old : ∃ σ : ℕ → ℕ, T.OldSteps ws e₀ σ m m'
  planar : m.toMap.IsPlanar → m'.toMap.IsPlanar
  based : T.OldBased m → T.OldBased m'
  opposite : OldOpposite T.oldLetters m → OldOpposite T.oldLetters m'
  replays : ∀ L : ℕ → LabelledWord, ReplaysOn T.oldLetters m L → (∀ x, A x → L x = []) →
    ReplaysOn T.oldLetters m' (replayRecord L E) ∧ ∀ x, A' x → replayRecord L E x = []
  leafReplays : ∀ L : ℕ → LabelledWord, LeafReplaysOn T.oldLetters m L → (∀ x, A x → L x = []) →
    LeafReplaysOn T.oldLetters m' (replayRecord L E) ∧ ∀ x, A' x → replayRecord L E x = []

variable {T}

/-- Every drawing writes junctions on its old words to itself. -/
theorem OldSteps.refl' (ws : WordProgram) (e₀ : ℕ) (m : Macro) : T.OldSteps ws e₀ (fun x => x) m m :=
  OldSteps.of_adds T (AddsOldJunctions.of_eq T [] (by rw [List.append_nil]) fun _ hv => absurd hv List.not_mem_nil) rfl

/-- No step. -/
theorem WriterFacts.refl (ws : WordProgram) (e₀ : ℕ) (A : ℕ → Prop) (m : Macro) :
    T.WriterFacts ws e₀ A A m m [] :=
  ⟨⟨_,OldSteps.refl' ws e₀ m⟩,id,id,id,fun _ rep hA => ⟨rep,hA⟩,fun _ rep hA => ⟨rep,hA⟩⟩

/-- **The facts compose along the steps of a writer.** -/
theorem WriterFacts.trans {ws : WordProgram} {e₀ : ℕ} {A A' A'' : ℕ → Prop} {m m' m'' : Macro}
    {E E' : List WiringEvent} (h : T.WriterFacts ws e₀ A A' m m' E) (h' : T.WriterFacts ws e₀ A' A'' m' m'' E') :
    T.WriterFacts ws e₀ A A'' m m'' (E ++ E') := by
  obtain ⟨⟨σ,o⟩,p,b,op,r,lr⟩ := h
  obtain ⟨⟨σ',o'⟩,p',b',op',r',lr'⟩ := h'
  refine ⟨⟨σ' ∘ σ,o.trans T o'⟩,fun pl => p' (p pl),fun bs => b' (b bs),fun oo => op' (op oo),fun L rep hA => ?_,
    fun L rep hA => ?_⟩
  · obtain ⟨r₁,e₁⟩ := r L rep hA
    obtain ⟨r₂,e₂⟩ := r' _ r₁ e₁
    rw [replayRecord_append]
    exact ⟨r₂,e₂⟩
  · obtain ⟨r₁,e₁⟩ := lr L rep hA
    obtain ⟨r₂,e₂⟩ := lr' _ r₁ e₁
    rw [replayRecord_append]
    exact ⟨r₂,e₂⟩

/-- The facts with fewer names required empty before and more after. -/
theorem WriterFacts.weaken {ws : WordProgram} {e₀ : ℕ} {A A' B B' : ℕ → Prop} {m m' : Macro}
    {E : List WiringEvent} (h : T.WriterFacts ws e₀ A A' m m' E) (hB : ∀ x, A x → B x) (hB' : ∀ x, B' x → A' x) :
    T.WriterFacts ws e₀ B B' m m' E :=
  ⟨h.old,h.planar,h.based,h.opposite,fun L rep hL => by
    obtain ⟨r,e⟩ := h.replays L rep fun x hx => hL x (hB x hx)
    exact ⟨r,fun x hx => e x (hB' x hx)⟩,fun L rep hL => by
    obtain ⟨r,e⟩ := h.leafReplays L rep fun x hx => hL x (hB x hx)
    exact ⟨r,fun x hx => e x (hB' x hx)⟩⟩

/-- The facts of a step along an equality of the drawing after it. -/
theorem WriterFacts.congr {ws : WordProgram} {e₀ : ℕ} {A A' : ℕ → Prop} {m m' m'' : Macro}
    {E : List WiringEvent} (h : T.WriterFacts ws e₀ A A' m m' E) (e : m' = m'') :
    T.WriterFacts ws e₀ A A' m m'' E := e ▸ h

/-- The facts of a step along an equality of its events. -/
theorem WriterFacts.congrE {ws : WordProgram} {e₀ : ℕ} {A A' : ℕ → Prop} {m m' : Macro}
    {E E' : List WiringEvent} (h : T.WriterFacts ws e₀ A A' m m' E) (e : E = E') :
    T.WriterFacts ws e₀ A A' m m' E' := e ▸ h

variable (T)

/-! ## The steps -/

/-- **The extension of the word program by the empty word.** -/
theorem writerFacts_extendWords (ws : WordProgram) (e₀ : ℕ) (A : ℕ → Prop) (m : Macro) (h : NamesOK m) :
    T.WriterFacts ws e₀ A A m (m.extendWords [.empty]) [] :=
  ⟨⟨_,T.oldSteps_extendWords ws e₀ m⟩,id,fun b => b.extendWords h _,fun o => o.extendWords h _,
    fun _ rep hA => ⟨rep.extendWords h _,hA⟩,fun _ rep hA => ⟨rep.extendWords h _,hA⟩⟩

/-- **The strip on the empty word** writes its new leg and its two wires. -/
theorem writerFacts_insertStrip (ws : WordProgram) (A : ℕ → Prop) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (ra ra' y y' e₀ : ℕ) (others : List ℕ) (X : List MacroVertex) (hn : m.2.2.Perm (copyNode T.L (ra :: others) :: X))
    (wra : macroWord m ra = [(T.L.strand s,false)]) (new : ∀ e ∈ [ra',y,y'], e ∉ m.2.1.map Prod.fst)
    (nd : [ra',y,y'].Nodup) (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) (Ay : A y) (Ay' : A y') :
    T.WriterFacts ws e₀ A A m (T.insertStrip m s ra ra' y y' e₀ others) [] := by
  obtain ⟨-,-,-,-,-,wra',-,-,-⟩ := T.insertStrip_spec m wf s ra ra' y y' e₀ others X hn wra new nd empty helen
  have raIn : ra ∈ m.2.1.map Prod.fst :=
    wf.ports _ (hn.symm.subset List.mem_cons_self) (ra,false) (by simp [copyNode])
  refine ⟨⟨_,T.oldSteps_insertStrip ws m s ra ra' y y' e₀ others helen empty⟩,
    T.insertStrip_isPlanar m wf s ra ra' y y' e₀ others X hn new nd,fun b => b.insertStrip s ra ra' y y' e₀ others raIn
      empty,fun o => T.oldOpposite_insertStrip m o s ra ra' y y' e₀ others
      (List.singleton_sublist.mpr (hn.symm.subset List.mem_cons_self)).subperm
      ⟨_,by rw [wra']; exact List.mem_cons_self,T.strand_notOld s⟩,
    fun _ rep hA => ⟨T.replaysOn_insertStrip m wf s ra ra' y y' e₀ others X hn wra new nd empty helen rep (hA y Ay)
      (hA y' Ay'),hA⟩,
    fun _ rep hA => ⟨T.leafReplaysOn_insertStrip m wf s ra ra' y y' e₀ others X hn wra new nd empty helen rep
      (hA y Ay) (hA y' Ay'),hA⟩⟩

/-- **The contraction of a chain at a COPY node of one leg** writes no name. -/
theorem writerFacts_dropChain (ws : WordProgram) (e₀ : ℕ) (A : ℕ → Prop) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (r₀ : ℕ) (links : List StripLink) (C : MacroVertex) (X : List MacroVertex)
    (hn : m.2.2.Perm ((copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links) ++ (C :: X)))
    (hC : ∀ n ∈ C.2.map Prod.fst, n ∉ chainYs links) (nd : (linkLegs r₀ links ++ chainYs links).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) r₀ links) :
    T.WriterFacts ws e₀ A A m (T.dropChain m s r₀ links) [] :=
  ⟨⟨_,T.oldSteps_dropChain ws e₀ m s r₀ links⟩,T.dropChain_isPlanar m wf s r₀ links C X hn hC nd,
    fun b => OldBased.dropChain b s r₀ links,fun o => T.dropChain_opposite m wf s r₀ links (C :: X) hn nd cw o,
    fun _ rep hA => ⟨ReplaysOn.dropChain rep s r₀ links,hA⟩,fun _ rep hA => ⟨LeafReplaysOn.dropChain rep s r₀ links,hA⟩⟩

/-- **The deletion of a face with two bare corners** writes no name. -/
theorem writerFacts_deleteFace (ws : WordProgram) (e₀ : ℕ) (A : ℕ → Prop) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (ℓA ℓQ h₁ h₂ : ℕ) (ox oy : List ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm (T.deleteFaceNodes s ℓA ℓQ h₁ h₂ ox oy ++ X)) (oxne : ox ≠ []) (oyne : oy ≠ []) :
    T.WriterFacts ws e₀ A A m (T.deleteFace m s ℓA ℓQ h₁ h₂ ox oy) [] :=
  ⟨⟨_,T.oldSteps_deleteFace ws e₀ m s ℓA ℓQ h₁ h₂ ox oy⟩,T.deleteFace_isPlanar m wf s ℓA ℓQ h₁ h₂ ox oy X hn oxne oyne,
    fun b => OldBased.deleteFace b s ℓA ℓQ h₁ h₂ ox oy,fun o => T.oldOpposite_deleteFace m o s ℓA ℓQ h₁ h₂ ox oy
      ((List.sublist_append_left _ _).subperm.trans hn.symm.subperm),
    fun _ rep hA => ⟨rep.replaceRegion_nil _ _ _,hA⟩,fun _ rep hA => ⟨rep.replaceRegion_nil _ _ _,hA⟩⟩

/-- **The deletion of a corner on its own host loop** writes no name. -/
theorem writerFacts_deleteLoop (ws : WordProgram) (e₀ : ℕ) (A : ℕ → Prop) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (ℓA h : ℕ) (ox : List ℕ) (sub : [copyNode T.L (ℓA :: ox),cornerNode (T.L.corner s) ℓA h h].Subperm m.2.2) :
    T.WriterFacts ws e₀ A A m (T.deleteLoop m s ℓA h ox) [] :=
  ⟨⟨_,T.oldSteps_deleteLoop ws e₀ m s ℓA h ox⟩,T.deleteLoop_isPlanar m wf s ℓA h ox sub,
    fun b => OldBased.deleteLoop b s ℓA h ox,fun o => T.oldOpposite_deleteLoop m o s ℓA h ox sub,
    fun _ rep hA => ⟨ReplaysOn.deleteLoop rep s ℓA h ox,hA⟩,fun _ rep hA => ⟨LeafReplaysOn.deleteLoop rep s ℓA h ox,hA⟩⟩

/-- **The deletion of a lone corner with its COPY node** writes no name. -/
theorem writerFacts_deleteLoneCorner (ws : WordProgram) (e₀ : ℕ) (A : ℕ → Prop) (m : Macro) (wf : m.WellFormed)
    (s : Bool) (ℓA h : ℕ) (sub : [copyNode T.L [ℓA],cornerNode (T.L.corner s) ℓA h h].Subperm m.2.2) :
    T.WriterFacts ws e₀ A A m (T.deleteLoneCorner m s ℓA h) [] :=
  ⟨⟨_,T.oldSteps_deleteLoneCorner ws e₀ m s ℓA h⟩,T.deleteLoneCorner_isPlanar m wf s ℓA h sub,
    fun b => OldBased.deleteLoneCorner b s ℓA h,fun o => T.oldOpposite_deleteLoneCorner m o s ℓA h sub,
    fun _ rep hA => ⟨ReplaysOn.deleteLoneCorner rep s ℓA h,hA⟩,
    fun _ rep hA => ⟨LeafReplaysOn.deleteLoneCorner rep s ℓA h,hA⟩⟩

/-- **The contraction of a stem into the host identity** writes no name. -/
theorem writerFacts_mergeStem (ws : WordProgram) (e₀ : ℕ) (A : ℕ → Prop) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (r₀ a b : ℕ) (links : List StripLink) (X : List MacroVertex) (hn : m.2.2.Perm (T.stemRegion s r₀ a b links ++ X))
    (nd : (a :: b :: (linkLegs r₀ links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) r₀ links)
    (wa : macroWord m a = [(T.L.host,false)]) :
    T.WriterFacts ws e₀ A A m
      (m.mergeRegion (T.stemRegion s r₀ a b links) (linkLegs r₀ links) (stemPairs a b links)) [] := by
  refine ⟨⟨_,T.oldSteps_mergeRegion ws e₀ m _ _ _ fun v hv => ?_⟩,mergeStem_isPlanar T m wf s r₀ a b links X hn nd,
    fun bs => bs.mergeRegion _ _ _,fun o => mergeStem_opposite T m wf s r₀ a b links X hn nd cw wa o,
    fun _ rep hA => ⟨rep.mergeRegion _ _ _,hA⟩,fun _ rep hA => ⟨rep.mergeRegion _ _ _,hA⟩⟩
  simp only [stemRegion,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | hv | rfl
  · exact T.physNode_copy _
  · exact T.physNode_linkNodes _ _ _ v hv
  · exact T.physNode_corner _ _ _ _

/-- **The graft of a leaf after the corner of `A`** writes the cut piece `y_m` and the new leg `g`, with a
continuation from `y₁` onto `y_m`. -/
theorem writerFacts_graftAfter (ws : WordProgram) (e₀ : ℕ) (A A' : ℕ → Prop) (m : Macro) (wf : m.WellFormed)
    (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (others : List ℕ)
    (sub : (T.graftAfterOld s f ℓA nA y₁ y₂ hin hmid others).Subperm m.2.2)
    (fin : f.hostIn = hmid) (fout : f.hostOut = hout)
    (nd : (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links))
    (ymNew : ym ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst) (dec : f.decoder ∈ T.decoders f.shore)
    (inM : ∀ x ∈ nA :: ℓA :: y₁ :: linkLegs f.leg f.links, x ∈ m.2.1.map Prod.fst)
    (oldY : ∀ a ∈ macroWord m y₁, a.1 ∈ T.oldLetters)
    (wI : ∀ e ∈ nA :: ℓA :: linkLegs f.leg f.links, ∃ x ∈ macroWord m e, x.1 ∉ T.oldLetters)
    (Aym : A ym) (hA' : ∀ x, A' x → A x ∧ x ≠ ym) :
    T.WriterFacts ws e₀ A A' m
      (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others)
      (slideEvents (fun e => (macroWord m e).length) y₁ ym) := by
  have nd' : (nA :: ℓA :: ym :: (linkLegs f.leg f.links ++ [g])).Nodup :=
    nodup_of_count_le nd fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have legNotOld : ∃ a ∈ macroWord m f.leg, a.1 ∉ T.oldLetters := wI f.leg (by simp [head_mem_linkLegs])
  refine ⟨⟨_,T.oldSteps_graftAfter ws e₀ m s f ℓA nA y₁ y₂ ym hin hmid hout g others dec⟩,
    T.graftAfter_isPlanar m wf s f ℓA nA y₁ y₂ ym hin hmid hout g others sub fin fout nd othersOut ymNew gNew,
    fun b => OldBased.graftAfter b s f ℓA nA y₁ y₂ ym hin hmid hout g others inM,
    fun o => T.graftAfter_opposite m o s f ℓA nA y₁ y₂ ym hin hmid hout g others sub fin fout nd' gNew wI,
    fun L rep hA => ?_,fun L rep hA => ?_⟩
  · obtain ⟨r,-,o,-⟩ := T.replaysOn_graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others nd' inM ymNew gNew oldY
      legNotOld L rep (hA ym Aym)
    exact ⟨r,fun x hx => by rw [o x (hA' x hx).2]; exact hA x (hA' x hx).1⟩
  · obtain ⟨r,-,o,-⟩ := T.leafReplaysOn_graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others nd' inM ymNew gNew
      oldY legNotOld L rep (hA ym Aym)
    exact ⟨r,fun x hx => by rw [o x (hA' x hx).2]; exact hA x (hA' x hx).1⟩

/-- **The graft of a leaf before the corner of `A`** writes the cut piece `y_m` and the new leg `g`, with a
continuation from `y₂` onto `y_m`. -/
theorem writerFacts_graftBefore (ws : WordProgram) (e₀ : ℕ) (A A' : ℕ → Prop) (m : Macro) (wf : m.WellFormed)
    (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (others : List ℕ)
    (sub : (T.graftBeforeOld s f ℓA nA y₁ y₂ hmid hout others).Subperm m.2.2)
    (fin : f.hostIn = hin) (fout : f.hostOut = hmid)
    (nd : (nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links)).Nodup)
    (othersOut : ∀ o ∈ others, o ∉ nA :: ℓA :: y₁ :: y₂ :: ym :: hout :: g :: hin :: hmid :: f.input ::
      (linkLegs f.leg f.links ++ chainYs f.links))
    (ymNew : ym ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst) (dec : f.decoder ∈ T.decoders f.shore)
    (inM : ∀ x ∈ nA :: ℓA :: y₂ :: linkLegs f.leg f.links, x ∈ m.2.1.map Prod.fst)
    (oldY : ∀ a ∈ macroWord m y₂, a.1 ∈ T.oldLetters)
    (wI : ∀ e ∈ nA :: ℓA :: linkLegs f.leg f.links, ∃ x ∈ macroWord m e, x.1 ∉ T.oldLetters)
    (Aym : A ym) (hA' : ∀ x, A' x → A x ∧ x ≠ ym) :
    T.WriterFacts ws e₀ A A' m
      (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others)
      (slideEvents (fun e => (macroWord m e).length) y₂ ym) := by
  have nd' : (nA :: ℓA :: ym :: (linkLegs f.leg f.links ++ [g])).Nodup :=
    nodup_of_count_le nd fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have legNotOld : ∃ a ∈ macroWord m f.leg, a.1 ∉ T.oldLetters := wI f.leg (by simp [head_mem_linkLegs])
  refine ⟨⟨_,T.oldSteps_graftBefore ws e₀ m s f ℓA nA y₁ y₂ ym hin hmid hout g others dec⟩,
    T.graftBefore_isPlanar m wf s f ℓA nA y₁ y₂ ym hin hmid hout g others sub fin fout nd othersOut ymNew gNew,
    fun b => OldBased.graftBefore b s f ℓA nA y₁ y₂ ym hin hmid hout g others inM,
    fun o => T.graftBefore_opposite m o s f ℓA nA y₁ y₂ ym hin hmid hout g others sub fin fout nd' gNew wI,
    fun L rep hA => ?_,fun L rep hA => ?_⟩
  · obtain ⟨r,-,o,-⟩ := T.replaysOn_graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others nd' inM ymNew gNew oldY
      legNotOld L rep (hA ym Aym)
    exact ⟨r,fun x hx => by rw [o x (hA' x hx).2]; exact hA x (hA' x hx).1⟩
  · obtain ⟨r,-,o,-⟩ := T.leafReplaysOn_graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others nd' inM ymNew gNew
      oldY legNotOld L rep (hA ym Aym)
    exact ⟨r,fun x hx => by rw [o x (hA' x hx).2]; exact hA x (hA' x hx).1⟩

/-- **The clearing of an endpoint through its COPY node onto its other legs** (Section 14) writes names of the step
`K`, with its clearing events. -/
theorem writerFacts_clearSide (ws : WordProgram) (A A' : ℕ → Prop) (m : Macro) (wf : m.WellFormed)
    (pre : ∃ more, m.1 = ws ++ more) (t : Bool) (W : GraftSide) (os : List ℕ) (Y : List MacroVertex)
    (base K e₀ : ℕ) (one : os ≠ [])
    (hn : m.2.2.Perm ([copyNode T.L (W.n :: os),stripNode (T.strip t) W.ℓ W.y₁ W.y₂ W.n] ++ Y))
    (nd : (os ++ [W.n,W.ℓ,W.y₁,W.y₂]).Nodup)
    (wℓ : macroWord m W.ℓ = [(T.L.strand t,false)]) (wn : macroWord m W.n = [(T.L.strand t,false)])
    (wO : ∀ o ∈ os, macroWord m o = [(T.L.strand t,false)])
    (wy : macroWord m W.y₂ = macroWord m W.y₁) (oldY : ∀ a ∈ macroWord m W.y₁, a.1 ∈ T.oldLetters)
    (basedY : PathChain T.letterPath 1 (macroWord m W.y₁))
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (AK : ∀ j, A (sweepName base K j)) (hA' : ∀ x, A' x → A x ∧ ∀ j, x ≠ sweepName base K j) :
    T.WriterFacts ws e₀ A A' m
      (T.clearOpt m t W.n [(W.y₁,W.y₂,W.ℓ,false)] (clearChain base K os 0) (sweepName base K 0)
        (chainOut (sweepName base K 0) (clearChain base K os 0)) e₀)
      (clearStepEvents m base K os [(W.y₁,W.y₂,W.ℓ,false)]) := by
  have h := NamesOK.of_wellFormed wf
  have sc := stepChain_clearChain base K os one
  have nIn : ∀ x ∈ [W.n,W.ℓ,W.y₁,W.y₂], x ∈ m.2.1.map Prod.fst := by
    intro x hx
    have hv : stripNode (T.strip t) W.ℓ W.y₁ W.y₂ W.n ∈ m.2.2 :=
      hn.symm.subset (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact wf.ports _ hv (_,false) (by simp [stripNode])
    · exact wf.ports _ hv (_,false) (by simp [stripNode])
    · exact wf.ports _ hv (_,false) (by simp [stripNode])
    · exact wf.ports _ hv (_,true) (by simp [stripNode])
  have ndW : [W.n,W.ℓ,W.y₁,W.y₂].Nodup := (List.nodup_append.mp nd).2.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at ndW
  have oldCross : ∀ e ∈ (chainCross [(W.y₁,W.y₂,W.ℓ,false)]).map Prod.fst, ∀ a ∈ macroWord m e,
      a.1 ∈ T.oldLetters := by
    intro e he a ha
    simp only [chainCross,linkOuter,List.map_cons,List.map_nil,Bool.false_eq_true,↓reduceIte,
      List.mem_cons,List.not_mem_nil,or_false] at he
    subst he
    exact oldY a (by simpa [wy] using ha)
  refine ⟨⟨_,T.oldSteps_clearOpt ws m pre h (lt_of_le_of_lt (Nat.zero_le _) helen) t W.n _ _ _ _ e₀ oldCross⟩,
    T.clearSide_isPlanar m wf t (GraftSide.asSide W) os Y base K e₀ one hn nd wℓ wn wO wy oldY basedY fresh empty
      helen mates,
    fun b => OldBased.clearOpt b h t W.n _ _ _ _ e₀ (nIn _ (by simp)) (by simp [linkLegs])
      (fun e he => by
        simp only [chainCross,linkOuter,List.map_cons,List.map_nil,Bool.false_eq_true,↓reduceIte,
          List.mem_cons,List.not_mem_nil,or_false] at he
        subst he; exact nIn _ (by simp)),
    fun o => T.clearSide_opposite m wf t (GraftSide.asSide W) os Y base K e₀ one hn nd wℓ wn wO wy oldY basedY fresh
      empty helen o,
    fun L rep hA => ?_,fun L rep hA => ?_⟩
  · obtain ⟨r,off⟩ := T.clearSide_replays m wf t (GraftSide.asSide W) os Y base K e₀ one hn nd wℓ wn wy oldY basedY
      fresh L rep fun j => hA _ (AK j)
    have off' : ∀ x, (∀ j, x ≠ sweepName base K j) →
        replayRecord L (clearStepEvents m base K os [(W.y₁,W.y₂,W.ℓ,false)]) x = L x := off
    exact ⟨r,fun x hx => by rw [off' x (hA' x hx).2]; exact hA x (hA' x hx).1⟩
  · obtain ⟨r,off⟩ := T.leafClearSide_replays m wf t (GraftSide.asSide W) os Y base K e₀ one hn nd wℓ wn wy oldY
      basedY fresh L rep fun j => hA _ (AK j)
    have off' : ∀ x, (∀ j, x ≠ sweepName base K j) →
        replayRecord L (clearStepEvents m base K os [(W.y₁,W.y₂,W.ℓ,false)]) x = L x := off
    exact ⟨r,fun x hx => by rw [off' x (hA' x hx).2]; exact hA x (hA' x hx).1⟩

/-- The ribbons of a fringe leaf whose nodes are nodes of a well-formed drawing are ribbons of the drawing. -/
theorem leaf_portNames (m : Macro) (wf : m.WellFormed) (f : FringeLeaf)
    (sub : (FringeLeaf.nodes T f).Subperm m.2.2) :
    ∀ x ∈ f.hostIn :: f.hostOut :: (linkLegs f.leg f.links ++ leafOld f), x ∈ m.2.1.map Prod.fst := by
  intro x hx
  refine m.portList_mem wf sub ((leafNodes_portList T f).symm.subset ?_)
  simp only [List.mem_cons,List.mem_append] at hx ⊢
  tauto

/-- **The corner pass** (Section 14) writes the renamed old ribbons of the passed leaves, the new leg and the
two bundles, with its pass events. -/
theorem writerFacts_passOpt (ws : WordProgram) (A A' : ℕ → Prop) (m : Macro) (wf : m.WellFormed)
    (pre : ∃ more, m.1 = ws ++ more) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (rx : ℕ) (Lx : List StripLink)
    (ax hx bx g B B' e₀ : ℕ) (Y : List MacroVertex)
    (hn : m.2.2.Perm ((cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: fs.flatMap (FringeLeaf.nodes T)) ++ Y))
    (path : HostPath hx fs bx) (ndPath : (hx :: fs.flatMap leafRibbons).Nodup)
    (shapes : ∀ f ∈ fs, T.LeafShape (macroWord m) f)
    (hostsOld : ∀ f ∈ fs, macroWord m f.hostOut = [(T.L.host,false)])
    (whx : macroWord m hx = [(T.L.host,false)])
    (ℓOld : linkEnd rx Lx ∉ hx :: fs.flatMap leafRibbons) (aOld : ax ∉ hx :: fs.flatMap leafRibbons)
    (freshNew : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'], x ∉ m.2.1.map Prod.fst)
    (ndFresh : ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (hx :: pathInternal fs))).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) rx Lx)
    (helen : e₀ < m.1.length)
    (tmp : ℕ → ℕ) (inj : Function.Injective tmp)
    (tmpOut : ∀ j, tmp j ∉ m.2.1.map Prod.fst ∧ tmp j ≠ B ∧ tmp j ≠ B' ∧ ∀ e ∈ fs.flatMap leafOld, tmp j ≠ σ e)
    (AB : A B) (AB' : A B') (Aσ : ∀ e ∈ fs.flatMap leafOld, A (σ e)) (Atmp : ∀ j, A (tmp j))
    (hA' : ∀ x, A' x → A x ∧ x ≠ B ∧ x ≠ B' ∧ x ∉ (fs.flatMap leafOld).map σ ∧ ∀ j, x ≠ tmp j) :
    T.WriterFacts ws e₀ A A' m
      (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀)
      (if fs = [] then [] else passEvents (fun e => (macroWord m e).length) tmp σ fs B B') := by
  have h := NamesOK.of_wellFormed wf
  have subC : (cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: fs.flatMap (FringeLeaf.nodes T)).Subperm m.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have cornerIn : ∀ x ∈ [linkEnd rx Lx,ax,hx], x ∈ m.2.1.map Prod.fst := fun x hx' =>
    m.portList_mem wf subC (by
      simp only [portList,List.flatMap_cons,cornerNode,List.map_cons,List.map_nil,List.mem_append,
        List.mem_cons,List.not_mem_nil,or_false] at hx' ⊢
      tauto)
  have leafSub : ∀ f ∈ fs, (FringeLeaf.nodes T f).Subperm m.2.2 := by
    intro f hf
    have sl : List.Sublist (FringeLeaf.nodes T f) (fs.flatMap (FringeLeaf.nodes T)) := by
      have := List.sublist_flatten_of_mem (List.mem_map_of_mem (f := FringeLeaf.nodes T) hf)
      simpa [List.flatMap_def] using this
    exact sl.subperm.trans ((List.sublist_cons_self _ _).subperm.trans subC)
  have leafIn := fun f hf => T.leaf_portNames m wf f (leafSub f hf)
  have inOld : ∀ e ∈ fs.flatMap leafOld, e ∈ m.2.1.map Prod.fst := fun e he => by
    obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
    exact leafIn f hf e (by simp [he])
  have inI : ∀ e ∈ hx :: pathInternal fs, e ∈ m.2.1.map Prod.fst := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact cornerIn _ (by simp)
    · rcases pathInternal_mem fs he with h' | h'
      · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h'
        exact leafIn f hf _ (by simp)
      · obtain ⟨f,hf,h'⟩ := List.mem_flatMap.mp h'
        exact leafIn f hf _ (by simp [h'])
  have oldOld : ∀ e ∈ fs.flatMap leafOld, ∀ x ∈ macroWord m e, x.1 ∈ T.oldLetters := by
    intro e he x hx'
    obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
    have sh := shapes f hf
    rcases leafOld_names f e he with rfl | ⟨l,hl,rfl | rfl⟩
    · exact sh.oldInput x hx'
    · exact (sh.chain.2 l hl).2.1 x hx'
    · rw [(sh.chain.2 l hl).1] at hx'; exact (sh.chain.2 l hl).2.1 x hx'
  have ndPass : ((fs.flatMap leafOld).map σ ++ [g,B,B']).Nodup :=
    nodup_of_count_le ndFresh fun x => by simp only [List.count_cons,List.count_append,List.count_nil]; omega
  refine ⟨⟨_,T.oldSteps_passOpt ws m pre h (lt_of_le_of_lt (Nat.zero_le _) helen) s σ fs _ ax bx hx g B B' e₀
      (fun f hf => (shapes f hf).member) oldOld⟩,
    T.passOpt_isPlanar m wf s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀ Y hn path ndPath (fun f hf => (shapes f hf).flags)
      ℓOld aOld freshNew ndPass,
    fun b => OldBased.passOpt b h s σ fs _ ax bx hx g B B' e₀ inOld (cornerIn _ (by simp)) inI,
    fun o => T.passOpt_opposite m wf o s σ fs rx Lx ax hx bx g B B' e₀ Y hn path ndPath shapes hostsOld whx freshNew
      ndPass cw,
    fun L rep hA => ?_,fun L rep hA => ?_⟩
  · obtain ⟨r,off⟩ := T.replaysOn_passOpt m h s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀ freshNew ndFresh inI inOld
      (cornerIn _ (by simp)) ⟨_,by rw [cw.1 _ (linkEnd_mem _ _)]; exact List.mem_cons_self,T.strand_notOld s⟩ oldOld
      tmp inj L rep (fun j => hA _ (Atmp j)) (hA _ AB) (hA _ AB') (fun e he => hA _ (Aσ e he)) tmpOut
    refine ⟨r,fun x hx' => ?_⟩
    obtain ⟨a₁,a₂,a₃,a₄,a₅⟩ := hA' x hx'
    rw [off x a₂ a₃ a₄ a₅]
    exact hA x a₁
  · obtain ⟨r,off⟩ := T.leafReplaysOn_passOpt m h s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀ freshNew ndFresh inI
      inOld (cornerIn _ (by simp)) ⟨_,by rw [cw.1 _ (linkEnd_mem _ _)]; exact List.mem_cons_self,T.strand_notOld s⟩
      oldOld tmp inj L rep (fun j => hA _ (Atmp j)) (hA _ AB) (hA _ AB') (fun e he => hA _ (Aσ e he)) tmpOut
    refine ⟨r,fun x hx' => ?_⟩
    obtain ⟨a₁,a₂,a₃,a₄,a₅⟩ := hA' x hx'
    rw [off x a₂ a₃ a₄ a₅]
    exact hA x a₁

/-- **The preparation of an endpoint of degree two** (Section 14): the contraction of its chain and the strip
on the empty word write the three names of the step `K`, with no event. -/
theorem writerFacts_leafPrepare (ws : WordProgram) (A : ℕ → Prop) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (r₀ : ℕ) (La : List StripLink) (C : MacroVertex) (X : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ La) ++ (C :: X)))
    (hC : ∀ n ∈ C.2.map Prod.fst, n ∉ chainYs La)
    (nd : (linkLegs r₀ La ++ La.flatMap fun l => [l.1,l.2.1]).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) r₀ La)
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (A₁ : A (sweepName base K 1)) (A₂ : A (sweepName base K 2)) :
    T.WriterFacts ws e₀ A A m (T.leafPrepare m s r₀ La base K e₀) [] := by
  obtain ⟨nD,keepD,namesD,progD⟩ := T.dropChain_spec m s r₀ La (C :: X) hn
  set mD := T.dropChain m s r₀ La with hmD
  have wfD : mD.WellFormed := T.dropChain_wellFormed m wf s r₀ La (C :: X) hn nd
  set ℓ := linkEnd r₀ La with hℓ
  have split := linkLegs_dropLast_end r₀ La
  have ndL : (linkLegs r₀ La).Nodup := (List.nodup_append.mp nd).1
  have ℓI : ℓ ∉ (linkLegs r₀ La).dropLast := by
    intro h
    rw [split] at ndL
    exact (List.nodup_append.mp ndL).2.2 ℓ h ℓ (List.mem_singleton_self _) rfl
  have sndY : ∀ x ∈ (chainPairs La).map Prod.snd, x ∈ La.flatMap fun l => [l.1,l.2.1] := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
    exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩
  have ℓS : ℓ ∉ (chainPairs La).map Prod.snd := fun h =>
    (List.nodup_append.mp nd).2.2 ℓ (linkEnd_mem r₀ La) ℓ (sndY ℓ h) rfl
  have sub : (copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ La).Subperm m.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have ℓIn : ℓ ∈ m.2.1.map Prod.fst :=
    m.portList_mem wf sub ((T.oneLegChain_portList s r₀ La).symm.subset (by simp [hℓ]))
  have kℓ := keepD ℓ ℓIn ℓI ℓS
  have wℓ : macroWord m ℓ = [(T.L.strand s,false)] := cw.1 ℓ (linkEnd_mem r₀ La)
  have newK : ∀ j, sweepName base K j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base K fresh
  have newD : ∀ x ∈ [sweepName base K 0,sweepName base K 1,sweepName base K 2], x ∉ mD.2.1.map Prod.fst := by
    intro x hx h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact newK _ (namesD _ h)
  have ndN : [sweepName base K 0,sweepName base K 1,sweepName base K 2].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
      not_false_eq_true]
    refine ⟨⟨fun h => ?_,fun h => ?_⟩,fun h => ?_⟩ <;> have := (sweepName_injective base h).2 <;> omega
  have hnD : mD.2.2.Perm (copyNode T.L (ℓ :: []) :: (C :: X).map (renameNode (mergeRename (chainPairs La)))) :=
    nD.trans List.perm_append_comm
  have emD : mD.1.word e₀ = [] := by rw [progD]; exact empty
  have lnD : e₀ < mD.1.length := by rw [progD]; exact helen
  have F₁ := T.writerFacts_dropChain ws e₀ A m wf s r₀ La C X hn hC nd cw
  have F₂ := T.writerFacts_insertStrip ws A mD wfD s ℓ (sweepName base K 0) (sweepName base K 1) (sweepName base K 2)
    e₀ [] _ hnD (by rw [kℓ.2]; exact wℓ) newD ndN emD lnD A₁ A₂
  exact F₁.trans F₂

end ReplayTable

end SymPlGH.Record.Direct
