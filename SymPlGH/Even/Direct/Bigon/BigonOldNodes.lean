module

public import SymPlGH.Even.Direct.OldSteps
public import SymPlGH.Even.Direct.Bigon.BigonTag1State

/-!
# The old nodes through the writer of the black bigon move

See Section 14. The non-physical nodes of
a written state are its old nodes (`nonPhys_written`; a node of the record is not physical, `physNode_of_recordNode`).
Every step of the writer of tag 1 keeps the non-physical nodes, renamed by the renaming of the step, in front and adds
grouping junctions on the new empty word of the move (`ReplayTable.AddsJunctions`): the preparation without renaming
(`addsJunctions_tag1Prepare`), the sweep with the renaming `sweepTrackName` (`addsJunctions_sweep`), the closing of the
face, and the two merges with their renamings (`addsJunctions_tag1Write`). The renaming of the whole writer fixes every
name of the drawing before the move other than the host ribbon written by the bare corner at `x`, which no old node
touches, so the old nodes pass the writer unchanged: the non-physical nodes of the written drawing are the old nodes
followed by grouping junctions on the new empty word (`tag1Write_oldNodes`). Every port of an old node keeps its name
and its word (`tag1Write_oldWord`): the old nodes are among the other nodes of the sweep, which carries them, and no
step rewrites a ribbon of old letters (`tag1Prepare_oldWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The non-physical nodes of `m'` are those of `m`, renamed by `σ`, followed by grouping junctions on the empty
word `e₀`.** -/
def AddsJunctions (e₀ : ℕ) (σ : ℕ → ℕ) (m m' : Macro) : Prop :=
  ∃ J : List MacroVertex, T.nonPhys m'.2.2 = (T.nonPhys m.2.2).map (renameNode σ) ++ J ∧
    ∀ v ∈ J, ∃ w, v.1 = .inr (junctionRecipe e₀ w)

/-- Adding junctions composes along two steps, with the composed renaming. -/
theorem AddsJunctions.trans {e₀ : ℕ} {σ σ' : ℕ → ℕ} {m m' m'' : Macro} (h : T.AddsJunctions e₀ σ m m')
    (h' : T.AddsJunctions e₀ σ' m' m'') : T.AddsJunctions e₀ (σ' ∘ σ) m m'' := by
  obtain ⟨J,e,hJ⟩ := h
  obtain ⟨J',e',hJ'⟩ := h'
  refine ⟨J.map (renameNode σ') ++ J',?_,fun v hv => ?_⟩
  · rw [e',e,List.map_append,List.map_map,List.append_assoc]
    congr 1
    exact List.map_congr_left fun v _ => renameNode_renameNode σ σ' v
  · rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      exact hJ u hu
    · exact hJ' v hv

/-- Adding junctions without renaming composes along two steps. -/
theorem AddsJunctions.trans_id {e₀ : ℕ} {m m' m'' : Macro} (h : T.AddsJunctions e₀ (fun x => x) m m')
    (h' : T.AddsJunctions e₀ (fun x => x) m' m'') : T.AddsJunctions e₀ (fun x => x) m m'' :=
  h.trans T h'

/-- A step whose new non-physical nodes are junctions from `e₀` adds junctions. -/
theorem AddsJunctions.of_eq {e₀ : ℕ} {m m' : Macro} (J : List MacroVertex) (e : T.nonPhys m'.2.2 = T.nonPhys m.2.2 ++ J)
    (hJ : ∀ v ∈ J, ∃ w, v.1 = .inr (junctionRecipe e₀ w)) : T.AddsJunctions e₀ (fun x => x) m m' :=
  ⟨J,by rw [e,map_renameNode_id],hJ⟩

/-- A renaming step adds junctions. -/
theorem AddsJunctions.of_rename {e₀ : ℕ} {σ : ℕ → ℕ} {m m' : Macro}
    (e : T.nonPhys m'.2.2 = (T.nonPhys m.2.2).map (renameNode σ)) : T.AddsJunctions e₀ σ m m' :=
  ⟨[],by rw [e,List.append_nil],fun _ hv => absurd hv List.not_mem_nil⟩

/-! ## The grouping junctions of the steps -/

/-- The strip junctions are junction recipes from `e₀`. -/
theorem junctions_stripJ (e₀ y y' : ℕ) : ∀ v ∈ stripJ e₀ y y', ∃ w, v.1 = .inr (junctionRecipe e₀ w) := by
  intro v hv
  simp only [stripJ,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl
  · exact ⟨e₀,rfl⟩
  · exact ⟨e₀,rfl⟩

/-- The non-physical nodes of a clearing are junction recipes from `e₀`. -/
theorem junctions_clearExtra (m : Macro) (s : Bool) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ))
    (B B' e₀ : ℕ) : ∀ v ∈ T.nonPhys (T.clearExtra m s links ts B B' e₀), ∃ w, v.1 = .inr (junctionRecipe e₀ w) := by
  intro v hv
  obtain ⟨hv,np⟩ := List.mem_filter.mp hv
  unfold clearExtra at hv
  split_ifs at hv with hl
  · exact absurd hv List.not_mem_nil
  · rcases List.mem_append.mp hv with hv | hv
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩
    · have := T.physNode_stripChain s _ _ v hv
      simp [this] at np

/-- The non-physical nodes of a pass are junction recipes from `e₀`. -/
theorem junctions_passExtra (m : Macro) (σ : ℕ → ℕ) (fs : List FringeLeaf) (a h B B' e₀ : ℕ)
    (dec : ∀ f ∈ fs, f.decoder ∈ T.decoders f.shore) :
    ∀ v ∈ T.nonPhys (T.passExtra m σ fs a h B B' e₀), ∃ w, v.1 = .inr (junctionRecipe e₀ w) := by
  intro v hv
  obtain ⟨hv,np⟩ := List.mem_filter.mp hv
  unfold passExtra at hv
  split_ifs at hv with hf
  · exact absurd hv List.not_mem_nil
  · rcases List.mem_append.mp hv with hv | hv
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩
    · have leaves : ∀ v ∈ (shiftPath a h (fs.map (renameLeaf σ))).flatMap (FringeLeaf.nodes T),
          T.physNode v = true := by
        refine T.physNode_path _ ?_
        intro g' hg'
        obtain ⟨g₀,hg₀,eg⟩ := shift_mem σ h fs a g' hg'
        have := dec g₀ hg₀
        rw [eg]; simpa [renameLeaf] using this
      have := leaves v hv
      simp [this] at np

/-! ## The steps of the writer -/

/-- Extending the words adds junctions without renaming. -/
theorem addsJunctions_extendWords (e₀ : ℕ) (m : Macro) (more : WordProgram) :
    T.AddsJunctions e₀ (fun x => x) m (m.extendWords more) :=
  AddsJunctions.of_eq T [] (List.append_nil _).symm fun _ hv => absurd hv List.not_mem_nil

/-- Inserting a host copy adds junctions without renaming. -/
theorem addsJunctions_insertHostCopy (e₀ : ℕ) (m : Macro) (s : Bool) (r bin bout u : ℕ) :
    T.AddsJunctions e₀ (fun x => x) m (T.insertHostCopy m (T.L.corner s) r bin bout u) :=
  AddsJunctions.of_eq T [] (by rw [T.nonPhys_insertHostCopy,List.append_nil]) fun _ hv => absurd hv List.not_mem_nil

/-- Permuting a copy adds junctions without renaming. -/
theorem addsJunctions_permCopy (e₀ : ℕ) (m : Macro) (l l' : List ℕ) :
    T.AddsJunctions e₀ (fun x => x) m (T.permCopy m l l') :=
  AddsJunctions.of_eq T [] (by rw [T.nonPhys_permCopy,List.append_nil]) fun _ hv => absurd hv List.not_mem_nil

/-- The optional pass adds junctions without renaming. -/
theorem addsJunctions_passOpt (m : Macro) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h g B B' e₀ : ℕ)
    (dec : ∀ f ∈ fs, f.decoder ∈ T.decoders f.shore) :
    T.AddsJunctions e₀ (fun x => x) m (T.passOpt m s σ fs ℓ a b h g B B' e₀) :=
  AddsJunctions.of_eq T _ (T.nonPhys_passOpt m s σ fs ℓ a b h g B B' e₀ dec)
    (T.junctions_passExtra m σ fs a h B B' e₀ dec)

/-- Side step `A` adds junctions without renaming. -/
theorem addsJunctions_sideA (m : Macro) (t : Bool) (ra : ℕ) (others : List ℕ) (La : List StripLink)
    (base K e₀ : ℕ) : T.AddsJunctions e₀ (fun x => x) m (T.sideA m t ra others La base K e₀) := by
  refine AddsJunctions.of_eq T _ (by rw [T.nonPhys_sideA,List.append_assoc]) fun v hv => ?_
  rcases List.mem_append.mp hv with hv | hv
  · exact junctions_stripJ e₀ _ _ v hv
  · exact T.junctions_clearExtra _ _ _ _ _ _ _ v hv

/-- Side step `BX` adds junctions without renaming. -/
theorem addsJunctions_sideBX (m : Macro) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink) (base K e₀ : ℕ) :
    T.AddsJunctions e₀ (fun x => x) m (T.sideBX m t ℓ f rest L base K e₀) :=
  AddsJunctions.of_eq T _ (T.nonPhys_sideBX m t ℓ f rest L base K e₀) (T.junctions_clearExtra _ _ _ _ _ _ _)

/-- Side step `BY` adds junctions without renaming. -/
theorem addsJunctions_sideBY (m : Macro) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink) (base K e₀ : ℕ) :
    T.AddsJunctions e₀ (fun x => x) m (T.sideBY m t ℓ f rest L base K e₀) :=
  AddsJunctions.of_eq T _ (T.nonPhys_sideBY m t ℓ f rest L base K e₀) (T.junctions_clearExtra _ _ _ _ _ _ _)

/-- Closing a face adds junctions without renaming. -/
theorem addsJunctions_closeFace (m : Macro) (s : Bool) (U V : SlideSide) (uIn w base k e₀ : ℕ) :
    T.AddsJunctions e₀ (fun x => x) m (T.closeFace m s U V uIn w base k e₀) := by
  refine AddsJunctions.of_eq T _ (by rw [T.nonPhys_closeFace,List.append_assoc]) fun v hv => ?_
  rcases List.mem_append.mp hv with hv | hv
  · exact T.junctions_clearExtra _ _ _ _ _ _ _ v hv
  · exact T.junctions_clearExtra _ _ _ _ _ _ _ v hv

/-- Merging a region of physical nodes adds junctions with the merge renaming. -/
theorem addsJunctions_mergeRegion (e₀ : ℕ) (m : Macro) (R : List MacroVertex) (I : List ℕ) (pairs : List (ℕ × ℕ))
    (hR : ∀ v ∈ R, T.physNode v = true) : T.AddsJunctions e₀ (mergeRename pairs) m (m.mergeRegion R I pairs) :=
  AddsJunctions.of_rename T (T.nonPhys_mergeRegion m R I pairs hR)

/-- Writing a junction after a strip adds junctions without renaming. -/
theorem addsJunctions_junctionAfter (m : Macro) (s : Bool) (legIn yIn y legOut yo e₀ : ℕ) :
    T.AddsJunctions e₀ (fun x => x) m (m.junctionAfter (T.strip s) legIn yIn y legOut yo e₀) :=
  AddsJunctions.of_eq T _ (T.nonPhys_junctionAfter m s legIn yIn y legOut yo e₀) fun v hv => by
    rw [List.mem_singleton.mp hv]; exact ⟨_,rfl⟩

/-- **The preparation of the black bigon move keeps the non-physical nodes** and adds grouping junctions on the new
empty word. -/
theorem addsJunctions_tag1Prepare (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ)
    (dec : ∀ f ∈ fringe d, f.decoder ∈ T.decoders f.shore) :
    T.AddsJunctions m.1.length (fun x => x) m (T.tag1Prepare M hostIn legs root stem fringe d b m) := by
  unfold tag1Prepare
  dsimp only
  refine AddsJunctions.trans_id T ?_ (T.addsJunctions_sideBY _ _ _ _ _ _ _ _ _)
  refine AddsJunctions.trans_id T ?_ (T.addsJunctions_sideA _ _ _ _ _ _ _ _)
  refine AddsJunctions.trans_id T ?_ (T.addsJunctions_sideBX _ _ _ _ _ _ _ _ _)
  refine AddsJunctions.trans_id T ?_ (T.addsJunctions_sideA _ _ _ _ _ _ _ _)
  refine AddsJunctions.trans_id T ?_ (T.addsJunctions_passOpt _ _ _ _ _ _ _ _ _ _ _ _ dec)
  refine AddsJunctions.trans_id T ?_ (T.addsJunctions_permCopy _ _ _ _)
  refine AddsJunctions.trans_id T ?_ (T.addsJunctions_permCopy _ _ _ _)
  refine AddsJunctions.trans_id T ?_ (T.addsJunctions_insertHostCopy _ _ _ _ _ _ _)
  refine AddsJunctions.trans_id T ?_ (T.addsJunctions_insertHostCopy _ _ _ _ _ _ _)
  exact T.addsJunctions_extendWords _ _ _

/-- **The sweep keeps the non-physical nodes renamed by `sweepTrackName`** and adds grouping junctions on the empty
word `e₀`. -/
theorem addsJunctions_sweep (s : Bool) (base e₀ : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro)
    (U V : SlideSide) (uIn vIn : ℕ), (∀ f ∈ fs, f.decoder ∈ T.decoders f.shore) →
    T.AddsJunctions e₀ (sweepTrackName s base n k fs U V) m (T.sweep s base e₀ n k fs m U V uIn vIn) := by
  intro n
  induction n with
  | zero =>
      intro k fs m U V uIn vIn _
      exact AddsJunctions.of_eq T [] (List.append_nil _).symm fun _ hv => absurd hv List.not_mem_nil
  | succ n ih =>
      intro k fs m U V uIn vIn dec
      rcases fs with _ | ⟨f,rest⟩
      · exact AddsJunctions.of_eq T [] (List.append_nil _).symm fun _ hv => absurd hv List.not_mem_nil
      have decf : f.decoder ∈ T.decoders f.shore := dec f List.mem_cons_self
      have decr : ∀ g ∈ rest, g.decoder ∈ T.decoders g.shore := fun g hg => dec g (List.mem_cons_of_mem _ hg)
      by_cases hf : f.shore = s
      · have eσ : sweepTrackName s base (n+1) k (f :: rest) U V =
            sweepTrackName s base n (k+1) rest { U with y₁ := sweepName base k 0 } V ∘
              Equiv.swap (sweepName base k 1) U.bin := by
          funext x; simp only [sweepTrackName,hf,↓reduceIte,Function.comp_apply]
        have es : T.sweep s base e₀ (n+1) k (f :: rest) m U V uIn vIn = T.sweep s base e₀ n (k+1) rest
            (T.slideAfterJ m s f U uIn base k e₀) { U with y₁ := sweepName base k 0 } V uIn vIn :=
          T.sweep_after s base e₀ n k f rest m U V uIn vIn hf
        have h₁ : T.AddsJunctions e₀ (Equiv.swap (sweepName base k 1) U.bin) m (T.slideAfterJ m s f U uIn base k e₀) :=
          (AddsJunctions.of_rename T (T.nonPhys_slideAfterPlane m s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn
            f.hostIn f.hostOut U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others decf)).trans T
            (T.addsJunctions_junctionAfter _ _ _ _ _ _ _ _)
        have h₂ := ih (k+1) rest (T.slideAfterJ m s f U uIn base k e₀)
            { U with y₁ := sweepName base k 0 } V uIn vIn decr
        rw [eσ,es]
        exact h₁.trans T h₂
      · set σ₀ : ℕ → ℕ := sweepPassName base k rest with hσ₀
        set m₁ := T.passOpt m (!s) σ₀ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3)
          (sweepName base k 4) (sweepName base k 5) e₀ with hm₁
        set f' := passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn with hf'
        set m₂ := T.slideBeforeJ m₁ s f' V uIn vIn base k e₀ with hm₂
        set fs' := shiftPath f.hostIn f.hostOut (rest.map (renameLeaf σ₀)) with hfs'
        have eσ : sweepTrackName s base (n+1) k (f :: rest) U V =
            sweepTrackName s base n (k+2) fs' U { V with y₂ := sweepName base (k+1) 0 } ∘
              Equiv.swap (sweepName base (k+1) 1) V.bout := by
          funext x; simp only [sweepTrackName,hf,↓reduceIte,Function.comp_apply]; rfl
        have es : T.sweep s base e₀ (n+1) k (f :: rest) m U V uIn vIn =
            T.sweep s base e₀ n (k+2) fs' m₂ U { V with y₂ := sweepName base (k+1) 0 } uIn f'.hostIn :=
          T.sweep_pass s base e₀ n k f rest m U V uIn vIn hf
        have decs : ∀ g ∈ fs', g.decoder ∈ T.decoders g.shore := by
          intro g hg
          obtain ⟨g₀,hg₀,eg⟩ := shift_mem _ _ rest _ g hg
          have := decr g₀ hg₀
          rw [eg]; simpa [renameLeaf] using this
        have decf' : f'.decoder ∈ T.decoders f'.shore := decf
        have h₁ : T.AddsJunctions e₀ (fun x => x) m m₁ :=
          T.addsJunctions_passOpt m (!s) σ₀ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3)
            (sweepName base k 4) (sweepName base k 5) e₀ decr
        have h₂ : T.AddsJunctions e₀ (Equiv.swap (sweepName base (k+1) 1) V.bout) m₁ m₂ :=
          (AddsJunctions.of_rename T (T.nonPhys_slideBeforePlane m₁ (!s) f' V.ℓ V.n V.r V.y₁ V.y₂
            (sweepName base (k+1) 0) f'.hostIn vIn uIn V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2)
            V.others decf')).trans T (T.addsJunctions_junctionAfter _ _ _ _ _ _ _ _)
        have h₃ := ih (k+2) fs' m₂ U { V with y₂ := sweepName base (k+1) 0 } uIn f'.hostIn decs
        rw [eσ,es]
        exact (h₁.trans T h₂).trans T h₃

/-- The fringe leaves of the interval of the sweep have decoders of their shores. -/
theorem tag1Interval_decoders (M : LiveMap) (hostIn : ℕ → ℕ) (fringe : ℕ → List FringeLeaf) (d b : ℕ)
    (decD : ∀ f ∈ fringe d, f.decoder ∈ T.decoders f.shore)
    (decE : ∀ f ∈ fringe (M.face d), f.decoder ∈ T.decoders f.shore) :
    ∀ f ∈ tag1Interval M hostIn fringe d b, f.decoder ∈ T.decoders f.shore := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact decE f hf
  · obtain ⟨g₀,hg₀,eg⟩ := shift_mem _ _ (fringe d) _ f hf
    have := decD g₀ hg₀
    rw [eg]; simpa [renameLeaf] using this

/-- **The writer of the black bigon move keeps the non-physical nodes** (for Lemma 14.13), renamed by a
renaming that fixes every name below the base other than the host ribbon written by the bare corner `bx`, and adds
grouping junctions on the new empty word. -/
theorem addsJunctions_tag1Write (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ)
    (decD : ∀ f ∈ fringe d, f.decoder ∈ T.decoders f.shore)
    (decE : ∀ f ∈ fringe (M.face d), f.decoder ∈ T.decoders f.shore) :
    ∃ ρ : ℕ → ℕ, (∀ x, x < b → x ≠ hostName (M.name (M.rotBefore (M.pair (M.face d)))) → ρ x = x) ∧
      T.AddsJunctions m.1.length ρ m (T.tag1Write M hostIn legs root stem fringe d b m) := by
  have decI := T.tag1Interval_decoders M hostIn fringe d b decD decE
  set se := M.shore (M.face d) with hse
  set U := tag1SideY M legs root stem d b with hU
  set V := tag1SideX M legs root stem fringe d b with hV
  set fs := tag1Interval M hostIn fringe d b with hfs
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set n := fs.length with hn
  set m₈ := T.tag1Prepare M hostIn legs root stem fringe d b m with hm₈
  set E := sweepEnd se b n 8 fs U V (hostName (M.name (M.face d))) vIn with hE
  set mS := T.sweep se b m.1.length n 8 fs m₈ U V (hostIn (M.face d)) vIn with hmS
  set mC := T.closeFace mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length with hmC
  set τ := sweepTrackName se b n 8 fs U V with hτ
  set ax := ((sweepTrack se b n 8 fs U V (copyNode T.L [hostIn (M.rotBefore (M.pair (M.face d))),
    sweepName b 0 3])).2.headD (0,false)).1 with hax
  set cy := sweepTrack se b n 8 fs U V (copyNode T.L [hostIn (M.rot (M.rot (M.face d))),sweepName b 0 4])
    with hcy
  set ay := (cy.2.headD (0,false)).1 with hay
  set ay' := ((cy.2.drop 1).headD (0,false)).1 with hay'
  set m₁ := mC.mergeRegion [copyNode T.L [ax,sweepName b 0 3]] [] [(ax,sweepName b 0 3)] with hm₁
  have hw : T.tag1Write M hostIn legs root stem fringe d b m =
      m₁.mergeRegion [copyNode T.L [ay,ay']] [] [(ay,ay')] := rfl
  have physCopy : ∀ (a u : ℕ), ∀ v ∈ [copyNode T.L [a,u]], T.physNode v = true := fun a u v hv => by
    rw [List.mem_singleton.mp hv]; exact T.physNode_copy _
  have hP : T.AddsJunctions m.1.length (fun x => x) m m₈ :=
    T.addsJunctions_tag1Prepare M m hostIn legs root stem fringe d b decD
  have hS : T.AddsJunctions m.1.length τ m₈ mS :=
    T.addsJunctions_sweep se b m.1.length n 8 fs m₈ U V (hostIn (M.face d)) vIn decI
  have hC : T.AddsJunctions m.1.length (fun x => x) mS mC :=
    T.addsJunctions_closeFace mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length
  have hM₁ : T.AddsJunctions m.1.length (mergeRename [(ax,sweepName b 0 3)]) mC m₁ :=
    T.addsJunctions_mergeRegion m.1.length mC _ [] _ (physCopy _ _)
  have hM₂ := T.addsJunctions_mergeRegion m.1.length m₁ [copyNode T.L [ay,ay']] [] [(ay,ay')] (physCopy _ _)
  have hay'τ : ay' = τ (sweepName b 0 4) := by
    show ((cy.2.drop 1).headD (0,false)).1 = _
    rw [hcy,sweepTrack_eq,renameNode_copyNode_two]; rfl
  rw [hw]
  refine ⟨_,fun x hx h₁ => ?_,(((hP.trans T hS).trans T hC).trans T hM₁).trans T hM₂⟩
  have below : ∀ k j, x ≠ sweepName b k j := fun k j e => by have := sweepName_ge b k j; omega
  have fx : τ x = x := sweepTrackName_fix se b n 8 fs U V x (fun k' _ => below k' 1) (below 0 4) h₁
  have xay' : x ≠ ay' := fun e => below 0 4 (sweepTrackName_injective se b n 8 fs U V
    (fx.trans (e.trans hay'τ)))
  simp only [Function.comp_apply]
  rw [fx,mergeRename_single_ne _ _ x (below 0 3),mergeRename_single_ne _ _ x xay']

/-! ## The old nodes of a written state -/

/-- The side nodes are physical. -/
theorem physNode_sideNodes (s : Bool) (U : SlideSide) (cin cout : ℕ) :
    ∀ v ∈ T.sideNodes s U cin cout, T.physNode v = true := by
  intro v hv
  simp only [sideNodes,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact T.physNode_copy _
  · exact T.physNode_strip _ _ _ _ _
  · exact T.physNode_corner _ _ _ _
  · exact T.physNode_corner _ _ _ _

/-- The side nodes on the `V` side are physical. -/
theorem physNode_sideNodesV (s : Bool) (V : SlideSide) (cin cout : ℕ) :
    ∀ v ∈ T.sideNodesV s V cin cout, T.physNode v = true := by
  intro v hv
  simp only [sideNodesV,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact T.physNode_copy _
  · exact T.physNode_strip _ _ _ _ _
  · exact T.physNode_corner _ _ _ _
  · exact T.physNode_corner _ _ _ _

/-- **A node of the record is not physical** (an old coupon is none of COPY, the corners, the strips and the
decoders; an owner carries a recipe). -/
theorem physNode_of_recordNode {m : Macro} {v : MacroVertex} (h : T.RecordNode m v) : T.physNode v = false := by
  rcases h with ⟨l,hl,e⟩ | ⟨recipe,e,-⟩
  · have h1 : l ≠ T.L.copy := fun h => T.physicalLabels.1 (h ▸ hl)
    have h2 : l ≠ T.L.cornerP := fun h => T.physicalLabels.2.1 (h ▸ hl)
    have h3 : l ≠ T.L.cornerQ := fun h => T.physicalLabels.2.2 (h ▸ hl)
    have h4 : l ≠ T.strip false := fun h => (T.stripDistinct.2 false).2.2.2 (h ▸ hl)
    have h5 : l ≠ T.strip true := fun h => (T.stripDistinct.2 true).2.2.2 (h ▸ hl)
    have h6 : l ∉ T.decoders false := fun h => (T.decodersApart false l h).1 hl
    have h7 : l ∉ T.decoders true := fun h => (T.decodersApart true l h).1 hl
    simp [physNode,e,physicalLabel,h1,h2,h3,h4,h5,h6,h7]
  · simp [physNode,e]

/-- **The non-physical nodes of a written state are its old nodes** (for Lemma 14.13), when no old node is physical: the
corners, the COPY nodes, the strips and the fringe leaves are physical. -/
theorem nonPhys_written {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (oldNP : ∀ v ∈ old, T.physNode v = false) :
    (T.nonPhys m.2.2).Perm old := by
  have corners : ∀ v ∈ M.corners T.L hostIn, T.physNode v = true := by
    intro v hv
    obtain ⟨i,-,rfl⟩ := List.mem_map.mp hv
    exact T.physNode_corner (M.shore i) _ _ _
  have copies : ∀ v ∈ M.copies T.L legs, T.physNode v = true := by
    intro v hv
    obtain ⟨c,-,rfl⟩ := List.mem_map.mp hv
    exact T.physNode_copy _
  have phys : ∀ v ∈ physical, T.physNode v = true := by
    intro v hv
    obtain ⟨i,hi,hv⟩ := List.mem_flatMap.mp (W.phys.subset hv)
    rcases List.mem_append.mp hv with hv | hv
    · exact T.physNode_linkNodes _ _ _ v hv
    · obtain ⟨f,hf,hv⟩ := List.mem_flatMap.mp hv
      exact T.physNode_leaf f (W.leaves i hi f hf).1 v hv
  have e : T.nonPhys (M.corners T.L hostIn ++ M.copies T.L legs ++ ([] : List (List ℕ)).map (copyNode T.L) ++
      physical ++ old) = old := by
    rw [T.nonPhys_append,T.nonPhys_append,T.nonPhys_append,T.nonPhys_append,T.nonPhys_of_phys _ corners,
      T.nonPhys_of_phys _ copies,T.nonPhys_of_phys _ phys]
    simp only [List.map_nil,T.nonPhys_nil,List.nil_append,List.append_nil]
    exact List.filter_eq_self.mpr fun v hv => by simp [oldNP v hv]
  rw [← e]
  exact W.nodes.filter _

/-- **A ribbon of old letters keeps its name and its word through the preparation** of the black bigon move
(Lemma 14.9): it is none of the host ribbons of the passed path, nor a leg of the four stems. -/
theorem tag1Prepare_oldWord (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    ∀ x ∈ m.2.1.map Prod.fst, (∀ a ∈ macroWord m x, a.1 ∈ T.oldLetters) →
      x ∈ (T.tag1Prepare M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag1Prepare M hostIn legs root stem fringe d b m) x = macroWord m x := by
  intro x hx xOld
  obtain ⟨nd4,inB,vbx,vby,vde,fe,se',sbx,sby,vx,vy⟩ :=
      blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have byB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have notPhys : ∀ y l, macroWord m y = [(l,false)] → l ∉ T.oldLetters → x ≠ y := fun y l hy hl e =>
    hl (xOld (l,false) (by rw [e,hy]; exact List.mem_singleton_self _))
  have strandOld : ∀ s : Bool, T.L.strand s ∉ T.oldLetters := by
    intro s; cases s
    · exact T.physicalLetters.1
    · exact T.physicalLetters.2.1
  have notLeg : ∀ i ∈ M.blackDarts, x ∉ linkLegs (root i) (stem i) := fun i hi h =>
    notPhys x _ ((W.chains i hi).1 x h) (strandOld _) rfl
  have notHost : x ≠ hostName (M.name d) := notPhys _ _ (W.hostWord d dB) T.physicalLetters.2.2
  have notPath : x ∉ pathInternal (fringe d) := fun h => by
    rcases pathInternal_mem (fringe d) h with h | h
    · obtain ⟨f,hf,e⟩ := List.mem_map.mp h
      exact notPhys _ _ (W.hostOutWord d dB f hf) T.physicalLetters.2.2 e.symm
    · obtain ⟨f,hf,h⟩ := List.mem_flatMap.mp h
      obtain ⟨-,-,cw,-,-⟩ := W.leaves d dB f hf
      exact notPhys x _ (cw.1 x h) (strandOld _) rfl
  have lt := hb x hx
  have notS : ∀ k j, x ≠ sweepName b k j := fun k j h => by have := sweepName_ge b k j; omega
  have P := T.tag1_passStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have Kf := T.tag1Prepare_keep M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  dsimp only at P Kf
  obtain ⟨-,-,-,keep₄,-,-,-,-,-,-,-,-,-⟩ := P
  have k₄ := keep₄ x hx (fun h => by
    rcases List.mem_cons.mp h with h | h
    · exact notHost h
    · exact notPath h)
  have k₈ := Kf x k₄.1 (fun h => by
      rcases List.mem_append.mp h with h | h
      · exact notLeg d dB h
      · rcases List.mem_cons.mp h with h | h
        · exact notS 2 1 h
        · exact notLeg _ bxB h) (fun h => by
      rcases List.mem_append.mp h with h | h
      · exact notLeg _ eB h
      · rcases List.mem_cons.mp h with h | h
        · exact notS 5 _ h
        · exact notLeg _ byB h)
  exact ⟨k₈.1,k₈.2.trans k₄.2⟩

/-- **The old nodes pass the writer of the black bigon move** (for Lemma 14.13): when no old node is
physical and the old nodes touch ribbons of old letters only, the non-physical nodes of the written drawing are the old
nodes followed by grouping junctions on the new empty word. -/
theorem tag1Write_oldNodes (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    ∃ J : List MacroVertex, (T.nonPhys (T.tag1Write M hostIn legs root stem fringe d b m).2.2).Perm (old ++ J) ∧
      ∀ v ∈ J, ∃ w, v.1 = .inr (junctionRecipe m.1.length w) := by
  obtain ⟨nd4,inB,vbx,vby,vde,fe,se',sbx,sby,vx,vy⟩ :=
      blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨ρ,fix,J,e,hJ⟩ := T.addsJunctions_tag1Write M m hostIn legs root stem fringe d b
    (fun f hf => (W.leaves d dB f hf).1) (fun f hf => (W.leaves _ eB f hf).1)
  have pm := T.nonPhys_written W oldNP
  have notHost : ∀ u ∈ old, ∀ p ∈ u.2, ∀ i ∈ M.blackDarts, p.1 ≠ hostName (M.name i) := fun u hu p hp i hi e =>
    T.physicalLetters.2.2 (oldPorts u hu p hp (T.L.host,false)
        (by rw [e,W.hostWord i hi]; exact List.mem_singleton_self _))
  have fixOld : ∀ u ∈ T.nonPhys m.2.2, renameNode ρ u = u := by
    intro u hu
    have hu' : u ∈ old := pm.subset hu
    have um : u ∈ m.2.2 := (List.mem_filter.mp hu).1
    exact renameNode_eq_self ρ u fun p hp => fix p.1 (hb _ (W.wf.ports u um p hp)) (notHost u hu' p hp _ bxB)
  refine ⟨J,?_,hJ⟩
  have em : (T.nonPhys m.2.2).map (renameNode ρ) = T.nonPhys m.2.2 := by
    conv_rhs => rw [← List.map_id (T.nonPhys m.2.2)]
    exact List.map_congr_left fixOld
  rw [e,em]
  exact pm.append_right J

/-- **The ports of the old nodes keep their names and their words through the writer of the black bigon move**
(Section 14): an old node is among the other nodes of the sweep, which carries it unrenamed; the closing and the
two merges keep its ports. -/
theorem tag1Write_oldWord (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    ∀ v ∈ old, ∀ p ∈ v.2, p.1 ∈ (T.tag1Write M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
      macroWord (T.tag1Write M hostIn legs root stem fringe d b m) p.1 = macroWord m p.1 := by
  intro v hv
  obtain ⟨nd4,inB,vbx,vby,vde,fe,se',sbx,sby,vx,vy⟩ :=
      blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have vm : v ∈ m.2.2 := W.nodes.symm.subset (List.mem_append_right _ hv)
  have np := oldNP v hv
  have xIn : ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst := fun p hp => W.wf.ports v vm p hp
  have notHost : ∀ p ∈ v.2, ∀ i ∈ M.blackDarts, p.1 ≠ hostName (M.name i) := fun p hp i hi e =>
    T.physicalLetters.2.2 (oldPorts v hv p hp (T.L.host,false)
        (by rw [e,W.hostWord i hi]; exact List.mem_singleton_self _))
  have decD : ∀ f ∈ fringe d, f.decoder ∈ T.decoders f.shore := fun f hf => (W.leaves d dB f hf).1
  have decE : ∀ f ∈ fringe (M.face d), f.decoder ∈ T.decoders f.shore := fun f hf => (W.leaves _ eB f hf).1
  have decI := T.tag1Interval_decoders M hostIn fringe d b decD decE
  set se := M.shore (M.face d) with hse
  set U := tag1SideY M legs root stem d b with hU
  set V := tag1SideX M legs root stem fringe d b with hV
  set fs := tag1Interval M hostIn fringe d b with hfs
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set n := fs.length with hn
  set m₈ := T.tag1Prepare M hostIn legs root stem fringe d b m with hm₈
  set E := sweepEnd se b n 8 fs U V (hostName (M.name (M.face d))) vIn with hE
  set mS := T.sweep se b m.1.length n 8 fs m₈ U V (hostIn (M.face d)) vIn with hmS
  set mC := T.closeFace mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length with hmC
  set ax := ((sweepTrack se b n 8 fs U V (copyNode T.L [hostIn (M.rotBefore (M.pair (M.face d))),
    sweepName b 0 3])).2.headD (0,false)).1 with hax
  set cy := sweepTrack se b n 8 fs U V (copyNode T.L [hostIn (M.rot (M.rot (M.face d))),sweepName b 0 4])
    with hcy
  set ay := (cy.2.headD (0,false)).1 with hay
  set ay' := ((cy.2.drop 1).headD (0,false)).1 with hay'
  -- the old node is among the other nodes of the state of the sweep
  obtain ⟨-,X,St₀⟩ := T.tag1Prepare_state M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have St : T.SweepState m₈ se U V (hostIn (M.face d)) (hostName (M.name (M.face d))) vIn fs b m.1.length 8 X := St₀
  have v8 : v ∈ m₈.2.2 := by
    obtain ⟨J,e,-⟩ := T.addsJunctions_tag1Prepare M m hostIn legs root stem fringe d b decD
    have h₀ : v ∈ T.nonPhys m.2.2 := List.mem_filter.mpr ⟨vm,by simp [np]⟩
    have h₁ : v ∈ T.nonPhys m₈.2.2 := by
      rw [e,map_renameNode_id]; exact List.mem_append_left _ h₀
    exact (List.mem_filter.mp h₁).1
  have vX : v ∈ X := by
    rcases List.mem_append.mp (St.nodes.subset v8) with h | h
    · exfalso
      have ph : T.physNode v = true := by
        rcases List.mem_append.mp h with h | h
        · rcases List.mem_append.mp h with h | h
          · exact T.physNode_sideNodes _ _ _ _ v h
          · exact T.physNode_sideNodesV _ _ _ _ v h
        · exact T.physNode_path _ decI v h
      rw [np] at ph; cases ph
    · exact h
  -- the sweep carries it unrenamed, and the closing keeps it
  have K := T.tag1Close_keep M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry X St₀
  obtain ⟨X',Sf₀,tr₀,⟨J,perm₀⟩,keepC₀,-⟩ := K
  have Sf : T.SweepState mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 E.2.2 [] b m.1.length (8 + 2 * n) X' := Sf₀
  have tr : ∀ v ∈ X, sweepTrack se b n 8 fs U V v ∈ X' := tr₀
  have perm : mC.2.2.Perm ([cornerNode (T.L.corner se) E.1.r E.1.bin E.1.bout,
      cornerNode (T.L.corner (!se)) E.2.1.r E.2.1.bin E.2.1.bout] ++ X' ++ J ++
      [copyNode T.L ((clearChain b (8 + 2 * n) (E.2.1.others ++ [E.2.1.r]) 0).map (·.2.1)),
        copyNode T.L ((clearChain b (8 + 2 * n + 1) (E.1.r :: E.1.others) 0).map (·.2.1))]) := perm₀
  have keepC : ∀ x ∈ mS.2.1.map Prod.fst, x ∉ [E.1.n,E.2.1.n,E.2.1.ℓ,E.1.ℓ,hostIn (M.face d),E.2.2] →
      x ∈ mC.2.1.map Prod.fst ∧ macroWord mC x = macroWord mS x := keepC₀
  have trW : ∀ v ∈ X, ∀ p ∈ v.2, macroWord mS (sweepTrackName se b n 8 fs U V p.1) = macroWord m₈ p.1 :=
    T.sweep_trackWord se b m.1.length mates n 8 fs _ U V _ _ vIn X le_rfl St
  have fixτ : ∀ p ∈ v.2, sweepTrackName se b n 8 fs U V p.1 = p.1 := fun p hp =>
    sweepTrackName_fix se b n 8 fs U V _ (fun k' _ e => by
      have := sweepName_ge b k' 1; have := hb _ (xIn p hp); omega)
      (fun e => by
        have e' : p.1 = sweepName b 0 4 := e
        have := sweepName_ge b 0 4; have := hb _ (xIn p hp); omega)
      (notHost p hp _ bxB)
  have trv : sweepTrack se b n 8 fs U V v = v := by rw [sweepTrack_eq]; exact renameNode_eq_self _ v fixτ
  have vX' : v ∈ X' := trv ▸ tr v vX
  have wS : ∀ p ∈ v.2, macroWord mS p.1 = macroWord m₈ p.1 := fun p hp => by
    have h := trW v vX p hp
    rwa [fixτ p hp] at h
  have outX : ∀ p ∈ v.2, p.1 ∉ [E.1.n,E.2.1.n,E.2.1.ℓ,E.1.ℓ,hostIn (M.face d),E.2.2] := by
    intro p hp h
    refine Sf.xPorts T v vX' p hp ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h | h | h | h <;> rw [h] <;>
      simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
  have kC : ∀ p ∈ v.2, p.1 ∈ mC.2.1.map Prod.fst ∧ macroWord mC p.1 = macroWord mS p.1 := fun p hp =>
    keepC p.1 (Sf.xName T v vX' p hp) (outX p hp)
  -- the two merges keep its ports
  obtain ⟨-,wfC,-⟩ := T.tag1Close_value M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨c₁,c₂,wx,w₁,wy,w₂,a₁,a₂,a₃,a₄⟩ :=
    T.tag1Merge_data M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,wf₁,n₁,keep₁⟩ := T.removeHostCopy_spec mC wfC ax (sweepName b 0 3) _ (List.perm_cons_erase c₁)
    wx w₁ a₁
  set m₁ := mC.mergeRegion [copyNode T.L [ax,sweepName b 0 3]] [] [(ax,sweepName b 0 3)] with hm₁
  have ne : copyNode T.L [ay,ay'] ≠ copyNode T.L [ax,sweepName b 0 3] :=
    copyNode_two_ne T.L ay _ ax _ [] a₄.symm
  have c₂' : copyNode T.L [ay,ay'] ∈ m₁.2.2 := by
    refine n₁.symm.subset (List.mem_map.mpr ⟨copyNode T.L [ay,ay'],(List.mem_erase_of_ne ne).mpr c₂,?_⟩)
    exact renameNode_mergeRename_copy T.L ax _ ay _ a₃ a₄
  have ayIn : ay ∈ mC.2.1.map Prod.fst := wfC.ports _ c₂ (ay,false) List.mem_cons_self
  have ay'In : ay' ∈ mC.2.1.map Prod.fst := wfC.ports _ c₂ (ay',false) (List.mem_cons_of_mem _ List.mem_cons_self)
  have wy₁ : macroWord m₁ ay = [(T.L.host,false)] := by rw [(keep₁ ay ayIn a₃).2]; exact wy
  have w₂₁ : macroWord m₁ ay' = [(T.L.host,false)] := by rw [(keep₁ _ ay'In a₄).2]; exact w₂
  obtain ⟨-,-,-,keep₂⟩ := T.removeHostCopy_spec m₁ wf₁ ay ay' _ (List.perm_cons_erase c₂') wy₁ w₂₁ a₂
  have hw : T.tag1Write M hostIn legs root stem fringe d b m = m₁.mergeRegion [copyNode T.L [ay,ay']] [] [(ay,ay')] :=
    rfl
  have hay'τ : ay' = sweepTrackName se b n 8 fs U V (sweepName b 0 4) := by
    show ((cy.2.drop 1).headD (0,false)).1 = _
    rw [hcy,sweepTrack_eq,renameNode_copyNode_two]; rfl
  intro p hp
  have x8 := T.tag1Prepare_oldWord M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry p.1
    (xIn p hp) (oldPorts v hv p hp)
  have lt := hb _ (xIn p hp)
  have k₁ := keep₁ p.1 (kC p hp).1 (fun e => by have := sweepName_ge b 0 3; omega)
  have k₂ := keep₂ p.1 k₁.1 (fun e => by
    have h := (fixτ p hp).trans (e.trans hay'τ)
    have := sweepTrackName_injective se b n 8 fs U V h
    have := sweepName_ge b 0 4; omega)
  rw [hw]
  exact ⟨k₂.1,k₂.2.trans (k₁.2.trans ((kC p hp).2.trans ((wS p hp).trans x8.2)))⟩

/-! ## The writer of the black bigon move extends the word program -/

/-- Sliding after a junction extends the program. -/
theorem progExtends_slideAfterJ (m : Macro) (s : Bool) (f : FringeLeaf) (U : SlideSide) (uIn base k e₀ : ℕ) :
    ProgExtends m (T.slideAfterJ m s f U uIn base k e₀) :=
  ProgExtends.of_eq rfl

/-- Sliding before a junction extends the program. -/
theorem progExtends_slideBeforeJ (m : Macro) (s : Bool) (f : FringeLeaf) (V : SlideSide) (uIn vIn base k e₀ : ℕ) :
    ProgExtends m (T.slideBeforeJ m s f V uIn vIn base k e₀) :=
  ProgExtends.of_eq rfl

/-- **The sweep only extends the word program.** -/
theorem progExtends_sweep (s : Bool) (base e₀ : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro)
    (U V : SlideSide) (uIn vIn : ℕ), ProgExtends m (T.sweep s base e₀ n k fs m U V uIn vIn) := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn vIn; exact ProgExtends.refl m
  | succ n ih =>
      intro k fs m U V uIn vIn
      rcases fs with _ | ⟨f,rest⟩
      · exact ProgExtends.refl m
      · simp only [sweep]
        split_ifs
        · exact (T.progExtends_slideAfterJ _ _ _ _ _ _ _ _).trans (ih _ _ _ _ _ _ _)
        · exact ((T.progExtends_passOpt _ _ _ _ _ _ _ _ _ _ _ _).trans
            (T.progExtends_slideBeforeJ _ _ _ _ _ _ _ _ _)).trans (ih _ _ _ _ _ _ _)

/-- **The preparation of the black bigon move only extends the word program.** -/
theorem progExtends_tag1Prepare (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    ProgExtends m (T.tag1Prepare M hostIn legs root stem fringe d b m) := by
  unfold tag1Prepare
  dsimp only
  refine ProgExtends.trans ?_ (T.progExtends_sideBY _ _ _ _ _ _ _ _ _)
  refine ProgExtends.trans ?_ (T.progExtends_sideA _ _ _ _ _ _ _ _)
  refine ProgExtends.trans ?_ (T.progExtends_sideBX _ _ _ _ _ _ _ _ _)
  refine ProgExtends.trans ?_ (T.progExtends_sideA _ _ _ _ _ _ _ _)
  refine ProgExtends.trans ?_ (T.progExtends_passOpt _ _ _ _ _ _ _ _ _ _ _ _)
  refine ProgExtends.trans ?_ (progExtends_replaceRegion _ _ _ _ _)
  refine ProgExtends.trans ?_ (progExtends_replaceRegion _ _ _ _ _)
  refine ProgExtends.trans ?_ (progExtends_replaceRegion _ _ _ _ _)
  refine ProgExtends.trans ?_ (progExtends_replaceRegion _ _ _ _ _)
  exact ⟨[.empty],rfl⟩

/-- Merging a region preserves extension. -/
theorem progExtends_mergeRegion {m d : Macro} (h : ProgExtends m d) (R : List MacroVertex) (I : List ℕ)
    (pairs : List (ℕ × ℕ)) : ProgExtends m (d.mergeRegion R I pairs) := h

/-- **The writer of the black bigon move only extends the word program**: every step of it appends to the word
program or keeps it, so the intervals of the events written before the move stay inside their words. -/
theorem progExtends_tag1Write (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    ProgExtends m (T.tag1Write M hostIn legs root stem fringe d b m) := by
  unfold tag1Write
  dsimp only
  exact progExtends_mergeRegion (progExtends_mergeRegion (((T.progExtends_tag1Prepare M hostIn legs root stem fringe
    d b m).trans (T.progExtends_sweep _ _ _ _ _ _ _ _ _ _ _)).trans (T.progExtends_closeFace _ _ _ _ _ _ _ _ _)) _ _ _)
    _ _ _

end ReplayTable

end SymPlGH.Record.Direct
