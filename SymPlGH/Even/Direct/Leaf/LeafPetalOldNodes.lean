module

public import SymPlGH.Even.Direct.Leaf.LeafPetalHub
public import SymPlGH.Even.Direct.Bigon.BigonOldNodes

/-!
# The old nodes through the writer of the black leaf petal

See Section 14. Every step of the writer
of tag 2 keeps the non-physical nodes, renamed by the renaming of the step, in front and adds grouping junctions on the
new empty word of the move (`ReplayTable.AddsJunctions`). The contraction of the chain at the endpoint of degree two
merges the second `Y` ribbon of every strip of the stem of `d` into the first (`chainPairs`): a junction at an end of
such a strip reads the merged ribbon, which carries the same word. The sweep renames by `sweepTrackName2`, the closing
without grafts by the merge of the endpoint of degree two, the last step by the merge of the host identity; on the names
below the base other than the host ribbons the renaming of the whole writer is the merge of the chain
(`addsJunctions_tag2Write`, `addsJunctions_tag2WriteBare`), so the old nodes pass the writer renamed by that merge
(`tag2WriteHub_oldNodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- The second wire of the strip of the endpoint of degree two at the end of the sweep is the one at the start or a
wire of a step from `k` on. -/
theorem sweepEnd2_y₂ (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U : SlideSide) (V : GraftSide)
    (vIn : ℕ), (sweepEnd2 s base n k fs U V vIn).2.1.y₂ = V.y₂ ∨
      ∃ k' j, k ≤ k' ∧ (sweepEnd2 s base n k fs U V vIn).2.1.y₂ = sweepName base k' j
  | 0, _, _, _, _, _ => Or.inl rfl
  | _ + 1, _, [], _, _, _ => Or.inl rfl
  | n + 1, k, f :: rest, U, V, vIn => by
      simp only [sweepEnd2]
      split_ifs
      · rcases sweepEnd2_y₂ s base n (k+1) rest { U with y₁ := sweepName base k 0 } V vIn with h | ⟨k',j,hk,h⟩
        · exact Or.inl h
        · exact Or.inr ⟨k',j,by omega,h⟩
      · rcases sweepEnd2_y₂ s base n (k+2)
          (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))) U
          { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] }
          (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn
          with h | ⟨k',j,hk,h⟩
        · exact Or.inr ⟨k+1,0,by omega,h⟩
        · exact Or.inr ⟨k',j,by omega,h⟩

/-- In a chain whose `Y` ribbons are distinct, the first `Y` ribbon of a strip is the second of none. -/
theorem chainYs_fst_ne_snd : ∀ (L : List StripLink), (chainYs L).Nodup → ∀ k ∈ L, ∀ k' ∈ L, k.1 ≠ k'.2.1
  | [], _, _, hk, _, _ => absurd hk List.not_mem_nil
  | l :: L, nd, k, hk, k', hk' => by
      have nd' : (l.1 :: l.2.1 :: chainYs L).Nodup := nd
      simp only [List.nodup_cons,List.mem_cons,not_or] at nd'
      obtain ⟨⟨h12,h1L⟩,h2L,ndL⟩ := nd'
      have memY : ∀ j ∈ L, j.1 ∈ chainYs L ∧ j.2.1 ∈ chainYs L := fun j hj =>
        ⟨List.mem_flatMap.mpr ⟨j,hj,by simp⟩,List.mem_flatMap.mpr ⟨j,hj,by simp⟩⟩
      rcases List.mem_cons.mp hk with e₁ | hkL <;> rcases List.mem_cons.mp hk' with e₂ | hkL'
      · rw [e₁,e₂]; exact h12
      · rw [e₁]; exact fun e => h1L (e ▸ (memY k' hkL').2)
      · rw [e₂]; exact fun e => h2L (e ▸ (memY k hkL).1)
      · exact chainYs_fst_ne_snd L ndL k hkL k' hkL'

/-- A second ribbon of the pairs of a merge is renamed to the first ribbon of one of its pairs. -/
theorem mergeRename_of_mem_snd (pairs : List (ℕ × ℕ)) (e : ℕ) (h : e ∈ pairs.map Prod.snd) :
    ∃ p ∈ pairs, p.2 = e ∧ mergeRename pairs e = p.1 := by
  unfold mergeRename
  cases hfind : pairs.find? (fun p => p.2 = e) with
  | none =>
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      have := List.find?_eq_none.mp hfind p hp
      simp at this
  | some p =>
      exact ⟨p,List.mem_of_find?_eq_some hfind,by simpa using List.find?_some hfind,rfl⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- Adding junctions composes with a later step without renaming. -/
theorem AddsJunctions.trans_idR {e₀ : ℕ} {σ : ℕ → ℕ} {m m' m'' : Macro} (h : T.AddsJunctions e₀ σ m m')
    (h' : T.AddsJunctions e₀ (fun x => x) m' m'') : T.AddsJunctions e₀ σ m m'' :=
  h.trans T h'

/-- Adding junctions composes with an earlier step without renaming. -/
theorem AddsJunctions.trans_idL {e₀ : ℕ} {σ : ℕ → ℕ} {m m' m'' : Macro} (h : T.AddsJunctions e₀ (fun x => x) m m')
    (h' : T.AddsJunctions e₀ σ m' m'') : T.AddsJunctions e₀ σ m m'' :=
  h.trans T h'

/-! ## The steps of the writer -/

/-- Dropping a chain renames the non-physical nodes by the chain merge renaming. -/
theorem nonPhys_dropChain (m : Macro) (s : Bool) (r₀ : ℕ) (links : List StripLink) :
    T.nonPhys (T.dropChain m s r₀ links).2.2 =
      (T.nonPhys m.2.2).map (renameNode (mergeRename (chainPairs links))) := by
  show T.nonPhys ((m.mergeRegion (copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links) (linkLegs r₀ links).dropLast
    (chainPairs links)).2.2 ++ [copyNode T.L [linkEnd r₀ links]]) = _
  rw [T.nonPhys_append,T.nonPhys_mergeRegion _ _ _ _ (fun v hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact T.physNode_copy _
    · exact T.physNode_linkNodes _ _ _ v hv),
    T.nonPhys_cons_phys _ _ (T.physNode_copy _),T.nonPhys_nil,List.append_nil]

/-- **The preparation of the endpoint of degree two renames the non-physical nodes by the merge of its chain** and adds
the two junctions of the strip on the empty word. -/
theorem addsJunctions_leafPrepare (m : Macro) (s : Bool) (r : ℕ) (La : List StripLink) (base K e₀ : ℕ) :
    T.AddsJunctions e₀ (mergeRename (chainPairs La)) m (T.leafPrepare m s r La base K e₀) :=
  ⟨stripJ e₀ (sweepName base K 1) (sweepName base K 2),by
    unfold leafPrepare
    rw [T.nonPhys_insertStrip,T.nonPhys_dropChain],junctions_stripJ e₀ _ _⟩

/-- Grafting before a plane does not change the non-physical nodes. -/
theorem nonPhys_graftBefore (m : Macro) (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ)
    (others : List ℕ) (dec : f.decoder ∈ T.decoders f.shore) :
    T.nonPhys (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others).2.2 = T.nonPhys m.2.2 := by
  unfold graftBefore
  rw [T.nonPhys_replaceRegion _ _ _ _ _ (by
    intro v hv
    unfold graftBeforeOld at hv
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | hv | rfl
    · exact T.physNode_copy _
    · exact T.physNode_strip _ _ _ _ _
    · exact T.physNode_leaf f dec v hv
    · exact T.physNode_corner _ _ _ _)]
  rw [T.nonPhys_of_phys (T.graftBeforeNew s f ℓA nA y₁ y₂ ym hin hout g others) (by
    intro v hv
    unfold graftBeforeNew graftNodes at hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl | rfl | rfl | rfl | hv
    · exact T.physNode_copy _
    · exact T.physNode_strip _ _ _ _ _
    · exact T.physNode_corner _ _ _ _
    · exact T.physNode_decoder _ _ _ _ dec
    · exact T.physNode_linkNodes _ _ _ v hv),List.append_nil]

/-- The optional clearing adds junctions without renaming. -/
theorem addsJunctions_clearOpt (m : Macro) (s : Bool) (root : ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ))
    (B B' e₀ : ℕ) : T.AddsJunctions e₀ (fun x => x) m (T.clearOpt m s root links ts B B' e₀) :=
  AddsJunctions.of_eq T _ (T.nonPhys_clearOpt m s root links ts B B' e₀) (T.junctions_clearExtra _ _ _ _ _ _ _)

/-- Deleting a loop does not change the non-physical nodes. -/
theorem nonPhys_deleteLoop (m : Macro) (s : Bool) (ℓA h : ℕ) (ox : List ℕ) :
    T.nonPhys (T.deleteLoop m s ℓA h ox).2.2 = T.nonPhys m.2.2 := by
  unfold deleteLoop
  rw [T.nonPhys_replaceRegion _ _ _ _ _ (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact T.physNode_copy _
    · exact T.physNode_corner _ _ _ _)]
  rw [T.nonPhys_cons_phys _ _ (T.physNode_copy _),T.nonPhys_nil,List.append_nil]

/-- **The closing with grafts keeps the non-physical nodes** and adds the junctions of its two clearings. -/
theorem addsJunctions_close2 (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base k e₀ : ℕ) :
    T.AddsJunctions e₀ (fun x => x) m (T.close2 m s U V uIn w base k e₀) := by
  unfold close2
  refine AddsJunctions.trans_id T ?_ (AddsJunctions.of_eq T [] ((T.nonPhys_deleteFace _ _ _ _ _ _ _ _).trans
    (List.append_nil _).symm) fun _ hv => absurd hv List.not_mem_nil)
  exact (T.addsJunctions_clearOpt _ _ _ _ _ _ _ _).trans_id T (T.addsJunctions_clearOpt _ _ _ _ _ _ _ _)

/-- **The closing without grafts renames the non-physical nodes by the merge of the endpoint of degree two** and adds
the junctions of the clearing of the stem of the hub. -/
theorem addsJunctions_closeBare (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base k e₀ : ℕ) :
    T.AddsJunctions e₀ (mergeRename (stemPairs w uIn [(V.y₁,V.y₂,V.ℓ,false)])) m
      (T.closeBare m s U V uIn w base k e₀) := by
  unfold closeBare
  refine AddsJunctions.trans_idR T ?_ (AddsJunctions.of_eq T [] ((T.nonPhys_deleteLoop _ _ _ _ _).trans
    (List.append_nil _).symm) fun _ hv => absurd hv List.not_mem_nil)
  refine AddsJunctions.trans_idR T ?_ (T.addsJunctions_clearOpt _ _ _ _ _ _ _ _)
  exact T.addsJunctions_mergeRegion e₀ m _ _ _ (fun v hv => by
    simp only [stemRegion,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | hv | rfl
    · exact T.physNode_copy _
    · exact T.physNode_linkNodes _ _ _ v hv
    · exact T.physNode_corner _ _ _ _)

/-- **The sweep of the black leaf petal keeps the non-physical nodes renamed by `sweepTrackName2`** and adds grouping
junctions on the empty word `e₀`. -/
theorem addsJunctions_sweep2 (s : Bool) (base e₀ : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro)
    (U : SlideSide) (V : GraftSide) (uIn vIn : ℕ), (∀ f ∈ fs, f.decoder ∈ T.decoders f.shore) →
    T.AddsJunctions e₀ (sweepTrackName2 s base n k fs U V) m (T.sweep2 s base e₀ n k fs m U V uIn vIn) := by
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
      · have eσ : sweepTrackName2 s base (n+1) k (f :: rest) U V =
            sweepTrackName2 s base n (k+1) rest { U with y₁ := sweepName base k 0 } V ∘
              Equiv.swap (sweepName base k 1) U.bin := by
          funext x; simp only [sweepTrackName2,hf,↓reduceIte,Function.comp_apply]
        have es : T.sweep2 s base e₀ (n+1) k (f :: rest) m U V uIn vIn = T.sweep2 s base e₀ n (k+1) rest
            (T.slideAfterJ m s f U uIn base k e₀) { U with y₁ := sweepName base k 0 } V uIn vIn := by
          simp only [sweep2,hf,↓reduceIte]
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
        set m₂ := T.graftBefore m₁ (!s) f' V.ℓ V.n V.y₁ V.y₂ (sweepName base (k+1) 0) f'.hostIn vIn uIn
          (sweepName base (k+1) 1) V.others with hm₂
        set fs' := shiftPath f.hostIn f.hostOut (rest.map (renameLeaf σ₀)) with hfs'
        have eσ : sweepTrackName2 s base (n+1) k (f :: rest) U V =
            sweepTrackName2 s base n (k+2) fs' U
              { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } := by
          funext x; simp only [sweepTrackName2,hf,↓reduceIte]; rfl
        have es : T.sweep2 s base e₀ (n+1) k (f :: rest) m U V uIn vIn =
            T.sweep2 s base e₀ n (k+2) fs' m₂ U
              { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } uIn
              f'.hostIn := by
          simp only [sweep2,hf,↓reduceIte]; rfl
        have decs : ∀ g ∈ fs', g.decoder ∈ T.decoders g.shore := by
          intro g hg
          obtain ⟨g₀,hg₀,eg⟩ := shift_mem _ _ rest _ g hg
          have := decr g₀ hg₀
          rw [eg]; simpa [renameLeaf] using this
        have decf' : f'.decoder ∈ T.decoders f'.shore := decf
        have h₁ : T.AddsJunctions e₀ (fun x => x) m m₁ :=
          T.addsJunctions_passOpt m (!s) σ₀ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3)
            (sweepName base k 4) (sweepName base k 5) e₀ decr
        have h₂ : T.AddsJunctions e₀ (fun x => x) m₁ m₂ :=
          AddsJunctions.of_eq T [] ((T.nonPhys_graftBefore m₁ (!s) f' V.ℓ V.n V.y₁ V.y₂ (sweepName base (k+1) 0)
            f'.hostIn vIn uIn (sweepName base (k+1) 1) V.others decf').trans (List.append_nil _).symm)
            fun _ hv => absurd hv List.not_mem_nil
        have h₃ := ih (k+2) fs' m₂ U
          { V with y₂ := sweepName base (k+1) 0, others := V.others ++ [sweepName base (k+1) 1] } uIn f'.hostIn decs
        rw [eσ,es]
        exact AddsJunctions.trans_idL T (h₁.trans_id T h₂) h₃

/-- **The preparation of the black leaf petal renames the non-physical nodes by the merge of the chain on the stem of
`d`** and adds grouping junctions on the new empty word. -/
theorem addsJunctions_tag2Prepare (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ)
    (dec : ∀ f ∈ fringe d, f.decoder ∈ T.decoders f.shore) :
    T.AddsJunctions m.1.length
      (mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))))
      m (T.tag2Prepare M hostIn legs root stem fringe d b m) := by
  unfold tag2Prepare
  dsimp only
  refine AddsJunctions.trans_idR T ?_ (T.addsJunctions_sideBY _ _ _ _ _ _ _ _ _)
  refine AddsJunctions.trans_idR T ?_ (T.addsJunctions_sideA _ _ _ _ _ _ _ _)
  refine AddsJunctions.trans_idL T ?_ (T.addsJunctions_leafPrepare _ _ _ _ _ _ _)
  refine AddsJunctions.trans_id T ?_ (T.addsJunctions_passOpt _ _ _ _ _ _ _ _ _ _ _ _ dec)
  refine AddsJunctions.trans_id T ?_ (T.addsJunctions_permCopy _ _ _ _)
  refine AddsJunctions.trans_id T ?_ (T.addsJunctions_insertHostCopy _ _ _ _ _ _ _)
  exact T.addsJunctions_extendWords _ _ _

/-- The renaming of the sweep and of the merges of the black leaf petal fixes every name below the base. -/
theorem tag2_rename_below (M : LiveMap) (fringe : ℕ → List FringeLeaf) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (d b : ℕ) (x : ℕ) (hx : x < b) :
    sweepTrackName2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
        (tag1Interval M hostIn fringe d b)
      (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1) x =
      x :=
  sweepTrackName2_fix _ b _ 8 _ _ _ x (fun k' _ e => by have := sweepName_ge b k' 1; omega)
    (fun e => by
      have e' : x = sweepName b 0 4 := e
      have := sweepName_ge b 0 4; omega)

/-- **The writer of the black leaf petal renames the non-physical nodes** (Section 14), by a renaming
that acts on the names below the base as the merge of the chain on the stem of `d`, and adds grouping junctions on the
new empty word. -/
theorem addsJunctions_tag2Write (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ)
    (decD : ∀ f ∈ fringe d, f.decoder ∈ T.decoders f.shore)
    (decE : ∀ f ∈ fringe (M.face d), f.decoder ∈ T.decoders f.shore)
    (below : ∀ l ∈ chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)),
      l.2 < b → l.1 < b) :
    ∃ ρ : ℕ → ℕ, (∀ x, x < b → ρ x = mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0)
        (sweepName b 0 1) (sweepName b 0 2))) x) ∧
      T.AddsJunctions m.1.length ρ m (T.tag2Write M hostIn legs root stem fringe d b m) := by
  have decI := T.tag1Interval_decoders M hostIn fringe d b decD decE
  set se := M.shore (M.face d) with hse
  set U := tag1SideY M legs root stem d b with hU
  set La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) with hLa
  set V := leafSide (root d) La b 1 with hV
  set fs := tag1Interval M hostIn fringe d b with hfs
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set n := fs.length with hn
  set m₈ := T.tag2Prepare M hostIn legs root stem fringe d b m with hm₈
  set E := sweepEnd2 se b n 8 fs U V vIn with hE
  set mS := T.sweep2 se b m.1.length n 8 fs m₈ U V (hostIn (M.face d)) vIn with hmS
  set mC := T.close2 mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length with hmC
  set τ := sweepTrackName2 se b n 8 fs U V with hτ
  set hy := τ (hostIn (M.rot (M.rot (M.face d)))) with hhy
  set hy' := τ U.bin with hhy'
  have hw : T.tag2Write M hostIn legs root stem fringe d b m = mC.mergeRegion [copyNode T.L [hy,hy']] [] [(hy,hy')] :=
    rfl
  have hP : T.AddsJunctions m.1.length (mergeRename (chainPairs La)) m m₈ :=
    T.addsJunctions_tag2Prepare M m hostIn legs root stem fringe d b decD
  have hS : T.AddsJunctions m.1.length τ m₈ mS :=
    T.addsJunctions_sweep2 se b m.1.length n 8 fs m₈ U V (hostIn (M.face d)) vIn decI
  have hC : T.AddsJunctions m.1.length (fun x => x) mS mC :=
    T.addsJunctions_close2 mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length
  have hM := T.addsJunctions_mergeRegion m.1.length mC [copyNode T.L [hy,hy']] [] [(hy,hy')] (fun v hv => by
    rw [List.mem_singleton.mp hv]; exact T.physNode_copy _)
  rw [hw]
  refine ⟨_,fun x hx => ?_,((hP.trans T hS).trans T hC).trans T hM⟩
  have hδ : mergeRename (chainPairs La) x < b := by
    rcases mergeRename_mem (chainPairs La) x with h | ⟨l,hl,e,h⟩
    · rw [h]; exact hx
    · rw [h]; exact below l hl (by rw [e]; exact hx)
  have fτ : τ (mergeRename (chainPairs La) x) = mergeRename (chainPairs La) x :=
    tag2_rename_below M fringe hostIn legs root stem d b _ hδ
  have ne' : mergeRename (chainPairs La) x ≠ hy' := fun e => by
    have h := fτ.trans e
    have := sweepTrackName2_injective se b n 8 fs U V h
    have e' : mergeRename (chainPairs La) x = sweepName b 0 4 := this
    have := sweepName_ge b 0 4; omega
  simp only [Function.comp_apply]
  rw [fτ,mergeRename_single_ne _ _ _ ne']

/-- **The writer of the black leaf petal without grafts renames the non-physical nodes** (Section 14),
by a renaming that acts on the names below the base other than the host ribbon read by the corner of `e` as the merge
of the chain on the stem of `d`, and adds grouping junctions on the new empty word. -/
theorem addsJunctions_tag2WriteBare (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ)
    (decD : ∀ f ∈ fringe d, f.decoder ∈ T.decoders f.shore)
    (decE : ∀ f ∈ fringe (M.face d), f.decoder ∈ T.decoders f.shore)
    (below : ∀ l ∈ chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)),
      l.2 < b → l.1 < b)
    (hostApart : ∀ l ∈ chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)),
      l.1 ≠ hostIn (M.face d)) :
    ∃ ρ : ℕ → ℕ, (∀ x, x < b → x ≠ hostIn (M.face d) → ρ x = mergeRename (chainPairs (passLinks (fringe d) (stem d)
        (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))) x) ∧
      T.AddsJunctions m.1.length ρ m (T.tag2WriteBare M hostIn legs root stem fringe d b m) := by
  have decI := T.tag1Interval_decoders M hostIn fringe d b decD decE
  set se := M.shore (M.face d) with hse
  set U := tag1SideY M legs root stem d b with hU
  set La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) with hLa
  set V := leafSide (root d) La b 1 with hV
  set fs := tag1Interval M hostIn fringe d b with hfs
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set n := fs.length with hn
  set m₈ := T.tag2Prepare M hostIn legs root stem fringe d b m with hm₈
  set E := sweepEnd2 se b n 8 fs U V vIn with hE
  set mS := T.sweep2 se b m.1.length n 8 fs m₈ U V (hostIn (M.face d)) vIn with hmS
  set mC := T.closeBare mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length with hmC
  set τ := sweepTrackName2 se b n 8 fs U V with hτ
  set hy := τ (hostIn (M.rot (M.rot (M.face d)))) with hhy
  set hy' := τ U.bin with hhy'
  have hw : T.tag2WriteBare M hostIn legs root stem fringe d b m =
      mC.mergeRegion [copyNode T.L [hy,hy']] [] [(hy,hy')] := rfl
  have hP : T.AddsJunctions m.1.length (mergeRename (chainPairs La)) m m₈ :=
    T.addsJunctions_tag2Prepare M m hostIn legs root stem fringe d b decD
  have hS : T.AddsJunctions m.1.length τ m₈ mS :=
    T.addsJunctions_sweep2 se b m.1.length n 8 fs m₈ U V (hostIn (M.face d)) vIn decI
  have hC := T.addsJunctions_closeBare mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length
  have hM := T.addsJunctions_mergeRegion m.1.length mC [copyNode T.L [hy,hy']] [] [(hy,hy')] (fun v hv => by
    rw [List.mem_singleton.mp hv]; exact T.physNode_copy _)
  rw [hw]
  refine ⟨_,fun x hx hxe => ?_,((hP.trans T hS).trans T hC).trans T hM⟩
  obtain ⟨hδ₁,hδ₂⟩ : mergeRename (chainPairs La) x < b ∧ mergeRename (chainPairs La) x ≠ hostIn (M.face d) := by
    rcases mergeRename_mem (chainPairs La) x with h | ⟨l,hl,e,h⟩
    · rw [h]; exact ⟨hx,hxe⟩
    · rw [h]; exact ⟨below l hl (by rw [e]; exact hx),hostApart l hl⟩
  have fτ : τ (mergeRename (chainPairs La) x) = mergeRename (chainPairs La) x :=
    tag2_rename_below M fringe hostIn legs root stem d b _ hδ₁
  have neY : mergeRename (chainPairs La) x ≠ E.2.1.y₂ := fun e => by
    rcases sweepEnd2_y₂ se b n 8 fs U V vIn with h | ⟨k,j,-,h⟩
    · have h' : E.2.1.y₂ = sweepName b 1 2 := h
      have := sweepName_ge b 1 2; rw [← e] at h'; omega
    · have := sweepName_ge b k j; rw [← e] at h; omega
  have fμ : mergeRename (stemPairs E.2.2 (hostIn (M.face d)) [(E.2.1.y₁,E.2.1.y₂,E.2.1.ℓ,false)])
      (mergeRename (chainPairs La) x) = mergeRename (chainPairs La) x :=
    mergeRename_off_snd _ _ (by simp [stemPairs,hδ₂,neY])
  have ne' : mergeRename (chainPairs La) x ≠ hy' := fun e => by
    have h := fτ.trans e
    have := sweepTrackName2_injective se b n 8 fs U V h
    have e' : mergeRename (chainPairs La) x = sweepName b 0 4 := this
    have := sweepName_ge b 0 4; omega
  simp only [Function.comp_apply]
  rw [fτ,fμ,mergeRename_single_ne _ _ _ ne']

/-- **The pairs of the merge of the chain on the stem of `d`** (Lemma 14.9): a pair whose second
ribbon is below the base
has its first ribbon below the base, and no first ribbon is the host ribbon read by the corner of `e`. -/
theorem tag2_chainPairs_facts (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) :
    (∀ l ∈ chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)),
      l.2 < b → l.1 < b) ∧
    ∀ l ∈ chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)),
      l.1 ≠ hostIn (M.face d) := by
  obtain ⟨-,inB,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have col := W.coloured
  have hostIn' := hostInWord_of T M m hostIn fringe col W.paths W.hostWord W.hostOutWord
  have hostInIn : ∀ i ∈ M.blackDarts, hostIn i ∈ m.2.1.map Prod.fst := fun i hi =>
    W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hi))))))
      (hostIn i,false) (by simp [LiveMap.cornerOf,cornerNode])
  set La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) with hLa
  have stemY : ∀ k ∈ stem d, k.1 ∈ m.2.1.map Prod.fst := fun k hk =>
    W.stemNames dB _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k,hk,by simp⟩))
  have inLa : ∀ k ∈ La, k ∈ stem d ∨ k = (sweepName b 0 1,sweepName b 0 2,sweepName b 0 0,true) := by
    intro k hk
    rw [hLa] at hk
    unfold passLinks at hk
    split_ifs at hk
    · exact Or.inl hk
    · rcases List.mem_append.mp hk with hk | hk
      · exact Or.inl hk
      · exact Or.inr (List.mem_singleton.mp hk)
  refine ⟨fun l hl => ?_,fun l hl => ?_⟩
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
    intro h2
    rcases inLa k hk with hk | rfl
    · exact hb _ (stemY k hk)
    · have := sweepName_ge b 0 2
      dsimp only at h2
      omega
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
    intro e
    rcases inLa k hk with hk | rfl
    · obtain ⟨-,old',-⟩ := (W.chains d dB).2 k hk
      have h := old' (T.L.host,false) (by
        have e' : k.1 = hostIn (M.face d) := e
        rw [e',hostIn' _ eB]; exact List.mem_singleton_self _)
      exact T.physicalLetters.2.2 h
    · have := hb _ (hostInIn _ eB)
      have := sweepName_ge b 0 1
      have e' : sweepName b 0 1 = hostIn (M.face d) := e
      omega

/-- The merge of the chain on the stem of `d` keeps the names below the base below the base. -/
theorem tag2_merge_below (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (x : ℕ)
    (hx : x < b) :
    mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))) x <
      b := by
  obtain ⟨below,-⟩ := T.tag2_chainPairs_facts M m hostIn legs physical old root stem fringe W d bl hub b hb
  rcases mergeRename_mem (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
    (sweepName b 0 2))) x with h | ⟨l,hl,e,h⟩
  · rw [h]; exact hx
  · rw [h]; exact below l hl (by rw [e]; exact hx)

/-- The graft side nodes are physical. -/
theorem physNode_graftSideNodes (s : Bool) (V : GraftSide) (cin cout : ℕ) :
    ∀ v ∈ T.graftSideNodes s V cin cout, T.physNode v = true := by
  intro v hv
  simp only [graftSideNodes,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact T.physNode_copy _
  · exact T.physNode_strip _ _ _ _ _
  · exact T.physNode_corner _ _ _ _

/-- **A ribbon of old letters passes the preparation of the black leaf petal renamed by the merge of the chain on the
stem of `d`** (Lemma 14.9): a second `Y` ribbon of a strip of that stem becomes the first `Y` ribbon of its strip, which
carries the same word; every other ribbon of old letters keeps its name and its word. -/
theorem tag2Prepare_oldWord (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    ∀ x ∈ m.2.1.map Prod.fst, (∀ a ∈ macroWord m x, a.1 ∈ T.oldLetters) →
      mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)))
          x ∈ (T.tag2Prepare M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m)
          (mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
            (sweepName b 0 2))) x) = macroWord m x := by
  intro x hx xOld
  obtain ⟨-,inB,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have strandOld : ∀ s : Bool, T.L.strand s ∉ T.oldLetters := by
    intro s; cases s
    · exact T.physicalLetters.1
    · exact T.physicalLetters.2.1
  -- a ribbon of old letters is none of the host ribbons and legs that the preparation changes
  have away : ∀ y ∈ m.2.1.map Prod.fst, (∀ a ∈ macroWord m y, a.1 ∈ T.oldLetters) →
      y ∉ hostName (M.name d) :: pathInternal (fringe d) ∧ (∀ i ∈ M.blackDarts, y ∉ linkLegs (root i) (stem i)) := by
    intro y hy y_old
    have notPhys : ∀ z l, macroWord m z = [(l,false)] → l ∉ T.oldLetters → y ≠ z := fun z l hz hl e =>
      hl (y_old (l,false) (by rw [e,hz]; exact List.mem_singleton_self _))
    refine ⟨fun h => ?_,fun i hi h => notPhys y _ ((W.chains i hi).1 y h) (strandOld _) rfl⟩
    rcases List.mem_cons.mp h with h | h
    · exact notPhys _ _ (W.hostWord d dB) T.physicalLetters.2.2 h
    · rcases pathInternal_mem (fringe d) h with h | h
      · obtain ⟨f,hf,e⟩ := List.mem_map.mp h
        exact notPhys _ _ (W.hostOutWord d dB f hf) T.physicalLetters.2.2 e.symm
      · obtain ⟨f,hf,h⟩ := List.mem_flatMap.mp h
        obtain ⟨-,-,cw,-,-⟩ := W.leaves d dB f hf
        exact notPhys y _ (cw.1 y h) (strandOld _) rfl
  have notS : ∀ y, y < b → ∀ k j, y ≠ sweepName b k j := fun y hy k j h => by
    have := sweepName_ge b k j; omega
  have P := T.tag2_passStage M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have Kf := T.tag2Prepare_keep M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  dsimp only at P Kf
  obtain ⟨-,-,-,keep₄,-,-,-,-,-,-,-,-,-⟩ := P
  set La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) with hLa
  have inLa : ∀ k ∈ La, k ∈ stem d ∨ k = (sweepName b 0 1,sweepName b 0 2,sweepName b 0 0,true) := by
    intro k hk
    rw [hLa] at hk
    unfold passLinks at hk
    split_ifs at hk
    · exact Or.inl hk
    · rcases List.mem_append.mp hk with hk | hk
      · exact Or.inl hk
      · exact Or.inr (List.mem_singleton.mp hk)
  -- a ribbon of old letters that the merge fixes passes the preparation
  have keep8 : ∀ y ∈ m.2.1.map Prod.fst, (∀ a ∈ macroWord m y, a.1 ∈ T.oldLetters) →
      y ∉ (chainPairs La).map Prod.snd →
      y ∈ (T.tag2Prepare M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) y = macroWord m y := by
    intro y hy y_old ySnd
    obtain ⟨a₁,a₂⟩ := away y hy y_old
    have lt := hb y hy
    have k₄ := keep₄ y hy a₁
    have k₈ := Kf y k₄.1 (fun h => by
        rw [hLa] at h
        unfold passLinks at h
        split_ifs at h
        · exact a₂ d dB (List.dropLast_subset _ h)
        · rw [linkLegs_append_single] at h
          rcases List.mem_append.mp (List.dropLast_subset _ h) with h | h
          · exact a₂ d dB h
          · exact notS y lt 0 0 (List.mem_singleton.mp h)) ySnd (fun h => by
        rcases List.mem_append.mp h with h | h
        · exact a₂ _ eB h
        · rcases List.mem_cons.mp h with h | h
          · exact notS y lt 5 _ h
          · exact a₂ _ ayB h)
    exact ⟨k₈.1,k₈.2.trans k₄.2⟩
  by_cases hs : x ∈ (chainPairs La).map Prod.snd
  · obtain ⟨p,hp,ep,hρ⟩ := mergeRename_of_mem_snd (chainPairs La) x hs
    rw [hρ]
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
    dsimp only at ep ⊢
    rcases inLa k hk with hk' | rfl
    · -- the first `Y` ribbon of the strip `k` of the stem of `d`
      obtain ⟨wy,yOld',-⟩ := (W.chains d dB).2 k hk'
      have yIn : k.1 ∈ m.2.1.map Prod.fst :=
        W.stemNames dB _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k,hk',by simp⟩))
      have k1Snd : k.1 ∉ (chainPairs La).map Prod.snd := by
        intro h
        obtain ⟨q,hq,e⟩ := List.mem_map.mp h
        obtain ⟨k',hk'',rfl⟩ := List.mem_map.mp hq
        dsimp only at e
        rcases inLa k' hk'' with hk''' | rfl
        · exact chainYs_fst_ne_snd (stem d) (W.stemYs d dB) k hk' k' hk''' e.symm
        · dsimp only at e
          have := hb _ yIn
          have := sweepName_ge b 0 2
          omega
      have r := keep8 k.1 yIn yOld' k1Snd
      refine ⟨r.1,?_⟩
      rw [r.2,← ep,wy]
    · -- the second bundle of the pass is a new ribbon
      exfalso
      dsimp only at ep
      have := hb x hx
      have := sweepName_ge b 0 2
      omega
  · rw [mergeRename_off_snd _ x hs]
    exact keep8 x hx xOld hs

/-- **The old nodes pass the writer of the black leaf petal renamed by the merge of the chain on the stem of `d`**
(Section 14): when no old node is physical and the old nodes touch ribbons of old letters only, the
non-physical nodes of the written drawing are the old nodes renamed by that merge, followed by grouping junctions on the
new empty word. -/
theorem tag2WriteHub_oldNodes (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    ∃ J : List MacroVertex, (T.nonPhys (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.2).Perm
      (old.map (renameNode (mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0)
        (sweepName b 0 1) (sweepName b 0 2))))) ++ J) ∧
      ∀ v ∈ J, ∃ w, v.1 = .inr (junctionRecipe m.1.length w) := by
  obtain ⟨-,inB,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have col := W.coloured
  have hostIn' := hostInWord_of T M m hostIn fringe col W.paths W.hostWord W.hostOutWord
  have decD : ∀ f ∈ fringe d, f.decoder ∈ T.decoders f.shore := fun f hf => (W.leaves d dB f hf).1
  have decE : ∀ f ∈ fringe (M.face d), f.decoder ∈ T.decoders f.shore := fun f hf => (W.leaves _ eB f hf).1
  set La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) with hLa
  obtain ⟨below,hostApart⟩ := T.tag2_chainPairs_facts M m hostIn legs physical old root stem fringe W d bl hub b hb
  have pm := T.nonPhys_written W oldNP
  have congrNode : ∀ (σ σ' : ℕ → ℕ) (v : MacroVertex), (∀ p ∈ v.2, σ p.1 = σ' p.1) →
      renameNode σ v = renameNode σ' v := fun σ σ' v h => by
    simp only [renameNode]
    congr 1
    exact List.map_congr_left fun p hp => by rw [h p hp]
  have portB : ∀ u ∈ T.nonPhys m.2.2, ∀ p ∈ u.2, p.1 < b ∧ p.1 ≠ hostIn (M.face d) := by
    intro u hu p hp
    have hu' : u ∈ old := pm.subset hu
    have um : u ∈ m.2.2 := (List.mem_filter.mp hu).1
    refine ⟨hb _ (W.wf.ports u um p hp),fun e => T.physicalLetters.2.2 (oldPorts u hu' p hp (T.L.host,false) ?_)⟩
    rw [e,hostIn' _ eB]; exact List.mem_singleton_self _
  have finish : ∀ (ρ : ℕ → ℕ) (m' : Macro),
      (∀ x, x < b → x ≠ hostIn (M.face d) → ρ x = mergeRename (chainPairs La) x) →
      T.AddsJunctions m.1.length ρ m m' → ∃ J : List MacroVertex, (T.nonPhys m'.2.2).Perm
        (old.map (renameNode (mergeRename (chainPairs La))) ++ J) ∧
        ∀ v ∈ J, ∃ w, v.1 = .inr (junctionRecipe m.1.length w) := by
    intro ρ m' fix hA
    obtain ⟨J,e,hJ⟩ := hA
    refine ⟨J,?_,hJ⟩
    have em : (T.nonPhys m.2.2).map (renameNode ρ) =
        (T.nonPhys m.2.2).map (renameNode (mergeRename (chainPairs La))) :=
      List.map_congr_left fun u hu => congrNode _ _ u fun p hp => fix p.1 (portB u hu p hp).1 (portB u hu p hp).2
    rw [e,em]
    exact (pm.map _).append_right J
  unfold tag2WriteHub
  split_ifs with h
  · obtain ⟨ρ,fix,A⟩ := T.addsJunctions_tag2WriteBare M m hostIn legs root stem fringe d b decD decE below hostApart
    exact finish ρ _ fix A
  · obtain ⟨ρ,fix,A⟩ := T.addsJunctions_tag2Write M m hostIn legs root stem fringe d b decD decE below
    exact finish ρ _ (fun x hx _ => fix x hx) A

/-- **An old node, renamed by the merge of the chain on the stem of `d`, is among the other nodes of the state of the
sweep** that the preparation of the black leaf petal reaches, and its ports there carry the words of its ports in the
written state. -/
theorem tag2_oldInState (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (oldNP : ∀ v ∈ old, T.physNode v = false) (X : List MacroVertex)
    (St : T.SweepState2 (T.tag2Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (hostIn (M.face d)) (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) :
    ∀ v ∈ old, renameNode (mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
      (sweepName b 0 2)))) v ∈ X := by
  intro v hv
  obtain ⟨-,inB,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have decD : ∀ f ∈ fringe d, f.decoder ∈ T.decoders f.shore := fun f hf => (W.leaves d dB f hf).1
  have decE : ∀ f ∈ fringe (M.face d), f.decoder ∈ T.decoders f.shore := fun f hf => (W.leaves _ eB f hf).1
  have decI := T.tag1Interval_decoders M hostIn fringe d b decD decE
  have vm : v ∈ m.2.2 := W.nodes.symm.subset (List.mem_append_right _ hv)
  have np := oldNP v hv
  obtain ⟨J,e,-⟩ := T.addsJunctions_tag2Prepare M m hostIn legs root stem fringe d b decD
  have v8 : renameNode (mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
      (sweepName b 0 2)))) v ∈ (T.tag2Prepare M hostIn legs root stem fringe d b m).2.2 := by
    have h₀ : v ∈ T.nonPhys m.2.2 := List.mem_filter.mpr ⟨vm,by simp [np]⟩
    have h₁ : renameNode (mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
        (sweepName b 0 2)))) v ∈ T.nonPhys (T.tag2Prepare M hostIn legs root stem fringe d b m).2.2 := by
      rw [e]; exact List.mem_append_left _ (List.mem_map_of_mem h₀)
    exact (List.mem_filter.mp h₁).1
  have np' : T.physNode (renameNode (mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0)
      (sweepName b 0 1) (sweepName b 0 2)))) v) = false := by rw [T.physNode_rename]; exact np
  rcases List.mem_append.mp (St.core.nodes.subset v8) with h | h
  · exfalso
    have ph : T.physNode (renameNode (mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0)
        (sweepName b 0 1) (sweepName b 0 2)))) v) = true := by
      rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact T.physNode_sideNodes _ _ _ _ _ h
        · exact T.physNode_graftSideNodes _ _ _ _ _ h
      · exact T.physNode_path _ decI _ h
    rw [np'] at ph; cases ph
  · exact h

/-- **The ports of the old nodes keep their words through the writer of the black leaf petal**, renamed by the merge of
the chain on the stem of `d` (Section 14): an old node, renamed, is among the other nodes of the sweep, which
carries it unrenamed; the closing and the merge of the host identity keep its ports. -/
theorem tag2Write_oldWord (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (graft : ∃ f ∈ tag1Interval M hostIn fringe d b, f.shore ≠ M.shore (M.face d))
    (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    ∀ v ∈ old, ∀ p ∈ v.2,
      mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)))
          p.1 ∈ (T.tag2Write M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2Write M hostIn legs root stem fringe d b m)
          (mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
            (sweepName b 0 2))) p.1) = macroWord m p.1 := by
  intro v hv
  have vm : v ∈ m.2.2 := W.nodes.symm.subset (List.mem_append_right _ hv)
  have xIn : ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst := fun p hp => W.wf.ports v vm p hp
  set se := M.shore (M.face d) with hse
  set U := tag1SideY M legs root stem d b with hU
  set La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) with hLa
  set V := leafSide (root d) La b 1 with hV
  set fs := tag1Interval M hostIn fringe d b with hfs
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set n := fs.length with hn
  set m₈ := T.tag2Prepare M hostIn legs root stem fringe d b m with hm₈
  set E := sweepEnd2 se b n 8 fs U V vIn with hE
  set mS := T.sweep2 se b m.1.length n 8 fs m₈ U V (hostIn (M.face d)) vIn with hmS
  set mC := T.close2 mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length with hmC
  set τ := sweepTrackName2 se b n 8 fs U V with hτ
  set δ := mergeRename (chainPairs La) with hδ
  set hy := τ (hostIn (M.rot (M.rot (M.face d)))) with hhy
  set hy' := τ U.bin with hhy'
  -- the renamed old node is among the other nodes of the state of the sweep
  obtain ⟨-,X,St₀⟩ := T.tag2Prepare_state M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have St : T.SweepState2 m₈ se U V (hostIn (M.face d)) (hostName (M.name (M.face d))) vIn fs b m.1.length 8 X := St₀
  have vX : renameNode δ v ∈ X :=
    T.tag2_oldInState M m hostIn legs physical old root stem fringe W d bl hub b oldNP X St₀ v hv
  -- the sweep carries it unrenamed, and the closing keeps it
  have K := T.tag2Close_keep M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft X St₀
  dsimp only at K
  obtain ⟨X',Sf₀,tr₀,-,keepC₀,-⟩ := K
  have Sf : T.SweepState2 mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 E.2.2 [] b m.1.length (8 + 2 * n) X' := Sf₀
  have tr : ∀ v ∈ X, sweepTrack2 se b n 8 fs U V v ∈ X' := tr₀
  have keepC : ∀ x ∈ mS.2.1.map Prod.fst, x ∉ [E.1.n,E.2.1.n,E.2.1.ℓ,E.1.ℓ,hostIn (M.face d),E.2.2] →
      x ∈ mC.2.1.map Prod.fst ∧ macroWord mC x = macroWord mS x := keepC₀
  have trW : ∀ v ∈ X, ∀ p ∈ v.2, macroWord mS (τ p.1) = macroWord m₈ p.1 :=
    T.sweep2_trackWord se b m.1.length mates n 8 fs _ U V _ _ vIn X le_rfl St
  have δb : ∀ p ∈ v.2, δ p.1 < b := fun p hp =>
    T.tag2_merge_below M m hostIn legs physical old root stem fringe W d bl hub b hb _ (hb _ (xIn p hp))
  have fixτ : ∀ p ∈ (renameNode δ v).2, τ p.1 = p.1 := by
    intro p hp
    simp only [renameNode,List.mem_map] at hp
    obtain ⟨q,hq,rfl⟩ := hp
    exact tag2_rename_below M fringe hostIn legs root stem d b _ (δb q hq)
  have trv : sweepTrack2 se b n 8 fs U V (renameNode δ v) = renameNode δ v := by
    rw [sweepTrack2_eq]; exact renameNode_eq_self _ _ fixτ
  have vX' : renameNode δ v ∈ X' := trv ▸ tr _ vX
  have portOf : ∀ p ∈ v.2, (δ p.1,p.2) ∈ (renameNode δ v).2 := fun p hp =>
    List.mem_map.mpr ⟨p,hp,rfl⟩
  have wS : ∀ p ∈ v.2, macroWord mS (δ p.1) = macroWord m₈ (δ p.1) := fun p hp => by
    have h := trW _ vX _ (portOf p hp)
    rwa [fixτ _ (portOf p hp)] at h
  have outX : ∀ p ∈ v.2, δ p.1 ∉ [E.1.n,E.2.1.n,E.2.1.ℓ,E.1.ℓ,hostIn (M.face d),E.2.2] := by
    intro p hp h
    refine Sf.xPorts T _ vX' _ (portOf p hp) ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h | h | h | h <;> rw [h] <;>
      simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
  have kC : ∀ p ∈ v.2, δ p.1 ∈ mC.2.1.map Prod.fst ∧ macroWord mC (δ p.1) = macroWord mS (δ p.1) := fun p hp =>
    keepC _ (Sf.xName T _ vX' _ (portOf p hp)) (outX p hp)
  -- the merge of the host identity keeps its ports
  obtain ⟨-,wfC,-⟩ := T.tag2Close_value M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft
  obtain ⟨cC,wy,w₂,a₂⟩ := T.tag2Merge_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft
  obtain ⟨-,-,-,keep₂⟩ := T.removeHostCopy_spec mC wfC hy hy' _ (List.perm_cons_erase cC) wy w₂ a₂
  have hw : T.tag2Write M hostIn legs root stem fringe d b m = mC.mergeRegion [copyNode T.L [hy,hy']] [] [(hy,hy')] :=
    rfl
  intro p hp
  have x8 := T.tag2Prepare_oldWord M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry p.1
    (xIn p hp) (oldPorts v hv p hp)
  have k₂ := keep₂ (δ p.1) (kC p hp).1 (fun e => by
    have h := (fixτ _ (portOf p hp)).trans e
    have := sweepTrackName2_injective se b n 8 fs U V h
    have e' : δ p.1 = sweepName b 0 4 := this
    have := δb p hp
    have := sweepName_ge b 0 4; omega)
  rw [hw]
  exact ⟨k₂.1,k₂.2.trans ((kC p hp).2.trans ((wS p hp).trans x8.2))⟩

/-- **The ports of the old nodes keep their words through the writer of the black leaf petal without grafts**, renamed
by the merge of the chain on the stem of `d` (Section 14). -/
theorem tag2WriteBare_oldWord (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (hq : (T.q : K) ≠ 0) (bare : ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d))
    (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    ∀ v ∈ old, ∀ p ∈ v.2,
      mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)))
          p.1 ∈ (T.tag2WriteBare M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2WriteBare M hostIn legs root stem fringe d b m)
          (mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
            (sweepName b 0 2))) p.1) = macroWord m p.1 := by
  intro v hv
  have vm : v ∈ m.2.2 := W.nodes.symm.subset (List.mem_append_right _ hv)
  have xIn : ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst := fun p hp => W.wf.ports v vm p hp
  have Dm := T.tag2BareMerge_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry hq bare
  obtain ⟨-,X,St₀⟩ := T.tag2Prepare_state M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have D := T.tag2BareClose_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry hq bare X St₀
  dsimp only at Dm D
  obtain ⟨cC,wy,w₂,a₂⟩ := Dm
  obtain ⟨X',Sf₀,tr₀,eV,-,wfC,-,keepC₀,-⟩ := D
  set se := M.shore (M.face d) with hse
  set U := tag1SideY M legs root stem d b with hU
  set La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) with hLa
  set V := leafSide (root d) La b 1 with hV
  set fs := tag1Interval M hostIn fringe d b with hfs
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set n := fs.length with hn
  set m₈ := T.tag2Prepare M hostIn legs root stem fringe d b m with hm₈
  set E := sweepEnd2 se b n 8 fs U V vIn with hE
  set mS := T.sweep2 se b m.1.length n 8 fs m₈ U V (hostIn (M.face d)) vIn with hmS
  set mC := T.closeBare mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length with hmC
  set τ := sweepTrackName2 se b n 8 fs U V with hτ
  set δ := mergeRename (chainPairs La) with hδ
  set hy := τ (hostIn (M.rot (M.rot (M.face d)))) with hhy
  set hy' := τ U.bin with hhy'
  have St : T.SweepState2 m₈ se U V (hostIn (M.face d)) (hostName (M.name (M.face d))) vIn fs b m.1.length 8 X := St₀
  have vX : renameNode δ v ∈ X :=
    T.tag2_oldInState M m hostIn legs physical old root stem fringe W d bl hub b oldNP X St₀ v hv
  have Sf : T.SweepState2 mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 E.2.2 [] b m.1.length (8 + 2 * n) X' := Sf₀
  have tr : ∀ v ∈ X, sweepTrack2 se b n 8 fs U V v ∈ X' := tr₀
  have keepC : ∀ x ∈ mS.2.1.map Prod.fst,
      x ∉ [E.2.1.n,E.2.1.ℓ,hostIn (M.face d),E.2.1.y₂,E.1.n,E.1.ℓ,E.2.2] →
      x ∈ mC.2.1.map Prod.fst ∧ macroWord mC x = macroWord mS x := keepC₀
  have trW : ∀ v ∈ X, ∀ p ∈ v.2, macroWord mS (τ p.1) = macroWord m₈ p.1 :=
    T.sweep2_trackWord se b m.1.length mates n 8 fs _ U V _ _ vIn X le_rfl St
  have δb : ∀ p ∈ v.2, δ p.1 < b := fun p hp =>
    T.tag2_merge_below M m hostIn legs physical old root stem fringe W d bl hub b hb _ (hb _ (xIn p hp))
  have fixτ : ∀ p ∈ (renameNode δ v).2, τ p.1 = p.1 := by
    intro p hp
    simp only [renameNode,List.mem_map] at hp
    obtain ⟨q,hq,rfl⟩ := hp
    exact tag2_rename_below M fringe hostIn legs root stem d b _ (δb q hq)
  have trv : sweepTrack2 se b n 8 fs U V (renameNode δ v) = renameNode δ v := by
    rw [sweepTrack2_eq]; exact renameNode_eq_self _ _ fixτ
  have vX' : renameNode δ v ∈ X' := trv ▸ tr _ vX
  have portOf : ∀ p ∈ v.2, (δ p.1,p.2) ∈ (renameNode δ v).2 := fun p hp =>
    List.mem_map.mpr ⟨p,hp,rfl⟩
  have wS : ∀ p ∈ v.2, macroWord mS (δ p.1) = macroWord m₈ (δ p.1) := fun p hp => by
    have h := trW _ vX _ (portOf p hp)
    rwa [fixτ _ (portOf p hp)] at h
  have y₂Eq : E.2.1.y₂ = sweepName b 1 2 := by rw [eV]; rfl
  have outX : ∀ p ∈ v.2, δ p.1 ∉ [E.2.1.n,E.2.1.ℓ,hostIn (M.face d),E.2.1.y₂,E.1.n,E.1.ℓ,E.2.2] := by
    intro p hp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h | h | h | h | h
    · refine Sf.xPorts T _ vX' _ (portOf p hp) ?_
      show δ p.1 ∈ _
      rw [h]; simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
    · refine Sf.xPorts T _ vX' _ (portOf p hp) ?_
      show δ p.1 ∈ _
      rw [h]; simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
    · refine Sf.xPorts T _ vX' _ (portOf p hp) ?_
      show δ p.1 ∈ _
      rw [h]; simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
    · rw [y₂Eq] at h
      have := δb p hp
      have := sweepName_ge b 1 2
      omega
    · refine Sf.xPorts T _ vX' _ (portOf p hp) ?_
      show δ p.1 ∈ _
      rw [h]; simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
    · refine Sf.xPorts T _ vX' _ (portOf p hp) ?_
      show δ p.1 ∈ _
      rw [h]; simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
    · refine Sf.xPorts T _ vX' _ (portOf p hp) ?_
      show δ p.1 ∈ _
      rw [h]; simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
  have kC : ∀ p ∈ v.2, δ p.1 ∈ mC.2.1.map Prod.fst ∧ macroWord mC (δ p.1) = macroWord mS (δ p.1) := fun p hp =>
    keepC _ (Sf.xName T _ vX' _ (portOf p hp)) (outX p hp)
  obtain ⟨-,-,-,keep₂⟩ := T.removeHostCopy_spec mC wfC hy hy' _ (List.perm_cons_erase cC) wy w₂ a₂
  have hw : T.tag2WriteBare M hostIn legs root stem fringe d b m =
      mC.mergeRegion [copyNode T.L [hy,hy']] [] [(hy,hy')] := rfl
  intro p hp
  have x8 := T.tag2Prepare_oldWord M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry p.1
    (xIn p hp) (oldPorts v hv p hp)
  have k₂ := keep₂ (δ p.1) (kC p hp).1 (fun e => by
    have h := (fixτ _ (portOf p hp)).trans e
    have := sweepTrackName2_injective se b n 8 fs U V h
    have e' : δ p.1 = sweepName b 0 4 := this
    have := δb p hp
    have := sweepName_ge b 0 4; omega)
  rw [hw]
  exact ⟨k₂.1,k₂.2.trans ((kC p hp).2.trans ((wS p hp).trans x8.2))⟩

/-- **The ports of the old nodes keep their words through the writer of the black leaf petal with a hub of degree at
least three**, renamed by the merge of the chain on the stem of `d` (Section 14). -/
theorem tag2WriteHub_oldWord (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (hq : (T.q : K) ≠ 0) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    ∀ v ∈ old, ∀ p ∈ v.2,
      mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)))
          p.1 ∈ (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m)
          (mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
            (sweepName b 0 2))) p.1) = macroWord m p.1 := by
  unfold tag2WriteHub
  split_ifs with h
  · exact T.tag2WriteBare_oldWord M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry hq h oldNP
      oldPorts
  · push Not at h
    exact T.tag2Write_oldWord M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry h oldNP oldPorts

/-! ## The writers of the black leaf petal extend the word program -/

/-- The leaf preparation extends the program. -/
theorem progExtends_leafPrepare (m : Macro) (s : Bool) (r : ℕ) (La : List StripLink) (base K e₀ : ℕ) :
    ProgExtends m (T.leafPrepare m s r La base K e₀) :=
  ProgExtends.of_eq rfl

/-- Grafting before a plane extends the program. -/
theorem progExtends_graftBefore (m : Macro) (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ)
    (others : List ℕ) : ProgExtends m (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others) :=
  ProgExtends.of_eq rfl

/-- Grafting after a plane extends the program. -/
theorem progExtends_graftAfter (m : Macro) (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ)
    (others : List ℕ) : ProgExtends m (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others) :=
  ProgExtends.of_eq rfl

/-- Deleting a loop extends the program. -/
theorem progExtends_deleteLoop (m : Macro) (s : Bool) (ℓA h : ℕ) (ox : List ℕ) :
    ProgExtends m (T.deleteLoop m s ℓA h ox) :=
  ProgExtends.of_eq rfl

/-- Deleting a face extends the program. -/
theorem progExtends_deleteFace (m : Macro) (s : Bool) (ℓA ℓQ h₁ h₂ : ℕ) (ox oy : List ℕ) :
    ProgExtends m (T.deleteFace m s ℓA ℓQ h₁ h₂ ox oy) :=
  ProgExtends.of_eq rfl

/-- **The sweep of the black leaf petal only extends the word program.** -/
theorem progExtends_sweep2 (s : Bool) (base e₀ : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro)
    (U : SlideSide) (V : GraftSide) (uIn vIn : ℕ), ProgExtends m (T.sweep2 s base e₀ n k fs m U V uIn vIn) := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn vIn; exact ProgExtends.refl m
  | succ n ih =>
      intro k fs m U V uIn vIn
      rcases fs with _ | ⟨f,rest⟩
      · exact ProgExtends.refl m
      · simp only [sweep2]
        split_ifs
        · exact (T.progExtends_slideAfterJ _ _ _ _ _ _ _ _).trans (ih _ _ _ _ _ _ _)
        · exact ((T.progExtends_passOpt _ _ _ _ _ _ _ _ _ _ _ _).trans
            (T.progExtends_graftBefore _ _ _ _ _ _ _ _ _ _ _ _ _)).trans (ih _ _ _ _ _ _ _)

/-- **The sweep of the black leaf petal whose hub has degree two only extends the word program.** -/
theorem progExtends_sweepT (s : Bool) (base e₀ : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro)
    (U V : GraftSide) (uIn vIn : ℕ), ProgExtends m (T.sweepT s base e₀ n k fs m U V uIn vIn) := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn vIn; exact ProgExtends.refl m
  | succ n ih =>
      intro k fs m U V uIn vIn
      rcases fs with _ | ⟨f,rest⟩
      · exact ProgExtends.refl m
      · simp only [sweepT]
        split_ifs
        · exact (T.progExtends_graftAfter _ _ _ _ _ _ _ _ _ _ _ _ _).trans (ih _ _ _ _ _ _ _)
        · exact ((T.progExtends_passOpt _ _ _ _ _ _ _ _ _ _ _ _).trans
            (T.progExtends_graftBefore _ _ _ _ _ _ _ _ _ _ _ _ _)).trans (ih _ _ _ _ _ _ _)

/-- The double closing extends the program. -/
theorem progExtends_close2 (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base k e₀ : ℕ) :
    ProgExtends m (T.close2 m s U V uIn w base k e₀) := by
  unfold close2
  exact ((T.progExtends_clearOpt _ _ _ _ _ _ _ _).trans (T.progExtends_clearOpt _ _ _ _ _ _ _ _)).trans
    (T.progExtends_deleteFace _ _ _ _ _ _ _ _)

/-- The bare closing extends the program. -/
theorem progExtends_closeBare (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base k e₀ : ℕ) :
    ProgExtends m (T.closeBare m s U V uIn w base k e₀) := by
  unfold closeBare
  exact ((progExtends_mergeRegion (ProgExtends.refl m) _ _ _).trans (T.progExtends_clearOpt _ _ _ _ _ _ _ _)).trans
    (T.progExtends_deleteLoop _ _ _ _ _)

/-- **The preparation of the black leaf petal only extends the word program.** -/
theorem progExtends_tag2Prepare (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    ProgExtends m (T.tag2Prepare M hostIn legs root stem fringe d b m) := by
  unfold tag2Prepare
  dsimp only
  refine ProgExtends.trans ?_ (T.progExtends_sideBY _ _ _ _ _ _ _ _ _)
  refine ProgExtends.trans ?_ (T.progExtends_sideA _ _ _ _ _ _ _ _)
  refine ProgExtends.trans ?_ (T.progExtends_leafPrepare _ _ _ _ _ _ _)
  refine ProgExtends.trans ?_ (T.progExtends_passOpt _ _ _ _ _ _ _ _ _ _ _ _)
  refine ProgExtends.trans ?_ (progExtends_replaceRegion _ _ _ _ _)
  refine ProgExtends.trans ?_ (progExtends_replaceRegion _ _ _ _ _)
  exact ⟨[.empty],rfl⟩

/-- **The writer of the black leaf petal with grafts only extends the word program.** -/
theorem progExtends_tag2Write (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    ProgExtends m (T.tag2Write M hostIn legs root stem fringe d b m) := by
  unfold tag2Write
  dsimp only
  exact progExtends_mergeRegion (((T.progExtends_tag2Prepare M hostIn legs root stem fringe d b m).trans
    (T.progExtends_sweep2 _ _ _ _ _ _ _ _ _ _ _)).trans (T.progExtends_close2 _ _ _ _ _ _ _ _ _)) _ _ _

/-- **The writer of the black leaf petal without grafts only extends the word program.** -/
theorem progExtends_tag2WriteBare (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    ProgExtends m (T.tag2WriteBare M hostIn legs root stem fringe d b m) := by
  unfold tag2WriteBare
  dsimp only
  exact progExtends_mergeRegion (((T.progExtends_tag2Prepare M hostIn legs root stem fringe d b m).trans
    (T.progExtends_sweep2 _ _ _ _ _ _ _ _ _ _ _)).trans (T.progExtends_closeBare _ _ _ _ _ _ _ _ _)) _ _ _

/-- **The writer of the black leaf petal with a hub of degree at least three only extends the word program.** -/
theorem progExtends_tag2WriteHub (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    ProgExtends m (T.tag2WriteHub M hostIn legs root stem fringe d b m) := by
  unfold tag2WriteHub
  split_ifs
  · exact T.progExtends_tag2WriteBare M hostIn legs root stem fringe d b m
  · exact T.progExtends_tag2Write M hostIn legs root stem fringe d b m

end ReplayTable

end SymPlGH.Record.Direct
