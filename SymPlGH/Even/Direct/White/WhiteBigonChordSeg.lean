module

public import SymPlGH.Even.Direct.White.WhiteBigonChordUnfold

/-!
# The white bigon read as one chord, with its host passage unfolded

See Theorem 14.10. The identity (WB) on the drawing (`chord_region`) writes one
host passage of the word `W` over the segment `P_x Y₁` of the merged face; the splice unfolds it at once over that
segment (`unfold_segment`): every corner of the segment, the surviving `P` first, gets one strip of `W` on its stem and
one grouping junction after it; the corners keep their host ribbons, the first one reading the host ribbon `a` of the
deleted `P`, the last one writing the host ribbon `c` that the surviving `Q` now reads (`chord_seg_region`). No host
passage persists.

* `ReplayTable.chordUnfolded`, `chordUnfoldedInner`: the new region and its summed ribbons.
* `ReplayTable.chord_seg_region`: the old region of the chord together with the corners of `Y₁` is `q⁻¹` times the
  unfolded new region, at every colouring of the other ribbons.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- A node whose ports are fixed by a renaming is fixed by it. -/
theorem renameNode_of_fix (σ : ℕ → ℕ) (v : MacroVertex) (fix : ∀ p ∈ v.2, σ p.1 = p.1) : renameNode σ v = v := by
  obtain ⟨l,ps⟩ := v
  simp only [renameNode]
  congr 1
  conv_rhs => rw [← List.map_id ps]
  exact List.map_congr_left fun p hp => by simp [fix p hp]

/-- The ribbons summed in the unfolded new region of the chord: the input `w` of the interior, the interior, the host
ribbon `c` read by the surviving `Q`, and the new ribbons of the unfolded segment. -/
def chordUnfoldedInner (n : ChordNames) (IO : List ℕ) (ts : List SegTerm) : List ℕ :=
  [n.w] ++ IO ++ n.c :: unfoldInner (ts.map SegTerm.xOut)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The new region of the chord with its passage unfolded** (Theorem 14.10): the COPY nodes without the roots of the
deleted stems, the interior writing `e₁`, the surviving `Q` reading `c`, and the segment with one strip and one
junction at every corner, the first corner reading `a`, the last writing `c`. -/
def chordUnfolded (legsX legsY : List ℕ) (Onew : List MacroVertex) (n : ChordNames) (e₀ aW : ℕ)
    (ts : List SegTerm) : List MacroVertex :=
  [copyNode T.L (legsX.erase n.rx),copyNode T.L (legsY.erase n.ry)] ++ Onew ++
    cornerNode (T.L.corner true) n.ly₁ n.c n.b :: T.unfoldNodes e₀ aW n.a n.w n.c n.e₃ (ts.map SegTerm.xOut)

/-- **The white bigon as one chord, its passage unfolded** (Theorem 14.10): the old region of the chord with the
corners of the rest `Y₁` of the segment, summed over its ribbons and the host ribbons of the segment, is `q⁻¹` times
the unfolded new region at every colouring of the other ribbons. The segment starts with the surviving `P`
(`t₁`: leg `lx₂`, host ribbon `d`) and ends at the host ribbon `c`. -/
theorem chord_seg_region (ws : WordProgram) (word : ℕ → Word) (n : ChordNames) (legsX legsY IO : List ℕ)
    (Oold : List MacroVertex) (U W : Word) (e₀ aW : ℕ) (empty : ws.word e₀ = []) (hW : ws.word aW = W)
    (t₁ : SegTerm) (rest : List SegTerm) (s₁ : t₁.shore = false) (r₁ : t₁.r = n.lx₂) (o₁ : t₁.out = n.d)
    (last : segFinish n.a' (t₁ :: rest) = n.c)
    (ndOld : (n.oldInner IO).Nodup) (ndNew : (n.newInner IO).Nodup)
    (bnd : ∀ e ∈ [n.e₁,n.e₃,n.lx₂,n.ly₁,n.a,n.b,n.c,n.d], e ∉ n.oldInner IO ∧ e ∉ n.newInner IO)
    (ndX : legsX.Nodup) (rxX : n.rx ∈ legsX) (lxX : n.lx₂ ∈ legsX)
    (ndY : legsY.Nodup) (ryY : n.ry ∈ legsY) (lyY : n.ly₁ ∈ legsY)
    (xApart : ∀ e ∈ legsX, e ≠ n.rx → e ∉ n.oldInner IO ∧ e ∉ n.newInner IO)
    (yApart : ∀ e ∈ legsY, e ≠ n.ry → e ∉ n.oldInner IO ∧ e ∉ n.newInner IO)
    (oldAway : ∀ e ∈ portList Oold, e ∈ n.oldInner IO → e = n.u ∨ e = n.w ∨ e ∈ IO)
    (segNd : (n.c' :: n.e₃ :: n.a :: n.w :: n.a' :: (t₁ :: rest).flatMap SegTerm.names).Nodup)
    (segChord : ∀ e ∈ (t₁ :: rest).flatMap SegTerm.names, e ∉ n.oldInner IO ∧ e ∉ n.newInner IO)
    (segOut : ∀ e ∈ legsX ++ legsY ++ portList Oold ++ [n.ly₁,n.b,n.e₁], e ∉ n.a' :: n.c' :: segInner (t₁ :: rest))
    (wrx : word n.rx = [(T.L.strand false,false)]) (wlx₁ : word n.lx₁ = [(T.L.strand false,false)])
    (wry : word n.ry = [(T.L.strand true,false)]) (wly₂ : word n.ly₂ = [(T.L.strand true,false)])
    (wu : word n.u = U) (we₁ : word n.e₁ = U) (ww : word n.w = W) (we₃ : word n.e₃ = W)
    (wh₁ : word n.h₁ = [(T.L.host,false)]) (wh₂ : word n.h₂ = [(T.L.host,false)])
    (wa' : word n.a' = [(T.L.host,false)]) (wc' : word n.c' = [(T.L.host,false)])
    (wa : word n.a = [(T.L.host,false)]) (wb : word n.b = [(T.L.host,false)])
    (wly₁ : word n.ly₁ = [(T.L.strand true,false)])
    (wts : ∀ t ∈ t₁ :: rest, word t.r = [(T.L.strand t.shore,false)] ∧ word t.ℓ = [(T.L.strand t.shore,false)] ∧
      word t.out = [(T.L.host,false)] ∧ word t.yo = W)
    (wtsXY : ∀ t ∈ (t₁ :: rest).dropLast, word t.x = [(T.L.host,false)] ∧ word t.y = W)
    (oldU : ∀ a ∈ U, a.1 ∈ T.oldLetters) (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters) (based : PathChain T.letterPath 1 W)
    (natural : ∀ c : ℕ → List ℕ, IsNaturalMap T.old.dim T.q (T.pass false) W U (fun n' m =>
      regionValue T.alphabet ws word IO Oold (Function.update (Function.update c n.u n') n.w m)))
    (c : ℕ → List ℕ)
    (valid : ∀ e ∈ n.e₁ :: n.e₃ :: n.lx₂ :: n.ly₁ :: n.a :: n.b :: rest.map SegTerm.r,
      Valid T.alphabet.dim (word e) (c e)) :
    regionValue T.alphabet ws word ((t₁ :: rest).map SegTerm.out ++ n.oldInner IO)
        (segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n) c =
      (T.q : K)⁻¹ * regionValue T.alphabet ws word (chordUnfoldedInner n IO (t₁ :: rest))
        (T.chordUnfolded legsX legsY (chordInterior n Oold) n e₀ aW (t₁ :: rest)) c := by
  set ts := t₁ :: rest with hts
  set B := n.e₁ :: n.e₃ :: n.lx₂ :: n.ly₁ :: n.a :: n.b :: rest.map SegTerm.r with hB
  -- the names of the segment
  have wt₁ := wts t₁ List.mem_cons_self
  rw [s₁,r₁,o₁] at wt₁
  obtain ⟨wlx₂,-,wd,-⟩ := wt₁
  have wcc : word n.c = [(T.L.host,false)] := by
    rw [← last]
    obtain ⟨u,hu,eu⟩ := List.mem_map.mp (segFinish_mem n.a' ts (List.cons_ne_nil _ _))
    rw [← eu]; exact (wts u hu).2.2.1
  have segNames := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
    (List.nodup_cons.mp segNd).2).2).2).2).2
  have outsNd : (ts.map SegTerm.out).Nodup := segNames.sublist (outs_sublist ts)
  -- the interior after the splice
  have uIO : n.u ∉ IO := by
    intro h
    have := (List.nodup_append.mp (List.nodup_append.mp ndOld).1).2.2 n.u (by simp [ChordNames.colourSums]) n.u h
    exact this rfl
  have e₁IO : n.e₁ ∉ IO := fun h => (bnd n.e₁ (by simp)).1
    (List.mem_append_left _ (List.mem_append_right _ h))
  have rename : ∀ c' : ℕ → List ℕ, regionValue T.alphabet ws word IO (chordInterior n Oold) c' =
      regionValue T.alphabet ws word IO Oold (Function.update c' n.u (c' n.e₁)) :=
    T.regionValue_chordInterior ws word word n IO Oold uIO e₁IO (fun _ _ => rfl) (fun _ _ _ => rfl)
      (by rw [we₁,wu])
  have newAway : ∀ e ∈ portList (chordInterior n Oold), e ∈ n.newInner IO → e = n.w ∨ e ∈ IO := by
    intro e he hnew
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp he
    obtain ⟨v₀,hv₀,rfl⟩ := List.mem_map.mp hv
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    obtain ⟨p₀,hp₀,rfl⟩ := List.mem_map.mp hp'
    have pin : p₀.1 ∈ portList Oold := List.mem_flatMap.mpr ⟨v₀,hv₀,List.mem_map_of_mem hp₀⟩
    by_cases h : p₀.1 = n.u
    · have e1 : (if p₀.1 = n.u then n.e₁ else p₀.1) = n.e₁ := ite_eq_left h
      simp only [e1] at hnew
      exact absurd hnew (bnd n.e₁ (by simp)).2
    · have e1 : (if p₀.1 = n.u then n.e₁ else p₀.1) = p₀.1 := ite_eq_right h
      simp only [e1] at hnew ⊢
      simp only [ChordNames.newInner,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hnew
      rcases hnew with (e | e) | (e | e)
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd List.mem_cons_self (e ▸ segOut _ (by simp [pin]))
      · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) (e ▸ segOut _ (by simp [pin]))
  -- the colours of a valid colouring at one-letter ribbons
  have col : ∀ (c' : ℕ → List ℕ) (e a : ℕ), Valid T.alphabet.dim (word e) (c' e) → word e = [(a,false)] →
      T.alphabet.dim a = T.q → ∃ i : Fin T.q, c' e = [i.val] := fun c' e a v we hq =>
    T.colour_of_valid word c' e a v we hq
  have cMem : n.c ∈ ts.map SegTerm.out := last ▸ segFinish_mem n.a' ts (List.cons_ne_nil _ _)
  have dMem : n.d ∈ ts.map SegTerm.out := by rw [← o₁]; exact List.mem_map_of_mem List.mem_cons_self
  -- step 1: the chord (WB) inside the region with the corners of the rest of the segment
  have away₁ : ∀ v ∈ segCorners T.L n.d rest, ∀ e, e ∈ n.oldInner IO ∨ e ∈ n.newInner IO →
      e ∉ v.2.map Prod.fst := by
    intro v hv e he hp
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    rcases segCorners_ports T.L n.d rest v hv p hp' with h₁ | h₁
    · rw [h₁] at he
      rcases he with he | he
      · exact (bnd n.d (by simp)).1 he
      · exact (bnd n.d (by simp)).2 he
    · obtain ⟨u,hu,hu'⟩ := List.mem_flatMap.mp h₁
      have := segChord p.1 (List.mem_flatMap.mpr ⟨u,List.mem_cons_of_mem _ hu,hu'⟩)
      rcases he with he | he
      · exact this.1 he
      · exact this.2 he
  have local₁ : ∀ c' : ℕ → List ℕ, (∀ e, e ∈ B ∨ e ∈ ts.map SegTerm.out → Valid T.alphabet.dim (word e) (c' e)) →
      regionValue T.alphabet ws word (n.oldInner IO) (T.chordOld legsX legsY Oold n) c' =
        (T.q : K)⁻¹ * regionValue T.alphabet ws word (n.newInner IO)
          (T.chordNew legsX legsY (chordInterior n Oold) n) c' := by
    intro c' v'
    obtain ⟨x,cx⟩ := col c' n.lx₂ _ (v' _ (Or.inl (by simp [hB]))) wlx₂ (T.dim_strand _)
    obtain ⟨y,cy⟩ := col c' n.ly₁ _ (v' _ (Or.inl (by simp [hB]))) wly₁ (T.dim_strand _)
    obtain ⟨α,ca⟩ := col c' n.a _ (v' _ (Or.inl (by simp [hB]))) wa T.dim_host
    obtain ⟨β,cb⟩ := col c' n.b _ (v' _ (Or.inl (by simp [hB]))) wb T.dim_host
    obtain ⟨γ,cc⟩ := col c' n.c _ (v' _ (Or.inr cMem)) wcc T.dim_host
    obtain ⟨δ,cd⟩ := col c' n.d _ (v' _ (Or.inr dMem)) wd T.dim_host
    have vt : Valid T.alphabet.dim U (c' n.e₁) := we₁ ▸ v' n.e₁ (Or.inl (by simp [hB]))
    have vs : Valid T.alphabet.dim W (c' n.e₃) := we₃ ▸ v' n.e₃ (Or.inl (by simp [hB]))
    exact T.chord_region ws word word n legsX legsY IO Oold (chordInterior n Oold) U W ndOld ndNew bnd ndX rxX lxX
      ndY ryY lyY xApart yApart oldAway newAway wrx wlx₁ wry wly₂ wu we₁ ww we₃ wh₁ wh₂ ww we₃ wa' wc' wa wcc oldU
      oldW based c' (natural c') rename x y α β γ δ cx cy ca cb cc cd vt vs
  rw [regionValue_replace T.alphabet ws word B (ts.map SegTerm.out) (n.oldInner IO) (n.newInner IO)
    (segCorners T.L n.d rest) (T.chordOld legsX legsY Oold n) (T.chordNew legsX legsY (chordInterior n Oold) n)
    (T.q : K)⁻¹ outsNd away₁ local₁ c valid]
  congr 1
  -- step 2: the passage over the segment unfolds
  have segFin : segFinish n.a' ts = n.c := last
  have startSeg : segCorners T.L n.a' ts =
      cornerNode (T.L.corner false) n.lx₂ n.a' n.d :: segCorners T.L n.d rest := by
    rw [hts]; simp only [segCorners,s₁,r₁,o₁]
  have p1 : (ts.map SegTerm.out ++ n.newInner IO).Perm (([n.w] ++ IO ++ [n.c']) ++ (n.a' :: ts.map SegTerm.out)) := by
    simp only [ChordNames.newInner]
    refine List.perm_append_comm.trans ?_
    simp only [List.append_assoc,List.cons_append,List.nil_append,List.singleton_append]
    exact List.Perm.cons _ (List.Perm.append_left _ (List.Perm.swap _ _ _))
  have nd1 : (ts.map SegTerm.out ++ n.newInner IO).Nodup :=
    List.nodup_append.mpr ⟨outsNd,ndNew,fun a ha b hb e => by
      subst e
      exact (segChord a (segInner_sub_names (out_mem_segInner ha))).2 hb⟩
  have p2 : (segCorners T.L n.d rest ++ T.chordNew legsX legsY (chordInterior n Oold) n).Perm
      (([copyNode T.L (legsX.erase n.rx),copyNode T.L (legsY.erase n.ry)] ++ chordInterior n Oold ++
          [cornerNode (T.L.corner true) n.ly₁ n.c' n.b]) ++
        (hostPassNode T.hostPass ⟨n.a,n.a',segFinish n.a' ts,n.c',n.w,n.e₃⟩ :: segCorners T.L n.a' ts)) := by
    rw [segFin,startSeg]
    simp only [chordNew,chordJoin,ChordNames.passage]
    refine List.perm_append_comm.trans (List.Perm.of_eq ?_)
    simp only [List.append_assoc,List.cons_append,List.nil_append,List.singleton_append]
  rw [regionValue_perm_internal T.alphabet ws word _ p1 nd1 c,regionValue_perm_nodes T.alphabet ws word _ p2 c]
  have ndI₂ : ([n.w] ++ IO ++ [n.c']).Nodup := ndNew.sublist (by
    simp only [ChordNames.newInner,List.append_assoc]
    exact List.Sublist.append_left (List.Sublist.append_left (.cons _ (List.Sublist.refl _)) _) _)
  have segOutIn : ∀ e ∈ legsX ++ legsY ++ portList Oold ++ [n.ly₁,n.b,n.e₁],
      e ∉ n.a' :: ts.map SegTerm.out ∧ e ∉ unfoldInner (ts.map SegTerm.xOut) ∧ e ≠ n.c' := fun e he =>
    ⟨fun h => by
      rcases List.mem_cons.mp h with h | h
      · exact segOut e he (h ▸ List.mem_cons_self)
      · exact segOut e he (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (out_mem_segInner h))),
     fun h => segOut e he (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (unfoldInner_xOut_sub ts e h))),
     fun h => segOut e he (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have c'Seg : n.c' ∉ n.a' :: ts.map SegTerm.out ∧ n.c' ∉ unfoldInner (ts.map SegTerm.xOut) := by
    have h := List.nodup_cons.mp segNd
    simp only [List.mem_cons,not_or] at h
    obtain ⟨⟨-,-,-,ca',cn⟩,-⟩ := h
    exact ⟨fun hm => by
      rcases List.mem_cons.mp hm with hm | hm
      · exact ca' hm
      · exact cn (segInner_sub_names (out_mem_segInner hm)),
     fun hm => cn (segInner_sub_names (unfoldInner_xOut_sub ts _ hm))⟩
  have away₂ : ∀ v ∈ [copyNode T.L (legsX.erase n.rx),copyNode T.L (legsY.erase n.ry)] ++ chordInterior n Oold ++
      [cornerNode (T.L.corner true) n.ly₁ n.c' n.b], ∀ e, e ∈ n.a' :: ts.map SegTerm.out ∨
        e ∈ unfoldInner (ts.map SegTerm.xOut) → e ∉ v.2.map Prod.fst := by
    intro v hv e he hp
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    have pOut : p.1 ∈ legsX ++ legsY ++ portList Oold ++ [n.ly₁,n.b,n.e₁] ∨ p.1 = n.c' := by
      rcases List.mem_append.mp hv with hv | hv
      · rcases List.mem_append.mp hv with hv | hv
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
          rcases hv with rfl | rfl
          · simp only [copyNode,List.mem_map] at hp'
            obtain ⟨e',he',rfl⟩ := hp'
            exact Or.inl (by simp [List.mem_of_mem_erase he'])
          · simp only [copyNode,List.mem_map] at hp'
            obtain ⟨e',he',rfl⟩ := hp'
            exact Or.inl (by simp [List.mem_of_mem_erase he'])
        · obtain ⟨v₀,hv₀,rfl⟩ := List.mem_map.mp hv
          obtain ⟨p₀,hp₀,rfl⟩ := List.mem_map.mp hp'
          have pin : p₀.1 ∈ portList Oold := List.mem_flatMap.mpr ⟨v₀,hv₀,List.mem_map_of_mem hp₀⟩
          by_cases h : p₀.1 = n.u
          · exact Or.inl (by simp [h])
          · exact Or.inl (by simp [h,pin])
      · simp only [List.mem_singleton] at hv
        subst hv
        simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp'
        rcases hp' with rfl | rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inr rfl
        · exact Or.inl (by simp)
    rcases pOut with h | h
    · rcases he with he | he
      · exact (segOutIn _ h).1 he
      · exact (segOutIn _ h).2.1 he
    · rw [h] at he
      rcases he with he | he
      · exact c'Seg.1 he
      · exact c'Seg.2 he
  have local₂ : ∀ c' : ℕ → List ℕ, (∀ e, e ∈ B ∨ e ∈ [n.w] ++ IO ++ [n.c'] → Valid T.alphabet.dim (word e) (c' e)) →
      regionValue T.alphabet ws word (n.a' :: ts.map SegTerm.out)
          (hostPassNode T.hostPass ⟨n.a,n.a',segFinish n.a' ts,n.c',n.w,n.e₃⟩ :: segCorners T.L n.a' ts) c' =
        1 * regionValue T.alphabet ws word (unfoldInner (ts.map SegTerm.xOut))
          (T.unfoldNodes e₀ aW n.a n.w n.c' n.e₃ (ts.map SegTerm.xOut)) c' := by
    intro c' v'
    rw [one_mul]
    refine T.unfold_segment ws word W e₀ aW empty hW oldW based ts n.a n.a' n.c' n.w n.e₃ c' (List.cons_ne_nil _ _)
      segNd wts wtsXY wa wc' wa' ww we₃ fun e he => ?_
    simp only [List.mem_cons] at he
    rcases he with rfl | rfl | rfl | rfl | he
    · exact v' _ (Or.inl (by simp [hB]))
    · exact v' _ (Or.inr (by simp))
    · exact v' _ (Or.inr (by simp))
    · exact v' _ (Or.inl (by simp [hB]))
    · rw [hts,List.map_cons,r₁] at he
      rcases List.mem_cons.mp he with he | he
      · rw [he]; exact v' _ (Or.inl (by simp [hB]))
      · exact v' _ (Or.inl (by simp [hB,he]))
  rw [regionValue_replace T.alphabet ws word B ([n.w] ++ IO ++ [n.c']) (n.a' :: ts.map SegTerm.out)
    (unfoldInner (ts.map SegTerm.xOut))
    ([copyNode T.L (legsX.erase n.rx),copyNode T.L (legsY.erase n.ry)] ++ chordInterior n Oold ++
      [cornerNode (T.L.corner true) n.ly₁ n.c' n.b])
    (hostPassNode T.hostPass ⟨n.a,n.a',segFinish n.a' ts,n.c',n.w,n.e₃⟩ :: segCorners T.L n.a' ts)
    (T.unfoldNodes e₀ aW n.a n.w n.c' n.e₃ (ts.map SegTerm.xOut)) 1 ndI₂ away₂ local₂ c valid,one_mul]
  -- step 3: the surviving `Q` reads the host ribbon `c` again
  have tsNames : (ts.flatMap SegTerm.names).Nodup := segNames
  have headApart := List.nodup_cons.mp segNd
  simp only [List.mem_cons,not_or] at headApart
  obtain ⟨⟨c'e₃,c'a,c'w,c'a',c'n⟩,hd₂⟩ := headApart
  have hd₃ := List.nodup_cons.mp hd₂
  simp only [List.mem_cons,not_or] at hd₃
  obtain ⟨⟨e₃a,e₃w,e₃a',e₃n⟩,hd₄⟩ := hd₃
  have hd₅ := List.nodup_cons.mp hd₄
  simp only [List.mem_cons,not_or] at hd₅
  obtain ⟨⟨aw,aa',an⟩,hd₆⟩ := hd₅
  have hd₇ := List.nodup_cons.mp hd₆
  simp only [List.mem_cons,not_or] at hd₇
  obtain ⟨⟨wa',wn⟩,-⟩ := hd₇
  have cIn : n.c ∈ ts.flatMap SegTerm.names := segInner_sub_names (out_mem_segInner cMem)
  have cOut : ∃ u ∈ ts, u.out = n.c := by
    obtain ⟨u,hu,eu⟩ := List.mem_map.mp cMem
    exact ⟨u,hu,eu⟩
  obtain ⟨uc,huc,euc⟩ := cOut
  have fixOf : ∀ e, e ≠ n.c' → e ≠ n.c → Equiv.swap n.c' n.c e = e := fun e h₁ h₂ =>
    Equiv.swap_apply_of_ne_of_ne h₁ h₂
  have cNot : ∀ e ∈ legsX ++ legsY ++ portList Oold ++ [n.ly₁,n.b,n.e₁], e ≠ n.c' ∧ e ≠ n.c := fun e he =>
    ⟨(segOutIn e he).2.2,fun h => (segOutIn e he).1 (List.mem_cons_of_mem _ (h ▸ cMem))⟩
  have fieldFix : ∀ t ∈ ts, ∀ e ∈ [t.r,t.ℓ,t.x,t.yo,t.y], Equiv.swap n.c' n.c e = e := by
    intro t ht e he
    refine fixOf e (fun h => c'n ?_) (fun h => names_out_apart ts tsNames t ht uc huc e he (h.trans euc.symm))
    rw [← h]
    refine List.mem_flatMap.mpr ⟨t,ht,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with h' | h' | h' | h' | h' <;> simp [SegTerm.names,h']
  have dropOut : ∀ t ∈ ts.dropLast, Equiv.swap n.c' n.c t.out = t.out := fun t ht =>
    fixOf _ (fun h => c'n (h ▸ List.mem_flatMap.mpr ⟨t,List.mem_of_mem_dropLast ht,by simp [SegTerm.names]⟩))
      (fun h => out_ne_finish n.a' ts outsNd t ht (h.trans segFin.symm))
  have fixR : ∀ u ∈ ts.map SegTerm.xOut, Equiv.swap n.c' n.c u.r = u.r ∧ Equiv.swap n.c' n.c u.ℓ = u.ℓ ∧
      Equiv.swap n.c' n.c u.yo = u.yo := by
    intro u hu
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    exact ⟨fieldFix t ht _ (by simp [SegTerm.xOut]),fieldFix t ht _ (by simp [SegTerm.xOut]),
      fieldFix t ht _ (by simp [SegTerm.xOut])⟩
  have fixXY : ∀ u ∈ (ts.map SegTerm.xOut).dropLast, Equiv.swap n.c' n.c u.x = u.x ∧
      Equiv.swap n.c' n.c u.y = u.y := by
    intro u hu
    rw [← List.map_dropLast] at hu
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    exact ⟨dropOut t ht,fieldFix t (List.mem_of_mem_dropLast ht) _ (by simp [SegTerm.xOut])⟩
  have σa : Equiv.swap n.c' n.c n.a = n.a := fixOf _ (Ne.symm c'a) (fun h => an (h ▸ cIn))
  have σw : Equiv.swap n.c' n.c n.w = n.w := fixOf _ (Ne.symm c'w) (fun h => wn (h ▸ cIn))
  have σe₃ : Equiv.swap n.c' n.c n.e₃ = n.e₃ := fixOf _ (Ne.symm c'e₃) (fun h => e₃n (h ▸ cIn))
  have σc' : Equiv.swap n.c' n.c n.c' = n.c := Equiv.swap_apply_left _ _
  have σIO : ∀ e ∈ IO, Equiv.swap n.c' n.c e = e := fun e he =>
    fixOf e (fun h => by
        have := (List.nodup_append.mp ndNew).2.2 e (List.mem_append_right _ he) n.c' (by simp)
        exact this h)
      (fun h => (bnd n.c (by simp)).1 (h ▸ List.mem_append_left _ (List.mem_append_right _ he)))
  have IInner : ∀ e, e ∈ unfoldInner (ts.map SegTerm.xOut) → e ∈ ([n.w] ++ IO ++ [n.c']) ++
      unfoldInner (ts.map SegTerm.xOut) := fun e he => List.mem_append_right _ he
  refine (regionValue_alpha T.alphabet ws word word _ _ (Equiv.swap n.c' n.c) (fun e => Equiv.swap_apply_self _ _ _)
    (fun e _ => ?_) (fun e he heI => ?_) c).trans ?_
  · by_cases e1 : e = n.c'
    · rw [e1,Equiv.swap_apply_left,wcc,wc']
    · by_cases e2 : e = n.c
      · rw [e2,Equiv.swap_apply_right,wcc,wc']
      · rw [Equiv.swap_apply_of_ne_of_ne e1 e2]
  · obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp he
    obtain ⟨p,hp',hpe⟩ := List.mem_map.mp hp
    subst hpe
    rcases List.mem_append.mp hv with hv | hv
    · -- the COPY nodes, the interior and the surviving `Q`
      have pOut : p.1 ∈ legsX ++ legsY ++ portList Oold ++ [n.ly₁,n.b,n.e₁] ∨ p.1 = n.c' := by
        rcases List.mem_append.mp hv with hv | hv
        · rcases List.mem_append.mp hv with hv | hv
          · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
            rcases hv with rfl | rfl
            · simp only [copyNode,List.mem_map] at hp'
              obtain ⟨e',he',rfl⟩ := hp'
              exact Or.inl (by simp [List.mem_of_mem_erase he'])
            · simp only [copyNode,List.mem_map] at hp'
              obtain ⟨e',he',rfl⟩ := hp'
              exact Or.inl (by simp [List.mem_of_mem_erase he'])
          · obtain ⟨v₀,hv₀,rfl⟩ := List.mem_map.mp hv
            obtain ⟨p₀,hp₀,rfl⟩ := List.mem_map.mp hp'
            have pin : p₀.1 ∈ portList Oold := List.mem_flatMap.mpr ⟨v₀,hv₀,List.mem_map_of_mem hp₀⟩
            by_cases h : p₀.1 = n.u
            · exact Or.inl (by simp [h])
            · exact Or.inl (by simp [h,pin])
        · simp only [List.mem_singleton] at hv
          subst hv
          simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp'
          rcases hp' with rfl | rfl | rfl
          · exact Or.inl (by simp)
          · exact Or.inr rfl
          · exact Or.inl (by simp)
      rcases pOut with h | h
      · exact fixOf _ (cNot _ h).1 (cNot _ h).2
      · exact absurd (List.mem_append_left _ (by simp [h])) heI
    · -- the unfolded segment
      rcases T.unfoldNodes_ports_fine e₀ aW n.a n.w n.c' n.e₃ _ v hv p hp' with
        h | h | h | h | ⟨u,hu,h⟩ | ⟨u,hu,h⟩
      · rw [h]; exact σa
      · rw [h]; exact σw
      · exact absurd (List.mem_append_left _ (by simp [h])) heI
      · rw [h]; exact σe₃
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
        rcases h with h | h | h
        · rw [h]; exact fieldFix t ht _ (by simp [SegTerm.xOut])
        · exact absurd (IInner _ (h ▸ ((mem_unfoldInner _).1 _ hu).1)) heI
        · exact absurd (IInner _ (h ▸ ((mem_unfoldInner _).1 _ hu).2)) heI
      · rcases h with h | h
        · exact absurd (IInner _ (h ▸ ((mem_unfoldInner _).2 _ hu).1)) heI
        · exact absurd (IInner _ (h ▸ ((mem_unfoldInner _).2 _ hu).2)) heI
  · have innerMap : (unfoldInner (ts.map SegTerm.xOut)).map (Equiv.swap n.c' n.c) =
        unfoldInner (ts.map SegTerm.xOut) :=
      unfoldInner_rename_fix _ _ (fun u hu => ⟨(fixR u hu).2.1,(fixR u hu).2.2⟩) fixXY
    have IOMap : IO.map (Equiv.swap n.c' n.c) = IO := by
      conv_rhs => rw [← List.map_id IO]
      exact List.map_congr_left fun e he => σIO e he
    have copyFix : ∀ (L : List ℕ), (∀ e ∈ L, e ∈ legsX ++ legsY) →
        renameNode (Equiv.swap n.c' n.c) (copyNode T.L L) = copyNode T.L L := fun L hL =>
      renameNode_of_fix _ _ fun p hp => by
        simp only [copyNode,List.mem_map] at hp
        obtain ⟨e',he',rfl⟩ := hp
        have hmem : e' ∈ legsX ++ legsY := hL e' he'
        have := cNot e' (by
          rcases List.mem_append.mp hmem with h | h
          · simp [h]
          · simp [h])
        exact fixOf _ this.1 this.2
    have OnewMap : (chordInterior n Oold).map (renameNode (Equiv.swap n.c' n.c)) = chordInterior n Oold := by
      conv_rhs => rw [← List.map_id (chordInterior n Oold)]
      refine List.map_congr_left fun v hv => renameNode_of_fix _ _ fun p hp => ?_
      have pin : p.1 ∈ legsX ++ legsY ++ portList Oold ++ [n.ly₁,n.b,n.e₁] := by
        obtain ⟨v₀,hv₀,rfl⟩ := List.mem_map.mp hv
        obtain ⟨p₀,hp₀,rfl⟩ := List.mem_map.mp hp
        have pin : p₀.1 ∈ portList Oold := List.mem_flatMap.mpr ⟨v₀,hv₀,List.mem_map_of_mem hp₀⟩
        by_cases h : p₀.1 = n.u
        · simp [h]
        · simp [h,pin]
      exact fixOf _ (cNot _ pin).1 (cNot _ pin).2
    have lyFix := cNot n.ly₁ (by simp)
    have bFix := cNot n.b (by simp)
    congr 1
    · simp only [List.map_append,innerMap,IOMap,List.map_cons,List.map_nil,σc',σw,chordUnfoldedInner,
        List.append_assoc,List.cons_append,List.nil_append,List.singleton_append]
    · simp only [List.map_append,List.map_cons,List.map_nil,
        T.unfoldNodes_rename_fix e₀ aW _ _ _ _ _ _ fixR fixXY,σa,σw,σc',σe₃,OnewMap,chordUnfolded,
        List.append_assoc,List.cons_append,List.nil_append,List.singleton_append]
      rw [copyFix _ (fun e he => List.mem_append_left _ (List.mem_of_mem_erase he)),
        copyFix _ (fun e he => List.mem_append_right _ (List.mem_of_mem_erase he))]
      simp [renameNode,cornerNode,σc',fixOf _ lyFix.1 lyFix.2,fixOf _ bFix.1 bFix.2]

end ReplayTable

end SymPlGH.Record.Direct
