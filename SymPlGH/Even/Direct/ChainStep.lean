module

public import SymPlGH.Even.Direct.BundleStep

/-!
# A chain of strips on one leg becomes one bundled strip: one step of a writer

Lemmas 14.7 and 14.11 (a composite stem passage on a word `V`)
and Lemma 14.23 (Section 14). Before a stem is moved through a COPY node, its chain of strips
is replaced by one strip on the concatenated word of its crossings between a bundling and an
unbundling junction (`chainBundle_region`). A link read from the root crosses with its second `Y`
ribbon (its port `Y out`) outside and is a crossing `(e, false)`; a link read towards the root crosses
with its first `Y` ribbon (its port `Y in`) outside and is a crossing `(e, true)` (`chainCross`,
`chainPartner`).

* `chainCross`, `chainPartner`, `stemLinks_chain`: a chain is the strips of its own crossings.
* `ReplayTable.macroDenote_chainBundle`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The outside ribbon of a link: the second `Y` ribbon of a link read from the root, the first of a
link read towards the root. -/
def linkOuter (l : StripLink) : ℕ := if l.2.2.2 then l.2.1 else l.1

/-- The other `Y` ribbon of a link. -/
def linkInner (l : StripLink) : ℕ := if l.2.2.2 then l.1 else l.2.1

/-- The crossings of a chain: a link read from the root is a crossing `(e, false)`, a link read towards
the root a crossing `(e, true)`. -/
def chainCross (links : List StripLink) : List (ℕ × Bool) := links.map fun l => (linkOuter l,!l.2.2.2)

/-- The partner of an outside ribbon of a chain: its inner ribbon. -/
def chainPartner (links : List StripLink) (e : ℕ) : ℕ :=
  match links.find? (fun l => linkOuter l = e) with
  | some l => linkInner l
  | none => e

/-- The chain partner of the outer end of a link is its inner end. -/
theorem chainPartner_outer (links : List StripLink) (nd : (links.map linkOuter).Nodup) (l : StripLink)
    (hl : l ∈ links) : chainPartner links (linkOuter l) = linkInner l := by
  unfold chainPartner
  induction links with
  | nil => exact absurd hl List.not_mem_nil
  | cons l₀ rest ih =>
      rcases List.mem_cons.mp hl with rfl | hl
      · simp [List.find?_cons]
      · have differ : linkOuter l₀ ≠ linkOuter l := fun h =>
          (List.nodup_cons.mp nd).1 (h ▸ List.mem_map_of_mem hl)
        simp only [List.find?_cons,differ,decide_false]
        exact ih (List.nodup_cons.mp nd).2 hl

/-- **A chain is the strips of its own crossings.** -/
theorem stemLinks_chain (links : List StripLink) (nd : (links.map linkOuter).Nodup) :
    ∀ (rest : List StripLink), rest.Sublist links →
      stemLinks (chainPartner links) (chainCross rest) (rest.map fun l => l.2.2.1) = rest
  | [], _ => rfl
  | l :: rest, sub => by
      obtain ⟨y₁,y₂,next,fr⟩ := l
      have hl : (y₁,y₂,next,fr) ∈ links := sub.subset List.mem_cons_self
      have p := chainPartner_outer links nd _ hl
      have ih := stemLinks_chain links nd rest (List.sublist_of_cons_sublist sub)
      show stemLinks (chainPartner links) ((linkOuter (y₁,y₂,next,fr),!fr) :: chainCross rest)
        (next :: rest.map fun l => l.2.2.1) = (y₁,y₂,next,fr) :: rest
      simp only [stemLinks,ih]
      cases fr <;> simp_all [linkOuter,linkInner]

/-- The legs of a link chain after the first are the next legs of the links. -/
theorem linkLegs_tail_map : ∀ (prev : ℕ) (links : List StripLink),
    (linkLegs prev links).tail = links.map fun l => l.2.2.1
  | _, [] => rfl
  | _, (_,_,next,_) :: rest => by
      simp only [linkLegs,List.tail_cons,List.map_cons]
      rw [linkLegs_eq_cons_tail next rest,linkLegs_tail_map next rest]

/-- The outer end of a link is one of its two `y`-names. -/
theorem linkOuter_mem (l : StripLink) : linkOuter l = l.1 ∨ linkOuter l = l.2.1 := by
  unfold linkOuter; split_ifs <;> simp

/-- The inner end of a link is one of its two `y`-names. -/
theorem linkInner_mem (l : StripLink) : linkInner l = l.1 ∨ linkInner l = l.2.1 := by
  unfold linkInner; split_ifs <;> simp

/-- The `Y` ribbons of a chain. -/
def chainYs (links : List StripLink) : List ℕ := links.flatMap fun l => [l.1,l.2.1]

/-- The `y`-names of a chain are a permutation of its outer and inner ends. -/
theorem chainYs_outer_inner (links : List StripLink) :
    (chainYs links).Perm ((links.map linkOuter) ++ (links.map linkInner)) := by
  rw [List.perm_iff_count]
  intro x
  induction links with
  | nil => rfl
  | cons l rest ih =>
      obtain ⟨y₁,y₂,next,fr⟩ := l
      cases fr <;> simp only [chainYs,List.flatMap_cons,List.map_cons,List.count_append,List.count_cons,
        List.count_nil,linkOuter,linkInner,Bool.false_eq_true,↓reduceIte] at ih ⊢ <;> omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A chain of strips on one leg becomes one bundled strip, on the drawing** (Lemmas 14.11 and 14.23): in a
well-formed drawing with the chain `links` of strips of the shore `s` from the leg `prev`, its legs and
`Y` ribbons distinct, the drawing equals the drawing with the inner legs removed and the chain replaced
by the bundling junction, one strip on the concatenated word of its crossings (at the address `w`) from
`prev` to the last leg, and the unbundling junction; the bundles `B`, `B'` are new ribbons. -/
theorem macroDenote_chainBundle (m : Macro) (wf : m.WellFormed) (s : Bool) (prev B B' e₀ w : ℕ)
    (links : List StripLink) (ne : links ≠ [])
    (sub : (linkNodes (T.strip s) prev links).Subperm m.2.2)
    (nd : (linkLegs prev links ++ chainYs links).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) prev links)
    (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (hw : m.1.word w = crossWord (macroWord m) (chainCross links)) (empty : m.1.word e₀ = [])
    (mates : ∀ l ∈ links, T.MatesOn (macroWord m l.1)) :
    macroDenote T.alphabet m = macroDenote T.alphabet (m.replaceRegion (linkNodes (T.strip s) prev links)
      [bundleNode e₀ w B' (chainCross links),stripNode (T.strip s) prev B B' (linkEnd prev links),
        unbundleNode e₀ w B (chainPartner links) (chainCross links)]
      (linkLegs prev links).tail.dropLast [(B,w),(B',w)]) := by
  set R := linkNodes (T.strip s) prev links with hR
  set L := linkLegs prev links with hL
  set I := L.tail.dropLast with hI
  set ξ := chainCross links with hξ
  set σ := chainPartner links with hσ
  set fresh : List (ℕ × ℕ) := [(B,w),(B',w)] with hfresh
  set m' := m.replaceRegion R [bundleNode e₀ w B' ξ,stripNode (T.strip s) prev B B' (linkEnd prev links),
    unbundleNode e₀ w B σ ξ] I fresh with hm'
  set N := m.2.1.map Prod.fst with hN
  obtain ⟨ndL,ndY,-⟩ := List.nodup_append.mp nd
  have disLY := nodup_append_disj nd
  have permY := chainYs_outer_inner links
  have ndOI : ((links.map linkOuter) ++ (links.map linkInner)).Nodup := permY.nodup_iff.mp ndY
  obtain ⟨ndOut,ndIn,-⟩ := List.nodup_append.mp ndOI
  have disOI := nodup_append_disj ndOI
  have inM : ∀ v ∈ m.2.2, ∀ p ∈ v.2, p.1 ∈ N := fun v hv p hp => wf.ports v hv p hp
  have regionPorts : ∀ x ∈ portList R, x ∈ N := by
    intro x hx
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact inM v (sub.subset hv) p hp'
  have portPerm := List.perm_iff_count.mp (linkNodes_portList (T.strip s) prev links)
  have mem_r : ∀ x, x ∈ portList R ↔ x ∈ L.dropLast ++ (L.tail ++ chainYs links) := fun x =>
    (linkNodes_portList (T.strip s) prev links).mem_iff
  have Ltail : L = prev :: L.tail := linkLegs_eq_cons_tail prev links
  have tailNe : L.tail ≠ [] := by
    rw [hL,linkLegs_tail_map]; simpa using ne
  have dropEq : L.dropLast = prev :: L.tail.dropLast := by
    conv_lhs => rw [Ltail]
    exact List.dropLast_cons_of_ne_nil tailNe
  have legIn : ∀ x ∈ L, x ∈ portList R := fun x hx => by
    rw [mem_r]
    rw [Ltail] at hx
    rcases List.mem_cons.mp hx with h | h
    · exact List.mem_append_left _ (by rw [dropEq,h]; exact List.mem_cons_self)
    · exact List.mem_append_right _ (List.mem_append_left _ h)
  have YIn : ∀ x ∈ chainYs links, x ∈ portList R := fun x hx => by
    rw [mem_r]; exact List.mem_append_right _ (List.mem_append_right _ hx)
  have internal : ∀ x ∈ I, (portList R).count x = 2 := by
    intro x hx
    rw [portPerm x,← hL]
    have hxTail : x ∈ L.tail := List.dropLast_subset _ hx
    have hxDrop : x ∈ L.dropLast := by rw [dropEq]; exact List.mem_cons_of_mem _ hx
    have ndDrop : L.dropLast.Nodup := ndL.sublist (List.dropLast_sublist _)
    have ndTail : L.tail.Nodup := ndL.sublist (List.tail_sublist _)
    have notY : x ∉ chainYs links := fun h => disLY (List.mem_of_mem_tail hxTail) h rfl
    simp only [List.count_append,List.count_eq_one_of_mem ndDrop hxDrop,List.count_eq_one_of_mem ndTail hxTail,
      List.count_eq_zero_of_not_mem notY]
    rw [List.count_eq_zero_of_not_mem (show x ∉ links.flatMap (fun l => [l.1,l.2.1]) from notY)]
  have INames : ∀ x ∈ I, x ∈ N := fun x hx => regionPorts x (legIn x (List.mem_of_mem_tail (List.dropLast_subset _ hx)))
  have ndI : I.Nodup := (ndL.sublist (List.tail_sublist _)).sublist (List.dropLast_sublist _)
  have freshNames : fresh.map Prod.fst = [B,B'] := rfl
  have W1 : ∀ x ∈ N, x ∉ I → macroWord m' x = macroWord m x := fun x hx xI =>
    macroWord_replaceRegion m R _ I fresh x xI (by
      rw [freshNames]; intro h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl
      · exact BNew hx
      · exact B'New hx)
  have WB : macroWord m' B = m.1.word w :=
    macroWord_replaceRegion_fresh m R _ I fresh (by simp [hfresh,BB']) B w (by simp [hfresh]) fun h => absurd h BNew
  have WB' : macroWord m' B' = m.1.word w :=
    macroWord_replaceRegion_fresh m R _ I fresh (by simp [hfresh,BB']) B' w (by simp [hfresh]) fun h => absurd h B'New
  set W : ℕ → Word := fun x => if x ∈ I then macroWord m x else macroWord m' x with hW
  have WOld : ∀ x ∈ N, W x = macroWord m x := fun x hx => by
    by_cases xI : x ∈ I
    · simp [hW,xI]
    · simp only [hW,xI,↓reduceIte]; exact W1 x hx xI
  have WNew : ∀ x, x ∉ I → W x = macroWord m' x := fun x xI => by simp [hW,xI]
  have YI : ∀ x ∈ chainYs links, x ∉ I := fun x hx h =>
    disLY (List.mem_of_mem_tail (List.dropLast_subset _ h)) hx rfl
  have prevI : prev ∉ I := by
    intro h
    have nd' := ndL
    rw [Ltail] at nd'
    exact (List.nodup_cons.mp nd').1 (List.dropLast_subset _ h)
  have lastMem : linkEnd prev links ∈ L.tail := by
    rw [linkEnd_getLastD,← hL,Ltail]
    simp only [List.getLastD_cons,List.tail_cons]
    obtain ⟨g₀,gs₀,e⟩ := List.exists_cons_of_ne_nil tailNe
    rw [e]; exact getLastD_mem_cons g₀ gs₀ prev
  have lastI : linkEnd prev links ∉ I := by
    intro h
    have ndTail : L.tail.Nodup := ndL.sublist (List.tail_sublist _)
    have split : L.tail = L.tail.dropLast ++ [L.tail.getLastD prev] := by
      obtain ⟨g₀,gs₀,e⟩ := List.exists_cons_of_ne_nil tailNe
      rw [e]; exact cons_eq_dropLast_getLastD g₀ gs₀ prev
    have endEq : linkEnd prev links = L.tail.getLastD prev := by
      rw [linkEnd_getLastD,← hL]
      conv_lhs => rw [Ltail]
      rw [List.getLastD_cons]
    rw [split] at ndTail
    exact List.disjoint_of_nodup_append ndTail h (by rw [endEq]; exact List.mem_singleton_self _)
  have outerY : ∀ l ∈ links, linkOuter l ∈ chainYs links ∧ linkInner l ∈ chainYs links := fun l hl => by
    have m₁ : l.1 ∈ chainYs links := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    have m₂ : l.2.1 ∈ chainYs links := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    exact ⟨by rcases linkOuter_mem l with h | h <;> rw [h] <;> assumption,
      by rcases linkInner_mem l with h | h <;> rw [h] <;> assumption⟩
  have wordOuter : ∀ l ∈ links, macroWord m (linkOuter l) = macroWord m l.1 := fun l hl => by
    rcases linkOuter_mem l with h | h <;> rw [h]; exact (cw.2 l hl).1
  have wordInner : ∀ l ∈ links, macroWord m (linkInner l) = macroWord m l.1 := fun l hl => by
    rcases linkInner_mem l with h | h <;> rw [h]; exact (cw.2 l hl).1
  have ξfst : ξ.map Prod.fst = links.map linkOuter := by simp [hξ,chainCross,Function.comp_def]
  have σouter : ∀ l ∈ links, σ (linkOuter l) = linkInner l := fun l hl => chainPartner_outer links ndOut l hl
  rw [← one_mul (macroDenote T.alphabet m')]
  refine macroDenote_replaceRegion T.alphabet m R _ I fresh 1 sub wf.names INames ndI
    (fun x hx xN => by
      rw [freshNames] at hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · exact absurd xN BNew
      · exact absurd xN B'New) (by simp [hfresh,BB'])
    (fun v hv p hp => ⟨inM v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) p hp,
      fun h => eraseAll_away m wf R sub p.1 (internal p.1 h) v hv (List.mem_map_of_mem hp)⟩)
    (fun v hv recipe hr => wf.recipes v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) recipe hr)
    ?_
  intro c valid
  rw [one_mul,freshNames]
  have validN : ∀ x ∈ N, x ∉ I → Valid T.alphabet.dim (macroWord m x) (c x) := fun x hx h =>
    valid x (List.mem_filter.mpr ⟨hx,by simpa using h⟩)
  have left : regionValue T.alphabet m.1 (macroWord m) I R c = regionValue T.alphabet m.1 W I R c := by
    refine (regionValue_congr_word T.alphabet m.1 _ _ I R (fun x hx => ?_) c).symm
    rcases hx with hx | hx
    · exact WOld x (INames x hx)
    · exact WOld x (regionPorts x hx)
  have right : regionValue T.alphabet m.1 (macroWord m') [B,B'] [bundleNode e₀ w B' ξ,stripNode (T.strip s) prev B B'
      (linkEnd prev links),unbundleNode e₀ w B σ ξ] c = regionValue T.alphabet m.1 W [B,B'] [bundleNode e₀ w B' ξ,
      stripNode (T.strip s) prev B B' (linkEnd prev links),unbundleNode e₀ w B σ ξ] c := by
    refine (regionValue_congr_word T.alphabet m.1 _ _ _ _ (fun x hx => WNew x ?_) c).symm
    intro xI
    rcases hx with hx | hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · exact BNew (INames _ xI)
      · exact B'New (INames _ xI)
    · obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
      rcases bundleNodes_ports (T.strip s) e₀ w B B' prev (linkEnd prev links) σ ξ v hv p hp' with h | h | h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h | h | h <;> rw [h] at xI
        · exact prevI xI
        · exact lastI xI
        · exact BNew (INames _ xI)
        · exact B'New (INames _ xI)
      · rw [ξfst] at h
        obtain ⟨l,hl,eq⟩ := List.mem_map.mp h
        rw [← eq] at xI
        exact YI _ (outerY l hl).1 xI
      · rw [ξfst] at h
        obtain ⟨x',hx',eq⟩ := List.mem_map.mp h
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx'
        rw [← eq,σouter l hl] at xI
        exact YI _ (outerY l hl).2 xI
  rw [left,right]
  have gsEq : L.tail = links.map fun l => l.2.2.1 := linkLegs_tail_map prev links
  have chainEq : linkNodes (T.strip s) prev links = linkNodes (T.strip s) prev (stemLinks σ ξ L.tail) := by
    rw [gsEq,stemLinks_chain links ndOut links (List.Sublist.refl _)]
  have lastEq : L.tail.getLastD prev = linkEnd prev links := by
    rw [linkEnd_getLastD,← hL]
    conv_rhs => rw [Ltail]
    rw [List.getLastD_cons]
  have prevN : prev ∈ N := regionPorts prev (legIn prev (head_mem_linkLegs prev links))
  have lastN : linkEnd prev links ∈ N := regionPorts _ (legIn _ (List.mem_of_mem_tail lastMem))
  have wPrev : macroWord m prev = [(T.L.strand s,false)] := cw.1 prev (head_mem_linkLegs prev links)
  have wLast : macroWord m (linkEnd prev links) = [(T.L.strand s,false)] := cw.1 _ (List.mem_of_mem_tail lastMem)
  obtain ⟨i,ci,hi⟩ := valid_single T.alphabet.dim (wPrev ▸ validN prev prevN prevI)
  obtain ⟨u,cu,hu⟩ := valid_single T.alphabet.dim (wLast ▸ validN _ lastN lastI)
  rw [T.dim_strand] at hi hu
  rw [hR,chainEq]
  have ξlinks : ∀ e ∈ ξ.map Prod.fst, ∃ l ∈ links, e = linkOuter l := fun e he => by
    rw [ξfst] at he; obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he; exact ⟨l,hl,rfl⟩
  rw [← lastEq]
  refine T.chainBundle_region s m.1 W σ ξ L.tail prev e₀ w B B' i u c hi hu
    (by simpa [hξ,chainCross] using ne) (by simp [hξ,chainCross,gsEq]) (Ltail ▸ ndL)
    (fun e he => by
      obtain ⟨l,hl,rfl⟩ := ξlinks e he
      rw [σouter l hl]
      exact ⟨fun h => disLY (Ltail ▸ h) (outerY l hl).1 rfl,fun h => disLY (Ltail ▸ h) (outerY l hl).2 rfl⟩)
    (by rw [ξfst]; exact ndOut)
    (fun e he e' he' h => by
      obtain ⟨l,hl,rfl⟩ := ξlinks e he
      obtain ⟨l',hl',rfl⟩ := ξlinks e' he'
      rw [σouter l hl,σouter l' hl'] at h
      have := List.inj_on_of_nodup_map ndIn hl hl' h
      rw [this])
    (fun e he e' he' h => by
      obtain ⟨l,hl,rfl⟩ := ξlinks e he
      obtain ⟨l',hl',rfl⟩ := ξlinks e' he'
      rw [σouter l hl] at h
      exact disOI (List.mem_map_of_mem hl') (List.mem_map_of_mem hl) h.symm)
    (by rw [WOld prev prevN]; exact wPrev)
    (fun g hg => by
      rw [WOld g (regionPorts g (legIn g (List.mem_of_mem_tail hg)))]
      exact cw.1 g (List.mem_of_mem_tail hg))
    (fun e he => by
      obtain ⟨l,hl,rfl⟩ := ξlinks e he
      rw [σouter l hl,WOld _ (regionPorts _ (YIn _ (outerY l hl).2)),WOld _ (regionPorts _ (YIn _ (outerY l hl).1)),
        wordInner l hl,wordOuter l hl])
    (fun e he => by
      obtain ⟨l,hl,rfl⟩ := ξlinks e he
      rw [σouter l hl,WOld _ (regionPorts _ (YIn _ (outerY l hl).1))]
      refine ⟨validN _ (regionPorts _ (YIn _ (outerY l hl).1)) (YI _ (outerY l hl).1),?_⟩
      rw [wordOuter l hl,← wordInner l hl]
      exact validN _ (regionPorts _ (YIn _ (outerY l hl).2)) (YI _ (outerY l hl).2))
    ci (by rw [lastEq]; exact cu)
    (by rw [hw]; exact (crossWord_congr _ _ ξ fun e he => by
      obtain ⟨l,hl,rfl⟩ := ξlinks e he
      exact WOld _ (regionPorts _ (YIn _ (outerY l hl).1))).symm) empty
    (by rw [WNew B (fun h => BNew (INames _ h)),WB,hw]; exact (crossWord_congr _ _ ξ fun e he => by
      obtain ⟨l,hl,rfl⟩ := ξlinks e he
      exact WOld _ (regionPorts _ (YIn _ (outerY l hl).1))).symm)
    (by rw [WNew B' (fun h => B'New (INames _ h)),WB',hw]; exact (crossWord_congr _ _ ξ fun e he => by
      obtain ⟨l,hl,rfl⟩ := ξlinks e he
      exact WOld _ (regionPorts _ (YIn _ (outerY l hl).1))).symm)
    BB' (fun h => BNew (h ▸ prevN)) (by rw [lastEq]; exact fun h => BNew (h ▸ lastN))
    (fun h => B'New (h ▸ prevN)) (by rw [lastEq]; exact fun h => B'New (h ▸ lastN))
    (fun e he => by
      obtain ⟨l,hl,rfl⟩ := ξlinks e he
      rw [σouter l hl]
      have o := regionPorts _ (YIn _ (outerY l hl).1)
      have n := regionPorts _ (YIn _ (outerY l hl).2)
      exact ⟨fun h => BNew (h ▸ o),fun h => B'New (h ▸ o),fun h => BNew (h ▸ n),fun h => B'New (h ▸ n)⟩)
    (fun e he => by
      obtain ⟨l,hl,rfl⟩ := ξlinks e he
      rw [WOld _ (regionPorts _ (YIn _ (outerY l hl).1)),wordOuter l hl]
      exact mates l hl)

end ReplayTable

end SymPlGH.Record.Direct
