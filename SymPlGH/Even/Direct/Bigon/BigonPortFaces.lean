module

public import SymPlGH.Even.Direct.Bigon.BigonOldNodes
public import SymPlGH.Even.Direct.StemFaces

/-!
# The ports of the grouping junctions on one face, through the writer of the black bigon move

See Section 14. A face assignment `F` of the ribbons into a live map
puts the ports of every node of a list on one face (`PortsOnFaces`). Every step of the writer of tag 1 keeps the
non-physical nodes, renamed, and adds grouping junctions. A renaming that keeps `F` keeps the ports of the renamed nodes
on one face (`PortsOnFaces.rename`: the swaps of the slides, `face_swap`, and the merges, `face_mergeRename`), and a
grouping junction has its ports on one face when they lie on the face of one dart (`OnFace`): the bundling junction of a
clearing reads the outer ribbons of the moved chain and writes its outgoing wire, the unbundling junction reads the
incoming wire and writes the inner ribbons (`portsOnFaces_clearExtra`), the junctions of a corner pass read the old
ribbons of the passed leaves and their new names (`portsOnFaces_passExtra`), and the junction after a slide reads one
wire and writes one fresh ribbon. Through the sweep (`sweep_portsOnFaces`) every name of its steps, every old ribbon of
the interval and the wires of the two strips lie on the face of one dart, and the fresh names of the slides share the
face of the host ribbons they are swapped with; the wires of the two strips at the end of the sweep lie there too
(`sweepEnd_onFace`), and the renaming of the sweep keeps the face assignment (`sweepTrackName_face`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

section Ports

variable (M' : LiveMap) (F : ℕ → ℕ)

/-- **The ports of every node of `L` lie on one face of `M'`**, read through the face assignment `F`. -/
def PortsOnFaces (L : List MacroVertex) : Prop :=
  ∀ v ∈ L, ∀ p ∈ v.2, ∀ p' ∈ v.2, M'.SameFace (F p.1) (F p'.1)

/-- The ribbon `x` lies on the face of the dart `A`, read through `F`, both ways round the face. -/
def OnFace (A x : ℕ) : Prop := M'.SameFace A (F x) ∧ M'.SameFace (F x) A

variable {M' F}

/-- Ports on the faces are preserved by concatenation. -/
theorem PortsOnFaces.append {A B : List MacroVertex} (hA : PortsOnFaces M' F A) (hB : PortsOnFaces M' F B) :
    PortsOnFaces M' F (A ++ B) := fun v hv => (List.mem_append.mp hv).elim (hA v) (hB v)

/-- Ports on the faces transfer along a permutation of the node list. -/
theorem PortsOnFaces.of_perm {A B : List MacroVertex} (hB : PortsOnFaces M' F B) (p : A.Perm B) :
    PortsOnFaces M' F A := fun v hv => hB v (p.subset hv)

/-- The empty node list has its ports on the faces. -/
theorem portsOnFaces_nil : PortsOnFaces M' F [] := fun _ hv => absurd hv List.not_mem_nil

/-- A renaming that keeps the face assignment keeps the ports of every node on one face. -/
theorem PortsOnFaces.rename {L : List MacroVertex} (h : PortsOnFaces M' F L) {σ : ℕ → ℕ}
    (hσ : ∀ x, F (σ x) = F x) : PortsOnFaces M' F (L.map (renameNode σ)) := by
  intro v hv p hp p' hp'
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  simp only [renameNode,List.mem_map] at hp hp'
  obtain ⟨q,hq,rfl⟩ := hp
  obtain ⟨q',hq',rfl⟩ := hp'
  rw [hσ,hσ]
  exact h u hu q hq q' hq'

/-- A node whose ports lie on the face of one dart has its ports on one face. -/
theorem portsOnFaces_node {v : MacroVertex} {A : ℕ} (h : ∀ p ∈ v.2, OnFace M' F A p.1) :
    PortsOnFaces M' F [v] := by
  intro u hu p hp p' hp'
  rw [List.mem_singleton.mp hu] at hp hp'
  exact LiveMap.SameFace.trans (h p hp).2 (h p' hp').1

/-- A node with one port has its ports on one face. -/
theorem portsOnFaces_one {v : MacroVertex} {q : ℕ × Bool} (h : v.2 = [q]) : PortsOnFaces M' F [v] := by
  intro u hu p hp p' hp'
  rw [List.mem_singleton.mp hu,h,List.mem_singleton] at hp hp'
  rw [hp,hp']
  exact LiveMap.sameFace_refl M' _

/-- A swap of two names on one face keeps the face assignment. -/
theorem face_swap {a b : ℕ} (h : F a = F b) (x : ℕ) : F (Equiv.swap a b x) = F x := by
  by_cases xa : x = a
  · rw [xa,Equiv.swap_apply_left,h]
  by_cases xb : x = b
  · rw [xb,Equiv.swap_apply_right,h]
  rw [Equiv.swap_apply_of_ne_of_ne xa xb]

/-- A merge of two names on one face keeps the face assignment. -/
theorem face_mergeRename {a b : ℕ} (h : F a = F b) (x : ℕ) : F (mergeRename [(a,b)] x) = F x := by
  by_cases xb : x = b
  · subst xb
    simp [mergeRename,h]
  · rw [mergeRename_single_ne a b x xb]

end Ports

/-- The ports of a bundling junction: its outgoing wire and the crossed ribbons. -/
theorem bundleNode_ports (e₀ w B : ℕ) (ξ : List (ℕ × Bool)) :
    ∀ p ∈ (bundleNode e₀ w B ξ).2, p.1 = B ∨ p.1 ∈ ξ.map Prod.fst := by
  intro p hp
  simp only [bundleNode,List.mem_cons,List.map_reverse,List.mem_reverse,List.mem_map] at hp
  rcases hp with rfl | ⟨q,hq,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (List.mem_map.mpr ⟨q,hq,rfl⟩)

/-- The ports of an unbundling junction: its incoming wire and the renamed crossed ribbons. -/
theorem unbundleNode_ports (e₀ w B : ℕ) (σ : ℕ → ℕ) (ξ : List (ℕ × Bool)) :
    ∀ p ∈ (unbundleNode e₀ w B σ ξ).2, p.1 = B ∨ ∃ x ∈ ξ.map Prod.fst, p.1 = σ x := by
  intro p hp
  simp only [unbundleNode,List.mem_append,List.mem_map,List.mem_singleton] at hp
  rcases hp with ⟨q,hq,rfl⟩ | rfl
  · exact Or.inr ⟨q.1,List.mem_map_of_mem hq,rfl⟩
  · exact Or.inl rfl

/-- The partner of an outer ribbon of a chain is the inner ribbon of a strip of the chain. -/
theorem chainPartner_mem (links : List StripLink) {l₀ : StripLink} (h : l₀ ∈ links) :
    ∃ l ∈ links, chainPartner links (linkOuter l₀) = linkInner l := by
  unfold chainPartner
  cases hf : links.find? (fun l => linkOuter l = linkOuter l₀) with
  | none => exact absurd (List.find?_eq_none.mp hf l₀ h) (by simp)
  | some l => exact ⟨l,List.mem_of_find?_eq_some hf,rfl⟩

/-- The first components of the crossing chain are the outer ends of the links. -/
theorem chainCross_fst (links : List StripLink) : (chainCross links).map Prod.fst = links.map linkOuter := by
  simp [chainCross,Function.comp_def]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {M' : LiveMap} {F : ℕ → ℕ}

/-- The non-physical nodes written by a clearing: its two grouping junctions. -/
theorem nonPhys_clearExtra_eq (m : Macro) (s : Bool) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ))
    (B B' e₀ : ℕ) (hl : links ≠ []) :
    T.nonPhys (T.clearExtra m s links ts B B' e₀) =
      [bundleNode e₀ (m.crossAt (chainCross links)) B' (chainCross links),
        unbundleNode e₀ (m.crossAt (chainCross links)) B (chainPartner links) (chainCross links)] := by
  unfold clearExtra
  rw [ite_eq_right hl,T.nonPhys_append,T.nonPhys_cons_junction _ _ (T.physNode_bundle _ _ _ _),
    T.nonPhys_cons_junction _ _ (T.physNode_unbundle _ _ _ _ _),T.nonPhys_nil,
    T.nonPhys_of_phys _ (T.physNode_stripChain _ _ _),List.append_nil]

/-- **The two junctions of a clearing have their ports on one face each** (Section 14): the bundling junction writes the
outgoing wire `B'` and reads the outer ribbons of the moved chain, the unbundling junction reads the incoming wire `B`
and writes the inner ribbons. -/
theorem portsOnFaces_clearExtra (m : Macro) (s : Bool) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ))
    (B B' e₀ : ℕ) {A A' : ℕ} (hB' : OnFace M' F A B') (hO : ∀ l ∈ links, OnFace M' F A (linkOuter l))
    (hB : OnFace M' F A' B) (hI : ∀ l ∈ links, OnFace M' F A' (linkInner l)) :
    PortsOnFaces M' F (T.nonPhys (T.clearExtra m s links ts B B' e₀)) := by
  by_cases hl : links = []
  · subst hl
    have e : T.clearExtra m s [] ts B B' e₀ = [] := by simp [clearExtra]
    rw [e,T.nonPhys_nil]
    exact portsOnFaces_nil
  rw [T.nonPhys_clearExtra_eq m s links ts B B' e₀ hl]
  refine (portsOnFaces_node (A := A) fun p hp => ?_).append (portsOnFaces_node (A := A') fun p hp => ?_)
  · rcases bundleNode_ports _ _ _ _ p hp with e | e
    · rw [e]; exact hB'
    · rw [chainCross_fst] at e
      obtain ⟨l,hl',e⟩ := List.mem_map.mp e
      rw [← e]; exact hO l hl'
  · rcases unbundleNode_ports _ _ _ _ _ p hp with e | ⟨x,hx,e⟩
    · rw [e]; exact hB
    · rw [chainCross_fst] at hx
      obtain ⟨l₀,hl₀,rfl⟩ := List.mem_map.mp hx
      obtain ⟨l,hl',e'⟩ := chainPartner_mem links hl₀
      rw [e,e']; exact hI l hl'

/-- The non-physical nodes written by a corner pass: its two grouping junctions. -/
theorem nonPhys_passExtra_eq (m : Macro) (σ : ℕ → ℕ) (fs : List FringeLeaf) (a h B B' e₀ : ℕ) (hf : fs ≠ [])
    (dec : ∀ f ∈ fs, f.decoder ∈ T.decoders f.shore) :
    T.nonPhys (T.passExtra m σ fs a h B B' e₀) =
      [bundleNode e₀ (m.crossAt (pathCrossings fs)) B' (pathCrossings fs),
        unbundleNode e₀ (m.crossAt (pathCrossings fs)) B σ (pathCrossings fs)] := by
  have leaves : ∀ v ∈ (shiftPath a h (fs.map (renameLeaf σ))).flatMap (FringeLeaf.nodes T), T.physNode v = true := by
    refine T.physNode_path _ ?_
    intro g' hg'
    obtain ⟨g₀,hg₀,eg⟩ := shift_mem σ h fs a g' hg'
    have := dec g₀ hg₀
    rw [eg]; simpa [renameLeaf] using this
  unfold passExtra
  rw [ite_eq_right hf,T.nonPhys_append,T.nonPhys_cons_junction _ _ (T.physNode_bundle _ _ _ _),
    T.nonPhys_cons_junction _ _ (T.physNode_unbundle _ _ _ _ _),T.nonPhys_nil,T.nonPhys_of_phys _ leaves,
    List.append_nil]

/-- **The two junctions of a corner pass have their ports on one face each** (Section 14): the bundling junction writes
`B'` and reads the old ribbons of the passed leaves, the unbundling junction reads `B` and writes their new names. -/
theorem portsOnFaces_passExtra (m : Macro) (σ : ℕ → ℕ) (fs : List FringeLeaf) (a h B B' e₀ : ℕ) {A A' : ℕ}
    (dec : ∀ f ∈ fs, f.decoder ∈ T.decoders f.shore) (hB' : OnFace M' F A B')
    (hO : ∀ x ∈ fs.flatMap leafOld, OnFace M' F A x) (hB : OnFace M' F A' B)
    (hσ : ∀ x ∈ fs.flatMap leafOld, OnFace M' F A' (σ x)) :
    PortsOnFaces M' F (T.nonPhys (T.passExtra m σ fs a h B B' e₀)) := by
  by_cases hf : fs = []
  · subst hf
    have e : T.passExtra m σ [] a h B B' e₀ = [] := by simp [passExtra]
    rw [e,T.nonPhys_nil]
    exact portsOnFaces_nil
  rw [T.nonPhys_passExtra_eq m σ fs a h B B' e₀ hf dec]
  have names : ∀ x ∈ (pathCrossings fs).map Prod.fst, x ∈ fs.flatMap leafOld := fun x hx =>
    (pathCrossings_perm fs).subset hx
  refine (portsOnFaces_node (A := A) fun p hp => ?_).append (portsOnFaces_node (A := A') fun p hp => ?_)
  · rcases bundleNode_ports _ _ _ _ p hp with e | e
    · rw [e]; exact hB'
    · exact hO _ (names _ e)
  · rcases unbundleNode_ports _ _ _ _ _ p hp with e | ⟨x,hx,e⟩
    · rw [e]; exact hB
    · rw [e]; exact hσ x (names x hx)

/-- The strip junctions have their ports on the faces. -/
theorem portsOnFaces_stripJ (e₀ y y' : ℕ) : PortsOnFaces M' F (stripJ e₀ y y') := by
  have h₁ := portsOnFaces_one (M' := M') (F := F) (v := bundleNode e₀ e₀ y' []) (q := (y',false)) rfl
  have h₂ := portsOnFaces_one (M' := M') (F := F) (v := unbundleNode e₀ e₀ y (fun e => e) []) (q := (y,true)) rfl
  exact h₁.append h₂

end ReplayTable

/-! ## The steps of the writer -/

section Steps

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {M' : LiveMap} {F : ℕ → ℕ}

/-- The optional clearing keeps the non-physical ports on the faces when its new ribbons lie on the
face. -/
theorem PortsOnFaces.clearOpt {m : Macro} (h : PortsOnFaces M' F (T.nonPhys m.2.2)) (s : Bool) (root : ℕ)
    (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) {A A' : ℕ} (hB' : OnFace M' F A B')
    (hO : ∀ l ∈ links, OnFace M' F A (linkOuter l)) (hB : OnFace M' F A' B)
    (hI : ∀ l ∈ links, OnFace M' F A' (linkInner l)) :
    PortsOnFaces M' F (T.nonPhys (T.clearOpt m s root links ts B B' e₀).2.2) := by
  rw [T.nonPhys_clearOpt]
  exact h.append (T.portsOnFaces_clearExtra m s links ts B B' e₀ hB' hO hB hI)

/-- The optional pass keeps the non-physical ports on the faces when its new ribbons lie on the
face. -/
theorem PortsOnFaces.passOpt {m : Macro} (h : PortsOnFaces M' F (T.nonPhys m.2.2)) (s : Bool) (σ : ℕ → ℕ)
    (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ : ℕ) {A A' : ℕ} (dec : ∀ f ∈ fs, f.decoder ∈ T.decoders f.shore)
    (hB' : OnFace M' F A B') (hO : ∀ x ∈ fs.flatMap ReplayTable.leafOld, OnFace M' F A x) (hB : OnFace M' F A' B)
    (hσ : ∀ x ∈ fs.flatMap ReplayTable.leafOld, OnFace M' F A' (σ x)) :
    PortsOnFaces M' F (T.nonPhys (T.passOpt m s σ fs ℓ a b h₀ g B B' e₀).2.2) := by
  rw [T.nonPhys_passOpt m s σ fs ℓ a b h₀ g B B' e₀ dec]
  exact h.append (T.portsOnFaces_passExtra m σ fs a h₀ B B' e₀ dec hB' hO hB hσ)

/-- Side step `A` keeps the non-physical ports on the faces when its new ribbons lie on the face. -/
theorem PortsOnFaces.sideA {m : Macro} (h : PortsOnFaces M' F (T.nonPhys m.2.2)) (t : Bool) (ra : ℕ)
    (others : List ℕ) (La : List StripLink) (base K e₀ : ℕ) {A A' : ℕ}
    (hB' : OnFace M' F A (chainOut (sweepName base (K+1) 0) (clearChainRev base (K+1) others)))
    (hO : ∀ l ∈ (sweepName base K 1,sweepName base K 2,ra,false) :: La, OnFace M' F A (linkOuter l))
    (hB : OnFace M' F A' (sweepName base (K+1) 0))
    (hI : ∀ l ∈ (sweepName base K 1,sweepName base K 2,ra,false) :: La, OnFace M' F A' (linkInner l)) :
    PortsOnFaces M' F (T.nonPhys (T.sideA m t ra others La base K e₀).2.2) := by
  rw [T.nonPhys_sideA]
  exact (h.append (ReplayTable.portsOnFaces_stripJ _ _ _)).append
    (T.portsOnFaces_clearExtra _ _ _ _ _ _ _ hB' hO hB hI)

/-- Side step `BX` keeps the non-physical ports on the faces when its new ribbons lie on the face. -/
theorem PortsOnFaces.sideBX {m : Macro} (h : PortsOnFaces M' F (T.nonPhys m.2.2)) (t : Bool) (ℓ f : ℕ)
    (rest : List ℕ) (L : List StripLink) (base K e₀ : ℕ) {A A' : ℕ}
    (hB' : OnFace M' F A (chainOut (sweepName base K 0) (clearChainRev base K (ℓ :: rest))))
    (hO : ∀ l ∈ L, OnFace M' F A (linkOuter l)) (hB : OnFace M' F A' (sweepName base K 0))
    (hI : ∀ l ∈ L, OnFace M' F A' (linkInner l)) :
    PortsOnFaces M' F (T.nonPhys (T.sideBX m t ℓ f rest L base K e₀).2.2) := by
  rw [T.nonPhys_sideBX]
  exact h.append (T.portsOnFaces_clearExtra _ _ _ _ _ _ _ hB' hO hB hI)

/-- Side step `BY` keeps the non-physical ports on the faces when its new ribbons lie on the face. -/
theorem PortsOnFaces.sideBY {m : Macro} (h : PortsOnFaces M' F (T.nonPhys m.2.2)) (t : Bool) (ℓ f : ℕ)
    (rest : List ℕ) (L : List StripLink) (base K e₀ : ℕ) {A A' : ℕ}
    (hB' : OnFace M' F A (chainOut (sweepName base K 0) (clearChainRev base K (rest ++ [ℓ]))))
    (hO : ∀ l ∈ L, OnFace M' F A (linkOuter l)) (hB : OnFace M' F A' (sweepName base K 0))
    (hI : ∀ l ∈ L, OnFace M' F A' (linkInner l)) :
    PortsOnFaces M' F (T.nonPhys (T.sideBY m t ℓ f rest L base K e₀).2.2) := by
  rw [T.nonPhys_sideBY]
  exact h.append (T.portsOnFaces_clearExtra _ _ _ _ _ _ _ hB' hO hB hI)

/-- Writing a junction after a strip keeps the non-physical ports on the faces when its ribbons lie
on the face. -/
theorem PortsOnFaces.junctionAfter {m : Macro} (h : PortsOnFaces M' F (T.nonPhys m.2.2)) (s : Bool)
    (legIn yIn y legOut yo e₀ : ℕ) {A : ℕ} (hy : OnFace M' F A y) (hyo : OnFace M' F A yo) :
    PortsOnFaces M' F (T.nonPhys (m.junctionAfter (T.strip s) legIn yIn y legOut yo e₀).2.2) := by
  rw [T.nonPhys_junctionAfter]
  refine h.append (portsOnFaces_node (A := A) fun p hp => ?_)
  rcases bundleNode_ports _ _ _ _ p hp with e | e
  · rw [e]; exact hyo
  · simp only [List.map_cons,List.map_nil,List.mem_singleton] at e
    rw [e]; exact hy

/-- Merging a region of physical nodes keeps the non-physical ports on the faces when the merged
ribbons share a face. -/
theorem PortsOnFaces.mergeRegion {m : Macro} (h : PortsOnFaces M' F (T.nonPhys m.2.2)) (R : List MacroVertex)
    (I : List ℕ) {a b : ℕ} (hR : ∀ v ∈ R, T.physNode v = true) (hab : F a = F b) :
    PortsOnFaces M' F (T.nonPhys (m.mergeRegion R I [(a,b)]).2.2) := by
  rw [T.nonPhys_mergeRegion m R I _ hR]
  exact h.rename (face_mergeRename hab)

/-- **The closing of the face keeps the ports on one face** (Lemma 14.9): the junctions of its two clearings. -/
theorem PortsOnFaces.closeFace {m : Macro} (h : PortsOnFaces M' F (T.nonPhys m.2.2)) (s : Bool) (U V : SlideSide)
    (uIn w base k e₀ : ℕ) {A : ℕ}
    (hV : OnFace M' F A (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)))
    (hV₀ : OnFace M' F A (sweepName base k 0)) (hV₁ : OnFace M' F A V.y₁) (hV₂ : OnFace M' F A V.y₂)
    (hU : OnFace M' F A (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)))
    (hU₀ : OnFace M' F A (sweepName base (k+1) 0)) (hU₁ : OnFace M' F A U.y₁) (hU₂ : OnFace M' F A U.y₂) :
    PortsOnFaces M' F (T.nonPhys (T.closeFace m s U V uIn w base k e₀).2.2) := by
  have one : ∀ y₁ y₂ ℓ : ℕ, OnFace M' F A y₁ → OnFace M' F A y₂ →
      (∀ l ∈ [(y₁,y₂,ℓ,false)], OnFace M' F A (linkOuter l)) ∧
        ∀ l ∈ [(y₁,y₂,ℓ,false)], OnFace M' F A (linkInner l) := by
    intro y₁ y₂ ℓ h₁ h₂
    refine ⟨fun l hl => ?_,fun l hl => ?_⟩ <;> rw [List.mem_singleton.mp hl] <;> simpa [linkOuter,linkInner]
  rw [T.nonPhys_closeFace]
  exact (h.append (T.portsOnFaces_clearExtra _ _ _ _ _ _ _ hV (one _ _ _ hV₁ hV₂).1 hV₀ (one _ _ _ hV₁ hV₂).2)).append
    (T.portsOnFaces_clearExtra _ _ _ _ _ _ _ hU (one _ _ _ hU₁ hU₂).1 hU₀ (one _ _ _ hU₁ hU₂).2)

end Steps

/-! ## The sweep -/

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {M' : LiveMap} {F : ℕ → ℕ}

/-- **The sweep keeps the ports on one face** (Lemma 14.9): every name of its steps, every old ribbon of the interval
and the wires of the two strips lie on the face of one dart `A`, and the fresh names swapped by the slides share the
face of the host ribbons they are swapped with. -/
theorem sweep_portsOnFaces (s : Bool) (base e₀ : ℕ) {A c₀ : ℕ} (odd : ∀ k, F (sweepName base k 1) = c₀) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : SlideSide) (uIn vIn : ℕ),
      F U.bin = c₀ → F V.bout = c₀ →
      (∀ k' j, k ≤ k' → k' < k + 2 * n → OnFace M' F A (sweepName base k' j)) →
      (∀ f ∈ fs, f.decoder ∈ T.decoders f.shore ∧ ∀ x ∈ leafOld f, OnFace M' F A x) →
      OnFace M' F A U.y₁ → OnFace M' F A V.y₂ →
      PortsOnFaces M' F (T.nonPhys m.2.2) →
      PortsOnFaces M' F (T.nonPhys (T.sweep s base e₀ n k fs m U V uIn vIn).2.2) := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn vIn _ _ _ _ _ _ h; simpa [sweep] using h
  | succ n ih =>
      intro k fs m U V uIn vIn hbin hbout new leaves hy₁ hy₂ h
      rcases fs with _ | ⟨f,rest⟩
      · simpa [sweep] using h
      have hf := leaves f List.mem_cons_self
      have hrest : ∀ g ∈ rest, g.decoder ∈ T.decoders g.shore ∧ ∀ x ∈ leafOld g, OnFace M' F A x :=
        fun g hg => leaves g (List.mem_cons_of_mem _ hg)
      by_cases hs : f.shore = s
      · simp only [sweep,hs,↓reduceIte]
        refine ih (k+1) rest _ _ V uIn vIn hbin hbout (fun k' j h₁ h₂ => new k' j (by omega) (by omega)) hrest
          (new k 0 le_rfl (by omega)) hy₂ ?_
        unfold slideAfterJ
        refine PortsOnFaces.junctionAfter T ?_ _ _ _ _ _ _ _ (new k 0 le_rfl (by omega)) (new k 3 le_rfl (by omega))
        rw [T.nonPhys_slideAfterPlane (dec := hf.1)]
        exact h.rename (face_swap ((odd k).trans hbin.symm))
      · simp only [sweep,hs,↓reduceIte]
        have hσ : ∀ x, OnFace M' F A (sweepPassName base k rest x) := fun x =>
          new k _ le_rfl (by omega)
        have restOld : ∀ x ∈ rest.flatMap leafOld, OnFace M' F A x := by
          intro x hx
          obtain ⟨g,hg,hx⟩ := List.mem_flatMap.mp hx
          exact (hrest g hg).2 x hx
        refine ih (k+2) _ _ U _ uIn _ hbin hbout (fun k' j h₁ h₂ => new k' j (by omega) (by omega)) ?_ hy₁
          (new (k+1) 0 (by omega) (by omega)) ?_
        · intro g hg
          obtain ⟨g₀,hg₀,eg⟩ := shift_mem (sweepPassName base k rest) f.hostOut rest f.hostIn g hg
          rw [eg]
          refine ⟨by simpa [renameLeaf] using (hrest g₀ hg₀).1,fun x hx => ?_⟩
          have hx' : x ∈ leafOld (renameLeaf (sweepPassName base k rest) g₀) := hx
          rw [leafOld_renameLeaf] at hx'
          obtain ⟨y,-,rfl⟩ := List.mem_map.mp hx'
          exact hσ y
        · unfold slideBeforeJ
          refine PortsOnFaces.junctionAfter T ?_ _ _ _ _ _ _ _ hy₂ (new k 0 le_rfl (by omega))
          rw [T.nonPhys_slideBeforePlane (f := passedLeaf rest f (sweepName base k 3) (sweepName base k 4)
            (sweepName base k 5) vIn) (dec := hf.1)]
          refine PortsOnFaces.rename ?_ (face_swap ((odd (k+1)).trans hbout.symm))
          exact h.passOpt T _ _ _ _ _ _ _ _ _ _ _ (fun g hg => (hrest g hg).1) (new k 5 le_rfl (by omega)) restOld
            (new k 4 le_rfl (by omega)) (fun x _ => hσ x)

end ReplayTable

section SweepEnd

variable {M' : LiveMap} {F : ℕ → ℕ}

/-- **The wires of the two strips at the end of the sweep** lie on the face of `A`, when they do at its start and every
name of its steps does. -/
theorem sweepEnd_onFace (s : Bool) (base : ℕ) {A : ℕ} :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : SlideSide) (uOut vIn : ℕ),
      (∀ k' j, k ≤ k' → k' < k + 2 * n → OnFace M' F A (sweepName base k' j)) →
      OnFace M' F A U.y₁ → OnFace M' F A V.y₂ →
      OnFace M' F A (sweepEnd s base n k fs U V uOut vIn).1.y₁ ∧
        OnFace M' F A (sweepEnd s base n k fs U V uOut vIn).2.1.y₂ := by
  intro n
  induction n with
  | zero => intro k fs U V uOut vIn _ hU hV; exact ⟨hU,hV⟩
  | succ n ih =>
      intro k fs U V uOut vIn new hU hV
      rcases fs with _ | ⟨f,rest⟩
      · exact ⟨hU,hV⟩
      by_cases hs : f.shore = s
      · simp only [sweepEnd,hs,↓reduceIte]
        exact ih (k+1) rest _ V _ vIn (fun k' j h₁ h₂ => new k' j (by omega) (by omega))
          (new k 0 le_rfl (by omega)) hV
      · simp only [sweepEnd,hs,↓reduceIte]
        exact ih (k+2) _ U _ uOut _ (fun k' j h₁ h₂ => new k' j (by omega) (by omega)) hU
          (new (k+1) 0 (by omega) (by omega))

/-- **The renaming of the sweep keeps the face assignment** when every swap of a slide exchanges names on one face. -/
theorem sweepTrackName_face (s : Bool) (base : ℕ) {c₀ : ℕ} (odd : ∀ k, F (sweepName base k 1) = c₀) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : SlideSide), F U.bin = c₀ → F V.bout = c₀ →
      ∀ x, F (sweepTrackName s base n k fs U V x) = F x := by
  intro n
  induction n with
  | zero => intro k fs U V _ _ x; simp [sweepTrackName]
  | succ n ih =>
      intro k fs U V hU hV x
      rcases fs with _ | ⟨f,rest⟩
      · simp [sweepTrackName]
      by_cases hs : f.shore = s
      · simp only [sweepTrackName,hs,↓reduceIte]
        rw [ih (k+1) rest { U with y₁ := sweepName base k 0 } V hU hV,face_swap ((odd k).trans hU.symm)]
      · simp only [sweepTrackName,hs,↓reduceIte]
        rw [ih (k+2) (shiftPath f.hostIn f.hostOut (rest.map (renameLeaf (sweepPassName base k rest)))) U
          { V with y₂ := sweepName base (k+1) 0 } hU hV,face_swap ((odd (k+1)).trans hV.symm)]

end SweepEnd

end SymPlGH.Record.Direct
