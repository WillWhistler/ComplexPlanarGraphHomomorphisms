module

public import SymPlGH.Even.Direct.RetireChains

/-!
# Reading the detached trees off the drawing

Lemma 14.22, Lemma 14.23 (every
ribbon has two ends). In a drawing whose ribbons have two ports each, the node across a ribbon from a given node is
determined (`acrossRibbon_eq`), so the chain of strips from a leg of a COPY node is read off the drawing
(`ReplayTable.followChain`, `ReplayTable.followChain_spec`). It ends at a decoder for a leg of a detached root tree
(`ReplayTable.readGraft_graft`) and at a corner for a leg of a live COPY node (`ReplayTable.readGraft_corner`). A
detached COPY node is a COPY node all of whose legs lead to decoders (`ReplayTable.isDetachedCopy`), and the tree at it
is read with its grafts (`ReplayTable.readTree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **The node across a ribbon**: the first node of the drawing, one occurrence of `u` removed, with a port at `x`. -/
def acrossRibbon (V : List MacroVertex) (u : MacroVertex) (x : ℕ) : Option MacroVertex :=
  (V.erase u).find? fun w => decide (x ∈ w.2.map Prod.fst)

/-- **The node across a ribbon with two ports is the other end of the ribbon** (Section 14). -/
theorem acrossRibbon_eq {V : List MacroVertex} (twice : ∀ x ∈ portList V, (portList V).count x = 2)
    {u a : MacroVertex} (sub : [u,a].Subperm V) {x : ℕ} (xu : x ∈ u.2.map Prod.fst) (xa : x ∈ a.2.map Prod.fst) :
    acrossRibbon V u x = some a := by
  have uV : u ∈ V := sub.subset List.mem_cons_self
  have perm := List.perm_cons_erase uV
  have aE : a ∈ V.erase u := by
    have : [a].Subperm (V.erase u) := (List.subperm_cons u).mp (sub.trans perm.subperm)
    exact this.subset List.mem_cons_self
  have some : (acrossRibbon V u x).isSome := by
    unfold acrossRibbon
    rw [List.find?_isSome]
    exact ⟨a,aE,by simpa using xa⟩
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp some
  have wE : w ∈ V.erase u := List.mem_of_find?_eq_some hw
  have xw : x ∈ w.2.map Prod.fst := by simpa using List.find?_some hw
  have subw : [u,w].Subperm V :=
    ((List.subperm_cons u).mpr (List.singleton_subperm_iff.mpr wE)).trans perm.symm.subperm
  have tw : (portList V).count x = 2 := twice x (by
    unfold portList
    exact List.mem_flatMap.mpr ⟨u,uV,xu⟩)
  rw [hw,ribbon_third_node tw sub subw (List.mem_singleton_self a) (List.mem_singleton_self w) xu xa xw]

/-- **The link of a strip met at its leg ribbon `x`**: its two `Y` ribbons, its other leg ribbon, and whether it reads
its leg in at `x`. -/
def stripLinkAt (x : ℕ) : List (ℕ × Bool) → Option StripLink
  | [(a,_),(b,_),(c,_),(d,_)] => if a = x then some (b,d,c,true) else if c = x then some (b,d,a,false) else none
  | _ => none

/-- A strip of a chain met at the leg ribbon before it gives its link, when its two leg ribbons differ. -/
theorem stripLinkAt_link (label prev : ℕ) (l : StripLink) (hne : prev ≠ l.2.2.1) :
    stripLinkAt prev (if l.2.2.2 then stripNode label prev l.1 l.2.1 l.2.2.1
      else stripNode label l.2.2.1 l.1 l.2.1 prev).2 = some l := by
  obtain ⟨y₁,y₂,nx,fr⟩ := l
  simp only at hne
  cases fr <;> simp [stripNode,stripLinkAt,Ne.symm hne]

/-- The strips of a chain, one for each link. -/
theorem length_linkNodes (label : ℕ) : ∀ (prev : ℕ) (links : List StripLink),
    (linkNodes label prev links).length = links.length
  | _, [] => rfl
  | _, (_,_,nx,_) :: rest => by
      simp only [linkNodes,List.length_cons]
      rw [length_linkNodes label nx rest]

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The chain of strips from the ribbon `x` of the node `u`** (Section 14), with at most `n`
strips: the links of the strips
met in turn, and the first node met that is not a strip. -/
def ReplayTable.followChain (V : List MacroVertex) : ℕ → MacroVertex → ℕ → List StripLink × Option MacroVertex
  | 0, _, _ => ([],none)
  | n+1, u, x =>
    match acrossRibbon V u x with
    | none => ([],none)
    | some w =>
      if w.1 = .inl (T.strip false) ∨ w.1 = .inl (T.strip true) then
        match stripLinkAt x w.2 with
        | some l => Prod.map (l :: ·) id (ReplayTable.followChain V n w l.2.2.1)
        | none => ([],none)
      else ([],some w)

/-- **The decoder at the end of a chain**: the label and the input ribbon of a decoder node of the table. -/
def ReplayTable.decoderOf (w : MacroVertex) : Option (ℕ × ℕ) :=
  match w with
  | (.inl dec,[(input,_),(_,_)]) =>
      if dec ∈ T.decoders false ∨ dec ∈ T.decoders true then some (dec,input) else none
  | _ => none

/-- **The graft read at a leg** (Lemma 14.22): the chain of strips from the leg `e` of the node `u` to a decoder of the
table, with the decoder, its input and its shore. -/
def ReplayTable.readGraft (V : List MacroVertex) (u : MacroVertex) (e : ℕ) : Option GraftedDecoder :=
  ((T.followChain V V.length u e).2.bind T.decoderOf).map fun d =>
    ⟨decide (d.1 ∈ T.decoders true),e,(T.followChain V V.length u e).1,d.1,d.2⟩

/-- **A detached COPY node of the drawing** (for Lemma 14.13): a COPY node whose every leg leads
through strips to a decoder. -/
def ReplayTable.isDetachedCopy (V : List MacroVertex) (u : MacroVertex) : Bool :=
  decide (u.1 = .inl T.L.copy) && (u.2.map Prod.fst).all fun e => (T.readGraft V u e).isSome

/-- **The tree read at a detached COPY node** (for Lemma 14.13): its legs, the grafts read at its
legs in their order, and the
shore of the first of them. -/
def ReplayTable.readTree (V : List MacroVertex) (u : MacroVertex) : RootTree :=
  ⟨((((u.2.map Prod.fst).filterMap (T.readGraft V u)).head?).map GraftedDecoder.shore).getD false,
    u.2.map Prod.fst,(u.2.map Prod.fst).filterMap (T.readGraft V u)⟩

variable {T}

/-- **The chain of strips from a leg is read off the drawing** (Section 14): a chain of strips of a strip label from the
ribbon `prev` of the node `u`, followed by an end node at its last leg ribbon that is not a strip, lying in the drawing
with `u`, is the chain read from `prev` with more steps than strips. -/
theorem ReplayTable.followChain_spec {V : List MacroVertex} (twice : ∀ x ∈ portList V, (portList V).count x = 2)
    {label : ℕ} (hlabel : label = T.strip false ∨ label = T.strip true) {e : MacroVertex}
    (he : ¬ (e.1 = .inl (T.strip false) ∨ e.1 = .inl (T.strip true))) :
    ∀ (links : List StripLink) (prev : ℕ) (u : MacroVertex) (n : ℕ),
      (u :: (linkNodes label prev links ++ [e])).Subperm V → prev ∈ u.2.map Prod.fst →
      linkEnd prev links ∈ e.2.map Prod.fst → links.length < n →
      T.followChain V n u prev = (links,some e)
  | [], prev, u, n+1, sub, hu, hend, _ => by
      have sub' : [u,e].Subperm V := by simpa [linkNodes] using sub
      have hacross := acrossRibbon_eq twice sub' hu (by simpa [linkEnd] using hend)
      simp only [ReplayTable.followChain,hacross,he,↓reduceIte]
  | (y₁,y₂,nx,fr) :: rest, prev, u, n+1, sub, hu, hend, hlen => by
      set a := if fr then stripNode label prev y₁ y₂ nx else stripNode label nx y₁ y₂ prev with ha
      have subA : (u :: a :: (linkNodes label nx rest ++ [e])).Subperm V := by
        simpa [linkNodes,ha] using sub
      have two : [u,a].Subperm V :=
        (List.Sublist.cons_cons u (List.Sublist.cons_cons a (List.nil_sublist _))).subperm.trans subA
      have pa : prev ∈ a.2.map Prod.fst := (stripLink_ports label prev (y₁,y₂,nx,fr)).1
      have hacross := acrossRibbon_eq twice two hu pa
      have strip : a.1 = .inl (T.strip false) ∨ a.1 = .inl (T.strip true) := by
        have : a.1 = .inl label := by rw [ha]; split <;> rfl
        rw [this]
        rcases hlabel with h | h <;> simp [h]
      have hne : prev ≠ nx := by
        rintro rfl
        have c := portList_count_le two prev
        have tw := twice prev (by
          unfold portList
          exact List.mem_flatMap.mpr ⟨u,two.subset List.mem_cons_self,hu⟩)
        have cu := List.count_pos_iff.mpr hu
        have ca : 2 ≤ (a.2.map Prod.fst).count prev := by
          rw [ha]
          cases fr <;> simp [stripNode,List.count_cons] <;> split_ifs <;> omega
        simp only [portList_cons,List.count_append] at c
        have nil : (portList ([] : List MacroVertex)).count prev = 0 := rfl
        omega
      have hlink : stripLinkAt prev a.2 = some (y₁,y₂,nx,fr) := stripLinkAt_link label prev (y₁,y₂,nx,fr) hne
      have subT : (a :: (linkNodes label nx rest ++ [e])).Subperm V :=
        (List.sublist_cons_self u _).subperm.trans subA
      have ih := ReplayTable.followChain_spec twice hlabel he rest nx a n subT
        (stripLink_ports label prev (y₁,y₂,nx,fr)).2 (by simpa [linkEnd] using hend)
        (by simp only [List.length_cons] at hlen; omega)
      simp only [ReplayTable.followChain,hacross,strip,↓reduceIte,hlink,ih,Prod.map_apply,id]

/-- The decoder of a decoder node of the shore is its decoder and input. -/
theorem ReplayTable.decoderOf_decoderNode {s : Bool} {dec : ℕ} (hdec : dec ∈ T.decoders s) (input leg : ℕ) :
    T.decoderOf (decoderNode dec input leg) = some (dec,input) := by
  have h : dec ∈ T.decoders false ∨ dec ∈ T.decoders true := by
    cases s
    · exact Or.inl hdec
    · exact Or.inr hdec
  simp [ReplayTable.decoderOf,decoderNode,h]

/-- A corner node has no decoder. -/
theorem ReplayTable.decoderOf_cornerNode (label leg hostIn hostOut : ℕ) :
    T.decoderOf (cornerNode label leg hostIn hostOut) = none := by
  simp [ReplayTable.decoderOf,cornerNode]

/-- **The graft at a leg of a detached root tree is read off the drawing** (Lemma 14.22): the chain of strips from the
leg, the decoder, its input and, when no decoder label serves both shores, its shore. -/
theorem ReplayTable.readGraft_graft {V : List MacroVertex} (twice : ∀ x ∈ portList V, (portList V).count x = 2)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {u : MacroVertex} {g : GraftedDecoder}
    (sub : (u :: GraftedDecoder.nodes T g).Subperm V) (hu : g.root ∈ u.2.map Prod.fst)
    (dec : g.decoder ∈ T.decoders g.shore) : T.readGraft V u g.root = some g := by
  have hlen : g.links.length < V.length := by
    have := sub.length_le
    simp only [GraftedDecoder.nodes,List.length_cons,List.length_append,length_linkNodes] at this
    omega
  have notStrip : ¬ ((decoderNode g.decoder g.input (linkEnd g.root g.links)).1 = .inl (T.strip false) ∨
      (decoderNode g.decoder g.input (linkEnd g.root g.links)).1 = .inl (T.strip true)) := by
    simp only [decoderNode,Sum.inl.injEq,not_or]
    exact ⟨T.decoder_ne_strip dec false,T.decoder_ne_strip dec true⟩
  have spec := T.followChain_spec twice (label := T.strip g.shore) (by cases g.shore <;> simp) notStrip g.links g.root u
    V.length sub hu (by simp [decoderNode]) hlen
  unfold ReplayTable.readGraft
  rw [spec]
  simp only [Option.bind_some,T.decoderOf_decoderNode dec,Option.map_some]
  obtain ⟨shore,root,links,decoder,input⟩ := g
  have hs : decide (decoder ∈ T.decoders true) = shore := by
    cases shore
    · simp only at dec
      simpa using fun h => apart decoder h dec
    · simpa using dec
  rw [hs]

/-- **A leg of a live COPY node is not the leg of a graft** (Section 14): its chain of strips ends at a corner. -/
theorem ReplayTable.readGraft_corner {V : List MacroVertex} (twice : ∀ x ∈ portList V, (portList V).count x = 2)
    {u : MacroVertex} {s : Bool} {root : ℕ} {links : List StripLink} {label hostIn hostOut : ℕ}
    (hlabel : label = T.L.cornerP ∨ label = T.L.cornerQ)
    (sub : (u :: (linkNodes (T.strip s) root links ++ [cornerNode label (linkEnd root links) hostIn hostOut])).Subperm V)
    (hu : root ∈ u.2.map Prod.fst) : T.readGraft V u root = none := by
  have hlen : links.length < V.length := by
    have := sub.length_le
    simp only [List.length_cons,List.length_append,length_linkNodes] at this
    omega
  have notStrip : ¬ ((cornerNode label (linkEnd root links) hostIn hostOut).1 = .inl (T.strip false) ∨
      (cornerNode label (linkEnd root links) hostIn hostOut).1 = .inl (T.strip true)) := by
    simp only [cornerNode,Sum.inl.injEq,not_or]
    obtain ⟨-,P₀,Q₀,-⟩ := T.stripDistinct.2 false
    obtain ⟨-,P₁,Q₁,-⟩ := T.stripDistinct.2 true
    rcases hlabel with rfl | rfl
    · exact ⟨fun h => P₀ h.symm,fun h => P₁ h.symm⟩
    · exact ⟨fun h => Q₀ h.symm,fun h => Q₁ h.symm⟩
  have spec := T.followChain_spec twice (label := T.strip s) (by cases s <;> simp) notStrip links root u V.length sub hu
    (by simp [cornerNode]) hlen
  unfold ReplayTable.readGraft
  rw [spec]
  simp [T.decoderOf_cornerNode]

end SymPlGH.Record.Direct
