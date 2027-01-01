module

public import SymPlGH.Even.Direct.RetireOwner

/-!
# The chains of a detached tree are determined by its legs

Lemma 14.23 (the state of the reduction, every ribbon with two ends), Lemma 14.22. In a well-formed
drawing every ribbon has exactly two ports, so a node reached along a ribbon
from a given node is determined: a third node at the ribbon would give it a third port (`ribbon_third_node`). A chain of
strips from a leg ribbon of a COPY node to an end node (a decoder or a corner) is therefore determined by the leg and
the COPY node (`chain_unique`), and two grafted decoders of one tree at one leg are equal (`graft_unique`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **A ribbon has two ends** (Section 14): when the nodes `u :: A` and the nodes `u :: B` lie in
the drawing (with their
multiplicities) and `u`, a node `a` of `A` and a node `b` of `B` all have a port at a ribbon with two ports, then `a`
and `b` are one node. -/
theorem ribbon_third_node {V : List MacroVertex} {x : ℕ} (twice : (portList V).count x = 2) {u a b : MacroVertex}
    {A B : List MacroVertex} (subA : (u :: A).Subperm V) (subB : (u :: B).Subperm V) (ha : a ∈ A) (hb : b ∈ B)
    (xu : x ∈ u.2.map Prod.fst) (xa : x ∈ a.2.map Prod.fst) (xb : x ∈ b.2.map Prod.fst) : a = b := by
  by_contra hab
  have S : [u,a,b].Subperm V := by
    rw [List.subperm_ext_iff]
    intro y _
    have cA := subA.count_le y
    have cB := subB.count_le y
    have pa : a = y → 1 ≤ A.count y := fun h => List.count_pos_iff.mpr (h ▸ ha)
    have pb : b = y → 1 ≤ B.count y := fun h => List.count_pos_iff.mpr (h ▸ hb)
    simp only [List.count_cons,List.count_nil,beq_iff_eq] at cA cB ⊢
    generalize (if u = y then 1 else 0) = nu at cA cB ⊢
    by_cases h₁ : a = y
    · have h₂ : ¬ b = y := fun h₂ => hab (h₁.trans h₂.symm)
      rw [ite_eq_left h₁,ite_eq_right h₂]
      have := pa h₁
      omega
    · rw [ite_eq_right h₁]
      by_cases h₂ : b = y
      · rw [ite_eq_left h₂]
        have := pb h₂
        omega
      · rw [ite_eq_right h₂]
        omega
  have c3 := portList_count_le S x
  have pu := List.count_pos_iff.mpr xu
  have pa := List.count_pos_iff.mpr xa
  have pb := List.count_pos_iff.mpr xb
  simp only [portList_cons,List.count_append] at c3
  have nil : (portList ([] : List MacroVertex)).count x = 0 := rfl
  omega

/-- Every strip of a chain has a port at the leg ribbon before it and at the one after it. -/
theorem stripLink_ports (label prev : ℕ) (l : StripLink) :
    prev ∈ (if l.2.2.2 then stripNode label prev l.1 l.2.1 l.2.2.1 else stripNode label l.2.2.1 l.1 l.2.1 prev).2.map
        Prod.fst ∧
      l.2.2.1 ∈ (if l.2.2.2 then stripNode label prev l.1 l.2.1 l.2.2.1 else stripNode label l.2.2.1 l.1 l.2.1 prev).2.map
        Prod.fst := by
  obtain ⟨y₁,y₂,nx,fr⟩ := l
  cases fr <;> simp [stripNode]

/-- **Two strips at one leg ribbon that are one node are one link**, when the two leg ribbons of the first differ. -/
theorem stripLink_eq {label label' prev : ℕ} {l l' : StripLink} (hne : prev ≠ l.2.2.1)
    (h : (if l.2.2.2 then stripNode label prev l.1 l.2.1 l.2.2.1 else stripNode label l.2.2.1 l.1 l.2.1 prev) =
      (if l'.2.2.2 then stripNode label' prev l'.1 l'.2.1 l'.2.2.1 else stripNode label' l'.2.2.1 l'.1 l'.2.1 prev)) :
    l = l' ∧ label = label' := by
  obtain ⟨y₁,y₂,nx,fr⟩ := l
  obtain ⟨y₁',y₂',nx',fr'⟩ := l'
  simp only at hne
  cases fr <;> cases fr' <;>
    simp only [stripNode,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq,Sum.inl.injEq,List.cons.injEq,and_true,
      true_and,eq_self_iff_true,and_self] at h
  · obtain ⟨hl,rfl,rfl,rfl,rfl⟩ := h
    exact ⟨rfl,hl⟩
  · exact absurd h.2.1 (Ne.symm hne)
  · exact absurd h.2.2.2.1 (Ne.symm hne)
  · obtain ⟨hl,rfl,rfl,rfl,rfl⟩ := h
    exact ⟨rfl,hl⟩

/-- **A chain is determined by its first leg** (Section 14): two chains of strips from the leg ribbon `prev` of the node
`u`, each followed by an end node at its last leg ribbon that is not a strip, lying in the drawing with `u`, are equal,
when the leg ribbons of the first are distinct. -/
theorem chain_unique {V : List MacroVertex} (twice : ∀ x ∈ portList V, (portList V).count x = 2) (label label' : ℕ)
    (e e' : MacroVertex) (he : e.1 ≠ .inl label ∧ e.1 ≠ .inl label') (he' : e'.1 ≠ .inl label ∧ e'.1 ≠ .inl label') :
    ∀ (links links' : List StripLink) (prev : ℕ) (u : MacroVertex),
      (u :: (linkNodes label prev links ++ [e])).Subperm V →
      (u :: (linkNodes label' prev links' ++ [e'])).Subperm V →
      prev ∈ u.2.map Prod.fst → (linkLegs prev links).Nodup →
      linkEnd prev links ∈ e.2.map Prod.fst → linkEnd prev links' ∈ e'.2.map Prod.fst →
      links = links' ∧ e = e' ∧ (links = [] ∨ label = label')
  | [], [], prev, u, sub, sub', hu, _, end₁, end₂ => by
      have tw : (portList V).count prev = 2 := twice prev (by
        have := portList_count_le sub prev
        have pu := List.count_pos_iff.mpr hu
        simp only [portList_cons,List.count_append] at this
        exact List.count_pos_iff.mp (by omega))
      exact ⟨rfl,ribbon_third_node tw sub sub' (a := e) (b := e') (by simp [linkNodes]) (by simp [linkNodes]) hu end₁
        end₂,Or.inl rfl⟩
  | [], l' :: rest', prev, u, sub, sub', hu, _, end₁, _ => by
      have tw : (portList V).count prev = 2 := twice prev (by
        have := portList_count_le sub prev
        have pu := List.count_pos_iff.mpr hu
        simp only [portList_cons,List.count_append] at this
        exact List.count_pos_iff.mp (by omega))
      have eq := ribbon_third_node tw sub sub' (a := e) (b := if l'.2.2.2 then stripNode label' prev l'.1 l'.2.1 l'.2.2.1
          else stripNode label' l'.2.2.1 l'.1 l'.2.1 prev) (by simp [linkNodes]) (by simp [linkNodes]) hu end₁
        (stripLink_ports label' prev l').1
      exact absurd (by rw [eq]; split <;> rfl) he.2
  | l :: rest, [], prev, u, sub, sub', hu, _, _, end₂ => by
      have tw : (portList V).count prev = 2 := twice prev (by
        have := portList_count_le sub prev
        have pu := List.count_pos_iff.mpr hu
        simp only [portList_cons,List.count_append] at this
        exact List.count_pos_iff.mp (by omega))
      have eq := ribbon_third_node tw sub sub' (a := if l.2.2.2 then stripNode label prev l.1 l.2.1 l.2.2.1
          else stripNode label l.2.2.1 l.1 l.2.1 prev) (b := e') (by simp [linkNodes]) (by simp [linkNodes]) hu
        (stripLink_ports label prev l).1 end₂
      exact absurd (by rw [← eq]; split <;> rfl) he'.1
  | l :: rest, l' :: rest', prev, u, sub, sub', hu, nd, end₁, end₂ => by
      have tw : (portList V).count prev = 2 := twice prev (by
        have := portList_count_le sub prev
        have pu := List.count_pos_iff.mpr hu
        simp only [portList_cons,List.count_append] at this
        exact List.count_pos_iff.mp (by omega))
      set s₁ := if l.2.2.2 then stripNode label prev l.1 l.2.1 l.2.2.1 else stripNode label l.2.2.1 l.1 l.2.1 prev
        with hs₁
      set s₂ := if l'.2.2.2 then stripNode label' prev l'.1 l'.2.1 l'.2.2.1
        else stripNode label' l'.2.2.1 l'.1 l'.2.1 prev with hs₂
      have eq : s₁ = s₂ := ribbon_third_node tw sub sub' (by simp [linkNodes,hs₁]) (by simp [linkNodes,hs₂]) hu
        (stripLink_ports label prev l).1 (stripLink_ports label' prev l').1
      have hne : prev ≠ l.2.2.1 := by
        obtain ⟨y₁,y₂,nx,fr⟩ := l
        intro h
        simp only [linkLegs] at nd
        rw [linkLegs_eq_cons_tail] at nd
        exact (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (Or.inl h))
      obtain ⟨rfl,rfl⟩ := stripLink_eq hne eq
      obtain ⟨y₁,y₂,nx,fr⟩ := l
      have sub₁ : (s₁ :: (linkNodes label nx rest ++ [e])).Subperm V := (List.sublist_cons_self u _).subperm.trans sub
      have sub₂ : (s₁ :: (linkNodes label nx rest' ++ [e'])).Subperm V :=
        (List.sublist_cons_self u _).subperm.trans sub'
      have nd' : (linkLegs nx rest).Nodup := by
        simp only [linkLegs] at nd
        exact (List.nodup_cons.mp nd).2
      obtain ⟨hr,he,-⟩ := chain_unique twice label label e e' he he' rest rest' nx s₁ sub₁ sub₂
        (stripLink_ports label prev (y₁,y₂,nx,fr)).2 nd' end₁ end₂
      exact ⟨by rw [hr],he,Or.inr rfl⟩


section Grafts

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A decoder label is not a strip label. -/
theorem ReplayTable.decoder_ne_strip {s : Bool} {l : ℕ} (hl : l ∈ T.decoders s) (s' : Bool) : l ≠ T.strip s' := by
  obtain ⟨-,-,-,-,h₁,h₂⟩ := T.decodersApart s l hl
  cases s'
  · exact h₁
  · exact h₂

/-- **Two grafted decoders at one leg of a COPY node have one chain and one decoder** (Lemmas 14.22 and 14.23): their
chains of strips, their decoders and their inputs are read off the drawing from the leg; so are their nodes, and their
shores agree when the chain has a strip. -/
theorem ReplayTable.graft_unique {V : List MacroVertex} (twice : ∀ x ∈ portList V, (portList V).count x = 2)
    {u : MacroVertex} (g g' : GraftedDecoder) (sub : (u :: GraftedDecoder.nodes T g).Subperm V)
    (sub' : (u :: GraftedDecoder.nodes T g').Subperm V) (hroot : g'.root = g.root) (hu : g.root ∈ u.2.map Prod.fst)
    (nd : (linkLegs g.root g.links).Nodup) (dec : g.decoder ∈ T.decoders g.shore)
    (dec' : g'.decoder ∈ T.decoders g'.shore) :
    g'.links = g.links ∧ g'.decoder = g.decoder ∧ g'.input = g.input ∧
      GraftedDecoder.nodes T g' = GraftedDecoder.nodes T g := by
  unfold GraftedDecoder.nodes at sub sub'
  rw [hroot] at sub'
  have he : (decoderNode g.decoder g.input (linkEnd g.root g.links)).1 ≠ .inl (T.strip g.shore) ∧
      (decoderNode g.decoder g.input (linkEnd g.root g.links)).1 ≠ .inl (T.strip g'.shore) := by
    simp only [decoderNode,ne_eq,Sum.inl.injEq]
    exact ⟨T.decoder_ne_strip dec _,T.decoder_ne_strip dec _⟩
  have he' : (decoderNode g'.decoder g'.input (linkEnd g.root g'.links)).1 ≠ .inl (T.strip g.shore) ∧
      (decoderNode g'.decoder g'.input (linkEnd g.root g'.links)).1 ≠ .inl (T.strip g'.shore) := by
    simp only [decoderNode,ne_eq,Sum.inl.injEq]
    exact ⟨T.decoder_ne_strip dec' _,T.decoder_ne_strip dec' _⟩
  obtain ⟨hl,hd,hlab⟩ := chain_unique twice (T.strip g.shore) (T.strip g'.shore) _ _ he he' g.links g'.links g.root u
    sub sub' hu nd (by simp [decoderNode]) (by simp [decoderNode])
  simp only [decoderNode,Prod.mk.injEq,Sum.inl.injEq,List.cons.injEq] at hd
  obtain ⟨hdec,⟨hin,-⟩,-⟩ := hd
  refine ⟨hl.symm,hdec.symm,hin.symm,?_⟩
  unfold GraftedDecoder.nodes
  rw [hroot,← hl,← hdec,← hin]
  rcases hlab with h | h
  · rw [h]
    rfl
  · rw [h]

end Grafts

end SymPlGH.Record.Direct
