module

public import SymPlGH.Even.Direct.RetireChains
public import SymPlGH.Even.Direct.TreePlanar
public import SymPlGH.Even.Direct.PlaneNesting
public import SymPlGH.Even.Direct.WellFormedStep
public import SymPlGH.Even.Direct.DrawingSame
public import SymPlGH.Even.Direct.Degree.DegreeTwoStateMove

/-!
# The replay state after the retirement of a root tree

Lemmas 14.22, 14.23, 14.36 and 14.37. The state after the retirement of a root tree
(`ReplayTable.retireState`) has the drawing with the tree replaced by its owner (`RootTree.retire`), the wiring
record, the strand starts of the entrance, the island probes with the map part of the owner appended (the
island coefficient of the completed tree, Lemmas 14.36 and 14.37), and the nesting record of the new
drawing. Its drawing is well
formed (`RootTree.retire_wellFormed`): the ribbons inside the tree are its legs and the legs of its chains, read twice
by the tree, and the other ports of the tree are exactly the ports of the owner (`RootTree.portList_nodes_perm`); the
recipe of the owner reads words of the new word program (`RootTree.owner_within`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## The addresses read by the recipes -/

/-- A recipe reads words of a program when all its addresses lie in it. -/
theorem Expr.within_of_addresses (n : ℕ) : ∀ e : Expr, (∀ w ∈ e.addresses, w < n) → e.Within n
  | .coupon _ s t, h => ⟨h s (by simp [Expr.addresses]),h t (by simp [Expr.addresses])⟩
  | .identity w, h => h w (by simp [Expr.addresses])
  | .cup w, h => h w (by simp [Expr.addresses])
  | .cap w, h => h w (by simp [Expr.addresses])
  | .comp f g, h => ⟨Expr.within_of_addresses n f fun w hw => h w (List.mem_append_left _ hw),
      Expr.within_of_addresses n g fun w hw => h w (List.mem_append_right _ hw)⟩
  | .tensor f g, h => ⟨Expr.within_of_addresses n f fun w hw => h w (List.mem_append_left _ hw),
      Expr.within_of_addresses n g fun w hw => h w (List.mem_append_right _ hw)⟩

/-- The addresses read by the enlarged branch of a graft (graft `j`, strips from `k` on). -/
theorem TreeAddrs.enlargedBranch_addresses (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram)
    (lab : IslandShape → ℕ) (A : ℕ) {Q : ℕ → Prop} (hE : Q ta.empty) (hS : Q ta.strand) (hD : Q ta.dualStrand)
    (hL : Q ea.leg) (hJ : ∀ j k, Q (ta.yFirst j k) ∧ Q (ta.yLast j k) ∧ Q (ea.stripOut j k))
    (hDec : ∀ j, Q (ta.decWord j) ∧ Q (ta.input j) ∧ Q (ea.leafIn j)) (dec j : ℕ) :
    ∀ (k : ℕ) (links : List StripLink), ∀ w ∈ (ta.enlargedBranch ea ws lab A dec j k links).addresses, Q w
  | _, [] => by
      intro w hw
      have h : w = ta.dualStrand ∨ w = ta.empty ∨ w = ta.decWord j ∨ w = ta.input j ∨ w = ta.strand ∨
          w = ea.leafIn j := by
        simp only [TreeAddrs.enlargedBranch,TreeAddrs.enlargedLeaf,TreeAddrs.decoderStep,Expr.addresses,
          List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hw
        tauto
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hD
      · exact hE
      · exact (hDec j).1
      · exact (hDec j).2.1
      · exact hS
      · exact (hDec j).2.2
  | k, _ :: rest => by
      intro w hw
      by_cases hb : w ∈ (ta.enlargedBranch ea ws lab A dec j (k + 1) rest).addresses
      · exact TreeAddrs.enlargedBranch_addresses ta ea ws lab A hE hS hD hL hJ hDec dec j (k + 1) rest w hb
      · have h : w = ea.leg ∨ w = ea.stripOut j k ∨ w = ta.yFirst j k ∨ w = ta.yLast j k := by
          simp only [TreeAddrs.enlargedBranch,Expr.addresses,List.mem_append,List.mem_cons,List.not_mem_nil,
            or_false] at hw
          tauto
        rcases h with rfl | rfl | rfl | rfl
        · exact hL
        · exact (hJ j k).2.2
        · exact (hJ j k).1
        · exact (hJ j k).2.1

/-- The addresses read by the enlarged COPY of the legs with the enlarged branches, from the graft `j` on. -/
theorem TreeAddrs.enlargedComb_addresses (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram)
    (lab : IslandShape → ℕ) (A : ℕ) {Q : ℕ → Prop} (hE : Q ta.empty) (hS : Q ta.strand) (hD : Q ta.dualStrand)
    (hL : Q ea.leg) (hL2 : Q ea.leg2) (hJ : ∀ j k, Q (ta.yFirst j k) ∧ Q (ta.yLast j k) ∧ Q (ea.stripOut j k))
    (hDec : ∀ j, Q (ta.decWord j) ∧ Q (ta.input j) ∧ Q (ea.leafIn j)) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), ∀ w ∈ (ta.enlargedComb ea ws lab A j gs).addresses, Q w
  | _, [] => by
      intro w hw
      simp only [TreeAddrs.enlargedComb,Expr.addresses,List.mem_singleton] at hw
      rw [hw]
      exact hE
  | j, [g] => by
      intro w hw
      simp only [TreeAddrs.enlargedComb] at hw
      exact TreeAddrs.enlargedBranch_addresses ta ea ws lab A hE hS hD hL hJ hDec g.decoder j 0 g.links w hw
  | j, g :: g' :: gs => by
      intro w hw
      simp only [TreeAddrs.enlargedComb,Expr.addresses,List.mem_append,List.mem_cons,List.not_mem_nil,
        or_false] at hw
      rcases hw with (rfl | rfl) | h | h
      · exact hL
      · exact hL2
      · exact TreeAddrs.enlargedBranch_addresses ta ea ws lab A hE hS hD hL hJ hDec g.decoder j 0 g.links w h
      · exact TreeAddrs.enlargedComb_addresses ta ea ws lab A hE hS hD hL hL2 hJ hDec (j + 1) (g' :: gs) w h

/-- **The addresses read by the enlarged recipe of an island owner**: its input, the words of its enlarged ports and
the words of the island state that it reads. -/
theorem islandJE_addresses (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram) (lab : IslandShape → ℕ)
    (A : ℕ) (ad : IslandAddrs) (N chartL : ℕ) (gs : List GraftedDecoder) {Q : ℕ → Prop} (hI : Q ad.input)
    (hR : Q ea.root) (hE : Q ta.empty) (hS : Q ta.strand) (hD : Q ta.dualStrand) (hL : Q ea.leg) (hL2 : Q ea.leg2)
    (hJ : ∀ j k, Q (ta.yFirst j k) ∧ Q (ta.yLast j k) ∧ Q (ea.stripOut j k))
    (hDec : ∀ j, Q (ta.decWord j) ∧ Q (ta.input j) ∧ Q (ea.leafIn j)) :
    ∀ w ∈ (islandJE ta ea ws lab A ad N chartL gs).addresses, Q w := by
  intro w hw
  simp only [islandJE,TreeAddrs.enlargedTree,Expr.addresses,List.mem_append,List.mem_cons,List.not_mem_nil,
    or_false] at hw
  rcases hw with (rfl | rfl) | (rfl | rfl) | h
  · exact hI
  · exact hR
  · exact hR
  · exact hL
  · exact TreeAddrs.enlargedComb_addresses ta ea ws lab A hE hS hD hL hL2 hJ hDec 0 gs w h

section Retire

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (lab : IslandShape → ℕ)

/-- The label of the owner of a root tree is its island recipe. -/
theorem RootTree.owner_fst (m : Macro) (N chartL ω ℓ : ℕ) (t : RootTree) :
    (t.owner T lab m N chartL ω ℓ).1 = .inr (.comp (islandVacua t.shore (islandAt m.address m.1.length ℓ t 0)
      (.coupon ω (islandAt m.address m.1.length ℓ t 0) (m.1.length + 1))) (t.ownerMap T lab m N chartL ℓ)) := rfl

/-- **The state after the retirement of a root tree** (Lemmas 14.22, 14.23, 14.36 and 14.37): the drawing with the tree
replaced by its owner, the wiring record, the strand starts (those of the entrance, Lemma 14.34), the island probes
followed by the map part of the owner, and the nesting record of the new drawing. -/
def ReplayTable.retireState (s : MacroState) (t : RootTree) (N chartL ω ℓ : ℕ) : MacroState :=
  (t.retire T lab s.1 N chartL ω ℓ,(s.wiring,(s.strands,
    (s.probes ++ [t.ownerMap T lab s.1 N chartL ℓ],(t.retire T lab s.1 N chartL ω ℓ).nestingOf))))

/-- The retirement keeps the strand starts (Lemma 14.34). -/
@[simp] theorem ReplayTable.retireState_strands (s : MacroState) (t : RootTree) (N chartL ω ℓ : ℕ) :
    (T.retireState lab s t N chartL ω ℓ).strands = s.strands := rfl

/-- The retirement keeps the wiring record. -/
@[simp] theorem ReplayTable.retireState_wiring (s : MacroState) (t : RootTree) (N chartL ω ℓ : ℕ) :
    (T.retireState lab s t N chartL ω ℓ).wiring = s.wiring := rfl

/-- **The map part of the owner reads words of the new word program.** -/
theorem RootTree.ownerMap_within (m : Macro) (N chartL ℓ : ℕ) (t : RootTree) :
    (t.ownerMap T lab m N chartL ℓ).Within (m.1 ++ islandProgramE m.address m.1.length N ℓ t).length := by
  set n := (m.1 ++ islandProgramE m.address m.1.length N ℓ t).length with hn
  have le : (m.1 ++ islandProgram m.address m.1.length N ℓ t).length ≤ n := by
    simp only [hn,islandProgramE,List.length_append]
    omega
  have len : (m.1 ++ islandProgram m.address m.1.length N ℓ t).length =
      m.1.length + 2 + (crossNodesSeq m.address (m.1.length + 2) (islandLists ℓ t)).length + 1 := by
    simp only [islandProgram,List.length_append,List.length_cons,List.length_nil]
    omega
  have at_ : ∀ i, islandAt m.address m.1.length ℓ t i < n := fun i =>
    lt_of_lt_of_le (islandAt_lt m.1 m.address N ℓ t i) le
  have eat : ∀ i, enlargedAt m.address m.1.length N ℓ t i < n := fun i => enlargedAt_lt m.1 m.address N ℓ t i
  have h1 : m.1.length + 1 < n := by omega
  refine Expr.within_of_addresses n _ (islandJE_addresses _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · exact h1
  · exact at_ 3
  · exact at_ _
  · exact at_ _
  · exact at_ _
  · exact eat _
  · exact eat _
  · exact fun _ _ => ⟨at_ _,at_ _,eat _⟩
  · exact fun _ => ⟨at_ _,at_ _,eat _⟩

/-- **The recipe of the owner reads words of the new word program.** -/
theorem RootTree.owner_within (m : Macro) (N chartL ω ℓ : ℕ) (t : RootTree) :
    ∀ recipe, (t.owner T lab m N chartL ω ℓ).1 = .inr recipe →
      recipe.Within (m.1 ++ islandProgramE m.address m.1.length N ℓ t).length := by
  intro recipe hr
  rw [RootTree.owner_fst,Sum.inr.injEq] at hr
  subst hr
  set n := (m.1 ++ islandProgramE m.address m.1.length N ℓ t).length with hn
  have le : (m.1 ++ islandProgram m.address m.1.length N ℓ t).length ≤ n := by
    simp only [hn,islandProgramE,List.length_append]
    omega
  have len : (m.1 ++ islandProgram m.address m.1.length N ℓ t).length =
      m.1.length + 2 + (crossNodesSeq m.address (m.1.length + 2) (islandLists ℓ t)).length + 1 := by
    simp only [islandProgram,List.length_append,List.length_cons,List.length_nil]
    omega
  have h0 : islandAt m.address m.1.length ℓ t 0 < n := lt_of_lt_of_le (islandAt_lt m.1 m.address N ℓ t 0) le
  have h1 : m.1.length + 1 < n := by omega
  have hJ := RootTree.ownerMap_within T lab m N chartL ℓ t
  cases hs : t.shore
  · exact ⟨⟨h0,⟨h0,h1⟩⟩,hJ⟩
  · exact ⟨⟨⟨h0,h1⟩,h0⟩,hJ⟩

/-! ## The ports of a root tree -/

/-- Up to permutation, the ports of the nodes of a graft are `prev`, the later legs of its chain
    twice, and the names of its graft ports. -/
theorem graft_portList_perm (label dec input : ℕ) :
    ∀ (links : List StripLink) (prev : ℕ),
      (portList (linkNodes label prev links ++ [decoderNode dec input (linkEnd prev links)])).Perm
        (prev :: ((linkLegs prev links).tail ++ ((linkLegs prev links).tail ++
          (graftPorts links input).map Prod.fst)))
  | [], prev => by
      rw [List.perm_iff_count]
      intro a
      simp only [linkNodes,linkEnd,linkLegs,List.nil_append,List.tail_cons,graftPorts,portList,decoderNode,
        List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.append_nil,List.count_cons,
        List.count_nil]
      omega
  | (y₁,y₂,nx,fr) :: rest, prev => by
      have ih := List.perm_iff_count.mp (graft_portList_perm label dec input rest nx)
      rw [List.perm_iff_count]
      intro a
      have h := ih a
      have hL := linkLegs_eq_cons_tail nx rest
      set T' := (linkLegs nx rest).tail with hT'
      cases fr <;>
        simp only [linkNodes,linkEnd,linkLegs,List.tail_cons,graftPorts,Bool.false_eq_true,↓reduceIte,stripNode,
          portList_cons,List.cons_append,List.map_cons,List.map_append,List.map_nil,List.count_cons,
          List.count_append,List.count_nil,hL] at h ⊢ <;>
        omega

/-- Up to permutation, the ports of the nodes of the grafts are their roots, the later legs of
    their chains twice, and the names of their graft ports. -/
theorem grafts_portList_perm {K : Type} [Field K] [StarRing K] (T : ReplayTable K) :
    ∀ gs : List GraftedDecoder, (portList (gs.flatMap (GraftedDecoder.nodes T))).Perm
      (gs.map GraftedDecoder.root ++ ((gs.flatMap fun g => (linkLegs g.root g.links).tail) ++
        ((gs.flatMap fun g => (linkLegs g.root g.links).tail) ++
          (gs.flatMap fun g => graftPorts g.links g.input).map Prod.fst)))
  | [] => by simp [portList]
  | g :: gs => by
      have ih := List.perm_iff_count.mp (grafts_portList_perm T gs)
      have hg' : (portList (GraftedDecoder.nodes T g)).Perm (g.root :: ((linkLegs g.root g.links).tail ++
          ((linkLegs g.root g.links).tail ++ (graftPorts g.links g.input).map Prod.fst))) :=
        graft_portList_perm (T.strip g.shore) g.decoder g.input g.links g.root
      have hg := List.perm_iff_count.mp hg'
      rw [List.perm_iff_count]
      intro a
      have h₁ := ih a
      have h₂ := hg a
      simp only [List.flatMap_cons,portList_append,List.map_cons,List.map_append,List.count_append,
        List.count_cons] at h₁ h₂ ⊢
      omega

variable {T lab}

/-- **The ports of a root tree** (Lemma 14.22): its legs and the legs of its chains twice each, and the contour ports
once. -/
theorem RootTree.portList_nodes_perm {t : RootTree} {word : ℕ → Word} (good : t.Good T word) :
    (portList (t.nodes T)).Perm (t.inner ++ (t.inner ++ t.ports.map Prod.fst)) := by
  have h := List.perm_iff_count.mp (grafts_portList_perm T t.grafts)
  rw [List.perm_iff_count]
  intro a
  have h₁ := h a
  rw [good.roots] at h₁
  simp only [RootTree.nodes,portList_cons,ports_copyNode,RootTree.inner,RootTree.tails,RootTree.ports,
    List.map_flatMap,List.count_append] at h₁ ⊢
  omega

/-- The inner ribbons of a root tree are not its contour ports. -/
theorem RootTree.inner_not_port {t : RootTree} {word : ℕ → Word} (good : t.Good T word) :
    ∀ x ∈ t.inner, x ∉ t.ports.map Prod.fst := by
  intro x hx hp
  obtain ⟨p,hpp,rfl⟩ := List.mem_map.mp hp
  obtain ⟨old,-⟩ := good.port_old T hpp
  have legW : word p.1 = [(T.L.strand t.shore,false)] := by
    rcases List.mem_append.mp hx with h | h
    · rw [← good.roots] at h
      obtain ⟨g,hg,e⟩ := List.mem_map.mp h
      rw [← e]
      exact good.legWord T hg (ReplayTable.head_mem_linkLegs g.root g.links)
    · obtain ⟨g,hg,hgt⟩ := List.mem_flatMap.mp h
      exact good.legWord T hg (List.mem_of_mem_tail hgt)
  exact T.old_ne_strand t.shore old legW rfl


/-- The ports of the nodes of a graft off its leg ribbons are its contour ports. -/
theorem graft_ports_flagged (label dec input : ℕ) :
    ∀ (links : List StripLink) (prev : ℕ), ∀ p ∈ (linkNodes label prev links ++
        [decoderNode dec input (linkEnd prev links)]).flatMap Prod.snd,
      p.1 ∉ linkLegs prev links → p ∈ graftPorts links input
  | [], prev => by
      intro p hp hl
      simp only [linkNodes,linkEnd,List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,decoderNode,
        List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl
      · simp [graftPorts]
      · exact absurd (by simp [linkLegs]) hl
  | (y₁,y₂,nx,fr) :: rest, prev => by
      intro p hp hl
      have hl' : p.1 ≠ prev ∧ p.1 ∉ linkLegs nx rest := by
        simp only [linkLegs,List.mem_cons,not_or] at hl
        exact hl
      simp only [linkNodes,linkEnd,List.cons_append,List.flatMap_cons,List.mem_append] at hp
      rcases hp with hp | hp
      · have hnx : p.1 ≠ nx := fun e => hl'.2 (by rw [e,linkLegs_eq_cons_tail]; exact List.mem_cons_self)
        cases fr <;> simp only [stripNode,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,
          or_false] at hp <;> rcases hp with rfl | rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hl'.1
          | exact absurd rfl hnx
          | simp [graftPorts]
      · have := graft_ports_flagged label dec input rest nx p (by simpa [List.flatMap_append] using hp) hl'.2
        cases fr <;> simp [graftPorts,this]

/-- **The ports of a root tree off its inner ribbons are the ports of its owner.** -/
theorem RootTree.ports_of_nodes {t : RootTree} {word : ℕ → Word} (good : t.Good T word) :
    ∀ p ∈ (t.nodes T).flatMap Prod.snd, p.1 ∉ t.inner → p ∈ t.ports := by
  intro p hp hI
  simp only [RootTree.nodes,List.flatMap_cons,List.mem_append] at hp
  rcases hp with hp | hp
  · simp only [copyNode,List.mem_map] at hp
    obtain ⟨e,he,rfl⟩ := hp
    exact absurd (List.mem_append_left _ he) hI
  · obtain ⟨v,hv,hpv⟩ := List.mem_flatMap.mp hp
    obtain ⟨g,hg,hvg⟩ := List.mem_flatMap.mp hv
    have notLeg : p.1 ∉ linkLegs g.root g.links := by
      intro hl
      rw [linkLegs_eq_cons_tail] at hl
      rcases List.mem_cons.mp hl with h | h
      · apply hI
        refine List.mem_append_left _ ?_
        rw [← good.roots,h]
        exact List.mem_map_of_mem hg
      · exact hI (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,hg,h⟩))
    have := graft_ports_flagged (T.strip g.shore) g.decoder g.input g.links g.root p
      (List.mem_flatMap.mpr ⟨v,hvg,hpv⟩) notLeg
    exact List.mem_flatMap.mpr ⟨g,hg,this⟩

/-- **The ribbons of the retired drawing** are the ribbons of the drawing off the tree, with their words. -/
theorem RootTree.retire_names {t : RootTree} {m : Macro} (wf : m.WellFormed) (N chartL ω ℓ : ℕ) :
    ∀ e ∈ (t.retire T lab m N chartL ω ℓ).2.1.map Prod.fst,
      e ∈ m.2.1.map Prod.fst ∧ e ∉ t.inner ∧ macroWord (t.retire T lab m N chartL ω ℓ) e = macroWord m e := by
  intro e he
  simp only [RootTree.retire,Macro.replaceRegion,Macro.extendWords,List.append_nil,List.map_filter,
    List.mem_map,List.mem_filter,decide_eq_true_eq] at he
  obtain ⟨r,⟨hr,hI⟩,rfl⟩ := he
  refine ⟨List.mem_map_of_mem hr,hI,?_⟩
  rw [RootTree.retire,macroWord_replaceRegion _ _ _ _ _ _ hI (by simp)]
  exact macroWord_extendWords m wf _ _ (List.mem_map_of_mem hr)

/-- **The retired drawing is well formed** (Section 14): the tree's legs and chain legs are read twice inside it, its
other ports are the ports of the owner, and the owner reads words of the new program. -/
theorem RootTree.retire_wellFormed {t : RootTree} {m : Macro} (wf : m.WellFormed) (good : t.Good T (macroWord m))
    (sub : (t.nodes T).Subperm m.2.2) (N chartL ω ℓ : ℕ) : (t.retire T lab m N chartL ω ℓ).WellFormed := by
  have wf' := Macro.wellFormed_extendWords m wf (islandProgramE m.address m.1.length N ℓ t)
  refine Macro.wellFormed_replaceRegion_ports _ wf' (t.nodes T) [t.owner T lab m N chartL ω ℓ] t.inner [] sub
    (t.ports.map Prod.fst) (RootTree.portList_nodes_perm good) ?_ good.inner_nodup List.nodup_nil
    (RootTree.inner_not_port good) (fun x hx => absurd hx List.not_mem_nil) (fun e he => absurd he List.not_mem_nil)
    (fun r hr => absurd hr List.not_mem_nil) ?_
  · simp [portList,RootTree.owner]
  · intro v hv recipe hr
    rw [List.mem_singleton] at hv
    subst hv
    exact t.owner_within T lab m N chartL ω ℓ recipe hr

end Retire

end SymPlGH.Record.Direct
