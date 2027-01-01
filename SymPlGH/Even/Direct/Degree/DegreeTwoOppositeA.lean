module

public import SymPlGH.Even.Direct.OppositePass

/-!
# The two ends of the old ribbons after the degree-two move of case A

Lemmas 14.8 and 14.23: every step of the writer of case A keeps
a port with each flag on every ribbon of old letters (`OldOpposite`). The clearing and fusion of the connection keep it
(`clearFuse_opposite`: two clearings, the fused COPY node and corner, whose fused leg carries a strand letter, and the
renaming), so does the corner pass before them (`connect_opposite`), the contraction of the stem of `z` before that
(`degreeTwo_opposite`), the empty word and the relisting of the two COPY nodes (`tag0WriteA_opposite`), and so the
writer with the names of the sweep (`tag0WriteASwept_opposite`). Each step reads the hypotheses of its value theorem,
through the bundles `ClearFuseHyps`, `ConnectHyps` and `DegreeTwoHyps` and the theorems that establish them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The clearing and fusion of a connection keep the two ends of the old ribbons** (Section 14): the
two clearings keep them, the fused COPY node and corner keep the ports of the region off the fused legs and host ribbon,
the fused leg carries a strand letter, and the reordering of the COPY node and the renaming keep them. -/
theorem clearFuse_opposite (m : Macro) (s : Bool) (rx : ℕ) (Ox : List ℕ) (Lx : List StripLink) (cin bx : ℕ) (rx' : ℕ)
    (Ox' : List ℕ) (Lx' : List StripLink) (hx' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ))
    (By By' e₀ : ℕ) (X : List MacroVertex)
    (H : T.ClearFuseHyps m s rx Ox Lx cin bx rx' Ox' Lx' hx' tx Bx Bx' tx' By By' e₀ X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.clearFuse m s rx Ox Lx cin bx rx' Ox' Lx' hx' tx Bx Bx' tx' By By' e₀) := by
  obtain ⟨H₁,H₂,hn₃,-,-,w₁,-,-,hn₄⟩ := T.clearFuse_hyps H mates
  have opp₂ := T.clearOpt_opposite m s rx Ox Lx _ Bx Bx' e₀ tx H₁ opp
  have opp₃ := T.clearOpt_opposite (T.clearOpt m s rx Lx tx Bx Bx' e₀) s rx' Ox' Lx' _ By By' e₀ tx' H₂ opp₂
  set m₃ := T.clearOpt (T.clearOpt m s rx Lx tx Bx Bx' e₀) s rx' Lx' tx' By By' e₀ with hm₃
  set ℓ := linkEnd rx Lx with hℓ
  set ℓ' := linkEnd rx' Lx' with hℓ'
  set O₁ := clearOthers Lx Ox tx with hO₁
  set O₂ := clearOthers Lx' Ox' tx' with hO₂
  set R := [copyNode T.L (ℓ :: O₁),copyNode T.L (ℓ' :: O₂),cornerNode (T.L.corner s) ℓ cin bx,
    cornerNode (T.L.corner s) ℓ' bx hx'] with hR
  set R' := [copyNode T.L (ℓ :: (O₁ ++ O₂)),cornerNode (T.L.corner s) ℓ cin hx'] with hR'
  have sub₃ : R.Subperm m₃.2.2 := (List.sublist_append_left _ _).subperm.trans hn₃.symm.subperm
  have keepFlags : ∀ q ∈ R.flatMap Prod.snd, q.1 ∉ [ℓ,ℓ',bx] →
      q.1 ∉ ([(ℓ,(m₃.2.1.lookup ℓ).getD 0)] : List (ℕ × ℕ)).map Prod.fst → q ∈ R'.flatMap Prod.snd := by
    intro q hq hI _
    obtain ⟨n,fl⟩ := q
    simp only [hR,hR',copyNode,cornerNode,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,
      List.map_append,List.mem_append,List.mem_cons,List.mem_map,List.not_mem_nil,or_false,Prod.mk.injEq] at hq hI ⊢
    rcases hq with (⟨h,rfl⟩ | ⟨a,ha,rfl,rfl⟩) | (⟨h,rfl⟩ | ⟨a,ha,rfl,rfl⟩) | (⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩) |
      ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩
    · exact absurd (Or.inl h) hI
    · exact Or.inl (Or.inr (Or.inl ⟨a,ha,rfl,rfl⟩))
    · exact absurd (Or.inr (Or.inl h)) hI
    · exact Or.inl (Or.inr (Or.inr ⟨a,ha,rfl,rfl⟩))
    · exact absurd (Or.inl h) hI
    · exact Or.inr (Or.inr (Or.inl ⟨h,rfl⟩))
    · exact absurd (Or.inr (Or.inr h)) hI
    · exact absurd (Or.inr (Or.inl h)) hI
    · exact absurd (Or.inr (Or.inr h)) hI
    · exact Or.inr (Or.inr (Or.inr ⟨h,rfl⟩))
  have freshFlags : ∀ e ∈ ([(ℓ,(m₃.2.1.lookup ℓ).getD 0)] : List (ℕ × ℕ)).map Prod.fst,
      ((e,false) ∈ R'.flatMap Prod.snd ∧ (e,true) ∈ R'.flatMap Prod.snd) ∨
      ∃ x ∈ macroWord (m₃.replaceRegion R R' [ℓ,ℓ',bx] [(ℓ,(m₃.2.1.lookup ℓ).getD 0)]) e,
        x.1 ∉ T.oldLetters := by
    intro e he
    simp only [List.map_cons,List.map_nil,List.mem_singleton] at he
    subst he
    refine Or.inr ⟨(T.L.strand s,false),?_,T.strand_notOld s⟩
    rw [macroWord_replaceRegion_fresh m₃ R R' [ℓ,ℓ',bx] [(ℓ,(m₃.2.1.lookup ℓ).getD 0)] (List.nodup_singleton _) ℓ
      ((m₃.2.1.lookup ℓ).getD 0) (List.mem_singleton_self _) fun _ => List.mem_cons_self]
    show (T.L.strand s,false) ∈ macroWord m₃ ℓ
    rw [w₁]
    exact List.mem_singleton_self _
  have opp₄ := opp₃.replaceRegion R R' [ℓ,ℓ',bx] [(ℓ,(m₃.2.1.lookup ℓ).getD 0)] sub₃ keepFlags freshFlags
  have opp₅ := T.oldOpposite_permCopy _ opp₄ (ℓ :: (O₁ ++ O₂)) (ℓ :: (O₂ ++ O₁))
    ((List.sublist_append_left _ _).subperm.trans hn₄.symm.subperm) fun x hx => by
      simp only [List.mem_cons,List.mem_append] at hx ⊢; tauto
  exact opp₅.rename_swap ℓ ℓ'

/-- **The connection keeps the two ends of the old ribbons** (Section 14): the corner pass keeps them,
then the clearing and fusion. -/
theorem connect_opposite (m : Macro) (s : Bool) (rx : ℕ) (Ox : List ℕ) (Lx : List StripLink) (ax hx : ℕ)
    (fs : List FringeLeaf) (bx : ℕ) (rx' : ℕ) (Ox' : List ℕ) (Lx' : List StripLink) (hx' : ℕ)
    (σ : ℕ → ℕ) (g B B' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ)) (By By' e₀ : ℕ)
    (X₀ : List MacroVertex)
    (H : T.ConnectHyps m s rx Ox Lx ax hx fs bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀ X₀)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters
      (T.connectWrite m s rx Ox Lx ax hx fs bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀) := by
  have FA := List.nodup_append.mp H.fresh
  have ndPass : ((fs.flatMap leafOld).map σ ++ [g,B,B']).Nodup := by
    have := FA.1; simpa only [List.append_assoc] using this
  have opp₁ := T.passOpt_opposite m H.wf opp s σ fs rx Lx ax hx bx g B B' e₀ _ H.hn H.path H.ndPath H.shapes
    H.hostsOld H.whx (fun x hx => H.freshOut x (List.mem_append_left _ hx)) ndPass H.cwx
  exact T.clearFuse_opposite (T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀) s rx Ox (passLinks fs Lx g B B')
    (passIn fs ax hx) bx rx' Ox' Lx' hx' tx Bx Bx' tx' By By' e₀ (X₀ ++ T.passExtra m σ fs ax hx B B' e₀)
    (T.connect_clearFuseHyps m s rx Ox Lx ax hx fs bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀ X₀ H
      mates).2.2.2 mates opp₁

/-- **The degree-two move keeps the two ends of the old ribbons** (Section 14), when both neighbours keep
other edges: the contraction of the stem of `z` keeps them, then the connection. -/
theorem degreeTwo_opposite (m : Macro) (s : Bool) (rz : ℕ) (Lz : List StripLink) (az bz : ℕ)
    (rx : ℕ) (Ox : List ℕ) (Lx : List StripLink) (ax hx : ℕ) (fx fz : List FringeLeaf) (bx : ℕ)
    (rx' : ℕ) (Ox' : List ℕ) (Lx' : List StripLink) (hx' : ℕ)
    (σ : ℕ → ℕ) (g B B' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ)) (By By' e₀ : ℕ)
    (X₀ : List MacroVertex)
    (H : T.DegreeTwoHyps m s rz Lz az bz rx Ox Lx ax hx fx fz bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀ X₀)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters
      (T.degreeTwoWrite m s rz Lz az bz rx Ox Lx ax hx fx fz bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀) := by
  have opp₁ : OldOpposite T.oldLetters
      (m.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz)) :=
    mergeStem_opposite T m H.wf (!s) rz az bz Lz _ H.hn H.ndz H.cwz H.waz opp
  exact T.connect_opposite (m.mergeRegion (T.stemRegion (!s) rz az bz Lz) (linkLegs rz Lz) (stemPairs az bz Lz)) s rx
    Ox Lx ax hx (fx ++ fz.map (FringeLeaf.renameAll (mergeRename (stemPairs az bz Lz))))
    (mergeRename (stemPairs az bz Lz) bx) rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀
    (X₀.map (renameNode (mergeRename (stemPairs az bz Lz))))
    (T.degreeTwo_connectHyps m s rz Lz az bz rx Ox Lx ax hx fx fz bx rx' Ox' Lx' hx' σ g B B' tx Bx Bx' tx' By By' e₀
      X₀ H).2 mates opp₁

/-- **The degree-two move on a written state keeps the two ends of the old ribbons** (Section 14), when both
neighbours keep other edges: the empty word and the relisting of the two COPY nodes keep them, then the degree-two
move. -/
theorem tag0WriteA_opposite (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (σ : ℕ → ℕ) (g B B' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ)) (By By' : ℕ)
    (fresh : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz)
      (((fringe dx ++ fringe dz).flatMap leafOld).map σ ++ [g,B,B'] ++
        (Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx) ++
          (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles tx')))).Nodup)
    (freshOut : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz)
      ∀ x ∈ ((fringe dx ++ fringe dz).flatMap leafOld).map σ ++ [g,B,B'] ++
        (Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx) ++
          (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles tx'))),
        x ∉ m.2.1.map Prod.fst)
    (txne : tx ≠ [])
    (txO : tx.map (·.1) = (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d))))
      (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail)
    (txOut : chainOut Bx tx = Bx') (txne' : tx' ≠ [])
    (txO' : tx'.map (·.1) =
      (rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail)
    (txOut' : chainOut By tx' = By')
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.tag0WriteA M hostIn legs root stem fringe d σ g B B' tx Bx Bx' tx' By By' m) := by
  obtain ⟨sZ,sPath,sX,sX',sPhys,sYs,sFixed,-,-,-,-⟩ := degreeTwo_separation T M m W.wf hostIn legs physical old
    root stem fringe W.coloured W.nodes W.phys W.ends W.copyLegs W.paths W.shored W.stemOld W.stemYs W.stemsApart
    W.leafOlds d z
  obtain ⟨shZ,shX',shAt⟩ := z.shores W.coloured W.shored
  have hostIn' := hostInWord_of T M m hostIn fringe W.coloured W.paths W.hostWord W.hostOutWord
  obtain ⟨-,-,sub₀,p₀,sub₁,p₁,X₀,H⟩ := T.tag0WriteA_degreeTwoHyps M m W.wf hostIn legs physical old root stem fringe
    W.nodes W.phys W.ends W.copyLegs W.paths W.chains W.leaves W.hostWord hostIn' W.hostOutWord W.coloured d z shZ shX'
    shAt (z.vertices W.coloured) σ g B B' tx Bx Bx' tx' By By' sZ sPath sX sX' sPhys sYs sFixed fresh freshOut txne
    txO txOut txne' txO' txOut'
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set m₀ := m.extendWords [.empty] with hm₀
  have opp₀ : OldOpposite T.oldLetters m₀ := opp.extendWords (NamesOK.of_wellFormed W.wf) _
  have opp₁ := T.oldOpposite_permCopy m₀ opp₀ (legs (M.vertex dx))
    (root dx :: (rotateAt (root dx) (legs (M.vertex dx))).tail) sub₀ fun x hx => p₀.subset hx
  have opp₂ := T.oldOpposite_permCopy _ opp₁ (legs (M.vertex dx'))
    (root dx' :: (rotateAt (root dx') (legs (M.vertex dx'))).tail) sub₁ fun x hx => p₁.subset hx
  exact T.degreeTwo_opposite _ (M.shore dx) (root dz) (stem dz) (hostIn dz) (hostName (M.name dz)) (root dx)
    ((rotateAt (root dx) (legs (M.vertex dx))).tail) (stem dx) (hostIn dx) (hostName (M.name dx)) (fringe dx)
    (fringe dz) (hostIn dx') (root dx') ((rotateAt (root dx') (legs (M.vertex dx'))).tail) (stem dx')
    (hostName (M.name dx')) σ g B B' tx Bx Bx' tx' By By' m.1.length X₀ H mates opp₂

/-- **The writer of case A with the names of the sweep keeps the two ends of the old ribbons** (Section 14): on
a written state whose COPY nodes at `x` and `x'` have other legs, when the base is above every ribbon of the drawing. -/
theorem tag0WriteASwept_opposite (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.tag0WriteASwept M hostIn legs root stem fringe d b m) := by
  obtain ⟨fresh,freshOut,ne,ne'⟩ := T.tag0WriteASwept_fresh M m hostIn legs physical old root stem fringe W d z h₁ h₂
    b hb
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set Ox := (rotateAt (root dx) (legs (M.vertex dx))).tail with hOx
  set Ox' := (rotateAt (root dx') (legs (M.vertex dx'))).tail with hOx'
  exact T.tag0WriteA_opposite M m hostIn legs physical old root stem fringe W d z (tag0Rename M hostIn stem fringe d b)
    (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) (clearChain b 2 Ox 0) (sweepName b 2 0)
    (chainOut (sweepName b 2 0) (clearChain b 2 Ox 0)) (clearChain b 3 Ox' 0) (sweepName b 3 0)
    (chainOut (sweepName b 3 0) (clearChain b 3 Ox' 0)) fresh freshOut ne (clearChain_fst b 2 Ox 0) rfl ne'
    (clearChain_fst b 3 Ox' 0) rfl mates opp

end ReplayTable

end SymPlGH.Record.Direct
