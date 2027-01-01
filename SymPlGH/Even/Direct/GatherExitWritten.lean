module

public import SymPlGH.Even.Direct.GatherExit
public import SymPlGH.Even.Direct.StemInsertWritten
public import SymPlGH.Even.Direct.Leaf.LeafPetalDesign
public import SymPlGH.Even.Direct.ChainWalk

/-!
# The written drawing after the exit of a vacuum

Theorem 14.10. The exit of the vacuum `ω` on the
wire `r` through the last strip of the stem of a black dart `i` (`exitVac` at the corner end) appends the strip of the
wire to the stem: the last link `(y₁, y₂, ℓ)` reads the new strand ribbon `x`, and the link `(r, r'', ℓ)` follows
(`exitStem`); the vacuum reads `r''`. The drawing after the step writes the same live map (`exitVac_written`), with the
face assignment extended by `r''` on the face before `i` (`exitVac_faces`), and the step keeps the typing of the route:
the two strips are physical coupons of list `1` and the vacuum keeps its port word (`typedStep_exitVac`). The written
drawing lays out the last strip of the stem and the vacuum as the exit reads them (`exitVac_layout`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The stem after the exit**: the last link reads the new strand ribbon `x`, and the strip of the wire `r → r''`
follows it at the corner end. -/
def exitStem (pre : List StripLink) (y₁ y₂ x r r'' ℓ : ℕ) : List StripLink :=
  pre ++ [(y₁,y₂,x,false),(r,r'',ℓ,false)]

/-- The link nodes of a chain with one more unflipped link end with its strip node. -/
theorem linkNodes_last (label prev₀ : ℕ) (pre : List StripLink) (y₁ y₂ ℓ : ℕ) :
    linkNodes label prev₀ (pre ++ [(y₁,y₂,ℓ,false)]) =
      linkNodes label prev₀ pre ++ [stripNode label ℓ y₁ y₂ (linkEnd prev₀ pre)] := by
  simp [linkNodes_append', linkNodes]

/-- The link nodes of the exit stem are those of the prefix followed by two strip nodes. -/
theorem linkNodes_exitStem (label prev₀ : ℕ) (pre : List StripLink) (y₁ y₂ x r r'' ℓ : ℕ) :
    linkNodes label prev₀ (exitStem pre y₁ y₂ x r r'' ℓ) =
      linkNodes label prev₀ pre ++ [stripNode label x y₁ y₂ (linkEnd prev₀ pre),stripNode label ℓ r r'' x] := by
  simp [exitStem, linkNodes_append', linkNodes]

/-- The legs of the exit stem are those of the prefix followed by `x` and `ℓ`. -/
theorem linkLegs_exitStem (prev₀ : ℕ) (pre : List StripLink) (y₁ y₂ x r r'' ℓ : ℕ) :
    linkLegs prev₀ (exitStem pre y₁ y₂ x r r'' ℓ) = linkLegs prev₀ pre ++ [x,ℓ] := by
  rw [exitStem, linkLegs_append']
  simp [linkLegs]

/-- The end of the exit stem is `ℓ`. -/
theorem linkEnd_exitStem (prev₀ : ℕ) (pre : List StripLink) (y₁ y₂ x r r'' ℓ : ℕ) :
    linkEnd prev₀ (exitStem pre y₁ y₂ x r r'' ℓ) = ℓ := by
  rw [exitStem, linkEnd_append']
  rfl

/-- The `y`-names of the exit stem are those of the prefix followed by four new names. -/
theorem chainYs_exitStem (pre : List StripLink) (y₁ y₂ x r r'' ℓ : ℕ) :
    chainYs (exitStem pre y₁ y₂ x r r'' ℓ) = chainYs pre ++ [y₁,y₂,r,r''] := by
  simp [exitStem, chainYs_append', chainYs]

/-- The `y`-names of a chain with one more link end with its two `y`-names. -/
theorem chainYs_last (pre : List StripLink) (y₁ y₂ ℓ : ℕ) :
    chainYs (pre ++ [(y₁,y₂,ℓ,false)]) = chainYs pre ++ [y₁,y₂] := by
  simp [chainYs_append', chainYs]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The layout of the exit** (Section 14): the last strip of the stem of `i` and the vacuum on the wire `r`
are nodes of the drawing beside the others; the legs of the strip read the strand of the shore, its two `Y` ribbons one
word, and `r` is a ribbon of the drawing. -/
theorem exitVac_layout (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ} (hi : i ∈ M.blackDarts)
    (pre : List StripLink) (y₁ y₂ : ℕ) (hstem : stem i = pre ++ [(y₁,y₂,legName (M.name i),false)])
    {ω r : ℕ} (vac : (.inl ω,[(r,false)]) ∈ old) :
    m.2.2.Perm (T.exitOld (M.shore i) (legName (M.name i)) (linkEnd (root i) pre) y₁ y₂ ω r ++
        (M.corners T.L hostIn ++ M.copies T.L legs ++ (linkNodes (T.strip (M.shore i)) (root i) pre ++
          ((fringe i).flatMap (FringeLeaf.nodes T) ++ (M.blackDarts.filter fun k => decide (k ≠ i)).flatMap
            fun k => linkNodes (T.strip (M.shore k)) (root k) (stem k) ++ (fringe k).flatMap (FringeLeaf.nodes T))) ++
          old.erase (.inl ω,[(r,false)]))) ∧
      macroWord m (legName (M.name i)) = [(T.L.strand (M.shore i),false)] ∧
      macroWord m (linkEnd (root i) pre) = [(T.L.strand (M.shore i),false)] ∧
      macroWord m y₂ = macroWord m y₁ ∧ r ∈ m.2.1.map Prod.fst := by
  have cw := W.chains i hi
  rw [hstem] at cw
  have legs_i : linkLegs (root i) (pre ++ [(y₁,y₂,legName (M.name i),false)]) =
      linkLegs (root i) pre ++ [legName (M.name i)] :=
    linkLegs_append_single y₁ y₂ _ false (root i) pre
  have lastIn : (y₁,y₂,legName (M.name i),false) ∈ pre ++ [(y₁,y₂,legName (M.name i),false)] := by simp
  have physPerm := W.phys.trans (T.stemPhysical_split M root stem fringe hi)
  rw [hstem, linkNodes_last] at physPerm
  refine ⟨?_, cw.1 _ (by rw [legs_i]; simp), cw.1 _ (by rw [legs_i]; exact List.mem_append_left _ (linkEnd_mem _ _)),
    (cw.2 _ lastIn).1, W.wf.ports _ (W.nodes.symm.subset (List.mem_append_right _ vac)) (r,false) (by simp)⟩
  refine W.nodes.trans ?_
  have big := ((List.Perm.refl (M.corners T.L hostIn ++ M.copies T.L legs ++
    ([] : List (List ℕ)).map (copyNode T.L))).append physPerm).append (List.perm_cons_erase vac)
  refine big.trans ?_
  rw [List.perm_iff_count]; intro z
  simp only [exitOld, List.map_nil, List.append_nil, List.count_append, List.count_cons, List.count_nil]
  omega

/-- **The exit of a vacuum through the last strip of a stem keeps the written drawing** (Section 14):
the strip of the wire of the vacuum is appended to the stem of `i` at the corner end, the vacuum reads `r''`. -/
theorem exitVac_written (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ} (hi : i ∈ M.blackDarts)
    (pre : List StripLink) (y₁ y₂ : ℕ) (hstem : stem i = pre ++ [(y₁,y₂,legName (M.name i),false)])
    {ω r : ℕ} (hω : ω ∈ T.vacua (!M.shore i)) (vac : (.inl ω,[(r,false)]) ∈ old)
    (oldR : ∀ a ∈ macroWord m r, a.1 ∈ T.oldLetters) (basedR : PathChain T.letterPath 1 (macroWord m r))
    (rStem : ∀ k ∈ M.blackDarts, r ∉ chainYs (stem k))
    (rLeaf : ∀ k ∈ M.blackDarts, ∀ f ∈ fringe k, r ∉ leafOld f)
    (x r'' : ℕ) (new : ∀ e ∈ [x,r''], e ∉ m.2.1.map Prod.fst) (xr'' : x ≠ r'') :
    let m' := T.exitVac m (M.shore i) (legName (M.name i)) (linkEnd (root i) pre) y₁ y₂ ω r x r''
    let stem' := Function.update stem i (exitStem pre y₁ y₂ x r r'' (legName (M.name i)))
    macroDenote T.alphabet m = macroDenote T.alphabet m' ∧
      WrittenData T M m' hostIn legs (T.stemPhysical M root stem' fringe)
        (old.erase (.inl ω,[(r,false)]) ++ [(.inl ω,[(r'',false)])]) root stem' fringe ∧
      (∀ e ∈ m.2.1.map Prod.fst, e ∈ m'.2.1.map Prod.fst ∧ macroWord m' e = macroWord m e) ∧
      (∀ e ∈ m'.2.1.map Prod.fst, e ∈ m.2.1.map Prod.fst ∨ e ∈ [x,r'']) ∧
      macroWord m' x = [(T.L.strand (M.shore i),false)] ∧ macroWord m' r'' = macroWord m r ∧ m'.1 = m.1 := by
  intro m' stem'
  have col := W.coloured
  set ℓ := legName (M.name i) with hℓ
  set prev := linkEnd (root i) pre with hprev
  set vacN : MacroVertex := (.inl ω,[(r,false)]) with hvacN
  have stem_in := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).1
  have leafIn := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).2
  have namesB := fun k (hk : k ∈ M.blackDarts) => W.names_of_black T hk
  have cw := W.chains i hi
  rw [hstem] at cw
  have legs_i : linkLegs (root i) (pre ++ [(y₁,y₂,ℓ,false)]) = linkLegs (root i) pre ++ [ℓ] :=
    linkLegs_append_single y₁ y₂ ℓ false (root i) pre
  have lastIn : (y₁,y₂,ℓ,false) ∈ pre ++ [(y₁,y₂,ℓ,false)] := by simp
  obtain ⟨hn, wℓ, wprev, wy, rIn⟩ := T.exitVac_layout M m hostIn legs physical old root stem fringe W hi pre y₁ y₂ hstem
    vac
  have xNew : x ∉ m.2.1.map Prod.fst := new x (by simp)
  have r''New : r'' ∉ m.2.1.map Prod.fst := new r'' (by simp)
  have rr'' : r ≠ r'' := fun h => r''New (h ▸ rIn)
  -- the nodes: the last strip of the stem and the vacuum first
  set restPhys := (fringe i).flatMap (FringeLeaf.nodes T) ++ (M.blackDarts.filter fun k => decide (k ≠ i)).flatMap
    fun k => linkNodes (T.strip (M.shore k)) (root k) (stem k) ++ (fringe k).flatMap (FringeLeaf.nodes T) with hrest
  set X := M.corners T.L hostIn ++ M.copies T.L legs ++ (linkNodes (T.strip (M.shore i)) (root i) pre ++ restPhys) ++
    old.erase vacN with hX
  obtain ⟨v, wf', n', keep, names, wx, wr'', prog⟩ := T.exitVac_spec m W.wf (M.shore i) ℓ prev y₁ y₂ ω r x r'' X hn
    hω oldR wℓ wprev wy new xr''
  have kw : ∀ e ∈ m.2.1.map Prod.fst, macroWord m' e = macroWord m e := fun e he => (keep e he).2
  have ysStem : ∀ k, chainYs (stem' k) = if k = i then chainYs pre ++ [y₁,y₂,r,r''] else chainYs (stem k) := by
    intro k
    by_cases ki : k = i
    · subst ki; simp [stem', chainYs_exitStem]
    · simp [stem', ki, Function.update_of_ne ki]
  have ysOld : chainYs (stem i) = chainYs pre ++ [y₁,y₂] := by rw [hstem, chainYs_last]
  have newChain : ChainWords (macroWord m') T.oldLetters T.letterPath (T.L.strand (M.shore i)) (root i)
      (exitStem pre y₁ y₂ x r r'' ℓ) := by
    refine ⟨fun e he => ?_, fun l hl => ?_⟩
    · rw [linkLegs_exitStem] at he
      rcases List.mem_append.mp he with he | he
      · have he' : e ∈ linkLegs (root i) (pre ++ [(y₁,y₂,ℓ,false)]) := by rw [legs_i]; exact List.mem_append_left _ he
        rw [kw e (stem_in i hi e (List.mem_append_left _ (by rw [hstem]; exact he')))]
        exact cw.1 e he'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact wx
        · rw [kw _ (namesB i hi).1]; exact wℓ
    · simp only [exitStem, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
      have inS : ∀ e ∈ chainYs (stem i), macroWord m' e = macroWord m e := fun e he =>
        kw e (stem_in i hi e (List.mem_append_right _ he))
      rcases hl with hl | rfl | rfl
      · have hl' : l ∈ pre ++ [(y₁,y₂,ℓ,false)] := List.mem_append_left _ hl
        rw [inS l.1 (by rw [hstem]; exact List.mem_flatMap.mpr ⟨l, hl', by simp⟩),
          inS l.2.1 (by rw [hstem]; exact List.mem_flatMap.mpr ⟨l, hl', by simp⟩)]
        exact cw.2 l hl'
      · show macroWord m' y₂ = macroWord m' y₁ ∧ (∀ a ∈ macroWord m' y₁, a.1 ∈ T.oldLetters) ∧
          PathChain T.letterPath 1 (macroWord m' y₁)
        rw [inS y₁ (by rw [ysOld]; simp), inS y₂ (by rw [ysOld]; simp)]
        exact cw.2 _ lastIn
      · show macroWord m' r'' = macroWord m' r ∧ (∀ a ∈ macroWord m' r, a.1 ∈ T.oldLetters) ∧
          PathChain T.letterPath 1 (macroWord m' r)
        rw [wr'', kw r rIn]
        exact ⟨rfl, oldR, basedR⟩
  refine ⟨v, {
    wf := wf'
    coloured := col
    shored := W.shored
    nodes := ?_
    phys := List.Perm.refl _
    ends := fun k hk => ?_
    copyLegs := W.copyLegs
    copy_rot := W.copy_rot
    paths := W.paths
    chains := fun k hk => ?_
    leaves := fun k hk f hf => ?_
    hostWord := fun k hk => by rw [kw _ (namesB k hk).2]; exact W.hostWord k hk
    hostOutWord := fun k hk f hf => by
      rw [kw _ (leafIn k hk f hf _ List.mem_cons_self)]
      exact W.hostOutWord k hk f hf
    stemOld := fun k hk j hj f hf z hz => ?_
    stemYs := fun k hk => ?_
    stemsApart := fun k hk j hj vne z hz => ?_
    leafOlds := W.leafOlds }, keep, names, wx, wr'', prog⟩
  · -- the nodes
    refine n'.trans ?_
    have p := T.stemPhysical_update M root stem fringe hi (root i) (exitStem pre y₁ y₂ x r r'' ℓ)
    rw [Function.update_eq_self, linkNodes_exitStem] at p
    have big := (List.Perm.refl (M.corners T.L hostIn ++ M.copies T.L legs ++
      ([] : List (List ℕ)).map (copyNode T.L))).append p |>.append
        (List.Perm.refl (old.erase vacN ++ [(.inl ω,[(r'',false)])]))
    refine List.Perm.trans ?_ big.symm
    rw [List.perm_iff_count]; intro z
    simp only [hX, hrest, hvacN, hprev, exitNew, List.map_nil, List.append_nil, List.count_append, List.count_cons,
      List.count_nil]
    omega
  · by_cases ki : k = i
    · subst ki
      simp only [stem', Function.update_self, linkEnd_exitStem]
    · simp only [stem', Function.update_of_ne ki]; exact W.ends k hk
  · by_cases ki : k = i
    · subst ki
      simp only [stem', Function.update_self]
      exact newChain
    · simp only [stem', Function.update_of_ne ki]
      exact chainWords_congr _ _ _ _ _ _ _ (fun e he => kw e (stem_in k hk e he)) (W.chains k hk)
  · obtain ⟨d₁,d₂,d₃,d₄,d₅⟩ := W.leaves k hk f hf
    have inL : ∀ e ∈ linkLegs f.leg f.links ++ chainYs f.links, e ∈ leafRibbons f := by
      intro e he
      simp only [leafRibbons,List.mem_cons,List.mem_append]
      rcases List.mem_append.mp he with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    have inputIn : f.input ∈ leafRibbons f := List.mem_cons_of_mem _ List.mem_cons_self
    refine ⟨d₁,d₂,chainWords_congr _ _ _ _ _ _ _ (fun e he => kw e (leafIn k hk f hf e (inL e he))) d₃,?_,?_⟩
    · rw [kw _ (leafIn k hk f hf _ inputIn)]; exact d₄
    · rw [kw _ (leafIn k hk f hf _ inputIn)]; exact d₅
  · have leafOldIn : ∀ z ∈ f.input :: f.links.flatMap (fun l => [l.1,l.2.1]), z ∈ m.2.1.map Prod.fst := by
      intro z h
      refine leafIn j hj f hf _ ?_
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h))
    have hz' : z ∈ chainYs (stem' k) := hz
    rw [ysStem k] at hz'
    by_cases ki : k = i
    · subst ki
      simp only [↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz'
      rcases hz' with hz' | rfl | rfl | rfl | rfl
      · exact W.stemOld k hk j hj f hf z (by show z ∈ chainYs (stem k); rw [ysOld]; exact List.mem_append_left _ hz')
      · exact W.stemOld k hk j hj f hf _ (by show _ ∈ chainYs (stem k); rw [ysOld]; simp)
      · exact W.stemOld k hk j hj f hf _ (by show _ ∈ chainYs (stem k); rw [ysOld]; simp)
      · exact rLeaf j hj f hf
      · exact fun h => r''New (leafOldIn _ h)
    · simp only [ki, ↓reduceIte] at hz'
      exact W.stemOld k hk j hj f hf z hz'
  · show (chainYs (stem' k)).Nodup
    rw [ysStem k]
    by_cases ki : k = i
    · subst ki
      have nd := W.stemYs k hk
      have nd' : (chainYs (stem k)).Nodup := nd
      rw [ysOld] at nd'
      have rNot : r ∉ chainYs pre ++ [y₁,y₂] := by rw [← ysOld]; exact rStem k hk
      have r''Not : r'' ∉ chainYs pre ++ [y₁,y₂] := fun h => r''New (stem_in k hk _ (List.mem_append_right _
        (by rw [ysOld]; exact h)))
      simp only [↓reduceIte]
      have e : chainYs pre ++ [y₁,y₂,r,r''] = (chainYs pre ++ [y₁,y₂]) ++ [r,r''] := by simp
      rw [e, List.nodup_append]
      refine ⟨nd', by simp [rr''], fun a ha b hb hab => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact rNot (hab ▸ ha)
      · exact r''Not (hab ▸ ha)
    · simp only [ki, ↓reduceIte]; exact W.stemYs k hk
  · have hz' : z ∈ chainYs (stem' k) := hz
    show z ∉ chainYs (stem' j)
    rw [ysStem k] at hz'
    rw [ysStem j]
    have newYs : ∀ z', z' = r ∨ z' = r'' → ∀ j ∈ M.blackDarts, z' ∉ chainYs (stem j) := by
      rintro z' (rfl | rfl) j' hj' h
      · exact rStem j' hj' h
      · exact r''New (stem_in j' hj' _ (List.mem_append_right _ h))
    by_cases ki : k = i
    · have ji : j ≠ i := fun e' => vne (by rw [e', ki])
      subst ki
      simp only [↓reduceIte, ji, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz' ⊢
      rcases hz' with hz' | rfl | rfl | rfl | rfl
      · exact W.stemsApart k hk j hj vne z (by show z ∈ chainYs (stem k); rw [ysOld]; exact List.mem_append_left _ hz')
      · exact W.stemsApart k hk j hj vne _ (by show _ ∈ chainYs (stem k); rw [ysOld]; simp)
      · exact W.stemsApart k hk j hj vne _ (by show _ ∈ chainYs (stem k); rw [ysOld]; simp)
      · exact newYs _ (Or.inl rfl) j hj
      · exact newYs _ (Or.inr rfl) j hj
    · simp only [ki, ↓reduceIte] at hz'
      by_cases ji : j = i
      · subst ji
        have zr : z ≠ r := fun h => rStem k hk (h ▸ hz')
        have zr'' : z ≠ r'' := fun h => r''New (stem_in k hk _ (List.mem_append_right _ (h ▸ hz')))
        have old₁ : z ∉ chainYs (stem j) := W.stemsApart k hk j hj vne z hz'
        rw [ysOld] at old₁
        simp only [↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at old₁ ⊢
        exact ⟨old₁.1, old₁.2.1, old₁.2.2, zr, zr''⟩
      · simp only [ji, ↓reduceIte]
        exact W.stemsApart k hk j hj vne z hz'

end ReplayTable

end SymPlGH.Record.Direct
