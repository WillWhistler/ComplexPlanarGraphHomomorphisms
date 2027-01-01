module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksCrossLeft
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleDetached

/-!
# Occurrences of the expansion of a detached tree carried down to its target (Lemma 14.40, (R3); Lemma 14.22)

Ports carrying the occurrences down concatenate (`PortMap.append`). In the shape of the expansion of a detached tree
(`detShapeE`: the inclusion, the map of the tree below the equality tensor of one leg, the colour crossing the string
`Y` of the tree from its right, and the equality tensor of two legs) every occurrence is chained to one standing at
its target `Y`, when the inclusion and the equality tensors carry no occurrence, every occurrence of the map of the
tree is chained to its target read by ports `Wt`, and these ports carry the occurrences down to `Y`
(`freshRepX_detShapeE`). A composite whose first arm carries no occurrence keeps the property of its second arm
(`FreshRepX.comp_dead`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **Ports carrying the occurrences down, concatenated.** -/
theorem PortMap.append {Q : ℕ} {A A' B B' : List (ℕ × Bool)} (hA : PortMap Cat ws Q A A') (hB : PortMap Cat ws Q B B')
    (hl : Cat.pLen ws A = Cat.pLen ws A') : PortMap Cat ws Q (A ++ B) (A' ++ B') := by
  intro L w R kd h hk
  rcases List.append_eq_append_iff.mp h with ⟨a', hL, hB'⟩ | ⟨c', hA', hR⟩
  · obtain ⟨L'', w', R', kd', h', hk', hpos⟩ := hB a' w R kd hB' hk
    refine ⟨A' ++ L'', w', R', kd', by rw [h']; simp, hk', fun p hp => ?_⟩
    rw [hL, pLen_append, pLen_append, Nat.add_assoc, hpos p hp, hl, Nat.add_assoc]
  · cases c' with
    | nil =>
      simp only [List.append_nil, List.nil_append] at hA' hR
      obtain ⟨L'', w', R', kd', h', hk', hpos⟩ := hB [] w R kd hR.symm hk
      refine ⟨A' ++ L'', w', R', kd', by rw [h']; simp, hk', fun p hp => ?_⟩
      have := hpos p hp
      simp only [PlusCatalogue.pLen, List.map_nil, List.sum_nil, Nat.zero_add] at this
      rw [pLen_append, Nat.add_assoc, ← hA', hl]
      simp only [PlusCatalogue.pLen] at this ⊢
      omega
    | cons x c'' =>
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, -⟩ := hR
      obtain ⟨L'', w', R', kd', h', hk', hpos⟩ := hA L _ c'' kd hA' hk
      exact ⟨L'', w', R' ++ B', kd', by rw [h']; simp, hk', hpos⟩

/-- **A composite whose first arm carries no occurrence keeps the property of its second arm.** -/
theorem FreshRepX.comp_dead {f g : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ}
    (hf : ∀ B, ¬ OccAtO Cat ws f 0 Q B) (hg : FreshRepX Cat ws g W Q) : FreshRepX Cat ws (.comp f g) W Q :=
  FreshRepX.compDown (Wf := []) (FreshRepX.dead hf) hg fun _ _ _ _ _ ht => (hf _ ht.2.2.1).elim

/-- The source of an expression whose ports carry no occurrence. -/
theorem srcTied_dead {g : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ}
    (h : ∀ w ∈ W, portOccs (Cat.plusProgram ws) Q w = []) : SrcTied Cat ws g W Q := by
  intro L w R kd hW hk
  rw [h w (by rw [hW]; simp)] at hk
  simp at hk

variable {Q : ℕ} (hQ : Q < Cat.n0 ws) (hQl : 0 < Cat.qLen ws Q)
include hQ hQl

/-- **Every occurrence of the shape of the expansion of a detached tree is chained to its target** (see the head of
the file). -/
theorem freshRepX_detShapeE {incl one tm two : CExpr P.R.signature} {s : Bool} {Wt Y : List (ℕ × Bool)}
    (hcol : ∀ c, Cat.colourLetter s c ∈ Cat.letters) (hY : ∀ q ∈ Y, q.1 < Cat.n1 ws)
    (hincl : ∀ B, ¬ OccAtO Cat ws incl 0 Q B) (hone : ∀ B, ¬ OccAtO Cat ws one 0 Q B)
    (htwo : ∀ B, ¬ OccAtO Cat ws two 0 Q B)
    (htwoS : (srcLs (Cat.plusProgram ws) two 0).length = 2) (htwoT : (tgtL (Cat.plusProgram ws) two 0).length = 0)
    (htm : FreshRepX Cat ws tm Wt Q) (html : (tgtL (Cat.plusProgram ws) tm 0).length = Cat.pLen ws Wt)
    (hM : PortMap Cat ws Q Wt Y) (hWY : Cat.pLen ws Wt = Cat.pLen ws Y) :
    FreshRepX Cat ws (detShapeE incl one tm two (Cat.crossLeft ws s false Y) (Cat.idPorts ws Y)
      (Cat.colourPort ws s true) (Cat.colourPort ws s false)) Y Q := by
  set cT := Cat.colourPort ws s true
  set cF := Cat.colourPort ws s false
  have hcT : Cat.plen ws cT = 1 := colourPort_length (hcol true)
  have hcF : Cat.plen ws cF = 1 := colourPort_length (hcol false)
  have hlT : (tgtL (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) cT) 0).length = Cat.pLen ws [cT] :=
    length_tgtL_identity'' cT
  have hlTs : (srcLs (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) cT) 0).length = Cat.pLen ws [cT] := by
    rw [srcLs_identity', length_lts]; simp [PlusCatalogue.pLen]
  -- the second layer
  have hA : FreshRepX Cat ws (.comp one tm) Wt Q := FreshRepX.comp_dead hone htm
  have hAl : (tgtL (Cat.plusProgram ws) (.comp one tm) 0).length = Cat.pLen ws Wt := by
    rw [tgtL_comp, length_tgtL_zero_offset]; exact html
  have h2 : FreshRepX Cat ws (.tensor (.identity cT) (.tensor (.comp one tm) (.identity cF)))
      ([cT] ++ (Wt ++ [cF])) Q :=
    FreshRepX.tensor hlT (FreshRepX.idPorts hQl [cT]) (FreshRepX.tensor hAl hA (FreshRepX.idPorts hQl [cF]))
  -- the third and fourth layers
  obtain ⟨hcl, hcls⟩ := lengths_crossLeft (ws := ws) s false (hcol false) hY
  have h3 : FreshRepX Cat ws (.tensor (.identity cT) (Cat.crossLeft ws s false Y)) ([cT] ++ (cF :: Y)) Q :=
    FreshRepX.tensor hlT (FreshRepX.idPorts hQl [cT]) (freshRepX_crossLeft hQ hQl s false (hcol false) hY)
  have h4 : FreshRepX Cat ws (.tensor two (Cat.idPorts ws Y)) ([] ++ Y) Q :=
    FreshRepX.tensor (by rw [htwoT]; rfl) (FreshRepX.dead htwo) (FreshRepX.idPorts hQl Y)
  have hS4 : SrcTied Cat ws (.tensor two (Cat.idPorts ws Y)) ([cT, cF] ++ Y) Q :=
    SrcTied.tensor (by rw [htwoS]; simp [PlusCatalogue.pLen, hcT, hcF])
      (srcTied_dead (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> exact portOccs_leaf_plus (hcol _) hQ false))
      (srcTied_idPorts Y)
  have h34 : FreshRepX Cat ws (.comp (.tensor (.identity cT) (Cat.crossLeft ws s false Y))
      (.tensor two (Cat.idPorts ws Y))) Y Q := by
    have := FreshRepX.compDown h3 h4 (hdown_of_srcTied hS4 (by
      have e : [cT] ++ (cF :: Y) = [cT, cF] ++ Y := rfl
      rw [e]; exact PortMap.refl Q _))
    simpa using this
  have hS3 : SrcTied Cat ws (.comp (.tensor (.identity cT) (Cat.crossLeft ws s false Y))
      (.tensor two (Cat.idPorts ws Y))) ([cT] ++ (Y ++ [cF])) Q :=
    SrcTied.comp_left (SrcTied.tensor hlTs (srcTied_idPorts [cT]) (srcTied_crossLeft hQ s false hY))
  have hM' : PortMap Cat ws Q ([cT] ++ (Wt ++ [cF])) ([cT] ++ (Y ++ [cF])) :=
    PortMap.append (PortMap.refl Q _) (PortMap.append hM (PortMap.refl Q _) hWY) rfl
  exact FreshRepX.comp_dead hincl (FreshRepX.compDown h2 h34 (hdown_of_srcTied hS3 hM'))

end SymPlGH.Paper.Section14Record
