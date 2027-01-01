module

public import SymPlGH.Even.Direct.Degree.DegreeTwoFacesB
public import SymPlGH.Even.Direct.Degree.DegreeTwoShapeC

/-!
# The face assignment after the degree-two move of case C

See Section 14. In case C the neighbour `x'` of `z` has degree two,
so the white mate `pair dz` of `z` is the white dart `rot dx'` of `x'`: the white face through `rot dx` carries
the `Y` ribbons of both contracted stems, the mate `pair dx'` and the fringe leaves of `dx`, `dz` and `dx'`. Read
at the first surviving dart of each face (`LiveMap.cutRep`), the face assignment before the cut gives the one
after it (`tag0C_faces`); the exchange of names touches only leg and host ribbons, which carry no old letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The exchange of names of case C fixes every ribbon other than the leg and host ribbons of `dx` and `dx'`. -/
theorem swapC_off (M : LiveMap) (d e : ℕ) (h₁ : e ≠ legName (M.name (M.pair (M.rot (M.degreeTwoBlack d)))))
    (h₂ : e ≠ legName (M.name (M.face (M.degreeTwoBlack d))))
    (h₃ : e ≠ hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d)))))
    (h₄ : e ≠ hostName (M.name (M.face (M.degreeTwoBlack d)))) : swapC M d e = e := by
  unfold swapC
  rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne h₁ h₂,Equiv.swap_apply_of_ne_of_ne h₃ h₄]

/-- **The face assignment after the move of case C** (for Lemma 14.13). -/
theorem tag0C_faces (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length = 1)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord s.1 p.1, a.1 ∈ T.oldLetters)
    (facesOld : ∃ ribbonFace : ℕ → ℕ,
      (M.count ≠ 0 → ∀ e ∈ s.1.ribbonNames, (∃ a ∈ macroWord s.1 e, a.1 ∈ T.oldLetters) →
        ribbonFace e ∈ M.darts ∧ M.black (ribbonFace e) = false) ∧
      (∀ v ∈ old, ∀ p ∈ v.2, ∀ p' ∈ v.2, M.SameFace (ribbonFace p.1) (ribbonFace p'.1)) ∧
      (∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, M.SameFace (M.pair i) (ribbonFace f.input) ∧
        ∀ link ∈ f.links, M.SameFace (M.pair i) (ribbonFace link.1) ∧ M.SameFace (M.pair i) (ribbonFace link.2.1)) ∧
      (∀ i ∈ M.blackDarts, ∀ link ∈ stem i, ∃ w ∈ M.darts, M.rot w = i ∧
        M.SameFace (M.pair i) (ribbonFace (if link.2.2.2 then link.2.1 else link.1)) ∧
          M.SameFace w (ribbonFace (if link.2.2.2 then link.1 else link.2.1)))) :
    ∃ ribbonFace : ℕ → ℕ,
      (M'.count ≠ 0 → ∀ e ∈ (T.tag0StateC M hostIn root stem d s).1.ribbonNames,
        (∃ a ∈ macroWord (T.tag0StateC M hostIn root stem d s).1 e, a.1 ∈ T.oldLetters) →
        ribbonFace e ∈ M'.darts ∧ M'.black (ribbonFace e) = false) ∧
      (∀ v ∈ old.map (renameNode (renameC M hostIn stem d)), ∀ p ∈ v.2, ∀ p' ∈ v.2,
        M'.SameFace (ribbonFace p.1) (ribbonFace p'.1)) ∧
      (∀ i ∈ M'.blackDarts, ∀ f ∈ fringeC M hostIn stem fringe d i,
        M'.SameFace (M'.pair i) (ribbonFace f.input) ∧
        ∀ link ∈ f.links, M'.SameFace (M'.pair i) (ribbonFace link.1) ∧ M'.SameFace (M'.pair i) (ribbonFace link.2.1)) ∧
      (∀ i ∈ M'.blackDarts, ∀ link ∈ stemC M hostIn stem d i,
        ∃ w ∈ M'.darts, M'.rot w = i ∧
        M'.SameFace (M'.pair i) (ribbonFace (if link.2.2.2 then link.2.1 else link.1)) ∧
          M'.SameFace w (ribbonFace (if link.2.2.2 then link.1 else link.2.1))) := by
  obtain ⟨rf,f₁,f₂,f₃₀,f₄₀⟩ := facesOld
  have col := W.coloured
  have f₄ : ∀ i ∈ M.blackDarts, ∀ link ∈ stem i, ∃ w ∈ M.darts, M.rot w = i ∧
      M.SameFace (rf (if link.2.2.2 then link.2.1 else link.1)) (M.pair i) ∧
      M.SameFace (rf (if link.2.2.2 then link.1 else link.2.1)) w := by
    intro i hi link hl
    obtain ⟨w,wD,rw',a,b⟩ := f₄₀ i hi link hl
    exact ⟨w,wD,rw',a.symm col (col.pairLt i ((M.mem_blackDarts i).mp hi).1),b.symm col (List.mem_range.mp wD)⟩
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,dx'B,vzx,-,vxx',-,vx',-,rr,pzW,-⟩ := D
  obtain ⟨-,shX',-⟩ := z.shores W.coloured W.shored
  have sub := tag0WriteC_sub T M hostIn root stem d s.1 W.wf (by rw [W.legWord T dxB,W.legWord T dx'B,shX'])
    (by rw [W.hostWord _ dxB,W.hostWord _ dx'B]) (by rw [← W.ends _ dx'B]; exact linkEnd_mem _ _)
    (W.names_of_black T dx'B).1 (W.names_of_black T dx'B).2
  have kept := keptC_of_written T M s.1 hostIn legs physical old root stem fringe W d z one
  have er := mem_vertexErased_degreeTwo z
  set S := dartCrosswalk M.count (M.vertexErased d)
  set dz := M.degreeTwoBlack d
  set dx := M.pair (M.rot dz)
  set dx' := M.face dz
  set ρ := renameC M hostIn stem d with hρ
  have dzlt : dz < M.count := ((M.mem_blackDarts dz).mp dzB).1
  have dzb : M.black dz = true := ((M.mem_blackDarts dz).mp dzB).2
  have dxlt : dx < M.count := ((M.mem_blackDarts dx).mp dxB).1
  have dxb : M.black dx = true := ((M.mem_blackDarts dx).mp dxB).2
  have dx'lt : dx' < M.count := ((M.mem_blackDarts dx').mp dx'B).1
  have dx'b : M.black dx' = true := ((M.mem_blackDarts dx').mp dx'B).2
  have rzlt := col.rotLt dz dzlt
  have pzlt := col.pairLt dz dzlt
  have rdxlt := col.rotLt dx dxlt
  have rdx'lt := col.rotLt dx' dx'lt
  -- `x'` has the darts `dx'` and `rot dx'` only, and `pair dz = rot dx'`
  have rrx' : M.rot (M.rot dx') = dx' := by
    have rrlt := col.rotLt _ rdx'lt
    refine tagB_onlyX col legs root W.copyLegs dx'B one _ ((M.mem_blackDarts _).mpr ⟨rrlt,?_⟩) ?_
    · rw [col.black_rot _ rdx'lt,col.black_rot _ dx'lt,dx'b]; rfl
    · rw [col.vertex_rot _ rdx'lt,col.vertex_rot _ dx'lt]
  have pzx' : M.pair dz = M.rot dx' := by
    obtain ⟨n,hn⟩ := col.reach_of_vertex dx' (M.pair dz) dx'lt pzlt vx'
    rcases LiveMap.Coloured.orbit_two dx' rrx' n with e | e
    · rw [e] at hn
      rw [← hn,dx'b] at pzW
      exact absurd pzW (by simp)
    · rw [e] at hn
      exact hn.symm
  have rdxb : M.black (M.rot dx) = false := by rw [col.black_rot _ dxlt,dxb]; rfl
  have rdxE : M.rot dx ∉ M.vertexErased d := by
    rw [er]
    rintro (e | e | e | e)
    · rw [e] at rdxb; exact absurd (rdxb.symm.trans dzb) (by simp)
    · -- `rot dx = rot dz` puts `dx` at `z`
      have := col.rotInj _ dxlt _ dzlt e
      exact vzx (by rw [this])
    · -- `rot dx = pair dz = rot dx'` puts `dx` at `x'`
      have := col.rotInj _ dxlt _ dx'lt (e.trans pzx')
      exact vxx' (by rw [this])
    · exact col.rot_ne _ dxlt e
  have pdx : M.pair dx = M.rot dz := col.pairPair _ rzlt
  -- the white face through `pair dz`, `rot dz`, `rot dx` and `pair dx'`
  have s₁ : M.SameFace (M.pair dz) (M.rot dx) := ⟨2,by
    show M.face (M.face (M.pair dz)) = _
    simp only [LiveMap.face]
    rw [col.pairPair _ dzlt]⟩
  have s₂ : M.SameFace (M.rot dz) (M.rot dx) := ⟨1,rfl⟩
  have s₃ : M.SameFace (M.pair dx') (M.rot dx) := by
    refine LiveMap.SameFace.trans ⟨1,?_⟩ s₁
    show M.rot (M.pair (M.pair dx')) = M.pair dz
    rw [col.pairPair _ dx'lt,pzx']
  -- the `Y` ribbons of the two contracted stems lie on the white face of `rot dx`
  have stemZ : ∀ l ∈ stem dz, M.SameFace (rf l.1) (M.rot dx) ∧ M.SameFace (rf l.2.1) (M.rot dx) := by
    intro l hl
    obtain ⟨w,wD,rw',c₁,c₂⟩ := f₄ dz dzB l hl
    have cs := LiveMap.sameFace_stem_or c₁ c₂
    have wlt : w < M.count := List.mem_range.mp wD
    have hw : w = M.rot dz := col.rotInj _ wlt _ rzlt (rw'.trans rr.symm)
    subst hw
    rcases cs with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨a.trans s₁,b.trans s₂⟩
    · exact ⟨a.trans s₂,b.trans s₁⟩
  have stemX' : ∀ l ∈ stem dx', M.SameFace (rf l.1) (M.rot dx) ∧ M.SameFace (rf l.2.1) (M.rot dx) := by
    intro l hl
    obtain ⟨w,wD,rw',c₁,c₂⟩ := f₄ dx' dx'B l hl
    have cs := LiveMap.sameFace_stem_or c₁ c₂
    have wlt : w < M.count := List.mem_range.mp wD
    have hw : w = M.rot dx' := col.rotInj _ wlt _ rdx'lt (rw'.trans rrx'.symm)
    subst hw
    rw [← pzx'] at cs
    rcases cs with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨a.trans s₃,b.trans s₁⟩
    · exact ⟨a.trans s₁,b.trans s₃⟩
  -- the words along a stem, and the ribbons without old letters
  have pairsSame : ∀ j ∈ M.blackDarts, ∀ l ∈ stem j, macroWord s.1 l.1 = macroWord s.1 l.2.1 := fun j hj l hl =>
    ((W.chains j hj).2 l hl).1.symm
  have noHost : ∀ e, (∀ a ∈ macroWord s.1 e, a.1 ∈ T.oldLetters) → ∀ j ∈ M.blackDarts, e ≠ hostName (M.name j) := by
    intro e he j hj eq
    have := he (T.L.host,false) (by rw [eq,W.hostWord j hj]; exact List.mem_singleton_self _)
    exact T.physicalLetters.2.2 this
  have noLeg : ∀ e, (∀ a ∈ macroWord s.1 e, a.1 ∈ T.oldLetters) → ∀ j ∈ M.blackDarts, e ≠ legName (M.name j) := by
    intro e he j hj eq
    have := he (T.L.strand (M.shore j),false) (by rw [eq,W.legWord T hj]; exact List.mem_singleton_self _)
    unfold PhysicalLabels.strand at this
    split_ifs at this
    · exact T.physicalLetters.2.1 this
    · exact T.physicalLetters.1 this
  have swapOld : ∀ e, (∀ a ∈ macroWord s.1 e, a.1 ∈ T.oldLetters) → swapC M d e = e := fun e he =>
    swapC_off M d e (noLeg e he dx dxB) (noLeg e he dx' dx'B) (noHost e he dx dxB) (noHost e he dx' dx'B)
  -- a renamed ribbon of old letters lies, with its new name, on the white face of `rot dx`
  have renamed : ∀ e, (∀ a ∈ macroWord s.1 e, a.1 ∈ T.oldLetters) →
      ρ e = e ∨ (M.SameFace (rf e) (M.rot dx) ∧ M.SameFace (rf (ρ e)) (M.rot dx)) := by
    intro e he
    -- the two contractions
    have merged : ∃ r, mergeRename (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz))
        (mergeRename (stemPairs (hostIn dx') (hostName (M.name dx')) (stem dx')) e) = r ∧
        (∀ a ∈ macroWord s.1 r, a.1 ∈ T.oldLetters) ∧
        (r = e ∨ (M.SameFace (rf e) (M.rot dx) ∧ M.SameFace (rf r) (M.rot dx))) := by
      rcases mergeRename_mem (stemPairs (hostIn dx') (hostName (M.name dx')) (stem dx')) e with h₁ | ⟨p,hp,hp2,h₁⟩
      · rw [h₁]
        rcases mergeRename_mem (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)) e with h₂ | ⟨q,hq,hq2,h₂⟩
        · exact ⟨e,h₂,he,Or.inl rfl⟩
        · simp only [stemPairs,List.mem_cons,List.mem_map] at hq
          rcases hq with rfl | ⟨l,hl,rfl⟩
          · exact absurd hq2.symm (noHost e he dz dzB)
          · subst hq2
            dsimp only at h₂ he ⊢
            refine ⟨l.1,h₂,by rw [pairsSame dz dzB l hl]; exact he,Or.inr ⟨(stemZ l hl).2,(stemZ l hl).1⟩⟩
      · rw [h₁]
        simp only [stemPairs,List.mem_cons,List.mem_map] at hp
        rcases hp with rfl | ⟨l,hl,rfl⟩
        · exact absurd hp2.symm (noHost e he dx' dx'B)
        · subst hp2
          dsimp only at he ⊢
          have he' : ∀ a ∈ macroWord s.1 l.1, a.1 ∈ T.oldLetters := by rw [pairsSame dx' dx'B l hl]; exact he
          rcases mergeRename_mem (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)) l.1 with h₂ | ⟨q,hq,hq2,h₂⟩
          · exact ⟨l.1,h₂,he',Or.inr ⟨(stemX' l hl).2,(stemX' l hl).1⟩⟩
          · simp only [stemPairs,List.mem_cons,List.mem_map] at hq
            rcases hq with rfl | ⟨l',hl',rfl⟩
            · exact absurd hq2.symm (noHost _ he' dz dzB)
            · dsimp only at hq2 h₂ ⊢
              refine ⟨l'.1,h₂,?_,Or.inr ⟨(stemX' l hl).2,(stemZ l' hl').1⟩⟩
              rw [pairsSame dz dzB l' hl',hq2]
              exact he'
    obtain ⟨r,hr,rOld,cases⟩ := merged
    have hρe : ρ e = r := by
      show swapC M d (mergeRename _ (mergeRename _ e)) = r
      rw [hr]
      exact swapOld r rOld
    rw [hρe]
    rcases cases with rfl | c
    · exact Or.inl rfl
    · exact Or.inr c
  -- the new face assignment
  refine ⟨fun e => S.idxOf (M.cutRep d (rf e)),?_,?_,?_,?_⟩
  · -- old letters lie on white faces
    intro _ e he ⟨a,ha,hold⟩
    have port : e ∈ (T.tag0WriteC M hostIn root stem d s.1).2.1.map Prod.fst := by
      have he' : e ∈ (T.tag0WriteC M hostIn root stem d s.1).ribbonNames := he
      simpa [Macro.ribbonNames] using he'
    obtain ⟨eo,ew⟩ := sub e port
    have ha' : a ∈ macroWord s.1 e := by rw [← ew]; exact ha
    obtain ⟨rD,rW⟩ := f₁ (by omega) e (by simpa [Macro.ribbonNames] using eo) ⟨a,ha',hold⟩
    exact cutRep_white col z step (List.mem_range.mp rD) rW
  · -- the ports of an old node lie on one face
    intro v' hv' p' hp' q' hq'
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hv'
    simp only [renameNode,List.mem_map] at hp' hq'
    obtain ⟨p,hp,rfl⟩ := hp'
    obtain ⟨q,hq,rfl⟩ := hq'
    have toOld : ∀ r ∈ v.2, M'.SameFace (S.idxOf (M.cutRep d (rf (ρ r.1)))) (S.idxOf (M.cutRep d (rf r.1))) ∧
        M'.SameFace (S.idxOf (M.cutRep d (rf r.1))) (S.idxOf (M.cutRep d (rf (ρ r.1)))) := by
      intro r hr
      rcases renamed r.1 (oldPorts v hv r hr) with e | ⟨a,b⟩
      · rw [e]; exact ⟨M'.sameFace_refl _,M'.sameFace_refl _⟩
      · have A := cutRep_anchor col z step a rdxlt rdxE
        have B := cutRep_anchor col z step b rdxlt rdxE
        exact ⟨B.1.trans A.2,A.1.trans B.2⟩
    exact ((toOld p hp).1.trans (cutRep_sameFace col z step (f₂ v hv p hp q hq)).1).trans (toOld q hq).2
  · -- the fringe leaves after the corner of a black dart
    intro i hi f hf
    obtain ⟨oB,-,-,anchorP,-⟩ := degreeTwo_cutAnchors col z step hi
    have hf' := hf
    unfold fringeC at hf'
    set o := S.getD i 0
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf'
    have leafFaces : ∃ j ∈ M.blackDarts, g ∈ fringe j ∧ M.SameFace (M.pair o) (rf g.input) ∧
        ∀ link ∈ g.links, M.SameFace (M.pair o) (rf link.1) ∧ M.SameFace (M.pair o) (rf link.2.1) := by
      split_ifs at hg with fo
      · have po : M.pair o = M.pair dx' := congrArg M.pair fo
        rw [po]
        rcases List.mem_append.mp hg with hg | hg
        · rcases List.mem_append.mp hg with hg | hg
          · obtain ⟨a,b⟩ := f₃₀ dx dxB g hg
            rw [pdx] at a b
            have t := s₃.trans (s₂.symm col rzlt)
            exact ⟨dx,dxB,hg,t.trans a,fun link hl => ⟨t.trans (b link hl).1,t.trans (b link hl).2⟩⟩
          · obtain ⟨a,b⟩ := f₃₀ dz dzB g hg
            have t := s₃.trans (s₁.symm col pzlt)
            exact ⟨dz,dzB,hg,t.trans a,fun link hl => ⟨t.trans (b link hl).1,t.trans (b link hl).2⟩⟩
        · exact ⟨dx',dx'B,hg,f₃₀ dx' dx'B g hg⟩
      · exact ⟨o,oB,hg,f₃₀ o oB g hg⟩
    obtain ⟨j,hj,hgj,a,b⟩ := leafFaces
    have kl : FringeLeaf.renameAll ρ g = { g with hostIn := ρ g.hostIn } :=
      FringeLeaf.renameAll_eq_hostIn _ g fun e he => (kept.1 j hj g hgj e he).2
    rw [kl]
    exact ⟨anchorP _ a,fun link hl => ⟨anchorP _ (b link hl).1,anchorP _ (b link hl).2⟩⟩
  · -- the stems: the dart before `o` is the dart `w` of the stem, the dart before `dx` when `o = dx'`
    intro i hi link hl
    obtain ⟨oB,oz,ox,anchorP,w,wD,rw',anchorW⟩ := degreeTwo_cutAnchors col z step hi
    have hl' := hl
    unfold stemC srcC physC at hl'
    set o := S.getD i 0 with ho
    obtain ⟨l,hl0,rfl⟩ := List.mem_map.mp hl'
    by_cases fo : o = dx'
    · -- `dx'` carries the stem of `dx`, whose `Y` ribbons keep their names
      have fo' : o = M.face (M.degreeTwoBlack d) := fo
      simp only [fo',↓reduceIte] at hl0
      have ys : ∀ y ∈ chainYs (stem dx), ρ y = y := by
        intro y hy
        have k := (kept.2.1 dx dxB (fun e => vzx (by rw [e])) (fun e => vxx' (by rw [e])) y
          (List.mem_append_right _ hy)).1
        rw [hρ,k.rename]
        refine swapOld y fun a ha => ?_
        obtain ⟨l',hl',hy'⟩ := List.mem_flatMap.mp hy
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy'
        have old' := ((W.chains dx dxB).2 l' hl').2.1
        rcases hy' with rfl | rfl
        · exact old' a ha
        · rw [((W.chains dx dxB).2 l' hl').1] at ha; exact old' a ha
      have y1 : ρ l.1 = l.1 := ys _ (List.mem_flatMap.mpr ⟨l,hl0,by simp⟩)
      have y2 : ρ l.2.1 = l.2.1 := ys _ (List.mem_flatMap.mpr ⟨l,hl0,by simp⟩)
      dsimp only
      rw [← hρ,y1,y2]
      obtain ⟨w₀,w₀D,rw₀,a,b⟩ := f₄₀ dx dxB l hl0
      rw [pdx] at a
      refine ⟨w,wD,rw',anchorP _ (by rw [fo]; exact (s₃.trans (s₂.symm col rzlt)).trans a),anchorW _ ?_⟩
      rw [ite_eq_left fo,col.rotBefore_eq dx w₀ (List.mem_range.mp w₀D) rw₀]
      exact b
    · have fo' : ¬ (o = M.face (M.degreeTwoBlack d)) := fo
      simp only [fo',↓reduceIte] at hl0
      have ys : ∀ y ∈ chainYs (stem o), ρ y = y := fun y hy =>
        (kept.2.1 o oB oz fo y (List.mem_append_right _ hy)).2 ox
      have y1 : ρ l.1 = l.1 := ys _ (List.mem_flatMap.mpr ⟨l,hl0,by simp⟩)
      have y2 : ρ l.2.1 = l.2.1 := ys _ (List.mem_flatMap.mpr ⟨l,hl0,by simp⟩)
      dsimp only
      rw [← hρ,y1,y2]
      obtain ⟨w₀,w₀D,rw₀,a,b⟩ := f₄₀ o oB l hl0
      refine ⟨w,wD,rw',anchorP _ a,anchorW _ ?_⟩
      rw [ite_eq_right fo,col.rotBefore_eq o w₀ (List.mem_range.mp w₀D) rw₀]
      exact b

/-- **The state after the move of case C writes the live map after the cut** (for Lemma 14.13),
with its face assignment read at the first surviving dart of each face, when no physical node is a host passage. -/
theorem Shape.tag0StateC_next (entrance : MacroState) (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (shape : Shape T entrance M s hostIn legs [] physical old)
    (col : M.Coloured) (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    (noPass : ∀ v ∈ physical, v.1 ≠ .inl T.hostPass)
    (d : ℕ) (z : M.DegreeTwoAt d) (one : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length = 1)
    (col' : M'.Coloured) (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∃ (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf),
      WrittenData T M s.1 hostIn legs physical old root stem fringe ∧
      Shape T entrance M' (T.tag0StateC M hostIn root stem d s) (hostInC M hostIn stem d) (legsC M hostIn legs stem d)
        [] (physicalC T M M' hostIn root stem fringe d) (old.map (renameNode (renameC M hostIn stem d))) := by
  obtain ⟨root,stem,fringe,W,faces⟩ := shape.writtenFaces T col sh noPass
  exact ⟨root,stem,fringe,W,tag0StateC_shape T entrance M M' s hostIn legs physical old root stem fringe shape W d z
    one col' sh' step
    (tag0C_faces T M M' s hostIn legs physical old root stem fringe W d z one step shape.oldPorts faces)⟩

end SymPlGH.Record.Direct
