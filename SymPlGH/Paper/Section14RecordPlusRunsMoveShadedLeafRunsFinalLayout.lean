module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalFaces

/-!
# The trees of the final digon (proof of Lemma 14.23)

In the final digon of the shaded doubled leaf the record has four darts, the rotation is an involution without fixed
point, and so the state has two vertices, each of two darts: the record has two vertex trees. Its stretches lie on the
two darts `sbE₁ d`, `sbE₂ d` of the shaded bigon, the only shaded darts (`sl_final_layout`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **A cycle list of an involution without fixed point has two entries.** -/
theorem cycleList_length_two {D : Type} [DecidableEq D] {p : Equiv.Perm D} (hinv : ∀ z, p (p z) = z)
    (hfix : ∀ z, p z ≠ z) {l : List D} (hl : IsCycleList p l) : l.length = 2 := by
  have hpos := hl.length_pos
  rcases Nat.lt_or_ge l.length 3 with h | h
  · rcases (show l.length = 1 ∨ l.length = 2 by omega) with h1 | h2
    · exfalso
      have := hl.2.2 0 (by omega)
      simp only [h1, Nat.zero_add, Nat.mod_self] at this
      exact hfix _ this
    · exact h2
  · exfalso
    have e0 := hl.2.2 0 (by omega)
    have e1 := hl.2.2 1 (by omega)
    simp only [Nat.zero_add, Nat.mod_eq_of_lt (show 1 < l.length by omega),
      Nat.mod_eq_of_lt (show 1 + 1 < l.length by omega)] at e0 e1
    have : l[2] = l[0] := by rw [← e1, ← e0, hinv]
    have hnd := hl.nodup
    exact absurd ((List.Nodup.getElem_inj_iff hnd).mp this) (by omega)

section Layout

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The trees of the final digon**: two vertex trees, and stretches only on the two darts of the shaded bigon. -/
theorem sl_final_layout {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) {d : ℕ}
    (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = true) (h4 : r.graph.count = 4) :
    r.vertexTrees.length = 2 ∧ ∀ s ∈ r.stretches, s.1 = r.graph.sbE₁ d ∨ s.1 = r.graph.sbE₂ d := by
  obtain ⟨y, -, hcol, hyd⟩ := leafAt_of_applies hd ha
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, hSh, hC, -, ⟨vs, hvs, hF⟩, -⟩, -⟩ := hd'
  have eL : ∀ z, (e (st.S.left z)).val = r.graph.L (e z) := hL
  have eR : ∀ z, (e (st.S.right z)).val = r.graph.R (e z) := hR
  have hinj : ∀ a b : Dt, (e a).val = (e b).val → a = b := fun a b h => e.injective (Fin.ext h)
  have hpair : ∀ z, st.S.right (st.S.right z) = z := st.C.pairInvolutive
  obtain ⟨-, hLL, hLne, hLR, -, -⟩ := ha
  have hLLy : st.S.left (st.S.left y) = y := hinj _ _ (by rw [eL, eL, hyd, hLL])
  have hLney : st.S.left y ≠ y := fun h => hLne (by rw [← hyd, ← eL, h])
  have hfin' : st.S.left (st.S.left (st.S.right y)) = st.S.right y := by
    unfold DartCode.slFinal at hfin
    have := of_decide_eq_true hfin
    exact hinj _ _ (by rw [eL, eL, eR, hyd, this])
  have hLRy : st.S.right (st.S.left y) = st.S.left (st.S.right y) :=
    hinj _ _ (by rw [eR, eL, eL, eR, hyd, hLR])
  have hLyRy : st.S.left y ≠ st.S.right y := by
    intro h
    have h1 := st.C.shoreAtVertex y
    rw [h, st.C.shoreAcrossEdge] at h1
    cases hs : st.C.shore y <;> simp [hs] at h1
  have hFy : st.S.left (st.S.right y) ≠ y := by
    intro h
    apply hLyRy
    have h2 : st.S.left (st.S.left (st.S.right y)) = st.S.left y := by rw [h]
    rw [hfin'] at h2
    exact h2.symm
  have cRy : st.C.faceColour (st.S.right y) = false := by rw [st.C.colourAcrossEdge, hcol]; rfl
  have cLRy : st.C.faceColour (st.S.left (st.S.right y)) = true := by
    rw [show st.S.left (st.S.right y) = (st.S.left * st.S.right) y from rfl, st.C.colourAtFace]; exact hcol
  have cLy : st.C.faceColour (st.S.left y) = false := by
    rw [show st.S.left y = (st.S.left * st.S.right) (st.S.right y) by
      show st.S.left y = st.S.left (st.S.right (st.S.right y)); rw [hpair], st.C.colourAtFace]
    exact cRy
  have hcard : Fintype.card Dt = 4 := by rw [Fintype.card_congr e, Fintype.card_fin, h4]
  have hall : ∀ z : Dt, z = y ∨ z = st.S.left y ∨ z = st.S.right y ∨ z = st.S.left (st.S.right y) := by
    have hne : ∀ {a b : Dt}, st.C.faceColour a ≠ st.C.faceColour b → a ≠ b := fun h e => h (by rw [e])
    have h1 : y ≠ st.S.left y := fun h => hLney h.symm
    have h2 : y ≠ st.S.right y := hne (by rw [hcol, cRy]; decide)
    have h3 : y ≠ st.S.left (st.S.right y) := fun h => hFy h.symm
    have h5 : st.S.left y ≠ st.S.left (st.S.right y) := hne (by rw [cLy, cLRy]; decide)
    have h6 : st.S.right y ≠ st.S.left (st.S.right y) := hne (by rw [cRy, cLRy]; decide)
    have hc : ({y, st.S.left y, st.S.right y, st.S.left (st.S.right y)} : Finset Dt).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]), Finset.card_insert_of_notMem (by simp [hLyRy, h5]),
        Finset.card_insert_of_notMem (by simp [h6]), Finset.card_singleton]
    have hu' := Finset.eq_univ_of_card _ (hc.trans hcard.symm)
    intro z
    have hz : z ∈ ({y, st.S.left y, st.S.right y, st.S.left (st.S.right y)} : Finset Dt) := by
      rw [hu']; exact Finset.mem_univ z
    simpa using hz
  -- the rotation is an involution without fixed point
  have hLL' : ∀ z, st.S.left (st.S.left z) = z := by
    intro z
    rcases hall z with rfl | rfl | rfl | rfl
    · exact hLLy
    · rw [hLLy]
    · exact hfin'
    · rw [hfin']
  have hLfix : ∀ z, st.S.left z ≠ z := by
    intro z hz
    rcases hall z with rfl | rfl | rfl | rfl
    · exact hLney hz
    · rw [hLLy] at hz; exact hLney hz.symm
    · have : st.S.left (st.S.right y) = st.S.right y := hz
      exact (show st.C.faceColour (st.S.left (st.S.right y)) ≠ st.C.faceColour (st.S.right y) by
        rw [cLRy, cRy]; decide) (by rw [this])
    · rw [hfin'] at hz
      exact (show st.C.faceColour (st.S.right y) ≠ st.C.faceColour (st.S.left (st.S.right y)) by
        rw [cLRy, cRy]; decide) (congrArg st.C.faceColour hz)
  have hpinv : ∀ z, st.S.left⁻¹ z = st.S.left z := fun z =>
    Equiv.Perm.inv_eq_iff_eq.mpr (hLL' z).symm
  have hrec := hu.records
  -- the vertices
  have hlen2 : ∀ v ∈ st.verts.map (fun v => (v.root, v.ds)), (v.1 :: v.2).length = 2 := fun v hv =>
    cycleList_length_two (p := st.S.left⁻¹) (fun z => by rw [hpinv, hpinv, hLL']) (fun z => by rw [hpinv]; exact hLfix z)
      (hrec.vertCycle v hv)
  have hsum : ((st.verts.map fun v => (v.root, v.ds)).flatMap fun v => v.1 :: v.2).length = 4 := by
    rw [← hcard]
    have hnd := hrec.vertNodup
    have hcov := hrec.vertCover
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    exact Finset.eq_univ_of_forall fun z => List.mem_toFinset.mpr (hcov z)
  have hvl : (st.verts.map fun v => (v.root, v.ds)).length = 2 := by
    rw [List.length_flatMap] at hsum
    have : ((st.verts.map fun v => (v.root, v.ds)).map fun v => (v.1 :: v.2).length) =
        (st.verts.map fun v => (v.root, v.ds)).map fun _ => 2 :=
      List.map_congr_left fun v hv => hlen2 v hv
    rw [this, List.map_const', List.sum_replicate, smul_eq_mul] at hsum
    omega
  refine ⟨?_, fun s hs => ?_⟩
  · rw [← hF.length_eq, hvs.length_eq]; simpa using hvl
  · have hsh := hI.stretchesShaded s hs
    have hlt := hI.stretchesKeyed.2 s hs
    set z := e.symm ⟨s.1, hlt⟩ with hz
    have hez : (e z).val = s.1 := by rw [hz]; simp
    have hcz : st.C.faceColour z = true := (hC z).trans (by rw [hez]; exact hsh)
    have hFd : r.graph.F d = (e (st.S.left (st.S.right y))).val := by
      show r.graph.L (r.graph.R d) = _; rw [eL, eR, hyd]
    have hFF : r.graph.F (r.graph.F d) = d := by
      rw [hFd]
      show r.graph.L (r.graph.R _) = d
      rw [← eR, ← eL, ← hLRy, hpair, hLLy, hyd]
    have hz' : z = y ∨ z = st.S.left (st.S.right y) := by
      rcases hall z with h | h | h | h
      · exact .inl h
      · rw [h, cLy] at hcz; cases hcz
      · rw [h, cRy] at hcz; cases hcz
      · exact .inr h
    have hs1 : s.1 = d ∨ s.1 = r.graph.F d := by
      rcases hz' with h | h
      · left; rw [← hez, h, hyd]
      · right; rw [← hez, h, hFd]
    unfold DartCode.sbE₂ DartCode.sbE₁
    split_ifs
    · rcases hs1 with h | h
      · right; rw [h, hFF]
      · left; exact h
    · rcases hs1 with h | h
      · left; exact h
      · right; exact h

end Layout

end SymPlGH.Paper.Section14Record
