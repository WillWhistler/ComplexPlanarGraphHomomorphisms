module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafFormStart
public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipelineFinal

/-!
# The faces of the final digon (proof of Lemma 14.23)

In the final digon of the shaded doubled leaf the record has four darts: the tip `d` of the leaf, the other dart
`F d` of the shaded bigon, and the two darts `L d`, `R d` of the face `W`. Both white darts lie on the outer face, so
the state has no inner white face (`sl_final_whites_nil`), and the record has one face, the face `W`
(`sl_final_faces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Faces

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The final digon has no inner white face**: with four darts, the two white darts `L d` and `R d` are exchanged
by the face walk and lie on the outer face. -/
theorem sl_final_whites_nil {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {d : ℕ}
    (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = true) (h4 : r.graph.count = 4) :
    st.whites = [] := by
  obtain ⟨y, -, hcol, hyd⟩ := leafAt_of_applies hd ha
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd'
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
  -- the four darts are all the darts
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
  -- the face walk exchanges the two white darts
  have fRy : SymPlGH.Decision.Even.Open.facePerm st.S (st.S.right y) = st.S.left y := by
    show st.S.left (st.S.right (st.S.right y)) = _; rw [hpair]
  have hwhite : ∀ z, st.C.faceColour z = false → z = st.S.left y ∨ z = st.S.right y := by
    intro z hz
    rcases hall z with rfl | rfl | rfl | rfl
    · rw [hcol] at hz; cases hz
    · exact .inl rfl
    · exact .inr rfl
    · rw [cLRy] at hz; cases hz
  have hboth : ∀ l : List Dt, IsCycleList (SymPlGH.Decision.Even.Open.facePerm st.S) l → (∀ z ∈ l, st.C.faceColour z = false) →
      st.S.left y ∈ l := by
    intro l hl hc
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil l hl.ne_nil
    rcases hwhite z (hc z hz) with rfl | rfl
    · exact hz
    · rw [← fRy]; exact hl.apply_mem hz
  have hrec := hu.records
  obtain ⟨-, ⟨-, -, -, -, -, -, -, outer, inner, -, ⟨ds₀, hp, -⟩, -⟩, -⟩ := hd
  cases hw : st.whites with
  | nil => rfl
  | cons w rest =>
    exfalso
    have hwm : w.ds ∈ st.whites.map (·.ds) := by rw [hw]; exact List.mem_map_of_mem List.mem_cons_self
    have hom : ds₀ ∈ facePieces st.pieces := by rw [hp]; exact List.mem_singleton_self _
    have h₁ := hboth _ (hrec.whiteCycle _ hwm).1 (hrec.whiteCycle _ hwm).2
    have h₂ := hboth _ (hrec.outerCycle _ hom).1 (hrec.outerCycle _ hom).2
    have hnd := hrec.faceNodup
    rw [List.flatten_append, List.flatten_append] at hnd
    have hdis := (List.nodup_append.mp hnd).2.2
    exact hdis _ (List.mem_append_right _ (List.mem_flatten.mpr ⟨_, hwm, h₁⟩)) _
      (List.mem_flatten.mpr ⟨_, hom, h₂⟩) rfl

/-- **The final digon has one face**, the face `W`. -/
theorem sl_final_faces {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {d : ℕ}
    (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = true) (h4 : r.graph.count = 4) :
    r.faces.length = 1 ∧ Section14Record.faceOf r (r.graph.L d) = 0 := by
  have hwn := sl_final_whites_nil hd hu ha hfin h4
  have hlt := sl_W_lt hd hu ha
  obtain ⟨-, ⟨-, -, -, -, -, -, -, outer, inner, hfaces, -, ws, hws, hF⟩, -⟩ := hd
  rw [hwn] at hws
  have hws' : ws = [] := List.Perm.eq_nil hws
  subst hws'
  have hi : inner = [] := List.forall₂_nil_right_iff.mp hF
  subst hi
  have hlen : r.faces.length = 1 := by rw [hfaces]; rfl
  exact ⟨hlen, by omega⟩

end Faces

end SymPlGH.Paper.Section14Record
