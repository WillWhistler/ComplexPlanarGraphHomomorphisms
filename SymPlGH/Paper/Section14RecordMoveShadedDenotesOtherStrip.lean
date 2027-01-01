module

public import SymPlGH.Paper.Section14RecordMoveShadedDenotesFields
public import SymPlGH.Paper.Section14RecordMoveShadedLeafOtherStrip

/-!
# The faces away from the shaded bigon in the stripped state after it (Lemma 14.9(a), proof of Lemma 14.23)

A white face of the state that holds neither corner `Q_y`, `P_x` of the bigon reads its entries in the library's state
after the black bigon, on the surviving darts and with the marks stripped, as before (`SbAt.strip_entry_off`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

namespace SbAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c e₀ : D}

/-- **A white face away from the corners of the shaded bigon, after the move and stripped, reads its entries as
before.** -/
theorem strip_entry_off (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {k : SBCase D}
    (hv : SBCase.Valid Kt st c e₀ k) {L : List D}
    (hcyc : IsCycleList (SymPlGH.Decision.Even.Open.facePerm st.S) L) (hwhite : ∀ x ∈ L, st.C.faceColour x = false)
    (hQ : st.S.right e₀ ∉ L) (hP : st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀) ∉ L) :
    ∀ z z' : k.Dart, (k.move₁.cut k.S₀.C).flag z' ∈ L →
      (k.next Kt).strip.frame.dc.entry z z' =
        st.frame.dc.entry ((k.move₁.cut k.S₀.C).flag z) ((k.move₁.cut k.S₀.C).flag z') := by
  obtain ⟨-, -, he, -, -, -⟩ := SBCase.Valid.inv_core h.uinv h.pieces h.spot h.bigon h.black hv
  obtain ⟨hS, -, -, -⟩ := SBCase.Valid.base hv
  have hRe : k.S₀.bbRe₁ k.pl ∉ L ∧ k.S₀.bbRe₂ k.pl ∉ L := by
    have hRe₂ : k.S₀.bbRe₂ k.pl = st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀) := by
      show k.S₀.S.right (SymPlGH.Decision.Even.Open.facePerm k.S₀.S k.pl.e₁) = _; rw [hS, he]
    have hRe₁ : k.S₀.bbRe₁ k.pl = st.S.right e₀ := by
      show k.S₀.S.right k.pl.e₁ = _; rw [hS, he]
    rw [hRe₁, hRe₂]; exact ⟨hQ, hP⟩
  have hdeco : k.S₀.deco = st.deco.withSeg c (Sum.inr markOne :: Sum.inr markTwo :: st.seg c) := by
    cases hv <;> rfl
  have hseg : ∀ x' ∈ L, k.S₀.bbSeg k.pl Kt (st.S.right x') = k.S₀.seg (st.S.right x') := by
    intro x' hx'
    have hφx : SymPlGH.Decision.Even.Open.facePerm k.S₀.S x' ∈ L := by rw [hS]; exact hcyc.apply_mem hx'
    exact OState.bbSeg_off k.S₀ k.pl Kt (w := SymPlGH.Decision.Even.Open.facePerm k.S₀.S x') (w' := x') rfl
      (fun e => hRe.1 (e ▸ hφx)) (fun e => hRe.2 (e ▸ hφx)) |>.trans (by rw [hS]) |> fun h' => by
        rw [← hS]; exact h'
  intro z z' hz'
  set K' := k.move₁.cut k.S₀.C
  set x' := K'.flag z' with hx'
  have hent : (k.next Kt).strip.frame.dc.entry z z' =
      ((k.S₀.bbDeco k.pl Kt).entry (K'.flag z) x').filter notMark := by
    show ((k.next Kt).deco.stripSeg).entry z z' = _
    rw [stripSeg_entry_sl]
    congr 1
    show ((k.S₀.bbDeco k.pl Kt).comap K'.flag K'.map.right K'.colouring.shore).entry z z' = _
    exact Deco.comap_entry (k.S₀.bbDeco k.pl Kt) K'.flag (fun e => K'.mate e) z z'
  rw [hent]
  have hb' : st.black (st.S.right x') = false := by rw [OState.black_right]; exact hwhite x' hz'
  have hnm : ∀ x ∈ st.seg (st.S.right x'), notMark x = true := fun x hx => by
    obtain ⟨n, rfl⟩ := h.uinv.seg_legs _ hb' x hx
    simp [notMark]
  show ((k.S₀.deco.fringeLegs (k.S₀.S.right (K'.flag z))).map Sum.inl ++
    k.S₀.bbSeg k.pl Kt (k.S₀.S.right x')).filter notMark =
    (st.deco.fringeLegs (st.S.right (K'.flag z))).map Sum.inl ++ st.seg (st.S.right x')
  have hR' : k.S₀.S.right = st.S.right := by rw [hS]
  rw [hR', hseg x' hz', List.filter_append]
  congr 1
  · have hfl : k.S₀.deco.fringeLegs = st.deco.fringeLegs := by rw [hdeco]; rfl
    rw [hfl]
    refine List.filter_eq_self.mpr fun x hx => ?_
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
    simp [notMark]
  · have hsg : k.S₀.seg = k.S₀.deco.seg := rfl
    rw [hsg, hdeco]
    show (Function.update st.seg c (Sum.inr markOne :: Sum.inr markTwo :: st.seg c) (st.S.right x')).filter notMark = _
    by_cases hc : st.S.right x' = c
    · rw [hc, Function.update_self]
      rw [hc] at hnm
      simp only [List.filter_cons, notMark]
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Bool.and_false]
      exact List.filter_eq_self.mpr hnm
    · rw [Function.update_of_ne hc]
      exact List.filter_eq_self.mpr hnm

end SbAt

end SymPlGH.Paper.Section14Record
