module

public import SymPlGH.Decision.Even.Open.StateBBNorm
public import SymPlGH.Decision.Even.Open.MoveTransitions

/-!
# A black bigon as a transition

Lemmas 14.5 and 14.9 (the other possibilities are a black or white bigon with distinct opposite faces; the
shaded bigon). A black bigon is listed from its dart on the
shore `L` (`BigonAt.next`); its two opposite faces lie in one component, so they are not both outer faces
(`StateInv.bb_not_both_outer`). New legs exist for a letter function with a supply (`BBFresh.exists_of_supply`). With
both opposite faces inner, the normal form and the state after the move give a transition on four darts fewer, with
one black face fewer and `q⁻¹` times the value (`bb_transition_inner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
/-- **A bigon at the other dart of its face.** -/
theorem BigonAt.next {S : PermutationSystem D} {outer : D → Prop} {d : D} (move : BigonAt S outer d)
    (hout : ∀ x, outer (facePerm S x) ↔ outer x) : BigonAt S outer (facePerm S d) := by
  obtain ⟨hc, hno, hns⟩ := move
  refine ⟨hc.next, fun h => hno ((hout d).mp h), ?_⟩
  rw [hc.second_to_first]
  exact fun h => hns h.symm

section Move

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

include Kt letters decs PM in
/-- **The two opposite faces of a bigon are not both outer**: they lie in one component, which has one outer face. -/
theorem StateInv.bb_not_both_outer {st : OState D} (inv : StateInv Kt letters decs PM st) {e : D}
    (move : BigonAt st.S st.OuterP e) (h₁ : st.OuterP (st.S.right e))
    (h₂ : st.OuterP (st.S.right (facePerm st.S e))) : False := by
  have c₁ : st.S.Connected (st.S.right e) (facePerm st.S e) :=
    st.S.connected_of_left_sameCycle ⟨1, by simp [facePerm]⟩
  have c₂ : st.S.Connected (facePerm st.S e) (st.S.right (facePerm st.S e)) :=
    st.S.connected_of_right_sameCycle ⟨1, by simp⟩
  exact move.2.2 (inv.sel.outerUnique _ _ h₁ h₂ (Relation.EqvGen.trans _ _ _ c₁ c₂))

include Kt letters decs PM in
/-- **New legs for a black bigon exist** for a letter function with a supply, outside the legs of the state. -/
theorem BBBase.exists_names {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D}
    (dat : BBBase st pl) (hf : Supply st.ltr) :
    ∃ zpx zpy zLx zLy : List ℕ, BBFresh Kt st { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy } := by
  have good : GoodFringes Kt letters (st.bbJ pl ++ st.bbI pl) := fun f hf' =>
    (List.mem_append.mp hf').elim (fun h => ⟨(inv.fringe_ok _ f h).1, (inv.fringe_ok _ f h).2.1⟩)
      (fun h => ⟨(inv.fringe_ok _ f h).1, (inv.fringe_ok _ f h).2.1⟩)
  have nd : (intervalLegs (st.bbJ pl) ++ intervalLegs (st.bbI pl)).Nodup := by
    obtain ⟨n₁, n₂⟩ := inv.fringe_legs_ok
    obtain ⟨b₁, b₂⟩ := dat.bigon_flat
    have ne : st.bbE₂ pl ≠ pl.e₁ := fun h => by
      have nd := (dat.bigonCycle inv).1.nodup
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
        and_true] at nd
      exact nd h.symm
    refine List.nodup_append.mpr ⟨n₁ _ b₂, n₁ _ b₁, fun a ha b hb hab => ?_⟩
    subst hab
    exact ne (n₂ _ b₂ _ b₁ a ha hb)
  obtain ⟨nm, avoid, hpx, hpy, hLx, hLy⟩ :=
    BBNames.exists_of_supply (Kt := Kt) (letters := letters) hf st.legs good nd
  exact ⟨nm.zpx, nm.zpy, nm.zLx, nm.zLy, nm.len_px, nm.len_py, nm.len_Lx, nm.len_Ly, nm.nodup, avoid, hpx, hpy, hLx,
    hLy⟩

include Kt letters decs PM in
/-- Under the state invariant and a name supply, fresh names for the black-black move exist. -/
theorem BBFresh.exists_names {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D}
    (dat : BBCore st pl) (hf : Supply st.ltr) :
    ∃ zpx zpy zLx zLy : List ℕ, BBFresh Kt st { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy } :=
  dat.toBase.exists_names inv hf

include Kt letters decs PM in
/-- **New legs for a black bigon with both opposite faces inner exist** for a letter function with a supply. -/
theorem BBFresh.exists_of_supply {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D}
    (dat : BBData st pl) (hf : Supply st.ltr) :
    ∃ pl' : BBPlan D, pl'.e₁ = pl.e₁ ∧ BBData st pl' ∧ BBFresh Kt st pl' := by
  obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := BBFresh.exists_names inv dat.toBBCore hf
  exact ⟨{ pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy }, rfl,
    ⟨⟨dat.verts, dat.blacks, dat.shoreX⟩, dat.whites⟩, fresh⟩

/-- **A black bigon with both opposite faces inner as a transition** (Lemma 14.9), at its dart on the shore
`L`: the state after the move from the normal form, on four darts fewer, with one black face fewer and `q⁻¹` times the
value. -/
theorem bb_transition_inner (laws : KitLaws Kt letters decs) {st : OState D} (hst : OpenInv Kt letters decs PM st)
    {e : D} (move : BigonAt st.S st.OuterP e) (hb : st.C.faceColour e = true) (hs : st.C.shore e = false)
    (hout₁ : ¬ st.OuterP (st.S.right e)) (hout₂ : ¬ st.OuterP (st.S.right (facePerm st.S e))) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (sts : List (OState E)) (δ : ℕ),
      Fintype.card E < Fintype.card D ∧ (∀ s ∈ sts, OpenInv Kt letters decs PM s) ∧
        (∀ s ∈ sts, s.blacks.length + δ = st.blacks.length) ∧
        ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = ((Kt.q : ℂ)⁻¹) ^ δ * (sts.map fun s => s.value Kt m₁ m₂).sum := by
  have inv₁ := hst.inv.bbNorm move hb hout₁ hout₂
  obtain ⟨pl₀, hpl₀, dat₀⟩ := hst.inv.bb_data move hb hout₁ hout₂ hs
  obtain ⟨pl, hpl, dat, fresh⟩ := BBFresh.exists_of_supply inv₁ dat₀ hst.supply
  have move₁ : BigonAt (st.bbNorm e).S (st.bbNorm e).OuterP pl.e₁ := by
    rw [hpl, hpl₀]
    exact move
  refine ⟨(move₁.cut (st.bbNorm e).C).Dart, inferInstance, inferInstance, [(st.bbNorm e).bbNext Kt move₁], 1,
    ?_, fun s hs' => ?_, fun s hs' => ?_, fun m₁ m₂ => ?_⟩
  · have := (move₁.cut (st.bbNorm e).C).card
    omega
  · rw [List.mem_singleton] at hs'
    subst hs'
    exact ⟨inv₁.bbNext dat move₁ laws fresh,
      OState.MarksOnce.bbNext inv₁ dat move₁ (OState.MarksOnce.bbNorm hst.marks),
      OState.RootsFirst.bbNext move₁ (OState.RootsFirst.bbNorm hst.roots), hst.supply⟩
  · rw [List.mem_singleton] at hs'
    subst hs'
    rw [dat.bb_blacks_length, hst.inv.bbNorm_blacks_length hb]
  · rw [pow_one, List.map_singleton, List.sum_singleton, ← OState.value_bbNorm hst.inv move hb hout₁ hout₂ laws,
      OState.value_bbNext inv₁ dat move₁ laws fresh]

end Move

end SymPlGH.Decision.Even.Open
