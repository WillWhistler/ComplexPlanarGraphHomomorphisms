module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafFields
public import SymPlGH.Paper.Section14RecordMoveShadedLeafApplies
public import SymPlGH.Paper.Section14RecordRunFold
public import SymPlGH.Paper.Section14RecordMoveShadedLeafDarts

/-!
# The last shaded doubled leaf closes the diagram (proof of Lemma 14.23)

Away from the final digon the hub has a third dart `L (L (R d))`, which survives the move, so the code after the move
has a dart (`sl_count_pos`); a shaded doubled leaf that leaves no dart is therefore the final digon, and its record
is closed: one face with an empty reading and no tree (`shadedLeafOp_closes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-- The darts of the code after a move are the kept darts. -/
theorem ubCode_count_eq (c : DartCode) (d : ℕ) :
    (ubCode c d).count = ((List.range c.count).filter (ubKeep c d)).length := by
  simp only [ubCode, DartCode.restrict]

section Translate

variable {Kt : OpenKit} {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **Away from the final digon a dart survives** the shaded doubled leaf: the third dart `L (L (R d))` of the
hub. -/
theorem sl_count_pos (hd : DenotesE Kt K r nm e st) {d : ℕ} (ha : Applies r .shadedLeaf d)
    (hf : r.graph.slFinal d = false) : 0 < (ubCode r.graph d).count := by
  obtain ⟨y, hy, -, hyd⟩ := leafAt_of_applies hd ha
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd
  have eL : ∀ z, (e (st.S.left z)).val = r.graph.L (e z) := hL
  have eR : ∀ z, (e (st.S.right z)).val = r.graph.R (e z) := hR
  have hinj : ∀ a b : Dt, (e a).val = (e b).val → a = b := fun a b h => e.injective (Fin.ext h)
  obtain ⟨d₁, d₂, -, -, -, -⟩ := leaf_darts_distinct (st := st) hy.1
  have hLL : st.S.left (st.S.left y) = y := hy.1.second_to_first
  have hLR : st.S.left (st.S.right y) = st.S.right (st.S.left y) := hy.2.2.1
  have hRR : ∀ z, st.S.right (st.S.right z) = z := fun z => st.C.pairInvolutive z
  set w := st.S.left (st.S.left (st.S.right y)) with hw
  have hwv : (e w).val = r.graph.L (r.graph.L (r.graph.R d)) := by rw [hw, eL, eL, eR, hyd]
  have hFd : r.graph.F d = (e (st.S.right (st.S.left y))).val := by
    rw [eR, eL, hyd, ← ha.2.2.2.1]; rfl
  have hRF : r.graph.R (r.graph.F d) = (e (st.S.left y)).val := by
    rw [hFd, ← eR, hRR]
  have hRd : r.graph.R d = (e (st.S.right y)).val := by rw [eR, hyd]
  -- the third dart of the hub is none of the four removed darts
  have w₁ : w ≠ st.S.right y := by
    intro h
    have : r.graph.L (r.graph.L (r.graph.R d)) = r.graph.R d := by rw [← hwv, h, hRd]
    have hf' : r.graph.slFinal d = true := by unfold DartCode.slFinal; simp [this]
    rw [hf] at hf'; exact Bool.false_ne_true hf'
  have w₂ : w ≠ y := by
    intro h
    apply d₂
    have : st.S.left (st.S.left (st.S.right y)) = st.S.left (st.S.left y) := by rw [← hw, h, hLL]
    exact (st.S.left.injective (st.S.left.injective this)).symm
  have w₃ : w ≠ st.S.left y := by
    intro h
    have h' : st.S.left (st.S.right y) = y := st.S.left.injective (by rw [← hw]; exact h)
    rw [hLR] at h'
    have : st.S.left y = st.S.right y := by have := congrArg st.S.right h'; rwa [hRR] at this
    exact (leaf_darts_distinct (st := st) hy.1).2.2.2.1 this
  have w₄ : w ≠ st.S.right (st.S.left y) := by
    intro h
    apply w₁
    rw [← hLR] at h
    have h' : st.S.left (st.S.right y) = st.S.right y := st.S.left.injective h
    rw [hw, h', h']
  have hne : ∀ a b : Dt, a ≠ b → (e a).val ≠ (e b).val := fun a b h h' => h (hinj a b h')
  have hkeep : ubKeep r.graph d (e w).val = true := by
    unfold ubKeep
    rw [hRF, hFd, hRd, ← hyd]
    simp [hne _ _ w₁, hne _ _ w₂, hne _ _ w₃, hne _ _ w₄]
  rw [ubCode_count_eq]
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr (e w).isLt, hkeep⟩)

/-- **The final digon leaves no dart**: when the darts after the move are empty, so is the code after the move. -/
theorem sl_count_zero_of_empty {c y : Dt} {k : SLCase Dt} (h : SLCase.Valid Kt st c y k)
    (hde : DenotesE Kt K r nm e st) (he : IsEmpty k.Dart) : (ubCode r.graph (e y)).count = 0 := by
  obtain ⟨e', -⟩ := SymPlGH.Paper.Section14Record.SLCase.Valid.darts h hde
  have := Fintype.card_congr e'
  rw [Fintype.card_fin, Fintype.card_eq_zero] at this
  exact this.symm

end Translate

section Close

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  {Kt' : OpenKit} {K' : RecordKit} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The last shaded doubled leaf closes the diagram**: a shaded doubled leaf that leaves no dart leaves a closed
record. -/
theorem shadedLeafOp_closes (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale : ℕ → ℕ) {r r' : Record} {d : ℕ} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt' K' r nm e st) (ha : Applies r .shadedLeaf d)
    (hop : shadedLeafOpAt ops test scale r d = some r') (h0 : r'.graph.count = 0) : r'.IsClosed r'.root := by
  obtain ⟨-, hg, -, -, hcase⟩ := shadedLeafOp_some ops test scale hop
  rcases hcase with ⟨-, -, hv, hs, root, hfc⟩ | ⟨hf, -⟩
  · refine ⟨h0, hv, hs, ?_⟩
    rw [hfc]
    unfold Record.root
    rw [hfc]
    rfl
  · have := sl_count_pos hd ha hf
    rw [← hg] at this
    omega

end Close

end SymPlGH.Paper.Section14Record
