module

public import SymPlGH.Paper.Section14RecordMoveShadedLeaf
public import SymPlGH.Paper.Section14RecordMoveShadedApplies

/-!
# The configuration of the shaded doubled leaf on the state (Lemma 14.9(b), proof of Lemma 14.23)

Where the shaded doubled leaf applies to a record at the dart `d`, the dart of the state numbered `d` is the tip of a
doubled leaf of the state, not in the outer face, in a black face (`leafAt_of_applies`); the four darts of the two
edges of the leaf are distinct, and the code after the move has four darts fewer (`slCode_count`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Translate

variable {Kt : OpenKit} {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **The configuration of the shaded doubled leaf on the record is a doubled leaf of the state** it describes, at
the dart numbered `d`, in a black face. -/
theorem leafAt_of_applies (hd : DenotesE Kt K r nm e st) {d : ℕ} (ha : Applies r .shadedLeaf d) :
    ∃ y, LeafAt st.S st.OuterP (fun _ => False) y ∧ st.C.faceColour y = true ∧ (e y).val = d := by
  have hout' := outerP_iff hd
  obtain ⟨hlt, hLL, hLne, hLR, hout, hsh⟩ := ha
  obtain ⟨-, ⟨hL, hR, -, hC, -⟩, -⟩ := hd
  have hinj : ∀ a b : Dt, (e a).val = (e b).val → a = b := fun a b h => e.injective (Fin.ext h)
  let y := e.symm ⟨d, hlt⟩
  have hy : (e y).val = d := by simp [y]
  have eL : ∀ z, (e (st.S.left z)).val = r.graph.L (e z) := hL
  have eR : ∀ z, (e (st.S.right z)).val = r.graph.R (e z) := hR
  have h₁ : st.S.left y ≠ y := fun h => hLne (by rw [← hy, ← eL, h])
  have h₂ : st.S.left (st.S.left y) = y := hinj _ _ (by rw [eL, eL, hy, hLL])
  refine ⟨y, ⟨⟨h₁.symm, rfl, h₂⟩, id, hinj _ _ (by rw [eL, eR, eR, eL, hy, hLR]), fun h => hout ?_⟩, ?_, hy⟩
  · rw [← hy]; exact (hout' y).1 h
  · rw [hC, hy]; exact hsh

/-- **The four darts of the two edges of a doubled leaf of the state are distinct.** -/
theorem leaf_darts_distinct {y : Dt} (h : SymPlGH.Source.Permutation.TwoDartCycle st.S.left y) :
    y ≠ st.S.left y ∧ y ≠ st.S.right y ∧ y ≠ st.S.right (st.S.left y) ∧ st.S.left y ≠ st.S.right y ∧
      st.S.left y ≠ st.S.right (st.S.left y) ∧ st.S.right y ≠ st.S.right (st.S.left y) := by
  have sh : ∀ z, st.C.shore (st.S.right z) = !st.C.shore z := st.C.shoreAcrossEdge
  have sv : ∀ z, st.C.shore (st.S.left z) = st.C.shore z := st.C.shoreAtVertex
  have ne : ∀ a b : Dt, st.C.shore a ≠ st.C.shore b → a ≠ b := fun a b h e => h (e ▸ rfl)
  have hd : y ≠ st.S.left y := h.distinct
  refine ⟨hd, ne _ _ ?_, ne _ _ ?_, ne _ _ ?_, ne _ _ ?_, fun e => hd (st.C.pairInvolutive.injective e)⟩
  · rw [sh]; cases st.C.shore y <;> decide
  · rw [sh, sv]; cases st.C.shore y <;> decide
  · rw [sh, sv]; cases st.C.shore y <;> decide
  · rw [sh]; cases st.C.shore (st.S.left y) <;> decide

/-- **The code after the move at a doubled leaf has four darts fewer.** -/
theorem slCode_count (hd : DenotesE Kt K r nm e st) {d : ℕ} (ha : Applies r .shadedLeaf d) :
    (ubCode r.graph d).count + 4 = r.graph.count := by
  obtain ⟨y, hy, -, hyd⟩ := leafAt_of_applies hd ha
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd
  have eL : ∀ z, (e (st.S.left z)).val = r.graph.L (e z) := hL
  have eR : ∀ z, (e (st.S.right z)).val = r.graph.R (e z) := hR
  have hF : r.graph.F d = (e (st.S.right (st.S.left y))).val := by
    rw [eR, eL, hyd, ← ha.2.2.2.1]; rfl
  have hRF : r.graph.R (r.graph.F d) = (e (st.S.left y)).val := by
    rw [hF, ← eR, st.C.pairInvolutive]
  have hRd : r.graph.R d = (e (st.S.right y)).val := by rw [eR, hyd]
  have hinj : ∀ a b : Dt, a ≠ b → (e a).val ≠ (e b).val := fun a b h h' => h (e.injective (Fin.ext h'))
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆⟩ := leaf_darts_distinct (st := st) hy.1
  rw [← hyd] at hF hRF hRd ⊢
  refine ubCode_count_leaf r.graph _ (e y).isLt (by rw [hF]; exact (e _).isLt) (by rw [hRd]; exact (e _).isLt)
    (by rw [hRF]; exact (e _).isLt) (by rw [hF]; exact hinj _ _ d₃) (by rw [hRd]; exact hinj _ _ d₂)
    (by rw [hRF]; exact hinj _ _ d₁) (by rw [hF, hRd]; exact hinj _ _ d₆.symm) (by rw [hRF, hF]; exact hinj _ _ d₅.symm)
    (by rw [hRd, hRF]; exact hinj _ _ d₄.symm)

end Translate

end SymPlGH.Paper.Section14Record
