module

public import SymPlGH.Paper.Section14RecordMoveShadedSetup
public import SymPlGH.Paper.Section14RecordMoveCleanTransfer

/-!
# The darts after the shaded bigon (Lemma 14.9(a), proof of Lemma 14.23)

The state after the shaded bigon (`SBCase.final`) lives on the surviving darts of the cut of the two edges of the
bigon; they are enumerated by the dart code `ubCode` of the record after the move, each dart numbered by the rank of
its old number among the survivors (`SBCase.Valid.darts`): the rotation, the pairing, the shores, the colours and the
names of the shaded corners are those of the code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {D : Type} [Fintype D] [DecidableEq D] {st : OState D} {c e₀ : D}

/-- **The normalized lifted state keeps the map, the colouring, the corner names and the colours of the corners.** -/
theorem SBCase.Valid.base {k : SBCase D} (h : SBCase.Valid Kt st c e₀ k) :
    k.S₀.S = st.S ∧ (∀ x, k.S₀.C.shore x = st.C.shore x) ∧ (∀ x, k.S₀.C.faceColour x = st.C.faceColour x) ∧
      k.S₀.cname = st.cname := by
  cases h <;> exact ⟨rfl, fun _ => rfl, fun _ => rfl, rfl⟩

/-- **The state after the shaded bigon keeps the map, the colouring and the corner names of the library's state.** -/
theorem SBCase.final_kept (k : SBCase D) :
    (k.final Kt).S = (k.next Kt).S ∧ (∀ y, (k.final Kt).C.shore y = (k.next Kt).C.shore y) ∧
      (∀ y, (k.final Kt).C.faceColour y = (k.next Kt).C.faceColour y) ∧ (k.final Kt).cname = (k.next Kt).cname := by
  obtain ⟨hS, -, -, hc, -, -, hsh, hco⟩ := clean₃_kept Kt (k.next Kt).strip
  exact ⟨hS, hsh, hco, hc⟩

/-- **The darts after the shaded bigon are enumerated by `ubCode`**, each numbered by the rank of its old number. -/
theorem SBCase.Valid.darts {K : RecordKit} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count} {d : ℕ}
    {k : SBCase D} (h : SBCase.Valid Kt st c e₀ k) (hde : DenotesE Kt K r nm e st)
    (he₀ : (e e₀).val = r.graph.sbE₁ d) (hFF : r.graph.F (r.graph.F d) = d) :
    ∃ e' : k.Dart ≃ Fin (ubCode r.graph d).count,
      (∀ y, (e' y).val = rankBelow (ubKeep r.graph d) (e ((k.move₁.cut k.S₀.C).flag y))) ∧
      (∀ y, (e' ((k.final Kt).S.left y)).val = (ubCode r.graph d).left.getD (e' y) 0) ∧
      (∀ y, (e' ((k.final Kt).S.right y)).val = (ubCode r.graph d).right.getD (e' y) 0) ∧
      (∀ y, (k.final Kt).C.shore y = (ubCode r.graph d).shore.getD (e' y) false) ∧
      (∀ y, (k.final Kt).C.faceColour y = (ubCode r.graph d).shaded.getD (e' y) false) ∧
      (∀ y, (k.final Kt).black y = true →
        (k.final Kt).cname y = (ubCode r.graph d).cornerNames.getD (e' y) 0) := by
  obtain ⟨hSf, hshf, hcof, hcnf⟩ := SBCase.final_kept (Kt := Kt) k
  obtain ⟨-, ⟨hL, hR, hS, hC, hN, -⟩, -⟩ := hde
  have hF : ∀ z, (e (facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  cases h with
  | inner pl move₁ _ _ _ _ he => ?_
  | out₁ pl move₁ _ _ _ _ _ _ _ _ he => ?_
  | out₂ pl move₁ _ _ _ _ _ _ _ _ he => ?_
  all_goals
    subst he
    have hd : (e pl.e₁).val = d ∨ (e (facePerm st.S pl.e₁)).val = d := by
      rw [hF, he₀]
      unfold DartCode.sbE₁
      split
      · exact Or.inr hFF
      · exact Or.inl rfl
    obtain ⟨e', h1, h2, h3, h4, h5⟩ := ubCode_cut move₁ r.graph e hL hR hS hC hd
    refine ⟨e', h1, fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y hb => ?_⟩
    · rw [hSf]; exact h2 y
    · rw [hSf]; exact h3 y
    · rw [hshf]; exact h4 y
    · rw [hcof]; exact h5 y
    · have hb' : st.black ((move₁.cut _).flag y) = true := by
        have e1 : (SBCase.final Kt _).black y = (SBCase.next Kt _).black y := by
          unfold OState.black; rw [hcof, hSf]
        rw [e1] at hb
        exact (OState.onCut_black _ (move₁.cut _) _ y).symm.trans hb
      rw [hcnf]
      exact DartCode.restrict_cut_cornerNames (move₁.cut _) r.graph e (ubKeep r.graph d)
        (ubKeep_flag move₁ r.graph e hL hR hd) _ e' h1 (fun x => st.black x = true) st.cname hN y hb'

end SymPlGH.Paper.Section14Record
