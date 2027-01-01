module

public import SymPlGH.Paper.Section14PlusDiscFamilyNodeLeaves
public import SymPlGH.Paper.Section14PlusDiscFamilyWireSim
public import SymPlGH.Paper.Section14RecordPlusRunsFormComp
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveMatch

/-!
# Leaf steps in a repeated local expression (Lemma 14.36)

A free selection in the original text is still free on restriction. In
the other direction a surrounding occurrence can absorb a selection, but
only if the inserted expression can itself be a selection layer.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Select

variable {n : ℕ} {S : CouponSignature n} {c e : CExpr S} {o i vb : ℕ}

private theorem loc_select_range {w : ℕ × CExpr S} (h : w ∈ freeSelects e o) :
    o ≤ w.1 ∧ w.1 < o + leafCount e :=
  leavesFrom_bound e o w (freeSelects_sub e o w h)

private theorem loc_select_right {w : ℕ × CExpr S} {f g : CExpr S}
    (h : w ∈ (if selAfterOcc f g then [] else freeSelects g o)) : w ∈ freeSelects g o := by
  split at h
  · simp at h
  · exact h

/-- A free selection in the assigned leaf interval is free in the local expression. -/
theorem PosAt.freeSelects_of_range (hp : PosAt c e o i vb) {w : ℕ × CExpr S}
    (h : w ∈ freeSelects c 0) (hlo : o ≤ w.1) (hhi : w.1 < o + leafCount e) :
    w ∈ freeSelects e o := by
  induction hp with
  | refl => exact h
  | compL _ ih =>
      have ha := ih hlo (by simp only [leafCount]; omega)
      rw [freeSelects] at ha
      rcases List.mem_append.mp ha with h' | h'
      · exact h'
      · have := (loc_select_range (loc_select_right h')).1
        omega
  | compR _ ih =>
      have ha := ih (by omega) (by simp only [leafCount]; omega)
      rw [freeSelects] at ha
      rcases List.mem_append.mp ha with h' | h'
      · have := (loc_select_range h').2
        omega
      · exact loc_select_right h'
  | tens_l _ ih =>
      have ha := ih hlo (by simp only [leafCount]; omega)
      rw [freeSelects] at ha
      rcases List.mem_append.mp ha with h' | h'
      · exact h'
      · have := (loc_select_range h').1
        omega
  | tens_r _ ih =>
      have ha := ih (by omega) (by simp only [leafCount]; omega)
      rw [freeSelects] at ha
      rcases List.mem_append.mp ha with h' | h'
      · have := (loc_select_range h').2
        omega
      · exact h'

private theorem loc_select_comp (f g t : CExpr S) : selAfterOcc t (.comp f g) = false := by
  cases t <;> rfl

private theorem loc_select_tensor_left {f : CExpr S} (g : CExpr S)
    (hf : ∀ t, selAfterOcc t f = false) (t : CExpr S) : selAfterOcc t (.tensor f g) = false := by
  cases t with
  | occ k =>
      have hn := hf (.occ k)
      cases f <;> first | rfl | exact (Bool.noConfusion hn)
  | _ => rfl

private theorem loc_select_tensor_right (f : CExpr S) {g : CExpr S} {w : ℕ × CExpr S}
    (hg : w ∈ freeSelects g o) (t : CExpr S) : selAfterOcc t (.tensor f g) = false := by
  cases t with
  | occ k =>
      cases f with
      | select ls => cases g <;> first | rfl | simp [freeSelects] at hg
      | _ => rfl
  | _ => rfl

/-- An expression which is not a reader layer preserves its free singleton selections in any context. -/
theorem PosAt.freeSelects_visible (hp : PosAt c e o i vb) (h : ∀ f, selAfterOcc f e = false) :
    ∀ p a, (p, CExpr.select [a]) ∈ freeSelects e o → (p, CExpr.select [a]) ∈ freeSelects c 0 := by
  intro p a hm
  induction hp with
  | refl => exact hm
  | compL _ ih =>
      apply ih (loc_select_comp _ _)
      rw [freeSelects]
      exact List.mem_append_left _ hm
  | compR _ ih =>
      apply ih (loc_select_comp _ _)
      simp only [freeSelects, h, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_append_right _ hm
  | tens_l _ ih =>
      apply ih (loc_select_tensor_left _ h)
      rw [freeSelects]
      exact List.mem_append_left _ hm
  | tens_r _ ih =>
      apply ih (loc_select_tensor_right _ hm)
      rw [freeSelects]
      exact List.mem_append_right _ hm

end Select

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {cT cD e : CExpr R₀.signature} {yD : List (Fin d)}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop} {oT iT vbT oD iD vbD : ℕ}

/-- Copy a crossing or reader step to the same leaf of the local expression in the second text. -/
theorem wireLoc_leaves (ht : PosAt cT e oT iT vbT) (hd : PosAt cD e oD iD vbD)
    (hlm : ∀ x : ℕ × ℕ, oT ≤ x.1 → x.1 < oT + leafCount e → U x → lm x = (oD + (x.1-oT), x.2))
    (hsel : ∀ o a, (o,CExpr.select [a]) ∈ freeSelects e oD → (o,CExpr.select [a]) ∈ freeSelects cD 0) :
    ∀ (st : FlowStep) (x z : ℕ × ℕ), StepJoins ws passes cT st x z →
      (∀ i k, st ≠ .band i k) → oT ≤ x.1 → x.1 < oT + leafCount e → U x → U z →
      WireMove T code act inProgram outP X ws passes 1 cD yD (lm x) (lm z) 1 := by
  have leaf : ∀ o J, (o,J) ∈ leavesFrom cT 0 → oT ≤ o → o < oT + leafCount e →
      (oD + (o-oT),J) ∈ leavesFrom cD 0 := by
    intro o J he lo hi
    apply leavesFrom_posAt hd
    rw [leavesFrom_offShift e oT oD]
    exact List.mem_map.mpr ⟨(o,J),ht.leaf_of_range he lo hi, Prod.ext (Nat.add_comm _ _) rfl⟩
  intro st x z hs hnb hlo hhi hx hz
  cases st with
  | band i k => exact (hnb i k rfl).elim
  | cross o j =>
      obtain ⟨l,s,t,h,hj,hpass,rfl,rfl⟩ := hs
      rw [hlm _ hlo hhi hx, hlm (o,(portWordAt ws s).length + j) hlo hhi hz]
      apply WireMove.step (st := .cross (oD + (o-oT)) j)
      exact ⟨l,s,t,leaf o _ h hlo hhi,hj,hpass,rfl,rfl⟩
  | read o =>
      obtain ⟨⟨a,h⟩,rfl,rfl⟩ := hs
      rw [hlm _ hlo hhi hx, hlm (o,0) hlo hhi hz]
      apply WireMove.step (st := .read (oD + (o-oT)))
      refine ⟨⟨a,?_⟩,rfl,rfl⟩
      rcases h with h | h
      · exact Or.inl (leaf o _ h hlo hhi)
      · apply Or.inr
        apply hsel
        rw [freeSelects_offShift e oT oD]
        exact List.mem_map.mpr ⟨(o,.select [a]), ht.freeSelects_of_range h hlo hhi, Prod.ext (Nat.add_comm _ _) rfl⟩


end SymPlGH.Paper.Section14Record
