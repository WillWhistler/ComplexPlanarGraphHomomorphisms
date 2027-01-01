module

public import SymPlGH.Paper.Section14RecordPlusEntryFlowValues
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLAlg

/-!
# The framed origins read from the tuple of a node (Section 14.10; proof of Lemma 14.23)

The framed origins of the outputs of a compressed expression (`outFlowL`) depend on the tuple only through the
variables of the expression, and its variables and turn slots are numbered from its offsets: when no table has a
variable as origin, the framed origins at the offsets `vb`, `tb` are those at the offsets `0`, read at the variables
of the expression, with the variables and the turn slots shifted (`outFlowL_norm`). Every variable origin is a
variable of the expression (`outFlowL_var_bound`). A first arm moved by an arm with no occurrence is not moved
(`armMove_occFree`).

Two framed origins **correspond** (`OCorr`) at two tuples when the first is the output of an occurrence and the second
an unframed variable, or both are
variables with one value, or both are turn slots, with one bijection. The correspondence passes through the composites,
the moves and the shifts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace FOrig

/-- A framed origin with its variable shifted by `vb` and its turn slot by `tb`. -/
def shiftVT (vb tb : ℕ) : FOrig → FOrig
  | (.var i, π) => (.var (vb + i), π)
  | (.turn i, π) => (.turn (tb + i), π)
  | o => o

theorem shiftVT_zero (o : FOrig) : shiftVT 0 0 o = o := by
  obtain ⟨o, π⟩ := o
  cases o <;> simp [shiftVT]

theorem shiftVT_dflt (vb tb : ℕ) : shiftVT vb tb dflt = dflt := rfl

theorem snd_shiftVT (vb tb : ℕ) (o : FOrig) : (shiftVT vb tb o).2 = o.2 := by
  obtain ⟨o, π⟩ := o
  cases o <;> rfl

theorem through_dflt (inner : List FOrig) : through inner dflt = dflt := rfl

theorem move_dflt (M : ℕ → Equiv.Perm ℕ) : move M dflt = dflt := rfl

theorem shiftInp_dflt (n : ℕ) : shiftInp n dflt = dflt := rfl

theorem through_shiftVT (A : List FOrig) (vb tb a b : ℕ) (o : FOrig) :
    through (A.map (shiftVT vb tb)) (shiftVT (vb + a) (tb + b) o) = shiftVT vb tb (through A (shiftVT a b o)) := by
  obtain ⟨o, π⟩ := o
  cases o with
  | inp j =>
      simp only [shiftVT, through, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases A[j]? with
      | none => rfl
      | some x =>
          obtain ⟨x, ξ⟩ := x
          cases x <;> rfl
  | turn i => simp [shiftVT, through, Nat.add_assoc]
  | var i => simp [shiftVT, through, Nat.add_assoc]
  | occOut => rfl

theorem move_shiftVT (M : ℕ → Equiv.Perm ℕ) (vb tb : ℕ) (o : FOrig) :
    move M (shiftVT vb tb o) = shiftVT vb tb (move M o) := by
  obtain ⟨o, π⟩ := o
  cases o <;> rfl

theorem shiftInp_shiftVT (n vb tb : ℕ) (o : FOrig) :
    shiftInp n (shiftVT vb tb o) = shiftVT vb tb (shiftInp n o) := by
  obtain ⟨o, π⟩ := o
  cases o <;> rfl

theorem getD_appendO_left (A B : List FOrig) {k : ℕ} (hk : k < A.length) :
    (A ++ B).getD k dflt = A.getD k dflt := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem getD_appendO_right (A B : List FOrig) {k : ℕ} (hk : A.length ≤ k) :
    (A ++ B).getD k dflt = B.getD (k - A.length) dflt := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hk]

theorem getD_map' (F : FOrig → FOrig) (hF : F dflt = dflt) (l : List FOrig) (k : ℕ) :
    (l.map F).getD k dflt = F (l.getD k dflt) := getD_map F dflt hF l k

end FOrig

theorem take_drop_sub {α : Type} (y : List α) (vb a n m : ℕ) (h : a + n ≤ m) :
    (((y.drop vb).take m).drop a).take n = (y.drop (vb + a)).take n := by
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

section Norm

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)

/-- **The move of an input letter of a first arm depends on the tuple only through the variables of the second arm.** -/
theorem armMove_congr (f g : CExpr R₀.signature) (ρ : H) (y y' : List (Fin d)) (vb vb' : ℕ)
    (h : (y.drop (vb + nVars f)).take (nVars g) = (y'.drop (vb' + nVars f)).take (nVars g)) :
    armMove T code act inProgram outP X ws f g ρ y vb = armMove T code act inProgram outP X ws f g ρ y' vb' := by
  funext j
  simp only [armMove, h]

theorem moveAtOpt_one (o : Option (Fin RT.letters)) : moveAtOpt (R := RT) 1 o = 1 := by
  cases o with
  | none => rfl
  | some a =>
      ext v
      show RT.moveAt 1 a v = v
      unfold RecordDatum.moveAt
      split_ifs with hv
      · simp
      · rfl

/-- **A first arm beside an arm with no occurrence is not moved.** -/
theorem armMove_occFree (hactOne : ∀ t, act t 1 = 1) (f g : CExpr R₀.signature) (hg : OccFree g = true) (ρ : H)
    (y : List (Fin d)) (vb : ℕ) : armMove T code act inProgram outP X ws f g ρ y vb = fun _ => 1 := by
  funext j
  simp only [armMove, topCL_occFree code act inProgram outP hactOne g hg, moveAtOpt_one]

variable {tabOrig}

/-- **The framed origins at offsets are those at the offsets `0`, read at the variables of the node, shifted**, when
no table has a variable as origin. -/
theorem outFlowL_norm (hTV : ∀ l s t, ∀ o ∈ tabOrig l s t, ∀ i, o ≠ .var i) :
    ∀ (c : CExpr R₀.signature) (ρ : H) (vb tb : ℕ) (y : List (Fin d)),
      outFlowL T code act inProgram outP X ws letterCup tabOrig ρ c vb tb y =
        (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ c 0 0 ((y.drop vb).take (nVars c))).map
          (FOrig.shiftVT vb tb)
  | .occ k, _, _, _, _ => by simp [outFlowL, FOrig.shiftVT_dflt]
  | .read _, _, vb, tb, _ => by simp [outFlowL, FOrig.plain, FOrig.shiftVT]
  | .select _, _, vb, tb, _ => by simp [outFlowL, FOrig.plain, FOrig.shiftVT]
  | .identity _, _, _, _, _ => by simp [outFlowL, FOrig.plain, FOrig.shiftVT]
  | .cup _, _, _, _, _ => by simp [outFlowL, FOrig.plain, FOrig.shiftVT]
  | .cap _, _, _, _, _ => rfl
  | .table l s t, _, vb, tb, _ => by
      simp only [outFlowL, List.map_map]
      refine List.map_congr_left fun o ho => ?_
      cases o with
      | inp j => rfl
      | turn i => simp [FOrig.plain, FOrig.shiftVT, PosSrc.shiftTurn]
      | var i => exact absurd rfl (hTV l s t _ ho i)
      | occOut => rfl
  | .comp f g, ρ, vb, tb, y => by
      have hf := outFlowL_norm hTV f ρ vb tb y
      have hg := outFlowL_norm hTV g ρ (vb + nVars f) (tb + nTurns X ws letterCup f) y
      have hf₀ := outFlowL_norm hTV f ρ 0 0 ((y.drop vb).take (nVars (CExpr.comp f g)))
      have hg₀ := outFlowL_norm hTV g ρ (0 + nVars f) (0 + nTurns X ws letterCup f)
        ((y.drop vb).take (nVars (CExpr.comp f g)))
      have ef : (((y.drop vb).take (nVars (CExpr.comp f g))).drop 0).take (nVars f) =
          (y.drop vb).take (nVars f) := by
        rw [List.drop_zero, List.take_take, EvenProg.nVars_comp, Nat.min_eq_left (by omega)]
      have eg : (((y.drop vb).take (nVars (CExpr.comp f g))).drop (0 + nVars f)).take (nVars g) =
          (y.drop (vb + nVars f)).take (nVars g) := by
        rw [take_drop_sub y vb (0 + nVars f) (nVars g) _ (by rw [EvenProg.nVars_comp]; omega), Nat.zero_add]
      have h00 : FOrig.shiftVT 0 0 = id := funext FOrig.shiftVT_zero
      simp only [outFlowL]
      rw [hf, hg, hf₀, hg₀, ef, eg, h00, List.map_id, List.map_map, List.map_map, List.map_map]
      refine List.map_congr_left fun o _ => ?_
      simp only [Function.comp_apply, Nat.zero_add]
      exact FOrig.through_shiftVT _ vb tb _ _ o
  | .tensor f g, ρ, vb, tb, y => by
      have hf := outFlowL_norm hTV f (permLift (outP g) ρ) vb tb y
      have hg := outFlowL_norm hTV g ρ (vb + nVars f) (tb + nTurns X ws letterCup f) y
      have hf₀ := outFlowL_norm hTV f (permLift (outP g) ρ) 0 0 ((y.drop vb).take (nVars (CExpr.tensor f g)))
      have hg₀ := outFlowL_norm hTV g ρ (0 + nVars f) (0 + nTurns X ws letterCup f)
        ((y.drop vb).take (nVars (CExpr.tensor f g)))
      have ef : (((y.drop vb).take (nVars (CExpr.tensor f g))).drop 0).take (nVars f) =
          (y.drop vb).take (nVars f) := by
        rw [List.drop_zero, List.take_take, EvenProg.nVars_tensor, Nat.min_eq_left (by omega)]
      have eg : (((y.drop vb).take (nVars (CExpr.tensor f g))).drop (0 + nVars f)).take (nVars g) =
          (y.drop (vb + nVars f)).take (nVars g) := by
        rw [take_drop_sub y vb (0 + nVars f) (nVars g) _ (by rw [EvenProg.nVars_tensor]; omega), Nat.zero_add]
      have eM : armMove T code act inProgram outP X ws f g ρ ((y.drop vb).take (nVars (CExpr.tensor f g))) 0 =
          armMove T code act inProgram outP X ws f g ρ y vb :=
        armMove_congr T code act inProgram outP X ws f g ρ _ y 0 vb eg
      have h00 : FOrig.shiftVT 0 0 = id := funext FOrig.shiftVT_zero
      simp only [outFlowL]
      rw [hf, hg, hf₀, hg₀, ef, eg, eM, h00, List.map_id, List.map_append, List.map_map, List.map_map, List.map_map,
        List.map_map]
      congr 1
      · exact List.map_congr_left fun o _ => FOrig.move_shiftVT _ vb tb o
      · rw [List.map_map]
        refine List.map_congr_left fun o _ => ?_
        simp only [Function.comp_apply, Nat.zero_add]
        obtain ⟨o, π⟩ := o
        cases o <;> simp [FOrig.shiftVT, FOrig.shiftInp, PosSrc.shiftInp, Nat.add_assoc]

/-- **Every variable origin is a variable of the node**, when no table has a variable as origin. -/
theorem outFlowL_var_bound (hTV : ∀ l s t, ∀ o ∈ tabOrig l s t, ∀ i, o ≠ .var i) :
    ∀ (c : CExpr R₀.signature) (ρ : H) (vb tb : ℕ) (y : List (Fin d)),
      ∀ o ∈ outFlowL T code act inProgram outP X ws letterCup tabOrig ρ c vb tb y, ∀ i, o.1 = .var i →
        vb ≤ i ∧ i < vb + nVars c
  | .occ k, _, _, _, _, o, ho, i, hi => by
      simp only [outFlowL, List.mem_replicate] at ho
      rw [ho.2] at hi; cases hi
  | .read _, _, vb, _, _, o, ho, i, hi => by
      simp only [outFlowL, List.mem_singleton] at ho
      subst ho
      simp only [FOrig.plain, PosSrc.var.injEq] at hi
      subst hi
      simp [nVars, CExpr.varKinds]
  | .select ls, _, vb, _, _, o, ho, i, hi => by
      simp only [outFlowL, List.mem_map, List.mem_range] at ho
      obtain ⟨j, hj, rfl⟩ := ho
      simp only [FOrig.plain, PosSrc.var.injEq] at hi
      subst hi
      simp [nVars, CExpr.varKinds]; omega
  | .identity _, _, _, _, _, o, ho, i, hi => by
      simp only [outFlowL, List.mem_map, List.mem_range] at ho
      obtain ⟨j, -, rfl⟩ := ho
      cases hi
  | .cup _, _, _, _, _, o, ho, i, hi => by
      simp only [outFlowL, List.mem_map, List.mem_range] at ho
      obtain ⟨j, -, rfl⟩ := ho
      cases hi
  | .cap _, _, _, _, _, o, ho, _, _ => by simp [outFlowL] at ho
  | .table l s t, _, _, tb, _, o, ho, i, hi => by
      simp only [outFlowL, List.mem_map] at ho
      obtain ⟨o₀, ho₀, rfl⟩ := ho
      cases o₀ with
      | var i₀ => exact absurd rfl (hTV l s t _ ho₀ i₀)
      | inp _ => cases hi
      | turn _ => cases hi
      | occOut => cases hi
  | .comp f g, ρ, vb, tb, y, o, ho, i, hi => by
      simp only [outFlowL, List.mem_map] at ho
      obtain ⟨o₀, ho₀, rfl⟩ := ho
      rw [EvenProg.nVars_comp]
      obtain ⟨o₀, π⟩ := o₀
      cases o₀ with
      | inp j =>
          simp only [FOrig.through] at hi
          by_cases hj : j < (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ f vb tb y).length
          · rw [List.getD_eq_getElem _ _ hj] at hi
            have := outFlowL_var_bound hTV f ρ vb tb y _ (List.getElem_mem hj) i hi
            omega
          · rw [List.getD_eq_default _ _ (by omega)] at hi; cases hi
      | var i₀ =>
          simp only [FOrig.through] at hi
          have := outFlowL_var_bound hTV g ρ _ _ y _ ho₀ i hi
          omega
      | turn _ => cases hi
      | occOut => cases hi
  | .tensor f g, ρ, vb, tb, y, o, ho, i, hi => by
      simp only [outFlowL, List.mem_append, List.mem_map] at ho
      rw [EvenProg.nVars_tensor]
      rcases ho with ⟨o₀, ho₀, rfl⟩ | ⟨o₀, ho₀, rfl⟩
      · rw [FOrig.fst_move] at hi
        have := outFlowL_var_bound hTV f _ vb tb y _ ho₀ i hi
        omega
      · obtain ⟨o₀, π⟩ := o₀
        cases o₀ with
        | var i₀ =>
            have := outFlowL_var_bound hTV g ρ _ _ y _ ho₀ i hi
            omega
        | inp _ => cases hi
        | turn _ => cases hi
        | occOut => cases hi

end Norm

/-! ## Corresponding framed origins -/

section Corr

variable {d : ℕ}

/-- **Two framed origins correspond** at the tuples `y`, `y'`: the first is the output of an occurrence and the second
an unframed variable, or both are variables with one value, or both are turn slots, and the two have one bijection. -/
def OCorr (y y' : List (Fin d)) (o o' : FOrig) : Prop :=
  (o.1 = .occOut ∧ ∃ i', o' = (.var i', 1)) ∨ (∃ (i i' : ℕ) (v : Fin d), o.1 = .var i ∧ o'.1 = .var i' ∧ y[i]? = some v ∧ y'[i']? = some v ∧
    o'.2 = o.2) ∨ ∃ (i i' : ℕ), o.1 = .turn i ∧ o'.1 = .turn i' ∧ o'.2 = o.2

theorem OCorr.through {y y' : List (Fin d)} {o o' : FOrig} (h : OCorr y y' o o') (A B : List FOrig) :
    OCorr y y' (FOrig.through A o) (FOrig.through B o') := by
  obtain ⟨o, π⟩ := o
  obtain ⟨o', π'⟩ := o'
  rcases h with h | ⟨i, i', v, h1, h2, h3, h4, h5⟩ | ⟨i, i', h1, h2, h3⟩
  · obtain ⟨h, i', h'⟩ := h
    simp only at h; subst h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact Or.inl ⟨rfl, _, rfl⟩
  · simp only at h1 h2 h5; subst h1 h2 h5
    exact Or.inr (Or.inl ⟨i, i', v, rfl, rfl, h3, h4, rfl⟩)
  · simp only at h1 h2 h3; subst h1 h2 h3
    exact Or.inr (Or.inr ⟨i, i', rfl, rfl, rfl⟩)

theorem OCorr.move {y y' : List (Fin d)} {o o' : FOrig} (h : OCorr y y' o o') (M M' : ℕ → Equiv.Perm ℕ) :
    OCorr y y' (FOrig.move M o) (FOrig.move M' o') := by
  obtain ⟨o, π⟩ := o
  obtain ⟨o', π'⟩ := o'
  rcases h with h | ⟨i, i', v, h1, h2, h3, h4, h5⟩ | ⟨i, i', h1, h2, h3⟩
  · obtain ⟨h, i', h'⟩ := h
    simp only at h; subst h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact Or.inl ⟨rfl, _, rfl⟩
  · simp only at h1 h2 h5; subst h1 h2 h5
    exact Or.inr (Or.inl ⟨i, i', v, rfl, rfl, h3, h4, rfl⟩)
  · simp only at h1 h2 h3; subst h1 h2 h3
    exact Or.inr (Or.inr ⟨i, i', rfl, rfl, rfl⟩)

theorem OCorr.shiftInp {y y' : List (Fin d)} {o o' : FOrig} (h : OCorr y y' o o') (n n' : ℕ) :
    OCorr y y' (FOrig.shiftInp n o) (FOrig.shiftInp n' o') := by
  obtain ⟨o, π⟩ := o
  obtain ⟨o', π'⟩ := o'
  rcases h with h | ⟨i, i', v, h1, h2, h3, h4, h5⟩ | ⟨i, i', h1, h2, h3⟩
  · obtain ⟨h, i', h'⟩ := h
    simp only at h; subst h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact Or.inl ⟨rfl, _, rfl⟩
  · simp only at h1 h2 h5; subst h1 h2 h5
    exact Or.inr (Or.inl ⟨i, i', v, rfl, rfl, h3, h4, rfl⟩)
  · simp only at h1 h2 h3; subst h1 h2 h3
    exact Or.inr (Or.inr ⟨i, i', rfl, rfl, rfl⟩)

/-- **Shifted origins correspond** at tuples whose variables from the shifts are those of the tuples. -/
theorem OCorr.shiftVT {y y' z z' : List (Fin d)} {o o' : FOrig} (h : OCorr y y' o o') (a tb a' tb' : ℕ)
    (hz : ∀ i v, y[i]? = some v → z[a + i]? = some v) (hz' : ∀ i v, y'[i]? = some v → z'[a' + i]? = some v) :
    OCorr z z' (FOrig.shiftVT a tb o) (FOrig.shiftVT a' tb' o') := by
  obtain ⟨o, π⟩ := o
  obtain ⟨o', π'⟩ := o'
  rcases h with h | ⟨i, i', v, h1, h2, h3, h4, h5⟩ | ⟨i, i', h1, h2, h3⟩
  · obtain ⟨h, i', h'⟩ := h
    simp only at h; subst h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact Or.inl ⟨rfl, _, rfl⟩
  · simp only at h1 h2 h5; subst h1 h2 h5
    exact Or.inr (Or.inl ⟨a + i, a' + i', v, rfl, rfl, hz i v h3, hz' i' v h4, rfl⟩)
  · simp only at h1 h2 h3; subst h1 h2 h3
    exact Or.inr (Or.inr ⟨tb + i, tb' + i', rfl, rfl, rfl⟩)

theorem getElem?_sub_shift (y : List (Fin d)) (a n i : ℕ) (v : Fin d) (h : ((y.drop a).take n)[i]? = some v) :
    y[a + i]? = some v := by
  rw [List.getElem?_take] at h
  split_ifs at h with hi
  rwa [List.getElem?_drop] at h

end Corr

end SymPlGH.Paper.Section14Record
