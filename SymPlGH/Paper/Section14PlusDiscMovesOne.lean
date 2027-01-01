module

public import SymPlGH.Paper.Section14PlusDiscTotalSim
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripSegments

/-!
# Parts whose occurrences carry the label one move no letter (Section 14.10, Lemma 14.47)

An expression all of whose occurrences read the label `1` at a tuple of its variables (`LabelsOne`, in particular an
expression without occurrences: identities, cups, caps, tables, readers) has the top label `1` at every right lift
(`topCL_eq_one_of_labelsOne`). A letter entering such an expression, or the first arm of a tensor product whose second
arm is such an expression, is moved by no move (`movesPerm_srcMoves_of_labelsOne`): the moves of a band into the second
arm of a composite are read off the top labels of the second arms of the tensor products the letter enters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} (code : RT.Perms ↪ Fin d)

/-- **Every occurrence of an expression reads the label `1`** at the tuple `z` of its variables. -/
def LabelsOne : CExpr R₀.signature → List (Fin d) → Prop
  | .occ _, z => ((z.head?).bind (Expr.decodePerm code)).getD 1 = 1
  | .comp f g, z => LabelsOne f (z.take (nVars f)) ∧ LabelsOne g (z.drop (nVars f))
  | .tensor f g, z => LabelsOne f (z.take (nVars f)) ∧ LabelsOne g (z.drop (nVars f))
  | _, _ => True

variable {code} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}

/-- **The top label of an expression whose occurrences read `1` is `1`.** -/
theorem topCL_eq_one_of_labelsOne (hact : ∀ t, act t 1 = 1) :
    ∀ (c : CExpr R₀.signature) (z : List (Fin d)) (ρ : H), LabelsOne code c z →
      topCL code act inProgram outP c z ρ = 1
  | .occ _, z, ρ, h => h
  | .comp f g, z, ρ, h => by
      simp only [topCL, topCL_eq_one_of_labelsOne hact f _ ρ h.1, topCL_eq_one_of_labelsOne hact g _ ρ h.2, hact,
        mul_one]
  | .tensor f g, z, ρ, h => by
      simp only [topCL, topCL_eq_one_of_labelsOne hact f _ _ h.1, topCL_eq_one_of_labelsOne hact g _ ρ h.2, hact,
        mul_one]
  | .read _, _, _, _ => rfl
  | .select _, _, _, _ => rfl
  | .identity _, _, _, _ => rfl
  | .cup _, _, _, _ => rfl
  | .cap _, _, _, _ => rfl
  | .table _ _ _, _, _, _ => rfl

/-- The segments of the two arms, read off the segment of a tensor product or composite. -/
theorem labelsOne_arms {f g : CExpr R₀.signature} {y : List (Fin d)} {vb : ℕ}
    (h : LabelsOne code f (((y.drop vb).take (nVars f + nVars g)).take (nVars f)) ∧
      LabelsOne code g (((y.drop vb).take (nVars f + nVars g)).drop (nVars f))) :
    LabelsOne code f ((y.drop vb).take (nVars f)) ∧ LabelsOne code g ((y.drop (vb + nVars f)).take (nVars g)) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rwa [List.take_take, Nat.min_eq_left (by omega)] at h1
  · rw [List.drop_take, Nat.add_sub_cancel_left, List.drop_drop] at h2
    convert h2 using 3

variable {X : CompressedExpansion R₀.signature} {ws : WordProgram}

/-- **The moves of a letter entering an expression whose occurrences read `1` are all by `1`.** -/
theorem srcMoves_fst_of_labelsOne (hact : ∀ t, act t 1 = 1) :
    ∀ (ρ : H) (c : CExpr R₀.signature) (vb : ℕ) (y : List (Fin d)) (j : ℕ),
      LabelsOne code c ((y.drop vb).take (nVars c)) →
      ∀ m ∈ srcMoves T code act inProgram outP X ws ρ c vb y j, m.1 = 1
  | ρ, .comp f g, vb, y, j, h => by
      have h' := labelsOne_arms (code := code) (vb := vb) (y := y) (f := f) (g := g) (by rw [show nVars (CExpr.comp f g) = nVars f + nVars g by simp [nVars, CExpr.varKinds]] at h; exact h)
      exact srcMoves_fst_of_labelsOne hact ρ f vb y j h'.1
  | ρ, .tensor f g, vb, y, j, h => by
      have h' := labelsOne_arms (code := code) (vb := vb) (y := y) (f := f) (g := g) (by rw [show nVars (CExpr.tensor f g) = nVars f + nVars g by simp [nVars, CExpr.varKinds]] at h; exact h)
      intro m hm
      simp only [srcMoves] at hm
      split_ifs at hm with hj
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact topCL_eq_one_of_labelsOne hact g _ ρ h'.2
        · exact srcMoves_fst_of_labelsOne hact _ f vb y j h'.1 m hm
      · have hg : LabelsOne code g (((y.drop (vb + nVars f))).take (nVars g)) := h'.2
        exact srcMoves_fst_of_labelsOne hact ρ g (vb + nVars f) y (j - inLen ws f) hg m hm
  | _, .occ _, _, _, _, _ => by simp [srcMoves]
  | _, .read _, _, _, _, _ => by simp [srcMoves]
  | _, .select _, _, _, _, _ => by simp [srcMoves]
  | _, .identity _, _, _, _, _ => by simp [srcMoves]
  | _, .cup _, _, _, _, _ => by simp [srcMoves]
  | _, .cap _, _, _, _, _ => by simp [srcMoves]
  | _, .table _ _ _, _, _, _, _ => by simp [srcMoves]

/-- **A list of moves all by `1` moves nothing.** -/
theorem movesPerm_of_fst_one : ∀ (l : List (RT.Perms × Option (Fin RT.letters))), (∀ m ∈ l, m.1 = 1) →
    movesPerm l = 1
  | [], _ => rfl
  | m :: l, h => by
      have h1 := h m List.mem_cons_self
      rw [movesPerm, movesPerm_of_fst_one l (fun m' hm' => h m' (List.mem_cons_of_mem _ hm')), one_mul]
      obtain ⟨g, o⟩ := m
      simp only at h1
      subst h1
      cases o with
      | none => rfl
      | some a =>
          ext v
          change RT.moveAt 1 a v = v
          unfold RecordDatum.moveAt
          split_ifs <;> simp

/-- **A letter entering an expression whose occurrences read `1` is moved by no move.** -/
theorem movesPerm_srcMoves_of_labelsOne (hact : ∀ t, act t 1 = 1) (ρ : H) (c : CExpr R₀.signature) (vb : ℕ)
    (y : List (Fin d)) (j : ℕ) (h : LabelsOne code c ((y.drop vb).take (nVars c))) :
    movesPerm (srcMoves T code act inProgram outP X ws ρ c vb y j) = 1 :=
  movesPerm_of_fst_one _ (srcMoves_fst_of_labelsOne hact ρ c vb y j h)

/-- **A band into the second arm of a composite whose occurrences read `1` moves nothing**: at a composite `f ; g`
placed in `c` (`PosAtL`), the move of the band at the place `k` is `1`. -/
theorem stepPerm_band_of_labelsOne (hact : ∀ t, act t 1 = 1) {ρ : H} {c f g : CExpr R₀.signature} {o i vb : ℕ}
    {ρd : H} (h : PosAtL outP ρ c (.comp f g) o i vb ρd) (y : List (Fin d)) (k : ℕ)
    (hg : LabelsOne code g ((y.drop (vb + nVars f)).take (nVars g))) (dir : Bool) :
    stepPerm T code act inProgram outP X ws ρ c y (.band i k) dir = 1 := by
  have hb : bandMoves T code act inProgram outP X ws ρ c y (i + 0) k =
      srcMoves T code act inProgram outP X ws ρd g (vb + nVars f) y k :=
    bandMoves_posAtL h y (m := fun k => srcMoves T code act inProgram outP X ws ρd g (vb + nVars f) y k)
      (by simp [compMoves]) k
  have h1 : movesPerm (stepMoves T code act inProgram outP X ws ρ c y (.band i k)) = 1 := by
    change movesPerm (bandMoves T code act inProgram outP X ws ρ c y i k) = 1
    rw [show i = i + 0 from rfl, hb]
    exact movesPerm_srcMoves_of_labelsOne hact ρd g (vb + nVars f) y k hg
  unfold stepPerm
  cases dir <;> simp [h1]

end SymPlGH.Paper.Section14Record
