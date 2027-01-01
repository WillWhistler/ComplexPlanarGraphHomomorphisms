module

public import SymPlGH.Even.Direct.Elim.ElimFrameTyping
public import SymPlGH.Even.Direct.TerminalOwnerValues
public import SymPlGH.Even.Direct.NodeDecoMembers
public import SymPlGH.Even.Direct.Replay.ReplayDecoDerived

/-!
# The members of an owner read only the variables of its recipe

See Section 12.

The factors of the steps of a strand through a recipe are top labels of its subexpressions at their variable offsets
(`varsBelow_srcMult`, `varsBelow_joinFactor`), so the value of an end carried along its strand from an anchor of no
variable reads only the variables of the recipe (`varsBelow_ownerVal`). The members a recipe threads to its target
from members and creators reading only those variables read only them as well (`varsBelow_memOut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

open SymPlGH.Record.Direct.AccTerm (VarsBelow)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Walk

variable {α : Type} (fac : Bool → α → AccTerm) (P : Bool → α → Option α)

/-- **A value carried along a walk reads only the variables its start and its factors read.** -/
theorem varsBelow_walkVal {n : ℕ} (hfac : ∀ u a, VarsBelow n (fac u a)) (s : α × Bool) {v₀ : AccTerm}
    (h₀ : VarsBelow n v₀) : ∀ k, VarsBelow n (walkVal fac P s v₀ k)
  | 0 => h₀
  | k + 1 => by
      unfold walkVal
      split
      · exact ⟨hfac _ _, varsBelow_walkVal hfac s h₀ k⟩
      · exact varsBelow_walkVal hfac s h₀ k

end Walk

section Factors

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (ws0 : WordProgram) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The multipliers of the source of a recipe read only its variables** past the offset. -/
theorem varsBelow_srcMult : ∀ (r : Recipe) (offV k : ℕ),
    VarsBelow (offV + nVars (recipeC NT ws ra cutsAt r)) (srcMult NT ws ra cutsAt segs r offV k)
  | .coupon _ _ _, _, _ => trivial
  | .identity _, _, _ => trivial
  | .cup _, _, _ => trivial
  | .cap _, _, _ => trivial
  | .comp f g, offV, k => by
      have hb : offV + nVars (recipeC NT ws ra cutsAt f) ≤ offV + nVars (recipeC NT ws ra cutsAt (.comp f g)) := by
        rw [nVars_recipeC_comp]; omega
      exact AccTerm.VarsBelow.mono hb _ (varsBelow_srcMult f offV k)
  | .tensor f g, offV, k => by
      have hb : offV + nVars (recipeC NT ws ra cutsAt f) + nVars (recipeC NT ws ra cutsAt g) =
          offV + nVars (recipeC NT ws ra cutsAt (.tensor f g)) := by
        rw [nVars_recipeC_tensor]; omega
      simp only [srcMult]
      split_ifs
      · exact ⟨AccTerm.VarsBelow.mono (by omega) _ (varsBelow_srcMult f offV k),
          AccTerm.VarsBelow.mono hb.le _ (AccTerm.varsBelow_rootTerm _ _)⟩
      · exact AccTerm.VarsBelow.mono hb.le _ (varsBelow_srcMult g _ _)

/-- **The factor of a join of a recipe reads only its variables** past the offset. -/
theorem varsBelow_joinFactor : ∀ (r : Recipe) (offV : ℕ) (e : (ℕ × ℕ) × Bool),
    VarsBelow (offV + nVars (recipeC NT ws ra cutsAt r)) (joinFactor NT ws ra cutsAt segs ws0 listOne tsrc r offV e)
  | .coupon _ _ _, _, _ => trivial
  | .identity _, _, _ => trivial
  | .cup _, _, _ => trivial
  | .cap _, _, _ => trivial
  | .comp f g, offV, e => by
      have hb : offV + nVars (recipeC NT ws ra cutsAt f) + nVars (recipeC NT ws ra cutsAt g) =
          offV + nVars (recipeC NT ws ra cutsAt (.comp f g)) := by
        rw [nVars_recipeC_comp]; omega
      simp only [joinFactor]
      split_ifs
      · exact AccTerm.VarsBelow.mono (by omega) _ (varsBelow_joinFactor f offV e)
      · exact AccTerm.VarsBelow.mono hb.le _ (varsBelow_joinFactor g _ e)
      · exact AccTerm.VarsBelow.mono hb.le _ (varsBelow_srcMult NT ws ra cutsAt segs g _ _)
      · exact AccTerm.VarsBelow.mono hb.le _ (varsBelow_srcMult NT ws ra cutsAt segs g _ _)
  | .tensor f g, offV, e => by
      have hb : offV + nVars (recipeC NT ws ra cutsAt f) + nVars (recipeC NT ws ra cutsAt g) =
          offV + nVars (recipeC NT ws ra cutsAt (.tensor f g)) := by
        rw [nVars_recipeC_tensor]; omega
      simp only [joinFactor]
      split_ifs
      · exact AccTerm.VarsBelow.mono (by omega) _ (varsBelow_joinFactor f offV e)
      · exact AccTerm.VarsBelow.mono hb.le _ (varsBelow_joinFactor g _ e)

end Factors

section Owner

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (NT : NodeTables R.signature)
  (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  (p : MacroState)

/-- **The value of an end of an owner recipe reads only the variables of the recipe** when its anchor values read
none beyond them. -/
theorem varsBelow_ownerVal {anchorVal : (ℕ × ℕ) × Bool → AccTerm} (v : MacroVertex) (r : Recipe)
    (h₀ : ∀ a, VarsBelow (nVars (recipeC NT ws ra cutsAt r)) (anchorVal a)) (e : (ℕ × ℕ) × Bool) :
    VarsBelow (nVars (recipeC NT ws ra cutsAt r))
      (ownerVal listOne tsrc rail NT ws ra cutsAt segs p anchorVal v r e) := by
  unfold ownerVal Expr.endVal
  refine varsBelow_walkVal _ _ (fun u a => ?_) _ (h₀ _) _
  unfold ownerFac
  split_ifs
  · trivial
  · simpa using varsBelow_joinFactor NT ws ra cutsAt segs p.1.1 listOne tsrc r 0 a

end Owner

section Threads

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)

/-- **The members a recipe threads to its target read only the variables** below `n` read by its source members and
its creators, when its variables past the offset lie below `n`. -/
theorem varsBelow_memOut {n : ℕ} (hcw : ∀ k, ∀ m ∈ cw k, VarsBelow n m) (hcv : ∀ k, ∀ m ∈ cv k, VarsBelow n m) :
    ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm), offV + nVars (recipeC NT ws ra cutsAt r) ≤ n →
      (∀ m ∈ ms, VarsBelow n m) → ∀ m ∈ memOut NT ws ra cutsAt segs cw cv r offW offV ms, VarsBelow n m
  | .coupon l s t, offW, offV, ms, _, hms, m, hm => by
      simp only [memOut] at hm
      split_ifs at hm
      · exact hcw _ m hm
      · split at hm
        · exact hcv _ m hm
        · exact hms m hm
  | .identity _, _, _, ms, _, hms, m, hm => hms m hm
  | .cup _, offW, _, _, _, _, m, hm => by
      simp only [memOut, List.mem_append, List.mem_reverse] at hm
      rcases hm with hm | hm <;> exact hcw _ m hm
  | .cap _, _, _, _, _, _, m, hm => by simp [memOut] at hm
  | .comp f g, offW, offV, ms, hn, hms, m, hm => by
      rw [nVars_recipeC_comp] at hn
      exact varsBelow_memOut hcw hcv g _ _ _ (by omega) (varsBelow_memOut hcw hcv f offW offV ms (by omega) hms) m hm
  | .tensor f g, offW, offV, ms, hn, hms, m, hm => by
      rw [nVars_recipeC_tensor] at hn
      simp only [memOut, List.mem_append] at hm
      rcases hm with hm | hm
      · refine varsBelow_memOut hcw hcv f offW offV _ (by omega) (fun m' hm' => ?_) m hm
        simp only [armIn, List.mem_map] at hm'
        obtain ⟨m₀, hm₀, rfl⟩ := hm'
        exact ⟨AccTerm.VarsBelow.mono (by simp only [nVars] at hn ⊢; omega) _ (AccTerm.varsBelow_rootTerm _ _),
          hms m₀ (List.mem_of_mem_take hm₀)⟩
      · exact varsBelow_memOut hcw hcv g _ _ _ (by omega) (fun m' hm' => hms m' (List.mem_of_mem_drop hm')) m hm

/-- **The creators of the word nodes of a recipe read only the variables its decorations read.** -/
theorem varsBelow_cwAt {n : ℕ} {mem : ℕ × Bool × Bool × ℕ → AccTerm} (hmem : ∀ s, VarsBelow n (mem s)) :
    ∀ (r : Recipe) (offW k : ℕ), ∀ m ∈ cwAt NT ws ra cutsAt segs mem r offW k, VarsBelow n m
  | .coupon l s t, offW, k, m, hm => by
      simp only [cwAt] at hm
      split_ifs at hm
      · obtain ⟨s', -, rfl⟩ := List.mem_map.mp hm
        exact hmem s'
      · simp at hm
  | .identity _, _, _, m, hm => by simp [cwAt] at hm
  | .cup w, offW, k, m, hm => by
      simp only [cwAt] at hm
      split_ifs at hm
      · obtain ⟨s', -, rfl⟩ := List.mem_map.mp hm
        exact hmem s'
      · simp at hm
  | .cap _, _, _, m, hm => by simp [cwAt] at hm
  | .comp f g, offW, k, m, hm => by
      simp only [cwAt] at hm
      split_ifs at hm
      · exact varsBelow_cwAt hmem f _ _ m hm
      · exact varsBelow_cwAt hmem g _ _ m hm
  | .tensor f g, offW, k, m, hm => by
      simp only [cwAt] at hm
      split_ifs at hm
      · exact varsBelow_cwAt hmem f _ _ m hm
      · exact varsBelow_cwAt hmem g _ _ m hm

/-- **The creators of the occurrence outputs of a recipe read only the variables its decorations read.** -/
theorem varsBelow_cvAt {n : ℕ} {mem : ℕ × Bool × Bool × ℕ → AccTerm} (hmem : ∀ s, VarsBelow n (mem s)) :
    ∀ (r : Recipe) (offV k : ℕ), ∀ m ∈ cvAt NT ws ra cutsAt segs mem r offV k, VarsBelow n m
  | .coupon l s t, offV, k, m, hm => by
      simp only [cvAt] at hm
      split_ifs at hm
      · obtain ⟨s', -, rfl⟩ := List.mem_map.mp hm
        exact hmem s'
      · simp at hm
  | .identity _, _, _, m, hm => by simp [cvAt] at hm
  | .cup _, _, _, m, hm => by simp [cvAt] at hm
  | .cap _, _, _, m, hm => by simp [cvAt] at hm
  | .comp f g, offV, k, m, hm => by
      simp only [cvAt] at hm
      split_ifs at hm
      · exact varsBelow_cvAt hmem f _ _ m hm
      · exact varsBelow_cvAt hmem g _ _ m hm
  | .tensor f g, offV, k, m, hm => by
      simp only [cvAt] at hm
      split_ifs at hm
      · exact varsBelow_cvAt hmem f _ _ m hm
      · exact varsBelow_cvAt hmem g _ _ m hm

end Threads

section Derived

variable (NT : NodeTables R.signature) (dd : MacroState → RecipeDatum)

/-- **The decoration of a leaving segment of an owner reads only the variables** below `n` read by the members of the
datum, when the variables of its recipe lie below `n`. -/
theorem varsBelow_derivedMem_owner (p : MacroState) (v : MacroVertex) {r : Recipe} (hr : v.1 = .inr r) {n : ℕ}
    (hn : nVars (recipeC NT (compressWords (derivedProg dd) wrapperAddr p) (derivedRa dd p) (derivedCutsAt dd p) r) ≤
      n)
    (hmem : ∀ s, VarsBelow n ((dd p).mem v s)) :
    ∀ s ∈ v.2.flatMap (portSegsAt (derivedSegs NT dd p) (wrapperAddr p)), s.2.2.1 = true →
      VarsBelow n (derivedMem NT dd p v s) := by
  intro s hs hdir
  unfold derivedMem
  simp only [hs, hdir, ↓reduceIte]
  rw [hr]
  simp only
  rw [List.getD_eq_getElem?_getD]
  unfold threaded
  rw [hr]
  simp only
  generalize hget : (memOut NT (compressWords (derivedProg dd) wrapperAddr p) (derivedRa dd p) (derivedCutsAt dd p)
    (recipeSegsOf dd p)
    (cwAt NT (compressWords (derivedProg dd) wrapperAddr p) (derivedRa dd p) (derivedCutsAt dd p)
      (recipeSegsOf dd p) ((dd p).mem v) r 0)
    (cvAt NT (compressWords (derivedProg dd) wrapperAddr p) (derivedRa dd p) (derivedCutsAt dd p)
      (recipeSegsOf dd p) ((dd p).mem v) r 0) r 0 0 [])[(v.2.flatMap (portSegsAt (derivedSegs NT dd p)
        (wrapperAddr p))).idxOf s]? = o
  cases o with
  | none => trivial
  | some m =>
      refine varsBelow_memOut NT _ _ _ _ _ _ (varsBelow_cwAt NT _ _ _ _ hmem r 0)
        (varsBelow_cvAt NT _ _ _ _ hmem r 0) r 0 0 [] (by omega) (by simp) m (List.mem_of_getElem? hget)

end Derived

end SymPlGH.Record.Direct
