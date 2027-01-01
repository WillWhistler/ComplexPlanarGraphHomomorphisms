module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntSizeBase

/-! # Counting bends and wraps before disc pruning -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {W A : Type}
variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
theorem sized_discParts {d : Disc Letter (Piece P)} {E : List GeomEntry} (h : FamSized d.family E) :
    (∀ Δ, (discParts d).disc = some Δ → FamSized Δ.family E) ∧
      (∀ b, (discParts d).body = some b → FamSized b.family (prefE [Step.tens_l] E)) := by
  refine ⟨fun Δ hΔ => ?_, fun b hb => ?_⟩
  · simp only [discParts, Option.some.injEq] at hΔ; subst hΔ; exact h
  · simp only [discParts, Option.some.injEq] at hb; subst hb
    simpa [Body.family, prefE] using famSized_prefE h [Step.tens_l]

theorem sized_compParts (na nb : NodeParts P) {E : List GeomEntry}
    (h : ∀ b, nb.body = some b → FamSized b.family E) :
    (∀ Δ, (compParts Cat r.program na nb).disc = some Δ → FamSized Δ.family (prefE [Step.compR] E)) ∧
      (∀ b, (compParts Cat r.program na nb).body = some b →
        FamSized b.family (prefE [Step.tens_l] (prefE [Step.compR] E))) := by
  unfold compParts
  split
  · rename_i l b hl hb
    split_ifs
    · apply sized_discParts
      have hf : (Disc.local (l.src (plusKinds Cat r.program)) (some l) b).family =
          (Disc.local (l.src (plusKinds Cat r.program)) (some l) b, []) ::
            b.family.map fun e => (e.1, [Step.compR] ++ e.2) := by
        simp [Disc.family]
      rw [hf]
      exact famSized_cons_none rfl (famSized_prefE (h b hb) _)
    · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩


theorem strCount_wrapItems (ws : WordProgram) (l : List Item) (Δ : Disc Letter (Piece P)) :
    strCount (wrapItems Cat ws Δ l).family = strCount Δ.family + l.length := by
  induction l generalizing Δ with
  | nil => simp [wrapItems]
  | cons it l ih =>
    rw [wrapItems, ih]
    simp [Disc.family, strCount, Disc.str, List.countP_map, Function.comp_def]
    omega

end SymPlGH.Paper.Section14Composite
