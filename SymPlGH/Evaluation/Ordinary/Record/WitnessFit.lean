module

public import SymPlGH.Evaluation.Ordinary.Record.WitnessCompiledProgram
public import SymPlGH.Algorithm.BlockProductFrameProgram
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerBridge

/-!
# One tag per reader

When the layers of the compiled groups run from `[A]` to the empty word
(`compiledGroupsOf_run_of_correct`), the compiled expression has
one tag per reader layer (`tagCount_compiledExpr`), and the reader kinds list one entry per reader
layer (`length_readerKinds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement SymPlGH.Geometry

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W)

/-! ## The layers fit -/

/-! ## One tag per reader -/

/-- Casting does not change the tag count. -/
theorem tagCount_castExpr {u u' v v' : List (Fin T.letters)} (hu : u = u') (hv : v = v')
    (e : Expr T.signature u v) : tagCount (castExpr hu hv e) = tagCount e := by
  subst hu; subst hv; rfl

/-- The tag count of an operation expression is one for a read and zero for a role. -/
theorem tagCount_opExpr (op : LayerOp N W) :
    tagCount (opExpr ρ op) = match op with | .read _ => 1 | .role _ => 0 := by
  cases op with
  | read a => rfl
  | role k => exact tagCount_castExpr (T := T) _ _ _

/-- The tag count of a layer expression is that of its operation. -/
theorem tagCount_layerExpr (l r : List (CompiledLetter N)) (op : LayerOp N W) :
    tagCount (layerExpr ρ l r op) = tagCount (opExpr ρ op) := by
  unfold layerExpr
  rw [tagCount_castExpr]
  simp [tagCount]

/-- The tag count of the built expression is the number of reads among the layers. -/
theorem tagCount_foldl (w₀ : List (CompiledLetter N)) : ∀ (Ls : List (Layer N W)) (w : List (CompiledLetter N))
    (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter)) (w' : List (CompiledLetter N))
    (e' : Expr T.signature (w₀.map ρ.letter) (w'.map ρ.letter)),
    Ls.foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩ → tagCount e' = tagCount e + readCount Ls
  | [], w, e, w', e', h => by
    simp only [List.foldl_nil, Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [eq_of_heq h.symm]; rfl
  | ℓ :: Ls, w, e, w', e', h => by
    simp only [List.foldl_cons, buildStep] at h
    split_ifs at h with hf
    · rw [tagCount_foldl w₀ Ls _ _ w' e' h]
      simp only [tagCount]
      erw [tagCount_castExpr, tagCount_layerExpr]
      obtain ⟨pos, op⟩ := ℓ
      rw [tagCount_opExpr]
      cases op with
      | read a => simp only [readCount]; omega
      | role k => simp [readCount]
    · exfalso
      clear hf
      induction Ls with
      | nil => simp at h
      | cons _ _ ih => exact ih (by simpa [buildStep] using h)

/-- **The compiled expression has one tag per reader layer** when its layers fit. -/
theorem tagCount_compiledExpr (groups : List (Group N W))
    (hfit : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) :
    tagCount (compiledExpr ρ groups) = readCount (groups.flatMap (Group.layers ρ.words)) := by
  obtain ⟨e, he⟩ := buildLayers_of_run ρ [CompiledLetter.even] [] _ hfit
  have hrest : compiledRest ρ groups = castExpr (ρ.output_eq .root).symm rfl e := by
    unfold compiledRest; rw [he]
  have h := tagCount_foldl ρ [CompiledLetter.even] _ [CompiledLetter.even] (Expr.id _) [] e he
  unfold compiledExpr
  rw [hrest]
  simp only [tagCount, rootExpr]
  erw [tagCount_castExpr, tagCount_castExpr, h]
  simp [tagCount]

variable {R M : ℕ} [NeZero R] [NeZero M] (roleCode : CompiledRole N W ≃ Fin M) (readerKind : Fin T.letters → Fin R)

end SymPlGH.Evaluation.Ordinary.TypedRecord
