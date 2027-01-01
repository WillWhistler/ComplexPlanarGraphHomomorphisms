module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueWalk

/-!
# The value of the compiled expression of a correct plane tree code

See Section 17. For a correct plane tree code (`PlaneTreeCorrectOn`, edges with two
legs each) whose lines are collected into blocks, the value of the compiled expression is the class
sum of its walk (`value_compiledExprOf_correct`); for the single vertex and for failed collection
it is the number of classes (`value_compiledExprOf_counit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record SymPlGH.Geometry
open PlanarCounting.Statement

variable {N : ℕ} {W : Type}
  {L : ExactFieldPresentation} {T : TypedRecordTables L} {ρ : CompiledRoles T N W}
  {𝕜 : Type} [CommRing 𝕜] {dim : Fin T.letters → ℕ} {n : ℕ} (cc : ClassCoords ρ (𝕜 := 𝕜) dim n)
  (mat : ∀ k, Matrix (WordIdx dim (T.signature.output k)) (WordIdx dim (T.signature.input k)) 𝕜)
  {U : Fin n → Fin n → 𝕜} {wt : LineLetter N → Fin n → 𝕜} (hlaws : RoleLaws cc mat U wt)
  (hN : 0 < N) (c₀ : Fin n) (collect : List (LineLetter N) → Option (List W))

include hlaws in
/-- **The value of the compiled expression of a correct plane tree code** with a nonempty walk
and collected lines is the class sum of the walk. -/
theorem value_compiledExprOf_correct {far : ℕ → VertexCode → Option VertexCode}
    {verts : List VertexCode} {edgeCount : ℕ} {edgeLegsOf : ℕ → List (ℕ × VertexCode)}
    {code : PlaneTreeCode} (hc : PlaneTreeCorrectOn far verts edgeCount edgeLegsOf code)
    (hlegs : ∀ e < edgeCount, (edgeLegsOf e).map Prod.fst = [e, e])
    (hcollect : ∀ occ bs, collect occ = some bs → (bs.flatMap ρ.words).Perm occ)
    (hne : code.2.1 ≠ []) (blocks : List W)
    (hcol : collect (consumedLines hN code.2.1) = some blocks) :
    Expr.value dim mat (compiledExprOf ρ hN collect code) () () =
      walkClassSum c₀ code.2.1 hN U wt := by
  have hv := validWalk_of_correct hc
  have hl := legsPaired_of_correct hc hlegs
  obtain ⟨st, hst, hmap⟩ := legs_of_correct hc
  rw [value_compiledExprOf_cfg cc mat hlaws hN c₀ collect code hv hl (capsClose_of_correct hc hlegs)
    hne blocks hcol (hcollect _ _ hcol)]
  exact cfgSum_eq_walkClassSum c₀ hv hl hN U wt (List.length_pos_iff.mpr hne) code.2.2 st.legs hmap
    (hc.caps st hst)

end SymPlGH.Evaluation.Ordinary.TypedRecord
