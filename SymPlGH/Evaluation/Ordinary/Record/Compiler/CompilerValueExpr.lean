module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueTotal

/-!
# The value of the compiled expression

See Section 17. The value of the compiled expression is the root state `Σ_C e_C`
carried through the layers of its groups (`value_compiledExpr_of_run`). For a nonempty valid walk
with collected blocks it is `Σ_x coefAt m x · capFactor (doneAt m) caps (doneCls m x)`
(`value_compiledExprOf_cfg`); for the single vertex and for failed collection the expression is
the root followed by the counit, of value `n` (`value_compiledExprOf_counit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record SymPlGH.Geometry
open PlanarCounting.Statement
open scoped Matrix

variable {N : ℕ} {W : Type}
  {L : ExactFieldPresentation} {T : TypedRecordTables L} {ρ : CompiledRoles T N W}
  {𝕜 : Type} [CommRing 𝕜] {dim : Fin T.letters → ℕ} {n : ℕ} (cc : ClassCoords ρ (𝕜 := 𝕜) dim n)
  (mat : ∀ k, Matrix (WordIdx dim (T.signature.output k)) (WordIdx dim (T.signature.input k)) 𝕜)

/-- The value is invariant under double casting. -/
theorem value_castExpr_castExpr {a b c d e f : List (Fin T.letters)} (h1 : a = b) (h2 : c = d)
    (h3 : b = e) (h4 : d = f) (h5 : a = e) (h6 : c = f) (x : Expr T.signature a c) :
    Expr.value dim mat (castExpr h3 h4 (castExpr h1 h2 x)) = Expr.value dim mat (castExpr h5 h6 x) := by
  subst h1 h2 h3 h4; rfl

/-- The value of a composite with a cast expression. -/
theorem value_comp_castExpr {u v : List (Fin T.letters)} (hu : v = u) (r : Expr T.signature [] v)
    (e : Expr T.signature u []) :
    Expr.value dim mat (Expr.comp r (castExpr hu.symm rfl e)) () () =
      (Expr.value dim mat e *ᵥ (Expr.value dim mat (castExpr rfl hu r) *ᵥ fun _ => 1)) () := by
  subst hu
  simp [castExpr, Expr.value, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- The root state: the coupon of the root. -/
theorem rootExpr_value :
    Expr.value dim mat (castExpr (v' := [CompiledLetter.even].map ρ.letter) rfl (ρ.output_eq .root)
      (rootExpr ρ)) = roleValue mat (W := W) CompiledRole.root := by
  unfold rootExpr roleValue
  simp only [opExpr]
  exact value_castExpr_castExpr mat _ _ _ _ _ _ _

variable {U : Fin n → Fin n → 𝕜} {wt : LineLetter N → Fin n → 𝕜} (hlaws : RoleLaws cc mat U wt)
include hlaws

/-- **The value of a compiled expression** whose groups are built from `[A]` to the empty word is
the root state carried through the layers. -/
theorem value_compiledExpr_of_run (groups : List (Group N W))
    (e : Expr T.signature ([CompiledLetter.even].map ρ.letter) ([].map ρ.letter))
    (hb : buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], e⟩)
    (y : WordIdx dim ([].map ρ.letter) → 𝕜)
    (hrun : runVec mat [CompiledLetter.even]
        (vecOf cc [CompiledLetter.even] (fun C : Fin n => ((1 : 𝕜), [C]))
          ([CompiledLetter.even].map ρ.letter))
        (groups.flatMap (Group.layers ρ.words)) = some ⟨[], y⟩) :
    Expr.value dim mat (compiledExpr ρ groups) () () = y () := by
  have hrest : compiledRest ρ groups = castExpr (ρ.output_eq .root).symm rfl e := by
    unfold compiledRest; rw [hb]
  unfold compiledExpr
  rw [hrest]
  have hx : (∑ C : Fin n, wv cc [CompiledLetter.even] [C]) =
      vecOf cc [CompiledLetter.even] (fun C : Fin n => ((1 : 𝕜), [C]))
        ([CompiledLetter.even].map ρ.letter) := by
    funext i; simp [vecOf, Finset.sum_apply]
  have h2 : Expr.value dim mat (castExpr (v' := [CompiledLetter.even].map ρ.letter) rfl
      (ρ.output_eq .root) (rootExpr ρ)) *ᵥ (fun _ => 1) =
      vecOf cc [CompiledLetter.even] (fun C : Fin n => ((1 : 𝕜), [C]))
        ([CompiledLetter.even].map ρ.letter) := by
    rw [rootExpr_value mat]; exact hlaws.root.trans hx
  refine (value_comp_castExpr mat (u := [CompiledLetter.even].map ρ.letter) (ρ.output_eq .root)
    (rootExpr ρ) e).trans ?_
  rw [h2]
  have hb' := runVec_of_build mat [CompiledLetter.even]
    (vecOf cc [CompiledLetter.even] (fun C : Fin n => ((1 : 𝕜), [C])) ([CompiledLetter.even].map ρ.letter))
    _ _ (Expr.id _) _ hb
  rw [value_id, Matrix.one_mulVec, hrun] at hb'
  have := (Sigma.mk.inj_iff.mp (Option.some.inj hb')).2
  rw [eq_of_heq this]

variable (hN : 0 < N) (c₀ : Fin n) (collect : List (LineLetter N) → Option (List W))

/-- **The value of the compiled expression of a nonempty walk with collected blocks.** -/
theorem value_compiledExprOf_cfg (code : PlaneTreeCode) (hv : ValidWalk code.2.1)
    (hl : LegsPaired code.2.1) (hcaps : CapsClose (doneAt code.2.1 code.2.1.length) code.2.2)
    (hne : code.2.1 ≠ []) (blocks : List W)
    (hcol : collect (consumedLines hN code.2.1) = some blocks)
    (hperm : (blocks.flatMap ρ.words).Perm (consumedLines hN code.2.1)) :
    Expr.value dim mat (compiledExprOf ρ hN collect code) () () =
      ∑ x : Cfg code.2.1 n, coefAt c₀ hN U wt code.2.1.length x *
        capFactor c₀ (doneAt code.2.1 code.2.1.length) code.2.2 (doneCls c₀ code.2.1.length x) := by
  have hm : 0 < code.2.1.length := List.length_pos_iff.mpr hne
  have hg : compiledGroupsOf hN ρ.words collect code =
      compiledGroups hN code.2.1 ρ.words code.2.2 blocks := by
    unfold compiledGroupsOf; simp [hne, hcol]
  unfold compiledExprOf
  rw [hg]
  obtain ⟨e, he⟩ := buildLayers_of_run ρ [CompiledLetter.even] [] _
    (compiledGroups_run ρ.words hN hv hl hm _ _ hperm hcaps)
  rw [value_compiledExpr_of_run cc mat hlaws _ e he _
    (runVec_compiledGroups cc mat hN c₀ hlaws hv hl hm code.2.2 blocks hperm hcaps)]
  simp [vecOf, wordVec]

/-- **The value of the root followed by the counit** is the number of classes. -/
theorem value_compiledExprOf_counit (code : PlaneTreeCode)
    (h : code.2.1 = [] ∨ collect (consumedLines hN code.2.1) = none) :
    Expr.value dim mat (compiledExprOf ρ hN collect code) () () = (n : 𝕜) := by
  have hg : compiledGroupsOf hN ρ.words collect code = [Group.guarded 0 .counit] := by
    unfold compiledGroupsOf
    rcases h with h | h
    · simp [h]
    · split_ifs
      · rfl
      · simp [h]
  unfold compiledExprOf
  rw [hg]
  have hrun : runLayers ρ.words [CompiledLetter.even]
      ([Group.guarded (W := W) 0 .counit].flatMap (Group.layers ρ.words)) = some [] := by
    simpa [CompiledRole.input, CompiledRole.output] using
      run_guarded ρ.words [] [] (CompiledRole.counit (N := N) (W := W))
  obtain ⟨e, he⟩ := buildLayers_of_run ρ [CompiledLetter.even] [] _ hrun
  have key := runVec_guarded cc mat [] [] (CompiledRole.counit (N := N) (W := W))
    (fun _ : Fin n => (1 : 𝕜)) (fun _ => []) (fun C => [C]) (fun _ => []) (fun _ => rfl)
    (fun _ => rfl) (fun _ (_ : Unit) => ((1 : 𝕜), [])) (fun _ _ => rfl)
    (fun C => (hlaws.counit C).trans (funext fun i => by simp [vecOf]; rfl))
  rw [value_compiledExpr_of_run cc mat hlaws _ e he _ key]
  simp only [vecOf, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, mul_one]
  show ∑ _ : Fin n, (1 : 𝕜) * 1 = n
  simp

end SymPlGH.Evaluation.Ordinary.TypedRecord
