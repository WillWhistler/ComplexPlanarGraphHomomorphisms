module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerNoBlock
public import SymPlGH.Evaluation.Ordinary.Record.LineTables
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueTotal
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueExpr
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledParity

/-!
# The compiled expression with its lines created first

See Section 17. The compiled groups of a valid walk begin with the collected
blocks, which create the lines beside the strand of the root. So the value of the compiled
expression is a rest expression `e_R`, without block coupons, applied to the product of the created
lines with the root state `Σ_C e_C` (`value_compiledExpr_split`); for an even period every coupon
of the rest is a role of correct parity (an even weight at an even residue, an odd weight at an odd
residue).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record SymPlGH.Geometry
open PlanarCounting.Statement
open scoped Matrix

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  {ρ : CompiledRoles T N W}

/-- The layers of groups whose roles are not blocks and have correct parity. -/
theorem opOk_layers_parity {gs : List (Group N W)} (h : NoBlock gs)
    (hp : ∀ g ∈ gs, Palette.RoleParity g.role) :
    ∀ ℓ ∈ gs.flatMap (Group.layers ρ.words),
      OpOk (fun k => (∀ w, k ≠ .block w) ∧ Palette.RoleParity k) ℓ.op := by
  intro ℓ hℓ
  obtain ⟨g, hg, hℓ⟩ := List.mem_flatMap.mp hℓ
  cases g with
  | guarded p k =>
    simp only [Group.layers, List.mem_append, List.mem_map, List.mem_singleton] at hℓ
    rcases hℓ with (⟨_, _, rfl⟩ | rfl) | ⟨_, _, rfl⟩
    · trivial
    · exact ⟨h _ hg, hp _ hg⟩
    · trivial
  | plain p k =>
    simp only [Group.layers, List.mem_singleton] at hℓ
    subst hℓ
    exact ⟨h _ hg, hp _ hg⟩

variable {𝕜 : Type} [CommRing 𝕜] {dim : Fin T.letters → ℕ} {n : ℕ}
  (cc : ClassCoords ρ (𝕜 := 𝕜) dim n)
  (mat : ∀ k, Matrix (WordIdx dim (T.signature.output k)) (WordIdx dim (T.signature.input k)) 𝕜)
  {U : Fin n → Fin n → 𝕜} {wt : LineLetter N → Fin n → 𝕜}

/-- **The value of the compiled expression with its lines created first** (Lemma 17.9). -/
theorem value_compiledExpr_split (hlaws : RoleLaws cc mat U wt) (hN : 0 < N) (hNe : Even N)
    {steps : List WalkStep} (hv : ValidWalk steps) (hl : LegsPaired steps) (hm : 0 < steps.length)
    (caps : List ℕ) (blocks : List W)
    (hperm : (blocks.flatMap ρ.words).Perm (consumedLines hN steps))
    (hcaps : CapsClose (doneAt steps steps.length) caps) :
    ∃ eR : Expr T.signature
        (((blocks.flatMap ρ.words).map CompiledLetter.ofLine ++ [CompiledLetter.even]).map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter),
      eR.Uses (fun c => ∃ k, ((∀ w, k ≠ .block w) ∧ Palette.RoleParity k) ∧ ρ.coupon k = c) ∧
      Expr.value dim mat (compiledExpr ρ (compiledGroups hN steps ρ.words caps blocks)) () () =
        (Expr.value dim mat eR *ᵥ vecOf cc
          ((blocks.flatMap ρ.words).map CompiledLetter.ofLine ++ [CompiledLetter.even])
          (fun C : Fin n => ((1 : 𝕜), [C]))
          (((blocks.flatMap ρ.words).map CompiledLetter.ofLine ++ [CompiledLetter.even]).map ρ.letter)) () := by
  set w₁ := (blocks.flatMap ρ.words).map CompiledLetter.ofLine ++ [CompiledLetter.even] with hw₁
  have hrunAll := compiledGroups_run ρ.words hN hv hl hm caps blocks hperm hcaps
  -- the groups: blocks, then the rest
  set bG : List (Group N W) := blocks.zipIdx.map fun p =>
    Group.plain ((blocks.take p.2).flatMap ρ.words).length (.block p.1) with hbG
  have hsplit : ∃ rG : List (Group N W), compiledGroups hN steps ρ.words caps blocks = bG ++ rG ∧
      NoBlock rG := by
    unfold compiledGroups
    refine ⟨_, by rw [List.append_assoc, List.append_assoc], ?_⟩
    refine noBlock_append ?_ (noBlock_append ?_ (noBlock_capGroups _ _))
    · intro g hg w
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg
      simp [Group.role]
    · split_ifs
      · exact noBlock_centreEvent hN steps 0 0 true _ (noBlock_foldl hN steps _ _ (fun g hg => by simp at hg))
      · exact noBlock_foldl hN steps _ _ (fun g hg => by simp at hg)
  obtain ⟨rG, hgr, hnb⟩ := hsplit
  rw [hgr] at hrunAll ⊢
  rw [List.flatMap_append, runLayers_append, run_blocks ρ.words blocks, Option.bind_some] at hrunAll
  obtain ⟨eR, heR⟩ := buildLayers_of_run ρ w₁ [] _ hrunAll
  obtain ⟨e, he⟩ := buildLayers_of_run ρ [CompiledLetter.even] []
    ((bG ++ rG).flatMap (Group.layers ρ.words)) (by
    rw [List.flatMap_append, runLayers_append, run_blocks ρ.words blocks, Option.bind_some]
    exact hrunAll)
  refine ⟨eR, ?_, ?_⟩
  · have hpar : ∀ g ∈ rG, Palette.RoleParity g.role := fun g hg =>
      roleParity_compiledGroups hN hv hl hNe ρ.words caps blocks g
        (by rw [hgr]; exact List.mem_append_right _ hg)
    exact uses_buildLayers ρ (fun k => (∀ w, k ≠ .block w) ∧ Palette.RoleParity k) w₁ _ w₁
      (Expr.id _) ⟨[], eR⟩ trivial (opOk_layers_parity hnb hpar) heR
  · rw [value_compiledExpr_of_run cc mat hlaws _ e he]
    have hb := runVec_of_build mat w₁ (vecOf cc w₁ (fun C : Fin n => ((1 : 𝕜), [C])) (w₁.map ρ.letter))
      (rG.flatMap (Group.layers ρ.words)) w₁ (Expr.id _) ⟨[], eR⟩ heR
    rw [value_id, Matrix.one_mulVec] at hb
    rw [List.flatMap_append, runVec_append]
    rw [runVec_preserving_groups cc mat _ _ _ (by
        intro g hg
        obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg
        exact ⟨_, _, rfl, preserving_block cc mat hlaws p.1⟩) (run_blocks ρ.words blocks) _
        (fun C => rfl), Option.bind_some]
    exact hb

end SymPlGH.Evaluation.Ordinary.TypedRecord
