module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ProjectorFamily
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledForget
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelStepData

/-!
# The reader projectors on the prefixes of whole groups

At a fixed fibre label the projectors are $P_g,L_i,R_j$, and the product is the identity on the indicated corner
and zero elsewhere (Lemma 17.27); the prefixes start with the unit, the root is one step and each subsequent group one
step on consecutive letters (Lemma 17.26).

* A decorated expression depends only on the references at the counters of its coupons (`decorate_congr`), so a
  prefix of whole groups is decorated alike by the references of all the groups and by those of its own groups.
* The layers built on an expression keep its decorated atoms (`atoms_decorate_foldl_sub`), so **the atoms of a prefix
  of whole groups are atoms of the compiled expression** (`atoms_prefixExpr_sub`).
* **A prefix of whole groups through a guarded group absorbs the projectors of its readers**
  (`lvalB_prefixExpr_projector`): every guarded group carries the readers of its input ports just before its role and
  those of its output ports just after it, the plain roles carry the grade projectors of their sort wires from input
  to output, and the first guarded group reads the even letter of the root before any other reader, so the configured
  blocks evaluate on the open prefix as the blocks (the fold `groups_from_root`). For the family configured by the
  reader projectors this is `lvalB_prefixExpr_cfgFamily`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Matrix LabelProp Strand SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Ordinary
open scoped BigOperators

/-! ## Decorations on the counters of an expression -/

section Decorate

variable {n : ℕ} {S : CouponSignature n} (f : ℕ → TagRefs)

end Decorate

namespace Ribbon

section Prefix

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)

variable (f : ℕ → TagRefs)

/-- **The layers built on an expression keep its decorated atoms.** -/
theorem atoms_decorate_foldl_sub (w₀ : List (CompiledLetter N)) :
    ∀ (Ls : List (Layer N W)) (w : List (CompiledLetter N))
      (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter)) (w' : List (CompiledLetter N))
      (e' : Expr T.signature (w₀.map ρ.letter) (w'.map ρ.letter)) (i t : ℕ),
      Ls.foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩ →
      ∀ a ∈ PExpr.atoms (decorate f e i t), a ∈ PExpr.atoms (decorate f e' i t)
  | [], w, e, w', e', i, t, h, a, ha => by
    simp only [List.foldl_nil, Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [← eq_of_heq h]
    exact ha
  | ℓ :: Ls, w, e, w', e', i, t, h, a, ha => by
    simp only [List.foldl_cons, buildStep] at h
    split_ifs at h with hf
    · exact atoms_decorate_foldl_sub w₀ Ls _ _ w' e' i t h a (List.mem_append_left _ ha)
    · rw [foldl_none] at h
      exact absurd h (by simp)

/-- **The atoms of a prefix of whole groups are atoms of the compiled expression**, when the layers of all the groups
run from `[A]` to the empty word. -/
theorem atoms_prefixExpr_sub (groups : List (Group N W))
    (hfit : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) (j : ℕ)
    {w : List (CompiledLetter N)} (e : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩) :
    ∀ a ∈ PExpr.atoms (decorate (compiledRefs ρ cfg groups) (prefixExpr ρ e) 0 0), a ∈ compiledAtomsS ρ cfg groups := by
  intro a ha
  have hflat : groups.flatMap (Group.layers ρ.words) =
      (groups.take j).flatMap (Group.layers ρ.words) ++ (groups.drop j).flatMap (Group.layers ρ.words) := by
    conv_lhs => rw [← List.take_append_drop j groups]
    rw [List.flatMap_append]
  obtain ⟨e', he'⟩ := foldl_buildStep_of_run ρ [.even] _ [.even] (Expr.id _) [] hfit
  have hb' : buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], e'⟩ := he'
  have hrest : ((groups.drop j).flatMap (Group.layers ρ.words)).foldl (buildStep ρ [.even]) (some ⟨w, e⟩) =
      some ⟨[], e'⟩ := by
    have h := hb'
    unfold buildLayers at h hb
    rw [hflat, List.foldl_append, hb] at h
    exact h
  have hcR : couponCount (rootExpr ρ) = 1 := couponCount_castExpr _ _ _
  have htR : tagCount (rootExpr ρ) = 0 := tagCount_castExpr _ _ _
  have hP : ∀ {w₁ : List (CompiledLetter N)} (e₁ : Expr T.signature ([CompiledLetter.even].map ρ.letter)
      (w₁.map ρ.letter)), PExpr.atoms (decorate (compiledRefs ρ cfg groups) (prefixExpr ρ e₁) 0 0) =
      PExpr.atoms (decorate (compiledRefs ρ cfg groups) (rootExpr ρ) 0 0) ++
        PExpr.atoms (decorate (compiledRefs ρ cfg groups) e₁ 1 0) := by
    intro w₁ e₁
    show PExpr.atoms (decorate (compiledRefs ρ cfg groups) (rootExpr ρ) 0 0) ++
      PExpr.atoms (decorate (compiledRefs ρ cfg groups) (castExpr (output_root_eq ρ) rfl e₁)
        (0 + couponCount (rootExpr ρ)) (0 + tagCount (rootExpr ρ))) = _
    rw [decorate_castExpr, atoms_castP, hcR, htR]
  rw [← atoms_compiledRefExpr ρ cfg groups hfit, compiledRefExpr, compiledExpr_eq_prefixExpr ρ groups e' hb', hP]
  rw [hP] at ha
  rcases List.mem_append.1 ha with ha | ha
  · exact List.mem_append_left _ ha
  · exact List.mem_append_right _
      (atoms_decorate_foldl_sub ρ (compiledRefs ρ cfg groups) [.even] _ w e [] e' 1 0 hrest a ha)

/-! ## Absorption on the prefixes -/

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin T.letters → ℕ}
  (P Pg : ∀ x : Fin T.letters, ℕ → Matrix (Fin (dim x)) (Fin (dim x)) ℂ)

end Prefix

section Configured

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Lt)
  (P Pg : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

end Configured

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
