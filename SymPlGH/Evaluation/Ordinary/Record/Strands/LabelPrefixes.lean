module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelGroups
public import SymPlGH.Evaluation.Ordinary.Record.Strands.TemplateAtoms

/-!
# The labelled prefix states of whole groups and their steps

The prefixes start with the unit; the root is one step and each subsequent group one step on consecutive letters;
the current word is written `L U R` with `U` the input to the step; the new entry is `∑_u P_{κ(z)}(o,u)t_z^x(l,u,r)`,
with `P` the bounded group matrix; and precisely those raw positions are the key `κ`, including old positions if
consulted (Lemma 17.26).

* **The prefix state** of a build of layers from `[A]` (`prefixExpr`): the root coupon followed by the layers. The
  compiled expression is the prefix state of all its groups (`compiledExpr_eq_prefixExpr`).
* **The root is one step from the unit** (`stepAt_prefix_root`), with the matrix of the root state on the empty
  interval.
* **Each group is one step** (`stepAt_prefix_group`): the decorated prefix state after the group follows the one before
  it by the matrix of the group as an expression on the input word of its role (the group at position `0`,
  `Group.atZero`), decorated with the counters of the group in the compiled expression.
* **The matrix of a step depends only on the kernels of the atoms that occur** (`lkval_congr_atoms`,
  `pathMat_congr_atoms`), hence only on the tags at the raw positions that these atoms consult.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators

section GroupShape

variable {N : ℕ} {W : Type}

/-- The position of a group. -/
def Group.posOf : Group N W → ℕ
  | .guarded pos _ => pos
  | .plain pos _ => pos

/-- **The group at position `0`**: the same kind and role. -/
def Group.atZero : Group N W → Group N W
  | .guarded _ k => .guarded 0 k
  | .plain _ k => .plain 0 k

/-- **The layers of a group are the layers of the group at `0` moved to its position.** -/
theorem Group.layers_shiftBy (words : W → List (LineLetter N)) (g : Group N W) :
    g.layers words = (g.atZero.layers words).map (Layer.shiftBy g.posOf) := by
  cases g with
  | guarded pos k => exact layers_guarded_shiftBy words pos k
  | plain pos k => exact layers_plain_shiftBy words pos k

/-- **The group at `0` runs from the input word of its role to the output word.** -/
theorem Group.run_atZero (words : W → List (LineLetter N)) (g : Group N W) :
    runLayers words g.role.input (g.atZero.layers words) = some (g.role.output words) := by
  cases g with
  | guarded _ k => exact run_guarded_zero words k
  | plain _ k => exact run_plain_zero words k

/-- **A group that runs sits on the input word of its role.** -/
theorem Group.split_of_run (words : W → List (LineLetter N)) (g : Group N W) {w w' : List (CompiledLetter N)}
    (h : runLayers words w (g.layers words) = some w') :
    g.posOf + g.role.input.length ≤ w.length ∧
      w = w.take g.posOf ++ g.role.input ++ w.drop (g.posOf + g.role.input.length) := by
  cases g with
  | guarded _ _ => exact split_of_run_guarded words h
  | plain _ _ => exact split_of_run_plain words h

end GroupShape

section Prefixes

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W)

/-- The output word of the root coupon is `[A]`. -/
theorem output_root_eq :
    ([CompiledLetter.even].map ρ.letter : List (Fin T.letters)) = T.signature.output (ρ.coupon .root) :=
  (ρ.output_eq .root).symm

/-- **The prefix state** of a build of layers from `[A]`: the root coupon followed by the layers. -/
def prefixExpr {w : List (CompiledLetter N)}
    (e : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter)) :
    Expr T.signature [] (w.map ρ.letter) :=
  Expr.comp (rootExpr ρ) (castExpr (output_root_eq ρ) rfl e)

/-- **The compiled expression is the prefix state of all its groups** when their layers run to the empty word. -/
theorem compiledExpr_eq_prefixExpr (groups : List (Group N W))
    (e : Expr T.signature ([CompiledLetter.even].map ρ.letter) (([] : List (CompiledLetter N)).map ρ.letter))
    (hb : buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], e⟩) :
    compiledExpr ρ groups = prefixExpr ρ e := by
  have hrest : compiledRest ρ groups = castExpr (ρ.output_eq .root).symm rfl e := by
    unfold compiledRest
    rw [hb]
  rw [compiledExpr, hrest]
  rfl

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (s : Fin T.letters → ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {nC : ℕ} (F : RefAtomL (withReaders T.signature) nC → List Λ → List Λ → List (Fin d) → List (Fin d) → K)
  (cf cr : ℕ → TagRefsL nC)

/-- **Each group is one step**: after a group, the decorated prefix state follows the one before by the matrix of the
group as an expression on the input word of its role, decorated with the counters of the group. -/
theorem stepAt_prefix_group (groups : List (Group N W)) (j : ℕ) (g : Group N W) (hg : groups[j]? = some g)
    {w w' : List (CompiledLetter N)} (e : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩)
    (hrun : runLayers ρ.words w (g.layers ρ.words) = some w') :
    ∃ (gl : Expr T.signature (g.role.input.map ρ.letter) ((g.role.output ρ.words).map ρ.letter))
      (e' : Expr T.signature ([CompiledLetter.even].map ρ.letter)
        ((w.take g.posOf ++ g.role.output ρ.words ++ w.drop (g.posOf + g.role.input.length)).map ρ.letter)),
      (g.atZero.layers ρ.words).foldl (buildStep ρ g.role.input) (some ⟨g.role.input, Expr.id _⟩) =
        some ⟨g.role.output ρ.words, gl⟩ ∧
      buildLayers ρ [.even] ((groups.take (j + 1)).flatMap (Group.layers ρ.words)) =
        some ⟨w.take g.posOf ++ g.role.output ρ.words ++ w.drop (g.posOf + g.role.input.length), e'⟩ ∧
      StepAt s F (decorateL cf cr (prefixExpr ρ e') 0 0) (decorateL cf cr (prefixExpr ρ e) 0 0)
        ((w.take g.posOf).map ρ.letter) ((w.drop (g.posOf + g.role.input.length)).map ρ.letter)
        (g.role.input.map ρ.letter) ((g.role.output ρ.words).map ρ.letter)
        (PExpr.lkval s F (decorateL cf cr gl (0 + couponCount (rootExpr ρ) + couponCount e)
          (0 + tagCount (rootExpr ρ) + tagCount e))) := by
  obtain ⟨hle, hw⟩ := Group.split_of_run ρ.words g hrun
  have hlen : (w.take g.posOf).length = g.posOf := by
    rw [List.length_take]
    omega
  obtain ⟨gl, e', hgl, he', hst⟩ := stepAt_shiftBy_of_run ρ s F cf cr [.even] g.role.input (g.role.output ρ.words)
    (w.take g.posOf) (w.drop (g.posOf + g.role.input.length)) (g.atZero.layers ρ.words) (Group.run_atZero ρ.words g)
    (castExpr rfl (congrArg (List.map ρ.letter) hw) e) (0 + couponCount (rootExpr ρ)) (0 + tagCount (rootExpr ρ))
  refine ⟨gl, e', hgl, ?_, ?_⟩
  · have hmap : (g.atZero.layers ρ.words).map (Layer.shiftBy g.posOf) =
        (g.atZero.layers ρ.words).map (Layer.shiftBy (w.take g.posOf).length) := by
      rw [hlen]
    rw [buildLayers] at hb ⊢
    rw [List.take_add_one, hg, Option.toList_some, List.flatMap_append, List.flatMap_singleton, List.foldl_append, hb,
      sigma_castExpr ρ hw e, Group.layers_shiftBy ρ.words g, hmap]
    exact he'
  · refine stepAt_comp_left (decorateL cf cr (rootExpr ρ) 0 0) (stepAt_of_lkval_eq (output_root_eq ρ).symm ?_ ?_
      (stepAt_of_eq hst rfl rfl rfl rfl ?_))
    · rw [decorateL_castExpr, lkval_castP]
    · rw [decorateL_castExpr, lkval_castP, decorateL_castExpr, lkval_castP]
    · rw [couponCount_castExpr, tagCount_castExpr]

end Prefixes

section Atoms

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {d : ℕ} [NeZero d]
  (s : Fin n → ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- **The labelled list kernel depends only on the kernels of the atoms that occur.** -/
theorem lkval_congr_atoms {f f' : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K} :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), (∀ a ∈ PExpr.atoms e, f a = f' a) →
      PExpr.lkval s f e = PExpr.lkval s f' e
  | _, _, .atom a, h => by
    funext ql ys pl xs
    simp only [PExpr.lkval, h a (by simp [PExpr.atoms])]
  | _, _, .id _, _ => rfl
  | _, _, .comp e₁ e₂, h => by
    have h₁ := lkval_congr_atoms e₁ fun a ha => h a (List.mem_append_left _ ha)
    have h₂ := lkval_congr_atoms e₂ fun a ha => h a (List.mem_append_right _ ha)
    funext ql ys pl xs
    simp only [PExpr.lkval, h₁, h₂]
  | _, _, .tensor e₁ e₂, h => by
    have h₁ := lkval_congr_atoms e₁ fun a ha => h a (List.mem_append_left _ ha)
    have h₂ := lkval_congr_atoms e₂ fun a ha => h a (List.mem_append_right _ ha)
    funext ql ys pl xs
    simp only [PExpr.lkval, h₁, h₂]

end Atoms

end SymPlGH.Evaluation.Ordinary.TypedRecord
