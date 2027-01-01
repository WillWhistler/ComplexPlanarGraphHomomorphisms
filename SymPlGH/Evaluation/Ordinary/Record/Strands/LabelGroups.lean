module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelSteps
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledCompiler
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerRun

/-!
# The step of a whole group on the labelled prefix states

The root is one step and each subsequent group one step on consecutive letters; in particular `R_out h R_in` is
combined in one step, including both sets of reader positions; the new entry is `∑_u P_{κ(z)}(o,u)t_z^x(l,u,r)`, with
`P` the bounded group matrix; the group is an even map in the fibre, so tensoring with the outside identities
contributes no parity sign from the two outside words (Lemma 17.26).

* **Layers moved to the right** (`Layer.shiftBy`) fit and act beside the moved part (`Layer.fits_shiftBy`,
  `Layer.apply_shiftBy`). The layers of a group at a position are the layers of the group at `0` moved there
  (`layers_guarded_shiftBy`, `layers_plain_shiftBy`); the group at `0` runs from the input word of its role to the
  output word (`run_guarded_zero`, `run_plain_zero`), and a group that runs sits on the input word of its role
  (`split_of_run_guarded`, `split_of_run_plain`).
* **A decorated layer moved beside two words acts on the middle interval** with the labelled list kernel of the
  decorated layer on the interval (`blockAt_decorateL_layerX_shiftBy`).
* **Layers moved beside two words follow the expression before them** by the labelled list kernel of the decorated
  layers on the interval, the counters of coupons and readers aligned (`stepAt_foldl_shiftBy`). For layers that run
  on the interval this is the matrix of the layers as an expression on the interval (`stepAt_shiftBy_of_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators

section ListShift

variable {α : Type}

/-- Taking past the first part of a triple concatenation. -/
theorem take_append_shift (l u r : List α) {p : ℕ} (hp : p ≤ u.length) :
    (l ++ u ++ r).take (l.length + p) = l ++ u.take p := by
  rw [List.append_assoc, List.take_length_add_append, List.take_append_of_le_length hp]

/-- Dropping past the first part of a triple concatenation. -/
theorem drop_append_shift (l u r : List α) {p : ℕ} (hp : p ≤ u.length) :
    (l ++ u ++ r).drop (l.length + p) = u.drop p ++ r := by
  rw [List.append_assoc, List.drop_length_add_append, List.drop_append_of_le_length hp]

end ListShift

section Shift

variable {N : ℕ} {W : Type}

/-- **A layer moved to the right** by `k` positions. -/
def Layer.shiftBy (k : ℕ) (ℓ : Layer N W) : Layer N W := ⟨k + ℓ.pos, ℓ.op⟩

/-- A layer fitting `u` fits `l ++ u ++ r` after shifting by the length of `l`. -/
theorem Layer.fits_shiftBy {ℓ : Layer N W} {u : List (CompiledLetter N)} (h : ℓ.Fits u)
    (l r : List (CompiledLetter N)) : (ℓ.shiftBy l.length).Fits (l ++ u ++ r) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp only [Layer.shiftBy, List.length_append]; omega, ?_⟩
  show ((l ++ u ++ r).drop (l.length + ℓ.pos)).take ℓ.op.input.length = ℓ.op.input
  rw [drop_append_shift l u r (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega), h2]

/-- Applying a shifted layer to `l ++ u ++ r` applies the layer to `u`. -/
theorem Layer.apply_shiftBy (words : W → List (LineLetter N)) {ℓ : Layer N W} {u : List (CompiledLetter N)}
    (h : ℓ.Fits u) (l r : List (CompiledLetter N)) :
    (ℓ.shiftBy l.length).apply words (l ++ u ++ r) = l ++ ℓ.apply words u ++ r := by
  obtain ⟨h1, -⟩ := h
  show (l ++ u ++ r).take (l.length + ℓ.pos) ++ ℓ.op.output words ++
    (l ++ u ++ r).drop (l.length + ℓ.pos + ℓ.op.input.length) = _
  rw [take_append_shift l u r (by omega), Nat.add_assoc, drop_append_shift l u r h1]
  simp only [Layer.apply, List.append_assoc]

/-- The layers of a guarded group at a position are the shifted layers at position `0`. -/
theorem layers_guarded_shiftBy (words : W → List (LineLetter N)) (pos : ℕ) (k : CompiledRole N W) :
    (Group.guarded pos k).layers words = ((Group.guarded 0 k).layers words).map (Layer.shiftBy pos) := by
  simp only [Group.layers, List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
    Layer.shiftBy, Nat.zero_add, Nat.add_zero]

/-- The layers of a plain group at a position are the shifted layers at position `0`. -/
theorem layers_plain_shiftBy (words : W → List (LineLetter N)) (pos : ℕ) (k : CompiledRole N W) :
    (Group.plain pos k).layers words = ((Group.plain 0 k).layers words).map (Layer.shiftBy pos) := by
  simp only [Group.layers, List.map_cons, List.map_nil, Layer.shiftBy, Nat.add_zero]

/-- A guarded group at position `0` runs on the input of its role. -/
theorem run_guarded_zero (words : W → List (LineLetter N)) (k : CompiledRole N W) :
    runLayers words k.input ((Group.guarded 0 k).layers words) = some (k.output words) := by
  simpa using run_guarded words [] [] k

/-- A plain group at position `0` runs on the input of its role. -/
theorem run_plain_zero (words : W → List (LineLetter N)) (k : CompiledRole N W) :
    runLayers words k.input ((Group.plain 0 k).layers words) = some (k.output words) := by
  simpa using run_plain words [] [] k

/-- **A guarded group that runs sits on the input word of its role.** -/
theorem split_of_run_guarded (words : W → List (LineLetter N)) {pos : ℕ} {k : CompiledRole N W}
    {w w' : List (CompiledLetter N)} (h : runLayers words w ((Group.guarded pos k).layers words) = some w') :
    pos + k.input.length ≤ w.length ∧ w = w.take pos ++ k.input ++ w.drop (pos + k.input.length) := by
  simp only [Group.layers] at h
  rw [runLayers_append, runLayers_append] at h
  obtain ⟨w₂, h₂, -⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨w₁, h₁, hr⟩ := Option.bind_eq_some_iff.mp h₂
  have e₁ : w₁ = w := runLayers_reads_eq words _ w w₁ (fun ℓ hℓ => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hℓ
    exact ⟨p.2, rfl⟩) h₁
  subst e₁
  simp only [runLayers] at hr
  split_ifs at hr with hf
  exact ⟨hf.1, (Layer.split_of_fits _ w₁ hf).symm⟩

/-- **A plain group that runs sits on the input word of its role.** -/
theorem split_of_run_plain (words : W → List (LineLetter N)) {pos : ℕ} {k : CompiledRole N W}
    {w w' : List (CompiledLetter N)} (h : runLayers words w ((Group.plain pos k).layers words) = some w') :
    pos + k.input.length ≤ w.length ∧ w = w.take pos ++ k.input ++ w.drop (pos + k.input.length) := by
  simp only [Group.layers, runLayers] at h
  split_ifs at h with hf
  exact ⟨hf.1, (Layer.split_of_fits _ w hf).symm⟩

end Shift

section Layers

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W)

/-- The letters of a word after applying a layer. -/
theorem map_letter_apply (ℓ : Layer N W) (w : List (CompiledLetter N)) :
    (w.take ℓ.pos ++ ℓ.op.output ρ.words ++ w.drop (ℓ.pos + ℓ.op.input.length)).map ρ.letter =
      (ℓ.apply ρ.words w).map ρ.letter :=
  rfl

/-- **The expression of a layer fitting a word**, as the build appends it. -/
def layerX (ℓ : Layer N W) (w : List (CompiledLetter N)) (h : ℓ.Fits w) :
    Expr T.signature (w.map ρ.letter) ((ℓ.apply ρ.words w).map ρ.letter) :=
  castExpr (u := (w.take ℓ.pos ++ ℓ.op.input ++ w.drop (ℓ.pos + ℓ.op.input.length)).map ρ.letter)
    (v := (w.take ℓ.pos ++ ℓ.op.output ρ.words ++ w.drop (ℓ.pos + ℓ.op.input.length)).map ρ.letter)
    (congrArg (List.map ρ.letter) (Layer.split_of_fits ℓ w h)) (map_letter_apply ρ ℓ w)
    (layerExpr ρ (w.take ℓ.pos) (w.drop (ℓ.pos + ℓ.op.input.length)) ℓ.op)

/-- Building one step along a fitting layer succeeds. -/
theorem buildStep_of_fits (w₀ : List (CompiledLetter N)) (ℓ : Layer N W) (w : List (CompiledLetter N))
    (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter)) (h : ℓ.Fits w) :
    buildStep ρ w₀ (some ⟨w, e⟩) ℓ = some ⟨ℓ.apply ρ.words w, Expr.comp e (layerX ρ ℓ w h)⟩ := by
  simp only [buildStep, h, ↓reduceDIte]
  rfl

/-- The coupon count of a fitting layer. -/
theorem couponCount_layerX (ℓ : Layer N W) (w : List (CompiledLetter N)) (h : ℓ.Fits w) :
    couponCount (layerX ρ ℓ w h) = match ℓ.op with | .read _ => 0 | .role _ => 1 :=
  (couponCount_castExpr _ _ _).trans (Ribbon.couponCount_layerExpr ρ _ _ ℓ.op)

/-- The tag count of a fitting layer. -/
theorem tagCount_layerX (ℓ : Layer N W) (w : List (CompiledLetter N)) (h : ℓ.Fits w) :
    tagCount (layerX ρ ℓ w h) = match ℓ.op with | .read _ => 1 | .role _ => 0 :=
  (tagCount_castExpr _ _ _).trans (Ribbon.tagCount_layerExpr_match ρ _ _ ℓ.op)

/-- A state of the build transported along an equality of words. -/
theorem sigma_castExpr {w₀ w w' : List (CompiledLetter N)} (h : w = w')
    (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter)) :
    (⟨w, e⟩ : Σ w : List (CompiledLetter N), Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter)) =
      ⟨w', castExpr rfl (congrArg (List.map ρ.letter) h) e⟩ := by
  subst h
  rfl

variable {nC : ℕ} {K : Type} [CommRing K] {d : ℕ} [NeZero d] (s : Fin T.letters → ℕ) {Λ : Type} [Fintype Λ]
  [DecidableEq Λ] (F : RefAtomL (withReaders T.signature) nC → List Λ → List Λ → List (Fin d) → List (Fin d) → K)
  (cf cr : ℕ → TagRefsL nC)

/-- **A decorated layer is its decorated operation beside the identities of the words around it.** -/
theorem lkval_decorateL_layerX (ℓ : Layer N W) (w : List (CompiledLetter N)) (h : ℓ.Fits w) (i t : ℕ) :
    PExpr.lkval s F (decorateL cf cr (layerX ρ ℓ w h) i t) =
      PExpr.lkval s F (PExpr.tensor (PExpr.tensor (PExpr.id ((w.take ℓ.pos).map ρ.letter))
        (decorateL cf cr (opExpr ρ ℓ.op) i t)) (PExpr.id ((w.drop (ℓ.pos + ℓ.op.input.length)).map ρ.letter))) := by
  rw [layerX, decorateL_castExpr, lkval_castP, layerExpr, decorateL_castExpr, lkval_castP]
  rfl

/-- The labelled kernel of a tensor with identities along equal words. -/
theorem lkval_tensor_id_congr {L₁ L₂ R₁ R₂ V V' : List (Fin T.letters)} (h₁ : L₁ = L₂) (h₂ : R₁ = R₂)
    (g : RefExprL (withReaders T.signature) nC V V') :
    PExpr.lkval s F (PExpr.tensor (PExpr.tensor (PExpr.id L₁) g) (PExpr.id R₁)) =
      PExpr.lkval s F (PExpr.tensor (PExpr.tensor (PExpr.id L₂) g) (PExpr.id R₂)) := by
  subst h₁ h₂
  rfl

/-- **A decorated layer moved beside two words acts on the middle interval** with the labelled list kernel of the
decorated layer on the interval. -/
theorem blockAt_decorateL_layerX_shiftBy (ℓ : Layer N W) (l u r : List (CompiledLetter N)) (h : ℓ.Fits u)
    (h' : (ℓ.shiftBy l.length).Fits (l ++ u ++ r)) (i t : ℕ) :
    BlockAt s F (decorateL cf cr (layerX ρ (ℓ.shiftBy l.length) (l ++ u ++ r) h') i t) (l.map ρ.letter)
      (r.map ρ.letter) (u.map ρ.letter) ((ℓ.apply ρ.words u).map ρ.letter)
      (PExpr.lkval s F (decorateL cf cr (layerX ρ ℓ u h) i t)) := by
  have h1 := h.1
  set g := decorateL cf cr (opExpr ρ ℓ.op) i t with hg
  have eL : ((l ++ u ++ r).take (ℓ.shiftBy l.length).pos).map ρ.letter =
      l.map ρ.letter ++ (u.take ℓ.pos).map ρ.letter := by
    rw [show (ℓ.shiftBy l.length).pos = l.length + ℓ.pos from rfl, take_append_shift l u r (by omega),
      List.map_append]
  have eR : ((l ++ u ++ r).drop ((ℓ.shiftBy l.length).pos + (ℓ.shiftBy l.length).op.input.length)).map ρ.letter =
      (u.drop (ℓ.pos + ℓ.op.input.length)).map ρ.letter ++ r.map ρ.letter := by
    rw [show (ℓ.shiftBy l.length).pos + (ℓ.shiftBy l.length).op.input.length = l.length + (ℓ.pos + ℓ.op.input.length)
      by simp only [Layer.shiftBy]; omega, drop_append_shift l u r h1, List.map_append]
  have key := blockAt_inner (s := s) (f := F) (W := l.map ρ.letter) (W' := r.map ρ.letter)
    (W₁ := (u.take ℓ.pos).map ρ.letter) (W₂ := (u.drop (ℓ.pos + ℓ.op.input.length)).map ρ.letter) g
    (blockAt_padE_left (s := s) (f := F) (W := l.map ρ.letter ++ (u.take ℓ.pos).map ρ.letter)
      (W' := (u.drop (ℓ.pos + ℓ.op.input.length)).map ρ.letter ++ r.map ρ.letter) rfl rfl g)
  refine blockAt_of_eq (blockAt_of_lkval_eq ?_ key) rfl rfl ?_ ?_ ?_
  · rw [lkval_decorateL_layerX, lkval_tensor_id_congr s F eL eR]
    rfl
  · rw [← List.map_append, ← List.map_append, ← List.append_assoc]
    exact congrArg (List.map ρ.letter) (Layer.split_of_fits ℓ u h)
  · rw [← List.map_append, ← List.map_append, ← List.append_assoc]
    rfl
  · rw [lkval_decorateL_layerX]
    funext ql ys pl xs
    exact (lkval_tensor_assoc _ _ _ ql ys pl xs).symm

/-- **Layers moved beside two words follow the expression before them** by the labelled list kernel of the decorated
layers on the interval, when the counters of coupons and readers are aligned. -/
theorem stepAt_foldl_shiftBy (w₀ u₀ l r : List (CompiledLetter N))
    (e₀ : Expr T.signature (w₀.map ρ.letter) ((l ++ u₀ ++ r).map ρ.letter)) (i t i' t' : ℕ) :
    ∀ (Ls : List (Layer N W)) (u : List (CompiledLetter N)) (g : Expr T.signature (u₀.map ρ.letter) (u.map ρ.letter))
      (u' : List (CompiledLetter N)) (g' : Expr T.signature (u₀.map ρ.letter) (u'.map ρ.letter))
      (e : Expr T.signature (w₀.map ρ.letter) ((l ++ u ++ r).map ρ.letter)),
      Ls.foldl (buildStep ρ u₀) (some ⟨u, g⟩) = some ⟨u', g'⟩ →
      i + couponCount e = i' + couponCount g → t + tagCount e = t' + tagCount g →
      StepAt s F (decorateL cf cr e i t) (decorateL cf cr e₀ i t) (l.map ρ.letter) (r.map ρ.letter)
        (u₀.map ρ.letter) (u.map ρ.letter) (PExpr.lkval s F (decorateL cf cr g i' t')) →
      ∃ e' : Expr T.signature (w₀.map ρ.letter) ((l ++ u' ++ r).map ρ.letter),
        (Ls.map (Layer.shiftBy l.length)).foldl (buildStep ρ w₀) (some ⟨l ++ u ++ r, e⟩) =
          some ⟨l ++ u' ++ r, e'⟩ ∧
        StepAt s F (decorateL cf cr e' i t) (decorateL cf cr e₀ i t) (l.map ρ.letter) (r.map ρ.letter)
          (u₀.map ρ.letter) (u'.map ρ.letter) (PExpr.lkval s F (decorateL cf cr g' i' t'))
  | [], u, g, u', g', e, h, _, _, hst => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    cases h
    exact ⟨e, rfl, hst⟩
  | ℓ :: Ls, u, g, u', g', e, h, hc, ht, hst => by
    simp only [List.foldl_cons] at h
    by_cases hfit : ℓ.Fits u
    swap
    · have hstep : buildStep ρ u₀ (some ⟨u, g⟩) ℓ = none := by simp [buildStep, hfit]
      rw [hstep, foldl_buildStep_none] at h
      exact absurd h (by simp)
    rw [buildStep_of_fits ρ u₀ ℓ u g hfit] at h
    have hfit' := Layer.fits_shiftBy hfit l r
    have happ := Layer.apply_shiftBy ρ.words hfit l r
    have hcX : couponCount (layerX ρ (ℓ.shiftBy l.length) (l ++ u ++ r) hfit') = couponCount (layerX ρ ℓ u hfit) := by
      rw [couponCount_layerX, couponCount_layerX]
      rfl
    have htX : tagCount (layerX ρ (ℓ.shiftBy l.length) (l ++ u ++ r) hfit') = tagCount (layerX ρ ℓ u hfit) := by
      rw [tagCount_layerX, tagCount_layerX]
      rfl
    have hY : StepAt s F (decorateL cf cr (castExpr rfl (congrArg (List.map ρ.letter) happ)
        (Expr.comp e (layerX ρ (ℓ.shiftBy l.length) (l ++ u ++ r) hfit'))) i t) (decorateL cf cr e₀ i t)
        (l.map ρ.letter) (r.map ρ.letter) (u₀.map ρ.letter) ((ℓ.apply ρ.words u).map ρ.letter)
        (PExpr.lkval s F (decorateL cf cr (Expr.comp g (layerX ρ ℓ u hfit)) i' t')) := by
      have hB := blockAt_decorateL_layerX_shiftBy ρ s F cf cr ℓ l u r hfit hfit' (i + couponCount e)
        (t + tagCount e)
      have hS := stepAt_comp (hM' := by simp only [List.map_append, List.length_append])
        (hsM' := by simp only [List.map_append, strandLen_append]; omega) hst hB (endsPres_lkval _)
      refine stepAt_of_lkval_eq rfl (by rw [decorateL_castExpr, lkval_castP]; rfl) rfl
        (stepAt_of_eq hS rfl rfl rfl rfl ?_)
      rw [compM_lkval, hc, ht]
      rfl
    obtain ⟨e', he', hst'⟩ := stepAt_foldl_shiftBy w₀ u₀ l r e₀ i t i' t' Ls (ℓ.apply ρ.words u)
      (Expr.comp g (layerX ρ ℓ u hfit)) u' g'
      (castExpr rfl (congrArg (List.map ρ.letter) happ)
        (Expr.comp e (layerX ρ (ℓ.shiftBy l.length) (l ++ u ++ r) hfit')))
      h (by rw [couponCount_castExpr]; simp only [couponCount]; omega)
      (by rw [tagCount_castExpr]; simp only [tagCount]; omega) hY
    refine ⟨e', ?_, hst'⟩
    rw [List.map_cons, List.foldl_cons, buildStep_of_fits ρ w₀ _ _ e hfit', sigma_castExpr ρ happ]
    exact he'

/-- **Layers that run on an interval, moved beside two words, follow the expression before them** by the labelled list
kernel of the decorated layers as an expression on the interval. -/
theorem stepAt_shiftBy_of_run (w₀ u₀ u' l r : List (CompiledLetter N)) (Ls : List (Layer N W))
    (hrun : runLayers ρ.words u₀ Ls = some u')
    (e₀ : Expr T.signature (w₀.map ρ.letter) ((l ++ u₀ ++ r).map ρ.letter)) (i t : ℕ) :
    ∃ (g' : Expr T.signature (u₀.map ρ.letter) (u'.map ρ.letter))
      (e' : Expr T.signature (w₀.map ρ.letter) ((l ++ u' ++ r).map ρ.letter)),
      Ls.foldl (buildStep ρ u₀) (some ⟨u₀, Expr.id _⟩) = some ⟨u', g'⟩ ∧
      (Ls.map (Layer.shiftBy l.length)).foldl (buildStep ρ w₀) (some ⟨l ++ u₀ ++ r, e₀⟩) = some ⟨l ++ u' ++ r, e'⟩ ∧
      StepAt s F (decorateL cf cr e' i t) (decorateL cf cr e₀ i t) (l.map ρ.letter) (r.map ρ.letter)
        (u₀.map ρ.letter) (u'.map ρ.letter)
        (PExpr.lkval s F (decorateL cf cr g' (i + couponCount e₀) (t + tagCount e₀))) := by
  obtain ⟨g', hg'⟩ := foldl_buildStep_of_run ρ u₀ Ls u₀ (Expr.id _) u' hrun
  obtain ⟨e', he', hst⟩ := stepAt_foldl_shiftBy ρ s F cf cr w₀ u₀ l r e₀ i t (i + couponCount e₀) (t + tagCount e₀)
    Ls u₀ (Expr.id _) u' g' e₀ hg' rfl rfl (stepAt_refl _)
  exact ⟨g', e', hg', he', hst⟩

end Layers

end SymPlGH.Evaluation.Ordinary.TypedRecord
