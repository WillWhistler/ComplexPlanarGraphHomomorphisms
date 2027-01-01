module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelPrefixStates

/-!
# The labelled references of the compiled atoms read one tuple and cover their inputs

Lemma 17.27 (the tags of a
coupon are those of its incident readers).

The tag references of the compiled roles and readers all read the first tuple, and their input label references are
one for every letter of the input word (`RefsGood`): this holds for the references the layers produce, since the
references of the positions of the word read the first tuple and the label references of the positions are one for
every letter of the word (`refsGood_decorateL_foldl`); so every atom of the decorated prefix state of the first groups
has good references (`refsGood_prefixExpr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs

section Good

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W)

/-- Three tag references reading one tuple, the first (`false`) or the second (`true`). -/
def RefsOn (b : Bool) (r : TagRefs) : Prop := r.1.1 = b ∧ r.2.1.1 = b ∧ r.2.2.1 = b

/-- **Good references of a labelled atom**: its tag references read the first tuple, and its input label references
are one for every letter of its input word. -/
def RefsGood (a : RefAtomL (withReaders T.signature) (1 + 2 * N)) : Prop :=
  RefsOn false a.2.1 ∧ a.2.2.2.length = ((withReaders T.signature).input a.1).length

/-- References taken from unselected references are unselected. -/
theorem refsOn_takeRefs (l : List TagRef) (h : ∀ r ∈ l, r.1 = false) : RefsOn false (takeRefs l) := by
  have hg : ∀ (i : ℕ) (d : TagRef), d.1 = false → (l.getD i d).1 = false := by
    intro i d hd
    rw [List.getD_eq_getElem?_getD]
    cases hi : l[i]? with
    | none => exact hd
    | some r => exact h r (List.mem_of_getElem? hi)
  exact ⟨hg 0 _ rfl, hg 1 _ (hg 0 _ rfl), hg 2 _ (hg 0 _ rfl)⟩

/-- Every entry read from a list of unselected references, with default `(false, 0)`, is
    unselected. -/
theorem getD_flag (l : List TagRef) (h : ∀ r ∈ l, r.1 = false) (i : ℕ) : (l.getD i (false, 0)).1 = false := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => rfl
  | some r => exact h r (List.mem_of_getElem? hi)

/-- The input references of unselected references are unselected. -/
theorem inRefs_flag (pos n : ℕ) (rs : List TagRef) (h : ∀ r ∈ rs, r.1 = false) :
    ∀ r ∈ inRefs pos n rs, r.1 = false := fun r hr =>
  h r (List.mem_of_mem_drop (List.mem_of_mem_take hr))

/-- The standard references of a role are unselected. -/
theorem stdRefs_on (k : CompiledRole N W) (inR : List TagRef) (h : ∀ r ∈ inR, r.1 = false) (t : ℕ) :
    RefsOn false ((stdConfig ρ.words).refs k inR t) := by
  refine refsOn_takeRefs _ fun r hr => ?_
  simp only [List.mem_append, List.mem_map] at hr
  rcases hr with (⟨i, -, rfl⟩ | ⟨j, -, rfl⟩) | ⟨j, -, rfl⟩
  · exact getD_flag inR h i
  · rfl
  · rfl

/-- The standard output references of a role are unselected. -/
theorem stdOut_flag (k : CompiledRole N W) (inR : List TagRef) (h : ∀ r ∈ inR, r.1 = false) (t : ℕ) :
    ∀ r ∈ (stdConfig ρ.words).out k inR t, r.1 = false := by
  intro r hr
  simp only [stdConfig, List.mem_map] at hr
  obtain ⟨o, -, rfl⟩ := hr
  cases o with
  | none => rfl
  | some i => exact getD_flag inR h i

/-- **The references of the compiled atoms are good along the layers**, when the decorations agree with the labelled
references of the layers on their ranges, the references of the positions read the first tuple and the label
references of the positions are one for every letter of the word. -/
theorem refsGood_decorateL_foldl (f fr : ℕ → TagRefsL (1 + 2 * N)) (dflt : TagRefsL (1 + 2 * N))
    (w₀ : List (CompiledLetter N)) :
    ∀ (Ls : List (Layer N W)) (w : List (CompiledLetter N))
      (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter))
      (w' : List (CompiledLetter N))
      (e' : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w₀.map ρ.letter) (w'.map ρ.letter))
      (rs : List TagRef) (ls : List (LabRef (1 + 2 * N))) (i t' : ℕ),
      Ls.foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩ →
      (∀ j, j < (layerRefsSL ρ (stdConfig ρ.words) Ls w rs ls (t' + tagCount e)).length →
        f (i + couponCount e + j) = (layerRefsSL ρ (stdConfig ρ.words) Ls w rs ls (t' + tagCount e)).getD j dflt) →
      (∀ j, j < (layerReaderRefsSL ρ (stdConfig ρ.words) Ls w rs ls (t' + tagCount e)).length →
        fr (t' + tagCount e + j) =
          (layerReaderRefsSL ρ (stdConfig ρ.words) Ls w rs ls (t' + tagCount e)).getD j dflt) →
      (∀ r ∈ rs, r.1 = false) →
      ls.length = w.length →
      (∀ a ∈ PExpr.atoms (decorateL f fr e i t'), RefsGood a) →
      ∀ a ∈ PExpr.atoms (decorateL f fr e' i t'), RefsGood a
  | [], w, e, w', e', rs, ls, i, t', h, _, _, _, _, hg => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    cases h
    exact hg
  | ℓ :: Ls, w, e, w', e', rs, ls, i, t', h, hf, hfr, hrs, hls, hg => by
    simp only [List.foldl_cons] at h
    by_cases hfit : ℓ.Fits w
    swap
    · have hstep : buildStep ρ w₀ (some ⟨w, e⟩) ℓ = none := by simp [buildStep, hfit]
      rw [hstep] at h
      have : Ls.foldl (buildStep ρ w₀) none = none := by
        clear h hf hfr hg; induction Ls with
        | nil => rfl
        | cons x Ls ih => simpa [buildStep] using ih
      rw [this] at h
      exact absurd h (by simp)
    simp only [buildStep, hfit, ↓reduceDIte] at h
    obtain ⟨pos, op⟩ := ℓ
    cases op with
    | read b =>
      have hcX : couponCount (castExpr (v' := (Layer.apply ρ.words ⟨pos, .read b⟩ w).map ρ.letter)
          (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .read b⟩ w hfit)) rfl
          (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.read b : LayerOp N W).input.length)) (.read b))) = 0 :=
        (couponCount_castExpr _ _ _).trans (couponCount_layerExpr ρ _ _ (.read b))
      have htX : tagCount (castExpr (v' := (Layer.apply ρ.words ⟨pos, .read b⟩ w).map ρ.letter)
          (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .read b⟩ w hfit)) rfl
          (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.read b : LayerOp N W).input.length)) (.read b))) = 1 :=
        (tagCount_castExpr _ _ _).trans (tagCount_layerExpr_match ρ _ _ (.read b))
      have hsame : Layer.apply ρ.words ⟨pos, .read b⟩ w = w := by
        have hsplit := Layer.split_of_fits ⟨pos, .read b⟩ w hfit
        simpa [Layer.apply, LayerOp.output, LayerOp.input] using hsplit
      have h0 := hfr 0 (by simp [layerReaderRefsSL])
      simp only [add_zero, layerReaderRefsSL, List.getD_cons_zero] at h0
      have e1 : ∀ X : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w.map ρ.letter)
          ((Layer.apply ρ.words ⟨pos, .read b⟩ w).map ρ.letter), couponCount X = 0 →
          couponCount (SymPlGH.Evaluation.Odd.Record.Expr.comp e X) = couponCount e := by
        intro X hX; simp only [couponCount, hX, add_zero]
      have e2 : ∀ X : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w.map ρ.letter)
          ((Layer.apply ρ.words ⟨pos, .read b⟩ w).map ρ.letter), tagCount X = 1 →
          t' + tagCount (SymPlGH.Evaluation.Odd.Record.Expr.comp e X) = t' + tagCount e + 1 := by
        intro X hX; simp only [tagCount, hX]; omega
      have hRefs : ∀ rs' ls' t₁, layerRefsSL ρ (stdConfig ρ.words) Ls (Layer.apply ρ.words ⟨pos, .read b⟩ w)
          rs' ls' t₁ = layerRefsSL ρ (stdConfig ρ.words) Ls w rs' ls' t₁ := by intro rs' ls' t₁; rw [hsame]
      have hRRefs : ∀ rs' ls' t₁, layerReaderRefsSL ρ (stdConfig ρ.words) Ls
          (Layer.apply ρ.words ⟨pos, .read b⟩ w) rs' ls' t₁ =
          layerReaderRefsSL ρ (stdConfig ρ.words) Ls w rs' ls' t₁ := by intro rs' ls' t₁; rw [hsame]
      have hp := hfit.1
      simp only [LayerOp.input, List.length_singleton] at hp
      refine refsGood_decorateL_foldl f fr dflt w₀ Ls _ _ w' e' (rs.set pos (false, t' + tagCount e))
        (ls.set pos (tagLab (false, t' + tagCount e))) i t' h
        (fun j hj => by
          rw [e2 _ htX, hRefs] at hj
          rw [e1 _ hcX, e2 _ htX, hRefs]
          exact hf j (by simpa [layerRefsSL] using hj))
        (fun j hj => by
          rw [e2 _ htX, hRRefs] at hj
          rw [e2 _ htX, hRRefs, show t' + tagCount e + 1 + j = t' + tagCount e + (j + 1) by omega]
          exact hfr (j + 1) (by simp [layerReaderRefsSL]; omega))
        (fun r hr => by
          rcases List.mem_or_eq_of_mem_set hr with hr | rfl
          · exact hrs r hr
          · rfl)
        (by rw [List.length_set, hsame]; exact hls) ?_
      intro a ha
      simp only [decorateL, PExpr.atoms, List.mem_append] at ha
      rcases ha with ha | ha
      · exact hg a ha
      · rw [atoms_decorateL_layer ρ f fr w ⟨pos, .read b⟩ hfit, List.mem_singleton] at ha
        rw [ha, h0]
        refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
        show ((ls.drop pos).take 1).length = ((withReaders T.signature).input (Fin.natAdd _ (ρ.letter b))).length
        rw [withReaders_input_reader, List.length_take, List.length_drop, hls]
        simp only [List.length_singleton]
        omega
    | role k =>
      have hcX : couponCount (castExpr (v' := (Layer.apply ρ.words ⟨pos, .role k⟩ w).map ρ.letter)
          (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role k⟩ w hfit)) rfl
          (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.role k : LayerOp N W).input.length)) (.role k))) = 1 :=
        (couponCount_castExpr _ _ _).trans (couponCount_layerExpr ρ _ _ (.role k))
      have htX : tagCount (castExpr (v' := (Layer.apply ρ.words ⟨pos, .role k⟩ w).map ρ.letter)
          (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role k⟩ w hfit)) rfl
          (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.role k : LayerOp N W).input.length)) (.role k))) = 0 :=
        (tagCount_castExpr _ _ _).trans (tagCount_layerExpr_match ρ _ _ (.role k))
      have h0 := hf 0 (by simp [layerRefsSL])
      simp only [add_zero, layerRefsSL, List.getD_cons_zero] at h0
      have e1 : ∀ X : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w.map ρ.letter)
          ((Layer.apply ρ.words ⟨pos, .role k⟩ w).map ρ.letter), couponCount X = 1 →
          couponCount (SymPlGH.Evaluation.Odd.Record.Expr.comp e X) = couponCount e + 1 := by
        intro X hX; simp only [couponCount, hX]
      have e2 : ∀ X : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w.map ρ.letter)
          ((Layer.apply ρ.words ⟨pos, .role k⟩ w).map ρ.letter), tagCount X = 0 →
          t' + tagCount (SymPlGH.Evaluation.Odd.Record.Expr.comp e X) = t' + tagCount e := by
        intro X hX; simp only [tagCount, hX, add_zero]
      have hp := hfit.1
      simp only [LayerOp.input] at hp
      have hlen : (ls.take pos ++ outLabs ρ.words k ((stdConfig ρ.words).refs k (inRefs pos k.input.length rs)
          (t' + tagCount e)) ++ ls.drop (pos + k.input.length)).length =
          (Layer.apply ρ.words ⟨pos, .role k⟩ w).length := by
        simp only [Layer.apply, LayerOp.output, LayerOp.input, List.length_append, List.length_take,
          List.length_drop, outLabs_length, hls]
      refine refsGood_decorateL_foldl f fr dflt w₀ Ls _ _ w' e'
        (rs.take pos ++ (stdConfig ρ.words).out k (inRefs pos k.input.length rs) (t' + tagCount e) ++
          rs.drop (pos + k.input.length))
        (ls.take pos ++ outLabs ρ.words k ((stdConfig ρ.words).refs k (inRefs pos k.input.length rs)
          (t' + tagCount e)) ++ ls.drop (pos + k.input.length)) i t' h
        (fun j hj => by
          rw [e2 _ htX] at hj
          rw [e1 _ hcX, e2 _ htX, show i + (couponCount e + 1) + j = i + couponCount e + (j + 1) by omega]
          exact hf (j + 1) (by simp only [layerRefsSL, List.length_cons]; omega))
        (fun j hj => by
          rw [e2 _ htX] at hj
          rw [e2 _ htX]
          exact hfr j (by simpa [layerReaderRefsSL] using hj))
        (fun r hr => by
          simp only [List.mem_append] at hr
          rcases hr with (hr | hr) | hr
          · exact hrs r (List.mem_of_mem_take hr)
          · exact stdOut_flag ρ k _ (inRefs_flag pos _ rs hrs) _ r hr
          · exact hrs r (List.mem_of_mem_drop hr))
        hlen ?_
      intro a ha
      simp only [decorateL, PExpr.atoms, List.mem_append] at ha
      rcases ha with ha | ha
      · exact hg a ha
      · rw [atoms_decorateL_layer ρ f fr w ⟨pos, .role k⟩ hfit, List.mem_singleton] at ha
        rw [ha, h0]
        refine ⟨stdRefs_on ρ k _ (inRefs_flag pos _ rs hrs) _, ?_⟩
        show ((ls.drop pos).take k.input.length).length =
          ((withReaders T.signature).input (Fin.castAdd _ (ρ.coupon k))).length
        rw [withReaders_input_coupon, ρ.input_eq, List.length_map, List.length_take, List.length_drop, hls]
        omega

/-- **Every atom of the decorated prefix state of the first groups has good references.** -/
theorem refsGood_prefixExpr (groups : List (Group N W)) (j : ℕ) {w : List (CompiledLetter N)}
    (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩) :
    ∀ a ∈ PExpr.atoms (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
      (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ e) 0 0), RefsGood a := by
  have hall : groups.flatMap (Group.layers ρ.words) =
      (groups.take j).flatMap (Group.layers ρ.words) ++ (groups.drop j).flatMap (Group.layers ρ.words) := by
    rw [← List.flatMap_append, List.take_append_drop]
  have hroot : couponCount (rootExpr ρ) = 1 := couponCount_castExpr _ _ _
  have hrootT : tagCount (rootExpr ρ) = 0 := tagCount_castExpr _ _ _
  set f := compiledRefsL ρ (stdConfig ρ.words) groups with hfdef
  set fr := compiledReaderRefsL ρ (stdConfig ρ.words) groups with hfrdef
  have hfold := refsGood_decorateL_foldl ρ f fr (rootRefsL (stdConfig ρ.words)) [.even]
    ((groups.take j).flatMap (Group.layers ρ.words)) [.even] (Expr.id _) w e [(false, 0)] [codeLab unitTrCode]
    (0 + 1) (0 + 0) hb
    (fun j' hj' => by
      rw [hfdef]
      simp only [couponCount, tagCount, compiledRefsL] at hj' ⊢
      rw [show 0 + 1 + 0 + j' = j' + 1 by omega, List.getD_cons_succ, hall, layerRefsSL_append,
        getD_append_left' _ _ _ hj'])
    (fun j' hj' => by
      rw [hfrdef]
      simp only [tagCount, compiledReaderRefsL] at hj' ⊢
      rw [show 0 + 0 + 0 + j' = j' by omega, hall, layerReaderRefsSL_append, getD_append_left' _ _ _ hj'])
    (by simp) rfl (by simp [decorateL, PExpr.atoms])
  intro a ha
  change a ∈ PExpr.atoms (decorateL f fr (rootExpr ρ) 0 0) ++
    PExpr.atoms (decorateL f fr (castExpr (output_root_eq ρ) rfl e) (0 + couponCount (rootExpr ρ))
      (0 + tagCount (rootExpr ρ))) at ha
  rw [List.mem_append] at ha
  rcases ha with ha | ha
  · have e0 : PExpr.atoms (decorateL f fr (rootExpr ρ) 0 0) = [(Fin.castAdd T.letters (ρ.coupon .root), f 0)] := by
      show PExpr.atoms (decorateL f fr (castExpr (ρ.input_eq .root) rfl (Expr.coupon (ρ.coupon .root))) 0 0) = _
      rw [atoms_decorateL_castExpr]
      show PExpr.atoms (castP _ _ (PExpr.atom _)) = _
      rw [atoms_castP]
      rfl
    rw [e0, List.mem_singleton] at ha
    subst ha
    have hf0 : f 0 = rootRefsL (stdConfig ρ.words) := by rw [hfdef]; rfl
    refine ⟨by rw [hf0]; exact ⟨rfl, rfl, rfl⟩, ?_⟩
    rw [hf0]
    show ([] : List (LabRef (1 + 2 * N))).length = _
    rw [withReaders_input_coupon, ρ.input_eq]
    rfl
  · rw [atoms_decorateL_castExpr, hroot, hrootT] at ha
    exact hfold a ha

end Good

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
