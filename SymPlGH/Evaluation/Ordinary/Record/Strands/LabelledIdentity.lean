module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledRecord

/-!
# The labelled record identity of the compiled expression

See Lemma 17.27.

Every reader of the layers of the groups reads a sort letter (`layers_read_isSortT`). Along the layers of the compiled
expression the propagated label path is the label path of the label references of the current word from the exterior
label, and every labelled atom is coherent along it (`localOK_decorateL_foldl`, from `layer_role` and `layer_read`); so
is the root, whose output is the unit step (`localOK_compiledRefExprL`). Hence the value of the labelled template of the
compiled expression at a tuple of tags is the labelled evaluation of the compiled expression with its labelled
references at the exterior label (`compiledTemplateSL_eq_lvalB`).

The atoms of the compiled expression with labelled references are its labelled atoms (`atoms_compiledRefExprL`), whose
tag references are the atoms of the compiled expression. So labelled frames with reflections of those atoms make the
labelled template, read at tuples of tags, a fibre reading at the exterior label
(`compiledTemplateSL_mem_readingFunctions`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section SortPorts

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W)

/-- The ports of the sort letters of a word carry sort letters. -/
theorem sortPorts_isSortT (w : List (CompiledLetter N)) (p : ℕ × CompiledLetter N) (hp : p ∈ sortPorts w) :
    IsSortT ρ (ρ.letter p.2) := by
  simp only [sortPorts, List.mem_filterMap] at hp
  obtain ⟨⟨c, i⟩, -, hc⟩ := hp
  cases c with
  | line r d => simp at hc
  | even =>
    simp only [Option.some.injEq] at hc
    rw [← hc]
    exact isSortT_even ρ
  | odd o =>
    simp only [Option.some.injEq] at hc
    rw [← hc]
    exact isSortT_odd ρ o

/-- **Every reader of the layers of the groups reads a sort letter.** -/
theorem layers_read_isSortT (groups : List (Group N W)) :
    ∀ ℓ ∈ groups.flatMap (Group.layers ρ.words), ∀ b, ℓ.op = .read b → IsSortT ρ (ρ.letter b) := by
  intro ℓ hℓ b hb
  simp only [List.mem_flatMap] at hℓ
  obtain ⟨g, -, hg⟩ := hℓ
  cases g with
  | guarded pos k =>
    simp only [Group.layers, List.mem_append, List.mem_map, List.mem_singleton] at hg
    rcases hg with (⟨p, hp, rfl⟩ | rfl) | ⟨p, hp, rfl⟩
    · cases hb
      exact sortPorts_isSortT ρ _ p hp
    · cases hb
    · cases hb
      exact sortPorts_isSortT ρ _ p hp
  | plain pos k =>
    simp only [Group.layers, List.mem_singleton] at hg
    subst hg
    cases hb

end SortPorts

section Atoms

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)

/-- The atoms of a decorated cast expression. -/
theorem atoms_decorateL_castExpr {nC : ℕ} (f fr : ℕ → TagRefsL nC) {u u' v v' : List (Fin T.letters)} (hu : u = u')
    (hv : v = v') (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature u v) (i t : ℕ) :
    PExpr.atoms (decorateL f fr (castExpr hu hv e) i t) = PExpr.atoms (decorateL f fr e i t) := by
  subst hu; subst hv; rfl

/-- The atom of a decorated layer: its labelled coupon or reader. -/
theorem atoms_decorateL_layer {nC : ℕ} (f fr : ℕ → TagRefsL nC) (w : List (CompiledLetter N)) (ℓ : Layer N W)
    (hfit : ℓ.Fits w) (i t : ℕ) :
    PExpr.atoms (decorateL f fr (castExpr (v' := (Layer.apply ρ.words ℓ w).map ρ.letter)
      (congrArg (List.map ρ.letter) (Layer.split_of_fits ℓ w hfit)) rfl
      (layerExpr ρ (w.take ℓ.pos) (w.drop (ℓ.pos + ℓ.op.input.length)) ℓ.op)) i t) =
      [match ℓ.op with
        | .read b => (Fin.natAdd T.signature.coupons (ρ.letter b), fr t)
        | .role k => (Fin.castAdd T.letters (ρ.coupon k), f i)] := by
  refine (atoms_decorateL_castExpr f fr _ _ _ i t).trans ?_
  unfold layerExpr
  refine (atoms_decorateL_castExpr f fr _ _ _ i t).trans ?_
  obtain ⟨pos, op⟩ := ℓ
  cases op with
  | read b =>
    show [] ++ PExpr.atoms (castP (withReaders_input_reader T.signature (ρ.letter b))
      (withReaders_output_reader T.signature (ρ.letter b))
      (PExpr.atom (Fin.natAdd T.signature.coupons (ρ.letter b), fr t) : RefExprL (withReaders T.signature) nC _ _)) ++
        [] = _
    rw [List.append_nil, List.nil_append, atoms_castP]
    rfl
  | role k =>
    show [] ++ PExpr.atoms (decorateL f fr (castExpr (ρ.input_eq k) (ρ.output_eq k) (Expr.coupon (ρ.coupon k))) i t) ++
      [] = _
    rw [List.append_nil, List.nil_append]
    refine (atoms_decorateL_castExpr f fr _ _ _ i t).trans ?_
    show PExpr.atoms (castP (withReaders_input_coupon T.signature (ρ.coupon k))
      (withReaders_output_coupon T.signature (ρ.coupon k))
      (PExpr.atom (Fin.castAdd T.letters (ρ.coupon k), f i) : RefExprL (withReaders T.signature) nC _ _)) = _
    rw [atoms_castP]
    rfl

/-- **The atoms of the layers built on a prefix expression, with labelled references**: those of the prefix, then the
labelled atoms of the operations. -/
theorem atomsL_decorateL_foldl (f fr : ℕ → TagRefsL (1 + 2 * N)) (dflt : TagRefsL (1 + 2 * N))
    (w₀ : List (CompiledLetter N)) :
    ∀ (Ls : List (Layer N W)) (w : List (CompiledLetter N))
      (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter))
      (w' : List (CompiledLetter N))
      (e' : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w₀.map ρ.letter) (w'.map ρ.letter))
      (rs : List TagRef) (ls : List (LabRef (1 + 2 * N))) (i t : ℕ),
      Ls.foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩ →
      (∀ j, f (i + couponCount e + j) = (layerRefsSL ρ cfg Ls w rs ls (t + tagCount e)).getD j dflt) →
      (∀ j, fr (t + tagCount e + j) = (layerReaderRefsSL ρ cfg Ls w rs ls (t + tagCount e)).getD j dflt) →
      PExpr.atoms (decorateL f fr e' i t) =
        PExpr.atoms (decorateL f fr e i t) ++
          (layerOpsSL ρ cfg Ls w rs ls (t + tagCount e)).map fun r => opAtomL ρ r.2.1 r.2.2.1 r.2.2.2
  | [], w, e, w', e', rs, ls, i, t, h, _, _ => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    cases h
    simp [layerOpsSL]
  | ℓ :: Ls, w, e, w', e', rs, ls, i, t, h, hf, hfr => by
    simp only [List.foldl_cons] at h
    by_cases hfit : ℓ.Fits w
    swap
    · have hstep : buildStep ρ w₀ (some ⟨w, e⟩) ℓ = none := by simp [buildStep, hfit]
      rw [hstep] at h
      have : Ls.foldl (buildStep ρ w₀) none = none := by
        clear h hf hfr; induction Ls with
        | nil => rfl
        | cons x Ls ih => simpa [buildStep] using ih
      rw [this] at h
      exact absurd h (by simp)
    simp only [buildStep, hfit, ↓reduceDIte] at h
    have hX := atoms_decorateL_layer ρ f fr w ℓ hfit (i + couponCount e) (t + tagCount e)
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
      have e1 : ∀ X : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w.map ρ.letter)
          ((Layer.apply ρ.words ⟨pos, .read b⟩ w).map ρ.letter), couponCount X = 0 →
          couponCount (SymPlGH.Evaluation.Odd.Record.Expr.comp e X) = couponCount e := by
        intro X hX'; simp only [couponCount, hX', add_zero]
      have e2 : ∀ X : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w.map ρ.letter)
          ((Layer.apply ρ.words ⟨pos, .read b⟩ w).map ρ.letter), tagCount X = 1 →
          t + tagCount (SymPlGH.Evaluation.Odd.Record.Expr.comp e X) = t + tagCount e + 1 := by
        intro X hX'; simp only [tagCount, hX']; omega
      have hsame : Layer.apply ρ.words ⟨pos, .read b⟩ w = w := by
        have hsplit := Layer.split_of_fits ⟨pos, .read b⟩ w hfit
        simpa [Layer.apply, LayerOp.output, LayerOp.input] using hsplit
      have hRefs : ∀ rs' ls' t₁, layerRefsSL ρ cfg Ls (Layer.apply ρ.words ⟨pos, .read b⟩ w) rs' ls' t₁ =
          layerRefsSL ρ cfg Ls w rs' ls' t₁ := by intro rs' ls' t₁; rw [hsame]
      have hRRefs : ∀ rs' ls' t₁, layerReaderRefsSL ρ cfg Ls (Layer.apply ρ.words ⟨pos, .read b⟩ w) rs' ls' t₁ =
          layerReaderRefsSL ρ cfg Ls w rs' ls' t₁ := by intro rs' ls' t₁; rw [hsame]
      have hOps : ∀ rs' ls' t₁, layerOpsSL ρ cfg Ls (Layer.apply ρ.words ⟨pos, .read b⟩ w) rs' ls' t₁ =
          layerOpsSL ρ cfg Ls w rs' ls' t₁ := by intro rs' ls' t₁; rw [hsame]
      have hIH := atomsL_decorateL_foldl f fr dflt w₀ Ls _ _ w' e' (rs.set pos (false, t + tagCount e))
        (ls.set pos (tagLab (false, t + tagCount e))) i t h
        (fun j => by rw [e1 _ hcX, e2 _ htX, hRefs]; exact hf j)
        (fun j => by
          rw [e2 _ htX, hRRefs, show t + tagCount e + 1 + j = t + tagCount e + (j + 1) by omega]
          exact hfr (j + 1))
      have h0 := hfr 0
      simp only [add_zero, layerReaderRefsSL, List.getD_cons_zero] at h0
      rw [hIH, e2 _ htX, hOps]
      show PExpr.atoms (decorateL f fr e i t) ++ PExpr.atoms (decorateL f fr _ (i + couponCount e) (t + tagCount e)) ++
        _ = _
      rw [hX]
      simp only [layerOpsSL, List.map_cons, opAtomL, h0, List.append_assoc, List.singleton_append]
    | role k =>
      have hcX : couponCount (castExpr (v' := (Layer.apply ρ.words ⟨pos, .role k⟩ w).map ρ.letter)
          (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role k⟩ w hfit)) rfl
          (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.role k : LayerOp N W).input.length)) (.role k))) = 1 :=
        (couponCount_castExpr _ _ _).trans (couponCount_layerExpr ρ _ _ (.role k))
      have htX : tagCount (castExpr (v' := (Layer.apply ρ.words ⟨pos, .role k⟩ w).map ρ.letter)
          (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role k⟩ w hfit)) rfl
          (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.role k : LayerOp N W).input.length)) (.role k))) = 0 :=
        (tagCount_castExpr _ _ _).trans (tagCount_layerExpr_match ρ _ _ (.role k))
      have e1 : ∀ X : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w.map ρ.letter)
          ((Layer.apply ρ.words ⟨pos, .role k⟩ w).map ρ.letter), couponCount X = 1 →
          couponCount (SymPlGH.Evaluation.Odd.Record.Expr.comp e X) = couponCount e + 1 := by
        intro X hX'; simp only [couponCount, hX']
      have e2 : ∀ X : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w.map ρ.letter)
          ((Layer.apply ρ.words ⟨pos, .role k⟩ w).map ρ.letter), tagCount X = 0 →
          t + tagCount (SymPlGH.Evaluation.Odd.Record.Expr.comp e X) = t + tagCount e := by
        intro X hX'; simp only [tagCount, hX', add_zero]
      have hIH := atomsL_decorateL_foldl f fr dflt w₀ Ls _ _ w' e'
        (rs.take pos ++ cfg.out k (inRefs pos k.input.length rs) (t + tagCount e) ++ rs.drop (pos + k.input.length))
        (ls.take pos ++ outLabs ρ.words k (cfg.refs k (inRefs pos k.input.length rs) (t + tagCount e)) ++
          ls.drop (pos + k.input.length)) i t h
        (fun j => by
          rw [e1 _ hcX, e2 _ htX, show i + (couponCount e + 1) + j = i + couponCount e + (j + 1) by omega]
          exact hf (j + 1))
        (fun j => by rw [e2 _ htX]; exact hfr j)
      have h0 := hf 0
      simp only [add_zero, layerRefsSL, List.getD_cons_zero] at h0
      rw [hIH, e2 _ htX]
      show PExpr.atoms (decorateL f fr e i t) ++ PExpr.atoms (decorateL f fr _ (i + couponCount e) (t + tagCount e)) ++
        _ = _
      rw [hX]
      simp only [layerOpsSL, List.map_cons, opAtomL, h0, List.append_assoc, List.singleton_append]

/-- **The atoms of the compiled expression with labelled references are its labelled atoms**, when the layers run from
`[A]` to the empty word. -/
theorem atoms_compiledRefExprL (groups : List (Group N W))
    (hfit : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) :
    PExpr.atoms (compiledRefExprL ρ cfg groups) = compiledAtomsSL ρ cfg groups := by
  obtain ⟨e', he'⟩ := foldl_buildStep_of_run ρ [.even] _ [.even] (Expr.id _) [] hfit
  have hb : buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], e'⟩ := he'
  have hrest : compiledRest ρ groups = castExpr (ρ.output_eq .root).symm rfl e' := by
    unfold compiledRest; rw [hb]
  have hroot : couponCount (rootExpr ρ) = 1 := couponCount_castExpr _ _ _
  have hrootT : tagCount (rootExpr ρ) = 0 := tagCount_castExpr _ _ _
  set f := compiledRefsL ρ cfg groups with hfdef
  set fr := compiledReaderRefsL ρ cfg groups with hfrdef
  have hL := atomsL_decorateL_foldl ρ cfg f fr (rootRefsL cfg) [.even] (groups.flatMap (Group.layers ρ.words)) [.even]
    (Expr.id _) [] e' [(false, 0)] [codeLab unitTrCode] (0 + 1) (0 + 0) he'
    (fun j => by
      rw [hfdef]
      simp only [couponCount, tagCount, compiledRefsL]
      rw [show 0 + 1 + 0 + j = j + 1 by omega, List.getD_cons_succ])
    (fun j => by
      rw [hfrdef]
      simp only [tagCount, compiledReaderRefsL]
      rw [show 0 + 0 + 0 + j = j by omega])
  have hA : PExpr.atoms (decorateL f fr (rootExpr ρ) 0 0) =
      [(Fin.castAdd T.letters (ρ.coupon .root), rootRefsL cfg)] := by
    refine (atoms_decorateL_castExpr f fr (ρ.input_eq .root) rfl (Expr.coupon (ρ.coupon .root)) 0 0).trans ?_
    show PExpr.atoms (castP (withReaders_input_coupon T.signature (ρ.coupon .root))
      (withReaders_output_coupon T.signature (ρ.coupon .root))
      (PExpr.atom (Fin.castAdd T.letters (ρ.coupon .root), f 0) :
        RefExprL (withReaders T.signature) (1 + 2 * N) _ _)) = _
    rw [atoms_castP]
    rfl
  have hB : PExpr.atoms (decorateL f fr (compiledRest ρ groups) (0 + couponCount (rootExpr ρ))
      (0 + tagCount (rootExpr ρ))) =
      (layerOpsSL ρ cfg (groups.flatMap (Group.layers ρ.words)) [.even] [(false, 0)] [codeLab unitTrCode] 0).map
        fun r => opAtomL ρ r.2.1 r.2.2.1 r.2.2.2 := by
    rw [hroot, hrootT, hrest]
    refine (atoms_decorateL_castExpr f fr _ _ e' _ _).trans ?_
    rw [hL]
    rfl
  show PExpr.atoms (decorateL f fr (rootExpr ρ) 0 0) ++
    PExpr.atoms (decorateL f fr (compiledRest ρ groups) (0 + couponCount (rootExpr ρ)) (0 + tagCount (rootExpr ρ))) = _
  rw [hA, hB]
  rfl

end Atoms

section Fold

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ) (x₀ : J₀)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2) (hinj : ∀ k, roleOf (ρ.coupon k) = k) (cfg : ConfigRule N W)

include hinj in
/-- **Coherence along the layers**: when the prefix expression is coherent along a path and propagates it to the label
path of the label references of its word, the expression after the layers is coherent along the path. -/
theorem localOK_decorateL_foldl {kt : ℕ} (t : Fin kt → Fin d) (f fr : ℕ → TagRefsL (1 + 2 * N))
    (dflt : TagRefsL (1 + 2 * N)) (w₀ : List (CompiledLetter N)) (P : LabelProp.Path J₀ (w₀.map ρ.letter)) :
    ∀ (Ls : List (Layer N W)) (w : List (CompiledLetter N))
      (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter))
      (w' : List (CompiledLetter N))
      (e' : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w₀.map ρ.letter) (w'.map ρ.letter))
      (rs : List TagRef) (ls : List (LabRef (1 + 2 * N))) (i t' : ℕ),
      Ls.foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩ →
      (∀ j, f (i + couponCount e + j) = (layerRefsSL ρ cfg Ls w rs ls (t' + tagCount e)).getD j dflt) →
      (∀ j, fr (t' + tagCount e + j) = (layerReaderRefsSL ρ cfg Ls w rs ls (t' + tagCount e)).getD j dflt) →
      (∀ ℓ ∈ Ls, ∀ b, ℓ.op = .read b → IsSortT ρ (ρ.letter b)) →
      ls.length = w.length →
      LocalOK (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
        (atomMatL (sOf ρ) (matAtLc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par)
          (List.ofFn t, List.ofFn t)) (decorateL f fr e i t') P →
      (∀ r, prop (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t) (decorateL f fr e i
          t') P =
        some r → r = wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀ (ls.map (refLab (List.ofFn t, List.ofFn t)))) →
      LocalOK (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
        (atomMatL (sOf ρ) (matAtLc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par)
          (List.ofFn t, List.ofFn t)) (decorateL f fr e' i t') P
  | [], w, e, w', e', rs, ls, i, t', h, _, _, _, _, hloc, _ => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    cases h
    exact hloc
  | ℓ :: Ls, w, e, w', e', rs, ls, i, t', h, hf, hfr, hsort, hls, hloc, hprop => by
    simp only [List.foldl_cons] at h
    by_cases hfit : ℓ.Fits w
    swap
    · have hstep : buildStep ρ w₀ (some ⟨w, e⟩) ℓ = none := by simp [buildStep, hfit]
      rw [hstep] at h
      have : Ls.foldl (buildStep ρ w₀) none = none := by
        clear h hf hfr hsort hloc hprop; induction Ls with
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
      have hb := hsort _ List.mem_cons_self b rfl
      have h0 := hfr 0
      simp only [add_zero, layerReaderRefsSL, List.getD_cons_zero] at h0
      have hL := layer_read ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par t b hb pos w hfit ls hls
          f fr
        (i + couponCount e) (t' + tagCount e) (t' + tagCount e) h0
      have e1 : ∀ X : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w.map ρ.letter)
          ((Layer.apply ρ.words ⟨pos, .read b⟩ w).map ρ.letter), couponCount X = 0 →
          couponCount (SymPlGH.Evaluation.Odd.Record.Expr.comp e X) = couponCount e := by
        intro X hX; simp only [couponCount, hX, add_zero]
      have e2 : ∀ X : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w.map ρ.letter)
          ((Layer.apply ρ.words ⟨pos, .read b⟩ w).map ρ.letter), tagCount X = 1 →
          t' + tagCount (SymPlGH.Evaluation.Odd.Record.Expr.comp e X) = t' + tagCount e + 1 := by
        intro X hX; simp only [tagCount, hX]; omega
      have hRefs : ∀ rs' ls' t₁, layerRefsSL ρ cfg Ls (Layer.apply ρ.words ⟨pos, .read b⟩ w) rs' ls' t₁ =
          layerRefsSL ρ cfg Ls w rs' ls' t₁ := by intro rs' ls' t₁; rw [hsame]
      have hRRefs : ∀ rs' ls' t₁, layerReaderRefsSL ρ cfg Ls (Layer.apply ρ.words ⟨pos, .read b⟩ w) rs' ls' t₁ =
          layerReaderRefsSL ρ cfg Ls w rs' ls' t₁ := by intro rs' ls' t₁; rw [hsame]
      refine localOK_decorateL_foldl t f fr dflt w₀ P Ls _ _ w' e' (rs.set pos (false, t' + tagCount e))
        (ls.set pos (tagLab (false, t' + tagCount e))) i t' h
        (fun j => by rw [e1 _ hcX, e2 _ htX, hRefs]; exact hf j)
        (fun j => by
          rw [e2 _ htX, hRRefs, show t' + tagCount e + 1 + j = t' + tagCount e + (j + 1) by omega]
          exact hfr (j + 1))
        (fun ℓ' hℓ' b' hb' => hsort ℓ' (List.mem_cons_of_mem _ hℓ') b' hb')
        (by rw [List.length_set, hsame]; exact hls) ⟨hloc, fun r hr => by rw [hprop r hr]; exact hL.1⟩ ?_
      intro r₁ hr₁
      simp only [decorateL, prop, Option.bind_eq_some_iff] at hr₁
      obtain ⟨r, hr, hr₁⟩ := hr₁
      rw [hprop r hr] at hr₁
      exact hL.2 r₁ hr₁
    | role k =>
      have hcX : couponCount (castExpr (v' := (Layer.apply ρ.words ⟨pos, .role k⟩ w).map ρ.letter)
          (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role k⟩ w hfit)) rfl
          (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.role k : LayerOp N W).input.length)) (.role k))) = 1 :=
        (couponCount_castExpr _ _ _).trans (couponCount_layerExpr ρ _ _ (.role k))
      have htX : tagCount (castExpr (v' := (Layer.apply ρ.words ⟨pos, .role k⟩ w).map ρ.letter)
          (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role k⟩ w hfit)) rfl
          (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.role k : LayerOp N W).input.length)) (.role k))) = 0 :=
        (tagCount_castExpr _ _ _).trans (tagCount_layerExpr_match ρ _ _ (.role k))
      have h0 := hf 0
      simp only [add_zero, layerRefsSL, List.getD_cons_zero] at h0
      have hL := layer_role ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par hinj t k pos w hfit ls hls
        (cfg.refs k (inRefs pos k.input.length rs) (t' + tagCount e)) f fr (i + couponCount e) (t' + tagCount e) h0
      have e1 : ∀ X : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w.map ρ.letter)
          ((Layer.apply ρ.words ⟨pos, .role k⟩ w).map ρ.letter), couponCount X = 1 →
          couponCount (SymPlGH.Evaluation.Odd.Record.Expr.comp e X) = couponCount e + 1 := by
        intro X hX; simp only [couponCount, hX]
      have e2 : ∀ X : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w.map ρ.letter)
          ((Layer.apply ρ.words ⟨pos, .role k⟩ w).map ρ.letter), tagCount X = 0 →
          t' + tagCount (SymPlGH.Evaluation.Odd.Record.Expr.comp e X) = t' + tagCount e := by
        intro X hX; simp only [tagCount, hX, add_zero]
      have hlen : (ls.take pos ++ outLabs ρ.words k (cfg.refs k (inRefs pos k.input.length rs) (t' + tagCount e)) ++
          ls.drop (pos + k.input.length)).length = (Layer.apply ρ.words ⟨pos, .role k⟩ w).length := by
        have hp := hfit.1
        simp only [LayerOp.input] at hp
        simp only [Layer.apply, LayerOp.output, LayerOp.input, List.length_append, List.length_take, List.length_drop,
          outLabs_length, hls]
      refine localOK_decorateL_foldl t f fr dflt w₀ P Ls _ _ w' e'
        (rs.take pos ++ cfg.out k (inRefs pos k.input.length rs) (t' + tagCount e) ++ rs.drop (pos + k.input.length))
        (ls.take pos ++ outLabs ρ.words k (cfg.refs k (inRefs pos k.input.length rs) (t' + tagCount e)) ++
          ls.drop (pos + k.input.length)) i t' h
        (fun j => by
          rw [e1 _ hcX, e2 _ htX, show i + (couponCount e + 1) + j = i + couponCount e + (j + 1) by omega]
          exact hf (j + 1))
        (fun j => by rw [e2 _ htX]; exact hfr j)
        (fun ℓ' hℓ' b' hb' => hsort ℓ' (List.mem_cons_of_mem _ hℓ') b' hb') hlen
        ⟨hloc, fun r hr => by rw [hprop r hr]; exact hL.1⟩ ?_
      intro r₁ hr₁
      simp only [decorateL, prop, Option.bind_eq_some_iff] at hr₁
      obtain ⟨r, hr, hr₁⟩ := hr₁
      rw [hprop r hr] at hr₁
      exact hL.2 r₁ hr₁

include hinj in
/-- **The compiled expression with labelled references is coherent along the propagation from the exterior label**:
the root at the exterior label, then the layers along the label paths of the label references of the words. -/
theorem localOK_compiledRefExprL {kt : ℕ} (t : Fin kt → Fin d) (groups : List (Group N W))
    (hfit : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) :
    LocalOK (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
      (atomMatL (sOf ρ) (matAtLc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par)
        (List.ofFn t, List.ofFn t)) (compiledRefExprL ρ cfg groups) (atLabel x₀) := by
  obtain ⟨e', he'⟩ := foldl_buildStep_of_run ρ [.even] _ [.even] (Expr.id _) [] hfit
  have hb : buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], e'⟩ := he'
  have hrest : compiledRest ρ groups = castExpr (ρ.output_eq .root).symm rfl e' := by
    unfold compiledRest; rw [hb]
  have hroot : couponCount (rootExpr ρ) = 1 := couponCount_castExpr _ _ _
  have hrootT : tagCount (rootExpr ρ) = 0 := tagCount_castExpr _ _ _
  have hx : (atLabel x₀ : LabelProp.Path J₀ ([] : List (Fin T.letters))) =
      wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀ ([] : List (LabVal d (1 + 2 * N))) := by
    funext i; simp [atLabel, wiresPath_apply]
  set f := compiledRefsL ρ cfg groups with hfdef
  set fr := compiledReaderRefsL ρ cfg groups with hfrdef
  show LocalOK _ _ (PExpr.comp (decorateL f fr (rootExpr ρ) 0 0)
    (decorateL f fr (compiledRest ρ groups) (0 + couponCount (rootExpr ρ)) (0 + tagCount (rootExpr ρ)))) _
  rw [hx]
  refine ⟨?_, fun r hr => ?_⟩
  · refine localOK_decorateL_castExpr_wires (ρ := ρ) (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    show LocalOK _ _ (castP (withReaders_input_coupon T.signature (ρ.coupon .root))
      (withReaders_output_coupon T.signature (ρ.coupon .root))
      (PExpr.atom (Fin.castAdd T.letters (ρ.coupon .root), f 0) : RefExprL (withReaders T.signature) (1 + 2 * N) _ _)) _
    refine localOK_castP_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    exact localOK_atomL ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par t
      (Fin.castAdd T.letters (ρ.coupon .root), rootRefsL cfg) (by rw [withReaders_input_coupon, ρ.input_eq]; rfl)
      (by simp [rootRefsL])
  · have hr' : r = wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀
        ([codeLab unitTrCode].map (refLab (List.ofFn t, List.ofFn t))) := by
      revert r hr
      refine prop_decorateL_castExpr_wires (ρ := ρ) (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
      show ∀ r, prop _ (castP (withReaders_input_coupon T.signature (ρ.coupon .root))
        (withReaders_output_coupon T.signature (ρ.coupon .root))
        (PExpr.atom (Fin.castAdd T.letters (ρ.coupon .root), f 0) : RefExprL (withReaders T.signature) (1 + 2 * N) _ _))
          _ = some r → _
      refine prop_castP_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
      intro r hr
      exact fibreLawP_out_role ρ roleOf lineR (tagSteps tagTr) hinj (List.ofFn t, List.ofFn t) .root cfg.root _ _ r rfl hr
    rw [hr', hrest]
    refine localOK_decorateL_castExpr_wires (ρ := ρ) (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    rw [hroot, hrootT]
    exact localOK_decorateL_foldl ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par hinj cfg t f fr
      (rootRefsL cfg) [.even] _ (groups.flatMap (Group.layers ρ.words)) [.even] (Expr.id _) [] e' [(false, 0)]
      [codeLab unitTrCode] (0 + 1) (0 + 0) he'
      (fun j => by
        rw [hfdef]
        simp only [couponCount, tagCount, compiledRefsL]
        rw [show 0 + 1 + 0 + j = j + 1 by omega, List.getD_cons_succ])
      (fun j => by
        rw [hfrdef]
        simp only [tagCount, compiledReaderRefsL]
        rw [show 0 + 0 + 0 + j = j by omega])
      (layers_read_isSortT ρ groups) rfl trivial (fun r hr => (Option.some.inj hr).symm)

variable (hcov : ∀ c, ρ.coupon (roleOf c) = c)

include hinj hcov in
/-- **The labelled record identity** (Lemma 17.27): at a tuple of tags, the value of the labelled template of
the compiled expression is the labelled evaluation of the compiled expression with its labelled references, its atoms
at their labelled strand matrices, at the exterior label. -/
theorem compiledTemplateSL_eq_lvalB {kt : ℕ} (t : Fin kt → Fin d) (groups : List (Group N W))
    (hfit : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) :
    refTemplateValueL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
        (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) par (List.ofFn t, List.ofFn t)
        (compiledTemplateSL ρ cfg (sOf ρ) (couponLLc ρ roleOf (d := d) (nJ := nJ))
          (readerLLc ρ roleOf (d := d) (nJ := nJ)) groups) =
      lvalB (fun a => compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (forgetL a))
        (compiledRefExprL ρ cfg groups) (atLabel x₀, ()) (atLabel x₀, ()) := by
  rw [← template_compiledRefExprL ρ cfg (sOf ρ) (couponLLc ρ roleOf (d := d) (nJ := nJ))
    (readerLLc ρ roleOf (d := d) (nJ := nJ)) groups hfit]
  rw [refTemplateValueL_eq_value (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) (sOf ρ)
    (progsLc ρ roleOf (d := d) (nJ := nJ)) (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) par
    (matAtLc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par)
    (ribbonFormAtL_cells ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par hcov)]
  exact value_eq_lvalB_local (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t) _ _ x₀
    (localOK_compiledRefExprL ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par hinj cfg t groups hfit)

end Fold

/-! ## The reading -/

section Reading

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {σ' : Fin T.letters → ι} {κ : Lp.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ) (x₀ : J₀)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)
  {S : Set (RefAtom (withReaders T.signature))} {kt : ℕ} {Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)}
  {legs : RefAtom (withReaders T.signature) → ℕ} {idx : ∀ a, Fin (legs a) → ℕ}
  {Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ}
  {Gm : ∀ a : RefAtom (withReaders T.signature), Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
    (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) (kWord (legs a)))}
  {cL : ∀ ℓ : LineLetter N, J₀ → Fin (strandDim (d := sd) (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ)))}

end Reading

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
