module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelPrefixStates

/-!
# Coherence of local matrices along the labelled prefix states, for any labelled tables

See Lemmas 17.26 and 17.27.

The propagation of the labels through the decorated prefix states depends only on the law of the labelled tables. So
for labelled tables of any coordinates and coefficients whose law is the fibre law of the labelled atoms at a pair of
tuples (`hlaw`), and local matrices coherent at every labelled atom along the label path of its label references
(`hatom`), the layers are coherent and propagate the label path of the label references of the word
(`qLayer_role`, `qLayer_read`, `qLocalOK_prop_decorateL_foldl`), the decorated prefix state of the first groups is
coherent along the propagation from every exterior label (`qLocalOK_prop_prefixExpr`), and its labelled evaluation at
the exterior label is the value with the local matrices at the label path of the label references of its word, zero at
the other paths (`qLvalB_prefixExpr`). The local matrices read at the label paths of the label references
(`refLocMat`) are coherent at every labelled atom (`refLocMat_localOK`).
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

section Generic

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀) (x₀ : J₀)
  {dim : Fin T.letters → ℕ} {K : Type} [CommRing K]
  (Tb : LabelledTables (RefAtomL (withReaders T.signature) (1 + 2 * N)) (fun a => (withReaders T.signature).input a.1)
    (fun a => (withReaders T.signature).output a.1) dim K J₀)
  (Mloc : ∀ a : RefAtomL (withReaders T.signature) (1 + 2 * N),
    Matrix (WordIdx dim ((withReaders T.signature).output a.1)) (WordIdx dim ((withReaders T.signature).input a.1)) K)

/-- Local correctness of the type Q decorated cast expression. -/
theorem qLocalOK_decorateL_castExpr_wires {nC : ℕ}
    (Tb' : LabelledTables (RefAtomL (withReaders T.signature) nC) (fun a => (withReaders T.signature).input a.1)
      (fun a => (withReaders T.signature).output a.1) dim K J₀)
    (M : ∀ a : RefAtomL (withReaders T.signature) nC, Matrix (WordIdx dim ((withReaders T.signature).output a.1))
      (WordIdx dim ((withReaders T.signature).input a.1)) K) {D' nC' : ℕ} [NeZero D'] {Gl : Type} [_root_.Group Gl]
    [MulAction Gl J₀] (tagS : Fin D' → Gl) (codeS : Fin nC' → Gl) (f fr : ℕ → TagRefsL nC)
    {u u' v v' : List (Fin T.letters)} {hu : u = u'} {hv : v = v'} (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature
      u v)
    (i t' : ℕ) (x : J₀) (vs : List (LabVal D' nC'))
    (h : LocalOK Tb' M (decorateL f fr e i t') (wiresPath tagS codeS x vs)) :
    LocalOK Tb' M (decorateL f fr (castExpr hu hv e) i t') (wiresPath tagS codeS x vs) := by
  subst hu; subst hv; exact h

/-- Label propagation through the type Q decorated cast expression. -/
theorem qProp_decorateL_castExpr_wires {nC : ℕ}
    (Tb' : LabelledTables (RefAtomL (withReaders T.signature) nC) (fun a => (withReaders T.signature).input a.1)
      (fun a => (withReaders T.signature).output a.1) dim K J₀)
    {D' nC' : ℕ} [NeZero D'] {Gl : Type} [_root_.Group Gl] [MulAction Gl J₀] (tagS : Fin D' → Gl)
    (codeS : Fin nC' → Gl) (f fr : ℕ → TagRefsL nC) {u u' v v' : List (Fin T.letters)} {hu : u = u'} {hv : v = v'}
    (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature u v) (i t' : ℕ) (x y : J₀) (vs us : List (LabVal D' nC'))
    (h : ∀ r, prop Tb' (decorateL f fr e i t') (wiresPath tagS codeS x vs) = some r → r = wiresPath tagS codeS y us) :
    ∀ r, prop Tb' (decorateL f fr (castExpr hu hv e) i t') (wiresPath tagS codeS x vs) = some r →
      r = wiresPath tagS codeS y us := by
  subst hu; subst hv; exact h

variable (zz : List (Fin d) × List (Fin d))

/-- **The local matrix of a labelled atom at a label path of its input**: its block at the path and the path the law
propagates it to, zero where the law rejects it. -/
def locAtPath (a : RefAtomL (withReaders T.signature) (1 + 2 * N)) (p : Path J₀ ((withReaders T.signature).input a.1)) :
    Matrix (WordIdx dim ((withReaders T.signature).output a.1)) (WordIdx dim ((withReaders T.signature).input a.1)) K :=
  match Tb.law a p with
  | some q => Tb.blk a p q
  | none => 0

/-- **The local matrix of a labelled atom at the label path of its label references** from an exterior label. -/
def refLocMat (a : RefAtomL (withReaders T.signature) (1 + 2 * N)) :
    Matrix (WordIdx dim ((withReaders T.signature).output a.1)) (WordIdx dim ((withReaders T.signature).input a.1)) K :=
  locAtPath Tb a (wiresPath (tagSteps tagTr) (codeTrOf lineR)
    (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (a.2.2.1.map (refLab zz))) (a.2.2.2.map (refLab zz)))

/-- The local matrices at paths are locally correct. -/
theorem localOK_locAtPath (a : RefAtomL (withReaders T.signature) (1 + 2 * N))
    (p : Path J₀ ((withReaders T.signature).input a.1)) (M : ∀ a : RefAtomL (withReaders T.signature) (1 + 2 * N),
      Matrix (WordIdx dim ((withReaders T.signature).output a.1)) (WordIdx dim ((withReaders T.signature).input a.1)) K)
    (hM : M a = locAtPath Tb a p) : LocalOK Tb M (.atom a) p := by
  simp only [LocalOK, hM, locAtPath]
  cases Tb.law a p <;> rfl

/-- **The local matrices at the label paths of the label references are coherent at every labelled atom.** -/
theorem refLocMat_localOK (a : RefAtomL (withReaders T.signature) (1 + 2 * N)) :
    LocalOK Tb (refLocMat tagTr lineR x₀ Tb zz) (.atom a) (wiresPath (tagSteps tagTr) (codeTrOf lineR)
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (a.2.2.1.map (refLab zz))) (a.2.2.2.map (refLab zz))) :=
  localOK_locAtPath Tb a _ _ rfl

variable (hinj : ∀ k, roleOf (ρ.coupon k) = k)
  (hlaw : ∀ a p, Tb.law a p = fibreLawP lineR (tagSteps tagTr) ρ roleOf zz (forgetL a) p)
  (hatom : ∀ a : RefAtomL (withReaders T.signature) (1 + 2 * N),
    a.2.2.2.length = ((withReaders T.signature).input a.1).length → a.2.2.2.length ≤ 2 →
    LocalOK Tb Mloc (.atom a) (wiresPath (tagSteps tagTr) (codeTrOf lineR)
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (a.2.2.1.map (refLab zz))) (a.2.2.2.map (refLab zz))))
  (cfg : ConfigRule N W)

include ρ roleOf hinj hlaw hatom in
/-- **A layer of a role is coherent along the label path of the wires of its word and propagates it** to the label
path in which the label references of its inputs are replaced by those of its outputs. -/
theorem qLayer_role (k : CompiledRole N W) (pos : ℕ) (w : List (CompiledLetter N))
    (hfit : (⟨pos, .role k⟩ : Layer N W).Fits w) (ls : List (LabRef (1 + 2 * N))) (hls : ls.length = w.length)
    (refs : TagRefs) (f fr : ℕ → TagRefsL (1 + 2 * N)) (i t' : ℕ)
    (hf : f i = (refs, ls.take pos, (ls.drop pos).take k.input.length)) :
    LocalOK Tb
        Mloc
        (decorateL f fr (castExpr (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role k⟩ w hfit)) rfl
          (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.role k : LayerOp N W).input.length)) (.role k))) i t')
        (wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀ (ls.map (refLab zz))) ∧
      ∀ r, prop Tb
          (decorateL f fr (castExpr (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .role k⟩ w hfit)) rfl
            (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.role k : LayerOp N W).input.length)) (.role k))) i t')
          (wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀ (ls.map (refLab zz))) = some r →
        r = wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀
          ((ls.take pos ++ outLabs ρ.words k refs ++ ls.drop (pos + k.input.length)).map
            (refLab zz)) := by
  have hpos : pos + k.input.length ≤ ls.length := hls ▸ hfit.1
  have hL : ((w.take pos).map ρ.letter).length = pos := by simp; omega
  have hu : (k.input.map ρ.letter).length = k.input.length := by simp
  have hin : ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))).length = k.input.length := by
    rw [withReaders_input_coupon, ρ.input_eq, List.length_map]
  have hlab : wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀
      ((ls.map (refLab zz)).take pos) =
      wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ ((ls.take pos).map (refLab zz)) := by
    rw [List.map_take]
  have hw : ((ls.map (refLab zz)).drop pos).take
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))).length =
      ((ls.drop pos).take k.input.length).map (refLab zz) := by
    rw [hin, List.map_take, List.map_drop]
  refine ⟨?_, ?_⟩
  · refine qLocalOK_decorateL_castExpr_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    unfold layerExpr
    refine qLocalOK_decorateL_castExpr_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    show LocalOK _ _ (.tensor (.tensor (.id _) (decorateL f fr (opExpr ρ (.role k)) i t')) (.id _)) _
    refine localOK_tensor_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    show LocalOK _ _ (decorateL f fr (castExpr (ρ.input_eq k) (ρ.output_eq k) (Expr.coupon (ρ.coupon k))) i t') _
    refine qLocalOK_decorateL_castExpr_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    show LocalOK _ _ (castP (withReaders_input_coupon T.signature (ρ.coupon k))
      (withReaders_output_coupon T.signature (ρ.coupon k)) (PExpr.atom (Fin.castAdd T.letters (ρ.coupon k), f i) :
        RefExprL (withReaders T.signature) (1 + 2 * N) _ _)) _
    refine localOK_castP_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    rw [hL, hf, wiresPath_take, hlab, hw]
    exact hatom (Fin.castAdd T.letters (ρ.coupon k), refs, ls.take pos, (ls.drop pos).take k.input.length)
      (by simp only [List.length_take, List.length_drop, hin]; omega)
      (by simp only [List.length_take, List.length_drop]; have := input_length_le_two' k; omega)
  · refine qProp_decorateL_castExpr_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    unfold layerExpr
    refine qProp_decorateL_castExpr_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    intro r hr
    have key := prop_tensor_wires (tagSteps tagTr) (codeTrOf lineR)
      Tb (L := (w.take pos).map ρ.letter)
      (R := (w.drop (pos + (LayerOp.role k : LayerOp N W).input.length)).map ρ.letter) (decorateL f fr (opExpr ρ
        (.role k)) i t') x₀
      (ls.map (refLab zz)) ((outLabs ρ.words k refs).map (refLab zz))
      (by simp; omega) (by simp [outLabs_length, LayerOp.output]) ?_ r hr
    · rw [key, hL]
      simp [List.map_append, List.map_take, List.map_drop, LayerOp.input]
    · intro q hq
      rw [hL] at hq ⊢
      revert q hq
      show ∀ q, prop _ (decorateL f fr (castExpr (ρ.input_eq k) (ρ.output_eq k) (Expr.coupon (ρ.coupon k))) i t') _ =
        some q → _
      refine qProp_decorateL_castExpr_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
      show ∀ q, prop _ (castP (withReaders_input_coupon T.signature (ρ.coupon k))
        (withReaders_output_coupon T.signature (ρ.coupon k)) (PExpr.atom (Fin.castAdd T.letters (ρ.coupon k), f i) :
          RefExprL (withReaders T.signature) (1 + 2 * N) _ _)) _ =
          some q → _
      refine prop_castP_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
      intro q' hq'
      rw [hf] at hq'
      exact fibreLawP_out_role ρ roleOf lineR (tagSteps tagTr) hinj zz k refs _ _ q' rfl ((hlaw _ _).symm.trans hq')

include ρ roleOf hinj hlaw hatom in
/-- **A layer of a reader of a sort letter is coherent along the label path of the wires of its word and propagates
it** to the label path in which the label reference of its wire is its own tag. -/
theorem qLayer_read (b : CompiledLetter N) (hb : IsSortT ρ (ρ.letter b)) (pos : ℕ)
    (w : List (CompiledLetter N)) (hfit : (⟨pos, .read b⟩ : Layer N W).Fits w) (ls : List (LabRef (1 + 2 * N)))
    (hls : ls.length = w.length) (f fr : ℕ → TagRefsL (1 + 2 * N)) (i t' r₀ : ℕ)
    (hfr : fr t' = (readerRefs r₀, ls.take pos, (ls.drop pos).take 1)) :
    LocalOK Tb
        Mloc
        (decorateL f fr (castExpr (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .read b⟩ w hfit)) rfl
          (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.read b : LayerOp N W).input.length)) (.read b))) i t')
        (wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀ (ls.map (refLab zz))) ∧
      ∀ r, prop Tb
          (decorateL f fr (castExpr (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, .read b⟩ w hfit)) rfl
            (layerExpr ρ (w.take pos) (w.drop (pos + (LayerOp.read b : LayerOp N W).input.length)) (.read b))) i t')
          (wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀ (ls.map (refLab zz))) = some r →
        r = wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀
          ((ls.set pos (tagLab (false, r₀))).map (refLab zz)) := by
  have hpos : pos + 1 ≤ ls.length := hls ▸ hfit.1
  have hL : ((w.take pos).map ρ.letter).length = pos := by simp; omega
  have hlab : wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀
      ((ls.map (refLab zz)).take pos) =
      wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ ((ls.take pos).map (refLab zz)) := by
    rw [List.map_take]
  have hw : ((ls.map (refLab zz)).drop pos).take
      ((withReaders T.signature).input (Fin.natAdd T.signature.coupons (ρ.letter b))).length =
      ((ls.drop pos).take 1).map (refLab zz) := by
    rw [withReaders_input_reader, List.map_take, List.map_drop]; rfl
  refine ⟨?_, ?_⟩
  · refine qLocalOK_decorateL_castExpr_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    unfold layerExpr
    refine qLocalOK_decorateL_castExpr_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    show LocalOK _ _ (.tensor (.tensor (.id _) (decorateL f fr (Expr.read (ρ.letter b)) i t')) (.id _)) _
    refine localOK_tensor_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    show LocalOK _ _ (castP (withReaders_input_reader T.signature (ρ.letter b))
      (withReaders_output_reader T.signature (ρ.letter b)) (PExpr.atom (Fin.natAdd T.signature.coupons (ρ.letter b),
        fr t') : RefExprL (withReaders T.signature) (1 + 2 * N) _ _)) _
    refine localOK_castP_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    rw [hL, hfr, wiresPath_take, hlab, hw]
    exact hatom (Fin.natAdd T.signature.coupons (ρ.letter b), readerRefs r₀, ls.take pos, (ls.drop pos).take 1)
      (by rw [withReaders_input_reader]; simp; omega) (by simp)
  · refine qProp_decorateL_castExpr_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    unfold layerExpr
    refine qProp_decorateL_castExpr_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    intro r hr
    have key := prop_tensor_wires (tagSteps tagTr) (codeTrOf lineR)
      Tb (L := (w.take pos).map ρ.letter)
      (R := (w.drop (pos + (LayerOp.read b : LayerOp N W).input.length)).map ρ.letter) (decorateL f fr (Expr.read
        (ρ.letter b)) i t') x₀
      (ls.map (refLab zz)) [refLab zz (tagLab (false, r₀))]
      (by simp; omega) rfl ?_ r hr
    · rw [key, hL, List.set_eq_take_append_cons_drop]
      simp [show pos < ls.length by omega, List.map_take, List.map_drop]
      rfl
    · intro q hq
      rw [hL] at hq ⊢
      revert q hq
      show ∀ q, prop _ (castP (withReaders_input_reader T.signature (ρ.letter b))
        (withReaders_output_reader T.signature (ρ.letter b))
          (PExpr.atom (Fin.natAdd T.signature.coupons (ρ.letter b), fr t') : RefExprL (withReaders T.signature) (1 + 2
            * N) _ _)) _ = some q → _
      refine prop_castP_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
      intro q' hq'
      rw [hfr] at hq'
      exact fibreLawP_out_reader ρ roleOf lineR (tagSteps tagTr) zz (ρ.letter b) hb r₀ _ _ q'
        rfl ((hlaw _ _).symm.trans hq')


include ρ roleOf hinj hlaw hatom in
/-- **Coherence and propagation along the layers**: when the prefix expression is coherent along a path and propagates
it to the label path of the label references of its word, and the decorations agree with the labelled references of
the layers on their ranges, the expression after the layers is coherent along the path and propagates it to the label
path of the label references of the word after the layers. -/
theorem qLocalOK_prop_decorateL_foldl (f fr : ℕ → TagRefsL (1 + 2 * N))
    (dflt : TagRefsL (1 + 2 * N)) (w₀ : List (CompiledLetter N)) (P : LabelProp.Path J₀ (w₀.map ρ.letter)) :
    ∀ (Ls : List (Layer N W)) (w : List (CompiledLetter N))
      (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter))
      (w' : List (CompiledLetter N))
      (e' : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w₀.map ρ.letter) (w'.map ρ.letter))
      (rs : List TagRef) (ls : List (LabRef (1 + 2 * N))) (i t' : ℕ),
      Ls.foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩ →
      (∀ j, j < (layerRefsSL ρ cfg Ls w rs ls (t' + tagCount e)).length →
        f (i + couponCount e + j) = (layerRefsSL ρ cfg Ls w rs ls (t' + tagCount e)).getD j dflt) →
      (∀ j, j < (layerReaderRefsSL ρ cfg Ls w rs ls (t' + tagCount e)).length →
        fr (t' + tagCount e + j) = (layerReaderRefsSL ρ cfg Ls w rs ls (t' + tagCount e)).getD j dflt) →
      (∀ ℓ ∈ Ls, ∀ b, ℓ.op = .read b → IsSortT ρ (ρ.letter b)) →
      ls.length = w.length →
      LocalOK Tb
        Mloc (decorateL f fr e i t') P →
      (∀ r, prop Tb (decorateL f fr e i
          t') P =
        some r → r = wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀ (ls.map (refLab zz))) →
      LocalOK Tb
          Mloc (decorateL f fr e' i t') P ∧
        ∀ r, prop Tb
          (decorateL f fr e' i t') P = some r → r = wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀
            ((layersStateSL ρ cfg Ls w rs ls (t' + tagCount e)).2.2.1.map (refLab zz))
  | [], w, e, w', e', rs, ls, i, t', h, _, _, _, _, hloc, hprop => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    cases h
    exact ⟨hloc, hprop⟩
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
      have h0 := hfr 0 (by simp [layerReaderRefsSL])
      simp only [add_zero, layerReaderRefsSL, List.getD_cons_zero] at h0
      have hL := qLayer_read ρ roleOf tagTr lineR x₀ Tb Mloc zz hinj hlaw hatom b hb pos w hfit ls hls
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
      have hSt : ∀ rs' ls' t₁, layersStateSL ρ cfg Ls (Layer.apply ρ.words ⟨pos, .read b⟩ w) rs' ls' t₁ =
          layersStateSL ρ cfg Ls w rs' ls' t₁ := by intro rs' ls' t₁; rw [hsame]
      have hrec := qLocalOK_prop_decorateL_foldl f fr dflt w₀ P Ls _ _ w' e' (rs.set pos (false, t' + tagCount e))
        (ls.set pos (tagLab (false, t' + tagCount e))) i t' h
        (fun j hj => by
          rw [e2 _ htX, hRefs] at hj
          rw [e1 _ hcX, e2 _ htX, hRefs]
          exact hf j (by simpa [layerRefsSL] using hj))
        (fun j hj => by
          rw [e2 _ htX, hRRefs] at hj
          rw [e2 _ htX, hRRefs, show t' + tagCount e + 1 + j = t' + tagCount e + (j + 1) by omega]
          exact hfr (j + 1) (by simp [layerReaderRefsSL]; omega))
        (fun ℓ' hℓ' b' hb' => hsort ℓ' (List.mem_cons_of_mem _ hℓ') b' hb')
        (by rw [List.length_set, hsame]; exact hls) ⟨hloc, fun r hr => by rw [hprop r hr]; exact hL.1⟩ (by
          intro r₁ hr₁
          simp only [decorateL, prop, Option.bind_eq_some_iff] at hr₁
          obtain ⟨r, hr, hr₁⟩ := hr₁
          rw [hprop r hr] at hr₁
          exact hL.2 r₁ hr₁)
      rw [e2 _ htX, hSt] at hrec
      exact hrec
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
      have hL := qLayer_role ρ roleOf tagTr lineR x₀ Tb Mloc zz hinj hlaw hatom k pos w hfit ls hls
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
      have hrec := qLocalOK_prop_decorateL_foldl f fr dflt w₀ P Ls _ _ w' e'
        (rs.take pos ++ cfg.out k (inRefs pos k.input.length rs) (t' + tagCount e) ++ rs.drop (pos + k.input.length))
        (ls.take pos ++ outLabs ρ.words k (cfg.refs k (inRefs pos k.input.length rs) (t' + tagCount e)) ++
          ls.drop (pos + k.input.length)) i t' h
        (fun j hj => by
          rw [e2 _ htX] at hj
          rw [e1 _ hcX, e2 _ htX, show i + (couponCount e + 1) + j = i + couponCount e + (j + 1) by omega]
          exact hf (j + 1) (by simp only [layerRefsSL, List.length_cons]; omega))
        (fun j hj => by
          rw [e2 _ htX] at hj
          rw [e2 _ htX]
          exact hfr j (by simpa [layerReaderRefsSL] using hj))
        (fun ℓ' hℓ' b' hb' => hsort ℓ' (List.mem_cons_of_mem _ hℓ') b' hb') hlen
        ⟨hloc, fun r hr => by rw [hprop r hr]; exact hL.1⟩ (by
          intro r₁ hr₁
          simp only [decorateL, prop, Option.bind_eq_some_iff] at hr₁
          obtain ⟨r, hr, hr₁⟩ := hr₁
          rw [hprop r hr] at hr₁
          exact hL.2 r₁ hr₁)
      rw [e2 _ htX] at hrec
      exact hrec

include ρ roleOf hinj hlaw hatom in
/-- **The decorated prefix state is coherent along the propagation from the exterior label and propagates it** to the
label path of the label references of its word. -/
theorem qLocalOK_prop_prefixExpr (groups : List (Group N W)) (j : ℕ)
    {w : List (CompiledLetter N)}
    (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩) :
    LocalOK Tb
        Mloc
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0)
        (atLabel x₀) ∧
      ∀ r, prop Tb
          (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0)
          (atLabel x₀) = some r →
        r = wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀
          ((layersStateSL ρ cfg ((groups.take j).flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
            [codeLab unitTrCode] 0).2.2.1.map (refLab zz)) := by
  have hall : groups.flatMap (Group.layers ρ.words) =
      (groups.take j).flatMap (Group.layers ρ.words) ++ (groups.drop j).flatMap (Group.layers ρ.words) := by
    rw [← List.flatMap_append, List.take_append_drop]
  have hroot : couponCount (rootExpr ρ) = 1 := couponCount_castExpr _ _ _
  have hrootT : tagCount (rootExpr ρ) = 0 := tagCount_castExpr _ _ _
  have hx : (atLabel x₀ : LabelProp.Path J₀ ([] : List (Fin T.letters))) =
      wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀ ([] : List (LabVal d (1 + 2 * N))) := by
    funext i; simp [atLabel, wiresPath_apply]
  set f := compiledRefsL ρ cfg groups with hfdef
  set fr := compiledReaderRefsL ρ cfg groups with hfrdef
  have hrootOK : LocalOK Tb
      Mloc (decorateL f fr (rootExpr ρ) 0 0)
      (wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀ ([] : List (LabVal d (1 + 2 * N)))) := by
    refine qLocalOK_decorateL_castExpr_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    show LocalOK _ _ (castP (withReaders_input_coupon T.signature (ρ.coupon .root))
      (withReaders_output_coupon T.signature (ρ.coupon .root))
      (PExpr.atom (Fin.castAdd T.letters (ρ.coupon .root), f 0) : RefExprL (withReaders T.signature) (1 + 2 * N) _ _)) _
    refine localOK_castP_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    exact hatom (Fin.castAdd T.letters (ρ.coupon .root), rootRefsL cfg)
      (by rw [withReaders_input_coupon, ρ.input_eq]; rfl) (by simp [rootRefsL])
  have hrootP : ∀ r, prop Tb
      (decorateL f fr (rootExpr ρ) 0 0) (wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀
        ([] : List (LabVal d (1 + 2 * N)))) = some r →
      r = wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀
        ([codeLab unitTrCode].map (refLab zz)) := by
    refine qProp_decorateL_castExpr_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    show ∀ r, prop _ (castP (withReaders_input_coupon T.signature (ρ.coupon .root))
      (withReaders_output_coupon T.signature (ρ.coupon .root))
      (PExpr.atom (Fin.castAdd T.letters (ρ.coupon .root), f 0) : RefExprL (withReaders T.signature) (1 + 2 * N) _ _))
        _ = some r → _
    refine prop_castP_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    intro r hr
    exact fibreLawP_out_role ρ roleOf lineR (tagSteps tagTr) hinj zz .root cfg.root _ _ r rfl ((hlaw _ _).symm.trans hr)
  have hfold := qLocalOK_prop_decorateL_foldl ρ roleOf tagTr lineR x₀ Tb Mloc zz hinj hlaw hatom cfg f fr (rootRefsL
    cfg) [.even]
    (wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀ ([codeLab unitTrCode].map (refLab zz)))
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
    (fun ℓ hℓ b hb' => layers_read_isSortT ρ groups ℓ (by rw [hall]; exact List.mem_append_left _ hℓ) b hb')
    rfl (by simp only [decorateL, LocalOK]) (fun r hr => by
      simp only [decorateL, prop, Option.some.injEq] at hr
      exact hr.symm)
  simp only [tagCount, add_zero] at hfold
  show LocalOK _ _ (PExpr.comp (decorateL f fr (rootExpr ρ) 0 0)
      (decorateL f fr (castExpr (output_root_eq ρ) rfl e) (0 + couponCount (rootExpr ρ)) (0 + tagCount (rootExpr ρ))))
      _ ∧ ∀ r, prop _ (PExpr.comp (decorateL f fr (rootExpr ρ) 0 0)
      (decorateL f fr (castExpr (output_root_eq ρ) rfl e) (0 + couponCount (rootExpr ρ)) (0 + tagCount (rootExpr ρ))))
      _ = some r → _
  rw [hx, hroot, hrootT]
  have hrestOK := qLocalOK_decorateL_castExpr_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR)
    Tb
    Mloc f fr (hu := output_root_eq ρ) (hv := rfl) e (0 + 1) (0 + 0) x₀ _ hfold.1
  have hrestP := qProp_decorateL_castExpr_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR)
    Tb f fr (hu := output_root_eq ρ)
    (hv := rfl) e (0 + 1) (0 + 0) x₀ x₀ _ _ hfold.2
  refine ⟨⟨hrootOK, fun r hr => by rw [hrootP r hr]; exact hrestOK⟩, fun r₁ hr₁ => ?_⟩
  simp only [prop, Option.bind_eq_some_iff] at hr₁
  obtain ⟨r, hr, hr₁⟩ := hr₁
  rw [hrootP r hr] at hr₁
  exact hrestP r₁ hr₁

include ρ roleOf hinj hlaw hatom in
/-- **The labelled prefix state at an exterior label**: at the label path of the label references of its word from the
exterior label, the value of the prefix with its atoms at their local matrices; zero at the other label paths. -/
theorem qLvalB_prefixExpr (groups : List (Group N W)) (j : ℕ)
    {w : List (CompiledLetter N)}
    (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩)
    (q' : LabelProp.Path J₀ (w.map ρ.letter)) (y : WordIdx dim (w.map ρ.letter)) :
    lvalB Tb.blk
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) (q', y)
        (atLabel x₀, ()) =
      if q' = wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀
          ((layersStateSL ρ cfg ((groups.take j).flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
            [codeLab unitTrCode] 0).2.2.1.map (refLab zz)) then
        PExpr.value dim Mloc
          (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) y ()
      else 0 := by
  obtain ⟨hloc,
      hprop⟩ := qLocalOK_prop_prefixExpr ρ roleOf tagTr lineR x₀ Tb Mloc zz hinj hlaw hatom cfg groups j e hb
  have hl : lval Tb
      (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) =
      lvalB Tb.blk
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) :=
    lval_eq_lvalB _ _
  rw [← hl]
  obtain ⟨h₁, h₂⟩ := lval_local Tb
    Mloc _ (atLabel x₀) hloc
  cases hp : prop Tb
      (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0)
      (atLabel x₀) with
  | none =>
    obtain ⟨hv, hl0⟩ := h₁ hp
    rw [hl0 q' y (), hv]
    split_ifs <;> rfl
  | some q =>
    rw [h₂ q hp q' y (), hprop q hp]

include ρ roleOf hinj hlaw in
/-- **The labelled prefix state at an exterior label with the local matrices at the label paths of the label
references**: the value of the prefix with those local matrices at the label path of the label references of its word,
zero at the other label paths. -/
theorem qLvalB_prefixExpr_ref (groups : List (Group N W)) (j : ℕ) {w : List (CompiledLetter N)}
    (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩)
    (q' : LabelProp.Path J₀ (w.map ρ.letter)) (y : WordIdx dim (w.map ρ.letter)) :
    lvalB Tb.blk (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0)
        (q', y) (atLabel x₀, ()) =
      if q' = wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀
          ((layersStateSL ρ cfg ((groups.take j).flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
            [codeLab unitTrCode] 0).2.2.1.map (refLab zz)) then
        PExpr.value dim (refLocMat tagTr lineR x₀ Tb zz)
          (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) y ()
      else 0 :=
  qLvalB_prefixExpr ρ roleOf tagTr lineR x₀ Tb (refLocMat tagTr lineR x₀ Tb zz) zz hinj hlaw
    (fun a _ _ => refLocMat_localOK tagTr lineR x₀ Tb zz a) cfg groups j e hb q' y

end Generic

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
