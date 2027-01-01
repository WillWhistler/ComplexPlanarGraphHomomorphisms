module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledIdentity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelPrefixes

/-!
# The labelled prefix states at every exterior label

See Lemmas 17.27 and 17.26.

* **The state of the references after layers** (`layersStateSL`): the word, the references and the label references
  of its positions after the layers, with the reader count; the labelled references of the roles and readers of
  appended layers are those of the first layers followed by those of the others (`layerRefsSL_append`,
  `layerReaderRefsSL_append`).
* **Coherence and propagation along the layers** (`localOK_prop_decorateL_foldl`): when the decorations agree with the
  labelled references of the layers on their ranges, the expression after the layers is coherent along the path and
  propagates it to the label path of the label references of the word after the layers. With the root this holds for
  the decorated prefix state of the first groups from every exterior label (`localOK_prop_prefixExpr`).
* **The labelled prefix state at an exterior label** (`lvalB_prefixExpr`): at the label path of the label references
  of its word it is the value of the prefix with its atoms at their local matrices, and zero at the other label paths;
  that value is the state of the labelled template of the prefix read at the tuple and the exterior label
  (`value_eq_stateOf_template`).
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

section State

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)

/-- **The references and the label references of the positions of the word after layers**, with the reader
count. -/
def layersStateSL : List (Layer N W) → List (CompiledLetter N) → List TagRef → List (LabRef (1 + 2 * N)) → ℕ →
    List (CompiledLetter N) × List TagRef × List (LabRef (1 + 2 * N)) × ℕ
  | [], w, rs, ls, t => (w, rs, ls, t)
  | ⟨pos, .read _⟩ :: rest, w, rs, ls, t =>
      layersStateSL rest w (rs.set pos (false, t)) (ls.set pos (tagLab (false, t))) (t + 1)
  | ⟨pos, .role k⟩ :: rest, w, rs, ls, t =>
      layersStateSL rest (Layer.apply ρ.words ⟨pos, .role k⟩ w)
        (rs.take pos ++ cfg.out k (inRefs pos k.input.length rs) t ++ rs.drop (pos + k.input.length))
        (ls.take pos ++ outLabs ρ.words k (cfg.refs k (inRefs pos k.input.length rs) t) ++
          ls.drop (pos + k.input.length)) t

/-- **The labelled references of the roles of appended layers**: those of the first layers, then those of the others
from the state after the first. -/
theorem layerRefsSL_append : ∀ (Ls₁ Ls₂ : List (Layer N W)) (w : List (CompiledLetter N)) (rs : List TagRef)
    (ls : List (LabRef (1 + 2 * N))) (t : ℕ),
    layerRefsSL ρ cfg (Ls₁ ++ Ls₂) w rs ls t = layerRefsSL ρ cfg Ls₁ w rs ls t ++
      layerRefsSL ρ cfg Ls₂ (layersStateSL ρ cfg Ls₁ w rs ls t).1 (layersStateSL ρ cfg Ls₁ w rs ls t).2.1
        (layersStateSL ρ cfg Ls₁ w rs ls t).2.2.1 (layersStateSL ρ cfg Ls₁ w rs ls t).2.2.2
  | [], _, _, _, _, _ => rfl
  | ⟨_, .read _⟩ :: rest, Ls₂, _, _, _, _ => by
    simp only [List.cons_append, layerRefsSL, layersStateSL]
    exact layerRefsSL_append rest Ls₂ _ _ _ _
  | ⟨_, .role _⟩ :: rest, Ls₂, _, _, _, _ => by
    simp only [List.cons_append, layerRefsSL, layersStateSL, List.cons_append]
    rw [layerRefsSL_append rest Ls₂]

/-- **The labelled references of the readers of appended layers.** -/
theorem layerReaderRefsSL_append : ∀ (Ls₁ Ls₂ : List (Layer N W)) (w : List (CompiledLetter N)) (rs : List TagRef)
    (ls : List (LabRef (1 + 2 * N))) (t : ℕ),
    layerReaderRefsSL ρ cfg (Ls₁ ++ Ls₂) w rs ls t = layerReaderRefsSL ρ cfg Ls₁ w rs ls t ++
      layerReaderRefsSL ρ cfg Ls₂ (layersStateSL ρ cfg Ls₁ w rs ls t).1 (layersStateSL ρ cfg Ls₁ w rs ls t).2.1
        (layersStateSL ρ cfg Ls₁ w rs ls t).2.2.1 (layersStateSL ρ cfg Ls₁ w rs ls t).2.2.2
  | [], _, _, _, _, _ => rfl
  | ⟨_, .read _⟩ :: rest, Ls₂, _, _, _, _ => by
    simp only [List.cons_append, layerReaderRefsSL, layersStateSL, List.cons_append]
    rw [layerReaderRefsSL_append rest Ls₂]
  | ⟨_, .role _⟩ :: rest, Ls₂, _, _, _, _ => by
    simp only [List.cons_append, layerReaderRefsSL, layersStateSL]
    exact layerReaderRefsSL_append rest Ls₂ _ _ _ _

end State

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
/-- **Coherence and propagation along the layers**: when the prefix expression is coherent along a path and propagates
it to the label path of the label references of its word, and the decorations agree with the labelled references of
the layers on their ranges, the expression after the layers is coherent along the path and propagates it to the label
path of the label references of the word after the layers. -/
theorem localOK_prop_decorateL_foldl {kt : ℕ} (t : Fin kt → Fin d) (f fr : ℕ → TagRefsL (1 + 2 * N))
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
      LocalOK (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
        (atomMatL (sOf ρ) (matAtLc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par)
          (List.ofFn t, List.ofFn t)) (decorateL f fr e i t') P →
      (∀ r, prop (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t) (decorateL f fr e i
          t') P =
        some r → r = wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀ (ls.map (refLab (List.ofFn t, List.ofFn t)))) →
      LocalOK (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
          (atomMatL (sOf ρ) (matAtLc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par)
            (List.ofFn t, List.ofFn t)) (decorateL f fr e' i t') P ∧
        ∀ r, prop (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
          (decorateL f fr e' i t') P = some r → r = wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀
            ((layersStateSL ρ cfg Ls w rs ls (t' + tagCount e)).2.2.1.map (refLab (List.ofFn t, List.ofFn t)))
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
      have hSt : ∀ rs' ls' t₁, layersStateSL ρ cfg Ls (Layer.apply ρ.words ⟨pos, .read b⟩ w) rs' ls' t₁ =
          layersStateSL ρ cfg Ls w rs' ls' t₁ := by intro rs' ls' t₁; rw [hsame]
      have hrec := localOK_prop_decorateL_foldl t f fr dflt w₀ P Ls _ _ w' e' (rs.set pos (false, t' + tagCount e))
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
      have hrec := localOK_prop_decorateL_foldl t f fr dflt w₀ P Ls _ _ w' e'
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

/-- The entry of a concatenation at a position in the first part. -/
theorem getD_append_left' {α : Type} (l l' : List α) (dflt : α) {j : ℕ} (hj : j < l.length) :
    (l ++ l').getD j dflt = l.getD j dflt := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD]

include hinj in
/-- **The decorated prefix state is coherent along the propagation from the exterior label and propagates it** to the
label path of the label references of its word. -/
theorem localOK_prop_prefixExpr {kt : ℕ} (t : Fin kt → Fin d) (groups : List (Group N W)) (j : ℕ)
    {w : List (CompiledLetter N)}
    (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩) :
    LocalOK (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
        (atomMatL (sOf ρ) (matAtLc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par)
          (List.ofFn t, List.ofFn t))
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0)
        (atLabel x₀) ∧
      ∀ r, prop (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
          (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0)
          (atLabel x₀) = some r →
        r = wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀
          ((layersStateSL ρ cfg ((groups.take j).flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
            [codeLab unitTrCode] 0).2.2.1.map (refLab (List.ofFn t, List.ofFn t))) := by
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
  have hrootOK : LocalOK (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
      (atomMatL (sOf ρ) (matAtLc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par)
        (List.ofFn t, List.ofFn t)) (decorateL f fr (rootExpr ρ) 0 0)
      (wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀ ([] : List (LabVal d (1 + 2 * N)))) := by
    refine localOK_decorateL_castExpr_wires (ρ := ρ) (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    show LocalOK _ _ (castP (withReaders_input_coupon T.signature (ρ.coupon .root))
      (withReaders_output_coupon T.signature (ρ.coupon .root))
      (PExpr.atom (Fin.castAdd T.letters (ρ.coupon .root), f 0) : RefExprL (withReaders T.signature) (1 + 2 * N) _ _)) _
    refine localOK_castP_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    exact localOK_atomL ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par t
      (Fin.castAdd T.letters (ρ.coupon .root), rootRefsL cfg) (by rw [withReaders_input_coupon, ρ.input_eq]; rfl)
      (by simp [rootRefsL])
  have hrootP : ∀ r, prop (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
      (decorateL f fr (rootExpr ρ) 0 0) (wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀
        ([] : List (LabVal d (1 + 2 * N)))) = some r →
      r = wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀
        ([codeLab unitTrCode].map (refLab (List.ofFn t, List.ofFn t))) := by
    refine prop_decorateL_castExpr_wires (ρ := ρ) (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    show ∀ r, prop _ (castP (withReaders_input_coupon T.signature (ρ.coupon .root))
      (withReaders_output_coupon T.signature (ρ.coupon .root))
      (PExpr.atom (Fin.castAdd T.letters (ρ.coupon .root), f 0) : RefExprL (withReaders T.signature) (1 + 2 * N) _ _))
        _ = some r → _
    refine prop_castP_wires (tagS := tagSteps tagTr) (codeS := codeTrOf lineR) (h := ?_)
    intro r hr
    exact fibreLawP_out_role ρ roleOf lineR (tagSteps tagTr) hinj (List.ofFn t, List.ofFn t) .root cfg.root _ _ r rfl hr
  have hfold := localOK_prop_decorateL_foldl ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par hinj cfg
      t
    f fr (rootRefsL cfg) [.even]
    (wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀ ([codeLab unitTrCode].map (refLab (List.ofFn t, List.ofFn t))))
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
  have hrestOK := localOK_decorateL_castExpr_wires (ρ := ρ) (tagS := tagSteps tagTr) (codeS := codeTrOf lineR)
    (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
    (atomMatL (sOf ρ) (matAtLc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par)
      (List.ofFn t, List.ofFn t)) f fr (hu := output_root_eq ρ) (hv := rfl) e (0 + 1) (0 + 0) x₀ _ hfold.1
  have hrestP := prop_decorateL_castExpr_wires (ρ := ρ) (tagS := tagSteps tagTr) (codeS := codeTrOf lineR)
    (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t) f fr (hu := output_root_eq ρ)
    (hv := rfl) e (0 + 1) (0 + 0) x₀ x₀ _ _ hfold.2
  refine ⟨⟨hrootOK, fun r hr => by rw [hrootP r hr]; exact hrestOK⟩, fun r₁ hr₁ => ?_⟩
  simp only [prop, Option.bind_eq_some_iff] at hr₁
  obtain ⟨r, hr, hr₁⟩ := hr₁
  rw [hrootP r hr] at hr₁
  exact hrestP r₁ hr₁

include hinj in
/-- **The labelled prefix state at an exterior label**: at the label path of the label references of its word from the
exterior label, the value of the prefix with its atoms at their local matrices; zero at the other label paths. -/
theorem lvalB_prefixExpr {kt : ℕ} (t : Fin kt → Fin d) (groups : List (Group N W)) (j : ℕ)
    {w : List (CompiledLetter N)}
    (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩)
    (q' : LabelProp.Path J₀ (w.map ρ.letter)) (y : WordIdx (strandDim (d := sd) (sOf ρ)) (w.map ρ.letter)) :
    lvalB (fun a => compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (forgetL a))
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) (q', y)
        (atLabel x₀, ()) =
      if q' = wiresPath (tagSteps tagTr) (codeTrOf lineR) x₀
          ((layersStateSL ρ cfg ((groups.take j).flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
            [codeLab unitTrCode] 0).2.2.1.map (refLab (List.ofFn t, List.ofFn t))) then
        PExpr.value (strandDim (d := sd) (sOf ρ))
          (atomMatL (sOf ρ) (matAtLc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par)
            (List.ofFn t, List.ofFn t))
          (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) y ()
      else 0 := by
  obtain ⟨hloc,
      hprop⟩ := localOK_prop_prefixExpr ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par hinj cfg
    t groups j e hb
  have hl : lval (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
      (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) =
      lvalB (fun a => compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (forgetL a))
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) :=
    lval_eq_lvalB _ _
  rw [← hl]
  obtain ⟨h₁, h₂⟩ := lval_local (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
    (atomMatL (sOf ρ) (matAtLc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par)
      (List.ofFn t, List.ofFn t)) _ (atLabel x₀) hloc
  cases hp : prop (compiledTablesL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
      (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0)
      (atLabel x₀) with
  | none =>
    obtain ⟨hv, hl0⟩ := h₁ hp
    rw [hl0 q' y (), hv]
    split_ifs <;> rfl
  | some q =>
    rw [h₂ q hp q' y (), hprop q hp]

variable (hcov : ∀ c, ρ.coupon (roleOf c) = c)

include hcov in
/-- **The value of an expression from the empty word with its atoms at their local matrices is the state of its
labelled template** read at the tuple and the exterior label. -/
theorem value_eq_stateOf_template {kt : ℕ} (t : Fin kt → Fin d) {v : List (Fin T.letters)}
    (E : RefExprL (withReaders T.signature) (1 + 2 * N) [] v) (y : WordIdx (strandDim (d := sd) (sOf ρ)) v) :
    PExpr.value (strandDim (d := sd) (sOf ρ))
        (atomMatL (sOf ρ) (matAtLc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par)
          (List.ofFn t, List.ofFn t)) E y () =
      Strand.stateOf par ((RefExprL.template (sOf ρ) (progsLc ρ roleOf (d := d) (nJ := nJ)) E).map
        (refMoveL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
          (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) (List.ofFn t, List.ofFn t)))
        (toListS (sOf ρ) v y) := by
  rw [Strand.stateOf_eq_kern, template_map_refMoveL]
  exact (PExpr.flatten_spec par (atomFormL_of_ribbonFormAtL _ (sOf ρ) _ _ par _
    (ribbonFormAtL_cells ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par hcov)
      (List.ofFn t, List.ofFn t)) E).2.2 y ()

end Fold

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
