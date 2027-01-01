module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelRefs
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainLaw
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledRefExpr
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LayerRefExprs

/-!
# The compiled expression with labelled references

For a complete assignment one exterior fibre label is fixed and labels are propagated through the planar dual
graph (Lemma 17.27). Along the layers of the compiled expression every position of the current word
carries, besides the reference of its last reader, a **label reference** (`LabRef`): the tag reference of the reader
whose transition the wire carries, or the code of a fixed transition (`lineTrCode` for a line, `unitTrCode` for the `A` of
the root before its first reader). The labels of the compiled expression propagate from left to right, so every wire
is crossed from right to left (the direction `false`). A reader sets the label reference of its position to its own
tag. A role puts on
its outputs the references its law prescribes (`outLabs`): the following readers on the outputs of a guarded role, the
last reader of the sort wire on the sort output of a line exchange or a collected block, the codes of the lines, and
the unit on the `A` of the root. Every operation then reads, as labelled references, the label references of the
positions to its left and of its inputs (`layerOpsSL`, `compiledAtomsSL`); forgetting them gives the operations of the
compiled expression (`compiledAtomsSL_forget`).

The compiled expression decorated with these labelled references (`decorateL`, `compiledRefExprL`) has the template of
the labelled template layers at their slots (`template_compiledRefExprL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp

variable {n : ℕ}

/-! ## Decorating an expression with labelled references -/

/-- The labelled template of a cast expression is that of the expression. -/
theorem templateL_castP {S : CouponSignature n} {nC m R : ℕ} {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (s : Fin n → ℕ) (couponL : Fin S.coupons → List (LocalEntry m R)) (e : RefExprL S nC u v) :
    RefExprL.template s couponL (castP hu hv e) = RefExprL.template s couponL e := by
  subst hu; subst hv; rfl

variable {S : CouponSignature n} {nC : ℕ} (f fr : ℕ → TagRefsL nC)

/-- **An expression with labelled references**: the coupon number `i` takes the labelled references `f i`, the reader
number `t` the labelled references `fr t`; the counters start at `i` and `t`. -/
def decorateL : ∀ {u v : List (Fin n)}, Expr S u v → ℕ → ℕ → RefExprL (withReaders S) nC u v
  | _, _, .coupon k, i, _ =>
      castP (withReaders_input_coupon S k) (withReaders_output_coupon S k) (.atom (Fin.castAdd n k, f i))
  | _, _, .id w, _, _ => .id w
  | _, _, .read a, _, t =>
      castP (withReaders_input_reader S a) (withReaders_output_reader S a) (.atom (Fin.natAdd S.coupons a, fr t))
  | _, _, .comp e₁ e₂, i, t => .comp (decorateL e₁ i t) (decorateL e₂ (i + couponCount e₁) (t + tagCount e₁))
  | _, _, .tensor e₁ e₂, i, t => .tensor (decorateL e₁ i t) (decorateL e₂ (i + couponCount e₁) (t + tagCount e₁))

/-- Decorating commutes with casting. -/
theorem decorateL_castExpr {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
    (f fr : ℕ → TagRefsL nC) {u u' v v' : List (Fin T.letters)} (hu : u = u') (hv : v = v')
    (e : Expr T.signature u v) (i t : ℕ) :
    decorateL f fr (castExpr hu hv e) i t = castP hu hv (decorateL f fr e i t) := by
  subst hu; subst hv; rfl

variable {m R : ℕ} (s : Fin n → ℕ) (couponL : Fin S.coupons → List (LocalEntry m R))
  (readerL : Fin n → List (LocalEntry m R))

/-- The labelled template of a decorated coupon. -/
theorem templateL_decorateL_coupon (k : Fin S.coupons) (i t : ℕ) :
    RefExprL.template s (couponsWithReaders couponL readerL) (decorateL f fr (.coupon k) i t) =
      (couponL k).map (placeEntryL (Fin.castAdd n k, f i)) := by
  simp only [decorateL]
  rw [templateL_castP]
  show (Fin.addCases (motive := fun _ => List (LocalEntry m R)) couponL readerL (Fin.castAdd n k)).map
    (placeEntryL (Fin.castAdd n k, f i)) = _
  rw [Fin.addCases_left]

/-- The labelled template of a decorated reader. -/
theorem templateL_decorateL_read (a : Fin n) (i t : ℕ) :
    RefExprL.template s (couponsWithReaders couponL readerL) (decorateL (S := S) f fr (.read a) i t) =
      (readerL a).map (placeEntryL (Fin.natAdd S.coupons a, fr t)) := by
  simp only [decorateL]
  rw [templateL_castP]
  show (Fin.addCases (motive := fun _ => List (LocalEntry m R)) couponL readerL (Fin.natAdd S.coupons a)).map
    (placeEntryL (Fin.natAdd S.coupons a, fr t)) = _
  rw [Fin.addCases_right]

namespace Ribbon

/-! ## Label references along the layers -/

section Labs

variable {N : ℕ}

/-- The code of the unit transition. -/
def unitTrCode : Fin (1 + 2 * N) := ⟨0, by omega⟩

/-- The code of the transition of a line. -/
def lineTrCode (ℓ : LineLetter N) : Fin (1 + 2 * N) :=
  ⟨1 + (2 * ℓ.1.val + if ℓ.2 then 1 else 0), by have := ℓ.1.isLt; split <;> omega⟩

/-- The label reference of a wire read by the tag of a reader, crossed from right to left. -/
def tagLab (r : TagRef) : LabRef (1 + 2 * N) := (false, r, unitTrCode, false)

/-- The label reference of a wire of fixed transition, crossed from right to left. -/
def codeLab (c : Fin (1 + 2 * N)) : LabRef (1 + 2 * N) := (true, (false, 0), c, false)

/-- **The label references of a word** whose sort letters take the tag references `ts` in order (the unit when they
run out), with the references left over. -/
def wordLabs : List TagRef → List (CompiledLetter N) → List (LabRef (1 + 2 * N)) × List TagRef
  | ts, [] => ([], ts)
  | ts, .line r d :: w => (codeLab (lineTrCode (r, d)) :: (wordLabs ts w).1, (wordLabs ts w).2)
  | ts, .even :: w =>
      ((match ts.head? with | some r => tagLab r | none => codeLab unitTrCode) :: (wordLabs ts.tail w).1,
        (wordLabs ts.tail w).2)
  | ts, .odd _ :: w =>
      ((match ts.head? with | some r => tagLab r | none => codeLab unitTrCode) :: (wordLabs ts.tail w).1,
        (wordLabs ts.tail w).2)

/-- The word labels have one entry per letter. -/
theorem wordLabs_length : ∀ (ts : List TagRef) (w : List (CompiledLetter N)), (wordLabs ts w).1.length = w.length
  | _, [] => rfl
  | ts, .line r d :: w => by simp [wordLabs, wordLabs_length ts w]
  | ts, .even :: w => by simp [wordLabs, wordLabs_length ts.tail w]
  | ts, .odd o :: w => by simp [wordLabs, wordLabs_length ts.tail w]

variable {W : Type}

/-- The tag references a role reads, in the order its law prescribes them. -/
def roleTagRefsP (k : CompiledRole N W) (refs : TagRefs) : List TagRef :=
  if isGuardedRole k then [refs.1, refs.2.1, refs.2.2] else if keepsTag k then [refs.1, refs.1] else []

/-- **The label references of the outputs of a role**: the references its law prescribes on its output word. -/
def outLabs (words : W → List (LineLetter N)) (k : CompiledRole N W) (refs : TagRefs) : List (LabRef (1 + 2 * N)) :=
  (wordLabs (wordLabs (roleTagRefsP k refs) k.input).2 (k.output words)).1

/-- The output labels of a role have one entry per output letter. -/
theorem outLabs_length (words : W → List (LineLetter N)) (k : CompiledRole N W) (refs : TagRefs) :
    (outLabs words k refs).length = (k.output words).length :=
  wordLabs_length _ _

end Labs

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)

/-- **The labelled operations of a list of layers** from the word `w` with the references `rs` and the label
references `ls` of its positions, the readers counted from `t`: each with the word before its position, its labelled
references (its tag references, the label references of the positions to its left and of its inputs) and its reader
count. -/
def layerOpsSL : List (Layer N W) → List (CompiledLetter N) → List TagRef → List (LabRef (1 + 2 * N)) → ℕ →
    List (List (CompiledLetter N) × LayerOp N W × TagRefsL (1 + 2 * N) × ℕ)
  | [], _, _, _, _ => []
  | ⟨pos, .read a⟩ :: rest, w, rs, ls, t =>
      (w.take pos, .read a, (readerRefs t, ls.take pos, (ls.drop pos).take 1), t) ::
        layerOpsSL rest w (rs.set pos (false, t)) (ls.set pos (tagLab (false, t))) (t + 1)
  | ⟨pos, .role k⟩ :: rest, w, rs, ls, t =>
      (w.take pos, .role k, (cfg.refs k (inRefs pos k.input.length rs) t, ls.take pos,
          (ls.drop pos).take k.input.length), t) ::
        layerOpsSL rest (Layer.apply ρ.words ⟨pos, .role k⟩ w)
          (rs.take pos ++ cfg.out k (inRefs pos k.input.length rs) t ++ rs.drop (pos + k.input.length))
          (ls.take pos ++ outLabs ρ.words k (cfg.refs k (inRefs pos k.input.length rs) t) ++
            ls.drop (pos + k.input.length)) t

/-- The labelled references of the root. -/
def rootRefsL (cfg : ConfigRule N W) : TagRefsL (1 + 2 * N) := (cfg.root, [], [])

/-- **The labelled operations of the compiled expression**: the root, then the operations of its layers. -/
def compiledOpsSL (groups : List (Group N W)) :
    List (List (CompiledLetter N) × LayerOp N W × TagRefsL (1 + 2 * N) × ℕ) :=
  ([], .role .root, rootRefsL cfg, 0) ::
    layerOpsSL ρ cfg (groups.flatMap (Group.layers ρ.words)) [.even] [(false, 0)] [codeLab unitTrCode] 0

/-- **The labelled atom of an operation**: the coupon of a role with its labelled references, or the reader of a letter
reading the tag `t` with its label references. -/
def opAtomL : LayerOp N W → TagRefsL (1 + 2 * N) → ℕ → RefAtomL (withReaders T.signature) (1 + 2 * N)
  | .read a, refs, t => (Fin.natAdd T.signature.coupons (ρ.letter a), (readerRefs t, refs.2))
  | .role k, refs, _ => (Fin.castAdd T.letters (ρ.coupon k), refs)

/-- **The labelled atoms of the operations of the compiled expression.** -/
def compiledAtomsSL (groups : List (Group N W)) : List (RefAtomL (withReaders T.signature) (1 + 2 * N)) :=
  (compiledOpsSL ρ cfg groups).map fun r => opAtomL ρ r.2.1 r.2.2.1 r.2.2.2

/-- Forgetting the labels of the labelled layer operations. -/
theorem layerOpsSL_forget : ∀ (Ls : List (Layer N W)) (w : List (CompiledLetter N)) (rs : List TagRef)
    (ls : List (LabRef (1 + 2 * N))) (t : ℕ),
    (layerOpsSL ρ cfg Ls w rs ls t).map (fun r => (r.1, r.2.1, r.2.2.1.1, r.2.2.2)) = layerOpsS ρ cfg Ls w rs t
  | [], _, _, _, _ => rfl
  | ⟨pos, .read a⟩ :: rest, w, rs, ls, t => by
    simp only [layerOpsSL, layerOpsS, List.map_cons]
    rw [layerOpsSL_forget rest]
  | ⟨pos, .role k⟩ :: rest, w, rs, ls, t => by
    simp only [layerOpsSL, layerOpsS, List.map_cons]
    rw [layerOpsSL_forget rest]

/-- **Forgetting the label references gives the atoms of the compiled expression.** -/
theorem compiledAtomsSL_forget (groups : List (Group N W)) :
    (compiledAtomsSL ρ cfg groups).map forgetL = compiledAtomsS ρ cfg groups := by
  have h := layerOpsSL_forget ρ cfg (groups.flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
    [codeLab unitTrCode] 0
  simp only [compiledAtomsSL, compiledAtomsS, compiledOpsSL, compiledOpsS, List.map_cons, List.map_map]
  congr 1
  rw [← h, List.map_map]
  refine List.map_congr_left fun r _ => ?_
  rcases r with ⟨w', op, refs, t'⟩
  cases op <;> rfl

/-! ## The compiled expression with labelled references -/

/-- **The labelled references of the roles along the layers.** -/
def layerRefsSL : List (Layer N W) → List (CompiledLetter N) → List TagRef → List (LabRef (1 + 2 * N)) → ℕ →
    List (TagRefsL (1 + 2 * N))
  | [], _, _, _, _ => []
  | ⟨pos, .read _⟩ :: rest, w, rs, ls, t =>
      layerRefsSL rest w (rs.set pos (false, t)) (ls.set pos (tagLab (false, t))) (t + 1)
  | ⟨pos, .role k⟩ :: rest, w, rs, ls, t =>
      (cfg.refs k (inRefs pos k.input.length rs) t, ls.take pos, (ls.drop pos).take k.input.length) ::
        layerRefsSL rest (Layer.apply ρ.words ⟨pos, .role k⟩ w)
          (rs.take pos ++ cfg.out k (inRefs pos k.input.length rs) t ++ rs.drop (pos + k.input.length))
          (ls.take pos ++ outLabs ρ.words k (cfg.refs k (inRefs pos k.input.length rs) t) ++
            ls.drop (pos + k.input.length)) t

/-- **The labelled references of the readers along the layers.** -/
def layerReaderRefsSL : List (Layer N W) → List (CompiledLetter N) → List TagRef → List (LabRef (1 + 2 * N)) → ℕ →
    List (TagRefsL (1 + 2 * N))
  | [], _, _, _, _ => []
  | ⟨pos, .read _⟩ :: rest, w, rs, ls, t =>
      (readerRefs t, ls.take pos, (ls.drop pos).take 1) ::
        layerReaderRefsSL rest w (rs.set pos (false, t)) (ls.set pos (tagLab (false, t))) (t + 1)
  | ⟨pos, .role k⟩ :: rest, w, rs, ls, t =>
      layerReaderRefsSL rest (Layer.apply ρ.words ⟨pos, .role k⟩ w)
        (rs.take pos ++ cfg.out k (inRefs pos k.input.length rs) t ++ rs.drop (pos + k.input.length))
        (ls.take pos ++ outLabs ρ.words k (cfg.refs k (inRefs pos k.input.length rs) t) ++
          ls.drop (pos + k.input.length)) t

/-- The labelled references of the coupons of the compiled expression: the root, then the roles. -/
def compiledRefsL (groups : List (Group N W)) (i : ℕ) : TagRefsL (1 + 2 * N) :=
  (rootRefsL cfg :: layerRefsSL ρ cfg (groups.flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
    [codeLab unitTrCode] 0).getD i (rootRefsL cfg)

/-- The labelled references of the readers of the compiled expression. -/
def compiledReaderRefsL (groups : List (Group N W)) (t : ℕ) : TagRefsL (1 + 2 * N) :=
  (layerReaderRefsSL ρ cfg (groups.flatMap (Group.layers ρ.words)) [.even] [(false, 0)] [codeLab unitTrCode] 0).getD t
    (rootRefsL cfg)

/-- **The compiled expression with labelled references.** -/
def compiledRefExprL (groups : List (Group N W)) : RefExprL (withReaders T.signature) (1 + 2 * N) [] [] :=
  decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (compiledExpr ρ groups) 0 0

/-! ## The labelled template layers -/

/-- A template layer of labelled atoms: its slot, its width and its entries. -/
abbrev LayerTL (m R nA nC : ℕ) := ℕ × ℕ × List (RefEntryL m R nA nC)

variable {m R : ℕ} (s : Fin T.letters → ℕ) (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))

/-- **The labelled template layers of a list of layers.** -/
def layersSL : List (Layer N W) → List (CompiledLetter N) → List TagRef → List (LabRef (1 + 2 * N)) → ℕ →
    List (LayerTL m R (withReaders T.signature).coupons (1 + 2 * N))
  | [], _, _, _, _ => []
  | ⟨pos, .read a⟩ :: rest, w, rs, ls, t =>
      (letterStrands ρ s (w.take pos), s (ρ.letter a),
        (readerL (ρ.letter a)).map (placeEntryL (Fin.natAdd T.signature.coupons (ρ.letter a),
          (readerRefs t, ls.take pos, (ls.drop pos).take 1)))) ::
        layersSL rest w (rs.set pos (false, t)) (ls.set pos (tagLab (false, t))) (t + 1)
  | ⟨pos, .role k⟩ :: rest, w, rs, ls, t =>
      (letterStrands ρ s (w.take pos), letterStrands ρ s k.input,
        (couponL (ρ.coupon k)).map (placeEntryL (Fin.castAdd T.letters (ρ.coupon k),
          (cfg.refs k (inRefs pos k.input.length rs) t, ls.take pos, (ls.drop pos).take k.input.length)))) ::
        layersSL rest (Layer.apply ρ.words ⟨pos, .role k⟩ w)
          (rs.take pos ++ cfg.out k (inRefs pos k.input.length rs) t ++ rs.drop (pos + k.input.length))
          (ls.take pos ++ outLabs ρ.words k (cfg.refs k (inRefs pos k.input.length rs) t) ++
            ls.drop (pos + k.input.length)) t

/-- **The labelled template layers of the compiled expression.** -/
def compiledLayersSL (groups : List (Group N W)) : List (LayerTL m R (withReaders T.signature).coupons (1 + 2 * N)) :=
  (0, 0, (couponL (ρ.coupon .root)).map (placeEntryL (Fin.castAdd T.letters (ρ.coupon .root), rootRefsL cfg))) ::
    layersSL ρ cfg s couponL readerL (groups.flatMap (Group.layers ρ.words)) [.even] [(false, 0)] [codeLab unitTrCode] 0

/-- **The labelled template of the compiled expression on strands**: its layers at their slots. -/
def compiledTemplateSL (groups : List (Group N W)) :
    List (RefEntryL m R (withReaders T.signature).coupons (1 + 2 * N)) :=
  (compiledLayersSL ρ cfg s couponL readerL groups).flatMap fun ℓ => ℓ.2.2.map (shiftRefL ℓ.1)

/-! ## The template of the compiled expression with labelled references -/

/-- The labelled template of a decorated operation expression. -/
theorem templateL_decorateL_opExpr (f fr : ℕ → TagRefsL (1 + 2 * N)) (op : LayerOp N W) (i t : ℕ) :
    RefExprL.template s (couponsWithReaders couponL readerL) (decorateL f fr (opExpr ρ op) i t) =
      match op with
        | .read a => (readerL (ρ.letter a)).map (placeEntryL (Fin.natAdd T.signature.coupons (ρ.letter a), fr t))
        | .role k => (couponL (ρ.coupon k)).map (placeEntryL (Fin.castAdd T.letters (ρ.coupon k), f i)) := by
  cases op with
  | read a => exact templateL_decorateL_read f fr s couponL readerL (ρ.letter a) i t
  | role k =>
    show RefExprL.template s (couponsWithReaders couponL readerL)
      (decorateL f fr (castExpr (ρ.input_eq k) (ρ.output_eq k) (Expr.coupon (ρ.coupon k))) i t) = _
    rw [decorateL_castExpr, templateL_castP, templateL_decorateL_coupon]

/-- The labelled template of a decorated layer expression. -/
theorem templateL_decorateL_layerExpr (f fr : ℕ → TagRefsL (1 + 2 * N)) (l r : List (CompiledLetter N))
    (op : LayerOp N W) (i t : ℕ) :
    RefExprL.template s (couponsWithReaders couponL readerL) (decorateL f fr (layerExpr ρ l r op) i t) =
      (match op with
        | .read a => (readerL (ρ.letter a)).map (placeEntryL (Fin.natAdd T.signature.coupons (ρ.letter a), fr t))
        | .role k => (couponL (ρ.coupon k)).map (placeEntryL (Fin.castAdd T.letters (ρ.coupon k), f i))).map
        (shiftRefL (letterStrands ρ s l)) := by
  simp only [layerExpr, decorateL_castExpr, templateL_castP, decorateL, RefExprL.template, List.nil_append,
    List.map_nil, List.append_nil, couponCount, tagCount, add_zero]
  rw [templateL_decorateL_opExpr]
  rfl

/-- **The template of the layers built on a prefix expression, with labelled references.** -/
theorem templateL_decorateL_foldl (f fr : ℕ → TagRefsL (1 + 2 * N)) (d : TagRefsL (1 + 2 * N))
    (w₀ : List (CompiledLetter N)) :
    ∀ (Ls : List (Layer N W)) (w : List (CompiledLetter N))
      (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter))
      (w' : List (CompiledLetter N))
      (e' : SymPlGH.Evaluation.Odd.Record.Expr T.signature (w₀.map ρ.letter) (w'.map ρ.letter))
      (rs : List TagRef) (ls : List (LabRef (1 + 2 * N))) (i t : ℕ),
      Ls.foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩ →
      (∀ j, f (i + couponCount e + j) = (layerRefsSL ρ cfg Ls w rs ls (t + tagCount e)).getD j d) →
      (∀ j, fr (t + tagCount e + j) = (layerReaderRefsSL ρ cfg Ls w rs ls (t + tagCount e)).getD j d) →
      RefExprL.template s (couponsWithReaders couponL readerL) (decorateL f fr e' i t) =
        RefExprL.template s (couponsWithReaders couponL readerL) (decorateL f fr e i t) ++
          (layersSL ρ cfg s couponL readerL Ls w rs ls (t + tagCount e)).flatMap fun ℓ => ℓ.2.2.map (shiftRefL ℓ.1)
  | [], w, e, w', e', rs, ls, i, t, h, _, _ => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    cases h
    simp [layersSL]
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
    obtain ⟨pos, op⟩ := ℓ
    set X := castExpr (v' := (Layer.apply ρ.words ⟨pos, op⟩ w).map ρ.letter)
      (congrArg (List.map ρ.letter) (Layer.split_of_fits ⟨pos, op⟩ w hfit)) rfl
      (layerExpr ρ (w.take pos) (w.drop (pos + op.input.length)) op) with hX
    have hcX : couponCount X = match op with | .read _ => 0 | .role _ => 1 := by
      rw [hX]; exact (couponCount_castExpr _ _ _).trans (couponCount_layerExpr ρ _ _ op)
    have htX : tagCount X = match op with | .read _ => 1 | .role _ => 0 := by
      rw [hX]; exact (tagCount_castExpr _ _ _).trans (tagCount_layerExpr_match ρ _ _ op)
    have hTX : RefExprL.template s (couponsWithReaders couponL readerL)
        (decorateL f fr X (i + couponCount e) (t + tagCount e)) =
        (match op with
          | .read a => (readerL (ρ.letter a)).map
              (placeEntryL (Fin.natAdd T.signature.coupons (ρ.letter a), fr (t + tagCount e)))
          | .role k => (couponL (ρ.coupon k)).map
              (placeEntryL (Fin.castAdd T.letters (ρ.coupon k), f (i + couponCount e)))).map
          (shiftRefL (letterStrands ρ s (w.take pos))) := by
      rw [hX]
      exact (congrArg (RefExprL.template s (couponsWithReaders couponL readerL))
        (decorateL_castExpr f fr _ _ _ _ _)).trans ((templateL_castP _ _ s _ _).trans
          (templateL_decorateL_layerExpr ρ s couponL readerL f fr _ _ op _ _))
    cases op with
    | read a =>
      have hsame : Layer.apply ρ.words ⟨pos, .read a⟩ w = w := by
        have hsplit := Layer.split_of_fits ⟨pos, .read a⟩ w hfit
        simpa [Layer.apply, LayerOp.output, LayerOp.input] using hsplit
      have e1 : couponCount (SymPlGH.Evaluation.Odd.Record.Expr.comp e X) = couponCount e := by
        simp only [couponCount, hcX, add_zero]
      have e2 : t + tagCount (SymPlGH.Evaluation.Odd.Record.Expr.comp e X) = t + tagCount e + 1 := by
        simp only [tagCount, htX]; omega
      have hRefs : ∀ rs' ls' t', layerRefsSL ρ cfg Ls (Layer.apply ρ.words ⟨pos, .read a⟩ w) rs' ls' t' =
          layerRefsSL ρ cfg Ls w rs' ls' t' := by intro rs' ls' t'; rw [hsame]
      have hRRefs : ∀ rs' ls' t', layerReaderRefsSL ρ cfg Ls (Layer.apply ρ.words ⟨pos, .read a⟩ w) rs' ls' t' =
          layerReaderRefsSL ρ cfg Ls w rs' ls' t' := by intro rs' ls' t'; rw [hsame]
      have hLay : ∀ rs' ls' t', layersSL ρ cfg s couponL readerL Ls (Layer.apply ρ.words ⟨pos, .read a⟩ w) rs' ls' t' =
          layersSL ρ cfg s couponL readerL Ls w rs' ls' t' := by intro rs' ls' t'; rw [hsame]
      have hIH := templateL_decorateL_foldl f fr d w₀ Ls _ (SymPlGH.Evaluation.Odd.Record.Expr.comp e X) w' e'
        (rs.set pos (false, t + tagCount e)) (ls.set pos (tagLab (false, t + tagCount e))) i t h
        (fun j => by rw [e1, e2, hRefs]; exact hf j)
        (fun j => by
          rw [e2, hRRefs, show t + tagCount e + 1 + j = t + tagCount e + (j + 1) by omega]
          exact hfr (j + 1))
      have h0 := hfr 0
      simp only [add_zero] at h0
      rw [hIH, e2, hLay]
      simp only [decorateL, RefExprL.template, List.append_assoc]
      congr 1
      rw [hTX, h0]
      simp only [layersSL, layerReaderRefsSL, List.getD_cons_zero, List.flatMap_cons]
    | role k =>
      have e1 : couponCount (SymPlGH.Evaluation.Odd.Record.Expr.comp e X) = couponCount e + 1 := by
        simp only [couponCount, hcX]
      have e2 : t + tagCount (SymPlGH.Evaluation.Odd.Record.Expr.comp e X) = t + tagCount e := by
        simp only [tagCount, htX, add_zero]
      have hIH := templateL_decorateL_foldl f fr d w₀ Ls _ (SymPlGH.Evaluation.Odd.Record.Expr.comp e X) w' e'
        (rs.take pos ++ cfg.out k (inRefs pos k.input.length rs) (t + tagCount e) ++
          rs.drop (pos + k.input.length))
        (ls.take pos ++ outLabs ρ.words k (cfg.refs k (inRefs pos k.input.length rs) (t + tagCount e)) ++
          ls.drop (pos + k.input.length)) i t h
        (fun j => by
          rw [e1, e2, show i + (couponCount e + 1) + j = i + couponCount e + (j + 1) by omega]
          exact hf (j + 1))
        (fun j => by rw [e2]; exact hfr j)
      have h0 := hf 0
      simp only [add_zero] at h0
      rw [hIH, e2]
      simp only [decorateL, RefExprL.template, List.append_assoc]
      congr 1
      rw [hTX, h0]
      simp only [layersSL, layerRefsSL, List.getD_cons_zero, List.flatMap_cons, List.append_assoc]

/-- **The template of the compiled expression with labelled references is the labelled compiled template** when the
layers run from `[A]` to the empty word. -/
theorem template_compiledRefExprL (groups : List (Group N W))
    (hfit : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) :
    RefExprL.template s (couponsWithReaders couponL readerL) (compiledRefExprL ρ cfg groups) =
      compiledTemplateSL ρ cfg s couponL readerL groups := by
  obtain ⟨e', he'⟩ := foldl_buildStep_of_run ρ [.even] _ [.even] (Expr.id _) [] hfit
  have hb : buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], e'⟩ := he'
  have hrest : compiledRest ρ groups = castExpr (ρ.output_eq .root).symm rfl e' := by
    unfold compiledRest; rw [hb]
  have hroot : couponCount (rootExpr ρ) = 1 := couponCount_castExpr _ _ _
  have hrootT : tagCount (rootExpr ρ) = 0 := tagCount_castExpr _ _ _
  set f := compiledRefsL ρ cfg groups with hfdef
  set fr := compiledReaderRefsL ρ cfg groups with hfrdef
  set cLR := couponsWithReaders couponL readerL with hcLR
  have hL := templateL_decorateL_foldl ρ cfg s couponL readerL f fr (rootRefsL cfg) [.even]
    (groups.flatMap (Group.layers ρ.words)) [.even] (Expr.id _) [] e' [(false, 0)] [codeLab unitTrCode]
    (0 + 1) (0 + 0) he'
    (fun j => by
      rw [hfdef]
      simp only [couponCount, tagCount, compiledRefsL]
      rw [show 0 + 1 + 0 + j = j + 1 by omega, List.getD_cons_succ])
    (fun j => by
      rw [hfrdef]
      simp only [tagCount, compiledReaderRefsL]
      rw [show 0 + 0 + 0 + j = j by omega])
  have hc := decorateL_castExpr f fr (ρ.output_eq .root).symm rfl e' (0 + 1) (0 + 0)
  have step : RefExprL.template s cLR (compiledRefExprL ρ cfg groups) =
      RefExprL.template s cLR (decorateL f fr (rootExpr ρ) 0 0) ++
        RefExprL.template s cLR (decorateL f fr (compiledRest ρ groups) (0 + couponCount (rootExpr ρ))
          (0 + tagCount (rootExpr ρ))) := rfl
  have hid : RefExprL.template s cLR (decorateL f fr (Expr.id (S := T.signature)
      (List.map ρ.letter [CompiledLetter.even])) (0 + 1) (0 + 0)) = [] := rfl
  have hs0 : ∀ l : List (RefEntryL m R (withReaders T.signature).coupons (1 + 2 * N)), l.map (shiftRefL 0) = l :=
    fun l => by
      refine (List.map_congr_left fun x _ => ?_).trans (List.map_id l)
      obtain ⟨⟨a, b, c⟩, rest⟩ := x
      simp [shiftRefL]
  have hB : RefExprL.template s cLR (decorateL f fr (compiledRest ρ groups) (0 + couponCount (rootExpr ρ))
      (0 + tagCount (rootExpr ρ))) =
      (layersSL ρ cfg s couponL readerL (groups.flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
        [codeLab unitTrCode] 0).flatMap fun ℓ => ℓ.2.2.map (shiftRefL ℓ.1) := by
    rw [hroot, hrootT, hrest, hc]
    exact (templateL_castP _ _ s cLR _).trans (hL.trans (by rw [hid, List.nil_append]; rfl))
  have hf0 : f 0 = rootRefsL cfg := by rw [hfdef]; rfl
  have hA : RefExprL.template s cLR (decorateL f fr (rootExpr ρ) 0 0) =
      (couponL (ρ.coupon .root)).map (placeEntryL (Fin.castAdd T.letters (ρ.coupon .root), rootRefsL cfg)) := by
    rw [← hf0]
    exact (congrArg (RefExprL.template s cLR)
      (decorateL_castExpr f fr (ρ.input_eq .root) rfl (Expr.coupon (S := T.signature) (ρ.coupon .root)) 0 0 :
        decorateL f fr (rootExpr ρ) 0 0 = _)).trans
      ((templateL_castP _ _ s cLR _).trans (templateL_decorateL_coupon f fr s couponL readerL _ 0 0))
  first | rw [step, hA, hB] | (rw [step]; dsimp only; rw [hA, hB])
  unfold compiledTemplateSL compiledLayersSL
  rw [List.flatMap_cons, hs0]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
