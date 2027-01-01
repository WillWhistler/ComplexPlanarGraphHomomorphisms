module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledCompiler
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledLayersFold

/-!
# The labelled template layers as a fold over layer codes

See Lemma 17.27. The labelled template layers on strands (`layersSL` with the rule `stdConfig`)
are computed by one pass over the layer codes, each annotated with the number of readers before it (`annotS`): the
state holds the strand counts, the references and the label references of the positions of the current word, and
the labelled layers printed so far (`stepSL`, `foldl_stepSL`, `compiledLayersSL_fold`).

The label references a role puts on its outputs depend on the role and on its three tag references only: a finite
specification of the role (`outSpecL`) says for each output whether it carries a fixed code or the tag reference at
an index, and resolving it at the tag references gives the output label references (`outLabs_eq_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement
open Strand

/-! ## The output label references by a finite specification -/

section Spec

variable {N : ℕ} {W : Type}

/-- The tag reference of three tag references at an index: the first, the second, or the third. -/
def pickRef (refs : TagRefs) (i : ℕ) : TagRef := if i < 1 then refs.1 else if i < 2 then refs.2.1 else refs.2.2

/-- The indices of the tag references a role reads, in the order its law prescribes them. -/
def roleTagIdx (k : CompiledRole N W) : List ℕ :=
  if isGuardedRole k then [0, 1, 2] else if keepsTag k then [0, 0] else []

/-- The tag references of a role are its tag indices. -/
theorem roleTagRefsP_eq (k : CompiledRole N W) (refs : TagRefs) :
    roleTagRefsP k refs = (roleTagIdx k).map (pickRef refs) := by
  unfold roleTagRefsP roleTagIdx
  split_ifs <;> simp [pickRef]

/-- **The specification of the label references of a word** whose sort letters take the indices `is` in order: a
fixed code (flag `true`) or the tag reference at an index (flag `false`), with the indices left over. -/
def wordSpec : List ℕ → List (CompiledLetter N) → List (Bool × ℕ × Fin (1 + 2 * N)) × List ℕ
  | is, [] => ([], is)
  | is, .line r d :: w => ((true, 0, lineTrCode (r, d)) :: (wordSpec is w).1, (wordSpec is w).2)
  | is, .even :: w =>
      ((match is.head? with | some i => (false, i, unitTrCode) | none => (true, 0, unitTrCode)) ::
        (wordSpec is.tail w).1, (wordSpec is.tail w).2)
  | is, .odd _ :: w =>
      ((match is.head? with | some i => (false, i, unitTrCode) | none => (true, 0, unitTrCode)) ::
        (wordSpec is.tail w).1, (wordSpec is.tail w).2)

/-- **The label reference of a specification at three tag references**, crossed from right to left. -/
def resolveLab (refs : TagRefs) (p : Bool × ℕ × Fin (1 + 2 * N)) : LabRef (1 + 2 * N) :=
  (p.1, if p.1 then (false, 0) else pickRef refs p.2.1, p.2.2, false)

/-- The word labels of a word. -/
theorem wordLabs_spec (refs : TagRefs) : ∀ (is : List ℕ) (w : List (CompiledLetter N)),
    (wordLabs (is.map (pickRef refs)) w).1 = (wordSpec is w).1.map (resolveLab refs) ∧
      (wordLabs (is.map (pickRef refs)) w).2 = (wordSpec is w).2.map (pickRef refs)
  | is, [] => ⟨rfl, rfl⟩
  | is, .line r d :: w => by
    obtain ⟨h1, h2⟩ := wordLabs_spec refs is w
    simp only [wordLabs, wordSpec, List.map_cons, h1, h2, and_true]
    rfl
  | is, .even :: w => by
    rcases is with _ | ⟨i, is⟩
    · obtain ⟨h1, h2⟩ := wordLabs_spec refs [] w
      simp only [List.map_nil] at h1 h2
      simp only [wordLabs, wordSpec, List.map_nil, List.head?_nil, List.tail_nil, List.map_cons, h1, h2, and_true]
      rfl
    · obtain ⟨h1, h2⟩ := wordLabs_spec refs is w
      simp only [wordLabs, wordSpec, List.map_cons, List.head?_cons, List.tail_cons, h1, h2, and_true]
      rfl
  | is, .odd o :: w => by
    rcases is with _ | ⟨i, is⟩
    · obtain ⟨h1, h2⟩ := wordLabs_spec refs [] w
      simp only [List.map_nil] at h1 h2
      simp only [wordLabs, wordSpec, List.map_nil, List.head?_nil, List.tail_nil, List.map_cons, h1, h2, and_true]
      rfl
    · obtain ⟨h1, h2⟩ := wordLabs_spec refs is w
      simp only [wordLabs, wordSpec, List.map_cons, List.head?_cons, List.tail_cons, h1, h2, and_true]
      rfl

/-- **The specification of the label references of the outputs of a role.** -/
def outSpecL (words : W → List (LineLetter N)) (k : CompiledRole N W) : List (Bool × ℕ × Fin (1 + 2 * N)) :=
  (wordSpec (wordSpec (roleTagIdx k) k.input).2 (k.output words)).1

/-- **The output label references of a role are its specification resolved at its tag references.** -/
theorem outLabs_eq_spec (words : W → List (LineLetter N)) (k : CompiledRole N W) (refs : TagRefs) :
    outLabs words k refs = (outSpecL words k).map (resolveLab refs) := by
  unfold outLabs outSpecL
  rw [roleTagRefsP_eq, (wordLabs_spec refs _ k.input).2, (wordLabs_spec refs _ _).1]

end Spec

/-! ## The labelled pass -/

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) [NeZero T.letters] {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  {m R : ℕ} (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))

/-- The state of the labelled pass: the strand counts, the references and the label references of the positions of
the current word, and the labelled layers printed so far. -/
abbrev LStateL (m R nA nC : ℕ) := List ℕ × List TagRef × List (LabRef nC) × List (LayerTL m R nA nC)

/-- **One step of the labelled pass** at a layer code annotated with the number of readers before it. -/
def stepSL (x : LStateL m R (withReaders T.signature).coupons (1 + 2 * N)) (c : LayerCode T.letters M × ℕ) :
    LStateL m R (withReaders T.signature).coupons (1 + 2 * N) :=
  if c.1.2.1 then
    (x.1, x.2.1.set c.1.1 (false, c.2), x.2.2.1.set c.1.1 (tagLab (false, c.2)),
      x.2.2.2 ++ [((x.1.take c.1.1).sum, s c.1.2.2.1,
        (readerL c.1.2.2.1).map (placeEntryL (Fin.natAdd T.signature.coupons c.1.2.2.1,
          (readerRefs c.2, x.2.2.1.take c.1.1, (x.2.2.1.drop c.1.1).take 1))))])
  else
    (x.1.take c.1.1 ++ strandsOf ρ s ((roleCode.symm c.1.2.2.2).output ρ.words) ++
        x.1.drop (c.1.1 + (roleCode.symm c.1.2.2.2).input.length),
      x.2.1.take c.1.1 ++ (stdConfig ρ.words).out (roleCode.symm c.1.2.2.2)
          (inRefs c.1.1 (roleCode.symm c.1.2.2.2).input.length x.2.1) c.2 ++
        x.2.1.drop (c.1.1 + (roleCode.symm c.1.2.2.2).input.length),
      x.2.2.1.take c.1.1 ++ outLabs ρ.words (roleCode.symm c.1.2.2.2) ((stdConfig ρ.words).refs
          (roleCode.symm c.1.2.2.2) (inRefs c.1.1 (roleCode.symm c.1.2.2.2).input.length x.2.1) c.2) ++
        x.2.2.1.drop (c.1.1 + (roleCode.symm c.1.2.2.2).input.length),
      x.2.2.2 ++ [((x.1.take c.1.1).sum, letterStrands ρ s (roleCode.symm c.1.2.2.2).input,
        (couponL (ρ.coupon (roleCode.symm c.1.2.2.2))).map (placeEntryL
          (Fin.castAdd T.letters (ρ.coupon (roleCode.symm c.1.2.2.2)),
            ((stdConfig ρ.words).refs (roleCode.symm c.1.2.2.2)
                (inRefs c.1.1 (roleCode.symm c.1.2.2.2).input.length x.2.1) c.2,
              x.2.2.1.take c.1.1, (x.2.2.1.drop c.1.1).take (roleCode.symm c.1.2.2.2).input.length))))])

/-- **The labelled pass computes the labelled template layers.** -/
theorem foldl_stepSL : ∀ (Ls : List (Layer N W)) (w : List (CompiledLetter N)) (rs : List TagRef)
    (ls : List (LabRef (1 + 2 * N))) (t : ℕ) (acc : List (LayerTL m R (withReaders T.signature).coupons (1 + 2 * N))),
    ((annotS ρ roleCode Ls t).foldl (stepSL ρ roleCode s couponL readerL) (strandsOf ρ s w, rs, ls, acc)).2.2.2 =
      acc ++ layersSL ρ (stdConfig ρ.words) s couponL readerL Ls w rs ls t
  | [], _, _, _, _, acc => by simp [annotS, layersSL]
  | ⟨pos, .read a⟩ :: rest, w, rs, ls, t, acc => by
    simp only [annotS, List.foldl_cons, layersSL]
    rw [show stepSL ρ roleCode s couponL readerL (strandsOf ρ s w, rs, ls, acc)
        (layerCode ρ roleCode (fun a : Fin T.letters => a) ⟨pos, .read a⟩, t) =
        (strandsOf ρ s w, rs.set pos (false, t), ls.set pos (tagLab (false, t)),
          acc ++ [(letterStrands ρ s (w.take pos), s (ρ.letter a),
            (readerL (ρ.letter a)).map (placeEntryL (Fin.natAdd T.signature.coupons (ρ.letter a),
              (readerRefs t, ls.take pos, (ls.drop pos).take 1))))]) by
      simp [stepSL, layerCode, sum_take_strandsOf]]
    rw [foldl_stepSL rest w _ _ (t + 1), List.append_assoc]
    rfl
  | ⟨pos, .role k⟩ :: rest, w, rs, ls, t, acc => by
    simp only [annotS, List.foldl_cons, layersSL]
    rw [show stepSL ρ roleCode s couponL readerL (strandsOf ρ s w, rs, ls, acc)
        (layerCode ρ roleCode (fun a : Fin T.letters => a) ⟨pos, .role k⟩, t) =
        (strandsOf ρ s (Layer.apply ρ.words ⟨pos, .role k⟩ w),
          rs.take pos ++ (stdConfig ρ.words).out k (inRefs pos k.input.length rs) t ++ rs.drop (pos + k.input.length),
          ls.take pos ++ outLabs ρ.words k ((stdConfig ρ.words).refs k (inRefs pos k.input.length rs) t) ++
            ls.drop (pos + k.input.length),
          acc ++ [(letterStrands ρ s (w.take pos), letterStrands ρ s k.input,
            (couponL (ρ.coupon k)).map (placeEntryL (Fin.castAdd T.letters (ρ.coupon k),
              ((stdConfig ρ.words).refs k (inRefs pos k.input.length rs) t, ls.take pos,
                (ls.drop pos).take k.input.length))))]) by
      simp [stepSL, layerCode, Layer.apply, strandsOf, LayerOp.output, LayerOp.input,
        List.map_take, List.map_drop]
      simpa [strandsOf] using sum_take_strandsOf ρ s w pos]
    rw [foldl_stepSL rest _ _ _ t, List.append_assoc]
    rfl

/-- **The labelled template layers of the compiled expression by the labelled pass.** -/
theorem compiledLayersSL_fold (groups : List (Group N W)) :
    compiledLayersSL ρ (stdConfig ρ.words) s couponL readerL groups =
      (0, 0, (couponL (ρ.coupon .root)).map
          (placeEntryL (Fin.castAdd T.letters (ρ.coupon .root), rootRefsL (stdConfig ρ.words)))) ::
        ((annotS ρ roleCode (groups.flatMap (Group.layers ρ.words)) 0).foldl (stepSL ρ roleCode s couponL readerL)
          (strandsOf ρ s [.even], [(false, 0)], [codeLab unitTrCode], [])).2.2.2 := by
  rw [foldl_stepSL, List.nil_append]
  rfl

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
