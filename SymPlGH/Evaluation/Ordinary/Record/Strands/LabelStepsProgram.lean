module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelCapSteps
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelTemplatePrograms
public import SymPlGH.Evaluation.Ordinary.Record.Strands.StartBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Strands.StartBlocksProgram
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GroupKinds
public import SymPlGH.Complexity.Structured.FramedListFirstIndex

/-!
# The steps of the prefix witness as a program

Lemmas 17.26 and 12.8 (Local
step: the steps are computed from the expression, with complete tests of the comparison and the next norm).

* **The labelled pass computes the state of a prefix** (`foldl_stepSL_eq`): the strand counts, the references and
  the label references of the positions of its word (`prefixPassProg_run`).
* **The key of a group** in closed form (`groupRefsL_guarded`, `groupRefsL_plain`): for a guarded group the
  positions of the tags of its readers, for a plain group the positions of the references of the input of its role,
  and in both cases the tag positions of the label references of the input of its role. A program computes it
  (`groupKeyProg_run`).
* **The key of the first guarded group contains the first tag** (`zero_mem_firstKey`): no reader comes before its
  first input reader.
* **The steps as a program** (`capStepsProg`): from the group codes, for every group its key, the comparison template
  of the prefix before it and the norm template of the prefix after it; the first step from the step of the first
  guarded group, found from the guarded flags of the codes, then the steps of the groups after it
  (`capStepsProg_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement Strand

section State

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) [NeZero T.letters] {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  {m R : ℕ} [NeZero R] [NeZero m] (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))

/-- **The labelled pass computes the state after the layers**: the strand counts of the word, the references and
the label references of its positions, and the labelled template layers. -/
theorem foldl_stepSL_eq : ∀ (Ls : List (Layer N W)) (w : List (CompiledLetter N)) (rs : List TagRef)
    (ls : List (LabRef (1 + 2 * N))) (t : ℕ) (acc : List (LayerTL m R (withReaders T.signature).coupons (1 + 2 * N))),
    (annotS ρ roleCode Ls t).foldl (stepSL ρ roleCode s couponL readerL) (strandsOf ρ s w, rs, ls, acc) =
      (strandsOf ρ s (layersStateSL ρ (stdConfig ρ.words) Ls w rs ls t).1,
        (layersStateSL ρ (stdConfig ρ.words) Ls w rs ls t).2.1,
        (layersStateSL ρ (stdConfig ρ.words) Ls w rs ls t).2.2.1,
        acc ++ layersSL ρ (stdConfig ρ.words) s couponL readerL Ls w rs ls t)
  | [], _, _, _, _, acc => by simp [annotS, layersSL, layersStateSL]
  | ⟨pos, .read a⟩ :: rest, w, rs, ls, t, acc => by
    simp only [annotS, List.foldl_cons, layersSL, layersStateSL]
    rw [show stepSL ρ roleCode s couponL readerL (strandsOf ρ s w, rs, ls, acc)
        (layerCode ρ roleCode (fun a : Fin T.letters => a) ⟨pos, .read a⟩, t) =
        (strandsOf ρ s w, rs.set pos (false, t), ls.set pos (tagLab (false, t)),
          acc ++ [(letterStrands ρ s (w.take pos), s (ρ.letter a),
            (readerL (ρ.letter a)).map (placeEntryL (Fin.natAdd T.signature.coupons (ρ.letter a),
              (readerRefs t, ls.take pos, (ls.drop pos).take 1))))]) by
      simp [stepSL, layerCode, sum_take_strandsOf]]
    rw [foldl_stepSL_eq rest w _ _ (t + 1), List.append_assoc acc]
    rfl
  | ⟨pos, .role k⟩ :: rest, w, rs, ls, t, acc => by
    simp only [annotS, List.foldl_cons, layersSL, layersStateSL]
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
    rw [foldl_stepSL_eq rest _ _ _ t, List.append_assoc acc]
    rfl

/-- **The state of the labelled pass after the layers of groups**, from the group codes. -/
def prefixPassProg : Program (List (GroupCode M)) (LStateL m R (withReaders T.signature).coupons (1 + 2 * N))
    (listBitEncoding (groupCodeBits M)) (stateBitsL m R (withReaders T.signature).coupons (1 + 2 * N)) := by
  let I := listBitEncoding (groupCodeBits M)
  let SB := stateBitsL m R (withReaders T.signature).coupons (1 + 2 * N)
  let ann := (annotProgram (T := T) (M := M)).comp (layerCodesProgram ρ roleCode)
  let init := constant I (prodBitEncoding unitBitEncoding SB)
    (((), (strandsOf ρ s [.even], [(false, 0)], [codeLab unitTrCode], [])) :
      Unit × LStateL m R (withReaders T.signature).coupons (1 + 2 * N))
  exact (projectSecond unitBitEncoding SB).comp ((passFoldL ρ roleCode s couponL readerL).comp (init.fanout ann))

/-- The prefix pass program computes the steps of the prefix witness. -/
theorem prefixPassProg_run (groups : List (Group N W)) :
    (prefixPassProg ρ roleCode s couponL readerL).run (groups.map (encodeGroup roleCode)) =
      (strandsOf ρ s (layersStateSL ρ (stdConfig ρ.words) (groups.flatMap (Group.layers ρ.words)) [.even]
          [(false, 0)] [codeLab unitTrCode] 0).1,
        (layersStateSL ρ (stdConfig ρ.words) (groups.flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
          [codeLab unitTrCode] 0).2.1,
        (layersStateSL ρ (stdConfig ρ.words) (groups.flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
          [codeLab unitTrCode] 0).2.2.1,
        layersSL ρ (stdConfig ρ.words) s couponL readerL (groups.flatMap (Group.layers ρ.words)) [.even]
          [(false, 0)] [codeLab unitTrCode] 0) := by
  simp only [prefixPassProg, passFoldL, Program.comp_run, Program.fanout_run, constant_run, projectSecond_run,
    threadedListFold_run, foldWords_eq_stateAfter, layerCodesProgram_run, annotProgram_run]
  rw [passClientL_iterate, foldl_stepSL_eq, List.nil_append]

end State

/-! ## The key of a group in closed form -/

section Keys

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  (cfg : ConfigRule N W)

/-- The raw positions of three tag references. -/
def refsPos (r : TagRefs) : List ℕ := [r.1.2, r.2.1.2, r.2.2.2]

/-- The key positions of a group. -/
theorem groupKeyPos_eq (g : Group N W) (st : List (CompiledLetter N) × List TagRef × List (LabRef (1 + 2 * N)) × ℕ) :
    groupKeyPos ρ cfg g st = ((groupRefsL ρ cfg g st).map Prod.fst).flatMap refsPos ++
      ((st.2.2.1.drop g.posOf).take g.role.input.length).map fun r => r.2.1.2 := by
  simp only [groupKeyPos, List.flatMap_map]
  rfl

variable {ρ cfg}

/-- Layers reading at positions. -/
def AllReads (Ls : List (Layer N W)) : Prop := ∀ ℓ ∈ Ls, ∃ a, ℓ.op = .read a

/-- The layer references of a list of reads. -/
theorem layerRefsSL_reads : ∀ (Ls : List (Layer N W)), AllReads Ls → ∀ (w : List (CompiledLetter N))
    (rs : List TagRef) (ls : List (LabRef (1 + 2 * N))) (t : ℕ), layerRefsSL ρ cfg Ls w rs ls t = []
  | [], _, _, _, _, _ => rfl
  | ⟨pos, op⟩ :: rest, h, w, rs, ls, t => by
    obtain ⟨a, rfl⟩ := h ⟨pos, op⟩ List.mem_cons_self
    simp only [layerRefsSL]
    exact layerRefsSL_reads rest (fun ℓ hℓ => h ℓ (List.mem_cons_of_mem _ hℓ)) _ _ _ _

/-- The tag counter after a list of reads. -/
theorem layersStateSL_reads_t : ∀ (Ls : List (Layer N W)), AllReads Ls → ∀ (w : List (CompiledLetter N))
    (rs : List TagRef) (ls : List (LabRef (1 + 2 * N))) (t : ℕ),
    (layersStateSL ρ cfg Ls w rs ls t).2.2.2 = t + Ls.length
  | [], _, _, _, _, _ => rfl
  | ⟨pos, op⟩ :: rest, h, w, rs, ls, t => by
    obtain ⟨a, rfl⟩ := h ⟨pos, op⟩ List.mem_cons_self
    simp only [layersStateSL, List.length_cons]
    rw [layersStateSL_reads_t rest (fun ℓ hℓ => h ℓ (List.mem_cons_of_mem _ hℓ))]
    omega

/-- The reader references of a list of reads. -/
theorem layerReaderRefsSL_reads : ∀ (Ls : List (Layer N W)), AllReads Ls → ∀ (w : List (CompiledLetter N))
    (rs : List TagRef) (ls : List (LabRef (1 + 2 * N))) (t : ℕ),
    (layerReaderRefsSL ρ cfg Ls w rs ls t).map Prod.fst = (List.range Ls.length).map fun i => readerRefs (t + i)
  | [], _, _, _, _, _ => rfl
  | ⟨pos, op⟩ :: rest, h, w, rs, ls, t => by
    obtain ⟨a, rfl⟩ := h ⟨pos, op⟩ List.mem_cons_self
    simp only [layerReaderRefsSL, List.map_cons, List.length_cons, List.range_succ_eq_map, List.map_map]
    rw [layerReaderRefsSL_reads rest (fun ℓ hℓ => h ℓ (List.mem_cons_of_mem _ hℓ))]
    simp only [add_zero, Function.comp_def, Nat.succ_eq_add_one]
    congr 1
    exact List.map_congr_left fun i _ => by rw [show t + 1 + i = t + (i + 1) by omega]

/-- The port readers are all reads. -/
theorem allReads_ports (pos : ℕ) (ps : List (ℕ × CompiledLetter N)) :
    AllReads (ps.map fun p => (⟨pos + p.1, .read p.2⟩ : Layer N W)) := by
  intro ℓ hℓ
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hℓ
  exact ⟨p.2, rfl⟩

/-- **The labelled references of the atoms of a guarded group read only the tags of its readers.** -/
theorem groupRefsL_guarded (pos : ℕ) (k : CompiledRole N W) (hk : isPlain k = false)
    (st : List (CompiledLetter N) × List TagRef × List (LabRef (1 + 2 * N)) × ℕ) :
    (groupRefsL ρ (stdConfig ρ.words) (.guarded pos k) st).map Prod.fst =
      takeRefs ((List.range (portLetters ρ k).length).map fun j => ((false, st.2.2.2 + j) : TagRef)) ::
        (List.range (portLetters ρ k).length).map fun i => readerRefs (st.2.2.2 + i) := by
  obtain ⟨w, rs, ls, t⟩ := st
  set A := (sortPorts k.input).map fun p => (⟨pos + p.1, .read p.2⟩ : Layer N W) with hA
  set B := (sortPorts (k.output ρ.words)).map fun p => (⟨pos + p.1, .read p.2⟩ : Layer N W) with hB
  have hlay : Group.layers ρ.words (.guarded pos k) = A ++ (⟨pos, .role k⟩ :: B) := by
    simp only [Group.layers, hA, hB, List.append_assoc, List.singleton_append]
  have hAr := allReads_ports (W := W) pos (sortPorts k.input)
  have hBr := allReads_ports (W := W) pos (sortPorts (k.output ρ.words))
  have hlA : A.length = nIn k := by simp [hA, nIn]
  have hlB : B.length = (sortPorts (k.output ρ.words)).length := by simp [hB]
  simp only [groupRefsL, hlay, layerRefsSL_append, layerReaderRefsSL_append, List.map_append]
  rw [layerRefsSL_reads A hAr, layerReaderRefsSL_reads A hAr, layersStateSL_reads_t A hAr, hlA]
  simp only [layerRefsSL, layerReaderRefsSL, List.map_cons]
  rw [layerRefsSL_reads B hBr, layerReaderRefsSL_reads B hBr, hlB, refs_guarded ρ k hk]
  simp only [List.map_nil, List.cons_append, List.nil_append, sum_ports, List.range_add, List.map_append,
    List.map_map, Function.comp_def]
  congr 2
  exact List.map_congr_left fun i _ => by rw [add_assoc]

/-- **The labelled references of the role of a plain group read the references of its input.** -/
theorem groupRefsL_plain (pos : ℕ) (k : CompiledRole N W)
    (st : List (CompiledLetter N) × List TagRef × List (LabRef (1 + 2 * N)) × ℕ) :
    (groupRefsL ρ cfg (.plain pos k) st).map Prod.fst = [cfg.refs k (inRefs pos k.input.length st.2.1) st.2.2.2] := by
  obtain ⟨w, rs, ls, t⟩ := st
  simp [groupRefsL, Group.layers, layerRefsSL, layerReaderRefsSL]

/-- The state after appended layers. -/
theorem layersStateSL_append : ∀ (A B : List (Layer N W)) (w : List (CompiledLetter N)) (rs : List TagRef)
    (ls : List (LabRef (1 + 2 * N))) (t : ℕ),
    layersStateSL ρ cfg (A ++ B) w rs ls t = layersStateSL ρ cfg B (layersStateSL ρ cfg A w rs ls t).1
      (layersStateSL ρ cfg A w rs ls t).2.1 (layersStateSL ρ cfg A w rs ls t).2.2.1
      (layersStateSL ρ cfg A w rs ls t).2.2.2
  | [], _, _, _, _, _ => rfl
  | ⟨_, .read _⟩ :: A, B, _, _, _, _ => by
    simp only [List.cons_append, layersStateSL]
    exact layersStateSL_append A B _ _ _ _
  | ⟨_, .role _⟩ :: A, B, _, _, _, _ => by
    simp only [List.cons_append, layersStateSL]
    exact layersStateSL_append A B _ _ _ _

/-- **A group advances the reader count by its readers.** -/
theorem layersStateSL_t_group (g : Group N W) (w : List (CompiledLetter N)) (rs : List TagRef)
    (ls : List (LabRef (1 + 2 * N))) (t : ℕ) :
    (layersStateSL ρ (stdConfig ρ.words) (g.layers ρ.words) w rs ls t).2.2.2 = t + groupReads ρ g := by
  cases g with
  | guarded pos k =>
    set A := (sortPorts k.input).map fun p => (⟨pos + p.1, .read p.2⟩ : Layer N W) with hA
    set B := (sortPorts (k.output ρ.words)).map fun p => (⟨pos + p.1, .read p.2⟩ : Layer N W) with hB
    have hlay : Group.layers ρ.words (.guarded pos k) = A ++ (⟨pos, .role k⟩ :: B) := by
      simp only [Group.layers, hA, hB, List.append_assoc, List.singleton_append]
    rw [hlay, layersStateSL_append]
    simp only [layersStateSL]
    rw [layersStateSL_reads_t B (allReads_ports pos _), layersStateSL_reads_t A (allReads_ports pos _)]
    simp only [groupReads, portLetters, List.length_map, List.length_append, hA, hB]
    omega
  | plain pos k => simp [Group.layers, layersStateSL, groupReads]

/-- **The reader count of the prefix of the first groups** is the number of their readers. -/
theorem prefixStateL_t (groups : List (Group N W)) (j : ℕ) :
    (prefixStateL ρ (stdConfig ρ.words) groups j).2.2.2 = ((groups.take j).map (groupReads ρ)).sum := by
  have key : ∀ (gs : List (Group N W)) (w : List (CompiledLetter N)) (rs : List TagRef)
      (ls : List (LabRef (1 + 2 * N))) (t : ℕ),
      (layersStateSL ρ (stdConfig ρ.words) (gs.flatMap (Group.layers ρ.words)) w rs ls t).2.2.2 =
        t + (gs.map (groupReads ρ)).sum := by
    intro gs
    induction gs with
    | nil => intro w rs ls t; rfl
    | cons g gs ih =>
      intro w rs ls t
      rw [List.flatMap_cons, layersStateSL_append, ih, layersStateSL_t_group, List.map_cons, List.sum_cons]
      omega
  rw [prefixStateL, key, zero_add]

/-- **The key of the first guarded group contains the first tag**: its first input reader reads it, the groups
before it reading no tag. -/
theorem zero_mem_firstKey (groups : List (Group N W)) (hkind : ∀ g ∈ groups, GroupKind g)
    (hguard : firstGuard groups < groups.length) :
    0 ∈ groupKeyPos ρ (stdConfig ρ.words) groups[firstGuard groups]
      (prefixStateL ρ (stdConfig ρ.words) groups (firstGuard groups)) := by
  obtain ⟨pos, k, hk⟩ := guarded_at_firstGuard groups hguard
  have hgk : isGuardedRole k = true := by
    have := hkind _ (List.getElem_mem hguard)
    rw [hk] at this
    exact this
  have hpl : isPlain k = false := by cases k <;> simp_all [isGuardedRole, isPlain]
  have ht : (prefixStateL ρ (stdConfig ρ.words) groups (firstGuard groups)).2.2.2 = 0 := by
    rw [prefixStateL_t, List.sum_eq_zero]
    intro x hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    obtain ⟨pos', k', rfl⟩ := plain_of_mem_take_firstGuard groups g hg
    rfl
  have hport : 0 < (portLetters ρ k).length := by
    cases k <;> simp_all [isGuardedRole, portLetters, sortPorts, CompiledRole.input, CompiledRole.output]
  rw [hk, groupKeyPos_eq, groupRefsL_guarded pos k hpl, ht]
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨readerRefs 0, ?_, by simp [refsPos, readerRefs]⟩)
  exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨0, List.mem_range.2 hport, rfl⟩)

end Keys

/-! ## The key of a group as a program -/

section KeyProgram

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)

/-- `refsPos` as a program. -/
def refsPosProg : Program TagRefs (List ℕ) refsBits natsBits :=
  let p1 := (projectSecond boolBitEncoding natBitEncoding).comp
    (projectFirst tagRefBits (prodBitEncoding tagRefBits tagRefBits))
  let p2 := (projectSecond boolBitEncoding natBitEncoding).comp ((projectFirst tagRefBits tagRefBits).comp
    (projectSecond tagRefBits (prodBitEncoding tagRefBits tagRefBits)))
  let p3 := (projectSecond boolBitEncoding natBitEncoding).comp ((projectSecond tagRefBits tagRefBits).comp
    (projectSecond tagRefBits (prodBitEncoding tagRefBits tagRefBits)))
  (consFramedList natBitEncoding).comp (p1.fanout ((consFramedList natBitEncoding).comp
    (p2.fanout ((singletonFramedList natBitEncoding).comp p3))))

/-- Bits of the input of the key program: the references and label references of the positions, the reader count and
the code of the group. -/
abbrev keyInBits (N M : ℕ) :=
  prodBitEncoding (listBitEncoding tagRefBits) (prodBitEncoding (listBitEncoding (labRefBits (1 + 2 * N)))
    (prodBitEncoding natBitEncoding (groupCodeBits M)))

/-- **The key of a group as a program**: from the references and label references of the positions of the word
before it, the reader count and its code. -/
def groupKeyProg : Program (List TagRef × List (LabRef (1 + 2 * N)) × ℕ × GroupCode M) (List ℕ) (keyInBits N M)
    natsBits := by
  let I := keyInBits N M
  let LT := listBitEncoding tagRefBits
  let LL := listBitEncoding (labRefBits (1 + 2 * N))
  let LN := listBitEncoding natBitEncoding
  let GB := groupCodeBits M
  let fM := finBitEncoding M
  let rs := projectFirst LT (prodBitEncoding LL (prodBitEncoding natBitEncoding GB))
  let r1 := projectSecond LT (prodBitEncoding LL (prodBitEncoding natBitEncoding GB))
  let ls := (projectFirst LL (prodBitEncoding natBitEncoding GB)).comp r1
  let r2 := (projectSecond LL (prodBitEncoding natBitEncoding GB)).comp r1
  let t := (projectFirst natBitEncoding GB).comp r2
  let c := (projectSecond natBitEncoding GB).comp r2
  let isG := (projectFirst boolBitEncoding (prodBitEncoding natBitEncoding fM)).comp c
  let pr := (projectSecond boolBitEncoding (prodBitEncoding natBitEncoding fM)).comp c
  let pos := (projectFirst natBitEncoding fM).comp pr
  let r := (projectSecond natBitEncoding fM).comp pr
  let n := (ofFiniteDomain fM natBitEncoding fun r => (roleCode.symm r).input.length).comp r
  let offC : Program (ℕ × ℕ) TagRef (prodBitEncoding natBitEncoding natBitEncoding) tagRefBits :=
    (constant _ boolBitEncoding false).fanout add
  -- a guarded group: the tags of its readers
  let rng := (ofFiniteDomain fM LN fun r => List.range (portLetters ρ (roleCode.symm r)).length).comp r
  let window := (retainedWordRow offC).comp (t.fanout rng)
  let rdC : Program (ℕ × ℕ) TagRefs (prodBitEncoding natBitEncoding natBitEncoding) refsBits :=
    offC.fanout (offC.fanout offC)
  let readers := (retainedWordRow rdC).comp (t.fanout rng)
  let gRefs := (consFramedList refsBits).comp ((takeRefsProg window).fanout readers)
  -- a plain group: the references of its role
  let inR := (takeFramedList tagRefBits).comp (n.fanout ((dropVariableFramedList tagRefBits).comp (pos.fanout rs)))
  let getR : Program (List TagRef × ℕ) TagRef (prodBitEncoding LT natBitEncoding) tagRefBits :=
    (selectFramedListGetD tagRefBits ((false, 0) : TagRef)).comp
      ((projectSecond LT natBitEncoding).fanout (projectFirst LT natBitEncoding))
  let sortP := (retainedWordRow getR).comp (inR.fanout
    ((ofFiniteDomain fM LN fun r => plainIdx (roleCode.symm r)).comp r))
  let nI := (ofFiniteDomain fM natBitEncoding fun r => nIn (roleCode.symm r)).comp r
  let back := (retainedWordRow offC).comp ((subtract.comp (t.fanout nI)).fanout
    ((ofFiniteDomain fM LN fun r => backIdx (roleCode.symm r)).comp r))
  let fwd := (retainedWordRow offC).comp (t.fanout
    ((ofFiniteDomain fM LN fun r => fwdIdx ρ.words (roleCode.symm r)).comp r))
  let pRefs := (singletonFramedList refsBits).comp (takeRefsProg ((appendFramedList tagRefBits).comp
    (((appendFramedList tagRefBits).comp (sortP.fanout back)).fanout fwd)))
  let refsL := (selectByBool (listBitEncoding refsBits)).comp (isG.fanout (gRefs.fanout pRefs))
  let posL := (flattenFramedList natBitEncoding).comp ((mapFramedList refsPosProg).comp refsL)
  let us := (takeFramedList (labRefBits (1 + 2 * N))).comp
    (n.fanout ((dropVariableFramedList (labRefBits (1 + 2 * N))).comp (pos.fanout ls)))
  let labPos : Program (LabRef (1 + 2 * N)) ℕ (labRefBits (1 + 2 * N)) natBitEncoding :=
    (projectSecond boolBitEncoding natBitEncoding).comp ((projectFirst tagRefBits
      (prodBitEncoding (finBitEncoding (1 + 2 * N)) boolBitEncoding)).comp (projectSecond boolBitEncoding
        (prodBitEncoding tagRefBits (prodBitEncoding (finBitEncoding (1 + 2 * N)) boolBitEncoding))))
  let uPos := (mapFramedList labPos).comp us
  exact (appendFramedList natBitEncoding).comp (posL.fanout uPos)

/-- **The key program computes the key of a group of its kind.** -/
theorem groupKeyProg_run (g : Group N W) (hg : GroupKind g)
    (st : List (CompiledLetter N) × List TagRef × List (LabRef (1 + 2 * N)) × ℕ) :
    (groupKeyProg ρ roleCode).run (st.2.1, st.2.2.1, st.2.2.2, encodeGroup roleCode g) =
      groupKeyPos ρ (stdConfig ρ.words) g st := by
  rw [groupKeyPos_eq]
  cases g with
  | guarded pos k =>
    have hk : isPlain k = false := by
      cases k <;> simp_all [GroupKind, isGuardedRole, isPlain]
    rw [groupRefsL_guarded pos k hk st]
    simp only [groupKeyProg, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      appendFramedList_run, flattenFramedList_run, mapFramedList_run, selectByBool_run, consFramedList_run,
      retainedWordRow_run, takeRefsProg_run, add_run, constant_run, encodeGroup, Equiv.symm_apply_apply,
      takeFramedList_run, dropVariableFramedList_run, ofFiniteDomain_run, ite_true,
      Group.posOf, Group.role]
    simp only [List.flatMap, List.map_cons, List.map_map]
    rfl
  | plain pos k =>
    rw [groupRefsL_plain pos k st]
    simp only [groupKeyProg, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      appendFramedList_run, flattenFramedList_run, mapFramedList_run, selectByBool_run, singletonFramedList_run,
      retainedWordRow_run, takeRefsProg_run, add_run, subtract_run, constant_run, encodeGroup,
      Equiv.symm_apply_apply, takeFramedList_run, dropVariableFramedList_run, ofFiniteDomain_run,
      selectFramedListGetD_run, Group.posOf, Group.role]
    simp only [List.flatMap, List.map_cons, List.map_nil]
    rfl

end KeyProgram

/-! ## The width of a strand program -/

/-- Each move adds at most two to the width. -/
theorem widthAfter_le {K : Type} [CommRing K] {sd : ℕ} (μ : Move K sd) (L : ℕ) : widthAfter μ L ≤ L + 2 := by
  cases μ <;> simp only [widthAfter] <;> omega

/-- **A strand program widens by at most two strands per move.** -/
theorem widthOut_le {K : Type} [CommRing K] {sd : ℕ} : ∀ (S : List (Move K sd)) (L : ℕ),
    widthOut S L ≤ L + 2 * S.length
  | [], L => by simp [widthOut]
  | μ :: S, L => by
    simp only [widthOut, List.length_cons]
    have h1 := widthOut_le S (widthAfter μ L)
    have h2 := widthAfter_le μ L
    omega

/-! ## The steps as a program -/

section Steps

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} [NeZero T.letters] (ρ : CompiledRoles T N W)
  (roleOf : Fin T.signature.coupons → CompiledRole N W) {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  {d : ℕ} [NeZero d] {nJ : ℕ}

/-- **The step of a group as a program**: from the group codes, the index of the group and its code, the key of the
group, the comparison template of the prefix before it and the norm template of the prefix after it. -/
def groupStepClient : Program (List (GroupCode M) × (ℕ × GroupCode M))
    (CapStepL (lettersOfL 2 (closedSlots N T) d nJ) (closedSlots N T * posBound ρ roleOf (d := d))
      (withReaders T.signature).coupons (1 + 2 * N))
    (TM2IndexedRetainedWordRow.entryInputEncoding (listBitEncoding (groupCodeBits M)) (groupCodeBits M))
    (capStepLBits (lettersOfL 2 (closedSlots N T) d nJ) (closedSlots N T * posBound ρ roleOf (d := d))
      (withReaders T.signature).coupons (1 + 2 * N)) := by
  let GB := groupCodeBits M
  let LG := listBitEncoding GB
  let I := TM2IndexedRetainedWordRow.entryInputEncoding LG GB
  let fM := finBitEncoding M
  let LN := listBitEncoding natBitEncoding
  let LT := listBitEncoding tagRefBits
  let LL := listBitEncoding (labRefBits (1 + 2 * N))
  let LA := listBitEncoding (layerBitsTL (lettersOfL 2 (closedSlots N T) d nJ)
    (closedSlots N T * posBound ρ roleOf (d := d)) (withReaders T.signature).coupons (1 + 2 * N))
  let codes := projectFirst LG (prodBitEncoding natBitEncoding GB)
  let jc := projectSecond LG (prodBitEncoding natBitEncoding GB)
  let j := (projectFirst natBitEncoding GB).comp jc
  let c := (projectSecond natBitEncoding GB).comp jc
  let pre := (takeFramedList GB).comp (j.fanout codes)
  let pre1 := (takeFramedList GB).comp ((add.comp (j.fanout (constant I natBitEncoding 1))).fanout codes)
  let st := (prefixPassProg ρ roleCode (sOf ρ) (couponLLc ρ roleOf (d := d) (nJ := nJ))
    (readerLLc ρ roleOf (d := d) (nJ := nJ))).comp pre
  let ss := (projectFirst LN (prodBitEncoding LT (prodBitEncoding LL LA))).comp st
  let r1 := (projectSecond LN (prodBitEncoding LT (prodBitEncoding LL LA))).comp st
  let rs := (projectFirst LT (prodBitEncoding LL LA)).comp r1
  let ls := (projectFirst LL LA).comp ((projectSecond LT (prodBitEncoding LL LA)).comp r1)
  let t := naturalListSum.comp ((mapFramedList (groupReadsProg ρ roleCode)).comp pre)
  let pr := (projectSecond boolBitEncoding (prodBitEncoding natBitEncoding fM)).comp c
  let pos := (projectFirst natBitEncoding fM).comp pr
  let r := (projectSecond natBitEncoding fM).comp pr
  let n := (ofFiniteDomain fM natBitEncoding fun r => (roleCode.symm r).input.length).comp r
  let Ls := (takeFramedList (labRefBits (1 + 2 * N))).comp (pos.fanout ls)
  let Us := (takeFramedList (labRefBits (1 + 2 * N))).comp
    (n.fanout ((dropVariableFramedList (labRefBits (1 + 2 * N))).comp (pos.fanout ls)))
  let i := naturalListSum.comp ((takeFramedList natBitEncoding).comp (pos.fanout ss))
  let w := (ofFiniteDomain fM natBitEncoding fun r => strandLen (sOf ρ) ((roleCode.symm r).input.map ρ.letter)).comp r
  let P := (compiledTemplateSLProgram ρ roleCode (sOf ρ) (couponLLc ρ roleOf (d := d) (nJ := nJ))
    (readerLLc ρ roleOf (d := d) (nJ := nJ))).comp pre
  let P1 := (compiledTemplateSLProgram ρ roleCode (sOf ρ) (couponLLc ρ roleOf (d := d) (nJ := nJ))
    (readerLLc ρ roleOf (d := d) (nJ := nJ))).comp pre1
  let cmp := (compareTLProg oneLc adjLetterLc conjLetterLc (adjTabLc ρ roleOf) (conjTabLc ρ roleOf)).comp
    (P.fanout (Ls.fanout (Us.fanout (i.fanout w))))
  let nrm := (normTLProg adjLetterLc conjLetterLc (adjTabLc ρ roleOf) (conjTabLc ρ roleOf)).comp P1
  let key := (groupKeyProg ρ roleCode).comp (rs.fanout (ls.fanout (t.fanout c)))
  exact key.fanout (cmp.fanout nrm)

/-- **The first step from a group step as a program**: its key, the empty comparison template and its norm
template. -/
def firstStepProg : Program
    (CapStepL (lettersOfL 2 (closedSlots N T) d nJ) (closedSlots N T * posBound ρ roleOf (d := d))
      (withReaders T.signature).coupons (1 + 2 * N))
    (CapStepL (lettersOfL 2 (closedSlots N T) d nJ) (closedSlots N T * posBound ρ roleOf (d := d))
      (withReaders T.signature).coupons (1 + 2 * N))
    (capStepLBits (lettersOfL 2 (closedSlots N T) d nJ) (closedSlots N T * posBound ρ roleOf (d := d))
      (withReaders T.signature).coupons (1 + 2 * N))
    (capStepLBits (lettersOfL 2 (closedSlots N T) d nJ) (closedSlots N T * posBound ρ roleOf (d := d))
      (withReaders T.signature).coupons (1 + 2 * N)) := by
  let A := listBitEncoding natBitEncoding
  let B := listBitEncoding (refEntryLBits (lettersOfL 2 (closedSlots N T) d nJ)
    (closedSlots N T * posBound ρ roleOf (d := d)) (withReaders T.signature).coupons (1 + 2 * N))
  exact (projectFirst A (prodBitEncoding B B)).fanout ((constant (prodBitEncoding A (prodBitEncoding B B)) B []).fanout
    ((projectSecond B B).comp (projectSecond A (prodBitEncoding B B))))

/-- **The steps of the cap rule as a program**, from the group codes: the step of every group, then the first step
from the step of the first guarded group, found from the guarded flags of the codes, followed by the steps of the
groups after it. -/
def capStepsProg : Program (List (GroupCode M))
    (List (CapStepL (lettersOfL 2 (closedSlots N T) d nJ) (closedSlots N T * posBound ρ roleOf (d := d))
      (withReaders T.signature).coupons (1 + 2 * N)))
    (listBitEncoding (groupCodeBits M))
    (listBitEncoding (capStepLBits (lettersOfL 2 (closedSlots N T) d nJ) (closedSlots N T * posBound ρ roleOf (d := d))
      (withReaders T.signature).coupons (1 + 2 * N))) := by
  let LG := listBitEncoding (groupCodeBits M)
  let SB := capStepLBits (lettersOfL 2 (closedSlots N T) d nJ) (closedSlots N T * posBound ρ roleOf (d := d))
    (withReaders T.signature).coupons (1 + 2 * N)
  let all := (indexedRetainedWordRow (groupStepClient ρ roleOf roleCode (d := d) (nJ := nJ))).comp
    ((Program.identity LG).fanout (Program.identity LG))
  let flags := mapFramedList (projectFirst boolBitEncoding (prodBitEncoding natBitEncoding (finBitEncoding M)))
  let m := (firstIndexFramedList boolBitEncoding).comp ((constant LG boolBitEncoding true).fanout flags)
  let first := (mapFramedList (firstStepProg ρ roleOf (d := d) (nJ := nJ))).comp ((takeFramedList SB).comp
    ((constant LG natBitEncoding 1).fanout ((dropVariableFramedList SB).comp (m.fanout all))))
  let rest := (dropVariableFramedList SB).comp ((add.comp (m.fanout (constant LG natBitEncoding 1))).fanout all)
  exact (appendFramedList SB).comp (first.fanout rest)

/-- The guarded flags of the codes find the first guarded group. -/
theorem idxOf_guard_flags : ∀ groups : List (Group N W),
    (groups.map fun g => (encodeGroup roleCode g).1).idxOf true = firstGuard groups
  | [] => rfl
  | g :: gs => by
    show _ = (g :: gs).findIdx guardFlag
    rw [List.map_cons, List.idxOf_cons, idxOf_guard_flags gs, List.findIdx_cons]
    cases g <;> rfl

/-- **The step program of a group computes its step**, when the layers run to the empty word, the group has its kind
and the word before it is at most twice as wide as the template of the prefix. -/
theorem groupStepClient_run (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) (j : ℕ) (g : Group N W)
    (hg : groups[j]? = some g) (hkind : GroupKind g)
    (hwid : strandLen (sOf ρ) ((prefixStateL ρ (stdConfig ρ.words) groups j).1.map ρ.letter) ≤
      2 * (prefixTL ρ roleOf (stdConfig ρ.words) groups j (d := d) (nJ := nJ)).length + 2) :
    (groupStepClient ρ roleOf roleCode (d := d) (nJ := nJ)).run
        (groups.map (encodeGroup roleCode), (j, encodeGroup roleCode g)) =
      groupStepL ρ roleOf (stdConfig ρ.words) groups j g := by
  obtain ⟨w, w', hrA, hrG⟩ := run_prefix_group ρ groups hrun j g hg
  have hstate : (prefixStateL ρ (stdConfig ρ.words) groups j).1 = w :=
    layersStateSL_fst_of_run ρ _ _ _ _ _ _ w hrA
  obtain ⟨hle, hw⟩ := Group.split_of_run ρ.words g hrG
  have htake : ∀ k, (groups.map (encodeGroup roleCode)).take k = (groups.take k).map (encodeGroup roleCode) :=
    fun k => (List.map_take ..).symm
  have hreads : (((groups.take j).map (encodeGroup roleCode)).map (groupReadsProg ρ roleCode).run).sum =
      (prefixStateL ρ (stdConfig ρ.words) groups j).2.2.2 := by
    rw [prefixStateL_t, List.map_map]
    congr 1
    exact List.map_congr_left fun g' _ => groupReadsProg_run ρ roleCode g'
  have hsl : strandLen (sOf ρ) ((w.take g.posOf).map ρ.letter) + strandLen (sOf ρ) (g.role.input.map ρ.letter) ≤
      strandLen (sOf ρ) (w.map ρ.letter) := by
    conv_rhs => rw [hw]
    simp only [List.map_append, strandLen_append]
    omega
  have hcode1 : (encodeGroup roleCode g).2.1 = g.posOf := by cases g <;> rfl
  have hcode2 : roleCode.symm (encodeGroup roleCode g).2.2 = g.role := by cases g <;> simp [encodeGroup, Group.role]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (groupKeyProg ρ roleCode).run (_, _, _, encodeGroup roleCode g) = _
    simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      takeFramedList_run, htake, prefixPassProg_run, naturalListSum_run, mapFramedList_run, hreads]
    exact groupKeyProg_run ρ roleCode g hkind (prefixStateL ρ (stdConfig ρ.words) groups j)
  · simp only [groupStepClient, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      takeFramedList_run, dropVariableFramedList_run, htake, prefixPassProg_run, naturalListSum_run,
      compiledTemplateSLProgram_run, ofFiniteDomain_run, hcode1, hcode2, sum_take_strandsOf]
    rw [compareTLProg_run]
    · simp only [groupStepL, groupCmpTL, prefixTL, letterStrands]
    · simp only [letterStrands]
      rw [← hstate] at hsl
      exact le_trans hsl hwid
  · simp only [groupStepClient, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      takeFramedList_run, add_run, constant_run, htake, compiledTemplateSLProgram_run, normTLProg_run]
    rfl

/-- **The steps program computes the steps of the cap rule.** -/
theorem capStepsProg_run (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (hkind : ∀ g ∈ groups, GroupKind g)
    (hwid : ∀ j, j < groups.length →
      strandLen (sOf ρ) ((prefixStateL ρ (stdConfig ρ.words) groups j).1.map ρ.letter) ≤
        2 * (prefixTL ρ roleOf (stdConfig ρ.words) groups j (d := d) (nJ := nJ)).length + 2) :
    (capStepsProg ρ roleOf roleCode (d := d) (nJ := nJ)).run (groups.map (encodeGroup roleCode)) =
      capStepsL ρ roleOf (stdConfig ρ.words) groups := by
  have hall : (groups.map (encodeGroup roleCode)).mapIdx (fun j c =>
      (groupStepClient ρ roleOf roleCode (d := d) (nJ := nJ)).run (groups.map (encodeGroup roleCode), (j, c))) =
      groups.mapIdx fun j g => groupStepL ρ roleOf (stdConfig ρ.words) groups j g := by
    apply List.ext_getElem (by simp)
    intro j h1 h2
    rw [List.getElem_mapIdx, List.getElem_mapIdx, List.getElem_map]
    have hj : j < groups.length := by simpa using h2
    exact groupStepClient_run ρ roleOf roleCode groups hrun j groups[j] (List.getElem?_eq_getElem hj)
      (hkind _ (List.getElem_mem hj)) (hwid j hj)
  simp only [capStepsProg, Program.comp_run, Program.fanout_run, constant_run, indexedRetainedWordRow_run,
    Program.identity_run, mapFramedList_run, firstIndexFramedList_run, takeFramedList_run,
    dropVariableFramedList_run, add_run, appendFramedList_run, projectFirst_run, List.map_map, Function.comp_def,
    hall, idxOf_guard_flags, capStepsL]
  rfl

end Steps

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
