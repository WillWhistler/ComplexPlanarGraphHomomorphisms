module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelStepData
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelCapPrograms
public import SymPlGH.Evaluation.Odd.States.CapSteps
public import SymPlGH.Evaluation.Odd.Overlap.Marginal
public import SymPlGH.Evaluation.Ordinary.Record.FamilyRatio
public import SymPlGH.Problem.Native.NativeSandwichCongruence

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cap rule at the steps of the prefix witness

See Lemma 17.26 and
Lemma 12.8.

* **One step of the cap rule from positive matrices and a key** (`classUnion_of_prefixStep`): positive matrices `M_z`
  whose trace kernel has one nonzero value and that vanish exactly off the support, a key of bounded range, a
  comparison deciding equality of keys and nonvanishing of `Tr(M_a M_b)`, and a test constant on the classes
  `(key, M)` give the class union hypotheses.
* **Positivity**: reduced operators are positive after a complex embedding turning the involution into conjugation
  (`isGram_map_redOpK`), and vanish exactly when their trace does (`map_redOpK_eq_zero_iff`). When the trace kernel is
  the image of a member of the scaled family, it has one nonzero value (`oneNonzeroValue_of_mem`), and equality of the
  matrices is a congruence on their support (`labelCongruence_of_mem`).
* **The steps** (`capStepsL`): the first step through the first guarded group (`firstStepOf`: the key of that group,
  the empty comparison template, the norm template of the prefix through it), then one step per group after it
  (`groupStepL`: the key of the group, the comparison template of the prefix before it on the input word of its role,
  the norm template of the prefix after it). The first prefix step runs through the first guarded group because the
  leading blocks read the root leg before any reader. The supports (`capSupportL`) are all tuples, then the tuples where
  the summed norm template of the prefix through the first guarded group, and through each group after it, is nonzero
  (`normSumL`). The summed norm is the trace of the reduced operator of the prefix on any interval
  (`normSumL_eq_trace`), and after a group it is the trace of `P M P*` (`normSumL_succ_eq_trace`); so each support is
  the previous one cut by the next (`normSumL_mono`, `capSupportL_succ`).
* **Every step satisfies the class union hypotheses** (`classUnion_firstStep`, `classUnion_groupStep`,
  `classUnion_capStepsL`), from the memberships of the summed norms and of the trace kernels of the reduced operators
  in the scaled family, whose members the operation preserves. The root and the plain groups before the first guarded
  group read only the first tag (`compiledRefsL_leading`), which the key of the first step contains.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix SymPlGH.Evaluation.Odd.Overlap SymPlGH.Evaluation.Odd.States
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.Record
open scoped ComplexOrder

section Step

variable {C : Type} (bits : BitEncoding C) {d : ℕ}
  (same : Program (C × (List (Fin d) × List (Fin d))) Bool
    (prodBitEncoding bits (prodBitEncoding (SymPlGH.Evaluation.Summation.wordBits d)
      (SymPlGH.Evaluation.Summation.wordBits d))) boolBitEncoding)
  (keep : Program (C × List (Fin d)) Bool (prodBitEncoding bits (SymPlGH.Evaluation.Summation.wordBits d))
    boolBitEncoding)
  (r : ℕ) (operation : Fin d → Fin d → Fin d → Fin d)

/-- **One step of the cap rule from positive matrices and a key**: the classes are the pairs of the key and the
matrix. -/
theorem classUnion_of_prefixStep (c : C) {n : ℕ} {support pass : (Fin n → Fin d) → Prop}
    {ι Q : Type} [Fintype ι] [DecidableEq ι] [Fintype Q]
    (M : (Fin n → Fin d) → Matrix ι ι ℂ) (key : (Fin n → Fin d) → Q)
    (pos : ∀ z, IsGram (M z))
    (R1 : OneNonzeroValue (fun z w => (M z * M w).trace))
    (hsupp : ∀ z, support z ↔ M z ≠ 0)
    (passEq : ∀ a b, support a → support b → key a = key b → M a = M b → (pass a ↔ pass b))
    (card : Fintype.card Q * Fintype.card ι ≤ r) (positive : 0 < r)
    (malTsev : IsMalTsev operation)
    (preserves : PreservesRelation operation support)
    (unionPreserved : PreservesRelation operation (fun a => support a ∧ pass a))
    (keys : LabelCongruence operation support key)
    (kernel : LabelCongruence operation support M)
    (compare : ∀ a b, support a → support b →
      (same.run (c, (List.ofFn a, List.ofFn b)) = true ↔ key a = key b ∧ (M a * M b).trace ≠ 0))
    (test : ∀ a, support a → (keep.run (c, List.ofFn a) = true ↔ pass a)) :
    ∃ cls : (Fin n → Fin d) → Fin r,
      SymPlGH.Evaluation.Summation.ClassUnionHypotheses bits same keep r operation c support cls pass := by
  classical
  let S : Finset (Matrix ι ι ℂ) :=
    (Finset.univ.filter fun z : Fin n → Fin d => support z).image M
  have sub : ∀ A ∈ S, A ≠ 0 ∧ ∃ z, M z = A := by
    intro A hA
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨(hsupp z).mp (Finset.mem_filter.mp hz).2, z, rfl⟩
  have size : Fintype.card (Q × S) ≤ r := by
    rw [Fintype.card_prod, Fintype.card_coe]
    exact (Nat.mul_le_mul_left _ (card_range_le M pos R1 S sub)).trans card
  let index := (Fintype.equivFin (Q × S)).toEmbedding.trans (Fin.castLEEmb size)
  let cls : (Fin n → Fin d) → Fin r := fun z =>
    if h : support z then index (key z, ⟨M z, Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h⟩, rfl⟩⟩) else ⟨0, positive⟩
  have clsEq : ∀ a b, support a → support b → (cls a = cls b ↔ key a = key b ∧ M a = M b) := by
    intro a b ha hb
    simp only [cls, ha, hb, ↓reduceDIte, index.injective.eq_iff, Prod.mk.injEq, Subtype.mk.injEq]
  refine ⟨cls, ⟨malTsev, preserves, ?_, ?_, test, ?_, unionPreserved⟩⟩
  · intro a b c' a' b' c'' ha hb hc ha' hb' hc' ea eb ec
    obtain ⟨ka, ma⟩ := (clsEq a a' ha ha').mp ea
    obtain ⟨kb, mb⟩ := (clsEq b b' hb hb').mp eb
    obtain ⟨kc, mc⟩ := (clsEq c' c'' hc hc').mp ec
    exact (clsEq _ _ (preserves _ _ _ ha hb hc) (preserves _ _ _ ha' hb' hc')).mpr
      ⟨keys _ _ _ _ _ _ ha hb hc ha' hb' hc' ka kb kc, kernel _ _ _ _ _ _ ha hb hc ha' hb' hc' ma mb mc⟩
  · intro a b ha hb
    rw [compare a b ha hb, clsEq a b ha hb, positiveTest_iff M pos R1 ((hsupp a).mp ha) ((hsupp b).mp hb)]
  · intro a b ha hb e
    obtain ⟨k, m⟩ := (clsEq a b ha hb).mp e
    exact passEq a b ha hb k m

end Step

section Positive

variable {K : Type} [Field K] (σ : K →+* K) (κ : K →+* ℂ) (hκ : ∀ x, κ (σ x) = star (κ x))

include hκ in
/-- **The image of a reduced operator under a complex embedding turning the involution into conjugation is
positive.** -/
theorem isGram_map_redOpK {ιA ιB ιC : Type} [Fintype ιA] [Fintype ιC] (t : ιA × ιB × ιC → K) :
    IsGram ((redOpK σ t).map κ) := by
  classical
  let Z : Matrix (ιA × ιC) ιB ℂ := Matrix.of fun k b => star (κ (t (k.1, b, k.2)))
  refine ⟨Fintype.card (ιA × ιC), Z.submatrix (Fintype.equivFin (ιA × ιC)).symm id, ?_⟩
  ext b b'
  simp only [Matrix.map_apply, redOpK, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, Z, star_star, map_sum, map_mul, hκ, id]
  rw [Equiv.sum_comp (Fintype.equivFin (ιA × ιC)).symm (fun k => κ (t (k.1, b, k.2)) * star (κ (t (k.1, b', k.2)))),
    Fintype.sum_prod_type]

/-- The trace of a product of images is the image of the trace. -/
theorem trace_map_mul_map {ι : Type} [Fintype ι] (A B : Matrix ι ι K) :
    (A.map κ * B.map κ).trace = κ (A * B).trace := by
  simp [Matrix.trace, Matrix.mul_apply, map_sum, map_mul]

/-- The trace of an image is the image of the trace. -/
theorem trace_map_ringHom {ι : Type} [Fintype ι] (A : Matrix ι ι K) : (A.map κ).trace = κ A.trace := by
  simp [Matrix.trace, map_sum]

/-- For an injective field map, a matrix mapping to zero is zero. -/
theorem eq_zero_of_map_eq_zero {ι ι' : Type} {A : Matrix ι ι' K} (h : A.map κ = 0) : A = 0 := by
  ext u v
  have e := congrFun (congrFun h u) v
  simp only [Matrix.map_apply, Matrix.zero_apply] at e
  rw [Matrix.zero_apply]
  exact κ.injective (by rw [e, map_zero])

include hκ in
/-- **The image of a reduced operator is zero exactly when its trace is.** -/
theorem map_redOpK_eq_zero_iff {ιA ιB ιC : Type} [Fintype ιA] [Fintype ιB] [Fintype ιC] (t : ιA × ιB × ιC → K) :
    (redOpK σ t).map κ = 0 ↔ (redOpK σ t).trace = 0 := by
  constructor
  · intro h
    apply κ.injective
    rw [map_zero, ← trace_map_ringHom κ, h, Matrix.trace_zero]
  · intro h
    by_contra h'
    apply (isGram_map_redOpK σ κ hκ t).trace_ne_zero h'
    rw [trace_map_ringHom, h, map_zero]

end Positive

section Family

variable {d : ℕ} {P : SymPlGH.Statement.Presentation d} (family : ClosedRecordFamily P)
  (hfin : (projectiveRay P.K '' family.functions (d * d)).Finite) (κ : P.K →+* ℂ)

include hfin in
/-- **(R1) from the family**: positive matrices whose trace kernel is the image of a member of the scaled family have
one nonzero value of the kernel. -/
theorem oneNonzeroValue_of_mem {ι : Type} [Fintype ι] {kt : ℕ} (M : (Fin kt → Fin d) → Matrix ι ι ℂ)
    (pos : ∀ z, IsGram (M z)) (f : (Fin (kt + kt) → Fin d) → P.K) (hf : f ∈ family.scaled.functions (kt + kt))
    (hfM : ∀ a b, κ (f (Fin.append a b)) = (M a * M b).trace) :
    OneNonzeroValue fun a b => (M a * M b).trace := by
  have hnn : ∀ u, 0 ≤ κ (f u) := fun u => by
    rw [← Fin.append_castAdd_natAdd (f := u), hfM]
    exact (pos _).trace_mul_nonneg (pos _)
  by_cases hex : ∃ a b, f (Fin.append a b) ≠ 0
  · obtain ⟨a₀, b₀, h₀⟩ := hex
    refine ⟨κ (f (Fin.append a₀ b₀)), fun a b h => ?_⟩
    beta_reduce at h ⊢
    have h' : f (Fin.append a b) ≠ 0 := fun e => h (by rw [← hfM, e, map_zero])
    rw [← hfM, eq_of_nonneg family hfin κ hf hnn h' h₀]
  · push Not at hex
    refine ⟨0, fun a b h => absurd ?_ h⟩
    beta_reduce
    rw [← hfM, hex a b, map_zero]

/-- **The equality of positive matrices is a congruence on their support** when their trace kernel is the image of a
member of the family preserved by the operation. -/
theorem labelCongruence_of_mem {ι : Type} [Fintype ι] {kt : ℕ} (operation : Fin d → Fin d → Fin d → Fin d)
    (M : (Fin kt → Fin d) → Matrix ι ι ℂ) (pos : ∀ z, IsGram (M z))
    (R1 : OneNonzeroValue fun a b => (M a * M b).trace) (f : (Fin (kt + kt) → Fin d) → P.K)
    (hpres : PreservesRelation operation fun u => f u ≠ 0)
    (hfM : ∀ a b, κ (f (Fin.append a b)) = (M a * M b).trace) (support : (Fin kt → Fin d) → Prop)
    (hsupp : ∀ z, support z ↔ M z ≠ 0) :
    LabelCongruence operation support M := by
  refine (nativeSandwich_support_and_congruence P operation f hpres support M fun a b => ?_).2
  have hne : f (Fin.append a b) ≠ 0 ↔ (M a * M b).trace ≠ 0 := by
    rw [← hfM]
    exact ⟨fun h e => h (κ.injective (by rw [e, map_zero])), fun h e => h (by rw [e, map_zero])⟩
  rw [hne, hsupp a, hsupp b]
  by_cases ha : M a = 0
  · simp only [ha, Matrix.zero_mul, Matrix.trace_zero, ne_eq, not_true_eq_false, false_and]
  by_cases hb : M b = 0
  · simp only [hb, Matrix.mul_zero, Matrix.trace_zero, ne_eq, not_true_eq_false, false_and, and_false]
  rw [positiveTest_iff M pos R1 ha hb]
  exact ⟨fun h => ⟨ha, hb, h⟩, fun h => h.2.2⟩

end Family

namespace Ribbon

open SymPlGH.Evaluation.Odd.Record Strand LabelProp

section Runs

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)

/-- **The word of the state after layers that run** is the word they run to. -/
theorem layersStateSL_fst_of_run : ∀ (Ls : List (Layer N W)) (w : List (CompiledLetter N)) (rs : List TagRef)
    (ls : List (LabRef (1 + 2 * N))) (t : ℕ) (w' : List (CompiledLetter N)),
    runLayers ρ.words w Ls = some w' → (layersStateSL ρ cfg Ls w rs ls t).1 = w'
  | [], w, _, _, _, w', h => by
    simp only [runLayers, Option.some.injEq] at h
    exact h
  | ⟨pos, .read a⟩ :: rest, w, rs, ls, t, w', h => by
    simp only [runLayers] at h
    split_ifs at h with hf
    have hsame : Layer.apply ρ.words ⟨pos, .read a⟩ w = w := by
      have hsplit := Layer.split_of_fits ⟨pos, .read a⟩ w hf
      simpa [Layer.apply, LayerOp.output, LayerOp.input] using hsplit
    rw [hsame] at h
    exact layersStateSL_fst_of_run rest w _ _ _ w' h
  | ⟨pos, .role k⟩ :: rest, w, rs, ls, t, w', h => by
    simp only [runLayers] at h
    split_ifs at h with hf
    exact layersStateSL_fst_of_run rest _ _ _ _ w' h

/-- **The prefix of the first groups and the next group run** when all the layers run to the empty word. -/
theorem run_prefix_group (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) (j : ℕ) (g : Group N W)
    (hg : groups[j]? = some g) :
    ∃ w w', runLayers ρ.words [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some w ∧
      runLayers ρ.words w (g.layers ρ.words) = some w' := by
  have hj : j < groups.length := by
    by_contra hj
    rw [List.getElem?_eq_none (by omega)] at hg
    exact absurd hg (by simp)
  have hgj : groups[j] = g := by
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hg
    exact hg
  have hflat : groups.flatMap (Group.layers ρ.words) = (groups.take j).flatMap (Group.layers ρ.words) ++
      (g.layers ρ.words ++ (groups.drop (j + 1)).flatMap (Group.layers ρ.words)) := by
    conv_lhs => rw [← List.take_append_drop j groups, List.drop_eq_getElem_cons hj, hgj]
    rw [List.flatMap_append, List.flatMap_cons]
  rw [hflat, runLayers_append, Option.bind_eq_some_iff] at hrun
  obtain ⟨w, hw, h2⟩ := hrun
  rw [runLayers_append, Option.bind_eq_some_iff] at h2
  obtain ⟨w', hw', -⟩ := h2
  exact ⟨w, w', hw, hw'⟩

/-- **Each group is one step**, at the expressions of the group and of the prefix after it given by their builds. -/
theorem stepAt_prefix_group_of {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (s : Fin T.letters → ℕ) {Λ : Type}
    [Fintype Λ] [DecidableEq Λ] {nC : ℕ}
    (F : RefAtomL (withReaders T.signature) nC → List Λ → List Λ → List (Fin sd) → List (Fin sd) → K)
    (cf cr : ℕ → TagRefsL nC) (groups : List (Group N W)) (j : ℕ) (g : Group N W) (hg : groups[j]? = some g)
    {w w' : List (CompiledLetter N)}
    (e : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩)
    (hrun : runLayers ρ.words w (g.layers ρ.words) = some w')
    (gl : Expr T.signature (g.role.input.map ρ.letter)
      ((g.role.output ρ.words).map ρ.letter))
    (e' : Expr T.signature ([CompiledLetter.even].map ρ.letter)
      ((w.take g.posOf ++ g.role.output ρ.words ++ w.drop (g.posOf + g.role.input.length)).map ρ.letter))
    (hgl : (g.atZero.layers ρ.words).foldl (buildStep ρ g.role.input) (some ⟨g.role.input, Expr.id _⟩) =
      some ⟨g.role.output ρ.words, gl⟩)
    (he' : buildLayers ρ [.even] ((groups.take (j + 1)).flatMap (Group.layers ρ.words)) =
      some ⟨w.take g.posOf ++ g.role.output ρ.words ++ w.drop (g.posOf + g.role.input.length), e'⟩) :
    StepAt s F (decorateL cf cr (prefixExpr ρ e') 0 0) (decorateL cf cr (prefixExpr ρ e) 0 0)
      ((w.take g.posOf).map ρ.letter) ((w.drop (g.posOf + g.role.input.length)).map ρ.letter)
      (g.role.input.map ρ.letter) ((g.role.output ρ.words).map ρ.letter)
      (PExpr.lkval s F (decorateL cf cr gl (0 + couponCount (rootExpr ρ) + couponCount e)
        (0 + tagCount (rootExpr ρ) + tagCount e))) := by
  obtain ⟨gl₀, e'₀, hgl₀, he'₀, hst⟩ := stepAt_prefix_group ρ s F cf cr groups j g hg e hb hrun
  rw [hgl] at hgl₀
  rw [he'] at he'₀
  obtain rfl : gl = gl₀ := eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hgl₀)).2
  obtain rfl : e' = e'₀ := eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj he'₀)).2
  exact hst

end Runs

section Guards

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W)

/-- Whether a group is guarded. -/
def guardFlag : Group N W → Bool
  | .guarded _ _ => true
  | .plain _ _ => false

/-- **The index of the first guarded group** (the number of groups when none is guarded). -/
abbrev firstGuard (groups : List (Group N W)) : ℕ := groups.findIdx guardFlag

/-- **The first step of the cap rule** from the step of the first guarded group: its key, the empty comparison
template (the unit has one class), and its norm template. -/
def firstStepOf {m R nA nC : ℕ} (s : CapStepL m R nA nC) : CapStepL m R nA nC := (s.1, [], s.2.2)

/-- The groups before the first guarded group are plain. -/
theorem plain_of_lt_firstGuard (groups : List (Group N W)) {i : ℕ} (hi : i < firstGuard groups) :
    ∃ pos k, groups[i]'(lt_of_lt_of_le hi List.findIdx_le_length) = .plain pos k := by
  obtain ⟨g, hg⟩ : ∃ g, groups[i]'(lt_of_lt_of_le hi List.findIdx_le_length) = g := ⟨_, rfl⟩
  have h := List.not_of_lt_findIdx hi
  rw [hg] at h ⊢
  cases g with
  | guarded pos k => exact absurd h (by simp [guardFlag])
  | plain pos k => exact ⟨pos, k, rfl⟩

/-- The group at the first guarded index, when there is one, is guarded. -/
theorem guarded_at_firstGuard (groups : List (Group N W)) (h : firstGuard groups < groups.length) :
    ∃ pos k, groups[firstGuard groups] = .guarded pos k := by
  have hp : guardFlag groups[groups.findIdx guardFlag] = true := List.findIdx_getElem (w := h)
  obtain ⟨g, hg⟩ : ∃ g, groups[firstGuard groups] = g := ⟨_, rfl⟩
  rw [hg] at hp
  cases g with
  | guarded pos k => exact ⟨pos, k, hg⟩
  | plain pos k => exact absurd hp (by simp [guardFlag])

/-- The groups of the prefix before the first guarded group are plain. -/
theorem plain_of_mem_take_firstGuard (groups : List (Group N W)) :
    ∀ g ∈ groups.take (firstGuard groups), ∃ pos k, g = .plain pos k := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  have hi' : i < firstGuard groups := by
    rw [List.length_take] at hi
    omega
  obtain ⟨pos, k, hk⟩ := plain_of_lt_firstGuard groups hi'
  exact ⟨pos, k, by rw [List.getElem_take]; exact hk⟩

/-- Reading a list of default references gives the default. -/
theorem getD_zero_of_all (l : List TagRef) (h : ∀ r ∈ l, r = (false, 0)) (i : ℕ) :
    l.getD i (false, 0) = (false, 0) := by
  rw [List.getD_eq_getElem?_getD]
  cases hl : l[i]? with
  | none => rfl
  | some r => exact h r (List.mem_of_getElem? hl)

/-- Taking references from default references gives defaults. -/
theorem takeRefs_zero (l : List TagRef) (h : ∀ r ∈ l, r = (false, 0)) :
    takeRefs l = ((false, 0), (false, 0), (false, 0)) := by
  simp only [takeRefs, getD_zero_of_all l h]

/-- **Plain roles read and carry the reference of the root**: along the layers of plain groups from positions all
carrying the reference of the root, every role reads that reference. -/
theorem layerRefsSL_plain_zero : ∀ (gs : List (Group N W)) (rest : List (Layer N W)),
    (∀ g ∈ gs, ∃ pos k, g = .plain pos k ∧ isPlain k = true) →
    ∀ (w : List (CompiledLetter N)) (rs : List TagRef) (ls : List (LabRef (1 + 2 * N))) (t : ℕ),
      (∀ r ∈ rs, r = (false, 0)) → ∀ i < gs.length, ∀ dflt : TagRefsL (1 + 2 * N),
      ((layerRefsSL ρ (stdConfig ρ.words) (gs.flatMap (Group.layers ρ.words) ++ rest) w rs ls t).getD i dflt).1 =
        ((false, 0), (false, 0), (false, 0))
  | [], _, _, _, _, _, _, _, i, hi, _ => absurd hi (Nat.not_lt_zero i)
  | g :: gs, rest, hgs, w, rs, ls, t, hrs, i, hi, dflt => by
    obtain ⟨pos, k, rfl, hk⟩ := hgs g List.mem_cons_self
    have hin : ∀ r ∈ inRefs pos k.input.length rs, r = (false, 0) := fun r hr =>
      hrs r (List.mem_of_mem_drop (List.mem_of_mem_take hr))
    have href : (stdConfig ρ.words).refs k (inRefs pos k.input.length rs) t =
        ((false, 0), (false, 0), (false, 0)) := by
      refine takeRefs_zero _ fun r hr => ?_
      simp only [plainIdx, backIdx, fwdIdx, hk, ↓reduceIte, List.map_nil, List.append_nil, List.mem_map] at hr
      obtain ⟨i', -, rfl⟩ := hr
      exact getD_zero_of_all _ hin i'
    have hout : ∀ r ∈ (stdConfig ρ.words).out k (inRefs pos k.input.length rs) t, r = (false, 0) := by
      intro r hr
      simp only [stdConfig, List.mem_map] at hr
      obtain ⟨o, -, rfl⟩ := hr
      cases o with
      | none => rfl
      | some i' => exact getD_zero_of_all _ hin i'
    have hrs' : ∀ r ∈ rs.take pos ++ ((stdConfig ρ.words).out k (inRefs pos k.input.length rs) t ++
        rs.drop (pos + k.input.length)), r = (false, 0) := by
      intro r hr
      simp only [List.mem_append] at hr
      rcases hr with hr | hr | hr
      · exact hrs r (List.mem_of_mem_take hr)
      · exact hout r hr
      · exact hrs r (List.mem_of_mem_drop hr)
    simp only [List.flatMap_cons, Group.layers, List.cons_append, List.nil_append, List.append_assoc, layerRefsSL]
    rcases i with _ | i
    · simp only [List.getD_cons_zero]
      exact href
    · rw [List.getD_cons_succ]
      exact layerRefsSL_plain_zero gs rest (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) _ _ _ t hrs' i
        (by simpa using hi) dflt

/-- Plain groups contribute one role layer each. -/
theorem roleLayerCount_plain : ∀ gs : List (Group N W), (∀ g ∈ gs, ∃ pos k, g = .plain pos k) →
    roleLayerCount (gs.flatMap (Group.layers ρ.words)) = gs.length
  | [], _ => rfl
  | g :: gs, h => by
    obtain ⟨pos, k, rfl⟩ := h g List.mem_cons_self
    simp only [List.flatMap_cons, Group.layers, List.singleton_append, roleLayerCount, List.length_cons]
    rw [roleLayerCount_plain gs fun g' hg' => h g' (List.mem_cons_of_mem _ hg')]

/-- Plain groups contain no reads. -/
theorem readCount_plain : ∀ gs : List (Group N W), (∀ g ∈ gs, ∃ pos k, g = .plain pos k) →
    readCount (gs.flatMap (Group.layers ρ.words)) = 0
  | [], _ => rfl
  | g :: gs, h => by
    obtain ⟨pos, k, rfl⟩ := h g List.mem_cons_self
    simp only [List.flatMap_cons, Group.layers, List.singleton_append, readCount]
    exact readCount_plain gs fun g' hg' => h g' (List.mem_cons_of_mem _ hg')

/-- **The coupons of the root and of the plain groups before the first guarded group read the first tag.** -/
theorem compiledRefsL_leading (groups : List (Group N W))
    (hplain : ∀ g ∈ groups, ∀ pos k, g = .plain pos k → isPlain k = true) {k : ℕ} (hk : k ≤ firstGuard groups) :
    (compiledRefsL ρ (stdConfig ρ.words) groups k).1 = ((false, 0), (false, 0), (false, 0)) := by
  rcases k with _ | k
  · rfl
  · have hpl : ∀ g ∈ groups.take (firstGuard groups), ∃ pos k, g = .plain pos k ∧ isPlain k = true := by
      intro g hg
      obtain ⟨pos, k', rfl⟩ := plain_of_mem_take_firstGuard groups g hg
      exact ⟨pos, k', rfl, hplain _ (List.mem_of_mem_take hg) pos k' rfl⟩
    have hflat : groups.flatMap (Group.layers ρ.words) =
        (groups.take (firstGuard groups)).flatMap (Group.layers ρ.words) ++
          (groups.drop (firstGuard groups)).flatMap (Group.layers ρ.words) := by
      conv_lhs => rw [← List.take_append_drop (firstGuard groups) groups]
      rw [List.flatMap_append]
    unfold compiledRefsL
    rw [List.getD_cons_succ, hflat]
    exact layerRefsSL_plain_zero ρ _ _ hpl _ _ _ 0 (fun r hr => by simpa using hr) k
      (by rw [List.length_take]; have : firstGuard groups ≤ groups.length := List.findIdx_le_length; omega) _

end Guards

section Compiled

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} [NeZero T.letters] (ρ : CompiledRoles T N W)
  (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2) (hinj : ∀ k, roleOf (ρ.coupon k) = k) (hcov : ∀ c, ρ.coupon (roleOf c) = c)
  (cfg : ConfigRule N W)

/-- The labelled template of the root and the first `j` groups. -/
abbrev prefixTL (groups : List (Group N W)) (j : ℕ) :
    List (RefEntryL (lettersOfL 2 (closedSlots N T) d nJ) (closedSlots N T * posBound ρ roleOf (d := d))
      (withReaders T.signature).coupons (1 + 2 * N)) :=
  compiledTemplateSL ρ cfg (sOf ρ) (couponLLc ρ roleOf (d := d) (nJ := nJ)) (readerLLc ρ roleOf (d := d) (nJ := nJ))
    (groups.take j)

/-- **The summed norm of the prefix of the root and the first `j` groups**: its norm template summed over the
exterior labels. -/
def normSumL (groups : List (Group N W)) (j : ℕ) {kt : ℕ} (z : Fin kt → Fin d) : Lp.K :=
  ∑ x : J₀, (strandValueProgram Lp par (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)).run
    ((normTL adjLetterLc conjLetterLc (adjTabLc ρ roleOf) (conjTabLc ρ roleOf) (prefixTL ρ roleOf cfg groups j)).map
      (instantiateRefL (tabLabc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc) (List.ofFn z, List.ofFn
          z)))

/-- **The supports of the steps**: every tuple before the first step, then the tuples where the summed norm of the
prefix through the first guarded group, and then through each group after it, is nonzero. -/
def capSupportL (groups : List (Group N W)) {kt : ℕ} : ℕ → (Fin kt → Fin d) → Prop
  | 0 => fun _ => True
  | j + 1 => fun z => normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par cfg groups
      (firstGuard groups + (j + 1)) z ≠ 0

/-- **The comparison template of a group step**: the comparison of the prefix before the group on the input word of
its role. -/
def groupCmpTL (groups : List (Group N W)) (j : ℕ) (g : Group N W) :
    List (RefEntryL (lettersOfL 2 (closedSlots N T) d nJ) (closedSlots N T * posBound ρ roleOf (d := d))
      (withReaders T.signature).coupons (1 + 2 * N)) :=
  compareTL oneLc adjLetterLc conjLetterLc (adjTabLc ρ roleOf) (conjTabLc ρ roleOf) (prefixTL ρ roleOf cfg groups j)
    ((prefixStateL ρ cfg groups j).2.2.1.take g.posOf)
    (((prefixStateL ρ cfg groups j).2.2.1.drop g.posOf).take g.role.input.length)
    (strandLen (sOf ρ) (((prefixStateL ρ cfg groups j).1.take g.posOf).map ρ.letter))
    (strandLen (sOf ρ) (g.role.input.map ρ.letter))

/-- **A group step of the cap rule**: the key of the group, the comparison template of the prefix before it, and the
norm template of the prefix after it. -/
def groupStepL (groups : List (Group N W)) (j : ℕ) (g : Group N W) :
    CapStepL (lettersOfL 2 (closedSlots N T) d nJ) (closedSlots N T * posBound ρ roleOf (d := d))
      (withReaders T.signature).coupons (1 + 2 * N) :=
  (groupKeyPos ρ cfg g (prefixStateL ρ cfg groups j), groupCmpTL ρ roleOf cfg groups j g,
    normTL adjLetterLc conjLetterLc (adjTabLc ρ roleOf) (conjTabLc ρ roleOf) (prefixTL ρ roleOf cfg groups (j + 1)))

/-- The strand evaluation program on the empty program is `1`. -/
theorem strandValueProgram_run_nil {m : ℕ} {K' : PlanarCounting.Statement.ExactFieldPresentation}
    (par' : Fin sd → ZMod 2) (Tab : Fin m → Matrix (Fin sd) (Fin sd) K'.K) :
    (strandValueProgram K' par' Tab).run [] = 1 := by
  rw [strandValue_of_valid K' par' Tab [] trivial rfl (fun μ hμ => absurd hμ List.not_mem_nil)]
  simp [Strand.value_eq_kern, Strand.kern, Strand.run, Strand.delta]

/-- **The steps of the cap rule**: the root, the plain groups before the first guarded group and that group as the
first step, then one step per group after it. -/
def capStepsL (groups : List (Group N W)) :
    List (CapStepL (lettersOfL 2 (closedSlots N T) d nJ) (closedSlots N T * posBound ρ roleOf (d := d))
      (withReaders T.signature).coupons (1 + 2 * N)) :=
  (((groups.mapIdx fun j g => groupStepL ρ roleOf cfg groups j g).drop (firstGuard groups)).take 1).map firstStepOf ++
    (groups.mapIdx fun j g => groupStepL ρ roleOf cfg groups j g).drop (firstGuard groups + 1)

/-- **The labelled table program, summed over the enumerated labels**, is the labelled table summed over the
exterior labels. -/
theorem sum_tabOfProgramAt_tabLabc (F : (Fin (closedSlots N T * posBound ρ roleOf (d := d)) →
    Fin (withReaders T.signature).coupons → ConfigL d (1 + 2 * N) →
      Fin (lettersOfL 2 (closedSlots N T) d nJ) × ZMod 2) → Lp.K) :
    ∑ j : Fin nJ, F (tabOfProgramAt (tabLabcProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc) j) =
      ∑ x : J₀, F (tabLabc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc) := by
  rw [← Equiv.sum_comp eJ]
  exact Finset.sum_congr rfl fun x _ => by rw [tabOfProgramAt_tabLabc]

variable (hσ : ∀ x, σc (σc x) = x) (parI : Fin n → ZMod 2) (hpar : ∀ g i, par (crd (g, i)) = parI i)
  (hfrL : ∀ sl v v₁ v₂ l, HomogMat parI (frL sl v v₁ v₂ l) (frSh sl (v, v₁, v₂) l))
    (hfrRL : ∀ sl (τ : Config d) h l, HomogMat parI (frRL sl τ.1 h l) (frSh sl τ l))
  (hplainL : ∀ (sl : Slot N T.letters T.signature.coupons) (τ : Config d) l, sl.Plain → HomogMat par (plainML sl l)
      (frSh sl τ l))

include hinj hcov hσ hpar hfrL hfrRL hplainL in
/-- **The summed norm of a prefix is the trace of its reduced operator** on any interval. -/
theorem normSumL_eq_trace (groups : List (Group N W)) (j : ℕ) {w : List (CompiledLetter N)}
    (e : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩)
    (L U R : List (Fin T.letters)) (hLUR : w.map ρ.letter = L ++ (U ++ R)) {kt : ℕ} (z : Fin kt → Fin d) :
    normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par cfg groups j z =
      (redOpK σc (stateCoefAll (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par z)
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) L U
          R)).trace := by
  rw [trace_redOpK_prefix_normTL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hinj hcov cfg parI hpar
      hfrL hfrRL
    hplainL hσ z groups j e hb L U R hLUR, normSumL, prefixTL,
    template_decorateL_prefixExpr ρ cfg (sOf ρ) (couponLLc ρ roleOf (d := d) (nJ := nJ))
      (readerLLc ρ roleOf (d := d) (nJ := nJ)) groups j e hb]

include hinj hcov hσ hpar hfrL hfrRL hplainL in
/-- **The summed norm after a group** is the trace of the matrix of the group, the reduced operator before it on the
input word of its role, and the adjoint of the matrix. -/
theorem normSumL_succ_eq_trace (groups : List (Group N W)) (j : ℕ) (g : Group N W) (hg : groups[j]? = some g)
    {w w' : List (CompiledLetter N)} (e : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩)
    (hrG : runLayers ρ.words w (g.layers ρ.words) = some w')
    (gl : Expr T.signature (g.role.input.map ρ.letter) ((g.role.output ρ.words).map ρ.letter))
    (e' : Expr T.signature ([CompiledLetter.even].map ρ.letter)
      ((w.take g.posOf ++ g.role.output ρ.words ++ w.drop (g.posOf + g.role.input.length)).map ρ.letter))
    (hgl : (g.atZero.layers ρ.words).foldl (buildStep ρ g.role.input) (some ⟨g.role.input, Expr.id _⟩) =
      some ⟨g.role.output ρ.words, gl⟩)
    (he' : buildLayers ρ [.even] ((groups.take (j + 1)).flatMap (Group.layers ρ.words)) =
      some ⟨w.take g.posOf ++ g.role.output ρ.words ++ w.drop (g.posOf + g.role.input.length), e'⟩)
    {kt : ℕ} (z : Fin kt → Fin d) :
    normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par cfg groups (j + 1) z =
      (pathMat (sOf ρ) (PExpr.lkval (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par z)
          (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) gl
            (0 + couponCount (rootExpr ρ) + couponCount e) (0 + tagCount (rootExpr ρ) + tagCount e)))
          (g.role.input.map ρ.letter) ((g.role.output ρ.words).map ρ.letter) *
        redOpK σc (stateCoefAll (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par z)
          (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0)
          ((w.take g.posOf).map ρ.letter) (g.role.input.map ρ.letter)
          ((w.drop (g.posOf + g.role.input.length)).map ρ.letter)) *
        ((pathMat (sOf ρ) (PExpr.lkval (sOf ρ)
          (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par z)
          (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) gl
            (0 + couponCount (rootExpr ρ) + couponCount e) (0 + tagCount (rootExpr ρ) + tagCount e)))
          (g.role.input.map ρ.letter) ((g.role.output ρ.words).map ρ.letter)).map σc)ᵀ).trace := by
  have hLUR' : (w.take g.posOf ++ g.role.output ρ.words ++ w.drop (g.posOf + g.role.input.length)).map ρ.letter =
      (w.take g.posOf).map ρ.letter ++ ((g.role.output ρ.words).map ρ.letter ++
        (w.drop (g.posOf + g.role.input.length)).map ρ.letter) := by
    simp only [List.map_append, List.append_assoc]
  rw [normSumL_eq_trace ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hinj hcov cfg hσ parI hpar
    hfrL hfrRL hplainL groups (j + 1) e' he' _ _ _ hLUR' z,
    redOpK_of_stepAt σc (stepAt_prefix_group_of ρ (sOf ρ)
      (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par z) (compiledRefsL ρ cfg groups)
      (compiledReaderRefsL ρ cfg groups) groups j g hg e hb hrG gl e' hgl he') (endsPres_lkval _)]

include hinj hcov hσ hpar hfrL hfrRL hplainL in
/-- **A nonzero summed norm after a group has a nonzero summed norm before it.** -/
theorem normSumL_mono (κ : Lp.K →+* ℂ) (hκ : ∀ x, κ (σc x) = star (κ x)) (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) (j : ℕ) {kt : ℕ}
    (z : Fin kt → Fin d)
    (h : normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par cfg groups (j + 1) z ≠ 0) :
    normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par cfg groups j z ≠ 0 := by
  rcases Nat.lt_or_ge j groups.length with hj | hj
  · have hg : groups[j]? = some groups[j] := List.getElem?_eq_getElem hj
    obtain ⟨w, w', hrA, hrG⟩ := run_prefix_group ρ groups hrun j _ hg
    obtain ⟨e, hb⟩ := buildLayers_of_run ρ [.even] w _ hrA
    obtain ⟨gl, e', hgl, he', -⟩ := stepAt_prefix_group ρ (sOf ρ)
      (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par z)
      (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) groups j _ hg e hb hrG
    obtain ⟨-, hw⟩ := Group.split_of_run ρ.words _ hrG
    have hLUR : w.map ρ.letter = (w.take groups[j].posOf).map ρ.letter ++ (groups[j].role.input.map ρ.letter ++
        (w.drop (groups[j].posOf + groups[j].role.input.length)).map ρ.letter) := by
      conv_lhs => rw [hw]
      simp only [List.map_append, List.append_assoc]
    intro h0
    apply h
    rw [normSumL_eq_trace ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hinj hcov cfg hσ parI hpar
      hfrL hfrRL hplainL groups j e hb _ _ _ hLUR z, ← map_redOpK_eq_zero_iff σc κ hκ] at h0
    rw [normSumL_succ_eq_trace ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hinj hcov cfg hσ parI hpar
      hfrL hfrRL hplainL groups j _ hg e hb hrG gl e' hgl he' z, eq_zero_of_map_eq_zero κ h0, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.trace_zero]
  · have htake : groups.take (j + 1) = groups.take j := by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    unfold normSumL prefixTL at h ⊢
    rw [htake] at h
    exact h

include hinj hcov hσ hpar hfrL hfrRL hplainL in
/-- **A group step satisfies the class union hypotheses**: by the cap rule step with the image of the reduced operator
of the prefix before the group on the input word of its role, and the key of the group. The summed norms of the
prefixes and the trace kernel of the reduced operators belong to the scaled family, whose members the operation
preserves. -/
theorem classUnion_groupStep (κ : Lp.K →+* ℂ) (hκ : ∀ x, κ (σc x) = star (κ x))
    (family : ClosedRecordFamily (Lp.toMatrixValuePresentation d))
    (hfin : (projectiveRay (Lp.toMatrixValuePresentation d).K '' family.functions (d * d)).Finite)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hop : IsMalTsev operation ∧ ∀ m (f : (Fin m → Fin d) → Lp.K), f ∈ family.scaled.functions m →
      PreservesRelation operation (fun a => f a ≠ 0))
    {kt : ℕ} (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) (j : ℕ) (g : Group N W)
    (hg : groups[j]? = some g) (hroot : g.role ≠ .root) (r : ℕ) (positive : 0 < r)
    (hr : d ^ (groupKeyPos ρ cfg g (prefixStateL ρ cfg groups j)).length *
      (Fintype.card J₀ ^ (g.role.input.length + 1) * sd ^ strandLen (sOf ρ) (g.role.input.map ρ.letter)) ≤ r)
    (hnj : (fun z : Fin kt → Fin d => normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par cfg
      groups j z) ∈ family.scaled.functions kt)
    (hnj1 : (fun z : Fin kt → Fin d => normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par cfg
      groups (j + 1) z) ∈ family.scaled.functions kt)
    (hk : ∀ (w : List (CompiledLetter N)) (e : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter)),
      buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩ →
      ∀ L U R : List (Fin T.letters), w.map ρ.letter = L ++ (U ++ R) →
      (fun u : Fin (kt + kt) → Fin d =>
        (redOpK σc (stateCoefAll (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par
          (fun i => u (Fin.castAdd kt i)))
          (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) L U R) *
        redOpK σc (stateCoefAll (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par
          (fun i => u (Fin.natAdd kt i)))
          (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) L U
            R)).trace) ∈ family.scaled.functions (kt + kt)) :
    ∃ cls : (Fin kt → Fin d) → Fin r, SymPlGH.Evaluation.Summation.ClassUnionHypotheses
      (capStepLBits (lettersOfL 2 (closedSlots N T) d nJ) (closedSlots N T * posBound ρ roleOf (d := d))
        (withReaders T.signature).coupons (1 + 2 * N))
      (stepSameL (tabLabcProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc) Lp par
        (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc))
      (stepKeepL (tabLabcProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc) Lp par
        (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc))
      r operation (groupStepL ρ roleOf cfg groups j g)
      (fun z => normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par cfg groups j z ≠ 0) cls
      (fun z => normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par cfg groups (j + 1) z ≠ 0) := by
  classical
  obtain ⟨w, w', hrA, hrG⟩ := run_prefix_group ρ groups hrun j g hg
  obtain ⟨e, hb⟩ := buildLayers_of_run ρ [.even] w _ hrA
  obtain ⟨gl, e', hgl, he', -⟩ := stepAt_prefix_group ρ (sOf ρ)
    (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (fun _ : Fin kt => (0 : Fin d)))
    (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) groups j g hg e hb hrG
  obtain ⟨hle, hw⟩ := Group.split_of_run ρ.words g hrG
  have hstate : (prefixStateL ρ cfg groups j).1 = w := layersStateSL_fst_of_run ρ cfg _ _ _ _ _ w hrA
  have hLUR : w.map ρ.letter = (w.take g.posOf).map ρ.letter ++ (g.role.input.map ρ.letter ++
      (w.drop (g.posOf + g.role.input.length)).map ρ.letter) := by
    conv_lhs => rw [hw]
    simp only [List.map_append, List.append_assoc]
  have hLUR' : (w.take g.posOf ++ g.role.output ρ.words ++ w.drop (g.posOf + g.role.input.length)).map ρ.letter =
      (w.take g.posOf).map ρ.letter ++ ((g.role.output ρ.words).map ρ.letter ++
        (w.drop (g.posOf + g.role.input.length)).map ρ.letter) := by
    simp only [List.map_append, List.append_assoc]
  have hLlen : ((w.take g.posOf).map ρ.letter).length = g.posOf := by
    rw [List.length_map, List.length_take]
    omega
  set Q := decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0 with hQ
  set P := fun z : Fin kt → Fin d => PExpr.lkval (sOf ρ)
    (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par z)
    (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) gl
      (0 + couponCount (rootExpr ρ) + couponCount e) (0 + tagCount (rootExpr ρ) + tagCount e)) with hP
  set A := fun z : Fin kt → Fin d =>
    redOpK σc (stateCoefAll (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par z) Q
      ((w.take g.posOf).map ρ.letter) (g.role.input.map ρ.letter) ((w.drop (g.posOf + g.role.input.length)).map
        ρ.letter)) with hA
  set M := fun z : Fin kt → Fin d => (A z).map κ with hM
  set ps := groupKeyPos ρ cfg g (prefixStateL ρ cfg groups j) with hps
  -- the summed norms before and after the group
  have hnorm : ∀ z : Fin kt → Fin d,
      normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par cfg groups j z = (A z).trace :=
    fun z => normSumL_eq_trace ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hinj hcov cfg hσ parI hpar
      hfrL hfrRL hplainL groups j e hb _ _ _ hLUR z
  have hnorm' : ∀ z : Fin kt → Fin d,
      normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par cfg groups (j + 1) z =
        (pathMat (sOf ρ) (P z) (g.role.input.map ρ.letter) ((g.role.output ρ.words).map ρ.letter) * A z *
          ((pathMat (sOf ρ) (P z) (g.role.input.map ρ.letter) ((g.role.output ρ.words).map ρ.letter)).map
            σc)ᵀ).trace :=
    fun z => normSumL_succ_eq_trace ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hinj hcov cfg hσ parI
      hpar hfrL hfrRL hplainL groups j g hg e hb hrG gl e' hgl he' z
  have hpos : ∀ z, IsGram (M z) := fun z => isGram_map_redOpK σc κ hκ _
  have hsupp : ∀ z, normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par cfg groups j z ≠ 0 ↔
      M z ≠ 0 := by
    intro z
    rw [hnorm z, Ne, Ne, map_redOpK_eq_zero_iff σc κ hκ]
  -- the trace kernel
  have hkf := hk w e hb _ _ _ hLUR
  have hfM : ∀ a b : Fin kt → Fin d, κ ((A (fun i => Fin.append a b (Fin.castAdd kt i)) *
      A (fun i => Fin.append a b (Fin.natAdd kt i))).trace) = (M a * M b).trace := by
    intro a b
    simp only [Fin.append_left, Fin.append_right]
    exact (trace_map_mul_map κ _ _).symm
  have hR1 := oneNonzeroValue_of_mem family hfin κ M hpos _ hkf hfM
  refine classUnion_of_prefixStep _ _ _ r operation _ M (keyOf ps) hpos hR1 hsupp ?_ ?_ positive hop.1
    ?_ ?_ (keyOf_labelCongruence ps operation _)
    (labelCongruence_of_mem (P := Lp.toMatrixValuePresentation d) κ operation M hpos hR1
      (fun u : Fin (kt + kt) → Fin d => (A (fun i => u (Fin.castAdd kt i)) * A (fun i => u (Fin.natAdd kt i))).trace)
      (hop.2 _ _ hkf) hfM _ hsupp) ?_ ?_
  · -- passEq
    intro a b _ _ hkey hMab
    have hAab : A a = A b := by
      ext u v
      exact κ.injective (congrFun (congrFun hMab u) v)
    have hPab : P a = P b := lkval_group_eq_of_key ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par cfg a b
      groups j g hg e hb gl hgl ((keyOf_eq_iff ps a b).mp hkey)
    show normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par cfg groups (j + 1) a ≠ 0 ↔
      normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par cfg groups (j + 1) b ≠ 0
    rw [hnorm' a, hnorm' b, hAab, hPab]
  · -- card
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, List.length_map]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne d))
      (length_keyPosAt_le ps kt))) hr
  · -- preserves
    exact hop.2 kt _ hnj
  · -- unionPreserved
    intro a b c ha hb hc
    have h2 := hop.2 kt _ hnj1 a b c ha.2 hb.2 hc.2
    exact ⟨normSumL_mono ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hinj hcov cfg hσ parI hpar
      hfrL hfrRL hplainL κ hκ groups hrun j _ h2, h2⟩
  · -- compare
    intro a b _ _
    rw [stepSameL_run]
    have hk1 : (∀ p ∈ (groupStepL (d := d) (nJ := nJ) ρ roleOf cfg groups j g).1,
        (List.ofFn a).getD p 0 = (List.ofFn b).getD p 0) ↔
        keyOf ps a = keyOf ps b := (keyOf_eq_iff ps a b).symm
    refine (and_congr hk1 Iff.rfl).trans (and_congr_right fun hkey => ?_)
    have hUl := inputLabs_eq_of_key ρ cfg a b g (prefixStateL ρ cfg groups j) ((keyOf_eq_iff ps a b).mp hkey)
    have htr := trace_redOpK_prefix_compareTL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hinj hcov
        cfg
      parI hpar hfrL hfrRL hplainL hσ a b groups j e hb _ _ _ hLUR
      (by simp only [ne_eq, List.map_eq_nil_iff]; exact CompiledRole.input_ne_nil _ hroot)
      (by rw [hLlen, List.length_map]; exact hUl)
    have hsum : ∑ i : Fin nJ, (strandValueProgram Lp par (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)).run
        ((groupStepL ρ roleOf cfg groups j g).2.1.map
          (instantiateRefL (tabOfProgramAt (tabLabcProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML
              σc) i)
            (List.ofFn a, List.ofFn b))) = (A a * A b).trace := by
      rw [sum_tabOfProgramAt_tabLabc ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc
        (fun tab => (strandValueProgram Lp par (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)).run
          ((groupStepL ρ roleOf cfg groups j g).2.1.map (instantiateRefL tab (List.ofFn a, List.ofFn b)))), htr]
      simp only [groupStepL, groupCmpTL, prefixTL, hstate, hLlen, List.length_map]
      rw [template_decorateL_prefixExpr ρ cfg (sOf ρ) (couponLLc ρ roleOf (d := d) (nJ := nJ))
        (readerLLc ρ roleOf (d := d) (nJ := nJ)) groups j e hb]
    rw [hsum, show (M a * M b).trace = κ (A a * A b).trace from trace_map_mul_map κ _ _]
    exact ⟨fun h h0 => h (κ.injective (by rw [h0, map_zero])), fun h h0 => h (by rw [h0, map_zero])⟩
  · -- test
    intro a _
    rw [stepKeepL_run, sum_tabOfProgramAt_tabLabc ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc
      (fun tab => (strandValueProgram Lp par (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)).run
        ((groupStepL ρ roleOf cfg groups j g).2.2.map (instantiateRefL tab (List.ofFn a, List.ofFn a))))]
    rfl

include hinj hcov hσ hpar hfrL hfrRL hplainL in
/-- **The first step satisfies the class union hypotheses**: by the cap rule step with the constant matrix of the unit
and the key of the first guarded group. The root and the plain groups before that group read only the first tag, which
the key contains, so tuples with the same key give the prefix before the group the same reduced operator, and the prefix
through it the same summed norm. -/
theorem classUnion_firstStep (κ : Lp.K →+* ℂ) (operation : Fin d → Fin d → Fin d → Fin d)
    (hmal : IsMalTsev operation) {kt : ℕ} (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (hplain : ∀ g ∈ groups, ∀ pos k, g = .plain pos k → isPlain k = true) (g : Group N W)
    (hg : groups[firstGuard groups]? = some g)
    (h0 : 0 ∈ groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) groups (firstGuard groups)))
    (hpres : PreservesRelation operation fun z : Fin kt → Fin d =>
      normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par (stdConfig ρ.words) groups
        (firstGuard groups + 1) z ≠ 0)
    (hJ : Nonempty J₀) (r : ℕ) (positive : 0 < r)
    (hr : d ^ (groupKeyPos ρ (stdConfig ρ.words) g
      (prefixStateL ρ (stdConfig ρ.words) groups (firstGuard groups))).length ≤ r) :
    ∃ cls : (Fin kt → Fin d) → Fin r, SymPlGH.Evaluation.Summation.ClassUnionHypotheses
      (capStepLBits (lettersOfL 2 (closedSlots N T) d nJ) (closedSlots N T * posBound ρ roleOf (d := d))
        (withReaders T.signature).coupons (1 + 2 * N))
      (stepSameL (tabLabcProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc) Lp par
        (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc))
      (stepKeepL (tabLabcProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc) Lp par
        (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc))
      r operation (firstStepOf (groupStepL ρ roleOf (stdConfig ρ.words) groups (firstGuard groups) g)) (fun _ => True)
      cls (fun z => normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par (stdConfig ρ.words) groups
        (firstGuard groups + 1) z ≠ 0) := by
  classical
  set j := firstGuard groups with hjdef
  obtain ⟨w, w', hrA, hrG⟩ := run_prefix_group ρ groups hrun j g hg
  obtain ⟨e, hb⟩ := buildLayers_of_run ρ [.even] w _ hrA
  obtain ⟨gl, e', hgl, he', -⟩ := stepAt_prefix_group ρ (sOf ρ)
    (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (fun _ : Fin kt => (0 : Fin d)))
    (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups) groups j g hg e hb
    hrG
  set ps := groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) groups j) with hps
  set Q := decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
    (prefixExpr ρ e) 0 0 with hQ
  have hnorm' : ∀ z : Fin kt → Fin d,
      normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par (stdConfig ρ.words) groups (j + 1) z =
        (pathMat (sOf ρ) (PExpr.lkval (sOf ρ)
          (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par z)
          (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups) gl
            (0 + couponCount (rootExpr ρ) + couponCount e) (0 + tagCount (rootExpr ρ) + tagCount e)))
          (g.role.input.map ρ.letter) ((g.role.output ρ.words).map ρ.letter) *
        redOpK σc (stateCoefAll (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par z) Q
          ((w.take g.posOf).map ρ.letter) (g.role.input.map ρ.letter)
          ((w.drop (g.posOf + g.role.input.length)).map ρ.letter)) *
        ((pathMat (sOf ρ) (PExpr.lkval (sOf ρ)
          (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par z)
          (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups) gl
            (0 + couponCount (rootExpr ρ) + couponCount e) (0 + tagCount (rootExpr ρ) + tagCount e)))
          (g.role.input.map ρ.letter) ((g.role.output ρ.words).map ρ.letter)).map σc)ᵀ).trace :=
    fun z => normSumL_succ_eq_trace ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hinj hcov
      (stdConfig ρ.words) hσ parI hpar hfrL hfrRL hplainL groups j g hg e hb hrG gl e' hgl he' z
  -- the prefix before the first guarded group reads only the first tag
  have hpl := plain_of_mem_take_firstGuard groups
  have hcR : couponCount (rootExpr ρ) = 1 := couponCount_castExpr _ _ _
  have htR : tagCount (rootExpr ρ) = 0 := tagCount_castExpr _ _ _
  have hce : couponCount e = j := by
    have h := couponCount_foldl ρ [.even] _ [.even] (Expr.id _) w e hb
    simp only [couponCount, zero_add] at h
    rw [h, roleLayerCount_plain ρ _ hpl, List.length_take]
    have : firstGuard groups ≤ groups.length := List.findIdx_le_length
    omega
  have hte : tagCount e = 0 := by
    have h := tagCount_foldl ρ [.even] _ [.even] (Expr.id _) w e hb
    rw [h, readCount_plain ρ _ hpl]
    rfl
  have hcP : couponCount (prefixExpr ρ e) = 1 + j := by
    simp only [prefixExpr, couponCount, hcR]
    rw [couponCount_castExpr, hce]
  have htP : tagCount (prefixExpr ρ e) = 0 := by
    simp only [prefixExpr, tagCount, htR]
    rw [tagCount_castExpr, hte]
  have hQkey : ∀ a b : Fin kt → Fin d, (List.ofFn a).getD 0 0 = (List.ofFn b).getD 0 0 →
      PExpr.lkval (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par a) Q =
        PExpr.lkval (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par b) Q := by
    intro a b hab
    refine lkval_compiledKerL_eq_of_rawKey ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par Q
      ((rawKey_eq_iff _ a b).mpr fun p hp => ?_)
    obtain ⟨a', ha', hp'⟩ := List.mem_flatMap.mp hp
    rcases mem_atoms_decorateL _ _ _ 0 0 a' ha' with ⟨k, -, hk, he₁⟩ | ⟨k, -, hk, -⟩
    · rw [hcP] at hk
      have hzero := compiledRefsL_leading ρ groups hplain (k := k) (by omega)
      have hp0 : p = 0 := by
        simp only [refPos, he₁, hzero, List.mem_cons, List.not_mem_nil, or_false, or_self] at hp'
        exact hp'
      rw [hp0]
      exact hab
    · rw [htP] at hk
      omega
  have hone : IsGram (1 : Matrix Unit Unit ℂ) :=
    ⟨1, Matrix.of fun _ _ => 1, by
      ext u v
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]⟩
  have hnJ : (nJ : Lp.K) ≠ 0 := by
    have hpos : 0 < nJ := by
      rw [← Fintype.card_fin nJ, ← Fintype.card_congr eJ]
      exact Fintype.card_pos
    intro h
    have := congrArg κ h
    rw [map_natCast, map_zero, Nat.cast_eq_zero] at this
    omega
  refine classUnion_of_prefixStep _ _ _ r operation _ (ι := Unit) (fun _ => (1 : Matrix Unit Unit ℂ))
    (keyOf ps) (fun _ => hone) ⟨1, fun _ _ _ => by simp⟩ (fun _ => ⟨fun _ => one_ne_zero,
      fun _ => trivial⟩) ?_ ?_ positive hmal (fun _ _ _ _ _ _ => trivial) ?_ (keyOf_labelCongruence _ operation _)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl) ?_ ?_
  · -- passEq
    intro a b _ _ hkey _
    have hk := (keyOf_eq_iff ps a b).mp hkey
    have hPab := lkval_group_eq_of_key ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (stdConfig ρ.words)
      a b groups j g hg e hb gl hgl hk
    have hQab := hQkey a b (hk 0 h0)
    show normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par (stdConfig ρ.words) groups (j + 1) a ≠
        0 ↔
      normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par (stdConfig ρ.words) groups (j + 1) b ≠ 0
    rw [hnorm' a, hnorm' b, hPab]
    unfold stateCoefAll stateCoefAt
    rw [hQab]
  · -- card
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_unit, mul_one]
    exact le_trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne d)) (length_keyPosAt_le _ kt)) hr
  · -- unionPreserved
    intro a b c ha hb hc
    exact ⟨trivial, hpres a b c ha.2 hb.2 hc.2⟩
  · -- compare
    intro a b _ _
    rw [stepSameL_run]
    have hk1 : (∀ p ∈ (firstStepOf (groupStepL (d := d) (nJ := nJ) ρ roleOf (stdConfig ρ.words) groups j g)).1,
        (List.ofFn a).getD p 0 = (List.ofFn b).getD p 0) ↔ keyOf ps a = keyOf ps b :=
      (keyOf_eq_iff _ a b).symm
    refine (and_congr hk1 Iff.rfl).trans (and_congr_right fun _ => ?_)
    have hsum : ∑ i : Fin nJ, (strandValueProgram Lp par (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)).run
        ((firstStepOf (groupStepL (d := d) (nJ := nJ) ρ roleOf (stdConfig ρ.words) groups j g)).2.1.map
          (instantiateRefL (tabOfProgramAt (tabLabcProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML
              σc) i)
            (List.ofFn a, List.ofFn b))) = (nJ : Lp.K) := by
      simp only [firstStepOf, List.map_nil, strandValueProgram_run_nil, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum]
    simp only [Matrix.mul_one, Matrix.trace_one, Fintype.card_unit, Nat.cast_one, ne_eq, one_ne_zero,
      not_false_eq_true, iff_true]
    exact hnJ
  · -- test
    intro a _
    rw [stepKeepL_run, sum_tabOfProgramAt_tabLabc ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc
      (fun tab => (strandValueProgram Lp par (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)).run
        ((firstStepOf (groupStepL ρ roleOf (stdConfig ρ.words) groups j g)).2.2.map
          (instantiateRefL tab (List.ofFn a, List.ofFn a))))]
    rfl

include hinj hcov hσ hpar hfrL hfrRL hplainL in
/-- **Each support is the previous one cut by the passing set of its step.** -/
theorem capSupportL_succ (κ : Lp.K →+* ℂ) (hκ : ∀ x, κ (σc x) = star (κ x)) (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) {kt : ℕ} (j : ℕ) :
    capSupportL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par cfg groups (kt := kt) (j + 1) =
      fun a => capSupportL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par cfg groups j a ∧
        capSupportL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par cfg groups (j + 1) a := by
  funext a
  refine propext ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  cases j with
  | zero => trivial
  | succ j =>
    exact normSumL_mono ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hinj hcov cfg hσ parI hpar hfrL
        hfrRL hplainL κ hκ groups hrun (firstGuard groups + (j + 1)) a h

/-- **The steps of the cap rule**, when a group is guarded: the first step, then the steps of the groups after it. -/
theorem capStepsL_eq (groups : List (Group N W)) (hguard : firstGuard groups < groups.length) :
    capStepsL ρ roleOf cfg groups (d := d) (nJ := nJ) =
      firstStepOf (groupStepL ρ roleOf cfg groups (firstGuard groups) groups[firstGuard groups]) ::
        (groups.mapIdx fun j g => groupStepL ρ roleOf cfg groups j g).drop (firstGuard groups + 1) := by
  unfold capStepsL
  rw [List.drop_eq_getElem_cons (by simpa using hguard)]
  simp [List.getElem_mapIdx]

include hinj hcov hσ hpar hfrL hfrRL hplainL in
/-- **Every step of the cap rule satisfies the class union hypotheses**, between consecutive supports. -/
theorem classUnion_capStepsL (κ : Lp.K →+* ℂ) (hκ : ∀ x, κ (σc x) = star (κ x))
    (family : ClosedRecordFamily (Lp.toMatrixValuePresentation d))
    (hfin : (projectiveRay (Lp.toMatrixValuePresentation d).K '' family.functions (d * d)).Finite)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hop : IsMalTsev operation ∧ ∀ m (f : (Fin m → Fin d) → Lp.K), f ∈ family.scaled.functions m →
      PreservesRelation operation (fun a => f a ≠ 0))
    (hJ : Nonempty J₀) {kt : ℕ} (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (hroot : ∀ g ∈ groups, g.role ≠ .root) (hplain : ∀ g ∈ groups, ∀ pos k, g = .plain pos k → isPlain k = true)
    (hguard : firstGuard groups < groups.length)
    (h0 : 0 ∈ groupKeyPos ρ (stdConfig ρ.words) groups[firstGuard groups]
      (prefixStateL ρ (stdConfig ρ.words) groups (firstGuard groups)))
    (r : ℕ) (positive : 0 < r)
    (hr : ∀ j (g : Group N W), groups[j]? = some g → d ^ (groupKeyPos ρ (stdConfig ρ.words) g
      (prefixStateL ρ (stdConfig ρ.words) groups j)).length *
      (Fintype.card J₀ ^ (g.role.input.length + 1) * sd ^ strandLen (sOf ρ) (g.role.input.map ρ.letter)) ≤ r)
    (hn : ∀ j', firstGuard groups < j' → (fun z : Fin kt → Fin d => normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL
      frSh plainML σc par (stdConfig ρ.words) groups j' z) ∈ family.scaled.functions kt)
    (hk : ∀ (j : ℕ) (w : List (CompiledLetter N))
      (e : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter)), firstGuard groups < j →
      buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩ →
      ∀ L U R : List (Fin T.letters), w.map ρ.letter = L ++ (U ++ R) →
      (fun u : Fin (kt + kt) → Fin d =>
        (redOpK σc (stateCoefAll (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par
          (fun i => u (Fin.castAdd kt i)))
          (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
            (prefixExpr ρ e) 0 0) L U R) *
        redOpK σc (stateCoefAll (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par
          (fun i => u (Fin.natAdd kt i)))
          (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
            (prefixExpr ρ e) 0 0) L U R)).trace) ∈ family.scaled.functions (kt + kt))
    (j : ℕ) (hj : j < (capStepsL ρ roleOf (stdConfig ρ.words) groups (d := d) (nJ := nJ)).length) :
    ∃ cls : (Fin kt → Fin d) → Fin r, SymPlGH.Evaluation.Summation.ClassUnionHypotheses
      (capStepLBits (lettersOfL 2 (closedSlots N T) d nJ) (closedSlots N T * posBound ρ roleOf (d := d))
        (withReaders T.signature).coupons (1 + 2 * N))
      (stepSameL (tabLabcProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc) Lp par
        (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc))
      (stepKeepL (tabLabcProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc) Lp par
        (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc))
      r operation (capStepsL ρ roleOf (stdConfig ρ.words) groups)[j]
      (capSupportL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par (stdConfig ρ.words) groups j) cls
      (capSupportL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par (stdConfig ρ.words) groups
        (j + 1)) := by
  have hsteps := capStepsL_eq ρ roleOf (stdConfig ρ.words) groups hguard (d := d) (nJ := nJ)
  have hlen : (capStepsL ρ roleOf (stdConfig ρ.words) groups (d := d) (nJ := nJ)).length =
      groups.length - firstGuard groups := by
    rw [hsteps]
    simp only [List.length_cons, List.length_drop, List.length_mapIdx]
    omega
  have hg0 : groups[firstGuard groups]? = some groups[firstGuard groups] := List.getElem?_eq_getElem hguard
  cases j with
  | zero =>
    have hget : (capStepsL ρ roleOf (stdConfig ρ.words) groups (d := d) (nJ := nJ))[0] =
        firstStepOf (groupStepL ρ roleOf (stdConfig ρ.words) groups (firstGuard groups) groups[firstGuard groups]) := by
      simp only [hsteps, List.getElem_cons_zero]
    rw [hget]
    have hrg := hr _ _ hg0
    have hpos : 0 < Fintype.card J₀ ^ (groups[firstGuard groups].role.input.length + 1) *
        sd ^ strandLen (sOf ρ) (groups[firstGuard groups].role.input.map ρ.letter) := by
      have : 0 < Fintype.card J₀ := @Fintype.card_pos J₀ _ hJ
      have := NeZero.pos sd
      positivity
    exact classUnion_firstStep ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hinj hcov hσ parI hpar
      hfrL hfrRL hplainL κ operation hop.1 groups hrun hplain _ hg0 h0 (hop.2 kt _ (hn _ (by omega))) hJ r positive
      (le_trans (Nat.le_mul_of_pos_right _ hpos) hrg)
  | succ i =>
    have hi : firstGuard groups + 1 + i < groups.length := by
      rw [hlen] at hj
      omega
    have hgi : groups[firstGuard groups + 1 + i]? = some groups[firstGuard groups + 1 + i] :=
      List.getElem?_eq_getElem hi
    have hget : (capStepsL ρ roleOf (stdConfig ρ.words) groups (d := d) (nJ := nJ))[i + 1] =
        groupStepL ρ roleOf (stdConfig ρ.words) groups (firstGuard groups + 1 + i)
          groups[firstGuard groups + 1 + i] := by
      simp only [hsteps, List.getElem_cons_succ, List.getElem_drop, List.getElem_mapIdx]
    have hs1 : capSupportL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par (stdConfig ρ.words) groups
        (kt := kt) (i + 1) = fun z => normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par
          (stdConfig ρ.words) groups (firstGuard groups + 1 + i) z ≠ 0 := by
      funext z
      simp only [capSupportL]
      rw [show firstGuard groups + (i + 1) = firstGuard groups + 1 + i by omega]
    have hs2 : capSupportL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par (stdConfig ρ.words) groups
        (kt := kt) (i + 1 + 1) = fun z => normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par
          (stdConfig ρ.words) groups (firstGuard groups + 1 + i + 1) z ≠ 0 := by
      funext z
      simp only [capSupportL]
      rw [show firstGuard groups + (i + 1 + 1) = firstGuard groups + 1 + i + 1 by omega]
    rw [hget, hs1, hs2]
    exact classUnion_groupStep ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hinj hcov
      (stdConfig ρ.words) hσ parI hpar hfrL hfrRL hplainL κ hκ family hfin operation hop groups hrun
      (firstGuard groups + 1 + i) _ hgi (hroot _ (List.getElem_mem hi)) r positive (hr _ _ hgi) (hn _ (by omega))
      (hn _ (by omega))
      (fun w e hb => hk _ w e (by omega) hb)

end Compiled

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
