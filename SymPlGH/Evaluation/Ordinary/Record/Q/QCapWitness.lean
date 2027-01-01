module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QWitnessPres
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QGroupStep
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelCapWitness

/-!
# The data of the cap rule of a type Q record

Lemma 17.26 (prefixes: start with the unit, and make the root one step and each subsequent group one step on
consecutive letters; comparison; last average: at the empty output keep the vector $d_z=(D_z(x))_{x\in J_0}$
of values of the closed diagram, and apply the same rule on this bounded space with scalar neighbours,
$M_z=d_zd_z^*$ and the single row $P=(1/|J_0|,\ldots,1/|J_0|)$; at each of the polynomially many groups the
positive tests are applied to the key, the comparison and the new norm), with Lemmas 12.7 and 12.8.

The steps of the prefix witness of a Q record (`qCapSteps`) are the first step from the unit through the first guarded
group, with the key of that group; one step per later group, with the key of the group (`qGroupStepQ`), the Q template
of its comparison and that of its next norm; and the last average, with the empty key. The norms between them
(`qNormChain`) are the unit, the summed norms of the prefixes after the first guarded group (`qNormL`) and the record.

* The prefix before the first guarded group reads only the first tag, which the key of that group contains, so the
  summed norm through that group is decided by the key (`qNormL_firstGuard_key`).
* After all the groups the summed norm is the sum over the exterior labels of the squared closed values `qLastVal`
  (`qNormL_last`), and the trace kernel of the last average is the product of the two inner products of the vectors of
  closed values (`trace_redOpK_vec`).
* `qCapFacts`: the facts of the cap rule for these steps, from the memberships of the summed norms and of the trace
  kernels, the value links of the templates and the support of the record.
* `qCapWitnessData`: the data of the cap rule of the Q record at every input, with the start frame of all tuples
  (`startFullProg`) and a costed print of the steps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix SymPlGH.Evaluation.Odd.Overlap SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Odd.Record
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.GHStatement
open SymPlGH.Problem.CaiChen Strand LabelProp

namespace Ribbon

/-- **The trace kernel of two vectors** with reduced operators `u uᴴ` and `v vᴴ` is the product of the two inner
products. -/
theorem trace_redOpK_vec {K : Type} [CommRing K] (σ : K →+* K) {Λ : Type} [Fintype Λ] (u v : Λ → K) :
    (redOpK σ (fun i : Unit × Λ × Unit => u i.2.1) * redOpK σ (fun i : Unit × Λ × Unit => v i.2.1)).trace =
      (∑ x, σ (u x) * v x) * ∑ y, σ (v y) * u y := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, redOpK, Matrix.of_apply, Fintype.sum_unique]
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

section Compiled

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L}
  (ρ : CompiledRoles Tb N W) {sd : ℕ} [NeZero sd] {Λ : Type} [Fintype Λ] [DecidableEq Λ] (σ : L.K →+* L.K)
  {m R D nA nC nJ : ℕ} [NeZero R] [NeZero D] (codeLetter : Fin m → Fin 4 → Fin m)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  {Bq : Type} (bq : BitEncoding Bq)
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qBitL : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × Bq) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) bq)
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))
  (family : ClosedRecordFamily (L.toMatrixValuePresentation D))
  (hfin : (projectiveRay (L.toMatrixValuePresentation D).K '' family.functions (D * D)).Finite)
  (κ : L.K →+* ℂ) {kt : ℕ}
  (F : (Fin kt → Fin D) → RefAtomL (withReaders Tb.signature) (1 + 2 * N) → List Λ → List Λ → List (Fin sd) →
    List (Fin sd) → L.K)

/-- **The step of a group after the first guarded group**: the key of the group, the comparison template and the
template of the next norm. -/
def qGroupStepQ (groups : List (Group N W)) (cmpT testT : ℕ → QTemplateL m R nA nC Bq) (j : ℕ) (g : Group N W) :
    QCapStepL m R nA nC Bq :=
  (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) groups j), (cmpT j, testT j))

/-- **The steps of the prefix witness of a Q record**: the first step from the unit with the key of the first guarded
group, the comparison template `cmp0` and the template of the norm through that group; the steps of the later groups;
the last average with the empty key. -/
def qCapSteps (groups : List (Group N W)) (cmpT testT : ℕ → QTemplateL m R nA nC Bq)
    (cmp0 cmpLast testLast : QTemplateL m R nA nC Bq) : List (QCapStepL m R nA nC Bq) :=
  match groups[firstGuard groups]? with
  | some g => ((qGroupStepQ ρ groups cmpT testT (firstGuard groups) g).1, (cmp0, testT (firstGuard groups))) ::
      ((groups.mapIdx (qGroupStepQ ρ groups cmpT testT)).drop (firstGuard groups + 1) ++ [([], (cmpLast, testLast))])
  | none => [([], (cmpLast, testLast))]

/-- **The norms of the prefix witness of a Q record**: the unit, the summed norms of the prefixes after the first
guarded group, and the record. -/
def qNormChain (groups : List (Group N W)) (record : (Fin kt → Fin D) → L.K) : ℕ → (Fin kt → Fin D) → L.K
  | 0 => fun _ => 1
  | i + 1 => if i < groups.length - firstGuard groups then
      qNormL ρ (stdConfig ρ.words) (sOf ρ) σ F groups (firstGuard groups + 1 + i) else record

/-- **The closed value at an exterior label** of the decorated expression of all the groups. -/
def qLastVal (groups : List (Group N W)) (z : Fin kt → Fin D) (x : Λ) : L.K :=
  match buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) with
  | some ⟨_, e⟩ => PExpr.lkval (sOf ρ) (F z) (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
      (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ e) 0 0) [x] [] [x] []
  | none => 0

/-- **After all the groups the summed norm is the sum over the exterior labels of the squared closed values.** -/
theorem qNormL_last (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) (z : Fin kt → Fin D) :
    qNormL ρ (stdConfig ρ.words) (sOf ρ) σ F groups groups.length z =
      ∑ x : Λ, σ (qLastVal ρ F groups z x) * qLastVal ρ F groups z x := by
  obtain ⟨e, hb⟩ := buildLayers_of_run ρ [.even] [] _ hrun
  unfold qNormL qLastVal
  rw [List.take_length, hb]
  refine Finset.sum_congr rfl fun x _ => ?_
  set E := decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
    (prefixExpr ρ e) 0 0 with hE
  have hX : ∀ X : Fin (strandLen (sOf ρ) (([] : List (CompiledLetter N)).map ρ.letter)) → Fin sd, List.ofFn X = [] :=
    fun X => by apply List.eq_nil_of_length_eq_zero; rw [List.length_ofFn]; rfl
  have hz : ∀ Lp : Fin ((([] : List (CompiledLetter N)).map ρ.letter).length + 1) → Λ, Lp ≠ (fun _ => x) →
      PExpr.lkval (sOf ρ) (F z) E (List.ofFn Lp) [] [x] [] = 0 := by
    intro Lp hL
    by_contra h
    have h1 := (endsPres_lkval E (List.ofFn Lp) [] [x] [] (by simp) (by simp) h).1
    apply hL
    funext i
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi
    simpa [List.ofFn_succ] using h1
  simp only [hX]
  rw [Finset.sum_eq_single (fun _ => x)
    (fun Lp _ hL => Finset.sum_eq_zero fun X _ => by rw [hz Lp hL, map_zero, zero_mul]) (by simp)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  simp [List.ofFn_succ, strandLen]
  rfl

/-- **The summed norm through the first guarded group is decided by the key of that group**, for kernels reading the
tags of their references: the root and the plain groups before it read only the first tag, which the key contains. -/
theorem qNormL_firstGuard_key (hF : ReadsRefs F) (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (hplain : ∀ g ∈ groups, ∀ pos k, g = .plain pos k → isPlain k = true) (g : Group N W)
    (hg : groups[firstGuard groups]? = some g)
    (h0 : 0 ∈ groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) groups (firstGuard groups)))
    (a b : Fin kt → Fin D)
    (hkey : ∀ p ∈ groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) groups (firstGuard groups)),
      (List.ofFn a).getD p 0 = (List.ofFn b).getD p 0) :
    qNormL ρ (stdConfig ρ.words) (sOf ρ) σ F groups (firstGuard groups + 1) a =
      qNormL ρ (stdConfig ρ.words) (sOf ρ) σ F groups (firstGuard groups + 1) b := by
  classical
  set j := firstGuard groups with hjdef
  obtain ⟨w, w', hrA, hrG⟩ := run_prefix_group ρ groups hrun j g hg
  obtain ⟨e, hb⟩ := buildLayers_of_run ρ [.even] w _ hrA
  obtain ⟨gl, e', hgl, he', -⟩ := stepAt_prefix_group ρ (sOf ρ) (F a) (compiledRefsL ρ (stdConfig ρ.words) groups)
    (compiledReaderRefsL ρ (stdConfig ρ.words) groups) groups j g hg e hb hrG
  set Q := decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
    (prefixExpr ρ e) 0 0 with hQ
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
  have hQab : PExpr.lkval (sOf ρ) (F a) Q = PExpr.lkval (sOf ρ) (F b) Q := by
    refine lkval_eq_of_rawKey_reads (sOf ρ) hF Q ((rawKey_eq_iff _ a b).mpr fun p hp => ?_)
    obtain ⟨a', ha', hp'⟩ := List.mem_flatMap.mp hp
    rcases mem_atoms_decorateL _ _ _ 0 0 a' ha' with ⟨k, -, hk, he₁⟩ | ⟨k, -, hk, -⟩
    · rw [hcP] at hk
      have hzero := compiledRefsL_leading ρ groups hplain (k := k) (by omega)
      have hp0 : p = 0 := by
        simp only [refPos, he₁, hzero, List.mem_cons, List.not_mem_nil, or_false, or_self] at hp'
        exact hp'
      rw [hp0]
      exact hkey 0 h0
    · rw [htP] at hk
      omega
  rw [qNormL_succ_eq_trace ρ (stdConfig ρ.words) (sOf ρ) σ F groups j g hg e hb hrG gl e' hgl he' a,
    qNormL_succ_eq_trace ρ (stdConfig ρ.words) (sOf ρ) σ F groups j g hg e hb hrG gl e' hgl he' b,
    lkval_group_eq_of_key_reads ρ (stdConfig ρ.words) (sOf ρ) hF a b groups j g hg e hb gl hgl hkey]
  unfold stateCoefAll stateCoefAt
  rw [hQab]

/-- The cap steps of a type Q record. -/
theorem qCapSteps_eq (groups : List (Group N W)) (cmpT testT : ℕ → QTemplateL m R nA nC Bq)
    (cmp0 cmpLast testLast : QTemplateL m R nA nC Bq) (g : Group N W) (hg : groups[firstGuard groups]? = some g) :
    qCapSteps ρ groups cmpT testT cmp0 cmpLast testLast =
      ((qGroupStepQ ρ groups cmpT testT (firstGuard groups) g).1, (cmp0, testT (firstGuard groups))) ::
        ((groups.mapIdx (qGroupStepQ ρ groups cmpT testT)).drop (firstGuard groups + 1) ++
          [([], (cmpLast, testLast))]) := by
  unfold qCapSteps
  rw [hg]

/-- **The links of the prefix witness of a Q record** at its groups: the memberships of the summed norms after the
first guarded group and of the trace kernels of the group steps in the scaled family, the value links of the templates
(the comparison template of the first step never vanishes; at every later group the comparison template decides the
trace kernel and the norm template the next norm; the last comparison template decides the inner product of the
vectors of closed values and the last norm template the record), the membership of the kernel of the inner products,
and the record vanishing exactly where the sum of the closed values does and being zero or a member of the scaled
family. -/
structure QCapLinks (groups : List (Group N W)) (cmpT testT : ℕ → QTemplateL m R nA nC Bq)
    (cmp0 cmpLast testLast : QTemplateL m R nA nC Bq) (record : (Fin kt → Fin D) → L.K) : Prop where
  /-- The summed norms after the first guarded group are members of the scaled family. -/
  hn : ∀ j, firstGuard groups < j → j ≤ groups.length →
    (fun z => qNormL ρ (stdConfig ρ.words) (sOf ρ) σ F groups j z) ∈ family.scaled.functions kt
  /-- The trace kernels of the group steps are members of the scaled family, decided by the comparison templates on
  the pairs of tuples with equal keys. -/
  hk : ∀ j, firstGuard groups < j → j < groups.length → ∀ (g : Group N W), groups[j]? = some g →
    ∀ (w : List (CompiledLetter N)) (e₀ : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter)),
    buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e₀⟩ →
    ∃ ker : (Fin (kt + kt) → Fin D) → L.K, ker ∈ family.scaled.functions (kt + kt) ∧
      (∀ a b, ker (Fin.append a b) =
        (redOpK σ (stateCoefAll (sOf ρ) (F a) (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
            (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ e₀) 0 0)
            ((w.take g.posOf).map ρ.letter) (g.role.input.map ρ.letter)
            ((w.drop (g.posOf + g.role.input.length)).map ρ.letter)) *
          redOpK σ (stateCoefAll (sOf ρ) (F b) (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
            (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ e₀) 0 0)
            ((w.take g.posOf).map ρ.letter) (g.role.input.map ρ.letter)
            ((w.drop (g.posOf + g.role.input.length)).map ρ.letter))).trace) ∧
      ∀ a b, qNormL ρ (stdConfig ρ.words) (sOf ρ) σ F groups j a ≠ 0 →
        qNormL ρ (stdConfig ρ.words) (sOf ρ) σ F groups j b ≠ 0 →
        keyOf (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) groups j)) a =
          keyOf (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) groups j)) b →
        (qValueSumL codeLetter L par Tab bq tabP qBitL (List.ofFn a, List.ofFn b) (cmpT j) ≠ 0 ↔
          ker (Fin.append a b) ≠ 0)
  /-- The norm templates decide the next summed norms. -/
  htest : ∀ j, firstGuard groups ≤ j → j < groups.length → ∀ a : Fin kt → Fin D,
    (qValueSumL codeLetter L par Tab bq tabP qBitL (List.ofFn a, List.ofFn a) (testT j) ≠ 0 ↔
      qNormL ρ (stdConfig ρ.words) (sOf ρ) σ F groups (j + 1) a ≠ 0)
  /-- The comparison template of the first step never vanishes. -/
  hcmp0 : ∀ a b : Fin kt → Fin D,
    qValueSumL codeLetter L par Tab bq tabP qBitL (List.ofFn a, List.ofFn b) cmp0 ≠ 0
  /-- The kernel of the inner products of the vectors of closed values is a member of the scaled family. -/
  hKl : ∃ Kf : (Fin (kt + kt) → Fin D) → L.K, Kf ∈ family.scaled.functions (kt + kt) ∧
    ∀ a b, Kf (Fin.append a b) = ∑ x, σ (qLastVal ρ F groups a x) * qLastVal ρ F groups b x
  /-- The last comparison template decides the inner product of the vectors of closed values. -/
  hcmpL : ∀ a b : Fin kt → Fin D,
    qValueSumL codeLetter L par Tab bq tabP qBitL (List.ofFn a, List.ofFn b) cmpLast ≠ 0 ↔
      ∑ x, σ (qLastVal ρ F groups a x) * qLastVal ρ F groups b x ≠ 0
  /-- The last norm template decides the record. -/
  htestL : ∀ a : Fin kt → Fin D,
    qValueSumL codeLetter L par Tab bq tabP qBitL (List.ofFn a, List.ofFn a) testLast ≠ 0 ↔ record a ≠ 0
  /-- The record vanishes exactly where the sum of the closed values does. -/
  hrec : ∀ z, record z ≠ 0 ↔ ∑ x, qLastVal ρ F groups z x ≠ 0
  /-- The record is zero or a member of the scaled family. -/
  hrecP : record = 0 ∨ record ∈ family.scaled.functions kt

/-- **The facts of the cap rule of a Q record** for the steps of its prefix witness Lemma 17.26, from its
links, with the start frame of all tuples. -/
theorem qCapFacts (hκσ : ∀ x, κ (σ x) = star (κ x)) (hσ : ∀ x, σ (σ x) = x) (hJ : Nonempty Λ) (hF : ReadsRefs F)
    {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M) (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (hkind : ∀ g ∈ groups, GroupKind g) (hguard : firstGuard groups < groups.length)
    (hkt : totalReads ρ groups = kt) (cmpT testT : ℕ → QTemplateL m R nA nC Bq)
    (cmp0 cmpLast testLast : QTemplateL m R nA nC Bq) (record : (Fin kt → Fin D) → L.K)
    (H : QCapLinks ρ σ codeLetter par Tab bq tabP qBitL family F groups cmpT testT cmp0 cmpLast testLast record) :
    ∃ (support : ℕ → (Fin kt → Fin D) → Prop)
      (cls : ℕ → (Fin kt → Fin D) → Fin (D ^ 17 * (Fintype.card Λ ^ 3 * sd ^ 8)))
      (pass : ℕ → (Fin kt → Fin D) → Prop),
      (∀ j, support (j + 1) = fun a => support j a ∧ pass j a) ∧
      (∀ j (h : j < (qCapSteps ρ groups cmpT testT cmp0 cmpLast testLast).length),
        SymPlGH.Evaluation.Summation.ClassUnionHypotheses (qCapStepLBits m R nA nC bq)
          (qStepSameL codeLetter L par Tab bq tabP qBitL) (qStepKeepL codeLetter L par Tab bq tabP qBitL)
          (D ^ 17 * (Fintype.card Λ ^ 3 * sd ^ 8)) (Ribbon.commonOp L family hfin)
          (qCapSteps ρ groups cmpT testT cmp0 cmpLast testLast)[j] (support j) (cls j) (pass j)) ∧
      RecordFrameFor (support 0) ((startFullProg ρ roleCode (d := D)).run (groups.map (encodeGroup roleCode))) ∧
      support (qCapSteps ρ groups cmpT testT cmp0 cmpLast testLast).length = fun z => record z ≠ 0 := by
  classical
  obtain ⟨hn, hk, htest, hcmp0, hKl, hcmpL, htestL, hrec, hrecP⟩ := H
  subst hkt
  set r := D ^ 17 * (Fintype.card Λ ^ 3 * sd ^ 8) with hr
  have hJpos : 0 < Fintype.card Λ := Fintype.card_pos
  have hpos : 0 < r := by
    have := NeZero.pos D
    have := NeZero.pos sd
    positivity
  have hplain : ∀ g ∈ groups, ∀ pos k, g = .plain pos k → isPlain k = true := fun g hg pos k h => by
    have := hkind g hg
    rw [h] at this
    exact this
  have hroot : ∀ g ∈ groups, g.role ≠ .root := fun g hg => GroupKind.role_ne_root g (hkind g hg)
  have hrg : ∀ j (g : Group N W), groups[j]? = some g →
      D ^ (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) groups j)).length *
        (Fintype.card Λ ^ (g.role.input.length + 1) * sd ^ strandLen (sOf ρ) (g.role.input.map ρ.letter)) ≤ r :=
    fun j g hg => stepBound_le ρ (NeZero.pos D) hJpos (NeZero.pos sd) g (hkind g (List.mem_of_getElem? hg)) _
  have hsq : ∀ a : L.K, a * σ a ≠ 0 ↔ a ≠ 0 := by
    intro a
    refine ⟨fun h ha => h (by rw [ha, zero_mul]), fun ha h => ha ?_⟩
    have h1 := congrArg κ h
    rw [map_mul, hκσ, map_zero] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact κ.injective (by rw [h2, map_zero])
    · exact κ.injective (by rw [star_eq_zero.mp h2, map_zero])
  have hg0 : groups[firstGuard groups]? = some groups[firstGuard groups] := List.getElem?_eq_getElem hguard
  set steps := qCapSteps ρ groups cmpT testT cmp0 cmpLast testLast with hsteps
  have hseq := qCapSteps_eq ρ groups cmpT testT cmp0 cmpLast testLast _ hg0
  have hlen : steps.length = groups.length - firstGuard groups + 1 := by
    rw [hsteps, hseq]
    simp only [List.length_cons, List.length_append, List.length_drop, List.length_mapIdx, List.length_nil]
    omega
  set nrm := qNormChain ρ σ F groups record with hnrm
  have hnrmS : ∀ i, i < groups.length - firstGuard groups → nrm (i + 1) =
      fun z => qNormL ρ (stdConfig ρ.words) (sOf ρ) σ F groups (firstGuard groups + 1 + i) z := fun i hi => by
    funext z
    simp only [hnrm, qNormChain, hi, ↓reduceIte]
  refine qWitnessFacts_of_pres codeLetter L par Tab bq tabP qBitL family hfin κ _ steps record r hpos nrm ?_ ?_ ?_ ?_
  · -- the supports of the norms are preserved
    intro j hj
    rcases j with _ | i
    · intro _ _ _ _ _ _
      exact one_ne_zero
    · by_cases hi : i < groups.length - firstGuard groups
      · rw [hnrmS i hi]
        exact (Ribbon.commonOp_spec L family hfin).2 _ _ (hn _ (by omega) (by omega))
      · have e1 : nrm (i + 1) = record := by simp only [hnrm, qNormChain, hi, ↓reduceIte]
        rw [e1]
        exact preserves_of_member L family hfin record hrecP
  · -- the positive steps
    intro k hk'
    rcases k with _ | i
    · -- the first step, from the unit
      have hget : steps[0] = ((qGroupStepQ ρ groups cmpT testT (firstGuard groups) groups[firstGuard groups]).1,
          (cmp0, testT (firstGuard groups))) := by
        simp only [hsteps, hseq, List.getElem_cons_zero]
      rw [hget, hnrmS 0 (by omega)]
      refine qPositiveStep_unit codeLetter L par Tab bq tabP qBitL family κ _ _ r ?_ ?_ (fun a b => hcmp0 a b) ?_
      · have hX : 0 < Fintype.card Λ ^ (groups[firstGuard groups].role.input.length + 1) *
            sd ^ strandLen (sOf ρ) (groups[firstGuard groups].role.input.map ρ.letter) := by
          have := NeZero.pos sd
          positivity
        exact le_trans (Nat.le_mul_of_pos_right _ hX) (hrg (firstGuard groups) _ hg0)
      · intro a b hkey
        have h := qNormL_firstGuard_key ρ σ F hF groups hrun hplain _ hg0
          (zero_mem_firstKey groups hkind hguard) a b ((keyOf_eq_iff _ a b).mp hkey)
        simp only [Nat.add_zero]
        rw [h]
      · intro a
        simpa using htest (firstGuard groups) le_rfl hguard a
    · by_cases hi : i < groups.length - (firstGuard groups + 1)
      · -- a group step
        set j := firstGuard groups + 1 + i with hj
        have hjl : j < groups.length := by omega
        have hgj : groups[j]? = some groups[j] := List.getElem?_eq_getElem hjl
        have hget : steps[i + 1] = qGroupStepQ ρ groups cmpT testT j groups[j] := by
          simp only [hsteps, hseq, List.getElem_cons_succ]
          rw [List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_drop, List.getElem_mapIdx]
          congr 1
        rw [hget, hnrmS i (by omega), hnrmS (i + 1) (by omega),
          show firstGuard groups + 1 + (i + 1) = j + 1 by omega]
        refine qPositiveStep_group ρ (stdConfig ρ.words) (sOf ρ) σ codeLetter par Tab bq tabP qBitL family κ F hκσ hF
          groups hrun j groups[j] hgj _ rfl r ?_ (fun w e₀ hb => hk j (by omega) hjl _ hgj w e₀ hb)
          (fun a _ => htest j (by omega) hjl a)
        have := hrg j _ hgj
        simp only [qGroupStepQ]
        simpa [PathIdx, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, List.length_map] using this
      · -- the last average
        have hi' : i = groups.length - (firstGuard groups + 1) := by
          rw [hlen] at hk'
          omega
        have hget : steps[i + 1] = ([], (cmpLast, testLast)) := by
          simp only [hsteps, hseq, List.getElem_cons_succ]
          rw [List.getElem_append_right (by simp; omega)]
          simp
        have hlast : nrm (i + 1) = fun z => ∑ x, qLastVal ρ F groups z x * σ (qLastVal ρ F groups z x) := by
          rw [hnrmS i (by omega)]
          funext z
          rw [show firstGuard groups + 1 + i = groups.length by omega, qNormL_last ρ σ F groups hrun z]
          exact Finset.sum_congr rfl fun x _ => mul_comm _ _
        have hnext : nrm (i + 1 + 1) = record := by
          simp only [hnrm, qNormChain, show ¬ i + 1 < groups.length - firstGuard groups by omega, ↓reduceIte]
        rw [hget, hlast, hnext]
        obtain ⟨Kf, hKf, hKfv⟩ := hKl
        let idx : Fin (totalReads ρ groups + totalReads ρ groups) → Fin (totalReads ρ groups + totalReads ρ groups) :=
          Fin.append (fun i => Fin.natAdd _ i) (fun i => Fin.castAdd _ i)
        have hswap : ∀ a b : Fin (totalReads ρ groups) → Fin D, Fin.append a b ∘ idx = Fin.append b a := by
          intro a b
          funext t
          refine Fin.addCases (fun t => ?_) (fun t => ?_) t <;>
            simp only [Function.comp_apply, idx, Fin.append_left, Fin.append_right]
        have hKba : ∀ a b : Fin (totalReads ρ groups) → Fin D,
            (∑ y, σ (qLastVal ρ F groups b y) * qLastVal ρ F groups a y) =
              σ (∑ x, σ (qLastVal ρ F groups a x) * qLastVal ρ F groups b x) := by
          intro a b
          rw [map_sum]
          exact Finset.sum_congr rfl fun y _ => by rw [map_mul, hσ, mul_comm]
        refine qPositiveStep_congr_next codeLetter L par Tab bq tabP qBitL family κ _ _ _ record r ?_
          (qPositiveStep_last codeLetter L par Tab bq tabP qBitL family κ σ hκσ _ rfl (qLastVal ρ F groups)
            (fun u => Kf u * Kf (u ∘ idx)) (family.scaled.mul hKf (family.scaled.reindex hKf idx)) ?_ r ?_ ?_ ?_)
        · intro z
          rw [hrec z]
          exact hsq _
        · intro a b
          simp only [hswap, hKfv]
          rw [trace_redOpK_vec]
        · exact le_trans (Nat.le_self_pow (by norm_num) _) (le_trans
            (Nat.le_mul_of_pos_right _ (by have := NeZero.pos sd; positivity))
            (Nat.le_mul_of_pos_left _ (by have := NeZero.pos D; positivity)))
        · intro a b _ _
          show _ ↔ Kf (Fin.append a b) * Kf (Fin.append a b ∘ idx) ≠ 0
          rw [hswap, hKfv, hKfv, hKba a b, hcmpL a b]
          exact (hsq _).symm
        · intro a _
          rw [htestL a, hrec a]
          exact (hsq _).symm
  · -- the start frame
    have e0 : (fun z => nrm 0 z ≠ 0) = fun _ => True :=
      funext fun _ => propext ⟨fun _ => trivial, fun _ => one_ne_zero⟩
    rw [e0]
    exact startFullProg_for ρ roleCode groups
  · -- the last support
    intro z
    rw [hlen]
    show qNormChain ρ σ F groups record (groups.length - firstGuard groups + 1) z ≠ 0 ↔ _
    simp only [qNormChain, lt_irrefl, ↓reduceIte]

end Compiled

/-! ## The data of the cap rule at every input -/

section Producer

open SymPlGH.Geometry

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} {N : ℕ} {W : Type}
  (ρ : CompiledRoles Tb N W) (hN : 0 < N) {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  (collect : List (LineLetter N) → Option (List W))
  (hcollect : ∀ occ bs, collect occ = some bs → (bs.flatMap ρ.words).Perm occ)
  (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
  (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
    PlaneTreeCorrectOn (farOne G.val.val.val.edges) ((List.range G.val.val.val.vertices).map fun i => (false, i))
      G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G))
  (groupsP : Program NonemptyConnectedPublicGraphInput (List (GroupCode M)) nonemptyConnectedPublicGraphBits
    (listBitEncoding (groupCodeBits M)))
  (hgroups : ∀ G, groupsP.run G = (compiledGroupsOf hN ρ.words collect (code G)).map (encodeGroup roleCode))
  {sd : ℕ} [NeZero sd] {Λ : Type} [Fintype Λ] [DecidableEq Λ] (σ : L.K →+* L.K)
  {m R D nA nC nJ : ℕ} [NeZero R] [NeZero D] (codeLetter : Fin m → Fin 4 → Fin m)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  {Bq : Type} (bq : BitEncoding Bq)
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qBitL : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × Bq) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) bq)
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))
  (family : ClosedRecordFamily (L.toMatrixValuePresentation D))
  (hfin : (projectiveRay (L.toMatrixValuePresentation D).K '' family.functions (D * D)).Finite)
  (κ : L.K →+* ℂ)
  (F : ∀ G : NonemptyConnectedPublicGraphInput, (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) →
    RefAtomL (withReaders Tb.signature) (1 + 2 * N) → List Λ → List Λ → List (Fin sd) → List (Fin sd) → L.K)
  (cmpT testT : NonemptyConnectedPublicGraphInput → ℕ → QTemplateL m R nA nC Bq)
  (cmp0 cmpLast testLast : NonemptyConnectedPublicGraphInput → QTemplateL m R nA nC Bq)
  (record : ∀ G : NonemptyConnectedPublicGraphInput,
    (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) → L.K)
  (stepsP : Program NonemptyConnectedPublicGraphInput (List (QCapStepL m R nA nC Bq)) nonemptyConnectedPublicGraphBits
    (listBitEncoding (qCapStepLBits m R nA nC bq)))
  -- the costed print of the steps
  (hstepsP : ∀ G, stepsP.run G = qCapSteps ρ (compiledGroupsOf hN ρ.words collect (code G)) (cmpT G) (testT G)
    (cmp0 G) (cmpLast G) (testLast G))
  (hκσ : ∀ x, κ (σ x) = star (κ x)) (hσ : ∀ x, σ (σ x) = x) (hJ : Nonempty Λ) (hF : ∀ G, ReadsRefs (F G))
  -- a group of every input is guarded
  (hguard : ∀ G, firstGuard (compiledGroupsOf hN ρ.words collect (code G)) <
    (compiledGroupsOf hN ρ.words collect (code G)).length)
  -- the links of the prefix witness at every input
  (hlinks : ∀ G, QCapLinks ρ σ codeLetter par Tab bq tabP qBitL family (F G)
    (compiledGroupsOf hN ρ.words collect (code G)) (cmpT G) (testT G) (cmp0 G) (cmpLast G) (testLast G) (record G))

include hJ in
/-- The step bound is positive. -/
theorem qStepBound_pos : 0 < D ^ 17 * (Fintype.card Λ ^ 3 * sd ^ 8) := by
  have : 0 < Fintype.card Λ := Fintype.card_pos
  have := NeZero.pos D
  have := NeZero.pos sd
  positivity

include hcollect hcode hgroups hstepsP hκσ hσ hJ hF hguard hlinks in
/-- **The facts of the cap rule of a Q record at every input** for the printed steps and the start frame of all
tuples. -/
theorem qCapWitness_facts (G : NonemptyConnectedPublicGraphInput) :
    ∃ (support : ℕ → (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) → Prop)
      (cls : ℕ → (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) →
        Fin (D ^ 17 * (Fintype.card Λ ^ 3 * sd ^ 8)))
      (pass : ℕ → (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) → Prop),
      (∀ j, support (j + 1) = fun a => support j a ∧ pass j a) ∧
      (∀ j (h : j < (stepsP.run G).length),
        SymPlGH.Evaluation.Summation.ClassUnionHypotheses (qCapStepLBits m R nA nC bq)
          (qStepSameL codeLetter L par Tab bq tabP qBitL) (qStepKeepL codeLetter L par Tab bq tabP qBitL)
          (D ^ 17 * (Fintype.card Λ ^ 3 * sd ^ 8)) (Ribbon.commonOp L family hfin) (stepsP.run G)[j]
          (support j) (cls j) (pass j)) ∧
      RecordFrameFor (support 0) (((startFullProg ρ roleCode (d := D)).comp groupsP).run G) ∧
      support (stepsP.run G).length = fun z => record G z ≠ 0 := by
  set groups := compiledGroupsOf hN ρ.words collect (code G) with hgr
  have hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [] :=
    compiledGroupsOf_run_of_correct ρ.words hN collect hcollect (hcode G) legsOne_fst_all
  have hkt : totalReads ρ groups = tagCount (compiledExprOf ρ hN collect (code G)) := by
    rw [← readCount_flatMap_groups, compiledExprOf, tagCount_compiledExpr ρ groups hrun]
  rw [Program.comp_run, hgroups, hstepsP]
  exact qCapFacts ρ σ codeLetter par Tab bq tabP qBitL family hfin κ (F G) hκσ hσ hJ (hF G) roleCode groups hrun
    (groupKind_compiledGroupsOf hN ρ.words collect (code G)) (hguard G) hkt (cmpT G) (testT G) (cmp0 G) (cmpLast G)
    (testLast G) (record G) (hlinks G)

include hcollect hcode hgroups hstepsP hκσ hσ hJ hF hguard hlinks in
/-- **The data of the cap rule of a Q record** (Section 17): the bound of the classes, the common Mal'tsev
operation of the family, the start frame of all tuples and the printed steps (the first step from the unit through
the first guarded group, one step per later group, the last average), the comparison and the test of a Q step, and
the facts of the cap rule at every input. -/
def qCapWitnessData : CapWitnessData D (fun G => tagCount (compiledExprOf ρ hN collect (code G))) record where
  r := D ^ 17 * (Fintype.card Λ ^ 3 * sd ^ 8)
  positive := qStepBound_pos hJ
  fallback := 0
  operation := Ribbon.commonOp L family hfin
  E := QCapStepL m R nA nC Bq
  ebits := qCapStepLBits m R nA nC bq
  same := qStepSameL codeLetter L par Tab bq tabP qBitL
  keep := qStepKeepL codeLetter L par Tab bq tabP qBitL
  start := (startFullProg ρ roleCode (d := D)).comp groupsP
  steps := stepsP
  witness_facts := qCapWitness_facts ρ hN roleCode collect hcollect code hcode groupsP hgroups σ codeLetter par Tab bq
    tabP qBitL family hfin κ F cmpT testT cmp0 cmpLast testLast record stepsP hstepsP hκσ hσ hJ hF hguard hlinks

end Producer

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
