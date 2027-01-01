module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelCapWitness

/-!
# The prefix witness up to the last summed norm

Lemmas 17.26 and 12.8 (cap rule).

After all the groups the summed norm of the prefix is the sum over the exterior labels of the squared entries at the
labels (`normSumL_last_avg`): the norm test at the label `x` of the closed template is
`σ(d_z(x)) d_z(x)`, with no common value of the entries at different labels. So the cap rule of the prefix witness, with
the same steps, comparisons and tests, frames the support of this last summed norm (`capWitnessL_facts_avg`), and its
data are the data of the cap rule for the function `N(z) = Σ_x σ(d_z(x)) d_z(x)` (`capWitnessDataLAvg`). No identity
between the record and the template at one label is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.GHStatement
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Overlap Strand LabelProp

/-! ## The last summed norm -/

section Last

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
  (par : Fin sd → ZMod 2) (hcov : ∀ c, ρ.coupon (roleOf c) = c) (cfg : ConfigRule N W)
  (hσ : ∀ x, σc (σc x) = x) (parI : Fin n → ZMod 2) (hpar : ∀ g i, par (crd (g, i)) = parI i)
  (hfrL : ∀ sl v v₁ v₂ l, HomogMat parI (frL sl v v₁ v₂ l) (frSh sl (v, v₁, v₂) l))
    (hfrRL : ∀ sl (τ : Config d) h l, HomogMat parI (frRL sl τ.1 h l) (frSh sl τ l))
  (hplainL : ∀ (sl : Slot N T.letters T.signature.coupons) (τ : Config d) l, sl.Plain → HomogMat par (plainML sl l)
      (frSh sl τ l))

include hcov hσ hpar hfrL hfrRL hplainL in
/-- **The summed norm after all the groups is the sum over the exterior labels of the squared entries**:
at the label `x` the norm test of the closed template is `σ(d_z(x)) d_z(x)`, `d_z(x)` the value of the labelled
template with the labelled table at `x`. -/
theorem normSumL_last_avg (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) {kt : ℕ}
    (z : Fin kt → Fin d) :
    normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par cfg groups groups.length z =
      ∑ x : J₀, σc (refTemplateValueL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
          (tabLabc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc) par (List.ofFn z, List.ofFn z)
          (compiledTemplateSL ρ cfg (sOf ρ) (couponLLc ρ roleOf (d := d) (nJ := nJ))
            (readerLLc ρ roleOf (d := d) (nJ := nJ)) groups)) *
        refTemplateValueL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
          (tabLabc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc) par (List.ofFn z, List.ofFn z)
          (compiledTemplateSL ρ cfg (sOf ρ) (couponLLc ρ roleOf (d := d) (nJ := nJ))
            (readerLLc ρ roleOf (d := d) (nJ := nJ)) groups) := by
  have hT := template_compiledRefExprL ρ cfg (sOf ρ) (couponLLc ρ roleOf (d := d) (nJ := nJ))
    (readerLLc ρ roleOf (d := d) (nJ := nJ)) groups hrun
  have hterm : ∀ x, (strandValueProgram Lp par (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)).run
      ((normTL adjLetterLc conjLetterLc (adjTabLc ρ roleOf) (conjTabLc ρ roleOf)
        (prefixTL ρ roleOf cfg groups groups.length (d := d) (nJ := nJ))).map
        (instantiateRefL (tabLabc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc)
          (List.ofFn z, List.ofFn z))) =
      σc (refTemplateValueL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
          (tabLabc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc) par (List.ofFn z, List.ofFn z)
          (compiledTemplateSL ρ cfg (sOf ρ) (couponLLc ρ roleOf (d := d) (nJ := nJ))
            (readerLLc ρ roleOf (d := d) (nJ := nJ)) groups)) *
        refTemplateValueL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
          (tabLabc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc) par (List.ofFn z, List.ofFn z)
          (compiledTemplateSL ρ cfg (sOf ρ) (couponLLc ρ roleOf (d := d) (nJ := nJ))
            (readerLLc ρ roleOf (d := d) (nJ := nJ)) groups) := by
    intro x
    have hrx := prefixTemplate_range ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hcov x
      (List.ofFn z, List.ofFn z) (compiledRefExprL ρ cfg groups)
    rw [prefixTL, List.take_length, ← hT]
    rw [tabLabc_eq_tabLab] at hrx ⊢
    rw [strandValue_normTL (L := Lp) (par := par) (Tab := TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
      (tagS := tagSteps tagTr) (codeS := codeTrOf lineR)
      (cellF := cellLc ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc) adjLetterLc conjLetterLc
      (adjTabLc ρ roleOf) (conjTabLc ρ roleOf) σc
      (fun a => TabLc_adjLetterLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc hσ a)
      (fun a => TabLc_conjLetterLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc hσ a)
      (fun x κ k τ => tabLabc_adjTabLc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc hσ κ k τ)
      (fun x κ k τ => tabLabc_conjTabLc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc hσ κ k τ)
      (homogEveryL_prefix ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL
        (compiledRefExprL ρ cfg groups)) x (List.ofFn z, List.ofFn z) hrx.1]
    set S := (RefExprL.template (sOf ρ) (progsLc ρ roleOf (d := d) (nJ := nJ)) (compiledRefExprL ρ cfg groups)).map
      (refMoveL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
        (tabLab (tagSteps tagTr) (codeTrOf lineR) x (cellLc ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc))
        (List.ofFn z, List.ofFn z)) with hS
    have h0 : widthOut S 0 = 0 := hrx.2
    rw [Strand.value_test par σc S hrx.1,
      sum_ofFnL_cast h0 (fun l => σc (Strand.stateOf par S l) * Strand.stateOf par S l), Fintype.sum_unique,
      List.ofFn_zero, Strand.stateOf_eq_kern, ← Strand.value_eq_kern]
    rfl
  simp only [normSumL, hterm]

end Last

/-! ## The data of the cap rule up to the last summed norm -/

section Producer

open SymPlGH.Geometry

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} [NeZero Tb.letters]
  {N : ℕ} {W : Type}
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
  (D : ℕ) [NeZero D] (family : ClosedRecordFamily (L.toMatrixValuePresentation D))
  (hfin : (projectiveRay (L.toMatrixValuePresentation D).K '' family.functions (D * D)).Finite)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) (hcov : ∀ c, ρ.coupon (roleOf c) = c)
  (hinj : ∀ k, roleOf (ρ.coupon k) = k)
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gl J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  (trXL : Bool → J₀ → J₀ → Gl)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ)
  {n sd : ℕ} [NeZero sd] (crd : Gl × Fin n ↪ Fin sd)
  (frL : Slot N Tb.letters Tb.signature.coupons → Fin D → Fin D → Fin D → J₀ →
      Matrix (Fin n) (Fin n) L.K)
  (frRL : Slot N Tb.letters Tb.signature.coupons → Fin D → Gl → J₀ → Matrix (Fin n) (Fin n) L.K)
  (frSh : Slot N Tb.letters Tb.signature.coupons → Config D → J₀ → ZMod 2)
  (plainML : Slot N Tb.letters Tb.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) L.K) (σc : L.K →+* L.K)
  (par : Fin sd → ZMod 2) (parI : Fin n → ZMod 2) (hpar : ∀ g i, par (crd (g, i)) = parI i)
  (hfrL : ∀ sl v v₁ v₂ l, HomogMat parI (frL sl v v₁ v₂ l) (frSh sl (v, v₁, v₂) l))
    (hfrRL : ∀ sl (τ : Config D) h l, HomogMat parI (frRL sl τ.1 h l) (frSh sl τ l))
  (hplainL : ∀ (sl : Slot N Tb.letters Tb.signature.coupons) (τ : Config D) l, sl.Plain → HomogMat par (plainML sl l)
      (frSh sl τ l))
  (κ : L.K →+* ℂ) (hκ : ∀ x, κ (σc x) = star (κ x)) (hσ : ∀ x, σc (σc x) = x) (hJ : Nonempty J₀)
  -- the summed norms of the prefixes through the first guarded group and the trace kernels belong to the scaled family
  (hn : ∀ G j, firstGuard (compiledGroupsOf hN ρ.words collect (code G)) < j →
    (fun z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D =>
    normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par (stdConfig ρ.words)
      (compiledGroupsOf hN ρ.words collect (code G)) j z) ∈
        family.scaled.functions (tagCount (compiledExprOf ρ hN collect (code G))))
  (hk : ∀ G (j : ℕ) (w : List (CompiledLetter N))
    (e : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter)),
    firstGuard (compiledGroupsOf hN ρ.words collect (code G)) < j →
    buildLayers ρ [.even] (((compiledGroupsOf hN ρ.words collect (code G)).take j).flatMap
      (Group.layers ρ.words)) = some ⟨w, e⟩ →
    ∀ Lw U R : List (Fin Tb.letters), w.map ρ.letter = Lw ++ (U ++ R) →
    (fun u : Fin (tagCount (compiledExprOf ρ hN collect (code G)) +
        tagCount (compiledExprOf ρ hN collect (code G))) → Fin D =>
      (redOpK σc (stateCoefAll (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par
        (fun i => u (Fin.castAdd _ i)))
        (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
          (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
          (prefixExpr ρ e) 0 0) Lw U R) *
      redOpK σc (stateCoefAll (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par
        (fun i => u (Fin.natAdd _ i)))
        (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
          (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
          (prefixExpr ρ e) 0 0) Lw U R)).trace) ∈
      family.scaled.functions (tagCount (compiledExprOf ρ hN collect (code G)) +
        tagCount (compiledExprOf ρ hN collect (code G))))
  -- a group of every input is guarded
  (hguard : ∀ G, firstGuard (compiledGroupsOf hN ρ.words collect (code G)) <
    (compiledGroupsOf hN ρ.words collect (code G)).length)

/-- **The last summed norm of an input**: the summed norm of the prefix of all its groups. -/
abbrev lastNorm (G : NonemptyConnectedPublicGraphInput)
    (z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) : L.K :=
  normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par (stdConfig ρ.words)
    (compiledGroupsOf hN ρ.words collect (code G)) (compiledGroupsOf hN ρ.words collect (code G)).length z

include hcollect hcode hgroups hcov hinj hpar hfrL hfrRL hplainL hκ hσ hJ hn hk hguard in
/-- **The facts of the cap rule at every input up to the last summed norm**: the fold ends with a
frame of `{z : N(z) ≠ 0}`. -/
theorem capWitnessL_facts_avg (G : NonemptyConnectedPublicGraphInput) :
    ∃ (support : ℕ → (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) → Prop)
      (cls : ℕ → (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) →
        Fin (D ^ 17 * (Fintype.card J₀ ^ 3 * sd ^ 8)))
      (pass : ℕ → (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) → Prop),
      (∀ j, support (j + 1) = fun a => support j a ∧ pass j a) ∧
      (∀ j (h : j < (((capStepsProg ρ roleOf roleCode (d := D) (nJ := nJ)).comp groupsP).run G).length),
        SymPlGH.Evaluation.Summation.ClassUnionHypotheses
          (capStepLBits (lettersOfL 2 (closedSlots N Tb) D nJ) (closedSlots N Tb * posBound ρ roleOf (d := D))
            (withReaders Tb.signature).coupons (1 + 2 * N))
          (stepSameL (tabLabcProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc) L par
            (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc))
          (stepKeepL (tabLabcProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc) L par
            (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc))
          (D ^ 17 * (Fintype.card J₀ ^ 3 * sd ^ 8)) (familyOp (L.toMatrixValuePresentation D) family hfin)
          (((capStepsProg ρ roleOf roleCode (d := D) (nJ := nJ)).comp groupsP).run G)[j]
          (support j) (cls j) (pass j)) ∧
      RecordFrameFor (support 0) (((startFullProg ρ roleCode (d := D)).comp groupsP).run G) ∧
      support (((capStepsProg ρ roleOf roleCode (d := D) (nJ := nJ)).comp groupsP).run G).length =
        fun z => lastNorm ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z ≠ 0 := by
  classical
  have : Nonempty J₀ := hJ
  set groups := compiledGroupsOf hN ρ.words collect (code G) with hgr
  have hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [] :=
    compiledGroupsOf_run_of_correct ρ.words hN collect hcollect (hcode G) legsOne_fst_all
  have hkind : ∀ g ∈ groups, GroupKind g := groupKind_compiledGroupsOf hN ρ.words collect (code G)
  have hroot : ∀ g ∈ groups, g.role ≠ .root := fun g hg => GroupKind.role_ne_root g (hkind g hg)
  have hplain : ∀ g ∈ groups, ∀ pos k, g = .plain pos k → isPlain k = true := fun g hg pos k h => by
    have := hkind g hg
    rw [h] at this
    exact this
  have hg := hguard G
  rw [← hgr] at hg
  have hsteps : ((capStepsProg ρ roleOf roleCode (d := D) (nJ := nJ)).comp groupsP).run G =
      capStepsL ρ roleOf (stdConfig ρ.words) groups := by
    rw [Program.comp_run, hgroups]
    exact capStepsProg_run ρ roleOf roleCode groups hrun hkind (fun j hj =>
      prefix_width_le ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hcov (stdConfig
          ρ.words) groups hrun
        j hj hJ.some)
  have hkt : totalReads ρ groups = tagCount (compiledExprOf ρ hN collect (code G)) := by
    rw [← readCount_flatMap_groups, compiledExprOf, tagCount_compiledExpr ρ groups hrun]
  have hpos := stepRBound_pos (sd := sd) D hJ
  have hrg : ∀ j (g : Group N W), groups[j]? = some g →
      D ^ (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) groups j)).length *
        (Fintype.card J₀ ^ (g.role.input.length + 1) * sd ^ strandLen (sOf ρ) (g.role.input.map ρ.letter)) ≤
      D ^ 17 * (Fintype.card J₀ ^ 3 * sd ^ 8) := fun j g hg =>
    stepBound_le ρ (NeZero.pos D) Fintype.card_pos (NeZero.pos sd) g (hkind g (List.mem_of_getElem? hg)) _
  have hcls := fun j (h : j < (capStepsL ρ roleOf (stdConfig ρ.words) groups (d := D) (nJ := nJ)).length) =>
    classUnion_capStepsL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hinj hcov hσ parI hpar hfrL
      hfrRL hplainL κ hκ family hfin (familyOp (L.toMatrixValuePresentation D) family hfin)
      (familyOp_spec (L.toMatrixValuePresentation D) family hfin) hJ groups hrun hroot hplain hg
      (zero_mem_firstKey groups hkind hg) _ hpos hrg (hn G) (hk G) j h
  refine ⟨capSupportL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par (stdConfig ρ.words) groups,
    fun j => if h : j < (capStepsL ρ roleOf (stdConfig ρ.words) groups (d := D) (nJ := nJ)).length then
      Classical.choose (hcls j h) else fun _ => ⟨0, hpos⟩,
    fun j => capSupportL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par (stdConfig ρ.words) groups
      (j + 1), fun j => capSupportL_succ ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hinj hcov
        (stdConfig ρ.words) hσ parI hpar hfrL hfrRL hplainL κ hκ groups hrun j, ?_, ?_, ?_⟩
  · rw [hsteps]
    intro j h
    beta_reduce
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact Classical.choose_spec (hcls j h)
  · have h := startFullProg_for ρ roleCode (d := D) groups
    rw [hkt] at h
    rw [Program.comp_run, hgroups]
    exact h
  · rw [hsteps]
    have hlen : (capStepsL ρ roleOf (stdConfig ρ.words) groups (d := D) (nJ := nJ)).length =
        (groups.length - firstGuard groups - 1) + 1 := by
      rw [capStepsL_eq ρ roleOf (stdConfig ρ.words) groups hg]
      simp only [List.length_cons, List.length_drop, List.length_mapIdx]
      omega
    rw [hlen]
    funext z
    show (normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par (stdConfig ρ.words) groups
      (firstGuard groups + (groups.length - firstGuard groups - 1 + 1)) z ≠ 0) = _
    rw [show firstGuard groups + (groups.length - firstGuard groups - 1 + 1) = groups.length by omega]

include hcollect hcode hgroups hcov hinj hpar hfrL hfrRL hplainL hκ hσ hJ hn hk hguard in
/-- **The data of the cap rule for the last summed norm** (`CapWitnessData` for
the function `N`): the bound, the operation, the steps and the start frame of the prefix witness, with
the last support the support of the last summed norm. -/
def capWitnessDataLAvg : CapWitnessData D (fun G => tagCount (compiledExprOf ρ hN collect (code G)))
    (fun G => lastNorm ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G) where
  r := D ^ 17 * (Fintype.card J₀ ^ 3 * sd ^ 8)
  positive := stepRBound_pos D hJ
  fallback := 0
  operation := familyOp (L.toMatrixValuePresentation D) family hfin
  E := CapStepL (lettersOfL 2 (closedSlots N Tb) D nJ) (closedSlots N Tb * posBound ρ roleOf (d := D))
    (withReaders Tb.signature).coupons (1 + 2 * N)
  ebits := capStepLBits (lettersOfL 2 (closedSlots N Tb) D nJ) (closedSlots N Tb * posBound ρ roleOf (d := D))
    (withReaders Tb.signature).coupons (1 + 2 * N)
  same := stepSameL (tabLabcProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc) L par
    (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
  keep := stepKeepL (tabLabcProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc) L par
    (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
  start := (startFullProg ρ roleCode (d := D)).comp groupsP
  steps := (capStepsProg ρ roleOf roleCode (d := D) (nJ := nJ)).comp groupsP
  witness_facts := capWitnessL_facts_avg ρ hN roleCode collect hcollect code hcode groupsP hgroups D family hfin roleOf
    hcov hinj tagTr lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL κ hκ hσ hJ hn hk hguard

end Producer

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
