module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelCapMembers
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelLoopReadings

/-!
# The memberships of the prefix tests through the loop average

See Lemmas 17.26 and 17.24.

The summed norm of a prefix through the first guarded group is the sum over the exterior labels of the test of the
decorated prefix (`normSumL_eq_sum_test`), and the trace kernel of the reduced operators of a prefix is the sum over
the exterior labels of the four-copy comparison (`sum_compareL_eq_trace`). Each is a single closed expression over the
atoms with labelled frames and their reflected copies, so with the loop average at the label `x₀`
(`sum_mem_scaled_of_loop`) each is a scaled fibre reading at `x₀` (`normSumL_mem_readings_loop`,
`traceKernel_mem_readings_loop`). No family of label blocks of the atoms, no reader projectors and no label
independence of closed values enter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.GHStatement
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs SymPlGH.Geometry
open Matrix
open scoped Matrix BigOperators

section Members

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} [NeZero Tb.letters]
  {N : ℕ} [NeZero N] {W : Type}
  (ρ : CompiledRoles Tb N W) (hN : 0 < N)
  (collect : List (LineLetter N) → Option (List W))
  (hcollect : ∀ occ bs, collect occ = some bs → (bs.flatMap ρ.words).Perm occ)
  (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
  (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
    PlaneTreeCorrectOn (farOne G.val.val.val.edges) ((List.range G.val.val.val.vertices).map fun i => (false, i))
      G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G))
  (D : ℕ) [NeZero D]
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
  (hσ : ∀ x, σc (σc x) = x) (hκ : ∀ x, L.complexEmbedding (σc x) = star (L.complexEmbedding x))
  -- the fibres, the graded frames, the pure cups and the frames of the atoms
  {ι : Type} {F : Alphabet (Option ι)} {line neutral evenSort : Option ι → Prop}
  {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  (σ' : Fin Tb.letters → ι) (e : Fin D ≃ Fin Dp) {O : CodeOps F} (hO : OpsLiteral C O) (x₀ : J₀)
  (hL : LoopAverage C x₀)
  (Fr : GradedFramesOn Φ (someL σ') Gl n (sOf ρ))
  (hspDual : ∀ x (m l : J₀) (h : Gl) (ι' : Fin (sOf ρ (ρ.letter x)) → Fin n), Fr.sp (ρ.letter x) m l h ι' →
    Fr.sp (ρ.letter (CompiledLetter.dualL x)) l m h⁻¹ (ι' ∘ cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) x))
  (LB : LetterBends ρ F σ')
  (hform : PureCupFormL ρ Φ σ' LB (P := L.toMatrixValuePresentation D) L.complexEmbedding (sOf ρ) (sOf_dualL ρ) crd Fr)
  (Fc : ∀ G, AtomFramesL Φ C σ' (L.toMatrixValuePresentation D) L.complexEmbedding e (sOf ρ) σc
    {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))}
    (tagCount (compiledExprOf ρ hN collect (code G)))
    (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
    (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B))

include hcollect hcode hinj hcov hσ hpar hfrL hfrRL hplainL Fc hL in
/-- **The summed norm of a prefix through the first guarded group is a scaled fibre reading at one exterior label**
(for Lemma 17.26): it is the sum over the exterior labels of one closed expression, the test of the
decorated prefix, over the atoms with labelled frames and their reflected copies. -/
theorem normSumL_mem_readings_loop (G : NonemptyConnectedPublicGraphInput) (j : ℕ) :
    (fun z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D =>
      normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par (stdConfig ρ.words)
        (compiledGroupsOf hN ρ.words collect (code G)) j z) ∈
      (readingFamily C (L.toMatrixValuePresentation D) L.complexEmbedding e x₀ O hO).scaled.functions
        (tagCount (compiledExprOf ρ hN collect (code G))) := by
  set groups := compiledGroupsOf hN ρ.words collect (code G) with hgroups
  have hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [] :=
    compiledGroupsOf_run_of_correct ρ.words hN collect hcollect (hcode G) legsOne_fst_all
  obtain ⟨w, eb, hb⟩ := build_take_of_run ρ groups hrun j
  set E := decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0 with hE
  have hS : ∀ a ∈ PExpr.atoms E, a ∈ compiledAtomsS ρ (stdConfig ρ.words) groups :=
    atoms_prefixExpr_sub ρ (stdConfig ρ.words) groups hrun j eb hb
  rw [show (fun z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D =>
      normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par (stdConfig ρ.words) groups j z) =
    fun z => ∑ x : J₀, lvalB (matRL σc (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par z))
      (.comp (PExpr.embedR E) (PExpr.reflectR E)) (atLabel x, ()) (atLabel x, ()) from
    funext fun z => normSumL_eq_sum_test ρ D roleOf hcov hinj tagTr lineR trXL eJ crd frL frRL frSh plainML σc par parI
      hpar hfrL hfrRL hplainL hσ groups j eb hb z]
  refine sum_mem_scaled_of_loop hO ((Fc G).reflect hO) (.comp (PExpr.embedR E) (PExpr.reflectR E))
    (fun y hy => ?_) x₀ hL
  simp only [PExpr.atoms, List.mem_append, atoms_embedR, List.mem_map] at hy
  rcases hy with ⟨a, ha, rfl⟩ | hy
  · exact hS a ha
  · obtain ⟨a, ha, rfl⟩ := atoms_reflectR E y hy
    exact hS a ha

include hcollect hcode hinj hσ hκ hspDual hform Fc hL in
/-- **The trace kernel of the reduced operators of a prefix is a scaled fibre reading at one
exterior label** (Lemma 17.26): it is the sum over the exterior labels of the four-copy comparison,
one closed expression over two copies of
the atoms with labelled frames, the pure cups and their reflected copies. -/
theorem traceKernel_mem_readings_loop (G : NonemptyConnectedPublicGraphInput) (j : ℕ) (w : List (CompiledLetter N))
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] (((compiledGroupsOf hN ρ.words collect (code G)).take j).flatMap
      (Group.layers ρ.words)) = some ⟨w, eb⟩)
    (Lw U R : List (Fin Tb.letters)) (hLUR : w.map ρ.letter = Lw ++ (U ++ R)) :
    (fun u : Fin (tagCount (compiledExprOf ρ hN collect (code G)) +
        tagCount (compiledExprOf ρ hN collect (code G))) → Fin D =>
      (redOpK σc (stateCoefAll (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par
        (fun i => u (Fin.castAdd _ i)))
        (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
          (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
          (prefixExpr ρ eb) 0 0) Lw U R) *
      redOpK σc (stateCoefAll (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par
        (fun i => u (Fin.natAdd _ i)))
        (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
          (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
          (prefixExpr ρ eb) 0 0) Lw U R)).trace) ∈
      (readingFamily C (L.toMatrixValuePresentation D) L.complexEmbedding e x₀ O hO).scaled.functions
        (tagCount (compiledExprOf ρ hN collect (code G)) + tagCount (compiledExprOf ρ hN collect (code G))) := by
  set groups := compiledGroupsOf hN ρ.words collect (code G) with hgroups
  set kt := tagCount (compiledExprOf ρ hN collect (code G)) with hkt
  have hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [] :=
    compiledGroupsOf_run_of_correct ρ.words hN collect hcollect (hcode G) legsOne_fst_all
  obtain ⟨l, um, r, rfl, rfl, rfl, rfl⟩ : ∃ l um r : List (CompiledLetter N), Lw = l.map ρ.letter ∧
      U = um.map ρ.letter ∧ R = r.map ρ.letter ∧ w = l ++ um ++ r := by
    obtain ⟨l, m, hw, hl, hm⟩ := List.map_eq_append_iff.1 hLUR
    obtain ⟨um, r, hm', hu, hr⟩ := List.map_eq_append_iff.1 hm
    exact ⟨l, um, r, hl.symm, hu.symm, hr.symm, by rw [hw, hm', List.append_assoc]⟩
  set E := decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0 with hE
  have hS : ∀ a ∈ PExpr.atoms E, a ∈ compiledAtomsS ρ (stdConfig ρ.words) groups :=
    atoms_prefixExpr_sub ρ (stdConfig ρ.words) groups hrun j eb hb
  set Q : PExpr (BentAtom Tb N) inpB (outB ρ) [] ((l ++ um ++ r).map ρ.letter) := PExpr.embedL E with hQ
  have hQS : ∀ a ∈ PExpr.atoms Q, a ∈ (show Set (BentAtom Tb N) from
      sumSet {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) groups} Set.univ) := by
    intro a ha
    rw [hQ, atoms_embedL, List.mem_map] at ha
    obtain ⟨a', ha', rfl⟩ := ha
    exact hS a' ha'
  set FB := (Fc G).sum (pureCupFramesOnL ρ Φ C σ' LB (P := L.toMatrixValuePresentation D) L.complexEmbedding e
    (sOf ρ) (sOf_dualL ρ) crd Fr σc hκ hform kt) with hFB
  have hk : ∀ t : Fin kt → Fin D,
      PExpr.lkval (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
        (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
          (prefixExpr ρ eb) 0 0) =
      PExpr.lkval (sOf ρ) (refCupKerL ρ (sOf ρ) (sOf_dualL ρ) Fr.sp crd
        (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)) Q := fun t => by
    rw [lkval_prefix_forget ρ D roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par groups j eb hb t, hQ,
      lkval_embedL]
    congr 1
  have hfun : (fun t : Fin (kt + kt) → Fin D =>
      (redOpK σc (stateCoefAll (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par
        (fun i => t (Fin.castAdd _ i)))
        (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
          (prefixExpr ρ eb) 0 0) (l.map ρ.letter) (um.map ρ.letter) (r.map ρ.letter)) *
      redOpK σc (stateCoefAll (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par
        (fun i => t (Fin.natAdd _ i)))
        (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
          (prefixExpr ρ eb) 0 0) (l.map ρ.letter) (um.map ρ.letter) (r.map ρ.letter))).trace) =
      fun t => ∑ x : J₀, lvalB (matRL σc (fun c : CmpAtom Tb N =>
        sumMatL (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (halfTuple c.1 t))
          (fun y p q => pureCupMatL ρ (sOf ρ) (sOf_dualL ρ) Fr.sp crd (K := L.K) y (p 0) (q 1)) c.2))
        (cmpE ρ l um r Q) (atLabel x, ()) (atLabel x, ()) := by
    funext t
    rw [stateCoefAll_congr (sOf ρ) _ Q (hk _), stateCoefAll_congr (sOf ρ) _ Q (hk _)]
    exact (sum_compareL_eq_trace ρ (sOf ρ) (sOf_dualL ρ) Fr.sp crd σc
      (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par) hσ l um r Q t
      (fun pl pu pr cl cu cr y hne => compare_supp_of_frames ρ (sOf ρ) (sOf_dualL ρ) Fr.sp crd hspDual
        (grFrame_letterProjOn Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B Fr.sp Fr.pos Fr.span) FB.toAtomRelL l um r Q hQS
        (halfTuple true t) pl pu pr cl cu cr y hne)).symm
  rw [hfun]
  refine sum_mem_scaled_of_loop hO (FB.copies.reflect hO) (cmpE ρ l um r Q) (fun y hy => ?_) x₀ hL
  obtain ⟨c, hy | hy, h2⟩ := atoms_cmpE ρ l um r Q y hy <;> subst hy <;>
  · show c.2 ∈ (show Set (BentAtom Tb N) from
      sumSet {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) groups} Set.univ)
    rcases h2 with h2 | ⟨z, h2⟩
    · exact hQS _ h2
    · rw [h2]
      exact Set.mem_univ z

end Members

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
