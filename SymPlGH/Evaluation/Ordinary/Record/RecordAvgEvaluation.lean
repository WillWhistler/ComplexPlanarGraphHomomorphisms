module

public import SymPlGH.Evaluation.Ordinary.Record.RecordAvgFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelCapMembersAvg
public import SymPlGH.Evaluation.Ordinary.Record.RecordTablesAvg
public import SymPlGH.Evaluation.Ordinary.Record.FaceEntries

/-!
# The typed record evaluation of the averaged record

Let compiled roles live on tables `Tb` over the record field; they carry the labelled strand data. The values are
read on other tables on the signature of `Tb` (`Tb.withData`), whose record at every input is the average over the
exterior labels of the entries of the labelled template (`h10`). With the fibre with its code and the
loop average at `x₀`, the graded frames with the pure cups and the frames of the atoms, the parts of
the typed record evaluation are (`evaluationAvg`):

* (i) the tables of values, the compiled expression of every input, its scalar and the value identity `hval`;
* (ii) the fibre readings at `x₀` as the numerical family, with finitely many rays; a function equal to the average
  of the entries is a scaled reading (`mem_readings_of_avg`: the sum of the entries is one, `sumEntry_mem_loop`);
* (iii) the final witness: the cap rule of the prefix witness up to the last summed norm
  (`capWitnessDataReadingsAvg`, the memberships `normSumL_mem_readings_loop` and `traceKernel_mem_readings_loop`),
  followed by the last class union (`lastWitness`); it is a support witness of every function equal to the average of
  the entries (`lastWitness_isSupportWitness_avg`), the memberships of the last step being the last summed norm, the
  last comparison kernel (`lastKernel_mem_loop`) and the sum of the entries;
* (iv) the averaged entry, which computes the average of the entries (`avgEntry_run_avg`);
* (v) the factor program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.Evaluation.Odd.Record SymPlGH.Geometry
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary LabelProp CodeLegs
open Strand

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q} {L : ExactFieldPresentation} (ι' : P.field.K →ₐ[ℚ] L.K)
  {Tb : TypedRecordTables L} [NeZero Tb.letters] {N : ℕ} [NeZero N] {W : Type} (ρ : CompiledRoles Tb N W)
  (hN : 0 < N) {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  (collect : List (LineLetter N) → Option (List W))
  (hcollect : ∀ occ bs, collect occ = some bs → (bs.flatMap ρ.words).Perm occ)
  (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
  (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
    PlaneTreeCorrectOn (farOne G.val.val.val.edges) ((List.range G.val.val.val.vertices).map fun i => (false, i))
      G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G))
  (scalar : NonemptyConnectedPublicGraphInput → L.K)
  (groupsP : Program NonemptyConnectedPublicGraphInput (List (GroupCode M)) nonemptyConnectedPublicGraphBits
    (listBitEncoding (groupCodeBits M)))
  (hgroups : ∀ G, groupsP.run G = (compiledGroupsOf hN ρ.words collect (code G)).map (encodeGroup roleCode))
  (scalarP : Program NonemptyConnectedPublicGraphInput L.K nonemptyConnectedPublicGraphBits
    L.toValueCodecPresentation.bitEncoding)
  (hscalar : ∀ G, scalarP.run G = scalar G)
  (D : ℕ) [NeZero D]
  -- the labelled strand data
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
  -- the fibre, its code, the loop average, the graded frames, the pure cups and the frames of the atoms
  {ι : Type} {F : Alphabet (Option ι)} {line neutral evenSort : Option ι → Prop}
  {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  (σ' : Fin Tb.letters → ι) (e : Fin D ≃ Fin Dp) {O : CodeOps F} (hO : OpsLiteral C O)
  (finite : ∀ X Y : Word (Option ι), (projectiveRay ℂ '' Set.range (F.read' : Diagram F.Gen X Y → _)).Finite)
  (x₀ : J₀) (hL : LoopAverage C x₀)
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
  -- the tables of values on the signature of `Tb`, the value identity, and the record the average of the entries over
  -- the exterior labels
  (dimV : Fin Tb.letters → ℕ)
  (matV : ∀ k, Matrix (WordIdx dimV (Tb.signature.output k)) (WordIdx dimV (Tb.signature.input k)) L.K)
  (rdV : Fin Tb.letters → ℕ) (tagV : ∀ a, Fin (rdV a) → Matrix (Fin (dimV a)) (Fin (dimV a)) L.K)
  (completeV : ∀ a, ∑ i, tagV a i = 1)
  (hval : ∀ G, ι' (value P G.val.val) = scalar G *
    (Tb.withData dimV matV rdV tagV completeV).value (compiledExprOf ρ hN collect (code G) : Expr Tb.signature [] []))
  (hr : ∀ a, rdV a ≤ D)
  (h10 : ∀ G (z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D),
    (Tb.withData dimV matV rdV tagV completeV).tupleRecord (d := D)
        (compiledExprOf ρ hN collect (code G) : Expr Tb.signature [] []) z =
      (Fintype.card J₀ : L.K)⁻¹ *
        ∑ x : J₀, entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x)

include hcollect hcode hgroups hcov hinj hpar hfrL hfrRL hplainL hσ hκ hspDual hform Fc hL in
/-- **The data of the cap rule up to the last summed norm for the fibre readings at `x₀`** (for Lemma 17.26):
`capWitnessDataLAvg` with the loop memberships `normSumL_mem_readings_loop` and
`traceKernel_mem_readings_loop`. -/
def capWitnessDataReadingsAvg :
    CapWitnessData D (fun G => tagCount (compiledExprOf ρ hN collect (code G)))
      (fun G => lastNorm ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G) :=
  capWitnessDataLAvg (ρ := ρ) (hN := hN) (roleCode := roleCode) (collect := collect) (hcollect := hcollect)
    (code := code) (hcode := hcode) (groupsP := groupsP) (hgroups := hgroups) (D := D)
    (family := readingFamily C (L.toMatrixValuePresentation D) L.complexEmbedding e x₀ O hO)
    (hfin := readingFamily_rays_finite hO finite (D * D))
    (roleOf := roleOf) (hcov := hcov) (hinj := hinj) (tagTr := tagTr) (lineR := lineR) (trXL := trXL) (eJ := eJ)
    (crd := crd) (frL := frL) (frRL := frRL) (frSh := frSh) (plainML := plainML) (σc := σc) (par := par)
    (parI := parI) (hpar := hpar) (hfrL := hfrL) (hfrRL := hfrRL) (hplainL := hplainL) (κ := L.complexEmbedding)
    (hκ := hκ) (hσ := hσ) (hJ := ⟨x₀⟩)
    (hn := fun G j _ => normSumL_mem_readings_loop (ρ := ρ) (hN := hN) (collect := collect) (hcollect := hcollect)
      (code := code) (hcode := hcode) (D := D) (roleOf := roleOf) (hcov := hcov) (hinj := hinj) (tagTr := tagTr)
      (lineR := lineR) (trXL := trXL) (eJ := eJ) (crd := crd) (frL := frL) (frRL := frRL) (frSh := frSh)
      (plainML := plainML) (σc := σc) (par := par) (parI := parI) (hpar := hpar) (hfrL := hfrL) (hfrRL := hfrRL)
      (hplainL := hplainL) (hσ := hσ) (Φ := Φ) (C := C) (σ' := σ') (e := e) (hO := hO) (x₀ := x₀) (hL := hL)
      (Fr := Fr) (Fc := Fc) G j)
    (hk := fun G j w eb _ hb Lw U R hLUR => traceKernel_mem_readings_loop (ρ := ρ) (hN := hN) (collect := collect)
      (hcollect := hcollect) (code := code) (hcode := hcode) (D := D) (roleOf := roleOf) (hinj := hinj)
      (tagTr := tagTr) (lineR := lineR) (trXL := trXL) (crd := crd) (frL := frL) (frRL := frRL) (frSh := frSh)
      (plainML := plainML) (σc := σc) (par := par) (hσ := hσ) (hκ := hκ) (Φ := Φ) (C := C) (σ' := σ') (e := e)
      (hO := hO) (x₀ := x₀) (hL := hL) (Fr := Fr) (hspDual := hspDual) (LB := LB) (hform := hform) (Fc := Fc)
      G j w eb hb Lw U R hLUR)
    (hguard := fun G => firstGuard_lt_of_run ρ _ (compiledGroupsOf_run_of_correct ρ.words hN collect hcollect (hcode G)
      legsOne_fst_all) (groupKind_compiledGroupsOf hN ρ.words collect (code G)))

include hcollect hcode hcov hinj hL Fc in
/-- **A function equal to the average of the entries is a scaled fibre reading at `x₀`** (Lemma 17.24): a nonzero
multiple of the sum of the entries over the exterior labels. -/
theorem mem_readings_of_avg (G : NonemptyConnectedPublicGraphInput)
    (rec : (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) → L.K)
    (hrec : ∀ z, rec z = (Fintype.card J₀ : L.K)⁻¹ *
      ∑ x : J₀, entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x) :
    rec ∈ (readingFamily C (L.toMatrixValuePresentation D) L.complexEmbedding e x₀ O hO).scaled.functions
      (tagCount (compiledExprOf ρ hN collect (code G))) := by
  obtain ⟨c, hc, f, hf, hfe⟩ := sumEntry_mem_loop (ρ := ρ) (hN := hN) (collect := collect) (hcollect := hcollect)
    (code := code) (hcode := hcode) (D := D) (roleOf := roleOf) (hcov := hcov) (hinj := hinj) (tagTr := tagTr)
    (lineR := lineR) (trXL := trXL) (eJ := eJ) (crd := crd) (frL := frL) (frRL := frRL) (frSh := frSh)
    (plainML := plainML) (σc := σc) (par := par) (Φ := Φ) (C := C) (σ' := σ') (e := e)
    (Wf := fun _ => grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) (Rl := fun G => (Fc G).toAtomRelL) (hO := hO)
    (x₀ := x₀) (hL := hL) G
  have : Nonempty J₀ := ⟨x₀⟩
  have hJ : (Fintype.card J₀ : L.K) ≠ 0 := by
    intro h0
    have h1 := congrArg L.complexEmbedding h0
    rw [map_natCast, map_zero, Nat.cast_eq_zero] at h1
    exact Fintype.card_ne_zero h1
  refine ⟨(Fintype.card J₀ : (L.toMatrixValuePresentation D).K)⁻¹ * c, mul_ne_zero (inv_ne_zero hJ) hc, f, hf, ?_⟩
  funext z
  rw [hrec z]
  have := congrFun hfe z
  simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
  rw [this]
  exact (mul_assoc _ _ _).symm

include hcollect hcode hgroups hcov hinj hpar hfrL hfrRL hplainL hσ hκ hspDual hform Fc hL in
/-- **The final witness is a support witness of every function equal to the average of the entries**
(Lemma 17.26): the cap rule up to the last summed norm frames its support, and the last class union, with the
memberships of the last summed norm, the last comparison kernel and the sum of the entries, frames the support of the
average. -/
theorem lastWitness_isSupportWitness_avg_core (G : NonemptyConnectedPublicGraphInput)
    (rec : (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) → L.K)
    (hrec : ∀ z, rec z = (Fintype.card J₀ : L.K)⁻¹ *
      ∑ x : J₀, entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x) :
    IsSupportWitness L rec
      ((lastWitness ρ hN roleCode collect code groupsP D
        (readingFamily C (L.toMatrixValuePresentation D) L.complexEmbedding e x₀ O hO)
        (readingFamily_rays_finite hO finite (D * D)) roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par ⟨x₀⟩
        (capWitnessDataReadingsAvg ρ hN roleCode collect hcollect code hcode groupsP hgroups D roleOf hcov hinj tagTr
          lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL hσ hκ Φ C σ' e hO finite x₀ hL Fr
          hspDual LB hform Fc)).run G) := by
  have : Nonempty J₀ := ⟨x₀⟩
  set Wd := capWitnessDataReadingsAvg ρ hN roleCode collect hcollect code hcode groupsP hgroups D roleOf hcov hinj tagTr
    lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL hσ hκ Φ C σ' e hO finite x₀ hL Fr
    hspDual LB hform Fc with hWd
  obtain ⟨support, cls, pass, next, facts, first, last⟩ := Wd.witness_facts G
  have hold := capFold_for Wd.ebits Wd.same Wd.keep Wd.r Wd.positive Wd.fallback Wd.operation (Wd.steps.run G) support
    cls pass next facts (Wd.start.run G) first
  rw [last] at hold
  obtain ⟨cls', hyp⟩ := lastUnion_hypotheses (ρ := ρ) (hN := hN) (roleCode := roleCode) (collect := collect)
    (hcollect := hcollect) (code := code) (hcode := hcode) (groupsP := groupsP) (hgroups := hgroups) (D := D)
    (family := readingFamily C (L.toMatrixValuePresentation D) L.complexEmbedding e x₀ O hO)
    (hfin := readingFamily_rays_finite hO finite (D * D)) (roleOf := roleOf) (hcov := hcov) (tagTr := tagTr)
    (lineR := lineR) (trXL := trXL) (eJ := eJ) (crd := crd) (frL := frL) (frRL := frRL) (frSh := frSh)
    (plainML := plainML) (σc := σc) (par := par) (parI := parI) (hpar := hpar) (hfrL := hfrL) (hfrRL := hfrRL)
    (hplainL := hplainL) (κ := L.complexEmbedding) (hκ := hκ) (hσ := hσ) (hJ := ⟨x₀⟩) G
    (normSumL_mem_readings_loop (ρ := ρ) (hN := hN) (collect := collect) (hcollect := hcollect)
      (code := code) (hcode := hcode) (D := D) (roleOf := roleOf) (hcov := hcov) (hinj := hinj) (tagTr := tagTr)
      (lineR := lineR) (trXL := trXL) (eJ := eJ) (crd := crd) (frL := frL) (frRL := frRL) (frSh := frSh)
      (plainML := plainML) (σc := σc) (par := par) (parI := parI) (hpar := hpar) (hfrL := hfrL) (hfrRL := hfrRL)
      (hplainL := hplainL) (hσ := hσ) (Φ := Φ) (C := C) (σ' := σ') (e := e) (hO := hO) (x₀ := x₀) (hL := hL)
      (Fr := Fr) (Fc := Fc) G (compiledGroupsOf hN ρ.words collect (code G)).length)
    (lastKernel_mem_loop (ρ := ρ) (hN := hN) (collect := collect) (hcollect := hcollect)
      (code := code) (hcode := hcode) (D := D) (roleOf := roleOf) (hcov := hcov) (hinj := hinj) (tagTr := tagTr)
      (lineR := lineR) (trXL := trXL) (eJ := eJ) (crd := crd) (frL := frL) (frRL := frRL) (frSh := frSh)
      (plainML := plainML) (σc := σc) (par := par) (Φ := Φ) (C := C) (σ' := σ') (e := e)
      (Wf := fun _ => grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) (hO := hO) (x₀ := x₀) (hL := hL) (Fc := Fc) G)
    (sumEntry_mem_loop (ρ := ρ) (hN := hN) (collect := collect) (hcollect := hcollect)
      (code := code) (hcode := hcode) (D := D) (roleOf := roleOf) (hcov := hcov) (hinj := hinj) (tagTr := tagTr)
      (lineR := lineR) (trXL := trXL) (eJ := eJ) (crd := crd) (frL := frL) (frRL := frRL) (frSh := frSh)
      (plainML := plainML) (σc := σc) (par := par) (Φ := Φ) (C := C) (σ' := σ') (e := e)
      (Wf := fun _ => grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) (Rl := fun G => (Fc G).toAtomRelL) (hO := hO)
      (x₀ := x₀) (hL := hL) G)
  have h := classUnionProgram_for nonemptyConnectedPublicGraphBits _ _ (Fintype.card J₀) Fintype.card_pos 0 _ G _ hold
    hyp
  have hcard : (Fintype.card J₀ : L.K) ≠ 0 := by
    intro h0
    have h1 := congrArg L.complexEmbedding h0
    rw [map_natCast, map_zero, Nat.cast_eq_zero] at h1
    exact Fintype.card_ne_zero h1
  have heq : (fun a =>
      lastNorm ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G a ≠ 0 ∧
      ∑ x : J₀, entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G a x ≠ 0) =
      fun z => rec z ≠ 0 := by
    funext z
    rw [hrec z]
    refine propext ⟨fun h => mul_ne_zero (inv_ne_zero hcard) h.2, fun h => ?_⟩
    have h' := right_ne_zero_of_mul h
    exact ⟨lastNorm_ne_zero_of_sum ρ hN collect hcollect code hcode D roleOf hcov tagTr lineR trXL eJ crd frL frRL frSh
      plainML σc par parI hpar hfrL hfrRL hplainL L.complexEmbedding hκ hσ G z h', h'⟩
  rw [heq] at h
  exact ⟨h.markers, h.rowLength, h.frame⟩

include hcollect hcode hgroups hcov hpar hfrL hfrRL hplainL in
/-- **The averaged entry computes the average of the entries over the exterior labels**. -/
theorem avgEntry_run_avg (G : NonemptyConnectedPublicGraphInput)
    (z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) :
    (avgEntry ρ roleCode groupsP D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par).run (G, List.ofFn z) =
      (Fintype.card J₀ : L.K)⁻¹ *
        ∑ x : J₀, entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x := by
  rw [avgEntry, avgEntryProgramL_run, ← Equiv.sum_comp eJ]
  simp only [strandValue_compiledTemplateP ρ hN roleCode collect hcollect code hcode groupsP hgroups D roleOf hcov
    tagTr lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL G]

include hcollect hcode hval hgroups hscalar hr hcov hinj hpar hfrL hfrRL hplainL hσ hκ hspDual hform Fc hL h10 in
/-- **The typed record evaluation of the averaged record** (for Lemma 17.27): the tables
of values with the compiled expressions, the scalars and the value identity; the fibre readings at `x₀` as the family;
the cap rule up to the last summed norm followed by the last class union as the witness; the averaged entry; the
factor program. -/
def evaluationAvg : TypedRecordEvaluation P where
  L := L
  ι := ι'
  tables := Tb.withData dimV matV rdV tagV completeV
  expr G := (compiledExprOf ρ hN collect (code G) : Expr Tb.signature [] [])
  scalar := scalar
  value_eq := hval
  d := D
  hd := Nat.pos_of_ne_zero (NeZero.ne D)
  hr := hr
  family := readingFamily C (L.toMatrixValuePresentation D) L.complexEmbedding e x₀ O hO
  finite := readingFamily_rays_finite hO finite (D * D)
  member G := Or.inr (mem_readings_of_avg ρ hN collect hcollect code hcode D roleOf hcov hinj tagTr lineR trXL eJ
    crd frL frRL frSh plainML σc par Φ C σ' e hO x₀ hL Fr Fc G _ (h10 G))
  witness := lastWitness ρ hN roleCode collect code groupsP D
    (readingFamily C (L.toMatrixValuePresentation D) L.complexEmbedding e x₀ O hO)
    (readingFamily_rays_finite hO finite (D * D)) roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par ⟨x₀⟩
    (capWitnessDataReadingsAvg ρ hN roleCode collect hcollect code hcode groupsP hgroups D roleOf hcov hinj tagTr lineR
      trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL hσ hκ Φ C σ' e hO finite x₀ hL Fr hspDual
      LB hform Fc)
  witness_sound G := lastWitness_isSupportWitness_avg_core ρ hN roleCode collect hcollect code hcode groupsP hgroups D roleOf
    hcov hinj tagTr lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL hσ hκ Φ C σ' e hO finite
    x₀ hL Fr hspDual LB hform Fc G _ (h10 G)
  entry := avgEntry ρ roleCode groupsP D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par
  entry_eq G z := (avgEntry_run_avg ρ hN roleCode collect hcollect code hcode groupsP hgroups D roleOf hcov tagTr lineR
    trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL G z).trans (h10 G z).symm
  factor := scalarP
  factor_eq := hscalar

include ι' ρ hN roleCode collect hcollect code hcode scalar hval groupsP hgroups scalarP hscalar D hr roleOf hcov hinj
  tagTr lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL hσ hκ Φ C σ' e hO finite x₀ hL Fr
  hspDual LB hform Fc h10 in
/-- **The typed record evaluation exists for tables of values whose record is the average of the
entries** (Lemma 17.26). -/
theorem nonempty_evaluation_avg : Nonempty (TypedRecordEvaluation P) :=
  ⟨evaluationAvg ι' ρ hN roleCode collect hcollect code hcode scalar groupsP hgroups scalarP hscalar D roleOf hcov hinj
    tagTr lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL hσ hκ Φ C σ' e hO finite x₀ hL Fr
    hspDual LB hform Fc dimV matV rdV tagV completeV hval hr h10⟩

/-- **The entry at an enumerated face label**: the strand value of the printed template of the input at the tuple,
read twice, at the exterior label. -/
def faceEntryAvg : Program (RecordEntryQuery NonemptyConnectedPublicGraphInput D × Fin nJ) L.K
    (prodBitEncoding (recordEntryQueryBits nonemptyConnectedPublicGraphBits) (finBitEncoding nJ))
    L.toValueCodecPresentation.bitEncoding :=
  (refValueProgramLAt (tabLabcProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc) L par
      (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)).comp
    (((projectSecond (recordEntryQueryBits (d := D) nonemptyConnectedPublicGraphBits) (finBitEncoding nJ)).fanout
        (((projectSecond nonemptyConnectedPublicGraphBits (listBitEncoding (finBitEncoding D))).comp
            (projectFirst (recordEntryQueryBits (d := D) nonemptyConnectedPublicGraphBits) (finBitEncoding nJ))).fanout
          ((projectSecond nonemptyConnectedPublicGraphBits (listBitEncoding (finBitEncoding D))).comp
            (projectFirst (recordEntryQueryBits (d := D) nonemptyConnectedPublicGraphBits) (finBitEncoding
              nJ))))).fanout
      ((compiledTemplateP ρ roleCode groupsP D roleOf (nJ := nJ)).comp
        ((projectFirst nonemptyConnectedPublicGraphBits (listBitEncoding (finBitEncoding D))).comp
          (projectFirst (recordEntryQueryBits (d := D) nonemptyConnectedPublicGraphBits) (finBitEncoding nJ)))))

set_option backward.isDefEq.respectTransparency false in
include hcollect hcode hgroups hcov hpar hfrL hfrRL hplainL in
/-- **The entry at the enumerated face label of `x` is the entry at `x`.** -/
theorem faceEntryAvg_run (G : NonemptyConnectedPublicGraphInput)
    (z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) (x : J₀) :
    (faceEntryAvg ρ roleCode groupsP D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par).run
      ((G, List.ofFn z), eJ x) =
      entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x := by
  simp only [faceEntryAvg, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    refValueProgramLAt_run]
  exact strandValue_compiledTemplateP ρ hN roleCode collect hcollect code hcode groupsP hgroups D roleOf hcov tagTr
    lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL G z x

include hcollect hcode hval hgroups hscalar hr hcov hinj hpar hfrL hfrRL hplainL hσ hκ hspDual hform Fc hL h10 in
/-- **The typed record evaluation of the averaged record with its entries at the face labels**: `evaluationAvg`, the
face labels `J₀`, and the entries at the face labels computed by `faceEntryAvg`, for expressions and blocks whose
labelled evaluation at every face label is the entry there (`hlab`). -/
def faceEntriesAvg {nA : ℕ} {A : Type} {inp out : A → List (Fin nA)} {dim : Fin nA → ℕ}
    (pexpr : NonemptyConnectedPublicGraphInput → PExpr A inp out [] [])
    (blk : ∀ G, (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) →
      ∀ a, Path J₀ (inp a) → Path J₀ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) ℂ)
    (hlab : ∀ G z x, L.complexEmbedding
        (entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x) =
      lvalB (blk G z) (pexpr G) (atLabel x, ()) (atLabel x, ())) : FaceEntries P where
  eval := evaluationAvg ι' ρ hN roleCode collect hcollect code hcode scalar groupsP hgroups scalarP hscalar D roleOf
    hcov hinj tagTr lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL hσ hκ Φ C σ' e hO finite
    x₀ hL Fr hspDual LB hform Fc dimV matV rdV tagV completeV hval hr h10
  Λ := J₀
  nJ := nJ
  eJ := eJ
  n := nA
  A := A
  inp := inp
  out := out
  dim := dim
  K' := ℂ
  κ := RingHom.id ℂ
  pexpr := pexpr
  blk := blk
  faceProgram := faceEntryAvg ρ roleCode groupsP D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par
  faceProgram_eq G z x := by
    rw [RingHom.id_apply]
    exact (congrArg L.complexEmbedding (faceEntryAvg_run ρ hN roleCode collect hcollect code hcode groupsP hgroups D
      roleOf hcov tagTr lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL G z x)).trans
      (hlab G z x)
  record_eq G z := by
    show L.complexEmbedding ((Tb.withData dimV matV rdV tagV completeV).tupleRecord (d := D)
      (compiledExprOf ρ hN collect (code G) : Expr Tb.signature [] []) z) = _
    rw [h10 G z, map_mul, map_inv₀, map_natCast, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun x _ => hlab G z x)

include ι' ρ hN roleCode collect hcollect code hcode scalar hval groupsP hgroups scalarP hscalar D hr roleOf hcov hinj
  tagTr lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL hσ hκ Φ C σ' e hO finite x₀ hL Fr
  hspDual LB hform Fc h10 in
/-- **The face entries exist for tables of values whose record is the average of the entries**. -/
theorem nonempty_faceEntries_avg {nA : ℕ} {A : Type} {inp out : A → List (Fin nA)} {dim : Fin nA → ℕ}
    (pexpr : NonemptyConnectedPublicGraphInput → PExpr A inp out [] [])
    (blk : ∀ G, (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) →
      ∀ a, Path J₀ (inp a) → Path J₀ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) ℂ)
    (hlab : ∀ G z x, L.complexEmbedding
        (entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x) =
      lvalB (blk G z) (pexpr G) (atLabel x, ()) (atLabel x, ())) : Nonempty (FaceEntries P) :=
  ⟨faceEntriesAvg ι' ρ hN roleCode collect hcollect code hcode scalar groupsP hgroups scalarP hscalar D roleOf hcov hinj
    tagTr lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL hσ hκ Φ C σ' e hO finite x₀ hL Fr
    hspDual LB hform Fc dimV matV rdV tagV completeV hval hr h10 pexpr blk hlab⟩

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
