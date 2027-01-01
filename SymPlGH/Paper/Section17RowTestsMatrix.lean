module

public import SymPlGH.Evaluation.Ordinary.Record.RecordAvgEvaluation

/-!
# The row tests on matrix summands (Lemma 17.24)

The support witness of the averaged record evaluation is the cap rule of the prefix witness followed by the class union
of the last step; the tables it tests at the rows (the summed norms, the comparison kernels, the last comparison kernel
and the sum of the entries) lie in the scaled family of fibre readings (`MatrixRowTests`,
`matrixRowTests_faceEntriesAvg`).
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

/-- The alphabet of face entries is not empty. -/
abbrev FaceEntries.dNeZero {q : ℕ} {P : Presentation q} (E : FaceEntries P) : NeZero E.eval.d := ⟨E.eval.hd.ne'⟩

attribute [local instance] FaceEntries.dNeZero

/-- **The row tests of face entries on matrix summands** (Lemma 17.24): the compiled roles and the labelled strand data
of the compiled expressions of the inputs, and the data of the cap rule, such that the support witness of the face
entries is the class union of the last step after the cap rule (`lastWitness`), and the tables of its tests lie in the
scaled family of the face entries: the summed norm of every row, the comparison kernel of every row and split, the last
comparison kernel and the sum of the entries over the labels. -/
structure MatrixRowTests {q : ℕ} {P : Presentation q} (E : FaceEntries P) : Type 1 where
  Tb : TypedRecordTables E.eval.L
  [nT : NeZero Tb.letters]
  N : ℕ
  W : Type
  ρ : CompiledRoles Tb N W
  hN : 0 < N
  M : ℕ
  [nM : NeZero M]
  roleCode : CompiledRole N W ≃ Fin M
  collect : List (LineLetter N) → Option (List W)
  code : NonemptyConnectedPublicGraphInput → PlaneTreeCode
  groupsP : Program NonemptyConnectedPublicGraphInput (List (GroupCode M)) nonemptyConnectedPublicGraphBits
    (listBitEncoding (groupCodeBits M))
  roleOf : Fin Tb.signature.coupons → CompiledRole N W
  Gl : Type
  [cG : CommGroup Gl]
  [dG : DecidableEq Gl]
  tagTr : Fin E.eval.d → Gl
  J₀ : Type
  [fJ : Fintype J₀]
  [dJ : DecidableEq J₀]
  [aJ : MulAction Gl J₀]
  lineR : LineLetter N → Equiv.Perm J₀
  trXL : Bool → J₀ → J₀ → Gl
  nJ : ℕ
  eJ : J₀ ≃ Fin nJ
  n : ℕ
  sd : ℕ
  [nsd : NeZero sd]
  crd : Gl × Fin n ↪ Fin sd
  frL : Slot N Tb.letters Tb.signature.coupons → Fin E.eval.d → Fin E.eval.d → Fin E.eval.d → J₀ →
    Matrix (Fin n) (Fin n) E.eval.L.K
  frRL : Slot N Tb.letters Tb.signature.coupons → Fin E.eval.d → Gl → J₀ → Matrix (Fin n) (Fin n) E.eval.L.K
  frSh : Slot N Tb.letters Tb.signature.coupons → Config E.eval.d → J₀ → ZMod 2
  plainML : Slot N Tb.letters Tb.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) E.eval.L.K
  σc : E.eval.L.K →+* E.eval.L.K
  par : Fin sd → ZMod 2
  hJ : Nonempty J₀
  Wd : CapWitnessData E.eval.d (fun G => tagCount (compiledExprOf ρ hN collect (code G)))
    (fun G => lastNorm ρ hN collect code E.eval.d roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G)
  /-- The face entries evaluate the compiled expressions. -/
  expr_eq : ∀ G, HEq (E.eval.expr G) (compiledExprOf ρ hN collect (code G))
  /-- The support witness of the face entries is the class union of the last step after the cap rule. -/
  witness_eq : HEq E.eval.witness (lastWitness ρ hN roleCode collect code groupsP E.eval.d E.eval.family E.eval.finite
    roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hJ Wd)
  /-- The summed norm of every row is a scaled member of the family. -/
  norm_mem : ∀ (G : NonemptyConnectedPublicGraphInput) (j : ℕ),
    (fun z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin E.eval.d =>
      normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par (stdConfig ρ.words)
        (compiledGroupsOf hN ρ.words collect (code G)) j z) ∈
      E.eval.family.scaled.functions (tagCount (compiledExprOf ρ hN collect (code G)))
  /-- The comparison kernel of every row and split is a scaled member of the family. -/
  kernel_mem : ∀ (G : NonemptyConnectedPublicGraphInput) (j : ℕ) (w : List (CompiledLetter N))
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (_ : buildLayers ρ [.even] (((compiledGroupsOf hN ρ.words collect (code G)).take j).flatMap
      (Group.layers ρ.words)) = some ⟨w, eb⟩)
    (Lw U Rw : List (Fin Tb.letters)) (_ : w.map ρ.letter = Lw ++ (U ++ Rw)),
    (fun u : Fin (tagCount (compiledExprOf ρ hN collect (code G)) +
        tagCount (compiledExprOf ρ hN collect (code G))) → Fin E.eval.d =>
      (redOpK σc (stateCoefAll (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par
        (fun i => u (Fin.castAdd _ i)))
        (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
          (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
          (prefixExpr ρ eb) 0 0) Lw U Rw) *
      redOpK σc (stateCoefAll (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par
        (fun i => u (Fin.natAdd _ i)))
        (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
          (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
          (prefixExpr ρ eb) 0 0) Lw U Rw)).trace) ∈
      E.eval.family.scaled.functions
        (tagCount (compiledExprOf ρ hN collect (code G)) + tagCount (compiledExprOf ρ hN collect (code G)))
  /-- The last comparison kernel is a scaled member of the family. -/
  last_mem : ∀ G : NonemptyConnectedPublicGraphInput,
    (fun u => lastKernel ρ hN collect code E.eval.d roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G u) ∈
      E.eval.family.scaled.functions
        (tagCount (compiledExprOf ρ hN collect (code G)) + tagCount (compiledExprOf ρ hN collect (code G)))
  /-- The sum of the entries over the labels is a scaled member of the family. -/
  sum_mem : ∀ G : NonemptyConnectedPublicGraphInput,
    (fun z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin E.eval.d =>
      ∑ x : J₀, entryAt ρ hN collect code E.eval.d roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x) ∈
      E.eval.family.scaled.functions (tagCount (compiledExprOf ρ hN collect (code G)))

attribute [instance] MatrixRowTests.nT MatrixRowTests.nM MatrixRowTests.cG MatrixRowTests.dG MatrixRowTests.fJ
  MatrixRowTests.dJ MatrixRowTests.aJ MatrixRowTests.nsd


section Bottom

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

include hcollect hcode hval hgroups hscalar hr hcov hinj hpar hfrL hfrRL hplainL hσ hκ hspDual hform Fc hL h10 in
/-- **The row tests of the averaged record evaluation with its entries at the face labels.** -/
def matrixRowTests_faceEntriesAvg {nA : ℕ} {A : Type} {inp out : A → List (Fin nA)} {dim : Fin nA → ℕ}
    (pexpr : NonemptyConnectedPublicGraphInput → PExpr A inp out [] [])
    (blk : ∀ G, (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) →
      ∀ a, Path J₀ (inp a) → Path J₀ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) ℂ)
    (hlab : ∀ G z x, L.complexEmbedding
        (entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x) =
      lvalB (blk G z) (pexpr G) (atLabel x, ()) (atLabel x, ())) :
    MatrixRowTests (faceEntriesAvg ι' ρ hN roleCode collect hcollect code hcode scalar groupsP hgroups scalarP hscalar
      D roleOf hcov hinj tagTr lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL hσ hκ Φ C σ'
      e hO finite x₀ hL Fr hspDual LB hform Fc dimV matV rdV tagV completeV hval hr h10 pexpr blk hlab) where
  Tb := Tb
  N := N
  W := W
  ρ := ρ
  hN := hN
  M := M
  roleCode := roleCode
  collect := collect
  code := code
  groupsP := groupsP
  roleOf := roleOf
  Gl := Gl
  tagTr := tagTr
  J₀ := J₀
  lineR := lineR
  trXL := trXL
  nJ := nJ
  eJ := eJ
  n := n
  sd := sd
  crd := crd
  frL := frL
  frRL := frRL
  frSh := frSh
  plainML := plainML
  σc := σc
  par := par
  hJ := ⟨x₀⟩
  Wd := capWitnessDataReadingsAvg ρ hN roleCode collect hcollect code hcode groupsP hgroups D roleOf hcov hinj tagTr
    lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL hσ hκ Φ C σ' e hO finite x₀ hL Fr
    hspDual LB hform Fc
  expr_eq _ := HEq.rfl
  witness_eq := HEq.rfl
  norm_mem G j := normSumL_mem_readings_loop (ρ := ρ) (hN := hN) (collect := collect) (hcollect := hcollect)
      (code := code) (hcode := hcode) (D := D) (roleOf := roleOf) (hcov := hcov) (hinj := hinj) (tagTr := tagTr)
      (lineR := lineR) (trXL := trXL) (eJ := eJ) (crd := crd) (frL := frL) (frRL := frRL) (frSh := frSh)
      (plainML := plainML) (σc := σc) (par := par) (parI := parI) (hpar := hpar) (hfrL := hfrL) (hfrRL := hfrRL)
      (hplainL := hplainL) (hσ := hσ) (Φ := Φ) (C := C) (σ' := σ') (e := e) (hO := hO) (x₀ := x₀) (hL := hL)
      (Fr := Fr) (Fc := Fc) G j
  kernel_mem G j w eb hb Lw U Rw hLUR := traceKernel_mem_readings_loop (ρ := ρ) (hN := hN) (collect := collect)
      (hcollect := hcollect) (code := code) (hcode := hcode) (D := D) (roleOf := roleOf) (hinj := hinj)
      (tagTr := tagTr) (lineR := lineR) (trXL := trXL) (crd := crd) (frL := frL) (frRL := frRL) (frSh := frSh)
      (plainML := plainML) (σc := σc) (par := par) (hσ := hσ) (hκ := hκ) (Φ := Φ) (C := C) (σ' := σ') (e := e)
      (hO := hO) (x₀ := x₀) (hL := hL) (Fr := Fr) (hspDual := hspDual) (LB := LB) (hform := hform) (Fc := Fc)
      G j w eb hb Lw U Rw hLUR
  last_mem G := lastKernel_mem_loop (ρ := ρ) (hN := hN) (collect := collect) (hcollect := hcollect)
      (code := code) (hcode := hcode) (D := D) (roleOf := roleOf) (hcov := hcov) (hinj := hinj) (tagTr := tagTr)
      (lineR := lineR) (trXL := trXL) (eJ := eJ) (crd := crd) (frL := frL) (frRL := frRL) (frSh := frSh)
      (plainML := plainML) (σc := σc) (par := par) (Φ := Φ) (C := C) (σ' := σ') (e := e)
      (Wf := fun _ => grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) (hO := hO) (x₀ := x₀) (hL := hL) (Fc := Fc) G
  sum_mem G := sumEntry_mem_loop (ρ := ρ) (hN := hN) (collect := collect) (hcollect := hcollect)
      (code := code) (hcode := hcode) (D := D) (roleOf := roleOf) (hcov := hcov) (hinj := hinj) (tagTr := tagTr)
      (lineR := lineR) (trXL := trXL) (eJ := eJ) (crd := crd) (frL := frL) (frRL := frRL) (frSh := frSh)
      (plainML := plainML) (σc := σc) (par := par) (Φ := Φ) (C := C) (σ' := σ') (e := e)
      (Wf := fun _ => grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) (Rl := fun G => (Fc G).toAtomRelL) (hO := hO)
      (x₀ := x₀) (hL := hL) G

end Bottom

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
