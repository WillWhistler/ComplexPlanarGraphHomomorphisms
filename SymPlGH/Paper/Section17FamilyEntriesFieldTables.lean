module

public import SymPlGH.Paper.Section17FamilySchemeFieldTablesPin

/-!
# Lemmas 17.24 and 17.27 on algebraic tables

The face entries of the typed record evaluation on the tables over the record field of algebraic entries have the
scheme of the section and carry the data of the proof of Lemma 17.27 (`exists_familyEntries_fieldTables`).

Each statement reads the face entries at the diagram of Lemma 17.22 (`DiagramPin`, with `DiagramPinRef` or
`DiagramPinQ`), and the same face entries carry the data of the proof of Lemma 17.27.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.Evaluation.Odd.Record SymPlGH.Geometry
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open SymPlGH.Evaluation.Ordinary.TypedRecord.Strand

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q} {L : ExactFieldPresentation} (ι' : P.field.K →ₐ[ℚ] L.K)
  {T : TypedRecordTables L} [NeZero T.letters] {N : ℕ} [NeZero N] {W : Type}
  (ρ : CompiledRoles T N W) (hN : 0 < N) {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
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
  -- the algebraic entries, covered by a section of the complex embedding
  (dim : Fin T.letters → ℕ) (w : TableCoord T.signature dim D → ℂ) (f : ℂ → L.K)
  (hf : ∀ s, L.complexEmbedding (f (w s)) = w s) (hw : ∀ a, ∑ i, vecTag w a i = 1)
  -- the labelled strand data over the record field
  (roleOf : Fin T.signature.coupons → CompiledRole N W) (hcov : ∀ c, ρ.coupon (roleOf c) = c)
  (hinj : ∀ k, roleOf (ρ.coupon k) = k)
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gl J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  (trXL : Bool → J₀ → J₀ → Gl)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ)
  {n sd : ℕ} [NeZero sd] (crd : Gl × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin D → Fin D → Fin D → J₀ →
      Matrix (Fin n) (Fin n) L.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin D → Gl → J₀ → Matrix (Fin n) (Fin n) L.K)
  (frSh : Slot N T.letters T.signature.coupons → Config D → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) L.K) (σc : L.K →+* L.K)
  (par : Fin sd → ZMod 2) (parI : Fin n → ZMod 2) (hpar : ∀ g i, par (crd (g, i)) = parI i)
  (hfrL : ∀ sl v v₁ v₂ l, HomogMat parI (frL sl v v₁ v₂ l) (frSh sl (v, v₁, v₂) l))
    (hfrRL : ∀ sl (τ : Config D) h l, HomogMat parI (frRL sl τ.1 h l) (frSh sl τ l))
  (hplainL : ∀ (sl : Slot N T.letters T.signature.coupons) (τ : Config D) l, sl.Plain → HomogMat par (plainML sl l)
      (frSh sl τ l))
  (hσ : ∀ x, σc (σc x) = x) (hκ : ∀ x, L.complexEmbedding (σc x) = star (L.complexEmbedding x))
  -- the fibre, its code, the loop average, the graded frames, the pure cups and the frames of the atoms
  {ι : Type} {F : Alphabet (Option ι)} {line neutral evenSort : Option ι → Prop}
  {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  (σ' : Fin T.letters → ι) (e : Fin D ≃ Fin Dp) {O : CodeOps F} (hO : OpsLiteral C O)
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
  -- the complex identities of the algebraic entries: the record is the average of the entries, and the value identity
  (hw10 : ∀ G (z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D),
    tupleTagged (compiledExprOf ρ hN collect (code G))
        (fun ℓ => taggedValue (fun _ => D) dim (vecMat w) (vecTag w) (compiledExprOf ρ hN collect (code G)) ℓ () ()) z =
      (Fintype.card J₀ : ℂ)⁻¹ *
        ∑ x : J₀, L.complexEmbedding
          (entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x))
  (hw4 : ∀ G, L.complexEmbedding (scalar G) * Expr.value dim (vecMat w) (compiledExprOf ρ hN collect (code G)) () () =
    L.complexEmbedding (ι' (value P G.val.val)))

include ι' hcollect hcode hgroups hscalar hf hw hcov hinj hpar hfrL hfrRL hplainL hσ hκ hO finite hL hspDual hform Fc
  hw10 hw4 in
/-- **Lemmas 17.24 and 17.27 on algebraic tables**: face entries whose family is the family of fibre readings at
`x₀`, with the loop average at `x₀`, read at the expressions, factor and field of the averaged evaluation, and carrying
the data of the proof of Lemma 17.27 (`entriesInternalsAvg`). -/
theorem exists_familyEntries_fieldTables
    (blk : ∀ G, (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) →
      ∀ a : RefAtom (withReaders T.signature), Path J₀ ((withReaders T.signature).input a.1) →
        Path J₀ ((withReaders T.signature).output a.1) →
        Matrix (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output a.1))
          (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input a.1)) ℂ)
    (hlab : ∀ G z x, L.complexEmbedding
        (entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x) =
      lvalB (blk G z) (pexprAvg ρ hN collect code G) (atLabel x, ()) (atLabel x, ()))
    (hLall : SymPlGH.Paper.Section17.LoopAverageAll C) :
    ∃ E : FaceEntries P, FamilyScheme E ∧ (E.eval.L = L ∧ HEq E.eval.ι ι' ∧ HEq E.eval.scalar scalar ∧
      ∀ G, HEq (E.eval.expr G) (compiledExprOf ρ hN collect (code G))) ∧
      (∀ G, HEq (E.pexpr G) (pexprAvg ρ hN collect code G)) ∧ Nonempty (EntriesInternals E) :=
  ⟨faceEntriesAvg ι' ρ hN roleCode collect hcollect code hcode scalar groupsP hgroups scalarP hscalar D roleOf
    hcov hinj tagTr lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL hσ hκ Φ C σ' e hO finite
    x₀ hL Fr hspDual LB hform Fc dim (fun k => (vecMat w k).map f) (fun _ => D) (fun a i => (vecTag w a i).map f)
    (fieldTables_complete T dim D w f hf hw) (value_eq_fieldTables ι' ρ hN collect code scalar D dim w f hf hw hw4)
    (fun _ => le_rfl)
    (tupleRecord_fieldTables_eq_avg ρ hN collect code D dim w f hf hw roleOf tagTr lineR trXL eJ crd frL frRL frSh
      plainML σc par hw10) (pexprAvg ρ hN collect code) blk hlab,
    ⟨_, _, _, inferInstance, inferInstance, _, _, _, _, Φ, _, C, _, hO, e, x₀, finite, rfl, hL, hLall,
    Or.inl ⟨matrixRowTests_faceEntriesAvg ι' ρ hN roleCode collect hcollect code hcode scalar groupsP hgroups scalarP hscalar D roleOf
    hcov hinj tagTr lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL hσ hκ Φ C σ' e hO finite
    x₀ hL Fr hspDual LB hform Fc dim (fun k => (vecMat w k).map f) (fun _ => D) (fun a i => (vecTag w a i).map f)
    (fieldTables_complete T dim D w f hf hw) (value_eq_fieldTables ι' ρ hN collect code scalar D dim w f hf hw hw4)
    (fun _ => le_rfl)
    (tupleRecord_fieldTables_eq_avg ρ hN collect code D dim w f hf hw roleOf tagTr lineR trXL eJ crd frL frRL frSh
      plainML σc par hw10) (pexprAvg ρ hN collect code) blk hlab⟩⟩, ⟨rfl, HEq.rfl, HEq.rfl, fun _ => HEq.rfl⟩, fun _ => HEq.rfl,
    ⟨entriesInternalsAvg ι' ρ hN roleCode collect hcollect code hcode scalar groupsP hgroups scalarP hscalar D roleOf
    hcov hinj tagTr lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL hσ hκ Φ C σ' e hO finite
    x₀ hL Fr hspDual LB hform Fc dim (fun k => (vecMat w k).map f) (fun _ => D) (fun a i => (vecTag w a i).map f)
    (fieldTables_complete T dim D w f hf hw) (value_eq_fieldTables ι' ρ hN collect code scalar D dim w f hf hw hw4)
    (fun _ => le_rfl)
    (tupleRecord_fieldTables_eq_avg ρ hN collect code D dim w f hf hw roleOf tagTr lineR trXL eJ crd frL frRL frSh
      plainML σc par hw10) blk hlab⟩⟩

end SymPlGH.Paper.Section17
