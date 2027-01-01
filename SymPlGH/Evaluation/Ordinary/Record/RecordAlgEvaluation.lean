module

public import SymPlGH.Evaluation.Ordinary.Record.RecordAlgTables
public import SymPlGH.Evaluation.Ordinary.Record.RecordAvgEvaluation

/-!
# The typed record evaluation on algebraic tables

Let a tuple `w` of algebraic entries on the coupons and tags of a shape `T` be covered by a section `f` of the complex
embedding of the record field. The tables over the record field with these entries (`fieldTables`) carry the roles of
the shape (`CompiledRoles.toWithData`). Their record is the average of the entries of the labelled template, and their
value the value identity, as soon as the complex record and the complex value of `w` satisfy these identities
(`tupleRecord_fieldTables_eq_avg`, `value_eq_fieldTables`): the complex embedding is injective. With the labelled
strand data, the fibre with its code and the loop average, the frames and the pure cups, this gives the typed record
evaluation (`nonempty_evaluation_fieldTables`, from `evaluationAvg`).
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

include hf hw10 in
/-- **The record of the tables over the record field is the average of the entries**. -/
theorem tupleRecord_fieldTables_eq_avg (G : NonemptyConnectedPublicGraphInput)
    (z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) :
    (fieldTables T dim D w f hf hw).tupleRecord (d := D)
        (compiledExprOf ρ hN collect (code G) : Expr T.signature [] []) z =
      (Fintype.card J₀ : L.K)⁻¹ *
        ∑ x : J₀, entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x := by
  apply L.complexEmbedding.injective
  rw [tupleRecord_fieldTables, hw10 G z, map_mul, map_inv₀, map_natCast, map_sum]

include hf hw4 in
/-- **The value identity of the tables over the record field** (for Lemma 17.27). -/
theorem value_eq_fieldTables (G : NonemptyConnectedPublicGraphInput) :
    ι' (value P G.val.val) =
      scalar G *
        (fieldTables T dim D w f hf hw).value (compiledExprOf ρ hN collect (code G) : Expr T.signature [] []) := by
  apply L.complexEmbedding.injective
  rw [map_mul, value_fieldTables, hw4 G]

include ι' hcollect hcode hgroups hscalar hf hw hcov hinj hpar hfrL hfrRL hplainL hσ hκ hO finite hL hspDual hform Fc
  hw10 hw4 in
/-- **The typed record evaluation on algebraic tables** (Lemma 17.26): `evaluationAvg` with the roles and
the strand data of the shape and the tables of values over the record field of the algebraic entries. -/
theorem nonempty_evaluation_fieldTables : Nonempty (TypedRecordEvaluation P) :=
  nonempty_evaluation_avg ι' ρ hN roleCode collect hcollect code hcode scalar groupsP hgroups scalarP hscalar D roleOf
    hcov hinj tagTr lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL hσ hκ Φ C σ' e hO finite
    x₀ hL Fr hspDual LB hform Fc dim (fun k => (vecMat w k).map f) (fun _ => D) (fun a i => (vecTag w a i).map f)
    (fieldTables_complete T dim D w f hf hw) (value_eq_fieldTables ι' ρ hN collect code scalar D dim w f hf hw hw4)
    (fun _ => le_rfl)
    (tupleRecord_fieldTables_eq_avg ρ hN collect code D dim w f hf hw roleOf tagTr lineR trXL eJ crd frL frRL frSh
      plainML σc par hw10)

include ι' hcollect hcode hgroups hscalar hf hw hcov hinj hpar hfrL hfrRL hplainL hσ hκ hO finite hL hspDual hform Fc
  hw10 hw4 in
/-- **The face entries on algebraic tables**: `faceEntriesAvg` with the roles and the strand data of the
shape and the tables of values over the record field of the algebraic entries, for expressions and blocks whose
labelled evaluation at every face label is the entry there (`hlab`). -/
theorem nonempty_faceEntries_fieldTables {nA : ℕ} {A : Type} {inp out : A → List (Fin nA)} {dimL : Fin nA → ℕ}
    (pexpr : NonemptyConnectedPublicGraphInput → PExpr A inp out [] [])
    (blk : ∀ G, (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) →
      ∀ a, Path J₀ (inp a) → Path J₀ (out a) → Matrix (WordIdx dimL (out a)) (WordIdx dimL (inp a)) ℂ)
    (hlab : ∀ G z x, L.complexEmbedding
        (entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x) =
      lvalB (blk G z) (pexpr G) (atLabel x, ()) (atLabel x, ())) : Nonempty (FaceEntries P) :=
  nonempty_faceEntries_avg ι' ρ hN roleCode collect hcollect code hcode scalar groupsP hgroups scalarP hscalar D roleOf
    hcov hinj tagTr lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL hσ hκ Φ C σ' e hO finite
    x₀ hL Fr hspDual LB hform Fc dim (fun k => (vecMat w k).map f) (fun _ => D) (fun a i => (vecTag w a i).map f)
    (fieldTables_complete T dim D w f hf hw) (value_eq_fieldTables ι' ρ hN collect code scalar D dim w f hf hw hw4)
    (fun _ => le_rfl)
    (tupleRecord_fieldTables_eq_avg ρ hN collect code D dim w f hf hw roleOf tagTr lineR trXL eJ crd frL frRL frSh
      plainML σc par hw10) pexpr blk hlab

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
