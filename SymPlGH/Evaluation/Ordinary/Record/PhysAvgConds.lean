module

public import SymPlGH.Evaluation.Ordinary.Record.PhysAvgEvaluation
public import SymPlGH.Evaluation.Ordinary.Record.PhysFamComm
public import SymPlGH.Evaluation.Ordinary.Record.PhysGradeLegs
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledCondsRel

/-!
# The averaged record evaluation on the physical tables from the conditions of the atoms

The labelled frames with reflections of the atoms of the compiled expression from the conditions of their roles and
readers, with the given maps with code legs, their positions and their fibre families as fields
(`compiledFramesOfCondsRel`): the relation (E) is `compiledRelOfCondsLP`, and the reflected relation at every atom is
that of the labelled frames of the atom, by cases on its operation and its role.

Over any palette `F` on the letters of the state palette, the typed record evaluation on algebraic fibre tables of the
physical record tables (`nonempty_faceEntries_phys_avg`) with the data configured by the readers, the controlled
projectors and the grade controlled projectors of the letters (`nonempty_faceEntries_phys_avg_cfg`): the frames of the
atoms come from their conditions at the configured data with code legs `physKindG`; the reader projectors of the tags
and the grade projectors are `physPj` of the controlled projectors `RQℓ` and of the grade controlled projectors `RGℓ`,
which keep the labels (`phys_h_pl`), are absorbed by the readers of the fibre family of the atoms (`phys_h_rabs`, from
`hAbs` and `hAbsG`), the grade projectors commuting with its plain roles (`phys_hcomm`, from the laws `hBlk` of the grade
controlled projectors at the collected blocks); and the fibre family of the configured data at the points of the tags
is the family configured by the two families of projectors (`phys_h_leg_g`). The fibre family of the atoms `physFam` is
the family `recFam` of the fibre tables at the coupon maps of correct parity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.Evaluation.Odd.Record SymPlGH.Algorithm.BlockFrame SymPlGH.Geometry
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Parity LabelProp CodeLegs
open Strand
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open scoped Matrix

namespace Ribbon

section Conds

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {σ' : Fin T.letters → ι} {κ : Lp.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)
  {S : Set (RefAtom (withReaders T.signature))} {kt : ℕ} {Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)}
  {legs : RefAtom (withReaders T.signature) → ℕ} {idx : ∀ a, Fin (legs a) → ℕ}
  {Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ}
  {Gm : ∀ a : RefAtom (withReaders T.signature), Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
    (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) (kWord (legs a)))}
  {cL : ∀ ℓ : LineLetter N, J₀ → Fin (strandDim (d := sd) (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ)))}

/-- **Labelled frames with reflections of the atoms of the compiled expression with the given maps with code legs**:
the relation (E) of `compiledRelOfCondsLP`, with the given numbers and positions of the
legs, fibre families and maps with code legs as fields, and at every atom the reflected relation of the labelled
frames of the atom, by cases on its operation and its role. -/
def compiledFramesOfCondsRel (cfg : ConfigRule N W) (groups : List (Group N W)) (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hS : ∀ a ∈ compiledAtomsS ρ cfg groups, a ∈ S)
    (H : RoleCondsL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e) S kt Fr legs idx Ψ)
    (HR : ReaderCondsL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e) S kt Fr legs idx Ψ)
    (HP : PlainCondsL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e) S kt Fr legs idx Ψ
        cL)
    {σ : Lp.K →+* Lp.K} (hσ : ∀ z, κ (σ z) = star (κ z)) (hG : ∀ a, RReal (Gm a))
    (hdec : ∀ a, LegDecomp C (Gm a) (hG a).mem (Ψ a)) :
    AtomFramesL Φ C σ' (Lp.toMatrixValuePresentation d) κ e (sOf ρ) σ {a | a ∈ compiledAtomsS ρ cfg groups} kt
      (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
      (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) where
  toAtomRelL := compiledRelOfCondsLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par cfg groups hinj hS H HR
    HP hσ hG hdec
  relR t a ha q p hqp := by
    obtain ⟨⟨l, op, refs, t'⟩, hr, rfl⟩ := List.mem_map.mp ha
    cases op with
    | read x =>
      exact ((readerFramesAllL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par HR hσ hG hdec x t'
        (compiledOpsS_read_sort ρ cfg groups _ hr x rfl) (hS _ ha)).congrM fun t a ha => by
          obtain rfl := Set.mem_singleton_iff.1 ha
          exact (compiledMLP_eq ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t _
            (notPlainAtom_reader roleOf _ _)).symm).relR t _ rfl q p hqp
    | role k =>
      cases k <;>
      exact (roleFramesLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj H HP hσ hG hdec _ refs
        (hS _ ha)).relR t _ rfl q p hqp

end Conds

section Physical

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **The typed parity record evaluation on algebraic fibre tables of the physical record tables with the configured
data with code legs**: `nonempty_faceEntries_phys_avg` over a palette `F` on
the letters of the state palette, with the frames of the atoms from their conditions (`H`, `HR`, `HP`) at the
configured data with code legs `physKindG` of the readers `rdℓ`, the controlled projectors `RQℓ` and the grade
controlled projectors `RGℓ`, the reader projectors `physPj` of both, absorbed by the reader blocks (`hAbs`, `hAbsG`),
the grade ones commuting with the plain roles (from the laws of the grade controlled projectors at the collected
blocks, `hBlk`), the coupon maps `gR` of correct parity and the families `rdF`
of the readers at the tag values; the complex value identity of the fibre tables (`h4C`); and algebraic entries `w`
covered by the section of `R` with the identities of the fibre tables. -/
theorem nonempty_faceEntries_phys_avg_cfg
    (D : ℕ) [NeZero D]
    {Gl : Type} [CommGroup Gl] [Fintype Gl] [DecidableEq Gl] (tagTr : Fin D → Gl)
    {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gl J₀] (lineR : LineLetter Lf.period → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → Gl)
    {nJ : ℕ} (eJ : J₀ ≃ Fin nJ) (x₀ : J₀)
    {n sd : ℕ} [NeZero sd] (crd : Gl × Fin n ↪ Fin sd)
    (frL : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → Fin D → Fin D → Fin D → J₀ →
        Matrix (Fin n) (Fin n) R.L.K)
    (frRL : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → Fin D → Gl → J₀ →
      Matrix (Fin n) (Fin n) R.L.K)
    (frSh : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → Config D → J₀ →
      ZMod 2)
    (parI : Fin n → ZMod 2) (par : Fin sd → ZMod 2) (hpar : ∀ g i, par (crd (g, i)) = parI i)
    (hfrL : ∀ sl v v₁ v₂ l, HomogMat parI (frL sl v v₁ v₂ l) (frSh sl (v, v₁, v₂) l))
    (hfrRL : ∀ sl (τ : Config D) h l, HomogMat parI (frRL sl τ.1 h l) (frSh sl τ l))
    (plainML : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → J₀ →
      Matrix (Fin sd) (Fin sd) R.L.K)
    (hplainL : ∀ (sl : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons) (τ : Config D) l,
        sl.Plain →
      HomogMat par (plainML sl l) (frSh sl τ l))
    -- the palette, the fibre, its code and the loop average
    (F : Alphabet (PLetter Lf.period)) {line neutral evenSort : PLetter Lf.period → Prop}
    {reader : ∀ W : Word (PLetter Lf.period), Set (Mat F.dim W W)}
    (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp) (O : CodeOps F)
    (hO : OpsLiteral C O)
    (finite : ∀ X Y : Word (PLetter Lf.period),
      (projectiveRay ℂ '' Set.range (F.read' : Diagram F.Gen X Y → _)).Finite)
    (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := F) (0 : Mat F.dim X Y))
    (hL : LoopAverage C x₀) (e : Fin D ≃ Fin Dp)
    -- the graded frames and the pure cups
    (Fr : GradedFramesOn Φ (someL (physLetterT T R)) Gl n (sOf (physRoles T R)))
    (hspDual : ∀ x (m l : J₀) (h : Gl) (ι' : Fin (sOf (physRoles T R) ((physRoles T R).letter x)) → Fin n),
      Fr.sp ((physRoles T R).letter x) m l h ι' →
        Fr.sp ((physRoles T R).letter (CompiledLetter.dualL x)) l m h⁻¹
          (ι' ∘ cupRevIdx (physRoles T R) (sOf (physRoles T R)) (sOf_dualL (physRoles T R)) x))
    (LB : LetterBends (physRoles T R) F (physLetterT T R))
    (hform : PureCupFormL (physRoles T R) Φ (physLetterT T R) LB (P := R.L.toMatrixValuePresentation D)
      R.L.complexEmbedding (sOf (physRoles T R)) (sOf_dualL (physRoles T R)) crd Fr)
    (cL : ∀ ℓ : LineLetter Lf.period, J₀ →
      Fin (strandDim (d := sd) (sOf (physRoles T R)) ((physRoles T R).letter (CompiledLetter.ofLine ℓ))))
    -- the maps of the coupons of correct parity and the families of label blocks of the readers at the tag values
    (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
      Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
        (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
    (hgR : ∀ c h, RReal (F := F) (gR c h))
    (rdF : ∀ x : Fin (physTables T R).letters, Fin D → ∀ b c : J₀,
      Matrix (Φ.Idx (.letter (someL (physLetterT T R) x)) b c) (Φ.Idx (.letter (someL (physLetterT T R) x)) b c) ℂ)
    -- the readers of the letters with their components, and the controlled projectors of the letters
    (rdℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
      (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
    (hrdℓ : ∀ x, RReal (F := F) (rdℓ x))
    (hcomp : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀),
      codeCompOf C ⟨rdℓ x, (hrdℓ x).mem⟩ b c (e v) = rdF x v b c)
    (RQℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
      (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
    (hRQℓ : ∀ x, RReal (F := F) (RQℓ x))
    (hAbs : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT (physRoles T R) x →
      codeCompOf C ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) * rdF x v b c = rdF x v b c ∧
        rdF x v b c * codeCompOf C ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) = rdF x v b c)
    (RGℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
      (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
    (hRGℓ : ∀ x, RReal (F := F) (RGℓ x))
    (hAbsG : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT (physRoles T R) x →
      codeCompOf C ⟨RGℓ x, (hRGℓ x).mem⟩ b c (e v) * rdF x v b c = rdF x v b c ∧
        rdF x v b c * codeCompOf C ⟨RGℓ x, (hRGℓ x).mem⟩ b c (e v) = rdF x v b c)
    (hBlk : ∀ bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀,
      PhysLegLaw T R F O RGℓ gR ((physRoles T R).coupon (.block bw)) 0 ((physRoles T R).words bw).length)
    -- the conditions of the atoms at the configured data with code legs
    (H : ∀ G, RoleCondsL (physRoles T R) (physRoleOf T R) tagTr lineR trXL crd frL frRL frSh plainML R.σ par
      (κ := R.L.complexEmbedding) (e := e)
      {a | a ∈ compiledAtomsS (physRoles T R) (stdConfig (physRoles T R).words)
        (compiledGroupsOf Lf.toPeriodicLift.period_pos (physRoles T R).words physCollect (physCode G))}
      (tagCount (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G))) Fr
      (fun a => (physKindG T R F Φ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).legs)
      (fun a => (physKindG T R F Φ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).idx)
      (fun a => (physKindG T R F Φ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).Ψ))
    (HR : ∀ G, ReaderCondsL (physRoles T R) (physRoleOf T R) tagTr lineR trXL crd frL frRL frSh plainML R.σ par
      (κ := R.L.complexEmbedding) (e := e)
      {a | a ∈ compiledAtomsS (physRoles T R) (stdConfig (physRoles T R).words)
        (compiledGroupsOf Lf.toPeriodicLift.period_pos (physRoles T R).words physCollect (physCode G))}
      (tagCount (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G))) Fr
      (fun a => (physKindG T R F Φ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).legs)
      (fun a => (physKindG T R F Φ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).idx)
      (fun a => (physKindG T R F Φ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).Ψ))
    (HP : ∀ G, PlainCondsL (physRoles T R) (physRoleOf T R) tagTr lineR trXL crd frL frRL frSh plainML R.σ par
      (κ := R.L.complexEmbedding) (e := e)
      {a | a ∈ compiledAtomsS (physRoles T R) (stdConfig (physRoles T R).words)
        (compiledGroupsOf Lf.toPeriodicLift.period_pos (physRoles T R).words physCollect (physCode G))}
      (tagCount (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G))) Fr
      (fun a => (physKindG T R F Φ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).legs)
      (fun a => (physKindG T R F Φ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).idx)
      (fun a => (physKindG T R F Φ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).Ψ) cL)
    -- the complex value identity of the fibre tables
    (h4C : ∀ G, R.L.complexEmbedding (physScalar T R G) *
        Expr.value (pdim Φ (someL (physLetterT T R)))
          (recMat Φ (physLetterT T R)
            (couponGen (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) gR fun c h => (hgR c h).mem)
            (rootScale J₀ (physRoles T R)))
          (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) () () =
      R.L.complexEmbedding (R.ι (value P G.val.val)))
    -- algebraic entries covered by the section of `R`, with the identities of the fibre tables
    (w : TableCoord (physTables T R).signature (pdim Φ (someL (physLetterT T R))) D → ℂ)
    (hf : ∀ s, R.L.complexEmbedding (R.f (w s)) = w s) (hw : ∀ a, ∑ i, vecTag w a i = 1)
    (htrans10 : ∀ (E : Expr (physTables T R).signature [] []) {d : ℕ} (t : Fin (tagCount E) → Fin d) (c : ℂ),
      IsAlgebraic ℚ c →
      tupleTagged E (fun ℓ => taggedValue (fun _ => D) (pdim Φ (someL (physLetterT T R)))
        (recMat Φ (physLetterT T R)
          (couponGen (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) gR fun c h => (hgR c h).mem)
          (rootScale J₀ (physRoles T R))) (recTag Φ (physLetterT T R) rdF) E ℓ () ()) t = c →
      tupleTagged E (fun ℓ => taggedValue (fun _ => D) (pdim Φ (someL (physLetterT T R))) (vecMat w) (vecTag w)
        E ℓ () ()) t = c)
    (htrans4 : ∀ (E : Expr (physTables T R).signature [] []) (c₁ c₂ : ℂ), IsAlgebraic ℚ c₁ → IsAlgebraic ℚ c₂ →
      c₁ * Expr.value (pdim Φ (someL (physLetterT T R)))
        (recMat Φ (physLetterT T R)
          (couponGen (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) gR fun c h => (hgR c h).mem)
          (rootScale J₀ (physRoles T R))) E () () = c₂ →
      c₁ * Expr.value (pdim Φ (someL (physLetterT T R))) (vecMat w) E () () = c₂) :
    Nonempty (FaceEntries P) ∧
      SymPlGH.Paper.Section17Scheme.RecordsMeans C e (pdim Φ (someL (physLetterT T R)))
        (recMat Φ (physLetterT T R)
          (couponGen (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) gR fun c h => (hgR c h).mem)
          (rootScale J₀ (physRoles T R))) (recTag Φ (physLetterT T R) rdF)
        (fun G => compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) :=
  nonempty_faceEntries_phys_avg T R D tagTr lineR trXL eJ x₀ crd frL frRL frSh parI par hpar hfrL hfrRL plainML
    hplainL Φ C hO finite hL (physLetterT T R) e Fr hspDual LB hform
    (fun G => compiledFramesOfCondsRel (physRoles T R) (physRoleOf T R) tagTr lineR trXL crd frL frRL frSh plainML
      R.σ par (stdConfig (physRoles T R).words)
      (compiledGroupsOf Lf.toPeriodicLift.period_pos (physRoles T R).words physCollect (physCode G))
      (physRoles_roleOf_coupon T R) (fun _ ha => ha) (H G) (HR G) (HP G) R.hσ
      (fun a => (physKindG T R F Φ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).G_real)
      (fun a => (physKindG T R F Φ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).dec))
    (fun c => RoleParity (physRoleOf T R c)) gR (fun c h => (hgR c h).mem) rdF
    (fun _ z => physPj T R F Φ C RQℓ hRQℓ e z) (fun _ z => physPj T R F Φ C RGℓ hRGℓ e z)
    (fun _ z => phys_h_pl T R F Φ C RQℓ hRQℓ e z) (fun _ z => phys_h_pl T R F Φ C RGℓ hRGℓ e z)
    (fun _ z => phys_h_rabs T R F Φ C RQℓ hRQℓ gR hgR rdF e
      (fun x v b c hx => (hAbs x v b c hx).1) (fun x v b c hx => (hAbs x v b c hx).2) z)
    (fun _ z => phys_h_rabs T R F Φ C RGℓ hRGℓ gR hgR rdF e
      (fun x v b c hx => (hAbsG x v b c hx).1) (fun x v b c hx => (hAbsG x v b c hx).2) z)
    (fun _ z => phys_hcomm T R F Φ C RGℓ hRGℓ e gR hgR rdF
      (phys_blk_f T R F Φ C O RGℓ hRGℓ e gR hgR rdF hO hzero hBlk) z)
    (fun _ z a _ => phys_h_leg_g T R F Φ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdF rdℓ hrdℓ hO e hcomp z a)
    h4C w hf hw htrans10 htrans4

end Physical

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
