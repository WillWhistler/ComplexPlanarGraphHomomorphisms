module

public import SymPlGH.Evaluation.Ordinary.Record.RecordAlgEvaluation
public import SymPlGH.Evaluation.Ordinary.Record.PhysStateValue
public import SymPlGH.Evaluation.Odd.Record.ComplexEmbeddingAlgebraic
public import SymPlGH.Evaluation.Ordinary.Record.PhysFrameCap
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ComplexReadings

/-!
# The typed record evaluation on algebraic fibre tables of the physical record tables

On the physical record tables over a record field `R`, the fibre tables (`recMat` with the root scale, `recTag`) of a
palette with a labelled super fibre are complex tables on the signature of the tables. Let `w` be algebraic entries on
the same coordinates, covered by the section of `R`, with the identities of the fibre tables (`htrans10`, `htrans4`:
every record with an algebraic value and every relation `c₁ · value = c₂` with algebraic `c₁, c₂` that the fibre tables
satisfy; `exists_algebraic_tables` gives such `w`). Then the record of the fibre tables is the average of the entries
of the labelled template (`recTupleTagged_eq_avg_entries`), an identity with algebraic right side, so `w` satisfies
it; with the complex value identity of the fibre tables (`h4C`) this gives the typed record evaluation on the tables
over `R` with the entries `w` (`nonempty_faceEntries_phys_avg`, from `nonempty_faceEntries_fieldTables`), with its
entries at the face labels. The record of the compiled expression of every input over the fibre tables is a mean of
readings over the face labels (`RecordsMeans`, `recordsMeans_compiled`), the form in which Lemma 17.29 reads it.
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
open SymPlGH.Evaluation.Ordinary.Palette (RoleParity statePalette)
open scoped Matrix

namespace Ribbon

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **The typed parity record evaluation on algebraic fibre tables of the physical record tables** (Lemma 17.27):
the strand data, the fibre with its code, the loop average at `x₀`, the graded frames with the pure
cups and the frames of the atoms; the coupon maps `gR` and the reader families `Rr` of the fibre tables with the
reader projectors of the tags (`Pj`, at the guarded roles) and the grade projectors (`Pg`, at the counit and the plain
roles) absorbed and the legs at the fibre family of the atoms; the complex value identity of the fibre tables; and
algebraic entries `w` covered by the section of `R` with the identities of the fibre tables. -/
theorem nonempty_faceEntries_phys_avg
    (D : ℕ) [NeZero D]
    {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl)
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
    -- the fibre, its code and the loop average
    {ι : Type} {F : Alphabet (Option ι)} {line neutral evenSort : Option ι → Prop}
    {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
    (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp) {O : CodeOps F}
    (hO : OpsLiteral C O)
    (finite : ∀ X Y : Word (Option ι), (projectiveRay ℂ '' Set.range (F.read' : Diagram F.Gen X Y → _)).Finite)
    (hL : LoopAverage C x₀)
    (σ' : Fin (physTables T R).letters → ι) (e : Fin D ≃ Fin Dp)
    -- the graded frames, the pure cups and the frames with reflections of the atoms
    (Fr : GradedFramesOn Φ (someL σ') Gl n (sOf (physRoles T R)))
    (hspDual : ∀ x (m l : J₀) (h : Gl) (ι' : Fin (sOf (physRoles T R) ((physRoles T R).letter x)) → Fin n),
      Fr.sp ((physRoles T R).letter x) m l h ι' →
        Fr.sp ((physRoles T R).letter (CompiledLetter.dualL x)) l m h⁻¹
          (ι' ∘ cupRevIdx (physRoles T R) (sOf (physRoles T R)) (sOf_dualL (physRoles T R)) x))
    (LB : LetterBends (physRoles T R) F σ')
    (hform : PureCupFormL (physRoles T R) Φ σ' LB (P := R.L.toMatrixValuePresentation D) R.L.complexEmbedding
      (sOf (physRoles T R)) (sOf_dualL (physRoles T R)) crd Fr)
    (Fc : ∀ G, AtomFramesL Φ C σ' (R.L.toMatrixValuePresentation D) R.L.complexEmbedding e (sOf (physRoles T R)) R.σ
      {a | a ∈ compiledAtomsS (physRoles T R) (stdConfig (physRoles T R).words)
        (compiledGroupsOf Lf.toPeriodicLift.period_pos (physRoles T R).words physCollect (physCode G))}
      (tagCount (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)))
      (compiledMLP (physRoles T R) (physRoleOf T R) tagTr lineR trXL crd frL frRL frSh plainML R.σ par)
      (grFrame Φ (someL σ') crd (sOf (physRoles T R)) Fr.gr Fr.B))
    -- the coupon maps and the reader families of the fibre tables
    (Pc : Fin (physTables T R).signature.coupons → Prop)
    (gR : ∀ c, Pc c → Mat F.dim (ofList (someL σ') ((physTables T R).signature.input c))
      (ofList (someL σ') ((physTables T R).signature.output c)))
    (hgR : ∀ c h, gR c h ∈ F.homSpan _ _)
    (Rr : ∀ x : Fin (physTables T R).letters, Fin D → ∀ b c : J₀,
      Matrix (Φ.Idx (.letter (someL σ' x)) b c) (Φ.Idx (.letter (someL σ' x)) b c) ℂ)
    -- the reader projectors of the tags and the grade projectors, and the legs at the fibre family of the atoms
    (Pj Pg : ∀ G (_ : Fin (tagCount (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect
        (physCode G))) → Fin D) (x : Fin (physTables T R).letters), ℕ →
      Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
    (hPl : ∀ G z x t s s', Pj G z x t s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
    (hPg : ∀ G z x t s s', Pg G z x t s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
    (hRabs : ∀ G z, ReaderAbsorbs (Pj G z) (fibreBlkΨ Φ (someL σ') (recFam Φ σ' Pc gR hgR Rr (List.ofFn z))))
    (hRabsG : ∀ G z, ReaderAbsorbs (Pg G z) (fibreBlkΨ Φ (someL σ') (recFam Φ σ' Pc gR hgR Rr (List.ofFn z))))
    (hcomm : ∀ G z k, isPlain k = true →
      PlainComm (physRoles T R) (Pg G z) (fibreBlkΨ Φ (someL σ') (recFam Φ σ' Pc gR hgR Rr (List.ofFn z))) k)
    (hLeg : ∀ G z, ∀ a ∈ compiledAtomsS (physRoles T R) (stdConfig (physRoles T R).words)
        (compiledGroupsOf Lf.toPeriodicLift.period_pos (physRoles T R).words physCollect (physCode G)),
      (Fc G).Ψ a (tagPointAt ι e z ((Fc G).idx a)) =
        cfgFamily (physRoles T R) (physRoleOf T R) Φ (someL σ') (Pj G z) (Pg G z)
          (recFam Φ σ' Pc gR hgR Rr (List.ofFn z)) a)
    -- the complex value identity of the fibre tables
    (h4C : ∀ G, R.L.complexEmbedding (physScalar T R G) *
        Expr.value (pdim Φ (someL σ')) (recMat Φ σ' (couponGen σ' Pc gR hgR) (rootScale J₀ (physRoles T R)))
          (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) () () =
      R.L.complexEmbedding (R.ι (value P G.val.val)))
    -- algebraic entries covered by the section of `R`, with the identities of the fibre tables
    (w : TableCoord (physTables T R).signature (pdim Φ (someL σ')) D → ℂ)
    (hf : ∀ s, R.L.complexEmbedding (R.f (w s)) = w s) (hw : ∀ a, ∑ i, vecTag w a i = 1)
    (htrans10 : ∀ (E : Expr (physTables T R).signature [] []) {d : ℕ} (t : Fin (tagCount E) → Fin d) (c : ℂ),
      IsAlgebraic ℚ c →
      tupleTagged E (fun ℓ => taggedValue (fun _ => D) (pdim Φ (someL σ'))
        (recMat Φ σ' (couponGen σ' Pc gR hgR) (rootScale J₀ (physRoles T R))) (recTag Φ σ' Rr) E ℓ () ()) t = c →
      tupleTagged E (fun ℓ => taggedValue (fun _ => D) (pdim Φ (someL σ')) (vecMat w) (vecTag w) E ℓ () ()) t = c)
    (htrans4 : ∀ (E : Expr (physTables T R).signature [] []) (c₁ c₂ : ℂ), IsAlgebraic ℚ c₁ → IsAlgebraic ℚ c₂ →
      c₁ * Expr.value (pdim Φ (someL σ'))
        (recMat Φ σ' (couponGen σ' Pc gR hgR) (rootScale J₀ (physRoles T R))) E () () = c₂ →
      c₁ * Expr.value (pdim Φ (someL σ')) (vecMat w) E () () = c₂) :
    Nonempty (FaceEntries P) ∧
      SymPlGH.Paper.Section17Scheme.RecordsMeans C e (pdim Φ (someL σ'))
        (recMat Φ σ' (couponGen σ' Pc gR hgR) (rootScale J₀ (physRoles T R))) (recTag Φ σ' Rr)
        (fun G => compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) := by
  refine ⟨?_, SymPlGH.Paper.Section17Scheme.recordsMeans_compiled (physRoles T R) Lf.toPeriodicLift.period_pos
    physCollect (physCollect_perm T R) physCode (recordTreeCode_correct mapContourProgram) D (physRoleOf T R)
    (physRoles_coupon_roleOf T R) (physRoles_roleOf_coupon T R) tagTr lineR trXL eJ crd frL frRL frSh plainML R.σ
    par Φ C σ' e Pc gR hgR Rr (fun _ => grFrame Φ (someL σ') crd (sOf (physRoles T R)) Fr.gr Fr.B)
    (fun G => (Fc G).toAtomRelL) Pj Pg hPl hPg hRabs hRabsG hcomm hLeg hO x₀ finite⟩
  have hσ : ∀ x, R.σ (R.σ x) = x := fun x => R.L.complexEmbedding.injective (by rw [R.hσ, R.hσ, star_star])
  have halg : ∀ y : R.L.K, IsAlgebraic ℚ (R.L.complexEmbedding y) := isAlgebraic_complexEmbedding_record R.L
  refine nonempty_faceEntries_fieldTables R.ι (physRoles T R) Lf.toPeriodicLift.period_pos physRoleCode physCollect
    (physCollect_perm T R) physCode (recordTreeCode_correct mapContourProgram) (physScalar T R) _
    (physGroups_run T R) _ (physScalar_run T R) D (pdim Φ (someL σ')) w R.f hf hw (physRoleOf T R)
    (physRoles_coupon_roleOf T R) (physRoles_roleOf_coupon T R) tagTr lineR trXL eJ crd frL frRL frSh plainML R.σ
    par parI hpar hfrL hfrRL hplainL hσ R.hσ Φ C σ' e hO finite x₀ hL Fr hspDual LB hform Fc (fun G z => ?_)
    (fun G => ?_)
    (fun G => compiledRefExpr (physRoles T R) (stdConfig (physRoles T R).words)
      (compiledGroupsOf Lf.toPeriodicLift.period_pos (physRoles T R).words physCollect (physCode G)))
    (fun _ z => fibreBlkΨ Φ (someL σ') (recFam Φ σ' Pc gR hgR Rr (List.ofFn z)))
    (fun G z x => entryAt_eq_lvalB_fam (physRoles T R) Lf.toPeriodicLift.period_pos physCollect
      (physCollect_perm T R) physCode (recordTreeCode_correct mapContourProgram) D (physRoleOf T R)
      (physRoles_coupon_roleOf T R) (physRoles_roleOf_coupon T R) tagTr lineR trXL eJ crd frL frRL frSh plainML R.σ
      par Φ C σ' e (fun _ => grFrame Φ (someL σ') crd (sOf (physRoles T R)) Fr.gr Fr.B)
      (fun G => (Fc G).toAtomRelL) (fun _ z => recFam Φ σ' Pc gR hgR Rr (List.ofFn z)) Pj Pg hPl hPg hRabs hRabsG
      hcomm hLeg G z x)
  · -- the record of the entries is the average of the entries of the labelled template
    have hc := recTupleTagged_eq_avg_entries (physRoles T R) Lf.toPeriodicLift.period_pos physCollect
      (physCollect_perm T R) physCode (recordTreeCode_correct mapContourProgram) D (physRoleOf T R)
      (physRoles_coupon_roleOf T R) (physRoles_roleOf_coupon T R) tagTr lineR trXL eJ crd frL frRL frSh plainML R.σ
      par Φ C σ' e Pc gR hgR Rr (fun _ => grFrame Φ (someL σ') crd (sOf (physRoles T R)) Fr.gr Fr.B)
      (fun G => (Fc G).toAtomRelL) Pj Pg hPl hPg hRabs hRabsG hcomm hLeg G z
    refine htrans10 _ z _ ?_ hc
    have e1 : (Fintype.card J₀ : ℂ)⁻¹ * ∑ x : J₀, R.L.complexEmbedding (entryAt (physRoles T R)
        Lf.toPeriodicLift.period_pos physCollect physCode D (physRoleOf T R) tagTr lineR trXL eJ crd frL frRL frSh
        plainML R.σ par G z x) =
        R.L.complexEmbedding ((Fintype.card J₀ : R.L.K)⁻¹ * ∑ x : J₀, entryAt (physRoles T R)
          Lf.toPeriodicLift.period_pos physCollect physCode D (physRoleOf T R) tagTr lineR trXL eJ crd frL frRL frSh
          plainML R.σ par G z x) := by
      rw [map_mul, map_inv₀, map_natCast, map_sum]
    rw [e1]
    exact halg _
  · -- the value identity
    exact htrans4 _ _ _ (halg _) (halg _) (h4C G)

/-- **The complex value identity of the fibre tables from the state maps** (for Lemma 17.27): the value
of the fibre tables is the value over the coupon maps (`recValue_compiledExpr`); when that value is the value over the
state maps of the physical coupons (`hstate`), it is the value of the physical record tables
(`physValue_stateCouponGen`), and `phys_value` relates it to the physical value. -/
theorem h4C_of_state {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [Nonempty J₀] {ι : Type} {F : Alphabet (Option ι)}
    {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
    (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σ' : Fin (physTables T R).letters → ι)
    (gC : ∀ c : Fin (physTables T R).signature.coupons,
      F.homSpan (ofList (someL σ') ((physTables T R).signature.input c))
        (ofList (someL σ') ((physTables T R).signature.output c)))
    (hstate : ∀ G, Expr.value (physDim F (someL σ')) (physMat F (someL σ') gC)
        (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) () () =
      Expr.value (physDim (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)) (someL (physLetterT T R)))
        (physMat (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)) (someL (physLetterT T R)) (physStateCouponGen T R))
        (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) () ())
    (G : NonemptyConnectedPublicGraphInput) :
    R.L.complexEmbedding (physScalar T R G) *
        Expr.value (pdim Φ (someL σ')) (recMat Φ σ' gC (rootScale J₀ (physRoles T R)))
          (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) () () =
      R.L.complexEmbedding (R.ι (value P G.val.val)) := by
  have hns := noSource_compiledRest (physRoles T R) _
    (admissible_compiledGroupsOf Lf.toPeriodicLift.period_pos (physRoles T R).words physCollect (physCode G))
  have h4a : Expr.value (pdim Φ (someL σ')) (recMat Φ σ' gC (rootScale J₀ (physRoles T R)))
      (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) () () =
      Expr.value (physDim F (someL σ')) (physMat F (someL σ') gC)
        (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) () () :=
    recValue_compiledExpr (Φ := Φ) (σ' := σ') (ρ := physRoles T R) gC _ hns
  rw [h4a, hstate G, physValue_stateCouponGen T R G, phys_value T R G, map_mul]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
