module

public import SymPlGH.Evaluation.Ordinary.Record.PhysCoefCover
public import SymPlGH.Evaluation.Ordinary.Record.PhysGaugeConds
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QAtomLaws
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The supports and the entries of the fibre family of the physical record tables at the points of the tags

This is necessary since the relative product is zero on mismatched ends; the readers at the tags, and the entries
in the range of the embedding (Lemma 17.27).

The fibre family of the configured data `physKindG` of the physical record tables at the points of the tags, in
Kronecker coordinates, with the controlled projectors as readers and as grade controlled projectors:
* its fibre blocks vanish off the law at label paths with common ends (`physKron_fibreBlk_zero`), when the reader
  projectors are projectors `Pt` of the tags (`hPj`), the projectors of the ports of the guarded roles and the blocks
  of the plain roles step the labels as their laws prescribe, and the families of the readers of the sort letters
  vanish off the steps of the labels by their tags (`hrd`); the families of the coupons read no tags
  (`physFam_coupon_free`), and the family is the configured family (`phys_h_leg_g`);
* its entries lie in a subfield closed under conjugation (`physKron_mem`) when those of the components of the
  controlled projectors, the unitors, the coupon maps and the tensor maps along the words of the atoms do.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Matrix Kronecker

namespace Ribbon

section QPhysLaws

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable (F : Alphabet (PLetter Lf.period))
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  (O : CodeOps F)
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := F) (RQℓ x))
  (RQ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (h_rq : ∀ x, RReal (F := F) (RQ x))
  (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := F) (gR c h))
  (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := F) (0 : Mat F.dim X Y))
  (hO : OpsLiteral C O) {D : ℕ} [NeZero D] (e : Fin D ≃ Fin Dp)

open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL Notation.PSig_2 Notation.PRo Notation.PKs

set_option hygiene false in
local notation "RdF" =>
  (fun (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀) => codeCompOf C ⟨RQ x, (h_rq x).mem⟩ b c (e v))

open scoped Notation.PKron

variable {Gl : Type} [CommGroup Gl] [MulAction Gl J₀] (tagTr : Fin D → Gl)
  (lineR : LineLetter Lf.period → Equiv.Perm J₀)
  (Pt : ∀ x : Fin (physTables T R).letters, Fin D → Matrix (Fin (pdim Φ PL x)) (Fin (pdim Φ PL x)) ℂ)

/-- The family of the configured data at the points of the tags is the family configured by the projectors of the
tags, when the reader projectors are. -/
theorem physKindG_Ψ_eq_cfg
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin D), physPj T R F Φ C RQℓ hRQℓ e z = ptAt Φ PL Pt (List.ofFn z))
    {kt : ℕ} (t : Fin kt → Fin D) (a : RefAtom PSig) :
    (PKs a).Ψ (tagPointAt (CompiledLetter Lf.period) e t ((PKs a).idx)) =
      cfgFamily PRo (physRoleOf T R) Φ PL (ptAt Φ PL Pt (List.ofFn t)) (ptAt Φ PL Pt (List.ofFn t))
        (physFam T R F gR hgR Φ RdF (List.ofFn t)) a := by
  rw [phys_h_leg_g T R F Φ C O RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RdF RQ h_rq hO e (fun _ _ _ _ => rfl) t a, hPj]

include hzero in
/-- **The family of the reader of a sort letter vanishes off the step of the label by its tag**, when the components of
its controlled projector do. -/
theorem physKindG_reader_zero
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin D), physPj T R F Φ C RQℓ hRQℓ e z = ptAt Φ PL Pt (List.ofFn z))
    (hrd : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT PRo x → c ≠ tagTr v • b →
      codeCompOf C ⟨RQ x, (h_rq x).mem⟩ b c (e v) = 0)
    {kt : ℕ} (t : Fin kt → Fin D) (x : Fin (physTables T R).letters) (r : TagRefs) (b c : J₀) (hx : IsSortT PRo x)
    (hc : c ≠ tagTr ((List.ofFn t).getD r.1.2 0) • b) :
    (PKs (Fin.natAdd _ x, r)).Ψ (tagPointAt (CompiledLetter Lf.period) e t ((PKs (Fin.natAdd _ x, r)).idx)) b c =
      0 := by
  rw [physKindG_Ψ_eq_cfg T R F Φ C O RQℓ hRQℓ RQ h_rq gR hgR hzero hO e Pt hPj t,
    cfgFamily_reader PRo (physRoleOf T R) Φ PL]
  show physFam T R F gR hgR Φ RdF (List.ofFn t) (Fin.natAdd _ x, r) b c = 0
  unfold physFam
  rw [atomFamOf_reader]
  refine listCast_fam_apply_zero Φ PL _ _ _ b c ?_
  show listEndFib Φ b c (codeCompOf C ⟨RQ x, (h_rq x).mem⟩ b c (e ((List.ofFn t).getD r.1.2 0))) = 0
  rw [hrd x _ b c hx hc]
  simp only [listEndFib, Matrix.mul_zero, Matrix.zero_mul]

include hzero in
/-- **The fibre blocks of the family of the configured data vanish off the law** (Lemma 17.27) at label paths with
common ends: when the reader projectors are projectors `Pt` of the tags (`hPj`), the projectors of the ports of the
guarded roles step the labels as their laws prescribe (`hin`, `hout`), so do the nonzero entries of the blocks of the
plain roles (`hio`), and the components of the controlled projectors of the sort letters vanish off the steps of the
labels by the tags (`hrd`). -/
theorem physKron_fibreBlk_zero
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin D), physPj T R F Φ C RQℓ hRQℓ e z = ptAt Φ PL Pt (List.ofFn z))
    (hin : ∀ k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀), isGuardedRole k = true →
      ∀ (τ : Config D) (p : Path J₀ ((PSig).input (Fin.castAdd _ ((PRo).coupon k))))
      (i : WordIdx (pdim Φ PL) ((PSig).input (Fin.castAdd _ ((PRo).coupon k)))),
      LabelsFit Φ PL _ p i →
      InSupp (posOp _ (inProj (physRoleOf T R) Φ PL (ptAt Φ PL Pt (cfgList τ)) (ptAt Φ PL Pt (cfgList τ))
        (Fin.castAdd _ ((PRo).coupon k), refs₀))) i →
      StepsOK (roleCs lineR (tagSteps tagTr) (PRo).words k τ).1 (lab p))
    (hout : ∀ k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀), isGuardedRole k = true →
      ∀ (τ : Config D) (q : Path J₀ ((PSig).output (Fin.castAdd _ ((PRo).coupon k))))
      (o : WordIdx (pdim Φ PL) ((PSig).output (Fin.castAdd _ ((PRo).coupon k)))),
      LabelsFit Φ PL _ q o →
      InSupp (posOp _ (outProj PRo (physRoleOf T R) Φ PL (ptAt Φ PL Pt (cfgList τ)) (ptAt Φ PL Pt (cfgList τ))
        (Fin.castAdd _ ((PRo).coupon k), refs₀))) o →
      StepsOK (roleCs lineR (tagSteps tagTr) (PRo).words k τ).2 (lab q))
    (hio : ∀ k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀), isPlain k = true →
      ∀ (τ : Config D) (l c : J₀)
      (p : Path J₀ ((PSig).input (Fin.castAdd _ ((PRo).coupon k))))
      (q : Path J₀ ((PSig).output (Fin.castAdd _ ((PRo).coupon k))))
      (o : WordIdx (pdim Φ PL) ((PSig).output (Fin.castAdd _ ((PRo).coupon k))))
      (i : WordIdx (pdim Φ PL) ((PSig).input (Fin.castAdd _ ((PRo).coupon k)))),
      couponBlk PRo (physRoleOf T R) Φ (physLetterT T R) Pt Pt (fun z => physFam T R F gR hgR Φ RdF z)
        ((PRo).coupon k) (cfgList τ) l c o i ≠ 0 →
      p 0 = l → p (Fin.last _) = c → q 0 = l → q (Fin.last _) = c →
      LabelsFit Φ PL _ q o → LabelsFit Φ PL _ p i →
      StepsOK (roleCsP lineR (tagSteps tagTr) (PRo).words k τ).1 (lab p) ∧
        StepsOK (roleCsP lineR (tagSteps tagTr) (PRo).words k τ).2 (lab q))
    (hrd : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT PRo x → c ≠ tagTr v • b →
      codeCompOf C ⟨RQ x, (h_rq x).mem⟩ b c (e v) = 0)
    {kt : ℕ} (t : Fin kt → Fin D) (a : RefAtom PSig) (p : Path J₀ ((PSig).input a.1))
    (q : Path J₀ ((PSig).output a.1)) (h0 : q 0 = p 0) (hl : q (Fin.last _) = p (Fin.last _))
    (hlaw : fibreLawP lineR (tagSteps tagTr) PRo (physRoleOf T R) (List.ofFn t, List.ofFn t) a p ≠ some q) :
    fibreBlkK (fullCoords Φ PL) (PKron t) a p q = 0 :=
  fibreBlkK_zero_of_laws PRo (physRoleOf T R) tagTr lineR Pt Pt (fun z => physFam T R F gR hgR Φ RdF z)
    (e := e) (legs := fun a => (PKs a).legs) (idx := fun a => (PKs a).idx) (Ψ := fun a => (PKs a).Ψ)
    (physRoles_roleOf_coupon T R) (physRoles_coupon_roleOf T R)
    (fun t a => physKindG_Ψ_eq_cfg T R F Φ C O RQℓ hRQℓ RQ h_rq gR hgR hzero hO e Pt hPj t a)
    (physFam_coupon_free T R F Φ gR hgR RdF) hin hout hio
    (fun t x r b c hx hc => physKindG_reader_zero T R F Φ C O RQℓ hRQℓ RQ h_rq gR hgR hzero hO e tagTr Pt hPj hrd t x
      r b c hx hc) t a p q h0 hl hlaw

variable {K : Subfield ℂ} (hK : ∀ z ∈ K, star z ∈ K)

include hK in
/-- **The entries of the family of the configured data in Kronecker coordinates lie in `K`** (Lemma 17.26), when those
of the components of the controlled projectors, the unitors of the letters, the coupon maps and along the suffixes of
the words of the atoms the tensor maps and the joinings do. -/
theorem physKron_mem (hQl : ∀ x b c i, EntriesIn K (codeCompOf C ⟨RQℓ x, (hRQℓ x).mem⟩ b c i))
    (hQ : ∀ x b c i, EntriesIn K (codeCompOf C ⟨RQ x, (h_rq x).mem⟩ b c i))
    (hU : ∀ (x : Fin (physTables T R).letters) (b c : J₀),
      EntriesIn K (Φ.map ⟨_, mem_unitR_symm (.letter (PL x))⟩ b c) ∧
        EntriesIn K (Φ.map ⟨_, mem_unitR' (.letter (PL x))⟩ b c))
    (hG : ∀ c h b d, EntriesIn K (Φ.map ⟨gR c h, (hgR c h).mem⟩ b d))
    (hJ : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
      ∀ b c : J₀, EntriesIn K (Φ.J (ofList PL [x]) (ofList PL w) b c))
    (hA : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
      ∀ b c : J₀, EntriesIn K (Φ.map (appInv (F := F) PL [x] w) b c))
    (hJL : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
      ∀ b c : J₀, EntriesIn K (Φ.J (.letter (PL x)) (ofList PL w) b c))
    {kt : ℕ} (t : Fin kt → Fin D) (a : RefAtom PSig) (b c : J₀) (j : WordIdx (pdim Φ PL) ((PSig).output a.1))
    (i : WordIdx (pdim Φ PL) ((PSig).input a.1)) :
    (PKron t) a b c j i ∈ K :=
  (((kronAt_entriesIn Φ PL hK _ (fun x w h => hJL a x w (Or.inr h)) b c).mul
      (physKindG_Ψ_entriesIn T R F Φ C O RQℓ hRQℓ RQ h_rq gR hgR hzero hO hK hQl hQ hU hG hJ hA a _ b c)).mul
    (EntriesIn.conjTranspose hK (kronAt_entriesIn Φ PL hK _ (fun x w h => hJL a x w (Or.inl h)) b c))) j i

end QPhysLaws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
