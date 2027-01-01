module

public import SymPlGH.Evaluation.Ordinary.Record.PhysGradeLegs
public import SymPlGH.Evaluation.Ordinary.Record.PhysFamComm
public import SymPlGH.Evaluation.Ordinary.Record.Strands.TagConds
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CutFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainTagConds
public import SymPlGH.Evaluation.Ordinary.Record.Strands.AtomRefsBound
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GradeEvenReads
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The conditions of the atoms of the physical record tables in a gauge of the fibre

See Lemma 17.27. Let the fibre of the record be the fibre of palette data without a fermion in a gauge
in which the families of the tags are diagonal (`GaugeTags`), with the frames at the cut (`cutFr`). The projectors of
the tags are `gaugePt`; on `A` the projectors of distinct tags have disjoint supports when the tag indices of `A` are
injective (`gaugePt_disj`). The family of label blocks of the atoms is the fibre family `physFam`, whose coupon families
read no tags (`physFam_coupon_free`) and whose reader families read only the tag of their reference
(`physFam_reader_tag`); when the families of the readers of the sort letters other than a typed `X` are the gauged
families of their tags, the Kronecker operator of the family of the reader of `A` at a tag is the projector of the tag
(`physHRd_gauge`).

When the reader projectors of the controlled projectors are the projectors of the tags (`hPj`) and so are those of the
grade controlled projectors on `A` (`hPgj`; Lemma 17.27, the input resolution folded back through the plain roles to the
first reader), the fibre family of the configured data `physKindG` at the points of the tags is the family configured
by the projectors of the tags (`physHΨ_gauge`): the configured family reads the grade projectors only on `A`
(`cfgFamily_congr_even`). With the letters read off the blocks of the tags and the unions of the plain roles of the
tags (`TagKeyBlocksP`, the lines on the zero pair) the conditions of the role atoms, of the reader atoms and of the
plain atoms of the compiled expression hold (`physRoleCondsL_gauge`, `physReaderCondsL_gauge`,
`physPlainCondsL_gauge`), with the zero parities of a fibre without a fermion; the collected blocks commute with the
projectors of the tags by the laws `hBlk` of the grade controlled projectors at the blocks, read on `A`
(`famComm_block_congr_even`), and a strand of `A` with its left label determines its coordinate at the cut
(`cut_hAstrand`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

namespace Ribbon

section GaugeSupports

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) {d : ℕ}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (gg : FibreGauge R)
  (σ' : Fin T.letters → ι)
  {Gy : Option ι → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (fam : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y)
  (tagIx : ∀ x : Fin T.letters, Fin d → Gy (someL σ' x))

omit [∀ y, Fintype (Gy y)] in
/-- **The projectors of distinct tags of `A` in the gauge have disjoint supports** when the tag indices of `A` are
injective. -/
theorem gaugePt_disj
    (ptX : ∀ x : Fin T.letters, Fin d →
      Matrix (Fin (pdim (P.gauge gg).fibre (someL σ') x)) (Fin (pdim (P.gauge gg).fibre (someL σ') x)) ℂ)
    (htagIx : Function.Injective (tagIx (ρ.letter .even))) (v v' : Fin d)
    (s : Fin (pdim (P.gauge gg).fibre (someL σ') (ρ.letter .even)))
    (h : gaugePt ρ P gg σ' fam tagIx ptX (ρ.letter .even) v s s ≠ 0)
    (h' : gaugePt ρ P gg σ' fam tagIx ptX (ρ.letter .even) v' s s ≠ 0) : v = v' := by
  have hA := isSortT_even ρ
  have hX : ∀ b, ρ.letter (.odd b) ≠ ρ.letter .even := letter_odd_ne_even ρ
  rw [gaugePt_sort ρ P gg σ' fam tagIx ptX hA hX, Matrix.diagonal_apply_eq] at h h'
  have e : famT P gg σ' fam _ s = tagIx _ v := by
    by_contra hne
    exact h (ite_eq_right hne)
  have e' : famT P gg σ' fam _ s = tagIx _ v' := by
    by_contra hne
    exact h' (ite_eq_right hne)
  exact htagIx (e.symm.trans e')

end GaugeSupports

section Atoms

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)

/-- **The readers among the atoms of the compiled expression are readers of sort letters.** -/
theorem compiledAtomsS_reader_sort (groups : List (Group N W)) (x : CompiledLetter N) (t₀ : ℕ)
    (h : (Fin.natAdd T.signature.coupons (ρ.letter x), readerRefs t₀) ∈ compiledAtomsS ρ cfg groups) :
    IsSortT ρ (ρ.letter x) := by
  obtain ⟨⟨w, op, refs, t⟩, hr, he⟩ := List.mem_map.mp h
  cases op with
  | read a =>
    simp only [opAtom, Prod.mk.injEq] at he
    have ha : ρ.letter a = ρ.letter x := Fin.ext (by simpa using congrArg Fin.val he.1)
    rw [← ha]
    exact compiledOpsS_read_sort ρ cfg groups _ hr a rfl
  | role k =>
    simp only [opAtom, Prod.mk.injEq] at he
    exact absurd he.1 (Fin.ne_of_val_ne (by simp; omega))

end Atoms

section Cast

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σL : Fin n → Lt)

/-- A family carried along equalities of words vanishes at a pair of labels where it vanished. -/
theorem listCast_fam_apply_zero {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (M : ∀ b c : J₀, Matrix (Φ.Idx (ofList σL v) b c) (Φ.Idx (ofList σL u) b c) ℂ) (b c : J₀) (h : M b c = 0) :
    listCast (X := fun u v => ∀ b c : J₀, Matrix (Φ.Idx (ofList σL v) b c) (Φ.Idx (ofList σL u) b c) ℂ) hu hv M
      b c = 0 := by
  subst hu hv
  exact h

end Cast

section Physical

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
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader)
  (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := F) (gR c h))
  {D : ℕ} [NeZero D] (rdF : ∀ x : Fin (physTables T R).letters, Fin D → ∀ b c : J₀,
    Matrix (Φ.Idx (.letter (someL (physLetterT T R) x)) b c) (Φ.Idx (.letter (someL (physLetterT T R) x)) b c) ℂ)

/-- **The coupon families of the fibre family of the atoms read no tags.** -/
theorem physFam_coupon_free (z z' : List (Fin D)) (c : Fin (physTables T R).signature.coupons) (r r' : TagRefs) :
    physFam T R F gR hgR Φ rdF z (Fin.castAdd (physTables T R).letters c, r) =
      physFam T R F gR hgR Φ rdF z' (Fin.castAdd (physTables T R).letters c, r') := by
  unfold physFam
  rw [atomFamOf_coupon, atomFamOf_coupon]
  rfl

/-- **The reader families of the fibre family of the atoms read only the tag of their reference.** -/
theorem physFam_reader_tag (z z' : List (Fin D)) (x : Fin (physTables T R).letters) (r r' : TagRefs)
    (h : z.getD r.1.2 0 = z'.getD r'.1.2 0) :
    physFam T R F gR hgR Φ rdF z (Fin.natAdd (physTables T R).signature.coupons x, r) =
      physFam T R F gR hgR Φ rdF z' (Fin.natAdd (physTables T R).signature.coupons x, r') := by
  unfold physFam
  rw [atomFamOf_reader, atomFamOf_reader]
  simp only [h]

end Physical

section Gauge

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
  {Rg : RegularFibre F J₀} (Pp : PlainPalette Rg line neutral evenSort reader) (gg : FibreGauge Rg)
  {Dp : ℕ} (C : CodeFibre (Pp.gauge gg).fibre Dp) (O : CodeOps F)
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := F) (RQℓ x))
  (RGℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRGℓ : ∀ x, RReal (F := F) (RGℓ x))
  (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := F) (gR c h))
  (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := F) (0 : Mat F.dim X Y))
  {D : ℕ} [NeZero D] (rdF : ∀ x : Fin (physTables T R).letters, Fin D → ∀ b c : J₀,
    Matrix ((Pp.gauge gg).fibre.Idx (.letter (someL (physLetterT T R) x)) b c)
      ((Pp.gauge gg).fibre.Idx (.letter (someL (physLetterT T R) x)) b c) ℂ)
  (rdℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hrdℓ : ∀ x, RReal (F := F) (rdℓ x)) (e : Fin D ≃ Fin Dp)
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl) [MulAction Gl J₀]
  (lineR : LineLetter Lf.period → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → Gl)
  {Gy : PLetter Lf.period → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b, Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ)
  {M : PLetter Lf.period → ℕ} (grOf : ∀ y, Gy y → Gl) (tagged : PLetter Lf.period → Prop)
  (fam : ∀ y (l l' : J₀), Rg.Idx (.letter y) l l' → Gy y)
  (mult : ∀ y (l l' : J₀), Rg.Idx (.letter y) l l' → Fin (M y))
  (tagIx : ∀ x : Fin (physTables T R).letters, Fin D → Gy (someL (physLetterT T R) x))
  {n : ℕ} [NeZero n]
  (enc : ∀ x : Fin (physTables T R).letters,
    J₀ × J₀ × Gy (someL (physLetterT T R) x) × Fin (M (someL (physLetterT T R) x)) ↪ Fin n)
  (ptX : ∀ x : Fin (physTables T R).letters, Fin D →
    Matrix (Fin (pdim (Pp.gauge gg).fibre (someL (physLetterT T R)) x))
      (Fin (pdim (Pp.gauge gg).fibre (someL (physLetterT T R)) x)) ℂ)
  (H : GaugeTags (physRoles T R) tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx)
  {sd : ℕ} [NeZero sd] (crd : Gl × Fin n ↪ Fin sd)
  (encA : ∀ x : Fin (physTables T R).letters, J₀ × Gy (someL (physLetterT T R) x) ↪ Fin n) {Kx : ℕ}
  (encX : J₀ × J₀ × Fin Kx ↪ Fin n) (hK : ∀ y, M y ≤ Kx) (ιA : ∀ y, Gy y → Gy y)
  (hMA : M (someL (physLetterT T R) ((physRoles T R).letter .even)) = 1)
  (hXone : ∀ (b : Bool) (l l' : J₀)
    (i j : Rg.Idx (.letter (someL (physLetterT T R) ((physRoles T R).letter (.odd b)))) l l'),
    fam _ l l' i = fam _ l l' j)

open scoped Notation.PΦ Notation.PPt SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.PFam

set_option hygiene false in
local notation "PFr" =>
  (cutFr (physRoles T R) tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx enc encA encX hK ιA H
    hMA hXone)

set_option hygiene false in
local notation "PTup" => (cutTup (physRoles T R) Pp gg (physLetterT T R) fam mult enc encA encX hK ιA)

open scoped Notation.PK_2

omit [CommGroup Gl] [MulAction Gl J₀] [∀ y, Fintype (Gy y)] in
/-- **The fibre family of the configured data at the points of the tags is the family configured by the projectors of
the tags of the gauge** (Lemma 17.27), when the reader projectors of the controlled projectors are the projectors of the
tags of the gauge (`hPj`) and so are those of the grade controlled projectors on `A` (`hPgj`): the configured family
reads the grade projectors only on `A` (`cfgFamily_congr_even`). -/
theorem physHΨ_gauge (hO : OpsLiteral C O)
    (hcomp : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀),
      codeCompOf C ⟨rdℓ x, (hrdℓ x).mem⟩ b c (e v) = rdF x v b c)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin D), physPj T R F PΦ C RQℓ hRQℓ e z = ptAt PΦ (someL (physLetterT T R)) PPt
      (List.ofFn z))
    (hPgj : ∀ {k : ℕ} (z : Fin k → Fin D) (t : ℕ),
      physPj T R F PΦ C RGℓ hRGℓ e z ((physRoles T R).letter .even) t =
        ptAt PΦ (someL (physLetterT T R)) PPt (List.ofFn z) ((physRoles T R).letter .even) t)
    {kt : ℕ} (t : Fin kt → Fin D) (a : RefAtom (withReaders (physTables T R).signature)) :
    (physKindG T R F PΦ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).Ψ
        (tagPointAt (CompiledLetter Lf.period) e t
          (physKindG T R F PΦ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).idx) =
      cfgFamily (physRoles T R) (physRoleOf T R) PΦ (someL (physLetterT T R))
        (ptAt PΦ (someL (physLetterT T R)) PPt (List.ofFn t)) (ptAt PΦ (someL (physLetterT T R)) PPt (List.ofFn t))
        (PFam (List.ofFn t)) a := by
  rw [phys_h_leg_g T R F PΦ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdF rdℓ hrdℓ hO e hcomp t a, hPj,
    cfgFamily_congr_even (physRoles T R) (physRoleOf T R) PΦ (someL (physLetterT T R)) _ _ _
      (physRoles_coupon_roleOf T R) (hPgj t)]

omit [DecidableEq Gl] in
include H in
/-- **The Kronecker operator of the family of the reader of `A` at a tag is the projector of the tag** in the gauge,
when the families of the readers of the sort letters other than a typed `X` are the gauged families of their tags
(`hrdA`). -/
theorem physHRd_gauge
    (hrdA : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT (physRoles T R) x →
      (∀ o, (physRoles T R).letter (.odd o) ≠ x) → rdF x v b c = gaugeRd gg (physLetterT T R) Tf tagIx x v b c)
    (z : List (Fin D)) (t : ℕ) :
    readerKron PΦ (someL (physLetterT T R)) ((physRoles T R).letter .even)
        (readerFam PΦ (someL (physLetterT T R)) (PFam z) ((physRoles T R).letter .even) t) =
      PPt ((physRoles T R).letter .even) (z.getD t 0) := by
  have hA := isSortT_even (physRoles T R)
  have hAX : ∀ o, (physRoles T R).letter (.odd o) ≠ (physRoles T R).letter .even := letter_odd_ne_even _
  have hfam : readerFam PΦ (someL (physLetterT T R)) (PFam z) ((physRoles T R).letter .even) t =
      fun b c => listEndFib PΦ b c (gaugeRd gg (physLetterT T R) Tf tagIx ((physRoles T R).letter .even)
        (z.getD t 0) b c) := by
    funext b c
    rw [phys_reader_fam T R F gR hgR PΦ rdF z _ t b c, hrdA _ _ b c hA hAX]
  rw [hfam]
  exact readerKron_gaugeRd (physRoles T R) tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx
    ptX H _ hA hAX _

/-- **The positions of the code legs of the role atoms of the compiled expression are below the number of tags**: they
read the references of the atom, which point to tags of the expression (the root having no code leg). -/
theorem physRole_idx_lt (hO : OpsLiteral C O) (G : NonemptyConnectedPublicGraphInput)
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (refs : TagRefs)
    (h : (Fin.castAdd (physTables T R).letters ((physRoles T R).coupon k), refs) ∈
      compiledAtomsS (physRoles T R) (stdConfig (physRoles T R).words)
        (compiledGroupsOf Lf.toPeriodicLift.period_pos (physRoles T R).words physCollect (physCode G))) :
    ∀ i, (physKindG T R F PΦ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO
      (Fin.castAdd (physTables T R).letters ((physRoles T R).coupon k), refs)).idx i <
        tagCount (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) := by
  have hfit := compiledGroups_fitS (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCollect_perm T R)
    physCode (recordTreeCode_correct mapContourProgram) G
  have hadm := admissible_compiledGroupsOf Lf.toPeriodicLift.period_pos (physRoles T R).words physCollect (physCode G)
  have hinj : Function.Injective (physRoles T R).coupon :=
    Function.LeftInverse.injective (physRoles_roleOf_coupon T R)
  have hmem : ∀ i, (physKindG T R F PΦ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO
      (Fin.castAdd (physTables T R).letters ((physRoles T R).coupon k), refs)).idx i ∈ refsNat refs := by
    unfold physKindG
    exact cfgKindG_coupon_idx_mem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro i
  by_cases hroot : k = .root
  · subst hroot
    have hl : (physKindG T R F PΦ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO
        (Fin.castAdd (physTables T R).letters ((physRoles T R).coupon .root), refs)).legs = 0 := by
      unfold physKindG
      exact cfgKindG_coupon_legs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by rw [physRoles_roleOf_coupon]; rfl) (by rw [physRoles_roleOf_coupon]; rfl)
    exact absurd (lt_of_lt_of_eq i.isLt hl) (Nat.not_lt_zero _)
  · by_cases hp : isPlain k = true
    · exact compiledAtomsS_plain_refs_lt (physRoles T R) hinj _ hadm hfit k hp refs h _ (hmem i)
    · exact compiledAtomsS_guarded_refs_lt (physRoles T R) hinj _ hadm hfit k refs hroot (by simpa using hp) h _
        (hmem i)

/-- **The position of the code leg of a reader atom of the compiled expression is below the number of tags.** -/
theorem physReader_idx_lt (hO : OpsLiteral C O) (G : NonemptyConnectedPublicGraphInput)
    (x : CompiledLetter Lf.period) (t₀ : ℕ)
    (h : (Fin.natAdd (physTables T R).signature.coupons ((physRoles T R).letter x), readerRefs t₀) ∈
      compiledAtomsS (physRoles T R) (stdConfig (physRoles T R).words)
        (compiledGroupsOf Lf.toPeriodicLift.period_pos (physRoles T R).words physCollect (physCode G))) :
    ∀ i, (physKindG T R F PΦ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO
      (Fin.natAdd (physTables T R).signature.coupons ((physRoles T R).letter x), readerRefs t₀)).idx i <
        tagCount (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) := by
  have hfit := compiledGroups_fitS (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCollect_perm T R)
    physCode (recordTreeCode_correct mapContourProgram) G
  intro i
  have he : (physKindG T R F PΦ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO
      (Fin.natAdd (physTables T R).signature.coupons ((physRoles T R).letter x), readerRefs t₀)).idx i = t₀ := by
    unfold physKindG
    exact cfgKindG_reader_idx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i
  rw [he]
  exact compiledAtomsS_reader_lt (physRoles T R) _ _ hfit x t₀ h

end Gauge

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
