module

public import SymPlGH.Evaluation.Ordinary.Record.PhysGaugeConds
public import SymPlGH.Evaluation.Ordinary.Record.PhysMatrixUnits
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GaugeGradeOps
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Q.Notation

/-!
# The grade laws of the physical record tables in the gauge from the grade readers of the fibre

At the counit the grade projectors are read; a tag specifies a full opened point and is pinned in the fibre, a
pin need not be a map of the original palette, the copy adds the grades of its outputs and the unit of `A` lies in
the unit grade (Lemma 17.27). The grade readers are fibre families: the sums of the families of the tags of a grade
(`tagGradeSum`). Let the fibre of the coupon map of the copy vanish between the grade readers at positions off the law
of the copy (`hGRcopy`), that of the counit after the grade readers of the grades other than the unit (`hGRcounit`)
and that of the root before them (`hGRroot`). A product of operators between unitaries vanishes with the product of
the operators (`conj_sandwich_zero`, `conj_right_zero`, `conj_left_zero`), and along equalities of the words with the
carried family (`relation_listCast_sandwich_zero`, …), so these laws hold in a gauge for the fibre families at the atoms
of the coupons between the gauged grade readers (`physFam_sandwich_zero_gauge`, `physFam_right_zero_gauge`,
`physFam_left_zero_gauge`). In the gauge of the tags the blocks of the grade operators of `A` are the gauged grade
readers (`gaugeGK_letterCol`). So the configured blocks of the copy and of the counit keep their grade laws
(`physGuardLaws_gauge`, the hypothesis `hGL` of `physRoleCondsL_gauge`), and the output strands of a nonzero entry of
the root sit at the unit grade in every frames whose grades are those of the gauge (`physRoot_gauge`, the hypothesis
`hroot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Matrix Kronecker

namespace Ribbon

section ConjZero

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (Uo : Matrix α α ℂ)
  (Ui : Matrix β β ℂ)

/-- **A product of operators conjugated by unitaries vanishes** when the product of the operators does. -/
theorem conj_sandwich_zero (hUo : Uoᴴ * Uo = 1) (hUi : Uiᴴ * Ui = 1) (S₁ S₂ : Matrix α α ℂ) (M : Matrix α β ℂ)
    (S₀ : Matrix β β ℂ) (h : S₁ * S₂ * M * S₀ = 0) :
    Uo * S₁ * Uoᴴ * (Uo * S₂ * Uoᴴ) * (Uo * M * Uiᴴ) * (Ui * S₀ * Uiᴴ) = 0 := by
  have e : Uo * S₁ * Uoᴴ * (Uo * S₂ * Uoᴴ) * (Uo * M * Uiᴴ) * (Ui * S₀ * Uiᴴ) =
      Uo * (S₁ * S₂ * M * S₀) * Uiᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uoᴴ Uo, hUo, Matrix.one_mul, ← Matrix.mul_assoc Uoᴴ Uo, hUo, Matrix.one_mul,
      ← Matrix.mul_assoc Uiᴴ Ui, hUi, Matrix.one_mul]
  rw [e, h, Matrix.mul_zero, Matrix.zero_mul]

omit [DecidableEq α] in
/-- **A map conjugated by unitaries vanishes after a conjugated operator** when the map vanishes after the operator. -/
theorem conj_right_zero (hUi : Uiᴴ * Ui = 1) (M : Matrix α β ℂ) (S₀ : Matrix β β ℂ) (h : M * S₀ = 0) :
    Uo * M * Uiᴴ * (Ui * S₀ * Uiᴴ) = 0 := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uiᴴ Ui, hUi, Matrix.one_mul, ← Matrix.mul_assoc M S₀, h, Matrix.zero_mul, Matrix.mul_zero]

omit [DecidableEq β] in
/-- **A map conjugated by unitaries vanishes before a conjugated operator** when the map vanishes before the operator.
-/
theorem conj_left_zero (hUo : Uoᴴ * Uo = 1) (S : Matrix α α ℂ) (M : Matrix α β ℂ) (h : S * M = 0) :
    Uo * S * Uoᴴ * (Uo * M * Uiᴴ) = 0 := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uoᴴ Uo, hUo, Matrix.one_mul, ← Matrix.mul_assoc S M, h, Matrix.zero_mul, Matrix.mul_zero]

end ConjZero

section CastZero

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  (Ho Ho' Hi : ∀ x : Fin n, ∀ a b : J₀, Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ)
  (m m₂ m' : ℕ)

/-- **A family of fibre maps vanishing between operators at positions vanishes so carried along equalities of the
words.** -/
theorem relation_listCast_sandwich_zero {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (Fm : ∀ b c : J₀, Matrix (Φ.Idx (ofList σ v) b c) (Φ.Idx (ofList σ u) b c) ℂ)
    (h : ∀ b c, shapeAt Φ σ Ho v m b c * shapeAt Φ σ Ho' v m₂ b c * Fm b c * shapeAt Φ σ Hi u m' b c = 0)
    (b c : J₀) :
    shapeAt Φ σ Ho v' m b c * shapeAt Φ σ Ho' v' m₂ b c *
        listCast (X := fun u v => ∀ b c : J₀, Matrix (Φ.Idx (ofList σ v) b c) (Φ.Idx (ofList σ u) b c) ℂ) hu hv Fm
          b c *
      shapeAt Φ σ Hi u' m' b c = 0 := by
  subst hu hv
  exact h b c

/-- **A family of fibre maps vanishing after an operator at a position vanishes so carried along equalities of the
words.** -/
theorem relation_listCast_right_zero {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (Fm : ∀ b c : J₀, Matrix (Φ.Idx (ofList σ v) b c) (Φ.Idx (ofList σ u) b c) ℂ)
    (h : ∀ b c, Fm b c * shapeAt Φ σ Hi u m' b c = 0) (b c : J₀) :
    listCast (X := fun u v => ∀ b c : J₀, Matrix (Φ.Idx (ofList σ v) b c) (Φ.Idx (ofList σ u) b c) ℂ) hu hv Fm b c *
      shapeAt Φ σ Hi u' m' b c = 0 := by
  subst hu hv
  exact h b c

/-- **A family of fibre maps vanishing before an operator at a position vanishes so carried along equalities of the
words.** -/
theorem relation_listCast_left_zero {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (Fm : ∀ b c : J₀, Matrix (Φ.Idx (ofList σ v) b c) (Φ.Idx (ofList σ u) b c) ℂ)
    (h : ∀ b c, shapeAt Φ σ Ho v m b c * Fm b c = 0) (b c : J₀) :
    shapeAt Φ σ Ho v' m b c *
      listCast (X := fun u v => ∀ b c : J₀, Matrix (Φ.Idx (ofList σ v) b c) (Φ.Idx (ofList σ u) b c) ℂ) hu hv Fm
        b c = 0 := by
  subst hu hv
  exact h b c

end CastZero

section GradeLaws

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
  (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := F) (gR c h))
  (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := F) (0 : Mat F.dim X Y))
  {D : ℕ} [NeZero D] (rdF : ∀ x : Fin (physTables T R).letters, Fin D → ∀ b c : J₀,
    Matrix ((Pp.gauge gg).fibre.Idx (.letter (someL (physLetterT T R) x)) b c)
      ((Pp.gauge gg).fibre.Idx (.letter (someL (physLetterT T R) x)) b c) ℂ)
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl) [MulAction Gl J₀]
  (lineR : LineLetter Lf.period → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → Gl)
  {Gy : PLetter Lf.period → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b, Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ)
  {M : PLetter Lf.period → ℕ} (grOf : ∀ y, Gy y → Gl) (tagged : PLetter Lf.period → Prop)
  (fam : ∀ y (l l' : J₀), Rg.Idx (.letter y) l l' → Gy y)
  (mult : ∀ y (l l' : J₀), Rg.Idx (.letter y) l l' → Fin (M y))
  (tagIx : ∀ x : Fin (physTables T R).letters, Fin D → Gy (someL (physLetterT T R) x))
  (ptX : ∀ x : Fin (physTables T R).letters, Fin D →
    Matrix (Fin (pdim (Pp.gauge gg).fibre (someL (physLetterT T R)) x))
      (Fin (pdim (Pp.gauge gg).fibre (someL (physLetterT T R)) x)) ℂ)
  (H : GaugeTags (physRoles T R) tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx)

open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PSig Notation.PΦ Notation.PPt
  SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.PFam

set_option hygiene false in
local notation "PGK" => (gaugeGK (physRoles T R) trXL Pp gg (physLetterT T R) grOf fam)

set_option hygiene false in
local notation "PGB" => (fun (h : Gl) (x : Fin (physTables T R).letters) (a b : J₀) =>
  gg.U (.letter (someL (physLetterT T R) x)) a b * tagGradeSum Tf grOf (someL (physLetterT T R) x) h a b *
    (gg.U (.letter (someL (physLetterT T R) x)) a b)ᴴ)

include hzero in
/-- **A coupon map vanishing between operators at positions vanishes so in a gauge at every atom of the coupon**, the
operators conjugated by the unitaries of the letters. -/
theorem physFam_sandwich_zero_gauge (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (Ho Ho' Hi : ∀ x : Fin (physTables T R).letters, ∀ a b : J₀,
      Matrix (Rg.Idx (.letter (PL x)) a b) (Rg.Idx (.letter (PL x)) a b) ℂ) (m m₂ m' : ℕ)
    (hrel : ∀ (h : RoleParity (physRoleOf T R ((physRoles T R).coupon k))) (a c : J₀),
      shapeAt Pp.fibre PL Ho ((PSig).output ((physRoles T R).coupon k)) m a c *
          shapeAt Pp.fibre PL Ho' ((PSig).output ((physRoles T R).coupon k)) m₂ a c *
          Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL Hi ((PSig).input ((physRoles T R).coupon k)) m' a c = 0)
    (z : List (Fin D)) (r : TagRefs) (a c : J₀) :
    shapeAt (Pp.gauge gg).fibre PL (fun x a b => gg.U (.letter (PL x)) a b * Ho x a b * (gg.U (.letter (PL x)) a b)ᴴ)
          ((withReaders PSig).output (Fin.castAdd _ ((physRoles T R).coupon k))) m a c *
        shapeAt (Pp.gauge gg).fibre PL
          (fun x a b => gg.U (.letter (PL x)) a b * Ho' x a b * (gg.U (.letter (PL x)) a b)ᴴ)
          ((withReaders PSig).output (Fin.castAdd _ ((physRoles T R).coupon k))) m₂ a c *
        physFam T R F gR hgR (Pp.gauge gg).fibre rdF z (Fin.castAdd _ ((physRoles T R).coupon k), r) a c *
      shapeAt (Pp.gauge gg).fibre PL (fun x a b => gg.U (.letter (PL x)) a b * Hi x a b * (gg.U (.letter (PL x)) a b)ᴴ)
          ((withReaders PSig).input (Fin.castAdd _ ((physRoles T R).coupon k))) m' a c = 0 := by
  by_cases hp : RoleParity (physRoleOf T R ((physRoles T R).coupon k))
  · rw [physFam_coupon_gauge T R F Pp gg gR hgR hzero rdF k hp z r a c, shapeAt_gauge Pp gg PL Ho,
      shapeAt_gauge Pp gg PL Ho', shapeAt_gauge Pp gg PL Hi]
    exact conj_sandwich_zero _ _ (gg.U_unitary _ a c).1 (gg.U_unitary _ a c).1 _ _ _ _
      (relation_listCast_sandwich_zero Pp.fibre PL Ho Ho' Hi m m₂ m' _ _ _ (fun b c => hrel hp b c) a c)
  · rw [physFam_coupon_zero T R F Pp gg gR hgR hzero rdF k hp z r a c, Matrix.mul_zero, Matrix.zero_mul]

include hzero in
/-- **A coupon map vanishing after an operator at a position vanishes so in a gauge at every atom of the coupon**, the
operator conjugated by the unitaries of the letters. -/
theorem physFam_right_zero_gauge (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (Hi : ∀ x : Fin (physTables T R).letters, ∀ a b : J₀,
      Matrix (Rg.Idx (.letter (PL x)) a b) (Rg.Idx (.letter (PL x)) a b) ℂ) (m' : ℕ)
    (hrel : ∀ (h : RoleParity (physRoleOf T R ((physRoles T R).coupon k))) (a c : J₀),
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL Hi ((PSig).input ((physRoles T R).coupon k)) m' a c = 0)
    (z : List (Fin D)) (r : TagRefs) (a c : J₀) :
    physFam T R F gR hgR (Pp.gauge gg).fibre rdF z (Fin.castAdd _ ((physRoles T R).coupon k), r) a c *
      shapeAt (Pp.gauge gg).fibre PL (fun x a b => gg.U (.letter (PL x)) a b * Hi x a b * (gg.U (.letter (PL x)) a b)ᴴ)
          ((withReaders PSig).input (Fin.castAdd _ ((physRoles T R).coupon k))) m' a c = 0 := by
  by_cases hp : RoleParity (physRoleOf T R ((physRoles T R).coupon k))
  · rw [physFam_coupon_gauge T R F Pp gg gR hgR hzero rdF k hp z r a c, shapeAt_gauge Pp gg PL Hi]
    exact conj_right_zero _ _ (gg.U_unitary _ a c).1 _ _
      (relation_listCast_right_zero Pp.fibre PL Hi m' _ _ _ (fun b c => hrel hp b c) a c)
  · rw [physFam_coupon_zero T R F Pp gg gR hgR hzero rdF k hp z r a c, Matrix.zero_mul]

include hzero in
/-- **A coupon map vanishing before an operator at a position vanishes so in a gauge at every atom of the coupon**,
the operator conjugated by the unitaries of the letters. -/
theorem physFam_left_zero_gauge (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (Ho : ∀ x : Fin (physTables T R).letters, ∀ a b : J₀,
      Matrix (Rg.Idx (.letter (PL x)) a b) (Rg.Idx (.letter (PL x)) a b) ℂ) (m : ℕ)
    (hrel : ∀ (h : RoleParity (physRoleOf T R ((physRoles T R).coupon k))) (a c : J₀),
      shapeAt Pp.fibre PL Ho ((PSig).output ((physRoles T R).coupon k)) m a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c = 0)
    (z : List (Fin D)) (r : TagRefs) (a c : J₀) :
    shapeAt (Pp.gauge gg).fibre PL (fun x a b => gg.U (.letter (PL x)) a b * Ho x a b * (gg.U (.letter (PL x)) a b)ᴴ)
        ((withReaders PSig).output (Fin.castAdd _ ((physRoles T R).coupon k))) m a c *
      physFam T R F gR hgR (Pp.gauge gg).fibre rdF z (Fin.castAdd _ ((physRoles T R).coupon k), r) a c = 0 := by
  by_cases hp : RoleParity (physRoleOf T R ((physRoles T R).coupon k))
  · rw [physFam_coupon_gauge T R F Pp gg gR hgR hzero rdF k hp z r a c, shapeAt_gauge Pp gg PL Ho]
    exact conj_left_zero _ _ (gg.U_unitary _ a c).1 _ _
      (relation_listCast_left_zero Pp.fibre PL Ho m _ _ _ (fun b c => hrel hp b c) a c)
  · rw [physFam_coupon_zero T R F Pp gg gR hgR hzero rdF k hp z r a c, Matrix.mul_zero]

include H hzero in
/-- **The configured blocks of the copy and of the counit of the physical record tables keep their grade laws in the
gauge** (Lemma 17.27), the projectors of the tags being the projectors of the gauge, when the fibre of the coupon map
of the copy vanishes between the grade readers at positions off the law of the copy (`hGRcopy`) and that of the counit
after the grade readers of the grades other than the unit (`hGRcounit`). -/
theorem physGuardLaws_gauge
    (hGRcopy : ∀ (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy))) (g g₁ g₂ : Gl) (a c : J₀),
      g ≠ g₂ * g₁ →
      shapeAt Pp.fibre PL (fun x => tagGradeSum Tf grOf (PL x) g₁) ((PSig).output ((physRoles T R).coupon .copy)) 0
          a c *
          shapeAt Pp.fibre PL (fun x => tagGradeSum Tf grOf (PL x) g₂) ((PSig).output ((physRoles T R).coupon .copy))
            1 a c *
          Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => tagGradeSum Tf grOf (PL x) g) ((PSig).input ((physRoles T R).coupon .copy)) 0
          a c = 0)
    (hGRcounit : ∀ (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .counit))) (g : Gl) (a c : J₀), g ≠ 1 →
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => tagGradeSum Tf grOf (PL x) g) ((PSig).input ((physRoles T R).coupon .counit))
          0 a c = 0) :
    GuardLaws (physRoles T R) (physRoleOf T R) tagTr lineR PPt PPt PFam :=
  guardLaws_of_gradeBlocks (physRoles T R) (physRoleOf T R) tagTr lineR PPt PPt PFam PGK PGB
    (physRoles_roleOf_coupon T R) (gaugeGK_diag (physRoles T R) trXL Pp gg (physLetterT T R) grOf fam)
    (gaugeGK_letterCol (physRoles T R) tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx H)
    (gaugePt_mul_gaugeGK (physRoles T R) tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx ptX H)
    (gaugeGK_mul_gaugePt (physRoles T R) tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx ptX H)
    (gaugeGK_mul_gaugePt (physRoles T R) tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx ptX H)
    (fun g g₁ g₂ hg z a c => physFam_sandwich_zero_gauge T R F Pp gg gR hgR hzero rdF .copy
      (fun x a b => tagGradeSum Tf grOf (PL x) g₁ a b) (fun x a b => tagGradeSum Tf grOf (PL x) g₂ a b)
      (fun x a b => tagGradeSum Tf grOf (PL x) g a b) 0 1 0 (fun h a c => hGRcopy h g g₁ g₂ a c hg) z refs₀ a c)
    (fun g hg z a c => physFam_right_zero_gauge T R F Pp gg gR hgR hzero rdF .counit
      (fun x a b => tagGradeSum Tf grOf (PL x) g a b) 0 (fun h a c => hGRcounit h g a c hg) z refs₀ a c)

include H hzero in
/-- **The output strands of a nonzero entry of the root of the physical record tables sit at the unit grade** in the
gauge Lemma 17.27, in frames whose grades are those of the gauge (`hFr`), when the fibre of the coupon map of the
root vanishes before the grade readers of the grades other than the unit (`hGRroot`). -/
theorem physRoot_gauge {n : ℕ} {sd : ℕ} [NeZero sd] (crd : Gl × Fin n ↪ Fin sd)
    (Fr : GradedFramesOn PΦ (someL (physLetterT T R)) Gl n (sOf (physRoles T R)))
    (tup : ∀ x (l l' : J₀), (Pp.gauge gg).fibre.Idx (.letter (someL (physLetterT T R) x)) l l' →
      Fin (sOf (physRoles T R) x) → Fin n)
    (hFr : Fr.gr = gaugeGr (physRoles T R) trXL Pp gg (physLetterT T R) grOf fam)
    (hGRroot : ∀ (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .root))) (g : Gl) (a c : J₀), g ≠ 1 →
      shapeAt Pp.fibre PL (fun x => tagGradeSum Tf grOf (PL x) g) ((PSig).output ((physRoles T R).coupon .root)) 0
          a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c = 0) :
    ∀ (l : J₀) o i, rootBlk (physRoles T R) PFam l o i ≠ 0 → ∀ c ∈ tupStrands crd Fr tup o, ∃ j, c = crd (1, j) :=
  root_unit_of_gradeBlocks (physRoles T R) PFam PGK PGB crd Fr tup
    (gaugeGK_diag (physRoles T R) trXL Pp gg (physLetterT T R) grOf fam)
    (fun t => by rw [hFr]; exact gaugeGK_grT (physRoles T R) trXL Pp gg (physLetterT T R) grOf fam _ t)
    (gaugeGK_letterCol (physRoles T R) tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx H)
    (fun g hg a c => physFam_left_zero_gauge T R F Pp gg gR hgR hzero rdF .root
      (fun x a b => tagGradeSum Tf grOf (PL x) g a b) 0 (fun h a c => hGRroot h g a c hg) [] refs₀ a c)

end GradeLaws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
