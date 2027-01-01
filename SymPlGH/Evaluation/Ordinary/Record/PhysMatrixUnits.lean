module

public import SymPlGH.Evaluation.Ordinary.Record.PhysReaderTags
public import SymPlGH.Evaluation.Ordinary.Record.RecordAvgIdentity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeShape
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Q.Notation

/-!
# The matrix units at the coupon families of the physical record tables in a gauge

See Lemma 17.27.

Operators at positions commuting with a family of fibre maps, or acting alike on it or after it, do so with the family
carried along equalities of the words (`relation_listCast_comm`, `relation_listCast_out`, `relation_listCast_in`). At
the atom of a coupon of correct parity the fibre family of the physical record tables is the fibre of the coupon map
carried to the words of the atom, zero at a coupon of wrong parity. So when the fibres of the coupon map of a role
commute with operators at positions, or the operators act alike on them or after them, the fibre family at every atom
of the coupon in a gauge does so with the operators conjugated by the unitaries of the letters (`physFam_comm_gauge`,
`physFam_out_gauge`, `physFam_in_gauge`).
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

section Cast

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  (Ho Hi : ∀ x : Fin n, ∀ a b : J₀, Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ) (m m' : ℕ)

/-- **Operators at positions commuting with a family of fibre maps commute with it carried along equalities of the
words.** -/
theorem relation_listCast_comm {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (Fm : ∀ b c : J₀, Matrix (Φ.Idx (ofList σ v) b c) (Φ.Idx (ofList σ u) b c) ℂ)
    (b c : J₀) (h : shapeAt Φ σ Ho v m b c * Fm b c = Fm b c * shapeAt Φ σ Hi u m' b c) :
    shapeAt Φ σ Ho v' m b c *
        listCast (X := fun u v => ∀ b c : J₀, Matrix (Φ.Idx (ofList σ v) b c) (Φ.Idx (ofList σ u) b c) ℂ) hu hv Fm
          b c =
      listCast (X := fun u v => ∀ b c : J₀, Matrix (Φ.Idx (ofList σ v) b c) (Φ.Idx (ofList σ u) b c) ℂ) hu hv Fm b c *
        shapeAt Φ σ Hi u' m' b c := by
  subst hu hv
  exact h

/-- **Two operators at positions acting alike on a family of fibre maps act alike on it carried along equalities of
the words.** -/
theorem relation_listCast_out {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (Fm : ∀ b c : J₀, Matrix (Φ.Idx (ofList σ v) b c) (Φ.Idx (ofList σ u) b c) ℂ)
    (b c : J₀) (h : shapeAt Φ σ Ho v m b c * Fm b c = shapeAt Φ σ Hi v m' b c * Fm b c) :
    shapeAt Φ σ Ho v' m b c *
        listCast (X := fun u v => ∀ b c : J₀, Matrix (Φ.Idx (ofList σ v) b c) (Φ.Idx (ofList σ u) b c) ℂ) hu hv Fm
          b c =
      shapeAt Φ σ Hi v' m' b c *
        listCast (X := fun u v => ∀ b c : J₀, Matrix (Φ.Idx (ofList σ v) b c) (Φ.Idx (ofList σ u) b c) ℂ) hu hv Fm
          b c := by
  subst hu hv
  exact h

/-- **Two operators at positions acting alike after a family of fibre maps act alike after it carried along
equalities of the words.** -/
theorem relation_listCast_in {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (Fm : ∀ b c : J₀, Matrix (Φ.Idx (ofList σ v) b c) (Φ.Idx (ofList σ u) b c) ℂ)
    (b c : J₀) (h : Fm b c * shapeAt Φ σ Ho u m b c = Fm b c * shapeAt Φ σ Hi u m' b c) :
    listCast (X := fun u v => ∀ b c : J₀, Matrix (Φ.Idx (ofList σ v) b c) (Φ.Idx (ofList σ u) b c) ℂ) hu hv Fm b c *
        shapeAt Φ σ Ho u' m b c =
      listCast (X := fun u v => ∀ b c : J₀, Matrix (Φ.Idx (ofList σ v) b c) (Φ.Idx (ofList σ u) b c) ℂ) hu hv Fm b c *
        shapeAt Φ σ Hi u' m' b c := by
  subst hu hv
  exact h

end Cast

section PhysUnits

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
  (Ho Hi : ∀ x : Fin (physTables T R).letters, ∀ a b : J₀,
    Matrix (Rg.Idx (.letter (someL (physLetterT T R) x)) a b) (Rg.Idx (.letter (someL (physLetterT T R) x)) a b) ℂ)
  (m m' : ℕ)

open scoped Notation.PCoup Notation.PSig SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q

/-- The fibre of a vanishing generated map vanishes. -/
theorem map_zero_of_eq {X Y : Word (PLetter Lf.period)} {A : Mat F.dim X Y} (hA : A ∈ F.homSpan X Y) (h : A = 0)
    (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (a c : J₀) : Φ.map ⟨A, hA⟩ a c = 0 := by
  have e : (⟨A, hA⟩ : F.homSpan X Y) = (0 : ℂ) • ⟨A, hA⟩ := Subtype.ext (by
    show A = (0 : ℂ) • A
    rw [zero_smul, h])
  rw [e, Φ.map_smul, zero_smul]

include hzero in
/-- **The fibre family at the atom of a coupon in a gauge**: the fibre of the coupon map carried to the words of the
atom, conjugated by the unitaries of the words, at a coupon of correct parity. -/
theorem physFam_coupon_gauge (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (h : RoleParity (physRoleOf T R (PCoup k))) (z : List (Fin D)) (r : TagRefs) (a c : J₀) :
    physFam T R F gR hgR (Pp.gauge gg).fibre rdF z (Fin.castAdd _ (PCoup k), r) a c =
      gg.U (ofList PL ((withReaders PSig).output (Fin.castAdd _ (PCoup k)))) a c *
        listCast
          (X := fun u v => ∀ b c : J₀, Matrix (Pp.fibre.Idx (ofList PL v) b c) (Pp.fibre.Idx (ofList PL u) b c) ℂ)
          (withReaders_input_coupon PSig (PCoup k)).symm (withReaders_output_coupon PSig (PCoup k)).symm
          (fun b c => Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ b c) a c *
        (gg.U (ofList PL ((withReaders PSig).input (Fin.castAdd _ (PCoup k)))) a c)ᴴ := by
  rw [physFam_coupon T R F gR hgR (Pp.gauge gg).fibre rdF hzero z _ r a c]
  have e : (⟨physGC T R F gR (Fin.castAdd _ (PCoup k), r), (phys_hg_c T R F gR hgR hzero _).mem⟩ :
      F.homSpan _ _) = ⟨listCast (X := fun u v => Mat F.dim (ofList PL u) (ofList PL v))
        (withReaders_input_coupon PSig (PCoup k)).symm (withReaders_output_coupon PSig (PCoup k)).symm (gR _ h),
        listCast_coupon_mem (physLetterT T R) _ _ (hgR _ h).mem⟩ :=
    Subtype.ext (couponAtomMap_coupon (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) gR _ h r)
  rw [e]
  show gg.U _ a c * Pp.fibre.map _ a c * (gg.U _ a c)ᴴ = _
  rw [map_listCast_words Pp.fibre PL _ _ (gR _ h) (hgR _ h).mem]

include hzero in
/-- At the atom of a coupon of wrong parity the fibre family vanishes. -/
theorem physFam_coupon_zero (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (h : ¬ RoleParity (physRoleOf T R (PCoup k))) (z : List (Fin D)) (r : TagRefs) (a c : J₀) :
    physFam T R F gR hgR (Pp.gauge gg).fibre rdF z (Fin.castAdd _ (PCoup k), r) a c = 0 := by
  rw [physFam_coupon T R F gR hgR (Pp.gauge gg).fibre rdF hzero z _ r a c]
  refine map_zero_of_eq F _ ?_ _ a c
  simp only [physGC, couponAtomMap, Fin.addCases_left]
  exact dite_eq_right h

include hzero in
/-- **Operators at positions commuting with the fibres of the coupon map of a role commute in a gauge with the fibre
family at every atom of the coupon**, after their conjugation by the unitaries of the letters. -/
theorem physFam_comm_gauge (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (z : List (Fin D)) (r : TagRefs) (a c : J₀) (hrel : ∀ h : RoleParity (physRoleOf T R (PCoup k)),
      shapeAt Pp.fibre PL Ho ((PSig).output (PCoup k)) m a c * Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c * shapeAt Pp.fibre PL Hi ((PSig).input (PCoup k)) m' a c) :
    shapeAt (Pp.gauge gg).fibre PL
        (fun x a b => gg.U (.letter (PL x)) a b * Ho x a b * (gg.U (.letter (PL x)) a b)ᴴ)
        ((withReaders PSig).output (Fin.castAdd _ (PCoup k))) m a c *
        physFam T R F gR hgR (Pp.gauge gg).fibre rdF z (Fin.castAdd _ (PCoup k), r) a c =
      physFam T R F gR hgR (Pp.gauge gg).fibre rdF z (Fin.castAdd _ (PCoup k), r) a c *
        shapeAt (Pp.gauge gg).fibre PL
          (fun x a b => gg.U (.letter (PL x)) a b * Hi x a b * (gg.U (.letter (PL x)) a b)ᴴ)
          ((withReaders PSig).input (Fin.castAdd _ (PCoup k))) m' a c := by
  by_cases hp : RoleParity (physRoleOf T R (PCoup k))
  · rw [physFam_coupon_gauge T R F Pp gg gR hgR hzero rdF k hp z r a c]
    exact shapeAt_comm_gauge Pp gg PL a c Ho Hi _ m m'
      (relation_listCast_comm Pp.fibre PL Ho Hi m m' _ _ _ a c (hrel hp))
  · rw [physFam_coupon_zero T R F Pp gg gR hgR hzero rdF k hp z r a c, Matrix.mul_zero, Matrix.zero_mul]

include hzero in
/-- **Two operators at positions acting alike on the fibres of the coupon map of a role act alike in a gauge on the
fibre family at every atom of the coupon**, after their conjugation by the unitaries of the letters. -/
theorem physFam_out_gauge (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (z : List (Fin D)) (r : TagRefs) (a c : J₀) (hrel : ∀ h : RoleParity (physRoleOf T R (PCoup k)),
      shapeAt Pp.fibre PL Ho ((PSig).output (PCoup k)) m a c * Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
        shapeAt Pp.fibre PL Hi ((PSig).output (PCoup k)) m' a c * Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c) :
    shapeAt (Pp.gauge gg).fibre PL
        (fun x a b => gg.U (.letter (PL x)) a b * Ho x a b * (gg.U (.letter (PL x)) a b)ᴴ)
        ((withReaders PSig).output (Fin.castAdd _ (PCoup k))) m a c *
        physFam T R F gR hgR (Pp.gauge gg).fibre rdF z (Fin.castAdd _ (PCoup k), r) a c =
      shapeAt (Pp.gauge gg).fibre PL
          (fun x a b => gg.U (.letter (PL x)) a b * Hi x a b * (gg.U (.letter (PL x)) a b)ᴴ)
          ((withReaders PSig).output (Fin.castAdd _ (PCoup k))) m' a c *
        physFam T R F gR hgR (Pp.gauge gg).fibre rdF z (Fin.castAdd _ (PCoup k), r) a c := by
  by_cases hp : RoleParity (physRoleOf T R (PCoup k))
  · rw [physFam_coupon_gauge T R F Pp gg gR hgR hzero rdF k hp z r a c]
    exact shapeAt_out_gauge Pp gg PL a c Ho Hi _ m m'
      (relation_listCast_out Pp.fibre PL Ho Hi m m' _ _ _ a c (hrel hp))
  · rw [physFam_coupon_zero T R F Pp gg gR hgR hzero rdF k hp z r a c, Matrix.mul_zero, Matrix.mul_zero]

include hzero in
/-- **Two operators at positions acting alike after the fibres of the coupon map of a role act alike in a gauge after
the fibre family at every atom of the coupon**, after their conjugation by the unitaries of the letters. -/
theorem physFam_in_gauge (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (z : List (Fin D)) (r : TagRefs) (a c : J₀) (hrel : ∀ h : RoleParity (physRoleOf T R (PCoup k)),
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c * shapeAt Pp.fibre PL Ho ((PSig).input (PCoup k)) m a c =
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c * shapeAt Pp.fibre PL Hi ((PSig).input (PCoup k)) m' a c) :
    physFam T R F gR hgR (Pp.gauge gg).fibre rdF z (Fin.castAdd _ (PCoup k), r) a c *
        shapeAt (Pp.gauge gg).fibre PL
          (fun x a b => gg.U (.letter (PL x)) a b * Ho x a b * (gg.U (.letter (PL x)) a b)ᴴ)
          ((withReaders PSig).input (Fin.castAdd _ (PCoup k))) m a c =
      physFam T R F gR hgR (Pp.gauge gg).fibre rdF z (Fin.castAdd _ (PCoup k), r) a c *
        shapeAt (Pp.gauge gg).fibre PL
          (fun x a b => gg.U (.letter (PL x)) a b * Hi x a b * (gg.U (.letter (PL x)) a b)ᴴ)
          ((withReaders PSig).input (Fin.castAdd _ (PCoup k))) m' a c := by
  by_cases hp : RoleParity (physRoleOf T R (PCoup k))
  · rw [physFam_coupon_gauge T R F Pp gg gR hgR hzero rdF k hp z r a c]
    exact shapeAt_in_gauge Pp gg PL a c Ho Hi _ m m'
      (relation_listCast_in Pp.fibre PL Ho Hi m m' _ _ _ a c (hrel hp))
  · rw [physFam_coupon_zero T R F Pp gg gR hgR hzero rdF k hp z r a c, Matrix.zero_mul, Matrix.zero_mul]

end PhysUnits

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
