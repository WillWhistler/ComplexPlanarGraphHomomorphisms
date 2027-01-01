module

public import SymPlGH.Evaluation.Ordinary.Record.PhysGradeLegs

/-!
# The configured fibre family of the physical record tables reads the tags at the positions of the references

Lemma 17.27 (the readers at the tags of the
references), Section 17.

The reader projectors at a tuple of tags read the tag at a position only (`physPj_congr`), so the projectors of the
reader layers of an atom (`portProj_physPj_congr`), the fibre family of the atoms (`physFam_congr`) and the configured
family (`cfgFamily_physPj_congr`) at two atoms of one coupon or reader and two tuples of tags agree when the tags at the
positions of their references do (`RefTagsAgree`). Two references with one configuration at a tuple of tags read the
same tags (`refTagsAgree_of_refConfig`), and so do two tuples agreeing at the positions of one reference
(`refTagsAgree_of_refPos`).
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

namespace Ribbon

/-- **Two references read the same tags at two tuples** at the three positions of each. -/
def RefTagsAgree {D k k' : ℕ} [NeZero D] (z : Fin k → Fin D) (z' : Fin k' → Fin D) (r r' : TagRefs) : Prop :=
  ∀ j, (List.ofFn z).getD (refIdxTag r j) 0 = (List.ofFn z').getD (refIdxTag r' j) 0

/-- References with the same configuration read the same tags. -/
theorem refTagsAgree_of_refConfig {D k : ℕ} [NeZero D] (z : Fin k → Fin D) (r r' : TagRefs)
    (h : refConfig (List.ofFn z, List.ofFn z) r = refConfig (List.ofFn z, List.ofFn z) r') :
    RefTagsAgree z z r r' := by
  obtain ⟨⟨b₀, p₀⟩, ⟨b₁, p₁⟩, ⟨b₂, p₂⟩⟩ := r
  obtain ⟨⟨b₀', p₀'⟩, ⟨b₁', p₁'⟩, ⟨b₂', p₂'⟩⟩ := r'
  simp only [refConfig, refTag, Prod.mk.injEq, ite_self] at h
  obtain ⟨h0, h1, h2⟩ := h
  intro j
  rcases j with _ | _ | j
  · exact h0
  · exact h1
  · exact h2

/-- References read the same tags at configurations agreeing at their positions. -/
theorem refTagsAgree_of_refPos {D k : ℕ} [NeZero D] (z z' : Fin k → Fin D) (r : TagRefs)
    (h : ∀ p ∈ [r.1.2, r.2.1.2, r.2.2.2], (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) :
    RefTagsAgree z z' r r := by
  intro j
  rcases j with _ | _ | j
  · exact h _ (by simp [refIdxTag])
  · exact h _ (by simp [refIdxTag])
  · exact h _ (by simp [refIdxTag])

section Legs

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
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := F) (RQℓ x))
  {D : ℕ} [NeZero D] (e : Fin D ≃ Fin Dp)

/-- **The reader projector at a tuple of tags reads the tag at its position only.** -/
theorem physPj_congr {k k' : ℕ} (z : Fin k → Fin D) (z' : Fin k' → Fin D) (x : Fin (physTables T R).letters)
    (t t' : ℕ) (h : (List.ofFn z).getD t 0 = (List.ofFn z').getD t' 0) :
    physPj T R F Φ C RQℓ hRQℓ e z x t = physPj T R F Φ C RQℓ hRQℓ e z' x t' := by
  have hp : (tagPointAt (CompiledLetter Lf.period) e z fun _ : Fin 1 => t) =
      tagPointAt (CompiledLetter Lf.period) e z' fun _ : Fin 1 => t' := by
    unfold tagPointAt
    congr 1
    funext i
    rw [h]
  unfold physPj
  rw [hp]

/-- **The projectors of a list of reader layers read the tags at their positions only.** -/
theorem portProj_physPj_congr {k k' : ℕ} (z : Fin k → Fin D) (z' : Fin k' → Fin D)
    (Ls : List (Layer Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))) :
    ∀ (tg tg' : ℕ → ℕ), (∀ m, (List.ofFn z).getD (tg m) 0 = (List.ofFn z').getD (tg' m) 0) →
      portProj (physPj T R F Φ C RQℓ hRQℓ e z) Ls tg = portProj (physPj T R F Φ C RQℓ hRQℓ e z') Ls tg' := by
  induction Ls with
  | nil => intro _ _ _; simp only [portProj]
  | cons ℓ Ls ih =>
    intro tg tg' h
    have e1 : projAt (physPj T R F Φ C RQℓ hRQℓ e z) (tg 0) = projAt (physPj T R F Φ C RQℓ hRQℓ e z') (tg' 0) :=
      funext fun x => physPj_congr T R F Φ C RQℓ hRQℓ e z z' x _ _ (h 0)
    simp only [portProj]
    exact congrArg₂ (· * ·) (congrArg (PosFam.single ℓ.pos) e1)
      (ih (fun m => tg (m + 1)) (fun m => tg' (m + 1)) fun m => h (m + 1))

/-- **The configured family at two atoms of one coupon or reader reads the tags at the positions of the references**:
it agrees at two tuples of tags whose tags at the references agree, when the fibre families do. -/
theorem cfgFamily_physPj_congr {k k' : ℕ} (z : Fin k → Fin D) (z' : Fin k' → Fin D)
    (Ψ Ψ' : ∀ a : RefAtom (withReaders (physTables T R).signature), ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL (physLetterT T R)) ((withReaders (physTables T R).signature).output a.1)) b c)
        (Φ.Idx (ofList (someL (physLetterT T R)) ((withReaders (physTables T R).signature).input a.1)) b c) ℂ)
    (i : Fin (withReaders (physTables T R).signature).coupons) (r r' : TagRefs) (hr : RefTagsAgree z z' r r')
    (hΨ : Ψ (i, r) = Ψ' (i, r')) :
    cfgFamily (physRoles T R) (physRoleOf T R) Φ (someL (physLetterT T R)) (physPj T R F Φ C RQℓ hRQℓ e z)
        (physPj T R F Φ C RQℓ hRQℓ e z) Ψ (i, r) =
      cfgFamily (physRoles T R) (physRoleOf T R) Φ (someL (physLetterT T R)) (physPj T R F Φ C RQℓ hRQℓ e z')
        (physPj T R F Φ C RQℓ hRQℓ e z') Ψ' (i, r') := by
  have hin : inProj (physRoleOf T R) Φ (someL (physLetterT T R)) (physPj T R F Φ C RQℓ hRQℓ e z)
      (physPj T R F Φ C RQℓ hRQℓ e z) (i, r) =
      inProj (physRoleOf T R) Φ (someL (physLetterT T R)) (physPj T R F Φ C RQℓ hRQℓ e z')
        (physPj T R F Φ C RQℓ hRQℓ e z') (i, r') := by
    cases i using Fin.addCases with
    | left c =>
      simp only [inProj, Fin.addCases_left, roleProj_self]
      split_ifs
      · exact portProj_physPj_congr T R F Φ C RQℓ hRQℓ e z z' _ _ _ hr
      · exact portProj_physPj_congr T R F Φ C RQℓ hRQℓ e z z' _ _ _ hr
      · rfl
    | right _ =>
      simp only [inProj, Fin.addCases_right]
  have hout : outProj (physRoles T R) (physRoleOf T R) Φ (someL (physLetterT T R))
      (physPj T R F Φ C RQℓ hRQℓ e z) (physPj T R F Φ C RQℓ hRQℓ e z) (i, r) =
      outProj (physRoles T R) (physRoleOf T R) Φ (someL (physLetterT T R)) (physPj T R F Φ C RQℓ hRQℓ e z')
        (physPj T R F Φ C RQℓ hRQℓ e z') (i, r') := by
    cases i using Fin.addCases with
    | left c =>
      simp only [outProj, Fin.addCases_left, roleProj_self]
      split_ifs
      · exact portProj_physPj_congr T R F Φ C RQℓ hRQℓ e z z' _ _ _ fun m => hr _
      · rfl
    | right _ =>
      simp only [outProj, Fin.addCases_right]
  unfold cfgFamily projFamily
  rw [hin, hout, hΨ]

end Legs

section Fam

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
  (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := F) (gR c h))
  (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := F) (0 : Mat F.dim X Y))
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {D : ℕ} [NeZero D]
  (rdF : ∀ x : Fin (physTables T R).letters, Fin D → ∀ b c : J₀,
    Matrix (Φ.Idx (.letter (someL (physLetterT T R) x)) b c) (Φ.Idx (.letter (someL (physLetterT T R) x)) b c) ℂ)

include hzero in
/-- **The fibre family of the atoms reads the tags at the positions of the references.** -/
theorem physFam_congr {k k' : ℕ} (z : Fin k → Fin D) (z' : Fin k' → Fin D)
    (i : Fin (withReaders (physTables T R).signature).coupons) (r r' : TagRefs) (hr : RefTagsAgree z z' r r') :
    physFam T R F gR hgR Φ rdF (List.ofFn z) (i, r) = physFam T R F gR hgR Φ rdF (List.ofFn z') (i, r') := by
  cases i using Fin.addCases with
  | left c =>
    funext b d
    rw [physFam_coupon T R F gR hgR Φ rdF hzero _ c r b d, physFam_coupon T R F gR hgR Φ rdF hzero _ c r' b d]
    rfl
  | right x =>
    have h0 : (List.ofFn z).getD r.1.2 0 = (List.ofFn z').getD r'.1.2 0 := hr 0
    rw [physFam, physFam, atomFamOf_reader, atomFamOf_reader]
    simp only [h0]

end Fam

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
