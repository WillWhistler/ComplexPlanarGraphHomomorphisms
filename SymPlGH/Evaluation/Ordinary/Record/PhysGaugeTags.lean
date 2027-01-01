module

public import SymPlGH.Evaluation.Ordinary.Record.PhysReaderLegs
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GaugeTags
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CodeGauge

/-!
# The reader projectors of the physical record tables in a gauge

See Lemma 17.27. Let the code fibre of the gauged fibre be the gauged code fibre
(`CodeFibre.gauge`), so the components of a map with a code leg are conjugated by the gauge (`codeCompOf_gauge`). When
the components of the controlled projector of every sort letter other than a typed `X` at the opened point of a tag are
the tag families of the gauge data at the tag index (`h_rq`), the reader projectors of the controlled projectors are the
projectors of the tags of the gauge (`physPj_gauge`), the projector of a typed `X` being its reader projector at the tag
(`physPtX`, which reads only the tag, `physPj_tag`). The families of the readers taken from the controlled projectors
are the gauged families of the tags (`physRdF_gauge`). When the components of the controlled projector of a typed `X`
vanish off the step of the left label by the tag (`hRQX`), so do the families of its readers (`physRdF_odd`), and its
reader projectors are supported on coordinates whose labels step by the tag (`physPtX_supp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter)
open SymPlGH.OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

section Kron

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → Lt)

/-- **A nonzero entry of the Kronecker operator of a family on a one-letter word** sits at coordinates whose labels
carry a nonzero block of the family. -/
theorem readerKron_ne_zero (x : Fin n) (M : ∀ a c : J₀, Matrix (Φ.Idx (ofList σ [x]) a c) (Φ.Idx (ofList σ [x]) a c) ℂ)
    (s s' : Fin (pdim Φ σ x)) (h : readerKron Φ σ x M s s' ≠ 0) :
    ∃ a c : J₀, coordLabels Φ σ x s = (a, c) ∧ coordLabels Φ σ x s' = (a, c) ∧ M a c ≠ 0 := by
  simp only [readerKron, kronTot, Matrix.sum_apply] at h
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  refine ⟨a, c, ?_, ?_, fun h0 => hc (by rw [h0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply])⟩
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hc
    obtain ⟨y', -, hy'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hy')
    exact coordLabels_of_kronAt_one_ne Φ σ (s := (s, ())) (left_ne_zero_of_mul hy)
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hc
    obtain ⟨y', -, hy'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    exact coordLabels_of_kronAt_one_ne Φ σ (s := (s', ())) (star_ne_zero.mp (right_ne_zero_of_mul hy'))

end Kron

namespace Ribbon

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
  {Dp : ℕ} (C₀ : CodeFibre Pp.fibre Dp)
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := F) (RQℓ x))
  {D : ℕ} [NeZero D] (e : Fin D ≃ Fin Dp)

/-- **The projector of a typed letter in the gauge**: the reader projector of its controlled projector at a tag. -/
def physPtX (x : Fin (physTables T R).letters) (v : Fin D) :
    Matrix (Fin (pdim (Pp.gauge gg).fibre (someL (physLetterT T R)) x))
      (Fin (pdim (Pp.gauge gg).fibre (someL (physLetterT T R)) x)) ℂ :=
  physPj T R F (Pp.gauge gg).fibre (CodeFibre.gauge Pp gg C₀) RQℓ hRQℓ e (fun _ : Fin 1 => v) x 0

/-- The component of the controlled projector of a letter on its one-letter word at the point of a tag is the component
on the word of the letter, read on the one-letter word. -/
theorem physQc_eq (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (C : CodeFibre Φ Dp)
    (x : Fin (physTables T R).letters) (j : PIdx Dp (kWord (ι := CompiledLetter Lf.period) 1)) (b c : J₀) :
    physQc T R F Φ C RQℓ hRQℓ x j b c = listEndFib Φ b c (codeCompOf C ⟨RQℓ x, (hRQℓ x).mem⟩ b c j.1) :=
  codeCompOf_comp (C := C) ⟨RQℓ x, (hRQℓ x).mem⟩ ⟨_, mem_unitR' _⟩ ⟨_, mem_unitR_symm _⟩ b c j.1

/-- **The reader projectors read only the tag at their position.** -/
theorem physPj_tag (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (C : CodeFibre Φ Dp) {k : ℕ}
    (z : Fin k → Fin D) (x : Fin (physTables T R).letters) (t : ℕ) :
    physPj T R F Φ C RQℓ hRQℓ e z x t =
      physPj T R F Φ C RQℓ hRQℓ e (fun _ : Fin 1 => (List.ofFn z).getD t 0) x 0 := by
  classical
  by_cases hx : IsSortT (physRoles T R) x
  · rw [phys_h_pj T R F Φ C RQℓ hRQℓ e z x t hx, phys_h_pj T R F Φ C RQℓ hRQℓ e _ x 0 hx]
    congr 1
  · simp only [physPj, hx, ↓reduceIte]

variable {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl) [MulAction Gl J₀]
  (lineR : LineLetter Lf.period → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → Gl)
  {Gy : PLetter Lf.period → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b, Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ)
  {M : PLetter Lf.period → ℕ} (grOf : ∀ y, Gy y → Gl) (tagged : PLetter Lf.period → Prop)
  (fam : ∀ y (l l' : J₀), Rg.Idx (.letter y) l l' → Gy y)
  (mult : ∀ y (l l' : J₀), Rg.Idx (.letter y) l l' → Fin (M y))
  (tagIx : ∀ x : Fin (physTables T R).letters, Fin D → Gy (someL (physLetterT T R) x))

omit [DecidableEq Gl] in
/-- **The reader projectors of the controlled projectors are the projectors of the tags of the gauge** (Lemma 17.27):
when the components of the controlled projector of every sort letter other than a typed `X` at the opened point of a
tag are the tag families of the gauge data at the tag index (`h_rq`); the projector of a typed `X` is its reader
projector at the tag (`physPtX`). -/
theorem physPj_gauge (H : GaugeTags (physRoles T R) tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult
      tagIx)
    (h_rq : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT (physRoles T R) x →
      (∀ o, (physRoles T R).letter (.odd o) ≠ x) →
      codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) = Tf (someL (physLetterT T R) x) (tagIx x v) b c)
    {k : ℕ} (z : Fin k → Fin D) :
    physPj T R F (Pp.gauge gg).fibre (CodeFibre.gauge Pp gg C₀) RQℓ hRQℓ e z =
      ptAt (Pp.gauge gg).fibre (someL (physLetterT T R))
        (gaugePt (physRoles T R) Pp gg (physLetterT T R) fam tagIx (physPtX T R F Pp gg C₀ RQℓ hRQℓ e))
        (List.ofFn z) := by
  classical
  funext x t
  show _ = gaugePt (physRoles T R) Pp gg (physLetterT T R) fam tagIx (physPtX T R F Pp gg C₀ RQℓ hRQℓ e) x
    ((List.ofFn z).getD t 0)
  set v := (List.ofFn z).getD t 0
  by_cases hx : IsSortT (physRoles T R) x
  · by_cases hX : ∃ o, (physRoles T R).letter (.odd o) = x
    · obtain ⟨o, rfl⟩ := hX
      rw [gaugePt_odd, physPj_tag]
      rfl
    · push Not at hX
      rw [phys_h_pj T R F _ _ RQℓ hRQℓ e z x t hx,
        ← readerKron_gaugeRd (physRoles T R) tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx
          (physPtX T R F Pp gg C₀ RQℓ hRQℓ e) H x hx hX v]
      congr 1
      funext b c
      rw [physQc_eq, tagPointAt_one_fst, codeCompOf_gauge, h_rq x v b c hx hX]
      rfl
  · have hX : ∀ o, (physRoles T R).letter (.odd o) ≠ x := fun o h => hx (h ▸ isSortT_odd _ o)
    rw [gaugePt_of_ne (physRoles T R) Pp gg (physLetterT T R) fam tagIx _ hX v]
    simp only [physPj, hx, ↓reduceIte, diagonal_one]

omit [NeZero D] [DecidableEq Gl] [MulAction Gl J₀] [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)] in
/-- **The families of the readers taken from the controlled projectors are the gauged families of the tags** on the
sort letters other than a typed `X` (`hrdA`). -/
theorem physRdF_gauge
    (h_rq : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT (physRoles T R) x →
      (∀ o, (physRoles T R).letter (.odd o) ≠ x) →
      codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) = Tf (someL (physLetterT T R) x) (tagIx x v) b c)
    (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀) (hx : IsSortT (physRoles T R) x)
    (hX : ∀ o, (physRoles T R).letter (.odd o) ≠ x) :
    codeCompOf (CodeFibre.gauge Pp gg C₀) ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) =
      gaugeRd gg (physLetterT T R) Tf tagIx x v b c := by
  rw [codeCompOf_gauge, h_rq x v b c hx hX]
  rfl

omit [NeZero D] [DecidableEq Gl] in
/-- **The families of the readers of a typed `X` vanish off the step of the label by the tag** (`hrdX`) when the
components of its controlled projector do. -/
theorem physRdF_odd
    (hRQX : ∀ (o : Bool) (v : Fin D) (b c : J₀), c ≠ tagTr v • b →
      codeCompOf C₀ ⟨RQℓ ((physRoles T R).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) = 0)
    (o : Bool) (v : Fin D) (l c : J₀) (hc : c ≠ tagTr v • l) :
    codeCompOf (CodeFibre.gauge Pp gg C₀) ⟨RQℓ ((physRoles T R).letter (.odd o)), (hRQℓ _).mem⟩ l c (e v) = 0 := by
  rw [codeCompOf_gauge, hRQX o v l c hc, Matrix.mul_zero, Matrix.zero_mul]

omit [DecidableEq Gl] in
/-- **The projector of a typed `X` at a tag is supported on coordinates whose labels step by the tag** (`hptX`) when
the components of its controlled projector vanish off the step. -/
theorem physPtX_supp
    (hRQX : ∀ (o : Bool) (v : Fin D) (b c : J₀), c ≠ tagTr v • b →
      codeCompOf C₀ ⟨RQℓ ((physRoles T R).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) = 0)
    (o : Bool) (v : Fin D)
    (s : Fin (pdim (Pp.gauge gg).fibre (someL (physLetterT T R)) ((physRoles T R).letter (.odd o))))
    (hs : InSupp (physPtX T R F Pp gg C₀ RQℓ hRQℓ e ((physRoles T R).letter (.odd o)) v) s) :
    (coordLabels (Pp.gauge gg).fibre (someL (physLetterT T R)) ((physRoles T R).letter (.odd o)) s).2 =
      tagTr v • (coordLabels (Pp.gauge gg).fibre (someL (physLetterT T R)) ((physRoles T R).letter (.odd o)) s).1 := by
  have hx := isSortT_odd (physRoles T R) o
  have key : ∀ s s', physPtX T R F Pp gg C₀ RQℓ hRQℓ e ((physRoles T R).letter (.odd o)) v s s' ≠ 0 →
      (coordLabels (Pp.gauge gg).fibre (someL (physLetterT T R)) ((physRoles T R).letter (.odd o)) s).2 =
        tagTr v • (coordLabels (Pp.gauge gg).fibre (someL (physLetterT T R)) ((physRoles T R).letter (.odd o)) s).1 ∧
      (coordLabels (Pp.gauge gg).fibre (someL (physLetterT T R)) ((physRoles T R).letter (.odd o)) s').2 =
        tagTr v • (coordLabels (Pp.gauge gg).fibre (someL (physLetterT T R)) ((physRoles T R).letter (.odd o)) s').1 :=
    fun s s' h => by
      simp only [physPtX] at h
      rw [phys_h_pj T R F _ _ RQℓ hRQℓ e _ _ 0 hx] at h
      obtain ⟨a, c, hs1, hs2, hM⟩ := readerKron_ne_zero _ _ _ _ s s' h
      have hc : c = tagTr v • a := by
        by_contra hne
        apply hM
        rw [physQc_eq, tagPointAt_one_fst]
        show listEndFib _ a c (codeCompOf (CodeFibre.gauge Pp gg C₀) ⟨RQℓ _, (hRQℓ _).mem⟩ a c (e v)) = 0
        rw [physRdF_odd T R F Pp gg C₀ RQℓ hRQℓ e tagTr hRQX o v a c hne]
        simp only [listEndFib, Matrix.mul_zero, Matrix.zero_mul]
      rw [hs1, hs2]
      exact ⟨hc, hc⟩
  obtain ⟨s', h | h⟩ := hs
  · exact (key s s' h).1
  · exact (key s' s h).2

end Gauge

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
