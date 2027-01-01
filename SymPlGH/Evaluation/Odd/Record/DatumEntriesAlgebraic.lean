module

public import SymPlGH.Evaluation.Odd.Record.OldFrameRoot
public import SymPlGH.Evaluation.Odd.Record.FrameRoot
public import SymPlGH.Evaluation.Frames.FrameAlgebraic

/-!
# The entries of the record datum are algebraic (Theorem 15.20, the reading in a number field)

Theorem 15.20: the record datum is read in an exact field, which needs every entry
of the complex datum to be algebraic (`ComplexRecordData.exists_lift_covering`).

The entries lie in a subfield `S` of `ℂ` once every table of the datum does (`ComplexRecordData.entries_mem_of`). For
the datum on old letters rooted at `h` and read at `e`, with `S` closed under conjugation, it suffices that the frame
parts (the compressed product and unit, the slot action, the root and the reading), the coordinates of the
resolution, the slot idempotents, the passages of the carriers, the projections of the actions and the coupons, cups
and caps of the inputs lie in `S` (`oldFrameDatumAt_entries_mem`). The algebraic numbers are such a subfield
(`SymPlGH.FieldEntries.algebraicSubfield`):

* `ComplexRecordData.entries_algebraic_of`: the entries are algebraic once the product, unit, slot
  action, passages, readers, coupons, cups, caps, root and reading are.
* `expectReading_minimalRow_algebraic`: the reading `χ_e ∘ E` is algebraic when the product, the unit
  and `e` are; `resolvedData_entries_algebraic`: on a resolved frame with algebraic entries
  (`ResolvedFrame.Algebraic`, `ResolvedLetters.Algebraic`), with algebraic readers, coupons, cups,
  caps, root and `e`, every entry of the datum rooted at `h` and read at `e` is algebraic.
* `SlotResolution.resolvedFrame_algebraic`, `SlotResolution.sortPoints_algebraic`,
  `ofOld_resolvedLetters_algebraic`: the resolved frame, the points of the codes and the old letters of a slot
  resolution have algebraic entries over a code family with algebraic crossings and coordinates and carriers with
  algebraic passages.
* `oldFrameDatumAt_entries_algebraic`: for the datum on old letters rooted at `h` and read at `e`
  over a code family with algebraic crossings, a slot resolution with algebraic coordinates,
  carriers with algebraic passages, actions with algebraic projections, inputs with algebraic
  coupons, cups and caps, and algebraic `h`, `e`, every entry is algebraic.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.AlgEntries
open SymPlGH.FieldEntries (algebraicSubfield mem_algebraicSubfield starClosed_algebraicSubfield)

/-- The quotient of algebraic numbers is algebraic. -/
theorem alg_div {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) : IsAlgebraic ℚ (a / b) :=
  mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).div_mem (mem_algebraicClosure_iff.mpr ha)
    (mem_algebraicClosure_iff.mpr hb))

namespace ComplexRecordData

variable (C : ComplexRecordData)

/-- **The entries lie in a subfield** when every table of the datum does. -/
theorem entries_mem_of (S : Subfield ℂ) (hmul : ∀ i p, C.mul i p ∈ S) (hunit : ∀ i, C.unit i ∈ S)
    (hslot : ∀ g i j, C.slotAction g i j ∈ S) (hpass : ∀ a p p', C.passage a p p' ∈ S)
    (hreader : ∀ a i p p', C.reader a i p p' ∈ S) (hcoupon : ∀ c p p', C.coupon c p p' ∈ S)
    (hcup : ∀ a p p', C.cup a p p' ∈ S) (hcap : ∀ a p p', C.cap a p p' ∈ S) (hroot : ∀ i, C.root i ∈ S)
    (hreading : ∀ i, C.reading i ∈ S) : ∀ z ∈ C.entries, z ∈ S := by
  intro z hz
  simp only [entries, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
    true_and] at hz
  rcases hz with (((((((((⟨p, rfl⟩ | ⟨i, rfl⟩) | ⟨p, rfl⟩) | ⟨a, p, rfl⟩) | ⟨a, i, p, rfl⟩) |
    ⟨c, p, rfl⟩) | ⟨a, p, rfl⟩) | ⟨a, p, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact hmul _ _
  · exact hunit _
  · exact hslot _ _ _
  · exact hpass _ _ _
  · exact hreader _ _ _ _
  · exact hcoupon _ _ _
  · exact hcup _ _ _
  · exact hcap _ _ _
  · exact hroot _
  · exact hreading _

/-- **The entries are algebraic** when every table of the datum is (`entries_mem_of` at the algebraic numbers). -/
theorem entries_algebraic_of (hmul : ∀ i p, IsAlgebraic ℚ (C.mul i p)) (hunit : ∀ i, IsAlgebraic ℚ (C.unit i))
    (hslot : ∀ g i j, IsAlgebraic ℚ (C.slotAction g i j))
    (hpass : ∀ a p p', IsAlgebraic ℚ (C.passage a p p'))
    (hreader : ∀ a i p p', IsAlgebraic ℚ (C.reader a i p p'))
    (hcoupon : ∀ c p p', IsAlgebraic ℚ (C.coupon c p p'))
    (hcup : ∀ a p p', IsAlgebraic ℚ (C.cup a p p')) (hcap : ∀ a p p', IsAlgebraic ℚ (C.cap a p p'))
    (hroot : ∀ i, IsAlgebraic ℚ (C.root i)) (hreading : ∀ i, IsAlgebraic ℚ (C.reading i)) :
    ∀ z ∈ C.entries, IsAlgebraic ℚ z := fun z hz =>
  mem_algebraicSubfield.mp (C.entries_mem_of algebraicSubfield (fun i p => mem_algebraicSubfield.mpr (hmul i p))
    (fun i => mem_algebraicSubfield.mpr (hunit i)) (fun g i j => mem_algebraicSubfield.mpr (hslot g i j))
    (fun a p p' => mem_algebraicSubfield.mpr (hpass a p p'))
    (fun a i p p' => mem_algebraicSubfield.mpr (hreader a i p p'))
    (fun c p p' => mem_algebraicSubfield.mpr (hcoupon c p p'))
    (fun a p p' => mem_algebraicSubfield.mpr (hcup a p p')) (fun a p p' => mem_algebraicSubfield.mpr (hcap a p p'))
    (fun i => mem_algebraicSubfield.mpr (hroot i)) (fun i => mem_algebraicSubfield.mpr (hreading i)) z hz)

end ComplexRecordData

/-- **The opened reader of an action has its entries in a subfield** when the compressed product, the idempotents and
the projections of the action do. -/
theorem actionReader_mem (S : Subfield ℂ) {G Y X : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]
    [Fintype X] (m : Matrix G (G × G) ℂ) (h : X → G → ℂ) (ρ : X → Matrix Y Y ℂ) (hm : ∀ i ab, m i ab ∈ S)
    (hh : ∀ x s, h x s ∈ S) (hρ : ∀ x u v, ρ x u v ∈ S) : ∀ p q, actionReader m h ρ p q ∈ S := by
  intro p q
  rw [actionReader_apply]
  exact S.sum_mem fun x _ => S.mul_mem (S.sum_mem fun s _ => S.mul_mem (hm _ _) (hh x s)) (hρ x _ _)

/-- **The reading `χ_e ∘ E` is algebraic** (Section 15) when the product, the unit and the idempotent `e`
are. -/
theorem expectReading_minimalRow_algebraic {r : ℕ} (m : Matrix (Fin r) (Fin r × Fin r) ℂ) (u e : Fin r → ℂ)
    (hm : ∀ t xz, IsAlgebraic ℚ (m t xz)) (hu : ∀ i, IsAlgebraic ℚ (u i)) (he : ∀ i, IsAlgebraic ℚ (e i))
    (i : Fin r) :
    IsAlgebraic ℚ (ComplexRecordData.expectReadingOf m u (ComplexRecordData.minimalRow m u e) i) := by
  have hrow : ∀ i, IsAlgebraic ℚ (ComplexRecordData.minimalRow m u e i) := by
    intro b
    unfold ComplexRecordData.minimalRow
    exact alg_div (sum _ _ fun i _ => (SymPlGH.AlgEntries.star (hu i)).mul
        (sum _ _ fun a _ => (hm _ _).mul (he a)))
      (sum _ _ fun i _ => (SymPlGH.AlgEntries.star (hu i)).mul (he i))
  unfold ComplexRecordData.expectReadingOf
  exact sum _ _ fun kk _ => (hrow kk).mul (sum _ _ fun a _ => sum _ _ fun b _ =>
    (mulVec (conjTranspose hm) hu (a, b)).mul (sum _ _ fun t _ => (hm _ _).mul (hm _ _)))

/-- **The entries of the record datum on a resolved frame are algebraic** (Section 15) when those of the frame and the
passages are, and those of the readers, the coupons, cups and caps, the root `h` and the idempotent `e` of the
reading. -/
theorem resolvedData_entries_algebraic {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k letters : ℕ}
    {dim : Fin letters → ℕ} {dual : Fin letters → Fin letters} (Fr : ResolvedFrame (SlotPerm slots) k)
    (Lt : ResolvedLetters Fr letters dim) (I : ResolvedRecordInputs slots k letters dim dual)
    (hFr : Fr.Algebraic) (hLt : Lt.Algebraic) (hreader : ∀ a i p q, IsAlgebraic ℚ (I.reader a i p q))
    (hcoupon : ∀ c p p', IsAlgebraic ℚ (I.coupon c p p')) (hcup : ∀ a p p', IsAlgebraic ℚ (I.cup a p p'))
    (hcap : ∀ a p p', IsAlgebraic ℚ (I.cap a p p')) (h e : Fin k → ℂ) (hh : ∀ i, IsAlgebraic ℚ (h i))
    (he : ∀ i, IsAlgebraic ℚ (e i)) :
    ∀ z ∈ (resolvedData Fr Lt (I.withRootReading Fr h e)).entries, IsAlgebraic ℚ z :=
  ComplexRecordData.entries_algebraic_of _ hFr.mul hFr.unit hFr.α hLt hreader hcoupon hcup hcap hh
    (expectReading_minimalRow_algebraic Fr.mul Fr.unit e hFr.mul hFr.unit he)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)
  (letters : ℕ) (oldDim : Fin letters → ℕ) (carrier : ∀ x, F.Carrier (Fin (oldDim x)))
  (dual : Fin letters → Fin letters)
  (I : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k)
  (rd : ∀ a, F.Reader (carrier a) (I.letterSort a))

/-- **Every entry of the rooted datum on old letters lies in a conjugation-closed subfield** when its frame parts (the
compressed product and unit, the slot action, the root and the reading), the coordinates of the resolution, the slot
idempotents, the passages of the carriers, the projections of the actions and the coupons, cups and caps of the
inputs do. -/
theorem oldFrameDatumAt_entries_mem (S : Subfield ℂ) (hS : SymPlGH.FieldEntries.StarClosed S) (h e : Fin k → ℂ)
    (hmul : ∀ i p, F.compMulOf sort R.ι i p ∈ S) (hunit : ∀ i, (R.ιᴴ *ᵥ F.frameUnit sort) i ∈ S)
    (hslot : ∀ g i j, R.α g i j ∈ S) (hh : ∀ i, h i ∈ S)
    (hreading : ∀ i, (oldFrameDatumAt R letters oldDim carrier dual I rd h e).reading i ∈ S)
    (hι : ∀ x i, R.ι x i ∈ S) (hidem : ∀ s i x t, slotIdem R s i x t ∈ S)
    (hcarrier : ∀ a s u v, ((carrier a).pass s) u v ∈ S) (hrd : ∀ a x u v, (rd a).proj x u v ∈ S)
    (hcoupon : ∀ c p p', I.coupon c p p' ∈ S) (hcup : ∀ a p p', I.cup a p p' ∈ S)
    (hcap : ∀ a p p', I.cap a p p' ∈ S) :
    ∀ z ∈ (oldFrameDatumAt R letters oldDim carrier dual I rd h e).entries, z ∈ S := by
  have hP : ∀ (a : Fin letters) u v,
      (EvenLetterFamily.ofOld letters oldDim carrier dual).passage sort R.ι a u v ∈ S := by
    intro a u v
    rw [ofOld_passage]
    exact F.compPass_mem S hS (carrier a) sort R.ι hι (hcarrier a) u v
  have hR : ∀ (a : Fin letters) (i : Fin (F.slotCount sort (I.letterSort a))) u v,
      actionReader (F.compMulOf sort R.ι) (slotIdem R (I.letterSort a) i) (rd a).proj u v ∈ S :=
    fun a i => actionReader_mem S _ _ _ hmul (hidem _ i) (hrd a)
  exact ComplexRecordData.entries_mem_of _ S hmul hunit hslot hP hR hcoupon hcup hcap hh hreading

/-- **The resolved frame of a slot resolution has algebraic entries** (Section 15) over a code family with algebraic
crossings, for algebraic coordinates. -/
theorem _root_.SymPlGH.Evaluation.Frames.CodeFamily.SlotResolution.resolvedFrame_algebraic
    (alg : ∀ s t x y, IsAlgebraic ℚ (F.cross s t x y)) (hι : ∀ x i, IsAlgebraic ℚ (R.ι x i)) :
    R.resolvedFrame.Algebraic where
  mul := compMulOf_algebraic R alg hι
  unit := compressedUnit_algebraic R hι
  α g := F.alpha_algebraic alg R hι g

/-- **The points of the codes in the resolved frame of a slot resolution have algebraic images** (Section 15) over a
code family with algebraic crossings, for algebraic coordinates. -/
theorem _root_.SymPlGH.Evaluation.Frames.CodeFamily.SlotResolution.sortPoints_algebraic
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (alg : ∀ s t x y, IsAlgebraic ℚ (F.cross s t x y))
    (hι : ∀ x i, IsAlgebraic ℚ (R.ι x i)) (s : σ) : (R.sortPoints full s).Algebraic :=
  fun _ x t => F.compSlotImage_algebraic alg R hι ⟨s, x⟩ _ t ()

/-- **The old letters of a slot resolution have algebraic passages** (Section 15) for algebraic coordinates and
carriers with algebraic passages. -/
theorem ofOld_resolvedLetters_algebraic (hι : ∀ x i, IsAlgebraic ℚ (R.ι x i))
    (hcarrier : ∀ a s u v, IsAlgebraic ℚ (((carrier a).pass s) u v)) :
    ((EvenLetterFamily.ofOld letters oldDim carrier dual).resolvedLetters R).Algebraic := by
  intro (a : Fin letters) (p : Fin (oldDim a) × Fin k) (q : Fin k × Fin (oldDim a))
  have e := congrFun (congrFun (ofOld_passage letters oldDim carrier dual sort R.ι a) p) q
  change IsAlgebraic ℚ ((EvenLetterFamily.ofOld letters oldDim carrier dual).passage sort R.ι a p q)
  rw [e]
  exact F.compPass_algebraic (carrier a) sort R.ι hι (hcarrier a) p q

/-- **Every entry of the rooted datum on old letters is algebraic** (`oldFrameDatumAt_entries_mem` at the algebraic
numbers): the frame parts are algebraic over a code family with algebraic crossings and algebraic coordinates. -/
theorem oldFrameDatumAt_entries_algebraic (alg : ∀ s t x y, IsAlgebraic ℚ (F.cross s t x y))
    (hι : ∀ x i, IsAlgebraic ℚ (R.ι x i))
    (hcarrier : ∀ a s u v, IsAlgebraic ℚ (((carrier a).pass s) u v))
    (hrd : ∀ a x u v, IsAlgebraic ℚ ((rd a).proj x u v))
    (hcoupon : ∀ c p p', IsAlgebraic ℚ (I.coupon c p p'))
    (hcup : ∀ a p p', IsAlgebraic ℚ (I.cup a p p')) (hcap : ∀ a p p', IsAlgebraic ℚ (I.cap a p p'))
    (h e : Fin k → ℂ) (hh : ∀ i, IsAlgebraic ℚ (h i)) (he : ∀ i, IsAlgebraic ℚ (e i)) :
    ∀ z ∈ (oldFrameDatumAt R letters oldDim carrier dual I rd h e).entries, IsAlgebraic ℚ z :=
  resolvedData_entries_algebraic R.resolvedFrame
    ((EvenLetterFamily.ofOld letters oldDim carrier dual).resolvedLetters R)
    (I.toResolved _ sort fun a i => openedActionReader R letters oldDim carrier a (rd a) i)
    (R.resolvedFrame_algebraic alg hι) (ofOld_resolvedLetters_algebraic R letters oldDim carrier dual hι hcarrier)
    (fun a _ p q => mem_algebraicSubfield.mp (actionReader_mem algebraicSubfield _ _ _
      (fun t xz => mem_algebraicSubfield.mpr ((R.resolvedFrame_algebraic alg hι).mul t xz))
      (fun x t => mem_algebraicSubfield.mpr (F.compSlotImage_algebraic alg R hι ⟨_, x⟩ _ t ()))
      (fun x u v => mem_algebraicSubfield.mpr (hrd a x u v)) p q))
    hcoupon hcup hcap h e hh he

end SymPlGH.Evaluation.Odd.Record
