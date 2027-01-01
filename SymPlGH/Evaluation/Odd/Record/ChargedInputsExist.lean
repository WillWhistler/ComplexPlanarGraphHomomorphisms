module

public import SymPlGH.Evaluation.Odd.Record.ChargedInputs
public import SymPlGH.Evaluation.Odd.Record.ChargedRoot
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftCovering
public import SymPlGH.Evaluation.Odd.Record.ComplexEmbeddingAlgebraic

/-!
# The odd record inputs on the charged datum exist

Theorem 15.1 and Lemmas 15.23, 15.7, 13.19, 13.25, 13.27 and 17.24.

`exists_chargedInputData`: for a full slot resolution of a code family with algebraic crossings and
coordinates, charged carriers `V`, `W` whose carriers at grades of sum `≡ 0` modulo the period are mates, natural
readers, all with algebraic entries, a nonzero algebraic root `√q` and normalised algebraic seeds, the data of the
odd record on the charged letters exist (`ChargedInputData`), with these seeds and root, the fields and block of the
presentation and the inverse root.

The record field is chosen before the embedding of the presentation is known: the entries of the charged datum on
the extended presentation `recordPresentation D ι` are those of the charged datum on `D.presentation` (the frame,
passages, readers, cups, caps, root and reading do not depend on the presentation) together with `0`, `1`, the
field values, the edge values and the seeds (`chargedResolvedData_entries_subset`), a set fixed in advance. The root
and reading are a minimal central idempotent of the frame (`exists_resolvedRoot`), also independent of the
presentation.

On a resolved frame with algebraic entries, the opened readers of the points of the codes of the letter sorts right
linear at the letters of charge `±1` and the duals of the letters the mates, the data exist over a field containing a
given finite set of algebraic numbers (`resolvedChargedDataOfFieldAt`, `exists_resolvedChargedData_over`); when the
readers are right linear at every letter the charged datum has all its laws. On a slot resolution these are
`chargedInputDataOfField` and `exists_chargedInputData`, at its resolved frame (`ChargedInputData.ofResolved`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.CopyPartition

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P}

/-- The labels of the fields of a shore of the extended presentation are those of the presentation. -/
def recordShoreLabel (D : FramedProductData P Rp) {L : ExactFieldPresentation}
    (ι : D.presentation.field.K →ₐ[ℚ] L.K) :
    (s : Bool) → Fin (shoreFields (recordPresentation D ι) s).length ≃ Fin (shoreFields D.presentation s).length
  | true => (coefficientRightLabel ι.toRingHom).symm
  | false => (coefficientLeftLabel ι.toRingHom).symm

/-- The shore label of the record presentation at a position. -/
theorem recordShoreLabel_get (D : FramedProductData P Rp) {L : ExactFieldPresentation}
    (ι : D.presentation.field.K →ₐ[ℚ] L.K) (s : Bool) (i : Fin (shoreFields (recordPresentation D ι) s).length)
    (x : Fin qP) :
    (shoreFields (recordPresentation D ι) s).get i x =
      ι ((shoreFields D.presentation s).get (recordShoreLabel D ι s i) x) := by
  cases s
  · have := coefficientLeftLabel_get ι.toRingHom ((coefficientLeftLabel ι.toRingHom).symm i) x
    simp only at this
    exact this
  · have := coefficientRightLabel_get ι.toRingHom ((coefficientRightLabel ι.toRingHom).symm i) x
    simp only at this
    exact this

/-- The block of the record presentation is the image under `ι` of the block of the presentation. -/
theorem blockAt_recordPresentation (D : FramedProductData P Rp) {L : ExactFieldPresentation}
    (ι : D.presentation.field.K →ₐ[ℚ] L.K) (s : Bool) (x y : Fin qP) :
    blockAt (recordPresentation D ι) s x y = ι (blockAt D.presentation s x y) := by
  unfold blockAt
  split_ifs <;> rfl

variable (D : FramedProductData P Rp) (period : ℕ) [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]
  {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
  (V W : ℕ → F.Carrier (Fin qP)) (letterSort : Fin (2 * period) → σ)

/-- The complex values of the fields of the presentation. -/
def recordFields₀ : ∀ s, Fin (shoreFields D.presentation s).length → Fin qP → ℂ :=
  fun s i x => D.presentation.field.complexEmbedding ((shoreFields D.presentation s).get i x)

/-- The complex values of the block of the presentation, the colour of the shore `s` first. -/
def recordBlock : Bool → Fin qP → Fin qP → ℂ :=
  fun s x y => D.presentation.field.complexEmbedding (blockAt D.presentation s x y)

/-- **The coupon values of the charged datum**, fixed before the record field: `0`, `1`, the root, the field
values, the edge values `rootC⁻¹ · block` and the seeds with their conjugates. -/
def chargedValueSet (rootC : ℂ) (seed : Bool → Fin qP → ℂ) : Finset ℂ :=
  ({0, 1, rootC} : Finset ℂ) ∪
    Finset.univ.image (fun p : (Σ s : Bool, Fin (shoreFields D.presentation s).length) × Fin qP =>
      recordFields₀ D p.1.1 p.1.2 p.2) ∪
    Finset.univ.image (fun p : Bool × Fin qP × Fin qP => rootC⁻¹ * recordBlock D p.1 p.2.1 p.2.2) ∪
    Finset.univ.image (fun p : Bool × Fin qP => seed p.1 p.2) ∪
    Finset.univ.image (fun p : Bool × Fin qP => star (seed p.1 p.2)) ∪
    Finset.univ.image (fun p : (Σ s : Bool, Fin (shoreFields D.presentation s).length) × Fin qP =>
      star (recordFields₀ D p.1.1 p.1.2 p.2)) ∪
    Finset.univ.image (fun p : Bool × Fin qP × Fin qP => star (rootC⁻¹ * recordBlock D p.1 p.2.1 p.2.2))

section ValueSet

variable (rootC : ℂ) (seed : Bool → Fin qP → ℂ)

/-- `0`, `1` and the root lie in the charged value set. -/
theorem mem_chargedValueSet_small {z : ℂ} (hz : z ∈ ({0, 1, rootC} : Finset ℂ)) :
    z ∈ chargedValueSet D rootC seed := by
  unfold chargedValueSet
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_union,
    Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hz)))))

/-- `0` lies in the charged value set. -/
theorem zero_mem_chargedValueSet : (0 : ℂ) ∈ chargedValueSet D rootC seed :=
  mem_chargedValueSet_small D rootC seed (Finset.mem_insert_self _ _)

/-- `1` lies in the charged value set. -/
theorem one_mem_chargedValueSet : (1 : ℂ) ∈ chargedValueSet D rootC seed :=
  mem_chargedValueSet_small D rootC seed (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))

/-- The root lies in the charged value set. -/
theorem root_mem_chargedValueSet : rootC ∈ chargedValueSet D rootC seed :=
  mem_chargedValueSet_small D rootC seed
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

/-- The field values lie in the charged value set. -/
theorem field_mem_chargedValueSet (s : Bool) (i : Fin (shoreFields D.presentation s).length) (x : Fin qP) :
    recordFields₀ D s i x ∈ chargedValueSet D rootC seed := by
  unfold chargedValueSet
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_union,
    Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
    (Finset.mem_image.mpr ⟨(⟨s, i⟩, x), Finset.mem_univ _, rfl⟩))))))

/-- The scaled record blocks lie in the charged value set. -/
theorem edge_mem_chargedValueSet (s : Bool) (x y : Fin qP) :
    rootC⁻¹ * recordBlock D s x y ∈ chargedValueSet D rootC seed := by
  unfold chargedValueSet
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_union,
    Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
    (Finset.mem_image.mpr ⟨(s, x, y), Finset.mem_univ _, rfl⟩)))))

/-- The seed values lie in the charged value set. -/
theorem seed_mem_chargedValueSet (s : Bool) (y : Fin qP) : seed s y ∈ chargedValueSet D rootC seed := by
  unfold chargedValueSet
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_union,
    Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr
    (Finset.mem_image.mpr ⟨(s, y), Finset.mem_univ _, rfl⟩))))

/-- The conjugate field values lie in the charged value set. -/
theorem fieldStar_mem_chargedValueSet (s : Bool) (i : Fin (shoreFields D.presentation s).length) (x : Fin qP) :
    star (recordFields₀ D s i x) ∈ chargedValueSet D rootC seed := by
  unfold chargedValueSet
  rw [Finset.mem_union, Finset.mem_union]
  exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨(⟨s, i⟩, x), Finset.mem_univ _, rfl⟩))

/-- The conjugate scaled record blocks lie in the charged value set. -/
theorem edgeStar_mem_chargedValueSet (s : Bool) (x y : Fin qP) :
    star (rootC⁻¹ * recordBlock D s x y) ∈ chargedValueSet D rootC seed := by
  unfold chargedValueSet
  rw [Finset.mem_union]
  exact Or.inr (Finset.mem_image.mpr ⟨(s, x, y), Finset.mem_univ _, rfl⟩)

/-- The conjugate seed values lie in the charged value set. -/
theorem seedStar_mem_chargedValueSet (s : Bool) (y : Fin qP) :
    star (seed s y) ∈ chargedValueSet D rootC seed := by
  unfold chargedValueSet
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_union,
    Finset.mem_union]
  exact Or.inl (Or.inl (Or.inr
    (Finset.mem_image.mpr ⟨(s, y), Finset.mem_univ _, rfl⟩)))

/-- The charged value set consists of algebraic numbers. -/
theorem chargedValueSet_algebraic (root_algebraic : IsAlgebraic ℚ rootC)
    (seed_algebraic : ∀ s y, IsAlgebraic ℚ (seed s y)) :
    ∀ z ∈ chargedValueSet D rootC seed, IsAlgebraic ℚ z := by
  have algE : ∀ x, IsAlgebraic ℚ (D.presentation.field.complexEmbedding x) :=
    isAlgebraic_complexEmbedding_record _
  intro z hz
  unfold chargedValueSet at hz
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_union,
    Finset.mem_union] at hz
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hz
  rcases hz with (((((((rfl | rfl | rfl) | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩)
  · exact isAlgebraic_zero
  · exact isAlgebraic_one
  · exact root_algebraic
  · exact algE _
  · exact root_algebraic.inv.mul (algE _)
  · exact seed_algebraic _ _
  · exact SymPlGH.AlgEntries.star (seed_algebraic _ _)
  · exact SymPlGH.AlgEntries.star (algE _)
  · exact SymPlGH.AlgEntries.star (root_algebraic.inv.mul (algE _))

end ValueSet

/-- The field values on the extended presentation. -/
def recordFields {L : ExactFieldPresentation} (ι : D.presentation.field.K →ₐ[ℚ] L.K) :
    ∀ s, Fin (shoreFields (recordPresentation D ι) s).length → Fin qP → ℂ :=
  fun s i x => recordFields₀ D s (recordShoreLabel D ι s i) x

section Resolved

variable {slots : σ → ℕ} {Fr : ResolvedFrame (SlotPerm slots) k} (Lt : ResolvedLetters Fr (2 * period) (fun _ => qP))

/-- The charged datum on the presentation itself, on a resolved frame, rooted at `h` and read at `e`. -/
abbrev chargedResolvedDatumAt₀
    (reader : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ)
    (rootC : ℂ) (seed : Bool → Fin qP → ℂ) (h e : Fin k → ℂ) : ComplexRecordData :=
  chargedResolvedData period D.presentation (FramedCyclicPresentation.localPalette D period) (recordFields₀ D)
    (recordBlock D) rootC⁻¹ seed letterSort Fr Lt reader h e

variable (pts : ∀ a, SortPoints Fr (letterSort a)) (rd : ∀ a, ResolvedReader (pts a) (Fin qP))

/-- **The data of the odd record on the charged letters of a resolved frame from a record field, rooted at `h` and
read at `e`** (Section 15): the field covers the entries of the charged datum on the presentation and the coupon
values; `h` is a central idempotent over the minimal central idempotent `e`; the readers are the opened readers of
the points, right linear at the letters of charge `±1`, and the duals of the letters the mates. -/
def resolvedChargedDataOfFieldAt (mates : Lt.Mates (Charged.dual period) (fun _ => rfl))
    (right : PointReadersRightOn Lt pts rd (Charged.IsKept period)) (rootC : ℂ) (root_ne : rootC ≠ 0)
    (seed : Bool → Fin qP → ℂ)
    (norm : ∀ s, ∑ y, starRingEnd ℂ (seed s y) * seed s y = 1) (h e : Fin k → ℂ)
    (hhc : (chargedResolvedDatumAt₀ D period letterSort Lt (pointReaders Fr pts rd) rootC seed h e).IsCentral h)
    (hhi : (chargedResolvedDatumAt₀ D period letterSort Lt (pointReaders Fr pts rd) rootC seed h e).prod h h = h)
    (hhe : (chargedResolvedDatumAt₀ D period letterSort Lt (pointReaders Fr pts rd) rootC seed h e).prod h e = e)
    (hc : (chargedResolvedDatumAt₀ D period letterSort Lt (pointReaders Fr pts rd) rootC seed h e).IsCentral e)
    (hi : (chargedResolvedDatumAt₀ D period letterSort Lt (pointReaders Fr pts rd) rootC seed h e).prod e e = e)
    (h0 : e ≠ 0)
    (hmin : ∀ z, (chargedResolvedDatumAt₀ D period letterSort Lt (pointReaders Fr pts rd) rootC seed h e).IsCentral z →
      ∃ c : ℂ, (chargedResolvedDatumAt₀ D period letterSort Lt (pointReaders Fr pts rd) rootC seed h e).prod z e =
        c • e)
    (L : ExactFieldPresentation) (ι : D.presentation.field.K →ₐ[ℚ] L.K) (f : ℂ → L.K) (conj : L.K →+* L.K)
    (hι : ∀ x, L.complexEmbedding (ι x) = D.presentation.field.complexEmbedding x)
    (hf : ∀ z ∈ (chargedResolvedDatumAt₀ D period letterSort Lt (pointReaders Fr pts rd) rootC seed h e).entries ∪
      chargedValueSet D rootC seed, L.complexEmbedding (f z) = z)
    (hconj : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x)) :
    ResolvedChargedData D period Fr Lt letterSort (pointReaders Fr pts rd) where
  L := L
  ι := ι
  hι := hι
  fields := recordFields D ι
  block := recordBlock D
  invRoot := rootC⁻¹
  seed := seed
  h := h
  e := e
  f := f
  conj := conj
  hf z hz := hf z (chargedResolvedData_entries_subset letterSort Lt (pointReaders Fr pts rd) (recordFields D ι)
    (recordFields₀ D) (recordBlock D) rootC⁻¹ seed h e _ (zero_mem_chargedValueSet D rootC seed)
    (one_mem_chargedValueSet D rootC seed) (fun s i x => field_mem_chargedValueSet D rootC seed s _ x)
    (edge_mem_chargedValueSet D rootC seed) (seed_mem_chargedValueSet D rootC seed)
    (seedStar_mem_chargedValueSet D rootC seed) (fun s i x => fieldStar_mem_chargedValueSet D rootC seed s _ x)
    (edgeStar_mem_chargedValueSet D rootC seed) z hz)
  hf0 := hf 0 (Finset.mem_union_right _ (zero_mem_chargedValueSet D rootC seed))
  hconj := hconj
  claws := chargedResolvedDataK_laws_at period (recordPresentation D ι) (recordPalette D period ι) (recordFields D ι)
    (recordBlock D) rootC⁻¹ seed letterSort Lt pts rd mates right h e hhc hhi hhe hc hi h0 hmin
  root := f rootC
  invRootL := (f rootC)⁻¹
  hfields s i x := by
    rw [recordShoreLabel_get]
    exact hι _
  hblock s x y := by
    rw [blockAt_recordPresentation]
    exact hι _
  hinv := by rw [map_inv₀, hf rootC (Finset.mem_union_right _ (root_mem_chargedValueSet D rootC seed))]
  hroot := inv_mul_cancel₀ fun e => root_ne (by
    rw [← hf rootC (Finset.mem_union_right _ (root_mem_chargedValueSet D rootC seed)), e, map_zero])
  norm := norm

/-- **The data of the odd record on the charged letters of a resolved frame exist over a field containing a given
finite set of algebraic numbers** (Section 15), rooted and read at a minimal central root of the frame, with
given seeds and root: for a nonzero frame, passages, images of the points and readers with algebraic entries, the
duals of the letters the mates and the opened readers right linear at the letters of charge `±1`. When the readers
are right linear at every letter, the charged datum has all its laws. -/
theorem exists_resolvedChargedData_over (hk : 0 < k) (hFr : Fr.Algebraic) (hLt : Lt.Algebraic)
    (hpts : ∀ a, (pts a).Algebraic) (hrd : ∀ a x u v, IsAlgebraic ℚ ((rd a).proj x u v))
    (mates : Lt.Mates (Charged.dual period) (fun _ => rfl))
    (right : PointReadersRightOn Lt pts rd (Charged.IsKept period))
    (rootC : ℂ) (root_ne : rootC ≠ 0) (root_algebraic : IsAlgebraic ℚ rootC)
    (seed : Bool → Fin qP → ℂ) (norm : ∀ s, ∑ y, starRingEnd ℂ (seed s y) * seed s y = 1)
    (seed_algebraic : ∀ s y, IsAlgebraic ℚ (seed s y))
    (T : Finset ℂ) (T_algebraic : ∀ z ∈ T, IsAlgebraic ℚ z) :
    ∃ X : ResolvedChargedData D period Fr Lt letterSort (pointReaders Fr pts rd), X.seed = seed ∧
      X.L.complexEmbedding X.root = rootC ∧ X.fields = recordFields D X.ι ∧ X.block = recordBlock D ∧
      X.invRoot = rootC⁻¹ ∧ (∀ z ∈ T, z ∈ X.L.complexEmbedding.range) ∧
      (PointReadersRight Lt pts rd → X.complexData.Laws) := by
  obtain ⟨r, hra, hc, hi, h0, hmin⟩ := exists_resolvedRoot hk hFr.mul hFr.unit (Lt.pullback (Charged.chargeOf period))
    (chargedResolvedInputs period D.presentation (FramedCyclicPresentation.localPalette D period) (recordFields₀ D)
      (recordBlock D) rootC⁻¹ seed letterSort (pointReaders Fr pts rd))
  have alg : ∀ z ∈ (chargedResolvedDatumAt₀ D period letterSort Lt (pointReaders Fr pts rd) rootC seed r r).entries ∪
      (chargedValueSet D rootC seed ∪ T), IsAlgebraic ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact chargedResolvedData_entries_algebraic letterSort Lt (pointReaders Fr pts rd) (recordFields₀ D)
        (recordBlock D) rootC⁻¹ seed hFr hLt (pointReaders_algebraic hFr pts rd hpts hrd)
        (fun _ _ _ => isAlgebraic_complexEmbedding_record _ _)
        (fun _ _ _ => root_algebraic.inv.mul (isAlgebraic_complexEmbedding_record _ _)) seed_algebraic r r hra hra z hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · exact chargedValueSet_algebraic D rootC seed root_algebraic seed_algebraic z hz
      · exact T_algebraic z hz
  obtain ⟨L, ι, f, conj, hι, hf, hconj⟩ :=
    (chargedResolvedDatumAt₀ D period letterSort Lt (pointReaders Fr pts rd) rootC seed r r).exists_lift_covering
      D.presentation.field _ alg
  have hf' : ∀ z ∈ (chargedResolvedDatumAt₀ D period letterSort Lt (pointReaders Fr pts rd) rootC seed r r).entries ∪
      chargedValueSet D rootC seed, L.complexEmbedding (f z) = z := by
    intro z hz
    refine hf z ?_
    rcases Finset.mem_union.mp hz with hz | hz
    · exact Finset.mem_union_left _ hz
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hz)
  exact ⟨resolvedChargedDataOfFieldAt D period letterSort Lt pts rd mates right rootC root_ne seed norm r r hc hi hi
    hc hi h0 hmin L ι f conj hι hf' hconj, rfl,
    hf' rootC (Finset.mem_union_right _ (root_mem_chargedValueSet D rootC seed)), rfl, rfl, rfl,
    fun z hz => ⟨f z, hf z (Finset.mem_union_right _ (Finset.mem_union_right _ hz))⟩,
    fun hR => chargedResolvedData_laws_at period letterSort Lt pts rd mates hR (recordPresentation D ι)
      (recordPalette D period ι) (recordFields D ι) (recordBlock D) rootC⁻¹ seed r r hc hi hi hc hi h0 hmin⟩

end Resolved

variable (rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a))

/-- **The data of the odd record on the charged letters exist** (Section 15), with given seeds and root: the data on
the resolved frame of `R` (`exists_resolvedChargedData_over`). -/
theorem exists_chargedInputData (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (cross_algebraic : ∀ s t x y, IsAlgebraic ℚ (F.cross s t x y))
    (ι_algebraic : ∀ x i, IsAlgebraic ℚ (R.ι x i))
    (mateV : ∀ n m, (n + m) % period = 0 → ∀ (s : σ) (j l : F.X s), passageBlock ((V m).pass s) j l =
      ((passageBlock ((V n).pass s) l j)ᵀ).submatrix (Equiv.refl _) (Equiv.refl _))
    (mateW : ∀ n m, (n + m) % period = 0 → ∀ (s : σ) (j l : F.X s), passageBlock ((W m).pass s) j l =
      ((passageBlock ((W n).pass s) l j)ᵀ).submatrix (Equiv.refl _) (Equiv.refl _))
    (carrier_algebraic : ∀ a s u v, IsAlgebraic ℚ (((chargedCarrier period V W a).pass s) u v))
    (reader_algebraic : ∀ a x u v, IsAlgebraic ℚ ((rd a).proj x u v))
    (rootC : ℂ) (root_ne : rootC ≠ 0) (root_algebraic : IsAlgebraic ℚ rootC)
    (seed : Bool → Fin qP → ℂ) (norm : ∀ s, ∑ y, starRingEnd ℂ (seed s y) * seed s y = 1)
    (seed_algebraic : ∀ s y, IsAlgebraic ℚ (seed s y)) :
    ∃ X : ChargedInputData D period R V W letterSort rd, X.seed = seed ∧ X.L.complexEmbedding X.root = rootC ∧
      X.fields = recordFields D X.ι ∧ X.block = recordBlock D ∧ X.invRoot = rootC⁻¹ := by
  obtain ⟨X, h1, h2, h3, h4, h5, -, hlaws⟩ := exists_resolvedChargedData_over D period letterSort
    ((chargedCLetters period V W).resolvedLetters R) (fun a => R.sortPoints full (letterSort a))
    (fun a => (rd a).resolved R full) (CodeFamily.SlotResolution.pos _ R full)
    (R.resolvedFrame_algebraic cross_algebraic ι_algebraic)
    (ofOld_resolvedLetters_algebraic R (2 * period) (fun _ => qP) (chargedCarrier period V W) (Charged.dual period)
      ι_algebraic carrier_algebraic)
    (fun a => R.sortPoints_algebraic full cross_algebraic ι_algebraic (letterSort a)) reader_algebraic
    (ofOld_resolvedLetters_mates R (2 * period) (fun _ => qP) (chargedCarrier period V W) (Charged.dual period)
      (fun _ => rfl) (chargedMates period V W mateV mateW))
    ((chargedReadersRight period R V W letterSort rd full).on _)
    rootC root_ne root_algebraic seed norm seed_algebraic ∅ (fun _ hz => absurd hz (Finset.notMem_empty _))
  exact ⟨ChargedInputData.ofResolved X (hlaws (chargedReadersRight period R V W letterSort rd full)), h1, h2, h3, h4,
    h5⟩

end SymPlGH.Evaluation.Odd.Record
