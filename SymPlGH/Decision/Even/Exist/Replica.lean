module

public import SymPlGH.Decision.Branch.PrimFullComplete
public import SymPlGH.Decision.Branch.CycGen
public import SymPlGH.Decision.ReplicaDatum.Statement
public import SymPlGH.Even.Resources.ReplayBanks
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryOpenRawType
public import SymPlGH.Problem.ProductOneTableOpen

/-!
# The raw type of the cyclic datum of Theorem 11.1 at the certificate of the choices

Lemma 9.1 and Theorem 11.1, for the completeness of the sorted even
branch (Lemma 45.1). The cyclic datum `primaryCyclic` of an outcome `P` of Theorem 11.1 is the
trivially framed one-table product palette of the induced palette of the lift of `P`.

* `cyclic_rawType_of_rays`: the cyclic datum has finite raw type as soon as the normalized
  completed palette of `P` has finitely many unmarked rays at every word. The induced grading of
  the lift keeps finiteness (`finite_unmarkedRays_of_source`), the one-table product palette adds
  no ray (`unmarkedRays_productOneTable_subset`), and the trivial frame is shifted by the empty
  words (`trivialShiftWords`), so the local language of the frame has the rays of the product
  palette (`finite_localUnmarkedRays_iff_of_wordShift`).
* `rays_of_witLaws`, `cyclic_rawType_of_witLaws`: at choices with the laws `WitLaws` (one class
  size per shore, coupon exponent equal to the period, core of order dividing the period with
  orthogonal rows and columns), physical finite raw type gives these rays
  (`finite_unmarkedNormalizedRays_of_sortedFRT`).
* `canonicalCyclic_hasFiniteRawType`: at a code of a sorted sheet with finite raw type, the
  certificate of the choices passes the full check and the cyclic datum of its outcome has finite
  raw type.
* `exists_replicaBanks`: a cyclic datum of finite raw type has a replica of every positive degree
  (`exists_replica`) of finite raw type, with a conjugation and the square roots in the field of
  its frame, and with replay banks at its tag period and the entry period (`banksOfCyclic`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.TwoSorted PlanarCounting.Statement SymPlGH.Decision.Branch SymPlGH.Decision.Run
open SymPlGH.Assembly

section Trivial

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- **The trivial frame is shifted by the empty words**: its gauges are `1` and its framed orders
are the grade orders. -/
def trivialShiftWords (lo : ℕ) (lp : 0 < lo)
    (lroots : ∀ mark : Fin P.leftFields.length, ∀ x : Fin l,
      P.leftFields.get mark x = 0 ∨ P.leftFields.get mark x ^ lo = 1)
    (ro : ℕ) (rp : 0 < ro)
    (rroots : ∀ mark : Fin P.rightFields.length, ∀ y : Fin r,
      P.rightFields.get mark y = 0 ∨ P.rightFields.get mark y ^ ro = 1) :
    FramedProductShiftWords (Primary.trivialFrame P R lo lp lroots ro rp rroots) where
  leftWord := []
  left_grade := Fin.ext (by simp [gradedProductResidue, Primary.trivialFrame])
  leftTable x := by simp [gradedProductTable, Primary.trivialFrame]
  rightWord := []
  right_grade := Fin.ext (by simp [gradedProductResidue, Primary.trivialFrame])
  rightTable y := by simp [gradedProductTable, Primary.trivialFrame]

end Trivial

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- **The raw type of the cyclic datum of Theorem 11.1 from the normalized palette**: if the
normalized completed palette of the outcome has finitely many unmarked rays at every word, the
cyclic datum has finite raw type. -/
theorem cyclic_rawType_of_rays (P : PrimaryData F B)
    (finite : ∀ n (word : Fin n → Bool),
      (ResidueBoundaryGadget.unmarkedRays P.D.normalizedCompletedPalette word).Finite) :
    P.cyclic.HasFiniteRawType := by
  rw [FramedCyclicPresentation.finiteRawType_iff_local]
  intro n word
  have induced :=
    TwoPrimaryMarkLift.Open.finite_unmarkedRays_of_source P.lift P.positive (finite n word)
  exact (P.frame.finite_localUnmarkedRays_iff_of_wordShift (trivialShiftWords _ _ _ _ _ _) (2 ^ P.t)
    P.cyclic.entryPeriodic).mpr (induced.subset (unmarkedRays_productOneTable_subset _ _ _ word))

/-- **Finite unmarked rays of the normalized palette at choices with the laws `WitLaws`**
(Lemma 9.1): physical finite raw type gives finitely many unmarked rays of the
normalized completed palette of the outcome at every word. -/
theorem rays_of_witLaws {I : PrimIn l r} (laws : WitLaws B I) (hf : BuildFacts B I)
    (frt : (EdgeProblem.sorted F B).FRT) {n : ℕ} (word : Fin n → Bool) :
    (ResidueBoundaryGadget.unmarkedRays (buildD hf).normalizedCompletedPalette word).Finite := by
  obtain ⟨sL, hsL, cardL⟩ := laws.leftSize
  obtain ⟨sR, hsR, cardR⟩ := laws.rightSize
  exact (buildD hf).finite_unmarkedNormalizedRays_of_sortedFRT (κ := I.kap B) (hf.nz I.x₀ I.y₀)
    (buildFactor hf) frt laws.coupon laws.wide I.q_pos hsL hsR cardL cardR laws.periodic laws.rows
    laws.columns word

/-- **The raw type of the cyclic datum at choices with the laws `WitLaws`.** -/
theorem cyclic_rawType_of_witLaws {I : PrimIn l r} (laws : WitLaws B I) (hf : BuildFacts B I)
    (frt : (EdgeProblem.sorted F B).FRT) : (buildData hf).cyclic.HasFiniteRawType :=
  cyclic_rawType_of_rays (buildData hf) fun _ word => rays_of_witLaws laws hf frt word

/-- **The cyclic datum of the certificate of the choices has finite raw type**: at a code of a
sorted sheet with finite raw type, a candidate of Theorem 11.1 passes the full check, and the
outcome of its reading has the laws `WitLaws` and a cyclic datum of finite raw type. -/
theorem canonicalCyclic_hasFiniteRawType {c : SheetCode} (hd : Denotes c (.sorted F B))
    (hS : (EdgeProblem.sorted F B).IsSheet) (hFRT : (EdgeProblem.sorted F B).FRT)
    (hs : isSortedB c = true) :
    ∃ w ∈ primCands c, primaryCertFull c w = true ∧
      ∀ (h : ShapeOK w l r) (hf : BuildFacts B (toIn h)),
        WitLaws B (toIn h) ∧ (buildData hf).cyclic.HasFiniteRawType := by
  obtain ⟨w, hw, hp, -, laws⟩ := exists_fullWitness hd hS hFRT hs
  exact ⟨w, hw, hp, fun h hf => ⟨laws h, cyclic_rawType_of_witLaws (laws h) hf hFRT⟩⟩

section Replica

open SymPlGH.Decision.ReplicaDatum SymPlGH.TwoSorted.FramedCyclicPresentation

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}

/-- **The replica of a cyclic datum of finite raw type, with its replay banks** (Lemma 41.2 and
Section 14): the replica at roots of degree `d > 0` (`exists_replica`) has finite raw type, a
conjugation and the square roots in the field of its frame, and replay banks at its tag period and
the entry period of `C` (`banksOfCyclic`); its matrix, normalized source, fields and neutral tables
are the replicas of those of `C`, with the same tag period, framed orders and even datum. -/
theorem exists_replicaBanks (C : FramedCyclicPresentation D period) (raw : C.HasFiniteRawType)
    (hq : 0 < q) (d : ℕ) (hd : 0 < d) :
    ∃ (P' : Presentation (q ^ d) (q ^ d)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' period),
      D'.ConjugationRoots ∧ C'.HasFiniteRawType ∧ Nonempty (ReplayBanks D' C'.tagPeriod period) ∧
      (∀ x y, P'.field.complexEmbedding (D'.presentation.block x y) =
        ∏ i, P.field.complexEmbedding (D.presentation.block (digits q d x i) (digits q d y i))) ∧
      (∀ x y, C'.field.complexEmbedding
          (((D'.presentation.coefficientExtend C'.embed.toRingHom).edgeScaled C'.root⁻¹).block x y) =
        ∏ i, C.field.complexEmbedding
          (((D.presentation.coefficientExtend C.embed.toRingHom).edgeScaled C.root⁻¹).block
            (digits q d x i) (digits q d y i))) ∧
      (∀ μ, ∃ ν, D.residuePalette.left_grade ν = D'.residuePalette.left_grade μ ∧
        ∀ x, P'.field.complexEmbedding (D'.presentation.leftFields.get μ x) =
          ∏ i, P.field.complexEmbedding (D.presentation.leftFields.get ν (digits q d x i))) ∧
      (∀ ν, ∃ μ, D'.residuePalette.left_grade μ = D.residuePalette.left_grade ν ∧
        ∀ x, P'.field.complexEmbedding (D'.presentation.leftFields.get μ x) =
          ∏ i, P.field.complexEmbedding (D.presentation.leftFields.get ν (digits q d x i))) ∧
      (∀ μ, ∃ ν, D.residuePalette.right_grade ν = D'.residuePalette.right_grade μ ∧
        ∀ y, P'.field.complexEmbedding (D'.presentation.rightFields.get μ y) =
          ∏ i, P.field.complexEmbedding (D.presentation.rightFields.get ν (digits q d y i))) ∧
      (∀ ν, ∃ μ, D'.residuePalette.right_grade μ = D.residuePalette.right_grade ν ∧
        ∀ y, P'.field.complexEmbedding (D'.presentation.rightFields.get μ y) =
          ∏ i, P.field.complexEmbedding (D.presentation.rightFields.get ν (digits q d y i))) ∧
      C'.tagPeriod = C.tagPeriod ∧
      D'.leftFramedOrder = D.leftFramedOrder ∧ D'.rightFramedOrder = D.rightFramedOrder ∧
      (IsEvenDatum D period → IsEvenDatum D' period) ∧
      (∀ f ∈ C.leftNeutralTables, ∃ f' ∈ C'.leftNeutralTables, ∀ p,
        C'.field.complexEmbedding (f' p) =
          ∏ i, C.field.complexEmbedding (f (digits q d p.1 i, digits q d p.2 i))) ∧
      (∀ f' ∈ C'.leftNeutralTables, ∃ f ∈ C.leftNeutralTables, ∀ p,
        C'.field.complexEmbedding (f' p) =
          ∏ i, C.field.complexEmbedding (f (digits q d p.1 i, digits q d p.2 i))) := by
  obtain ⟨P', R', D', C', roots, block, source, left₁, left₂, right₁, right₂, tag, lo, ro, even,
    finite, neutral₁, neutral₂⟩ := C.exists_replica d hd
  have raw' := finite raw
  obtain ⟨banks, -⟩ := banksOfCyclic D' C' (pow_pos hq d) roots.1.choose roots.1.choose_spec raw'
  exact ⟨P', R', D', C', roots, raw', banks, block, source, left₁, left₂, right₁, right₂, tag, lo, ro,
    even, neutral₁, neutral₂⟩

end Replica

end SymPlGH.Decision.Even.Exist
