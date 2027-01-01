module

public import SymPlGH.Problem.Reverse.ReverseFacePaidGraph
public import SymPlGH.Problem.Reverse.ReverseFaceEqualitySleeve
public import SymPlGH.Problem.Reverse.ReverseBlackFaceWord
public import SymPlGH.Problem.Reverse.ReverseBlackFaceDrawing

/-!
# The paid value of the drawn face and sleeve graph

The graph is evaluated with all original row variables retained.
Every new column is summed at its own site. Each sleeve then pins its
own face visit to the original arrival colour. This preserves any
original unary or pin and keeps an exact factor per visit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open Matrix
open scoped Classical BigOperators

variable {O V : Type} [Fintype O] {tail : O → ℕ}
    (negative : ∀ o : O, Fin (tail o+1) → Bool) (arrive : ReverseFaceVisit tail → V)

variable {q : ℕ} (F : Matrix (Fin q) (Fin q) ℂ) (period : ℕ)

/-- The exact physical arm product with the original sites, copied
rim sites and private columns all still assigned. -/
def reversePaidFaceProduct (old : V → Fin q) (pin : ReverseFaceVisit tail → Fin q)
    (column : ReverseFaceVisit tail ⊕ ReversePaidFaceColumn negative → Fin q) : ℂ :=
  ∏ e : ReversePaidFaceEdge negative,
    F (Sum.elim old pin (reversePaidFaceSource negative arrive e))
      (column (reversePaidFaceTarget negative e)) ^ reversePaidFaceArmCopies negative period e

/-- The value of the paid face graph at a colouring of the original vertices, summed over the
    colours of the new vertices. -/
def reversePaidFaceAt (old : V → Fin q) : ℂ :=
  ∑ pin : ReverseFaceVisit tail → Fin q,
    ∑ column : ReverseFaceVisit tail ⊕ ReversePaidFaceColumn negative → Fin q,
      reversePaidFaceProduct negative arrive F period old pin column

/-- Sum first over the actual private columns on the same graph. -/
theorem reversePaidFace_sumColumns (old : V → Fin q) (pin : ReverseFaceVisit tail → Fin q) :
    (∑ column, reversePaidFaceProduct negative arrive F period old pin column) =
      (∏ a, reverseFaceSleeve F period (old (arrive a)) (pin a)) *
        ∏ o, ∏ c : ReverseFacePaidColumn (negative o),
          (reverseFaceColumnStar (negative o) c.val).bundledValue F period (fun i => pin ⟨o,i⟩) := by
  let factor : (ReverseFaceVisit tail ⊕ ReversePaidFaceColumn negative) → Fin q → ℂ :=
    Sum.elim (fun a r => F (old (arrive a)) r * F (pin a) r ^ (period-1))
      (fun c r => ∏ i, F (pin ⟨c.1,c.2.val.corner i⟩) r ^
        (reverseFaceColumnStar (negative c.1) c.2.val).copies period i)
  have columns (x : ReverseFaceVisit tail ⊕ ReversePaidFaceColumn negative → Fin q) :
      reversePaidFaceProduct negative arrive F period old pin x = ∏ c, factor c (x c) := by
    unfold reversePaidFaceProduct
    rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
    simp only [Fintype.prod_prod_type]
    congr 1
    · apply Finset.prod_congr rfl
      intro a _
      rw [Fintype.prod_bool]
      change F (pin a) (x (.inl a)) ^ (period-1) * F (old (arrive a)) (x (.inl a)) ^ 1 = _
      rw [pow_one]
      exact mul_comm _ _
  simp only [columns]
  rw [← Fintype.prod_sum (f := factor),Fintype.prod_sum_type]
  rw [Fintype.prod_sigma (fun c : ReversePaidFaceColumn negative => ∑ r, factor (.inr c) r)]
  rfl

variable (P : ProjectingHalf q)

/-- The charge of the actual selected fan columns. -/
def reversePaidFaceCharge (payment : ℂ) : ℂ :=
  ∏ o, P.scale⁻¹ ^ Fintype.card (ReverseFacePaidColumn (negative o)) *
    payment ^ (∑ c : ReverseFacePaidColumn (negative o),
      (reverseFaceColumnStar (negative o) c.val).conjugateCount)

/-- The plug-in value identity on each full original assignment. -/
theorem reversePaidFaceAt_cross_mul (G : Matrix (Fin q) (Fin q) ℂ)
    (triangle : TriangleLaw P.H G) (unitary : Gᴴ * G = 1)
    (payment : ℂ) (live : payment ≠ 0)
    (bundle : ∀ i j, star ((P.scale • G) i j) = payment * ((P.scale • G) i j) ^ (period-1))
    (old : V → Fin q) :
    ((q : ℂ)/payment) ^ Fintype.card (ReverseFaceVisit tail) *
      (∏ o, ∏ i, faceEdgeSign (negative o i)
        (P.H (old (arrive ⟨o,i⟩)) (old (arrive ⟨o,reverseFaceAdvance i⟩)))) =
      reversePaidFaceCharge negative P payment * reversePaidFaceAt negative arrive (P.scale • G) period old := by
  let body (pin : ReverseFaceVisit tail → Fin q) : ℂ :=
    ∏ o, ∏ c : ReverseFacePaidColumn (negative o),
      (reverseFaceColumnStar (negative o) c.val).bundledValue (P.scale • G) period (fun i => pin ⟨o,i⟩)
  have sleeves : reversePaidFaceAt negative arrive (P.scale • G) period old =
      ((q : ℂ)/payment) ^ Fintype.card (ReverseFaceVisit tail) * body (old ∘ arrive) := by
    simp_rw [reversePaidFaceAt,reversePaidFace_sumColumns]
    refine Eq.trans ?_ (reverseFaceSleeves_sum P G unitary period payment live bundle arrive old body)
    apply Finset.sum_congr
    · ext pin
      simp only [Finset.mem_univ]
    · intro _ _
      rfl
  have faceRead (o : O) :=
    reverseFace_originalWord_eq_paidColumns P G triangle (negative o) (fun i => old (arrive ⟨o,i⟩))
      period payment bundle
  simp_rw [faceRead]
  rw [Finset.prod_mul_distrib,sleeves]
  change _ * (reversePaidFaceCharge negative P payment * body (old ∘ arrive)) = _
  ring

variable [Fintype V]

/-- Each original weight stays at its original site. This includes
arbitrary pin restrictions on an ordered subset of the old sites. -/
def reversePaidFaceValue (weight : V → Fin q → ℂ) : ℂ :=
  ∑ old : V → Fin q, reversePaidFaceAt negative arrive F period old * ∏ v, weight v (old v)

end SymPlGH.ProjectingSpider

namespace SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing

open SymPlGH.ProjectingSpider Matrix
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open scoped Classical BigOperators

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
    [DecidableEq (Dart E)] (R : RotationRows G)
local notation "face" => R.rotation * reversePerm E

/-- The global weighted value on the actual signed black occurrence
roster. Every original edge contributes once, and each paid sleeve
contributes the same power regardless of repeated vertex names. -/
theorem reverseBlackFaceValue_cross_mul {q : ℕ} (P : ProjectingHalf q)
    (B : Matrix (Fin q) (Fin q) ℂ) (triangle : TriangleLaw P.H B) (unitary : Bᴴ * B = 1)
    (period : ℕ) (payment : ℂ) (live : payment ≠ 0)
    (bundle : ∀ i j, star ((P.scale • B) i j) = payment * ((P.scale • B) i j) ^ (period-1))
    (black : Dart E → Bool) [DisplacedBlackOrbitRoots (R.rotation * reversePerm E) black]
    (stable : ∀ a, black ((R.rotation * reversePerm E) a) = black a)
    (contrasts : ∀ a, black (reversePerm E a) = !black a)
    (negative : E → Bool) (weight : V → Fin q → ℂ) :
    let signed := reverseBlackFaceSign R black stable negative
    let arrive := reverseBlackFaceArrival (R := R) black stable
    ((q : ℂ)/payment) ^ Fintype.card (DisplacedBlackVisit face black) *
      (∑ old : V → Fin q, (∏ e, faceEdgeSign (negative e) (P.H (old (G.src e)) (old (G.dst e)))) *
        ∏ v, weight v (old v)) =
      reversePaidFaceCharge signed P payment * reversePaidFaceValue signed arrive (P.scale • B) period weight := by
  intro signed arrive
  rw [reversePaidFaceValue,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro old _
  rw [← mul_assoc,← mul_assoc,← reverseBlackFaceWord_product R black stable P contrasts negative old]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  exact reversePaidFaceAt_cross_mul signed arrive period P B triangle unitary payment live bundle old

end SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
