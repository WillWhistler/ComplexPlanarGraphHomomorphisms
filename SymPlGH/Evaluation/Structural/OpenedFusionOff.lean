module

public import SymPlGH.Evaluation.Structural.OpenedFiniteType
public import SymPlGH.Evaluation.Structural.OpenedFusionTable

/-!
# The fusion table `off` on a unit component

See Lemma 17.15. The cup table and the Gram table are reads of closed
point-conditioned diagrams, so their pointwise powers have finitely many rays (5.2:
`cupRead_finitePowers`, `gramRead_finitePowers`). With the closure, the exposed row, the vacuum
row, the symmetry of the vacuum projector, the Frobenius identity of COPY and the bent row, the
closed-read argument gives the fusion table: `P̂_c Δ (P̂_a ⊗ P̂_b) = 0` unless `c = f(a, b)`, with
the vacuum label as right unit (`exists_off`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

/-- The monoidal structure on `K.Opened₁`. -/
local instance foInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance foInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance foInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib
/-- The braiding on `K.Opened₁`. -/
local instance foInst4 : BraidedCategory K.Opened₁ := K.openedBraided

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal

attribute [local instance] strandPairingC

/-- The opened projector without its normalization, `(q_a ⊗ 1) ρ`. -/
abbrev readAtC (a : K.Point) : K.strandC χ ⟶ K.strandC χ :=
  (λ_ (K.strandC χ)).inv ≫ (K.codePointC χ a ▷ K.strandC χ) ≫ K.inComponent χ (readerRange Φ Kin)

/-- The square of the square root of `d` is `d`. -/
theorem sqrt_mul_sqrt (d : ℕ) : ((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ) = d := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast]

variable {copy_mem : copyMatrix (Fin (F₁.dim ())) ∈
    F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ()))}
  (L : CodeLibrary Φ Kin copy_mem) (hcopy : K.PointCopy χ)

set_option maxHeartbeats 1600000 in
include L hcopy in
/-- **The cup table has finite type** (Lemma 17.15 with 5.2). -/
theorem cupRead_finitePowers (d : ℕ) (hd : 0 < d) :
    (projectiveRay ℂ '' Set.range (fun n : ℕ =>
      (fun p : K.Point × K.Point => cupRead (K.componentClosedRead χ).toPositiveRead (K.projC χ d) p.1 p.2) ^
        (n + 1))).Finite := by
  let PL := K.componentPointLibrary χ L hcopy
  have hR : PL.mem (K.inComponent χ (readerRange Φ Kin)) := K.memC_inC χ L L.reader
  have hη : PL.mem (K.inComponent χ (strandCup Φ)) := K.memC_inC χ L L.cup
  have hη' : PL.mem ((K.componentDagger χ).adjoint (K.inComponent χ (strandCup Φ))) := by
    rw [inComponent_adjoint]
    exact K.memC_inC χ L L.cup_adjoint
  have c2 := PL.coded_whiskerRight .point (K.strandC χ)
    (PL.coded_point (X := K.strandC χ) (Y := K.strandC χ) _ hR)
  have c3 := PL.coded_whiskerLeft .point (K.strandC χ)
    (PL.coded_point (X := K.strandC χ) (Y := K.strandC χ) _ hR)
  have c4 := PL.coded_const _ hη'
  have c1 := PL.coded_const _ hη
  have c34 := PL.coded_comp _ _ c3 c4
  have c234 := PL.coded_comp _ _ c2 c34
  have c1234 := PL.coded_comp _ _ c1 c234
  have fin := PL.finitePowers_of_coded (K.componentClosedRead χ) _ c1234
    (fun p : K.Point × K.Point => ((((), p.2), p.1), ()))
  have hdne : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h := finitePowers_reindex _ id (d : ℂ) hdne fin
  have key (a b : K.Point) : cupRead (K.componentClosedRead χ).toPositiveRead (K.projC χ d) a b =
      (d : ℂ) * (K.componentClosedRead χ).toPositiveRead.read (η_ (K.strandC χ) (K.strandC χ) ≫
        (K.readAtC χ a ▷ K.strandC χ) ≫ (K.strandC χ ◁ K.readAtC χ b) ≫
          (K.componentDagger χ).adjoint (η_ (K.strandC χ) (K.strandC χ))) := by
    have e : η_ (K.strandC χ) (K.strandC χ) ≫ (K.projC χ d a ⊗ₘ K.projC χ d b) ≫
        (K.componentDagger χ).adjoint (η_ (K.strandC χ) (K.strandC χ)) =
        (d : ℂ) • (η_ (K.strandC χ) (K.strandC χ) ≫ (K.readAtC χ a ▷ K.strandC χ) ≫
          (K.strandC χ ◁ K.readAtC χ b) ≫ (K.componentDagger χ).adjoint (η_ (K.strandC χ) (K.strandC χ))) := by
      rw [projC_eq, projC_eq, MonoidalCategory.tensorHom_def]
      simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
        Linear.comp_smul, smul_smul, sqrt_mul_sqrt, Category.assoc]
    unfold cupRead
    rw [e, map_smul, smul_eq_mul]
  have hfun : (fun p : K.Point × K.Point => cupRead (K.componentClosedRead χ).toPositiveRead (K.projC χ d) p.1 p.2) =
      (fun p => (d : ℂ) * (K.componentClosedRead χ).toPositiveRead.read (η_ (K.strandC χ) (K.strandC χ) ≫
        (K.readAtC χ p.1 ▷ K.strandC χ) ≫ (K.strandC χ ◁ K.readAtC χ p.2) ≫
          (K.componentDagger χ).adjoint (η_ (K.strandC χ) (K.strandC χ)))) :=
    funext fun p => key p.1 p.2
  rw [hfun]
  exact h

set_option maxHeartbeats 1600000 in
include L hcopy in
/-- **The Gram table has finite type** (Lemma 17.15 with 5.2). -/
theorem gramRead_finitePowers (hc : CapReading (Φ := Φ) (Kin := Kin)) (d : ℕ) (hd : 0 < d)
    (hm : K.ReaderAction d) :
    (projectiveRay ℂ '' Set.range (fun n : ℕ =>
      (fun p : K.Point × K.Point × K.Point =>
        gramRead (K.componentClosedRead χ).toPositiveRead (K.projC χ d) (K.copyC χ copy_mem) p) ^ (n + 1))).Finite := by
  let PL := K.componentPointLibrary χ L hcopy
  have hR : PL.mem (K.inComponent χ (readerRange Φ Kin)) := K.memC_inC χ L L.reader
  have hη : PL.mem (K.inComponent χ (strandCup Φ)) := K.memC_inC χ L L.cup
  have hη' : PL.mem ((K.componentDagger χ).adjoint (K.inComponent χ (strandCup Φ))) := by
    rw [inComponent_adjoint]
    exact K.memC_inC χ L L.cup_adjoint
  have hΔ : PL.mem (K.copyC χ copy_mem) := K.memC_inC χ L L.copy
  have hΔ' : PL.mem ((K.componentDagger χ).adjoint (K.copyC χ copy_mem)) := by
    rw [inComponent_adjoint]
    exact K.memC_inC χ L L.copy_adjoint
  have g1 := PL.coded_point (X := K.strandC χ) (Y := K.strandC χ) _ hR
  have g4 := PL.coded_point (X := K.strandC χ) (Y := K.strandC χ) _ hR
  have g2 := PL.coded_whiskerRight .point (K.strandC χ)
    (PL.coded_point (X := K.strandC χ) (Y := K.strandC χ) _ hR)
  have g3 := PL.coded_whiskerLeft .point (K.strandC χ)
    (PL.coded_point (X := K.strandC χ) (Y := K.strandC χ) _ hR)
  have gΔ := PL.coded_const _ hΔ
  have gΔ' := PL.coded_const _ hΔ'
  have y5 := PL.coded_comp _ _ gΔ' g4
  have y4 := PL.coded_comp _ _ g3 y5
  have y3 := PL.coded_comp _ _ g2 y4
  have y2 := PL.coded_comp _ _ gΔ y3
  have y1 := PL.coded_comp _ _ g1 y2
  have yV := PL.coded_whiskerRight _ (K.strandC χ) y1
  have z2 := PL.coded_comp _ _ yV (PL.coded_const _ hη')
  have z1 := PL.coded_comp _ _ (PL.coded_const _ hη) z2
  have fin := PL.finitePowers_of_coded (K.componentClosedRead χ) _ z1
    (fun p : K.Point × K.Point × K.Point =>
      (((), (((((p.1, ()), p.2.2), p.2.1), ()), p.1)), ()))
  have hdne : ((d : ℂ) * d) ≠ 0 := by
    have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    exact mul_ne_zero this this
  have h := finitePowers_reindex _ id ((d : ℂ) * d) hdne fin
  have key (c a b : K.Point) :
      gramRead (K.componentClosedRead χ).toPositiveRead (K.projC χ d) (K.copyC χ copy_mem) (c, a, b) =
      ((d : ℂ) * d) * (K.componentClosedRead χ).toPositiveRead.read (η_ (K.strandC χ) (K.strandC χ) ≫
        ((K.readAtC χ c ≫ (K.copyC χ copy_mem ≫ (K.readAtC χ a ▷ K.strandC χ ≫
          (K.strandC χ ◁ K.readAtC χ b ≫ ((K.componentDagger χ).adjoint (K.copyC χ copy_mem) ≫
            K.readAtC χ c))))) ▷ K.strandC χ) ≫
          (K.componentDagger χ).adjoint (η_ (K.strandC χ) (K.strandC χ))) := by
    rw [gramRead_eq (K.componentClosedRead χ).toPositiveRead (K.projC χ d) (fun a => projC_adjoint χ hc d a)
      (projC_mul K χ d hd hm)]
    have e : K.projC χ d c ≫ (K.copyC χ copy_mem ≫ (K.projC χ d a ⊗ₘ K.projC χ d b) ≫
        (K.componentDagger χ).adjoint (K.copyC χ copy_mem)) ≫ K.projC χ d c =
        ((d : ℂ) * d) • (K.readAtC χ c ≫ (K.copyC χ copy_mem ≫ (K.readAtC χ a ▷ K.strandC χ ≫
          (K.strandC χ ◁ K.readAtC χ b ≫ ((K.componentDagger χ).adjoint (K.copyC χ copy_mem) ≫
            K.readAtC χ c))))) := by
      rw [projC_eq, projC_eq, projC_eq, MonoidalCategory.tensorHom_def]
      simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
        Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
      rw [← mul_assoc, sqrt_mul_sqrt, mul_assoc, sqrt_mul_sqrt]
    rw [e, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, map_smul,
      smul_eq_mul]
  have hfun : (fun p : K.Point × K.Point × K.Point =>
      gramRead (K.componentClosedRead χ).toPositiveRead (K.projC χ d) (K.copyC χ copy_mem) p) =
      (fun p => ((d : ℂ) * d) * (K.componentClosedRead χ).toPositiveRead.read (η_ (K.strandC χ) (K.strandC χ) ≫
        ((K.readAtC χ p.1 ≫ (K.copyC χ copy_mem ≫ (K.readAtC χ p.2.1 ▷ K.strandC χ ≫
          (K.strandC χ ◁ K.readAtC χ p.2.2 ≫ ((K.componentDagger χ).adjoint (K.copyC χ copy_mem) ≫
            K.readAtC χ p.1))))) ▷ K.strandC χ) ≫
          (K.componentDagger χ).adjoint (η_ (K.strandC χ) (K.strandC χ)))) :=
    funext fun p => key p.1 p.2.1 p.2.2
  rw [hfun]
  exact h

include L hcopy in
/-- **The fusion table `off` on a unit component** (Lemma 17.15): `P̂_c Δ (P̂_a ⊗ P̂_b) = 0`
unless `c = f(a, b)`, with the vacuum label as right unit. -/
theorem exists_off (hc : CapReading (Φ := Φ) (Kin := Kin)) (d : ℕ) (hd : 0 < d)
    (hm : K.ReaderAction d) (hu : K.UnitReading d)
    (closure : K.OpenedClosure χ d)
    (exposed : ∀ a, K.copyC χ copy_mem ≫ (K.projC χ d a ▷ K.strandC χ) ≫
      (K.componentDagger χ).adjoint (K.copyC χ copy_mem) = ((Fintype.card K.Point : ℂ))⁻¹ • 𝟙 _)
    (vacuum : VacuumRowReading (Kin := Kin) copy_mem d (Fintype.card K.Point))
    (cupVacuum : CupVacuumReading (Kin := Kin))
    (frobenius : FrobeniusReading (Φ := Φ) copy_mem)
    (κ : ℂ) (hκ : ((Real.sqrt d : ℝ) : ℂ) * κ = ((Fintype.card K.Point : ℂ))⁻¹)
    (bent : BentRowReading (Kin := Kin) copy_mem κ) :
    ∃ out : K.Point → K.Point → K.Point,
      (∀ a b c, c ≠ out a b →
        K.projC χ d c ≫ (K.copyC χ copy_mem ≫ (K.projC χ d a ⊗ₘ K.projC χ d b)) = 0) ∧
      (∀ a, out a K.vac = a) ∧
      (∀ a b, K.projC χ d (out a b) ≫ (K.copyC χ copy_mem ≫
        (K.projC χ d a ⊗ₘ K.projC χ d b)) ≠ 0) ∧
      ∀ c a b, gramRead (K.componentClosedRead χ).toPositiveRead (K.projC χ d) (K.copyC χ copy_mem) (c, a, b) =
        if c = out a b then (d : ℂ) * ((Fintype.card K.Point : ℂ))⁻¹ else 0 :=
  K.exists_off_of_component χ copy_mem hc d hd hm hu closure exposed
    (K.vacuumRow_of χ copy_mem d _ vacuum) (K.cupVacuum_of χ d cupVacuum)
    (K.frobenius_of χ copy_mem frobenius)
    (fun b => (K.bentRow_of χ copy_mem d κ bent b).trans (by rw [hκ]))
    (K.cupRead_finitePowers χ L hcopy d hd) (K.gramRead_finitePowers χ L hcopy hc d hd hm)

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
