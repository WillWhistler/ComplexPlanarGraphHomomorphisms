module

public import SymPlGH.Hardness.Ordinary.CableUnary
public import SymPlGH.Hardness.Ordinary.MomentBlock

/-!
# The active block of a cable

See Lemma 37.2.

The selected pump divided by its scale is `[same F] T_i(x, y)`, an
adjoinable class matrix (`pumpLabel_exists`: the pump is a nonzero multiple of
the class matrix of an even actual binary). The active block of a cable is the
crossing of Lemma 32.4 with the base links `T` and `E` (`isingGadget`): its value
is `[same F] T_i(x₀, x₁) [o₀ ~O o₁]` up to the constant, which is
`w^{-2} T_i(x₀, x₁)` on the pairs of the cable (`liftedIsing`).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSimpArgs false

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary PlanarCounting.Statement SymPlGH.Drawn SymPlGH.Cable
open scoped ComplexConjugate

variable {q : ℕ} {P : SymPlGH.GHStatement.Presentation q} {L : OrdLift P}
  {X : Matrix (Fin L.order) (Fin L.order) ℝ} (C : SeparatedChart P L X)
variable {m : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar}

/-- The selected pump divided by its scale: `[same F] T_i(x, y)`. -/
def pumpBlock (u v : Fin L.order) : ℂ :=
  if SameF C u v then (ising (C.ρ (C.label u).1) (C.label u).2.2.1 (C.label v).2.2.1 : ℂ) else 0

/-- The selected pump is its scale times the pump block. -/
theorem pump_eq_scale (u v : Fin L.order) : (X u v : ℂ) = C.scale * pumpBlock C u v := by
  rw [C.pump_form u v]
  unfold pumpBlock ising
  split_ifs <;> simp_all [SameF]

/-- **The pump block is an adjoinable class matrix**, with any algebraic
factor. -/
theorem pumpLabel_exists (hX : ClassActualPump P L X) {κ : ℂ} (hκ : IsAlgebraic ℚ κ) :
    ∃ R₀ : Matrix (Fin L.order) (Fin L.order) Qbar, ClassAdjoinable L R₀ ∧
      ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R₀ u v) = κ * pumpBlock C u v := by
  obtain ⟨-, T, hT, c, hc, hres⟩ := hX
  have read : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (P.field.intoQbar (res P L T u v)) =
      c * (X u v : ℂ) := fun u v => by
    have := congrFun (congrFun hres u) v
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe] at this
    exact this
  let u₀ : Fin L.order := ⟨0, L.order_pos⟩
  have hdiag : pumpBlock C u₀ u₀ = 1 := by
    unfold pumpBlock ising; simp [SameF]
  have hz : SymPlGH.Bridge.qbarComplexEmbedding (P.field.intoQbar (res P L T u₀ u₀)) = c * C.scale := by
    rw [read, pump_eq_scale, hdiag, mul_one]
  have hcs : c * (C.scale : ℂ) ≠ 0 := mul_ne_zero hc (by exact_mod_cast C.scale_pos.ne')
  obtain ⟨γ, hγ⟩ := exists_qbar_reading hκ
  refine ⟨(γ * (P.field.intoQbar (res P L T u₀ u₀))⁻¹) • (res P L T).map P.field.intoQbar,
    ClassAdjoinable.actual hT _, fun u v => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_mul, map_inv₀, hγ, hz, Matrix.map_apply, read,
    pump_eq_scale]
  have hs : (C.scale : ℂ) ≠ 0 := by exact_mod_cast C.scale_pos.ne'
  field_simp

/-- The labels of the active block. -/
structure IsingIndex (C : SeparatedChart P L X) (R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar)
    extends BasicIndex C R where
  iT : Fin m
  readT : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iT u v) =
    ((fibreSize C : ℂ) ^ 2 * (crossConst C * C.h))⁻¹ * pumpBlock C u v

/-- Every scalar multiple of the pump block is blind to the hidden coordinate. -/
theorem pumpBlock_blind (c : ℂ) : HiddenBlind C fun u v => c * pumpBlock C u v := by
  intro u i p y a a'
  simp [pumpBlock, SameF, label_colour]

/-- Summing a hidden-blind binary against the E-code recovers it. -/
theorem sum_blind_eCode (A : Fin L.order → Fin L.order → ℂ) (hA : HiddenBlind C A) (u u' : Fin L.order) :
    (∑ i, ∑ p, ∑ y, A u (colour C i p y (hidden0 C)) * eCode C u' (colour C i p y (hidden0 C))) = A u u' := by
  obtain ⟨⟨i₀, p₀, y₀, a₀⟩, rfl⟩ : ∃ l, C.label.symm l = u' := ⟨C.label u', by simp⟩
  have hu : C.label.symm (i₀, p₀, y₀, a₀) = colour C i₀ p₀ y₀ a₀ := rfl
  rw [hu, hA u i₀ p₀ y₀ a₀ (hidden0 C)]
  rw [Finset.sum_eq_single i₀, Finset.sum_eq_single p₀, Finset.sum_eq_single y₀]
  · simp [eCode, SameE, SameF, label_colour]
  · intro y _ hy; simp [eCode, SameE, SameF, label_colour, hy, Ne.symm hy]
  · simp
  · intro p _ hp
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [eCode, SameE, SameF, label_colour, hp, Ne.symm hp]
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun y _ => ?_
    simp [eCode, SameE, SameF, label_colour, hi, Ne.symm hi]
  · simp

/-- **The drawing of the active block**: the crossing with base links `T`, `E`. -/
def isingGadget (Lb : ChartLabels L R) (ii : IsingIndex C R) : Gadget Lb.nb 4 :=
  crossGadget Lb ![Lb.lab ii.iT, Lb.lab ii.iO, Lb.lab ii.iE, Lb.lab ii.iO]

/-- The Ising gadget of a cable reads as the Ising block on cable colours. -/
theorem ising_read (Lb : ChartLabels L R) (ii : IsingIndex C R) (b : Cable C)
    (x : Fin 2 → Fin (Fintype.card (Fin 2 → Fin L.order))) :
    Lb.F.complexEmbedding (gadgetTable C Lb ii.toCodeIndex b false (n := 2) (isingGadget C Lb ii) x) =
      ((fibreSize C : ℂ) ^ 2)⁻¹ * pumpBlock C (cableColour L (x 0) 0) (cableColour L (x 1) 0) *
        oCode C (cableColour L (x 0) 1) (cableColour L (x 1) 1) := by
  unfold gadgetTable isingGadget
  rw [pins_left']
  rw [crossGadget_read C Lb ii.iT ii.iO ii.iE
    (fun u v => ((fibreSize C : ℂ) ^ 2 * (crossConst C * C.h))⁻¹ * pumpBlock C u v)
    (fun u v => 1 * eCode C u v) (fun u v => by rw [ii.readT])
    (fun u v => by rw [ii.readE]; simp [eCode]) ii.readO]
  rw [crossForm_eq C _ _ (pumpBlock_blind C _) (eCode_blind C _)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, one_mul]
  rw [sum_blind_eCode C _ (pumpBlock_blind C _)]
  have hN : crossConst C * C.h ≠ 0 := by
    have hs : (C.s : ℂ) ≠ 0 := by exact_mod_cast C.s_pos.ne'
    have : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
    unfold crossConst
    exact mul_ne_zero (mul_ne_zero this (mul_ne_zero (mul_ne_zero (h_ne_zero C) hs)
      (pow_ne_zero _ two_ne_zero))) (h_ne_zero C)
  have hw : (fibreSize C : ℂ) ≠ 0 := by
    have h1 := C.two_le_h; have h2 := C.s_pos
    exact_mod_cast (show fibreSize C ≠ 0 from
      Nat.mul_ne_zero (by omega) (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by positivity)) (by omega)))
  have hc : crossConst C ≠ 0 := left_ne_zero_of_mul hN
  have hh := h_ne_zero C
  field_simp

/-- The pump block vanishes across base blocks. -/
theorem pumpBlock_eq_zero {u v : Fin L.order} (h : baseBlock C u ≠ baseBlock C v) : pumpBlock C u v = 0 := by
  unfold pumpBlock
  rw [ite_eq_right_iff]
  rintro ⟨h1, h2⟩
  exact absurd (show baseBlock C u = baseBlock C v by simp [baseBlock, h1, h2]) h

/-- **The active block of a cable** (Lemma 37.3). -/
def liftedIsing (Lb : ChartLabels L R) (ii : IsingIndex C R) (b : Cable C) :
    LiftedAtom (cableSetting C Lb ii.toCodeIndex b) 2 (isingTensor C b.1) where
  table := gadgetTable C Lb ii.toCodeIndex b false (n := 2) (isingGadget C Lb ii)
  draw := gadgetDrawing C Lb ii.toCodeIndex b false (n := 2) (isingGadget C Lb ii)
  conn := gadgetDrawing_conn C Lb ii.toCodeIndex b false (n := 2) _
    (drawingConn_of_linked _ (crossGadget_linked Lb _))
  bal := gadgetDrawing_balanced C Lb ii.toCodeIndex b false (n := 2) _
    (crossGadget_tallied Lb _ (by intro j; fin_cases j <;> simp [Lb.labCharge]))
  local₀ x hx := by
    refine eq_zero_of_embedding ((ising_read C Lb ii b x).trans ?_)
    rw [mul_eq_zero, mul_eq_zero]; exact Or.inl (Or.inr (pumpBlock_eq_zero C (fin2_ne hx)))
  local₁ x hx := by
    refine eq_zero_of_embedding ((ising_read C Lb ii b x).trans ?_)
    rw [mul_eq_zero]; exact Or.inr (oCode_eq_zero C (fin2_ne hx))
  restrict y := by
    refine (ising_read C Lb ii b _).trans ?_
    rw [colour_emb', colour_emb', oCode_blockPair, mul_one]
    simp only [pumpBlock, isingTensor, blockPairColour, Matrix.cons_val_zero, label_colour, SameF, and_self,
      ite_true, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero, List.getD_cons_succ, κ_eq]
    rw [show ((cableSetting C Lb ii.toCodeIndex b).w : ℂ) = fibreSize C from rfl, inv_pow]
    rfl

end SymPlGH.Hardness.Ordinary.Moments
