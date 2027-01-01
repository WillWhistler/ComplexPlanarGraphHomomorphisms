module

public import SymPlGH.Hardness.Ordinary.CableFourBlock
public import SymPlGH.Hardness.Ordinary.CableIsing
public import SymPlGH.Hardness.Ordinary.CableEq3
public import SymPlGH.Hardness.Ordinary.MomentCableLift

/-!
# The lifted atoms of every cable

See Lemmas 37.2 and 37.4. On every cable of a
separated chart the width-two setting (`cableSetting`) carries lifted drawings
of the cabled unary (`liftedUnary`), the active block (`liftedIsing`), the
four-root tensor and its conjugate mirror (`liftedFour`), `eq3`
(`liftedEq3`), the zero binary (`liftedZero`) and the identity
(`liftedIdentity`), over one finite family of adjoinable class matrices: the
codes `E, F, O, G`, scaled copies of `E`, the pump block and the field pair
(`cableLiftStatement_holds`). With it the supported form of the moments
follows from the crossed test, the graph writer and its open form, the
Holant product interpolation and the plane statements for two roots
(`momentFormTheorem_of_lifts`).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSimpArgs false

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Sorted.Cycles PlanarCounting.Statement SymPlGH.GHStatement
open scoped ComplexConjugate

variable {h e : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation}

/-- A lifted atom depends on its tensor only through the lists of its arity. -/
def LiftedAtom.congr {S : CableSetting host F e} {n : ℕ} {f g : SymPlGH.Hardness.Sorted.Cycles.Tensor e} (A : LiftedAtom S n f)
    (hfg : ∀ l : List (PlanarHom.Boolean.Cube e), l.length = n → f l = g l) : LiftedAtom S n g where
  table := A.table
  draw := A.draw
  conn := A.conn
  bal := A.bal
  local₀ := A.local₀
  local₁ := A.local₁
  restrict y := by rw [A.restrict y, hfg _ (List.length_ofFn)]

/-- The values of a lifted tensor lie in the field of the setting. -/
theorem LiftedAtom.mem_coeffField {S : CableSetting host F e} {n : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor e} (A : LiftedAtom S n f)
    (l : List (PlanarHom.Boolean.Cube e)) (hl : l.length = n) : f l ∈ coeffField F := by
  have hsurj : ∀ z, ∃ i, S.κ i = z := by
    intro z
    by_contra hz
    push Not at hz
    have h0 : Fintype.card {i // S.κ i = z} = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun i => hz i.1 i.2⟩
    rw [S.fib z] at h0
    exact S.hw (by rw [h0]; simp)
  choose sec hsec using hsurj
  let y : Fin n → Fin S.d' := fun j => sec (l.get ⟨j, by omega⟩)
  have hy : List.ofFn (fun j => S.κ (y j)) = l := by
    apply List.ext_get (by simp [hl])
    intro j h1 h2
    simp [y, hsec]
  have hr := A.restrict y
  rw [hy] at hr
  have hwn : S.w ≠ 0 := fun h0 => S.hw (by rw [h0]; simp)
  have hwc : (S.w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hwn
  refine ⟨(S.w : F.K) ^ n * A.table (fun j => (S.emb (y j)).val), ?_⟩
  rw [map_mul, map_pow, map_natCast, hr, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hwc), one_mul]

section Chart

variable {q : ℕ} {P : SymPlGH.GHStatement.Presentation q} {L : OrdLift P}
  {X : Matrix (Fin L.order) (Fin L.order) ℝ} (C : SeparatedChart P L X)

/-- Every natural number is algebraic. -/
theorem isAlgebraic_nat' (k : ℕ) : IsAlgebraic ℚ (k : ℂ) := isAlgebraic_natCast k

/-- The crossing constant is algebraic. -/
theorem crossConst_isAlgebraic : IsAlgebraic ℚ (crossConst C) := by
  unfold crossConst
  exact (isAlgebraic_nat' _).mul (((isAlgebraic_nat' _).mul (isAlgebraic_nat' _)).mul
    (by simpa using (isAlgebraic_nat' (2 ^ C.e))))

/-- A scaled exact code. -/
theorem scaled_code {S' : Fin L.order → Fin L.order → Prop} [∀ u v, Decidable (S' u v)]
    (h : ExactAdjoinable L (fun u v => if S' u v then 1 else 0)) {κ : ℂ} (hκ : IsAlgebraic ℚ κ) :
    ∃ R₀ : Matrix (Fin L.order) (Fin L.order) Qbar, ClassAdjoinable L R₀ ∧
      ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R₀ u v) = if S' u v then κ else 0 := by
  obtain ⟨R₀, hR₀, read⟩ := h
  obtain ⟨γ, hγ⟩ := exists_qbar_reading hκ
  refine ⟨γ • R₀, hR₀.smul γ, fun u v => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, hγ, read]
  split_ifs <;> simp_all

/-- An exactly adjoinable relation indicator is read by an algebraic matrix. -/
theorem exact_code {S' : Fin L.order → Fin L.order → Prop} [∀ u v, Decidable (S' u v)]
    (h : ExactAdjoinable L (fun u v => if S' u v then 1 else 0)) :
    ∃ R₀ : Matrix (Fin L.order) (Fin L.order) Qbar, ClassAdjoinable L R₀ ∧
      ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R₀ u v) = if S' u v then 1 else 0 := by
  obtain ⟨R₀, hR₀, read⟩ := h
  exact ⟨R₀, hR₀, fun u v => by rw [read]; split_ifs <;> simp_all⟩

/-- The four-root constant is algebraic. -/
theorem fourConst_isAlgebraic : IsAlgebraic ℚ (fourConst C) := by
  unfold fourConst
  exact (((((isAlgebraic_nat' _).pow _).mul ((isAlgebraic_nat' _).pow _)).mul (crossConst_isAlgebraic C)).mul
    ((isAlgebraic_nat' _).pow _)).mul (isAlgebraic_nat' _) |>.mul (by simpa using (isAlgebraic_nat' (2 ^ C.e)))

/-- Members of the core palette equal their conjugate mirrors on lists of their arity. -/
theorem mirror_core {n k : ℕ} {b : Cable C} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor C.e}
    (hf : f ∈ blockPaletteCore C n b k) (l : List (PlanarHom.Boolean.Cube C.e)) (hl : l.length = k) :
    mirrorT f l = f l := by
  unfold blockPaletteCore at hf
  split_ifs at hf with h1 h2 h4
  · subst h1; rw [Set.mem_singleton_iff] at hf; subst hf; exact mirror_unary C n b l hl
  · subst h2; rw [Set.mem_singleton_iff] at hf; subst hf; exact mirror_ising C b.1 l hl
  · subst h4
    rcases hf with rfl | rfl
    · exact mirror_fourTensor C n b l hl
    · have := mirror_fourTensor C n b l.reverse (by simpa using hl)
      simp only [mirrorT, List.reverse_reverse, Complex.conj_conj] at this ⊢
      rw [← this, Complex.conj_conj]
  · exact absurd hf (Set.notMem_empty f)

end Chart

/-- **The lifted atoms of every cable** (Lemmas 37.3 and 37.5). -/
theorem cableLiftStatement_holds : CableLiftStatement := by
  intro q P L hdiag _ _ X hX C n _ b _
  have hA := hX.1
  obtain ⟨RE, hRE, rE⟩ := exact_code (sameE_exactAdjoinable C hA)
  obtain ⟨RF, hRF, rF⟩ := exact_code (sameF_exactAdjoinable C hA)
  obtain ⟨RO, hRO, rO⟩ := exact_code (sameO_exactAdjoinable C hA)
  obtain ⟨RG, hRG, rG⟩ := exact_code (sameG_exactAdjoinable C hA)
  have aw : IsAlgebraic ℚ (fibreSize C : ℂ) := isAlgebraic_nat' _
  have ah : IsAlgebraic ℚ (C.h : ℂ) := isAlgebraic_nat' _
  have aS : IsAlgebraic ℚ (outerSize C : ℂ) := isAlgebraic_nat' _
  have aN := crossConst_isAlgebraic C
  obtain ⟨REs, hREs, rEs⟩ := scaled_code (sameE_exactAdjoinable C hA) ((aN.mul ah).inv)
  obtain ⟨RZ, hRZ, rZ⟩ := scaled_code (sameE_exactAdjoinable C hA) (isAlgebraic_zero (R := ℚ) (A := ℂ))
  obtain ⟨RE3, hRE3, rE3⟩ := scaled_code (sameE_exactAdjoinable C hA) (((aw.pow 3).mul (ah.mul aS)).inv)
  obtain ⟨RE4, hRE4, rE4⟩ := scaled_code (sameE_exactAdjoinable C hA) (fourConst_isAlgebraic C).inv
  obtain ⟨RT, hRT, rT⟩ := pumpLabel_exists C hA (((aw.pow 2).mul (aN.mul ah)).inv)
  obtain ⟨RΦ, hRΦ, rΦ⟩ := phiClass_adjoinable P L hdiag n
  obtain ⟨γU, hγU⟩ := exists_qbar_reading ((aw.mul (aN.mul ah)).inv)
  let R : Fin 11 → Matrix (Fin L.order) (Fin L.order) Qbar :=
    ![RE, RF, RO, REs, RZ, RT, RE3, RG, γU • RΦ, RE4, RΦ]
  have hR : ∀ j, ClassAdjoinable L (R j) := by
    intro j
    fin_cases j
    exacts [hRE, hRF, hRO, hREs, hRZ, hRT, hRE3, hRG, hRΦ.smul γU, hRE4, hRΦ]
  obtain ⟨Lb⟩ := exists_chartLabels L R hR
  let ci : CodeIndex C R := ⟨1, 2, rF, rO⟩
  let bi : BasicIndex C R :=
    { toCodeIndex := ci, iE := 0, iEs := 3, iZero := 4, readE := rE, readEs := rEs,
      readZero := fun u v => by
        show SymPlGH.Bridge.qbarComplexEmbedding (RZ u v) = 0
        rw [rZ]; split_ifs <;> rfl }
  let ii : IsingIndex C R := { toBasicIndex := bi, iT := 5, readT := rT }
  let ei : Eq3Index C R := { toBasicIndex := bi, iE3 := 6, readE3 := rE3 }
  let fi : FourIndex C R n := { toBasicIndex := bi, iE4 := 9, iPhi4 := 10, readE4 := rE4, readPhi4 := rΦ }
  let ui : UnaryIndex C R n :=
    { toCodeIndex := ci, iG := 7, iPhi := 8, readG := rG,
      readPhi := fun u v => by
        show SymPlGH.Bridge.qbarComplexEmbedding (γU * RΦ u v) = _
        rw [map_mul, hγU, rΦ]
        rfl }
  have pal : ∀ {k : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor C.e}, f ∈ blockPaletteCore C n b k →
      Nonempty (LiftedAtom (cableSetting C Lb ci b) k f) := by
    intro k f hf
    unfold blockPaletteCore at hf
    split_ifs at hf with h1 h2 h4
    · subst h1; rw [Set.mem_singleton_iff] at hf; subst hf; exact ⟨liftedUnary C Lb ui b⟩
    · subst h2; rw [Set.mem_singleton_iff] at hf; subst hf; exact ⟨liftedIsing C Lb ii b⟩
    · subst h4
      rcases hf with rfl | rfl
      · exact ⟨liftedFour C Lb fi b⟩
      · exact ⟨(liftedFour C Lb fi b).congr fun l hl => (mirror_fourTensor C n b l hl).symm⟩
    · exact absurd hf (Set.notMem_empty f)
  have atoms : ∀ {k : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor C.e},
      AtomTensor (blockPaletteCore C n b) k f → Nonempty (LiftedAtom (cableSetting C Lb ci b) k f) := by
    intro k f hf
    rcases hf with hf | ⟨f₀, hf₀, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact pal hf
    · obtain ⟨A⟩ := pal hf₀
      exact ⟨A.congr fun l hl => (mirror_core C hf₀ l hl).symm⟩
    · exact ⟨liftedEq3 C Lb ei b⟩
    · exact ⟨liftedZero C Lb bi b⟩
  refine ⟨Lb.F, Lb.conjClosed, fun hf l hl => ?_, cableSetting C Lb ci b, atoms, ⟨liftedIdentity C Lb bi b⟩⟩
  obtain ⟨A⟩ := pal hf
  exact A.mem_coeffField l hl

open SymPlGH.Hardness.Sorted SymPlGH.Assembly SymPlGH.MixedRootedPair in
/-- **S3** (Theorem 37.6) from the crossed test on the outer code, the
graph writer and its open form, the Holant product interpolation and the
plane statements for two roots. -/
theorem momentFormTheorem_of_lifts (stmt : OCodeTestStatement)
    (writer : ∀ (F : ExactFieldPresentation) {e d : ℕ} (cube : Fin d ≃ PlanarHom.Boolean.Cube e),
      PumpOne.GraphHolantWriter F cube)
    (openWriter : OpenGraphWriter) (interp : HolantProductInterpolation)
    (cable : PairCableCofacial) (glue : PairGlueCofacial) :
    MomentFormTheorem :=
  momentFormTheorem_of_cableLifts stmt writer openWriter interp cable glue cableLiftStatement_holds

end SymPlGH.Hardness.Ordinary.Moments
