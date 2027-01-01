module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerTables
public import SymPlGH.Evaluation.Odd.Record.ClassAverageFix
public import SymPlGH.Evaluation.Odd.Record.ColourSpanning
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerAverageFacts
public import SymPlGH.Evaluation.Odd.Record.RouteTransport
public import SymPlGH.Evaluation.Odd.Overlap.SignSquare

/-!
# Checking entries of corner states

Lemma 15.24 (in signed coordinates `D := D_[1,N]` fixes the basis vectors `e_x` and
`e_y`; every solution gives `∑_j p_j B_j = ω(D P D)`, and `ω(D)` fixes `e_x`, so that
`Tr ω(P) / |ψ_P|² = (∑_j p_j (B_j)_(xx)) / |(ψ_P)_x|²`; for the fixed `x, y`
the projections act trivially).

* `chkAt s s'`: the checking entry `(s, s')` of a fibre image, read through the operator coordinates
  (the sign of `opCoords` removed); `opOfK` is the operator of a fibre image over any field.
* `classAverageOp_row_of_constant`: the row of the corner projection `ω(D)` at a tuple constant on the
  classes is `e_s^T` (the class average is self-adjoint).
* `RealizationData.chkAt_cornerCut`: **the cut by `D` does not change the checking entries at tuples
  constant on the classes** (`D X D` and `X` agree at `(s, s')` when `ω(D)` fixes `e_s`, `e_{s'}` on both
  sides).
* `RealizationData.opOfK_wordProd`: the operator of a product of realized states is the product.
* `chkAt_gradedDensity`: the checking entry of a graded density `ψ ψ^*` is `ψ(s) conj ψ(s')`.
* `checkEntry_eq_chkAt`: the checking entry of a member of the canonical family is `chkAt` of its
  realized image.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix sgn)
open RecordDatum
open scoped BigOperators

/-! ## The checking functional -/

/-- The square of a sign is `1`. -/
theorem sgn_mul_self' {𝕜 : Type} [Ring 𝕜] (e : ZMod 2) : sgn 𝕜 e * sgn 𝕜 e = 1 :=
  SymPlGH.Evaluation.Odd.Overlap.sgn_mul_self_eq_one e

/-- **The checking entry at `(s, s')`** of a vector of the word of sites, read as an operator: the
coordinate at `siteIdx s s'` with the sign of `opCoords` removed. -/
def chkAt {𝕜 : Type} [Field 𝕜] {p : ℕ} {spin : Fin p → ℕ} {parity : Fin p → ℕ → ZMod 2}
    {U : List (Fin p)} (s s' : WordIdx spin U) :
    SiteMatrix 𝕜 (pieceSites spin parity) [] U →ₗ[𝕜] 𝕜 where
  toFun M := sgn 𝕜 (spinorDensity.signExp (siteIdx (parity := parity) s s')) * M (siteIdx s s') ()
  map_add' M N := by simp only [Matrix.add_apply, mul_add]
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The operator of a vector of the word of sites over a field: its checking entries. -/
def opOfK {𝕜 : Type} [Field 𝕜] {p : ℕ} {spin : Fin p → ℕ} {parity : Fin p → ℕ → ZMod 2}
    {U : List (Fin p)} (M : SiteMatrix 𝕜 (pieceSites spin parity) [] U) :
    Matrix (WordIdx spin U) (WordIdx spin U) 𝕜 :=
  fun s s' => chkAt s s' M

/-- The checking entry of a graded density. -/
theorem chkAt_gradedDensity {𝕜 : Type} [Field 𝕜] (conj : 𝕜 →+* 𝕜) {p : ℕ} {spin : Fin p → ℕ}
    {parity : Fin p → ℕ → ZMod 2} :
    ∀ (U : List (Fin p)) (ψ : WordIdx spin U → 𝕜) (s s' : WordIdx spin U),
      chkAt (parity := parity) s s' (gradedDensity conj U ψ) = ψ s * conj (ψ s')
  | [], ψ, s, s' => by
    change sgn 𝕜 0 * (ψ () * conj (ψ ())) = _
    simp [sgn]
  | a :: U, ψ, s, s' => by
    change sgn 𝕜 _ * (sgn 𝕜 _ * (ψ (_, spinorDensity.rowOf _) * conj (ψ (_, spinorDensity.colOf _)))) = _
    rw [← mul_assoc, sgn_mul_self', one_mul]
    simp only [siteIdx]
    rw [rowOf_siteIdx, colOf_siteIdx]

/-! ## The corner projection fixes the checking rows -/

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- **The row of the corner projection at a tuple constant on the classes is `e_s^T`** (Lemma 15.24,
the row half: the class average is self-adjoint). -/
theorem classAverageOp_row_of_constant (U : List (Fin V.pieces)) {C : Type} [Fintype C] [DecidableEq C]
    (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (s : WordIdx V.spin U) (hs : ∀ i j, cls i = cls j → (V.wordFun U s i).val = (V.wordFun U s j).val)
    (t : WordIdx V.spin U) :
    V.classAverageOp U cls s t = if t = s then 1 else 0 := by
  have h := congrFun (congrFun (classAverageOp_conjTranspose U cls hcls) s) t
  rw [← h, Matrix.conjTranspose_apply, V.classAverageOp_col_of_constant U cls hcls s hs t]
  split_ifs <;> simp

/-- The class map of two tuples is constant on its classes, with the letters. -/
theorem colourOf_const (U : List (Fin V.pieces)) (sx sy : WordIdx V.spin U) (i j : Fin U.length)
    (h : V.colourOf U sx sy i = V.colourOf U sx sy j) :
    U.get i = U.get j ∧ (V.wordFun U sx i).val = (V.wordFun U sx j).val ∧
      (V.wordFun U sy i).val = (V.wordFun U sy j).val := by
  exact ⟨congrArg Sigma.fst h, congrArg (fun c : V.Colour => c.2.1.val) h,
    congrArg (fun c : V.Colour => c.2.2.val) h⟩

/-- The operator of a fibre image read back from its coordinates. -/
theorem opOf_opCoords (U : List (Fin V.pieces)) (X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ) :
    opOf U (V.opCoords U X) = X :=
  VerShared.opCoords_injective U (opCoords_opOf U _)

end VerShared

namespace RealizationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws} {P : PhaseRecipe R laws} (D : RealizationData V P)

/-- A cut by states of the domain stays in the domain. -/
theorem wordProd_mem {U : List (Fin V.pieces)} {p q : V.NMor [] U} (hp : p.1 ∈ D.dom [] U)
    (hq : q.1 ∈ D.dom [] U) : (V.wordProd p q).1 ∈ D.dom [] U :=
  D.comp_mem _ _ (D.tensor_mem _ _ hp hq)
    (D.structural_mem (VerificationData.isStructural_wordMul U))

/-- The corner cut of a state lies in the domain. -/
theorem cornerCut_mem {U : List (Fin V.pieces)} {Dst m : V.NMor [] U} (hD : Dst.1 ∈ D.dom [] U)
    (hm : m.1 ∈ D.dom [] U) : (V.cornerCut Dst m).1 ∈ D.dom [] U :=
  D.wordProd_mem (D.wordProd_mem hD hm) hD

/-- **The checking entries read through `j`** are the entries of the operator of the fibre image. -/
theorem j_opOfK {U : List (Fin V.pieces)} (f : R.OMap (R.jflat V.base []) (R.jflat V.base U))
    (hf : f ∈ D.dom [] U) : (opOfK (D.omega' [] U f)).map D.j = opOf U (V.omega [] U (cplx f)) := by
  ext s s'
  have h1 := congrFun (congrFun (D.map_omega' f hf) (siteIdx (parity := V.parity) s s')) ()
  rw [Matrix.map_apply] at h1
  simp only [Matrix.map_apply, opOfK, chkAt, LinearMap.coe_mk, AddHom.coe_mk, map_mul, D.map_sgn, h1]
  rfl

/-- The checking entries through the flattening. -/
theorem j_chkAt {U : List (Fin V.pieces)} (f : R.OMap (R.jflat V.base []) (R.jflat V.base U))
    (hf : f ∈ D.dom [] U) (s s' : WordIdx V.spin U) :
    D.j (chkAt s s' (D.omega' [] U f)) = opOf U (V.omega [] U (cplx f)) s s' :=
  congrFun (congrFun (D.j_opOfK f hf) s) s'

/-- **The cut by `D` keeps the checking entries at tuples constant on the classes** (Lemma 15.24:
`ω(D)` fixes `e_x`, so `ω(D X D)_{x x'} = ω(X)_{x x'}`). -/
theorem chkAt_cornerCut {U : List (Fin V.pieces)} {C : Type} [Fintype C] [DecidableEq C]
    (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (s s' : WordIdx V.spin U)
    (hs : ∀ i j, cls i = cls j → (V.wordFun U s i).val = (V.wordFun U s j).val)
    (hs' : ∀ i j, cls i = cls j → (V.wordFun U s' i).val = (V.wordFun U s' j).val)
    (Dst m : V.NMor [] U) (hD : Dst.ω = V.opCoords U (V.classAverageOp U cls)) (hDd : Dst.1 ∈ D.dom [] U)
    (hm : m.1 ∈ D.dom [] U) :
    chkAt s s' (D.omega' [] U (V.cornerCut Dst m).1) = chkAt s s' (D.omega' [] U m.1) := by
  apply D.j_injective
  rw [D.j_chkAt _ (D.cornerCut_mem hDd hm), D.j_chkAt _ hm]
  obtain ⟨X, hX⟩ := VerShared.exists_opCoords m.ω
  have hcut : (V.cornerCut Dst m).ω = V.opCoords U
      (V.classAverageOp U cls * X * V.classAverageOp U cls) := by
    rw [VerificationData.cornerCut, VerificationData.ω_wordProd
      (VerificationData.ω_wordProd hD hX) hD]
  change opOf U (V.cornerCut Dst m).ω s s' = opOf U m.ω s s'
  rw [hcut, hX, V.opOf_opCoords, V.opOf_opCoords]
  simp only [Matrix.mul_apply, V.classAverageOp_row_of_constant U cls hcls s hs,
    V.classAverageOp_col_of_constant U cls hcls s' hs']
  simp

/-- **The operator of a product of realized states is the product of the operators.** -/
theorem opOfK_wordProd {U : List (Fin V.pieces)} {p q : V.NMor [] U} (hp : p.1 ∈ D.dom [] U)
    (hq : q.1 ∈ D.dom [] U) :
    opOfK (D.omega' [] U (V.wordProd p q).1) =
      opOfK (D.omega' [] U p.1) * opOfK (D.omega' [] U q.1) := by
  apply D.map_injective
  rw [Matrix.map_mul, D.j_opOfK _ (D.wordProd_mem hp hq), D.j_opOfK _ hp, D.j_opOfK _ hq]
  obtain ⟨X, hX⟩ := VerShared.exists_opCoords p.ω
  obtain ⟨Y, hY⟩ := VerShared.exists_opCoords q.ω
  change opOf U (V.wordProd p q).ω = opOf U p.ω * opOf U q.ω
  rw [VerificationData.ω_wordProd hX hY, hX, hY, V.opOf_opCoords, V.opOf_opCoords, V.opOf_opCoords]

include D in
/-- The conjugation of `L′` is an involution. -/
theorem conj'_conj' (z : P.L'.K) : P.conj' (P.conj' z) = z :=
  D.j_injective (by rw [D.j_conj, D.j_conj, _root_.star_star])

end RealizationData

/-! ## The checking entries of the canonical family -/

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The checking entry of a member is `chkAt` of its realized image** (zero when the class counts do
not fit). -/
theorem checkEntry_eq_chkAt {V : VerificationData R laws} {P : PhaseRecipe R laws} (Rz : PhaseRealization V P)
    {C : Type} [Fintype C] [DecidableEq C] {letterOf : C → Fin V.pieces}
    (gens : List (V.ColouredGen C letterOf)) (U : List (Fin V.pieces)) (cls : Fin U.length → C)
    (nb : (Fin gens.length → ℕ) × (C → Bool)) (s s' : WordIdx V.spin U) :
    checkEntry Rz gens U cls nb s s' =
      chkAt s s' (Rz.omega' [] U (((V.canonicalPlacement U cls gens nb).map fun m => m.1).getD 0)) := by
  unfold checkEntry
  cases V.canonicalPlacement U cls gens nb with
  | none => simp
  | some m => rfl

end SymPlGH.Evaluation.Odd.Record
