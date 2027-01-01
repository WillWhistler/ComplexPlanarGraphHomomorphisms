module

public import SymPlGH.Evaluation.Odd.Record.CentralPositionSum
public import SymPlGH.Evaluation.Odd.Record.UnitPassLeftMul
public import SymPlGH.Evaluation.Odd.Record.FrobPairReaders

/-!
# Sums of images at a code map of points: passing the carriers and centrality (Lemmas 15.17 and 13.19)

Lemma 15.17 (the Z controls kept by the crossings), Lemma 13.19.

The forms of `PositionImagesPass` and `CentralPositionSum` for a general matrix `M` from the points of a COPY code `J`
to the coordinates of a code `Z` on its whole space (for instance `M = U_Z Σ`, the push-forward of the points followed
by a unitary point basis of `Z`), with `g_M = ∑_x γ_i(e_x) γ_j(M e_x)`:

* `carrierPass_positionMapSum`, `carrierPass_leftMulM_positionMapSum`: when `M` intertwines the passages of `J` and `Z`
  through a carrier, `g_M` passes the carrier as a unit and by left multiplication;
* `copyImage_imagesPass`: the images of the coordinates of any code at a slot move the reference through the line of
  the code;
* `lineCrossOver_conjTranspose_eq_cable_of_full`, `lineCompress_eq_carrierPass_of_full`: for codes on their whole
  spaces, the adjoint crossing of a line over a word is the cable of the line carrier;
* `positionMapSum_central`: when `M` intertwines the crossings of `J` and of `Z` with every code, `g_M` is central;
* `ResolvedChargedData.pairPass_leftMulM_positionMapSum`: at charged data on the resolved frame, the passage through
  the pair word of the left shore carries the left multiplication by `g_M` to itself.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Kronecker Matrix

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The copair mapped by `M` passes as a unit** when `M` intertwines the passages of `J` and `Z` through a
carrier. -/
theorem mapCopair_passNatural (V : F.Carrier Y) {sJ sZ : σ} (M : Matrix (F.code sZ).H (F.code sJ).H ℂ)
    (hE : MatrixPassNatural (V.pass sJ) (V.pass sZ) M) :
    MatrixPassNatural (unitCarrierPassage (H := Y)) (successiveCablePassage (V.pass sJ) (V.pass sZ))
      (((1 : Matrix (F.code sJ).H (F.code sJ).H ℂ) ⊗ₖ M) * ((F.code sJ).mᴴ * (F.code sJ).η)) := by
  have hJJ := successiveCablePassage_unitary (V.pass sJ) (V.pass sJ) (V.laws sJ).iso (V.laws sJ).coiso
    (V.laws sJ).iso (V.laws sJ).coiso
  have n3 := MatrixPassNatural.kronecker (MatrixPassNatural.one (V.pass sJ)) hE
  have n4 : MatrixPassNatural (V.pass sJ) (successiveCablePassage (V.pass sJ) (V.pass sJ)) (F.code sJ).mᴴ :=
    MatrixPassNatural.adjoint (V.laws sJ).mul hJJ.2 (V.laws sJ).iso
  exact n3.mul (n4.mul (V.laws sJ).unit)

/-- **The images of the coordinates of a code at a slot move the reference through the line of the
code** (Lemmas 13.19 and 13.23): `m (γ_i ⊗ 1) = m (1 ⊗ γ_i) c^*`, for any code. -/
theorem copyImage_imagesPass (s : σ) (i : Fin (Fintype.card (C.X s))) :
    ImagesPass R.toSlotFrame.mul (R.copyImage s i) (R.lineCompress s) := by
  set G := C.gmat s ((Fintype.equivFin (C.X s)).symm i) with hGdef
  have hPG : C.frameCode.P * G = G := C.P_mul_gmat s _
  have hm : R.toSlotFrame.mul = R.ιᴴ * C.frameCode.m * (R.ι ⊗ₖ R.ι) := rfl
  have hl : (R.lineCompress s)ᴴ = (R.ιᴴ ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) * C.lineCableMat s *
      ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ R.ι) := by
    simp only [FrobCodeFamily.Coords.FrameResolution.lineCompress, passCompress, conjTranspose_mul,
      conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have e1 : (R.ι ⊗ₖ R.ι) * ((R.ιᴴ * G) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) =
      (G ⊗ₖ (1 : Matrix C.frameCode.H C.frameCode.H ℂ)) * ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ R.ι) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, R.range, hPG, Matrix.mul_one,
      Matrix.mul_one, Matrix.one_mul]
  have e2 : (R.ι ⊗ₖ R.ι) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (R.ιᴴ * G)) *
      (R.ιᴴ ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) = C.frameCode.P ⊗ₖ G := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc R.ι, R.range, hPG,
      Matrix.mul_one]
  have e3 : C.frameCode.m * (C.frameCode.P ⊗ₖ G) =
      C.frameCode.m * ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ G) := by
    rw [show C.frameCode.P ⊗ₖ G = (C.frameCode.P ⊗ₖ C.frameCode.P) *
        ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ G) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hPG], ← Matrix.mul_assoc, C.frameCode.mul_input]
  have hX := C.m_mul_gmat_kronecker_one s ((Fintype.equivFin (C.X s)).symm i)
  show R.toSlotFrame.mul * (Matrix.of (fun t (x : (F.code s).H) => R.copyImage s i x t) ⊗ₖ
      (1 : Matrix (Fin k) (Fin k) ℂ)) = R.toSlotFrame.mul * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
      Matrix.of (fun t (x : (F.code s).H) => R.copyImage s i x t)) * (R.lineCompress s)ᴴ
  rw [R.copyImage_matrix, hm, hl]
  calc R.ιᴴ * C.frameCode.m * (R.ι ⊗ₖ R.ι) * ((R.ιᴴ * G) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))
      = R.ιᴴ * (C.frameCode.m * (G ⊗ₖ (1 : Matrix C.frameCode.H C.frameCode.H ℂ))) *
          ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ R.ι) := by
        rw [Matrix.mul_assoc (R.ιᴴ * C.frameCode.m), e1]
        simp only [Matrix.mul_assoc]
    _ = R.ιᴴ * (C.frameCode.m * ((1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ G) * C.lineCableMat s) *
          ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ R.ι) := by rw [hX]
    _ = R.ιᴴ * (C.frameCode.m * ((R.ι ⊗ₖ R.ι) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (R.ιᴴ * G)) *
          (R.ιᴴ ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)))) * C.lineCableMat s *
          ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ R.ι) := by
        rw [e2, e3]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← hGdef]
        simp only [Matrix.mul_assoc]

/-- **For codes on their whole spaces, the adjoint crossing of a line over a word is the cable of the line carrier**
(Lemma 13.19). -/
theorem lineCrossOver_conjTranspose_eq_cable_of_full (hP : ∀ s, (F.code s).P = 1) (s : σ) :
    ∀ w : List σ, (F.lineCrossOver s w)ᴴ = (F.lineCarrier s).cable w
  | [] => by
    ext ⟨x, ⟨⟩⟩ ⟨⟨⟩, y⟩
    rw [Matrix.conjTranspose_apply, FrobCodeFamily.Carrier.cable_nil]
    have e : F.lineCrossOver s [] ((), y) (x, ()) = (F.code s).P y x := by
      show F.wordProj [s] (y, ()) (x, ()) = _
      rw [F.wordProj_single]
      rfl
    rw [e, hP s]
    change _ = (1 : Matrix (F.code s).H (F.code s).H ℂ) x y
    by_cases h : y = x
    · subst h
      simp
    · simp [h, Ne.symm h]
  | a :: w => by
    rw [FrobCodeFamily.Carrier.cable_cons, FrobCodeFamily.lineCarrier_pass,
      ← lineCrossOver_conjTranspose_eq_cable_of_full hP s w, T_eq_conjTranspose_of_full hP s a]
    ext ⟨y, b, t'⟩ ⟨⟨c, t⟩, x⟩
    rw [Matrix.conjTranspose_apply, FrobCodeFamily.lineCrossOver_cons_apply]
    show star (∑ a₃, ∑ s₃, ∑ t₃, (F.code a).P c a₃ * F.lineCrossOver s w (t, x) (s₃, t₃) *
        ((F.T s a * ((F.code s).P ⊗ₖ (F.code a).P)) (a₃, s₃) (y, b) * F.wordProj w t₃ t')) =
      (passageBlock (F.T s a)ᴴ b c * passageBlock (F.lineCrossOver s w)ᴴ t' t) y x
    rw [hP a, hP s, Matrix.one_kronecker_one, Matrix.mul_one, F.wordProj_eq_one hP w]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, passageBlock,
      Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum]
    rw [Finset.sum_eq_single c (fun a' _ ha => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [Ne.symm ha]) (by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single t' (fun b' _ hb => by simp [hb]) (by simp)]
    simp [mul_comm]

/-- **For codes on their whole spaces, the passage of the regular frame through a line is the passage through the
line carrier.** -/
theorem lineCompress_eq_carrierPass_of_full (hP : ∀ s, (F.code s).P = 1) (s : σ) :
    R.lineCompress s = R.carrierPass (F.lineCarrier s) := by
  show passCompress R.ι (C.lineCableMat s)ᴴ = passCompress R.ι ((F.lineCarrier s).cable C.frameWord)
  exact congrArg (passCompress R.ι) (lineCrossOver_conjTranspose_eq_cable_of_full hP s C.frameWord)

/-- **The copair mapped by `M` is a map of carriers** from the unit carrier to the tensor of the lines of `J` and `Z`,
for codes on their whole spaces, when `M` intertwines the crossings of `J` and of `Z` with every code. -/
theorem mapCopair_hom (hP : ∀ s, (F.code s).P = 1) {sJ sZ : σ} (M : Matrix (F.code sZ).H (F.code sJ).H ℂ)
    (hE : ∀ t, MatrixPassNatural (F.T sJ t) (F.T sZ t) M) :
    FrobCodeFamily.Carrier.Hom (FrobCodeFamily.Carrier.unitC F) ((F.lineCarrier sJ).tensor (F.lineCarrier sZ))
      (((1 : Matrix (F.code sJ).H (F.code sJ).H ℂ) ⊗ₖ M) * ((F.code sJ).mᴴ * (F.code sJ).η)) := by
  intro t a b
  set w := ((1 : Matrix (F.code sJ).H (F.code sJ).H ℂ) ⊗ₖ M) * ((F.code sJ).mᴴ * (F.code sJ).η) with hw
  set S := successiveCablePassage (F.T sJ t) (F.T sZ t) with hS
  have hN : S * (w ⊗ₖ (1 : Matrix (F.code t).H (F.code t).H ℂ)) =
      ((1 : Matrix (F.code t).H (F.code t).H ℂ) ⊗ₖ w) * unitCarrierPassage (H := (F.code t).H) :=
    mapCopair_passNatural (F.lineCarrier t) M (hE t)
  have hSu := successiveCablePassage_unitary (F.T sJ t) (F.T sZ t) (F.laws sJ t).iso (F.laws sJ t).coiso
    (F.laws sZ t).iso (F.laws sZ t).coiso
  have hU := (unitCarrierPassage_unitary (X := (F.code t).H)).2
  have hpass : ((F.lineCarrier sJ).tensor (F.lineCarrier sZ)).pass t = Sᴴ := by
    rw [FrobCodeFamily.Carrier.tensor_pass, FrobCodeFamily.lineCarrier_pass, FrobCodeFamily.lineCarrier_pass,
      T_eq_conjTranspose_of_full hP sJ t, T_eq_conjTranspose_of_full hP sZ t]
    simp only [successiveCarrierPassage, Matrix.conjTranspose_conjTranspose, hS]
  have key : Sᴴ * ((1 : Matrix (F.code t).H (F.code t).H ℂ) ⊗ₖ w) =
      (w ⊗ₖ (1 : Matrix (F.code t).H (F.code t).H ℂ)) * (unitCarrierPassage (H := (F.code t).H))ᴴ := by
    calc Sᴴ * ((1 : Matrix (F.code t).H (F.code t).H ℂ) ⊗ₖ w)
        = Sᴴ * ((1 : Matrix (F.code t).H (F.code t).H ℂ) ⊗ₖ w) * (unitCarrierPassage (H := (F.code t).H) *
            (unitCarrierPassage (H := (F.code t).H))ᴴ) := by rw [hU, Matrix.mul_one]
      _ = Sᴴ * (S * (w ⊗ₖ (1 : Matrix (F.code t).H (F.code t).H ℂ))) *
            (unitCarrierPassage (H := (F.code t).H))ᴴ := by
          rw [hN]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.mul_assoc, hSu.1, Matrix.one_mul]
  rw [hpass]
  ext u ⟨⟩
  have hl : (passageBlock Sᴴ a b * w) u () =
      (Sᴴ * ((1 : Matrix (F.code t).H (F.code t).H ℂ) ⊗ₖ w)) (u, a) (b, ()) := by
    rw [Matrix.mul_apply]
    conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single b (fun x _ hx => Finset.sum_eq_zero fun j _ => by
        simp [Matrix.kroneckerMap_apply, hx]) (by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [passageBlock, Matrix.kroneckerMap_apply]
  have hr : ((w ⊗ₖ (1 : Matrix (F.code t).H (F.code t).H ℂ)) * (unitCarrierPassage (H := (F.code t).H))ᴴ)
      (u, a) (b, ()) = w u () * if a = b then 1 else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, unitCarrierPassage, Matrix.conjTranspose_apply]
  have hb : (w * passageBlock ((FrobCodeFamily.Carrier.unitC F).pass t) a b) u () =
      w u () * if a = b then 1 else 0 := by
    simp [Matrix.mul_apply, passageBlock, FrobCodeFamily.Carrier.unitC_pass, coordinateCodeExchange,
      Matrix.one_apply]
  rw [hl, key, hr, hb]

end Frame

section Generic

variable {k : ℕ} (m : Matrix (Fin k) (Fin k × Fin k) ℂ)

/-- A product on vectors is linear in its first factor. -/
theorem vecProd_lin_left {ι : Type} [Fintype ι] (c : ι → ℂ) (a : ι → Fin k → ℂ) (b : Fin k → ℂ) :
    vecProd m (fun t => ∑ j, c j * a j t) b = ∑ j, c j • vecProd m (a j) b := by
  funext i
  simp only [vecProd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  calc ∑ x, ∑ y, ∑ j, m i (x, y) * (c j * a j x) * b y = ∑ x, ∑ j, ∑ y, m i (x, y) * (c j * a j x) * b y :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ x, ∑ y, m i (x, y) * (c j * a j x) * b y := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        ring

/-- A product on vectors is linear in its second factor. -/
theorem vecProd_lin_right {ι : Type} [Fintype ι] (c : ι → ℂ) (a : Fin k → ℂ) (b : ι → Fin k → ℂ) :
    vecProd m a (fun t => ∑ j, c j * b j t) = ∑ j, c j • vecProd m a (b j) := by
  funext i
  simp only [vecProd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  calc ∑ x, ∑ y, ∑ j, m i (x, y) * a x * (c j * b j y) = ∑ x, ∑ j, ∑ y, m i (x, y) * a x * (c j * b j y) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ x, ∑ y, m i (x, y) * a x * (c j * b j y) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        ring

/-- A sum of multiples of vectors is the vector of the sums of multiples. -/
theorem sum_smul_eq_fun {ι : Type} [Fintype ι] (c : ι → ℂ) (a : ι → Fin k → ℂ) :
    ∑ j, c j • a j = fun t => ∑ j, c j * a j t := by
  funext t
  simp [Finset.sum_apply]

/-- **A sum of products of images through a code map commutes with every vector** when the successive adjoint
passages through the two lines carry the copair mapped by `M`. -/
theorem positionMapSum_comm_of_lines
    (hm : ∀ i a b c, ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c))
    {XJ XZ : Type} [Fintype XJ] [Fintype XZ] {h : XJ → Fin k → ℂ} {e : XZ → Fin k → ℂ} (M : Matrix XZ XJ ℂ)
    {lJ : Matrix (XJ × Fin k) (Fin k × XJ) ℂ} {lZ : Matrix (XZ × Fin k) (Fin k × XZ) ℂ}
    (hpJ : ImagesPass m h lJ) (hpZ : ImagesPass m e lZ)
    (hF : ∀ (u : Fin k) (x' : XJ) (z' : XZ) (w' : Fin k),
      ∑ x, ∑ z, M z x * ∑ w, lJᴴ (u, x') (x, w) * lZᴴ (w, z') (z, w') = if u = w' then M z' x' else 0)
    (W : Fin k → ℂ) :
    vecProd m (∑ x, vecProd m (h x) (fun t => ∑ z, M z x * e z t)) W =
      vecProd m W (∑ x, vecProd m (h x) (fun t => ∑ z, M z x * e z t)) := by
  set VZ : XZ → XZ → Fin k → ℂ := fun z z' u => ∑ w, lZᴴ (u, z') (z, w) * W w with hVZ
  set UJ : XJ → XJ → XZ → XZ → Fin k → ℂ := fun x x' z z' u => ∑ w, lJᴴ (u, x') (x, w) * VZ z z' w with hUJ
  set B : XJ → XZ → (Fin k → ℂ) → Fin k → ℂ := fun x' z' a => vecProd m (vecProd m a (h x')) (e z') with hB
  have hBlin : ∀ x' z' {ι : Type} [Fintype ι] (c : ι → ℂ) (a : ι → Fin k → ℂ),
      B x' z' (fun t => ∑ j, c j * a j t) = ∑ j, c j • B x' z' (a j) := by
    intro x' z' ι _ c a
    simp only [hB]
    rw [vecProd_lin_left m c a (h x'), sum_smul_eq_fun, vecProd_lin_left m c _ (e z')]
  have hsum : ∀ x' z', (fun u => ∑ p : XJ × XZ, M p.2 p.1 * UJ p.1 x' p.2 z' u) = fun u => M z' x' * W u := by
    intro x' z'
    funext u
    have e1 : ∑ p : XJ × XZ, M p.2 p.1 * UJ p.1 x' p.2 z' u =
        ∑ w', (∑ x, ∑ z, M z x * ∑ w, lJᴴ (u, x') (x, w) * lZᴴ (w, z') (z, w')) * W w' := by
      rw [Fintype.sum_prod_type]
      simp only [hUJ, hVZ, Finset.mul_sum, Finset.sum_mul]
      calc ∑ x, ∑ z, ∑ w, ∑ w', M z x * (lJᴴ (u, x') (x, w) * (lZᴴ (w, z') (z, w') * W w'))
          = ∑ x, ∑ z, ∑ w', ∑ w, M z x * (lJᴴ (u, x') (x, w) * (lZᴴ (w, z') (z, w') * W w')) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x, ∑ w', ∑ z, ∑ w, M z x * (lJᴴ (u, x') (x, w) * (lZᴴ (w, z') (z, w') * W w')) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ w', ∑ x, ∑ z, ∑ w, M z x * (lJᴴ (u, x') (x, w) * (lZᴴ (w, z') (z, w') * W w')) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
    rw [e1]
    simp only [hF, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hstep : ∀ x, vecProd m (h x) (vecProd m (fun t => ∑ z, M z x * e z t) W) =
      ∑ z, ∑ z', ∑ x', M z x • B x' z' (UJ x x' z z') := by
    intro x
    rw [vecProd_lin_left m (fun z => M z x) e W, sum_smul_eq_fun,
      vecProd_lin_right m (fun z => M z x) (h x) (fun z => vecProd m (e z) W)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [vecProd_move_of_imagesPass m hpZ, vecProd_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [← vecProd_assoc_of hm, vecProd_move_of_imagesPass m hpJ, vecProd_sum_left', Finset.smul_sum]
  calc vecProd m (∑ x, vecProd m (h x) (fun t => ∑ z, M z x * e z t)) W
      = ∑ x, vecProd m (h x) (vecProd m (fun t => ∑ z, M z x * e z t) W) := by
        rw [vecProd_sum_left']
        exact Finset.sum_congr rfl fun x _ => vecProd_assoc_of hm _ _ _
    _ = ∑ x, ∑ z, ∑ z', ∑ x', M z x • B x' z' (UJ x x' z z') := Finset.sum_congr rfl fun x _ => hstep x
    _ = ∑ x', ∑ z', ∑ p : XJ × XZ, M p.2 p.1 • B x' z' (UJ p.1 x' p.2 z') := by
        simp only [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv (⟨fun q => (q.2.2.2, q.2.2.1, q.1, q.2.1), fun q => (q.2.2.1, q.2.2.2, q.2.1, q.1),
          fun _ => rfl, fun _ => rfl⟩ : XJ × XZ × XZ × XJ ≃ XJ × XZ × XJ × XZ) _ _ (fun _ => rfl)
    _ = ∑ x', ∑ z', M z' x' • vecProd m (vecProd m W (h x')) (e z') := by
        refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun z' _ => ?_
        rw [← hBlin x' z' (fun p : XJ × XZ => M p.2 p.1) (fun p => UJ p.1 x' p.2 z'), hsum]
        have e2 : (fun u => M z' x' * W u) = fun u => ∑ _j : Unit, M z' x' * W u := by simp
        rw [e2, hBlin x' z' (fun _ : Unit => M z' x') (fun _ => W)]
        simp [hB]
    _ = ∑ x', vecProd m (vecProd m W (h x')) (fun t => ∑ z, M z x' * e z t) := by
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [vecProd_lin_right m (fun z => M z x') _ e]
    _ = vecProd m W (∑ x, vecProd m (h x) (fun t => ∑ z, M z x * e z t)) := by
        rw [vecProd_sum_right]
        exact Finset.sum_congr rfl fun x' _ => vecProd_assoc_of hm _ _ _

end Generic

section Central

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

end Central

section Pair

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  {R : Cd.FrameResolution k} {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}

end Pair

end SymPlGH.Evaluation.Odd.Record
