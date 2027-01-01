module

public import SymPlGH.Paper.Section15StepsBundlesTauRealNatural
public import SymPlGH.Paper.Section15StepsBundlesCoarseWirePass

/-!
# Section 15.11, Lemma 15.56 (v): `τ` is the compression of the passage of `ℛ` through `𝒩 ⊗ T_X` by `ρ_X`

The passage `τ` of the further lists through the lift `X^♮` and the passage `Φ_{T_X}` of the further lists through the
string `𝒩 ⊗ T_X` of the realisation are intertwined by the realisation: `(ρ_X ⊗ 1) τ = Φ_{T_X} (1 ⊗ ρ_X)`.

* `coordRelabel_prodAssoc_eq`, `commutesPass_assoc_symm`: the regroupings of three wires commute with the passages.
* `genSandwich_eq_chain`, `genSandwich_commutes`: the composite of a contraction, a passage and an insertion commutes
  with the passages of `ℛ` when its three pieces do.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {Rr X Y Z : Type} [Fintype Rr] [DecidableEq Rr] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]

theorem coordRelabel_prodAssoc_eq : coordRelabel (Equiv.prodAssoc X Y Z) = Carrier.assocMat X Y Z := by
  ext ⟨⟨x, y⟩, z⟩ ⟨x', y', z'⟩
  simp only [coordRelabel_apply, Equiv.prodAssoc_apply, Carrier.assocMat, Matrix.of_apply, Prod.mk.injEq]

/-- **The inverse regrouping commutes with the passages.** -/
theorem commutesPass_assoc_symm (A : Matrix (X × Rr) (Rr × X) ℂ) (B : Matrix (Y × Rr) (Rr × Y) ℂ)
    (C' : Matrix (Z × Rr) (Rr × Z) ℂ) :
    CommutesPass (successiveCarrierPassage (successiveCarrierPassage A B) C')
      (successiveCarrierPassage A (successiveCarrierPassage B C')) (coordRelabel (Equiv.prodAssoc X Y Z).symm) := by
  have h := commutesPass_assoc A B C'
  rw [← coordRelabel_prodAssoc_eq] at h
  have e : (coordRelabel (Equiv.prodAssoc X Y Z))ᴴ = coordRelabel (Equiv.prodAssoc X Y Z).symm := by
    ext a b
    simp only [Matrix.conjTranspose_apply, coordRelabel_apply, apply_ite star, star_one, star_zero]
    by_cases hab : (Equiv.prodAssoc X Y Z) b = a
    · have hab' : (Equiv.prodAssoc X Y Z).symm a = b := by rw [← hab, Equiv.symm_apply_apply]
      simp only [hab, hab', ite_true]
    · have hab' : ¬ (Equiv.prodAssoc X Y Z).symm a = b := fun h' => hab (by rw [← h', Equiv.apply_symm_apply])
      simp only [hab, hab', ite_false]
  have hu1 : (coordRelabel (Equiv.prodAssoc X Y Z))ᴴ * coordRelabel (Equiv.prodAssoc X Y Z) = 1 := by
    rw [e, coordRelabel_mul_coordRelabel, ← coordRelabel_refl]
    exact coordRelabel_congr fun y => by simp
  have hu2 : coordRelabel (Equiv.prodAssoc X Y Z) * (coordRelabel (Equiv.prodAssoc X Y Z))ᴴ = 1 := by
    rw [e, coordRelabel_mul_coordRelabel, ← coordRelabel_refl]
    exact coordRelabel_congr fun y => by simp
  have k := h.adjoint_of_unitary hu1 hu2
  rwa [e] at k

variable {Hh Xo Mm : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Xo] [DecidableEq Xo] [Fintype Mm] [DecidableEq Mm]

set_option maxHeartbeats 1000000 in
/-- **The composite as a chain** of an insertion, regroupings, the passage and the contraction. -/
theorem genSandwich_eq_chain (Z : Matrix Hh (Hh × (Mm × Hh)) ℂ) (Dm : Matrix ((Mm × Hh) × Xo) (Xo × (Mm × Hh)) ℂ)
    (ι : Matrix (Mm × (Hh × Mm)) Mm ℂ) :
    genSandwich Z Dm ι =
      (Z ⊗ₖ (1 : Matrix (Xo × Mm) (Xo × Mm) ℂ)) *
        (coordRelabel (Equiv.prodAssoc Hh (Mm × Hh) (Xo × Mm)) *
          (((1 : Matrix Hh Hh ℂ) ⊗ₖ coordRelabel (Equiv.prodAssoc (Mm × Hh) Xo Mm).symm) *
            (((1 : Matrix Hh Hh ℂ) ⊗ₖ (Dm ⊗ₖ (1 : Matrix Mm Mm ℂ))) *
              (((1 : Matrix Hh Hh ℂ) ⊗ₖ coordRelabel (Equiv.prodAssoc Xo (Mm × Hh) Mm)) *
                (((1 : Matrix Hh Hh ℂ) ⊗ₖ ((1 : Matrix Xo Xo ℂ) ⊗ₖ coordRelabel (Equiv.prodAssoc Mm Hh Mm))) *
                  ((1 : Matrix Hh Hh ℂ) ⊗ₖ ((1 : Matrix Xo Xo ℂ) ⊗ₖ ι))))))) := by
  ext ⟨h, ξ, m⟩ ⟨h₀, ξ₀, m₀⟩
  simp only [genSandwich, Matrix.of_apply, Matrix.mul_apply, coordRelabel_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Prod.mk.injEq,
    ite_and, mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  simp only [Finset.mul_sum, mul_assoc]

set_option maxHeartbeats 1000000 in
/-- **The composite commutes with the passages of `ℛ`** when the contraction, the passage and the insertion do. -/
theorem genSandwich_commutes {Z : Matrix Hh (Hh × (Mm × Hh)) ℂ} {Dm : Matrix ((Mm × Hh) × Xo) (Xo × (Mm × Hh)) ℂ}
    {ι : Matrix (Mm × (Hh × Mm)) Mm ℂ} (ΦH : Matrix (Hh × Rr) (Rr × Hh) ℂ) (ΦX : Matrix (Xo × Rr) (Rr × Xo) ℂ)
    (ΦM : Matrix (Mm × Rr) (Rr × Mm) ℂ)
    (hZ : CommutesPass (successiveCarrierPassage ΦH (successiveCarrierPassage ΦM ΦH)) ΦH Z)
    (hD : CommutesPass (successiveCarrierPassage ΦX (successiveCarrierPassage ΦM ΦH))
      (successiveCarrierPassage (successiveCarrierPassage ΦM ΦH) ΦX) Dm)
    (hι : CommutesPass ΦM (successiveCarrierPassage ΦM (successiveCarrierPassage ΦH ΦM)) ι) :
    CommutesPass (successiveCarrierPassage ΦH (successiveCarrierPassage ΦX ΦM))
      (successiveCarrierPassage ΦH (successiveCarrierPassage ΦX ΦM)) (genSandwich Z Dm ι) := by
  have a1 : CommutesPass (successiveCarrierPassage ΦM (successiveCarrierPassage ΦH ΦM))
      (successiveCarrierPassage (successiveCarrierPassage ΦM ΦH) ΦM) (coordRelabel (Equiv.prodAssoc Mm Hh Mm)) := by
    rw [coordRelabel_prodAssoc_eq]; exact commutesPass_assoc ΦM ΦH ΦM
  have a2 : CommutesPass (successiveCarrierPassage ΦX (successiveCarrierPassage (successiveCarrierPassage ΦM ΦH) ΦM))
      (successiveCarrierPassage (successiveCarrierPassage ΦX (successiveCarrierPassage ΦM ΦH)) ΦM)
      (coordRelabel (Equiv.prodAssoc Xo (Mm × Hh) Mm)) := by
    rw [coordRelabel_prodAssoc_eq]; exact commutesPass_assoc ΦX (successiveCarrierPassage ΦM ΦH) ΦM
  have a3 : CommutesPass (successiveCarrierPassage ΦH (successiveCarrierPassage (successiveCarrierPassage ΦM ΦH)
        (successiveCarrierPassage ΦX ΦM)))
      (successiveCarrierPassage (successiveCarrierPassage ΦH (successiveCarrierPassage ΦM ΦH))
        (successiveCarrierPassage ΦX ΦM))
      (coordRelabel (Equiv.prodAssoc Hh (Mm × Hh) (Xo × Mm))) := by
    rw [coordRelabel_prodAssoc_eq]
    exact commutesPass_assoc ΦH (successiveCarrierPassage ΦM ΦH) (successiveCarrierPassage ΦX ΦM)
  have s1 := (CommutesPass.passOne (cX := ΦH)).passKron ((CommutesPass.passOne (cX := ΦX)).passKron hι)
  have s2 := (CommutesPass.passOne (cX := ΦH)).passKron ((CommutesPass.passOne (cX := ΦX)).passKron a1)
  have s3 := (CommutesPass.passOne (cX := ΦH)).passKron a2
  have s4 := (CommutesPass.passOne (cX := ΦH)).passKron (hD.passKron (CommutesPass.passOne (cX := ΦM)))
  have s5 := (CommutesPass.passOne (cX := ΦH)).passKron
    (commutesPass_assoc_symm (successiveCarrierPassage ΦM ΦH) ΦX ΦM)
  have s7 := hZ.passKron (CommutesPass.passOne (cX := successiveCarrierPassage ΦX ΦM))
  rw [genSandwich_eq_chain]
  simp only [← Matrix.mul_assoc]
  exact s1.passComp (s2.passComp (s3.passComp (s4.passComp (s5.passComp (a3.passComp s7)))))

end Generic

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {n Pt : ℕ} (s : Fin (n + 2) → Bool) (t : Fin Pt → Bool) {pc : (shoreFamily M).Tup s → ℂ} {c : ℝ}

local notation "K" => shoreKindCharts M
local notation "Gm" => CodeFamily.Tup (shoreFamily M) s × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) s × strType q [false]

set_option maxHeartbeats 800000 in
/-- **The contraction `Z` commutes with the passages of the further lists**, at a place. -/
theorem capConN_commutes (hpc : IsPlace M s pc) :
    CommutesPass (successiveCarrierPassage (longStrPass (K) s t [false])
        (successiveCarrierPassage (longStrPass (K) s t [true]) (longStrPass (K) s t [false])))
      (longStrPass (K) s t [false]) (capConN M s pc c) := by
  have a1 : CommutesPass (successiveCarrierPassage (longStrPass (K) s t [false])
        (successiveCarrierPassage (longStrPass (K) s t [true]) (longStrPass (K) s t [false])))
      (successiveCarrierPassage (successiveCarrierPassage (longStrPass (K) s t [false]) (longStrPass (K) s t [true]))
        (longStrPass (K) s t [false])) (coordRelabel (Equiv.prodAssoc Gh Gm Gh)) := by
    rw [coordRelabel_prodAssoc_eq]
    exact commutesPass_assoc _ _ _
  have a2 := (normCapN_longStrPass M s t pc c hpc).passKron (CommutesPass.passOne (cX := longStrPass (K) s t [false]))
  have a3 := strConcatTo_longStrPass (K) s t [] [false] [false] rfl
  have e : capConN M s pc c = leftConc M s * (normCapN M s pc c ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
      coordRelabel (Equiv.prodAssoc Gh Gm Gh) := by
    rw [Matrix.mul_assoc, mul_coordRelabel']; rfl
  rw [e]
  exact a1.passComp (a2.passComp a3)

set_option maxHeartbeats 800000 in
include xfer roots conj keep positive in
/-- **The passage of an object through the host commutes with the passages of the further lists** (Yang–Baxter), read
on `M ⊗ H`. -/
theorem liftHostPass_commutes (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (hk' : (GradeZeroRange.longer M d t X
      (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d (CodeFamily.appendSort t s)
        (isPlace_appended M s t hpc) (padded T))).KeepsAll) :
    CommutesPass (successiveCarrierPassage (objRhoOf M d X.word X.incl t)ᴴ
        (successiveCarrierPassage (longStrPass (K) s t [true]) (longStrPass (K) s t [false])))
      (successiveCarrierPassage (successiveCarrierPassage (longStrPass (K) s t [true]) (longStrPass (K) s t [false]))
        (objRhoOf M d X.word X.incl t)ᴴ)
      (liftHostPass (M := M) (sort := s) X.pass) := by
  have b1 := (CommutesPass.passOne (cX := (objRhoOf M d X.word X.incl t)ᴴ)).passKron
    (strConcatTo_longStrPass (K) s t [true] [false] (padded []) rfl)
  have b2 := objectPass_rho_braid M xfer roots conj keep positive d t hpc X hk' []
  have b3 := (hostConc_longStrPass_adjoint M s t).passKron
    (CommutesPass.passOne (cX := (objRhoOf M d X.word X.incl t)ᴴ))
  unfold liftHostPass
  exact b1.passComp (b2.passComp b3)

/-- **The insertion of `Ω` commutes with the passages of the further lists**, at a place, when the unit of `𝒩` is
transparent for `ρ`. -/
theorem omegaIns_commutes (hpc : IsPlace M s pc)
    (hu : Transparent (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t)) ((shoreFamily M).frameUnit s)) :
    CommutesPass (longStrPass (K) s t [true])
      (successiveCarrierPassage (longStrPass (K) s t [true])
        (successiveCarrierPassage (longStrPass (K) s t [false]) (longStrPass (K) s t [true])))
      (omegaIns M s pc) := by
  have c1 : CommutesPass (longStrPass (K) s t [true])
      (successiveCarrierPassage (longStrPass (K) s t [true]) (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t)))
      (vecInsR (X := Gm) ((shoreFamily M).frameUnit s)) := commutesPass_vecInsR hu
  obtain ⟨u1, u2⟩ := framePassage_unitary (shoreFamily M) s (longTailCarrier (shoreFamily M) t)
  have hc : (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))ᴴ *
      listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t) = 1 := by
    rw [listRhoPass, conjTranspose_conjTranspose]; exact u1
  have hu1 := longStrPass_unitary (K) s t [false]
  have hu2 := longStrPass_unitary (K) s t [true]
  have hs := successiveCarrierPassage_unitary (longStrPass (K) s t [false]) (longStrPass (K) s t [true])
    hu1.2 hu1.1 hu2.2 hu2.1
  have c2 := (CommutesPass.passOne (cX := longStrPass (K) s t [true])).passKron
    ((legCap_longStrPass M s t pc hpc).adjoint_of_passUnitary hs.2 hc)
  have e : omegaIns M s pc = ((1 : Matrix Gm Gm ℂ) ⊗ₖ (legCap (K) s pc)ᴴ) *
      vecInsR (X := Gm) ((shoreFamily M).frameUnit s) := by
    ext ⟨m₄, h₄, m⟩ m₂
    simp only [omegaIns, capVec, vecInsR, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
    rw [Finset.sum_eq_single m₂ (fun b _ hb => by simp [hb]) (by simp)]
    by_cases h : m₄ = m₂ <;> simp [h]
  rw [e]
  exact c1.passComp c2

include xfer roots conj keep positive in
/-- **The inclusion of an object of grade zero into its string commutes with the passages of the further lists**:
through the object by `Φ_X = (objRhoOf X)^*`, through the string letter by letter. -/
theorem objIncl_commutes (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (hk' : (GradeZeroRange.longer M d t X
      (fun T => Corner.bothSidesFP (N := Pt + (n + 1)) M xfer roots conj keep positive d (CodeFamily.appendSort t s)
        (isPlace_appended M s t hpc) (padded T))).KeepsAll) :
    CommutesPass (objRhoOf M d X.word X.incl t)ᴴ (listRhoPass (shoreFamily M) t (wordCarrier M d X.word))ᴴ X.incl := by
  have hcomm := objRho_comm M d t hpc
    (fun T b => Corner.finePassOf_appended M xfer roots conj keep positive d t hpc (padded T) b) X hk'
  set Q := X.incl * X.inclᴴ with hQ
  set ρL := listRhoPass (shoreFamily M) t (wordCarrier M d X.word)
  have hQh : Qᴴ = Q := by rw [hQ, conjTranspose_mul, conjTranspose_conjTranspose]
  have hΦQ : ρLᴴ * ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ Q) =
      (Q ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) * ρLᴴ := by
    have e := congrArg Matrix.conjTranspose hcomm
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hQh] at e
    exact e
  have hΦX : (objRhoOf M d X.word X.incl t)ᴴ =
      (X.inclᴴ ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) * ρLᴴ *
        ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ X.incl) := by
    simp only [objRhoOf, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    simp only [ρL, listRhoPass, conjTranspose_conjTranspose]
  unfold CommutesPass
  rw [hΦX]
  calc ρLᴴ * ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ X.incl)
      = ρLᴴ * ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ Q) *
          ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ X.incl) := by
        rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hQ, Matrix.mul_assoc, X.iso, Matrix.mul_one]
    _ = (X.incl ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
          ((X.inclᴴ ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) * ρLᴴ *
            ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ X.incl)) := by
        rw [hΦQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]

/-- A map read through a relabelling of its source, beside `ℛ`, before a passage relabelled in the same way. -/
theorem kron_one_mul_submatrix_pass {A B B' Rr : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    [Fintype Rr] [DecidableEq Rr] (W' : Matrix A B' ℂ) (e : B ≃ B') (Q' : Matrix (B' × Rr) (Rr × B') ℂ) :
    ((W'.submatrix id e) ⊗ₖ (1 : Matrix Rr Rr ℂ)) * Q'.submatrix (Prod.map e id) (Prod.map id e) =
      ((W' ⊗ₖ (1 : Matrix Rr Rr ℂ)) * Q').submatrix id (Equiv.prodCongr (Equiv.refl Rr) e) := by
  have h1 : (W'.submatrix id e) ⊗ₖ (1 : Matrix Rr Rr ℂ) =
      (W' ⊗ₖ (1 : Matrix Rr Rr ℂ)).submatrix id (Equiv.prodCongr e (Equiv.refl Rr)) := by
    ext ⟨a, r⟩ ⟨b, r'⟩; rfl
  rw [h1, show Q'.submatrix (Prod.map e id) (Prod.map id e) =
      Q'.submatrix (Equiv.prodCongr e (Equiv.refl Rr)) (Equiv.prodCongr (Equiv.refl Rr) e) from rfl,
    Matrix.submatrix_mul_equiv]

include xfer roots conj keep positive in
/-- **Lemma 15.56 (v): `τ` is the compression by `ρ_X` of the passage of `ℛ` through `𝒩 ⊗ T_X`**, for a family of
readouts that commutes with the passages of the further lists: `(ρ_X ⊗ 1) τ = Φ_{T_X} (1 ⊗ ρ_X)`. -/
theorem longTau_intertwines_of (hpc : IsPlace M s pc)
    (X : GradeZeroRange M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)))
    (H : HostHyps pc c (X.pass [])) (Y : Lifted X)
    (i : Matrix (X.Xo × (Gh × Gm)) Y.Λ.L ℂ) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c (X.pass []))
    (hψ : Y.Λ.ψ = liftPsi pc c (X.pass []) i) (J : Readout M d s) (hJN : ReadoutNatural M d s t J)
    (hu : Transparent (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t)) ((shoreFamily M).frameUnit s)) :
    (realOf J Y ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i =
      longPhi (shoreFamily M) s t ((K).strCarrier (realPow (wordLen X.word))) *
        ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ realOf J Y) := by
  have hk' := GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d s t hpc X
  obtain ⟨hP, hPh, -, -⟩ := place_leg_facts M s hpc
  set I1 := (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) with hI1
  set J' := J X.word * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (X.incl ⊗ₖ (1 : Matrix Gm Gm ℂ))) with hJ'
  set e := hxmEquiv X.Xo Gh Gm with he
  set Ψ := besidePass (shoreFamily M) t (legHPass M s t) (longerPassN M xfer roots conj keep positive d s t hpc X)
    with hΨ
  set Ψh := hxmPass (shoreFamily M) t (legHPass M s t) (longerPassN M xfer roots conj keep positive d s t hpc X)
    with hΨh
  set V := genSandwich (capConN M s pc c) (liftHostPass (M := M) (sort := s) X.pass) (omegaIns M s pc) with hV
  have hA : liftEncoding Y = encodingHat pc c (X.pass []) * i := by
    rw [← liftEncodingR_eq_liftEncoding Y hP hPh Y.Λ.morita]
    exact liftEncodingR_eq_encodingHat Y i hψ
  have hρ : realOf J Y = J' * encodingHat pc c (X.pass []) * i := by
    unfold realOf; rw [hA, hJ']; simp only [Matrix.mul_assoc]
  have hVe : encodingHat pc c (X.pass []) = V.submatrix id e := by
    rw [hV, ← encodingHat_reindex H, Matrix.submatrix_submatrix, he]; simp
  have nV : CommutesPass Ψh Ψh V :=
    genSandwich_commutes _ _ _ (capConN_commutes M s t hpc)
      (liftHostPass_commutes M xfer roots conj keep positive d s t hpc X hk')
      (omegaIns_commutes M s t hpc hu)
  have nJ' : CommutesPass Ψh (longStrPass (K) s t (realPow (wordLen X.word))) J' :=
    ((CommutesPass.passOne (cX := longStrPass (K) s t [false])).passKron
      ((objIncl_commutes M xfer roots conj keep positive d s t hpc X hk').passKron
        (CommutesPass.passOne (cX := longStrPass (K) s t [true])))).passComp (hJN X.word)
  have nat : ((J' * V) ⊗ₖ I1) * Ψh = longStrPass (K) s t (realPow (wordLen X.word)) * (I1 ⊗ₖ (J' * V)) :=
    (nV.passComp nJ').symm
  have hcomm := longer_besidePass_comm M xfer roots conj keep positive d s t c hpc X hk'
  have hPii : hostPiFull pc c (X.pass []) * i = i := by rw [← hii, Matrix.mul_assoc, hi, Matrix.mul_one]
  set W := J' * encodingHat pc c (X.pass []) with hW
  have k1 : (W * i) ⊗ₖ I1 = (W ⊗ₖ I1) * (i ⊗ₖ I1) := by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have k2 : (i ⊗ₖ I1) * (iᴴ ⊗ₖ I1) = hostPiFull pc c (X.pass []) ⊗ₖ I1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hii]
  have k3 : (I1 ⊗ₖ hostPiFull pc c (X.pass [])) * (I1 ⊗ₖ i) = I1 ⊗ₖ i := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hPii]
  have step : (realOf J Y ⊗ₖ I1) * longTau M s t (longerPassN M xfer roots conj keep positive d s t hpc X) i =
      (W ⊗ₖ I1) * Ψ * (I1 ⊗ₖ i) := by
    show (realOf J Y ⊗ₖ I1) * ((iᴴ ⊗ₖ I1) * Ψ * (I1 ⊗ₖ i)) = _
    rw [hρ]
    calc ((W * i) ⊗ₖ I1) * ((iᴴ ⊗ₖ I1) * Ψ * (I1 ⊗ₖ i))
        = (W ⊗ₖ I1) * ((i ⊗ₖ I1) * (iᴴ ⊗ₖ I1)) * Ψ * (I1 ⊗ₖ i) := by
          rw [k1]; simp only [Matrix.mul_assoc]
      _ = (W ⊗ₖ I1) * (Ψ * ((I1 ⊗ₖ hostPiFull pc c (X.pass [])) * (I1 ⊗ₖ i))) := by
          rw [k2, Matrix.mul_assoc (W ⊗ₖ I1) _ Ψ, hcomm]; simp only [Matrix.mul_assoc]; rfl
      _ = (W ⊗ₖ I1) * Ψ * (I1 ⊗ₖ i) := by rw [k3, Matrix.mul_assoc]
  have k4 : (I1 ⊗ₖ (J' * V)).submatrix id (Equiv.prodCongr (Equiv.refl ((shoreFamily M).Tup t)) e) =
      I1 ⊗ₖ ((J' * V).submatrix id e) := by
    ext ⟨r, a⟩ ⟨r', b⟩; rfl
  rw [step, hW, hVe, show J' * V.submatrix id e = (J' * V).submatrix id e from rfl, hΨ, besidePass_eq_hxmPass,
    ← hΨh, kron_one_mul_submatrix_pass, nat,
    show (longStrPass (K) s t (realPow (wordLen X.word)) * (I1 ⊗ₖ (J' * V))).submatrix id
        (Equiv.prodCongr (Equiv.refl ((shoreFamily M).Tup t)) e) =
      longStrPass (K) s t (realPow (wordLen X.word)) *
        (I1 ⊗ₖ (J' * V)).submatrix id (Equiv.prodCongr (Equiv.refl ((shoreFamily M).Tup t)) e) from rfl,
    k4, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hρ, hW, hVe]
  rfl

end Shores

end SymPlGH.Paper.Section15Steps
