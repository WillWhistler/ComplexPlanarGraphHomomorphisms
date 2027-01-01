module

public import SymPlGH.Evaluation.Odd.Structure.FineRightSquare
public import SymPlGH.Evaluation.Odd.Structure.FineCable
public import SymPlGH.Problem.Marked.MarkedTwoSiteProjectionTransport
public import SymPlGH.Problem.NativeFine.NativeFineMatrixHost
public import SymPlGH.Problem.Placed.PlacedDoubleFineCycle
public import SymPlGH.Problem.CurrentCodeMapBankAssociator
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.FiveRailExchangeLaws
public import SymPlGH.Core.CoordinateDualCup

/-!
# The right square of the masked passage at the fine palette (Lemmas 15.16 and 13.3)

Lemma 15.16 (Lemma 13.3 applies with `D_L`, `Y ⊗ D_L`, `W_sq`, `Q_sq`, `A_sq` and `ξ`; finite raw type enters
through the serial powers of `A_sq`, actual at the boundary of `Y ⊗ D_L`. It gives `W_sq (I ⊗ Q_sq) W_sq^* = Q_sq ⊗ I`).

The matrix identities used to place the two operators of the transport:

* `cabledSquare_eq_mul`: `W = (I ⊗ R)(c ⊗ I)` is the product of the two parallel products, read through
  the associators;
* `rightEndAct_eq_capped`: `act'` is the cap of `Y` against the conjugate end inclusion,
  `act' = (cap ⊗ I)(I ⊗ J̄)` (the projection `j_L(d)` read on the dual leg).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {Y D : Type} [Fintype Y] [DecidableEq Y] [Fintype D] [DecidableEq D]
  {c : Matrix (Y × D) (D × Y) ℂ} {J : Matrix (Y × Y) D ℂ} {R : Matrix (D × D) (D × D) ℂ}

/-- **`W = (I ⊗ R)(c ⊗ I)` through the associators.** -/
theorem cabledSquare_eq_mul :
    cabledSquare c R =
      (((1 : Matrix Y Y ℂ) ⊗ₖ R).submatrix (Equiv.prodAssoc Y D D) (Equiv.prodAssoc Y D D)) *
        ((c ⊗ₖ (1 : Matrix D D ℂ)).submatrix id (Equiv.prodAssoc D Y D).symm) := by
  ext ⟨⟨x, i⟩, a⟩ ⟨d, ⟨y, l⟩⟩
  rw [Matrix.mul_apply, cabledSquare_apply]
  simp only [Fintype.sum_prod_type, submatrix_apply, kroneckerMap_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, id, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  apply Finset.sum_congr rfl
  intro z _
  ring

/-- The submatrix of a unitary by two equivalences is unitary. -/
theorem submatrix_equiv_unitary {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {γ δ : Type} [Fintype γ] [Fintype δ] [DecidableEq γ] [DecidableEq δ] (M : Matrix α β ℂ)
    (e : γ ≃ α) (f : δ ≃ β) (h : Mᴴ * M = 1) : (M.submatrix e f)ᴴ * M.submatrix e f = 1 := by
  rw [conjTranspose_submatrix, submatrix_mul_equiv _ _ _ e _, h, submatrix_one_equiv]

/-- **`W` is unitary** when `c` and `R` are. -/
theorem cabledSquare_isometry (hc : cᴴ * c = 1) (hR : Rᴴ * R = 1) : (cabledSquare c R)ᴴ * cabledSquare c R = 1 := by
  have h1 : ((1 : Matrix Y Y ℂ) ⊗ₖ R)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ R) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hR,
      one_kronecker_one]
  have h2 : (c ⊗ₖ (1 : Matrix D D ℂ))ᴴ * (c ⊗ₖ (1 : Matrix D D ℂ)) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hc,
      one_kronecker_one]
  have h1' := submatrix_equiv_unitary _ (Equiv.prodAssoc Y D D) (Equiv.prodAssoc Y D D) h1
  have h2' := submatrix_equiv_unitary _ (Equiv.refl _) (Equiv.prodAssoc D Y D).symm h2
  rw [cabledSquare_eq_mul, conjTranspose_mul]
  calc _ = ((c ⊗ₖ (1 : Matrix D D ℂ)).submatrix id (Equiv.prodAssoc D Y D).symm)ᴴ *
        ((((1 : Matrix Y Y ℂ) ⊗ₖ R).submatrix (Equiv.prodAssoc Y D D) (Equiv.prodAssoc Y D D))ᴴ *
          ((1 : Matrix Y Y ℂ) ⊗ₖ R).submatrix (Equiv.prodAssoc Y D D) (Equiv.prodAssoc Y D D)) *
        (c ⊗ₖ (1 : Matrix D D ℂ)).submatrix id (Equiv.prodAssoc D Y D).symm := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h1', Matrix.mul_one]; exact h2'

/-- The capped form of the right action: `(cap ⊗ I)(I ⊗ J̄)`, read through the associator. -/
def cappedAct (Jbar : Matrix (Y × Y) D ℂ) : Matrix (Unit × Y) (Y × D) ℂ :=
  ((coordinateCupColumn : Matrix (Y × Y) Unit ℂ)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
    (((1 : Matrix Y Y ℂ) ⊗ₖ Jbar).submatrix (Equiv.prodAssoc Y Y Y) id)

/-- **`act'` is the cap of `Y` against the conjugate inclusion on the dual leg**: with
`J̄(t, s) = J(s, t)`, the capped action is `act'` with a unit row index. -/
theorem cappedAct_apply (Jbar : Matrix (Y × Y) D ℂ) (hbar : ∀ s t l, Jbar (t, s) l = J (s, t) l)
    (s : Y) (t : Y) (l : D) : cappedAct Jbar ((), s) (t, l) = rightEndAct J s (t, l) := by
  rw [cappedAct, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, submatrix_apply, kroneckerMap_apply, Equiv.prodAssoc_apply, id,
    Matrix.one_apply, conjTranspose_apply, coordinateCupColumn, of_apply, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero, apply_ite star, star_one, star_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, rightEndAct, hbar, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- **The projection `Q = act'^* act'` from the capped action.** -/
theorem cappedAct_gram (Jbar : Matrix (Y × Y) D ℂ) (hbar : ∀ s t l, Jbar (t, s) l = J (s, t) l) :
    (cappedAct Jbar)ᴴ * cappedAct Jbar = (rightEndAct J)ᴴ * rightEndAct J := by
  ext tl tl'
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [conjTranspose_apply, cappedAct_apply Jbar hbar]

section Basis

variable {S : Type} [Fintype S] [DecidableEq S] (B : Matrix S S ℂ)

/-- The rank-one projections `|b̄_l⟩⟨b̄_l|` of the columns of a unitary, as a map `S → End(S)`. -/
def basisProjections : Matrix (S × S) S ℂ := Matrix.of fun ab l => star (B ab.1 l) * B ab.2 l

variable {B}

/-- For a coisometry `B`, the basis projections summed over `l` give the Kronecker delta. -/
theorem basisProjections_sum (hB : B * Bᴴ = 1) (t u : S) :
    ∑ l, basisProjections B (t, u) l = if t = u then 1 else 0 := by
  have h := congrFun (congrFun hB u) t
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [basisProjections, of_apply, conjTranspose_apply] at h ⊢
  rw [show (∑ l, star (B t l) * B u l) = ∑ l, B u l * star (B t l) from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _, h]
  by_cases e : t = u
  · simp [e]
  · simp [e, Ne.symm e]

/-- The conjugate of a basis projection entry is the entry with the indices swapped. -/
theorem basisProjections_star (s y l : S) :
    star (basisProjections B (s, y) l) = basisProjections B (y, s) l := by
  simp only [basisProjections, of_apply, star_mul', star_star, mul_comm]

/-- For a unitary `B`, the right action of the basis projections is a coisometry. -/
theorem basisProjections_iso (hB : Bᴴ * B = 1) (hB' : B * Bᴴ = 1) :
    rightEndAct (basisProjections B) * (rightEndAct (basisProjections B))ᴴ = 1 := by
  ext s s'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  have hcol : ∀ l, ∑ t, B t l * star (B t l) = 1 := by
    intro l
    have h := congrFun (congrFun hB l) l
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    simp only [conjTranspose_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have e : ∀ l, ∑ t, rightEndAct (basisProjections B) s (t, l) *
      (rightEndAct (basisProjections B))ᴴ (t, l) s' = star (B s l) * B s' l := by
    intro l
    simp only [rightEndAct, basisProjections, conjTranspose_apply, of_apply, star_mul', star_star]
    rw [← mul_one (star (B s l) * B s' l), ← hcol l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e]
  have := basisProjections_sum hB' s s'
  simp only [basisProjections, of_apply] at this
  rw [this, Matrix.one_apply]

end Basis

end SymPlGH.CopyPartition

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open scoped Classical Matrix Kronecker

variable {q : ℕ}

namespace ResiduePalette

variable {l r a b : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  {I O : Type} [Fintype I] [Fintype O]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q' : Fin b → R.PortCurrent}
  {J : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) O ℂ}

/-- A member up to a nonzero field scalar is a member. -/
theorem currentCodeMapBank_of_fieldScalar {s : P.field.K} (live : s ≠ 0) {T : Matrix O I ℂ}
    (paid : P.field.complexEmbedding s • T ∈ R.currentCodeMapBank u v p q' J K) :
    T ∈ R.currentCodeMapBank u v p q' J K := by
  obtain ⟨G, t, tLive, read⟩ := paid
  refine ⟨G, t * s, mul_ne_zero tLive live, ?_⟩
  simpa only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← map_mul] using read

end ResiduePalette

/-- Entrywise conjugation commutes with the ordered product chart. -/
theorem orderedProductChart_mapStar {X Y : Type} {l r n m : ℕ}
    (A : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ) (B : Matrix (Fin m → Fin l ⊕ Fin r) Y ℂ) :
    (orderedProductChart A B).map star = orderedProductChart (A.map star) (B.map star) := by
  ext x ⟨i, j⟩
  simp [orderedProductChart, kroneckerMap_apply]

/-- For a real one-site chart `J`, the bent cup inclusion is the ordered product chart of `J` with
    itself. -/
theorem bentCupInclusion_oneSite {l r : ℕ} {I : Type} (J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ)
    (real : ∀ x i, star (J x i) = J x i) :
    bentCupInclusion J = orderedProductChart J J := by
  ext pins ⟨a, b⟩
  let cut := (Fin.appendEquiv 1 1).symm pins
  have flip : cut.2 ∘ Fin.rev = cut.2 := by
    funext i
    exact congrArg cut.2 (Subsingleton.elim i.rev i)
  have split : Fin.append cut.1 (cut.2 ∘ Fin.rev) = pins := by
    rw [flip]
    exact (Fin.appendEquiv 1 1).apply_symm_apply pins
  calc
    _ = J cut.1 a * star (J cut.2 b) :=
      (congrArg (fun p => bentCupInclusion J p (a, b)) split).symm.trans
        (bentCupInclusion_apply J cut.1 cut.2 a b)
    _ = _ := by rw [real]; rfl

/-- Negation commutes with appending tuples. -/
theorem fin_append_neg {n m : ℕ} {G : Type} [AddGroup G] (x : Fin n → G) (y : Fin m → G) :
    -Fin.append x y = Fin.append (-x) (-y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp
  · simp

/-- **The right square of the masked passage at the fine palette of a support pair** (Lemma 15.16):
for the masked passage `c` (the charged fine crossing with the flat field `w`), the fine end inclusion
`J = j_L` and `R_L` the compression of the cable of `c` by `J`,
`c(I ⊗ act') = (act' ⊗ I)(I ⊗ R_L)(c ⊗ I)` with `act'(y ⊗ d) = j_L(d) y`, in entries. The transport of
ranges of Lemma 13.3 is the palette theorem `commutes_projection_of_finiteTwoSiteRays`, applied to
`W_sq = (I ⊗ R_L)(c ⊗ I)` and `Q_sq = act'^* act'` placed on the boundary `Y ⊗ D_L`. -/
theorem SupportFinePalette.rightSquare {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR) :
    let w := fun s : S => X.presentation.field.complexEmbedding (X.fieldR (CR.column.symm (CR.referenceClass, s)))
    let c := FR.chargedFineCrossing w
    let V := FR.referenceSourceEndInclusion
    let RL := restrictProbePassage V (reverseEndPassage (checkerboardMatePassage c))
    ∀ (x a d l t : S), ∑ s, c (x, a) (d, s) * V (s, t) l =
      ∑ i, ∑ z, ∑ x', V (x, x') i * RL (i, a) (z, l) * c (x', z) (d, t) := by
  intro w c V RL
  obtain ⟨Q, R, core, hadamard, common, periodic, M, power, edge, left, right, conj, keep, finite, sLive,
    tLive, hL, hR, readL, readR, maskR, placedMaskR, readMaskR, fieldR, placedFieldR, offR, unitR, maskL,
    placedMaskL, readMaskL, fieldL, placedFieldL, offL, unitL⟩ := X
  subst core
  let emb := Q.field.complexEmbedding
  let _ : Nonempty S := ⟨CR.anchor⟩
  have flat (s : S) : star (w s) * w s = 1 := by
    apply unitR
    apply (CR.maskClass _).mp
    rw [Equiv.apply_symm_apply]
  have crossBlocks := FR.chargedFineCrossing_blocks w flat
  obtain ⟨seed, _⟩ := FR.chargedFineCrossing_units w flat
  obtain ⟨G⟩ := nonempty_placedMaskedReturn (R := R) common periodic maskR placedMaskR S readMaskR
  obtain ⟨QL⟩ := G.nonempty_fineClassProjection CR FR hadamard M edge left right
  have wire := R.paid_neutralRightBankIdentity M (Fin.pos CR.anchor.val) power hadamard
  obtain ⟨Xr, hXr, Rlaw, _⟩ := QL.exists_paidFineSelfPassage FR hadamard M power edge left right conj keep
    placedMaskR readMaskR placedFieldR offR flat wire (finite _)
  have hRL : RL = Xr.exchange := hXr.symm
  -- the end inclusion
  have hV : V = basisProjections FR.referenceSourceBasis := by
    ext ⟨a, b⟩ c'
    exact FR.referenceSourceEndInclusion_apply a b c'
  have hB := FR.referenceSourceBasis_unitary
  have hJsum : ∀ t u, ∑ l, V (t, u) l = if t = u then 1 else 0 := by
    rw [hV]; exact basisProjections_sum hB.2
  have hJh : ∀ s y l, star (V (s, y) l) = V (y, s) l := by
    rw [hV]; exact basisProjections_star
  have hiso : rightEndAct V * (rightEndAct V)ᴴ = 1 := by
    rw [hV]; exact basisProjections_iso hB.1 hB.2
  -- the laws of `R_L`
  set Rx := Xr.exchange with hRx
  have hRfirst : ∀ i a l, ∑ z, Rx (i, a) (z, l) = if i = l then 1 else 0 := Xr.units.first
  have hRsecond : ∀ i a d, ∑ k, Rx (i, a) (d, k) = if a = d then 1 else 0 := Xr.units.second
  have hRcounit : ∀ a z l, ∑ i, Rx (i, a) (z, l) = if a = z then 1 else 0 := by
    intro a z l
    have herm : ∀ i, Rx (i, a) (z, l) = star (Rx (l, a) (z, i)) := by
      intro i
      have h := congrFun (congrFun (Rlaw.hermitian a z) i) l
      simp only [conjTranspose_apply, passageBlock] at h
      exact h.symm
    simp only [herm]
    rw [← star_sum, hRsecond]
    split_ifs <;> simp
  have second := reindexPassage_unitary (Equiv.prodComm S S) (Equiv.prodComm S S) Rx Xr.iso Xr.coiso
  have secondLaws : CheckerboardBlockProjections (secondProbeExchange Rx) := by
    refine checkerboardBlockProjections_of_copyNatural _ second.1 second.2 Xr.copyRight ?_
    intro o
    ext x b
    rw [Matrix.sum_apply]
    simp only [passageBlock, secondProbeExchange, submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
    rw [hRsecond, Matrix.one_apply]
  have hC1 : ∀ i' i d a k, ∑ z, Rx (i', z) (d, k) * Rx (i, a) (z, k) =
      if i' = i then Rx (i, a) (d, k) else 0 := by
    intro i' i d a k
    have h := congrFun (congrFun (secondLaws.columnProduct k i i') a) d
    simp only [Matrix.mul_apply, passageBlock, secondProbeExchange, submatrix_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk] at h
    rw [show (∑ z, Rx (i', z) (d, k) * Rx (i, a) (z, k)) = ∑ z, Rx (i, a) (z, k) * Rx (i', z) (d, k) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, h]
    by_cases e : i = i'
    · subst e
      simp only [ite_true]
      rfl
    · simp [e, Ne.symm e]
  -- the left square
  have hleft : ∀ (x : S) (z d l : S) (t : S), ∑ s, c (x, z) (d, s) * V (s, t) l =
      ∑ i, ∑ a, ∑ x', V (x, x') i * c (x', z) (a, t) * Rx (i, a) (d, l) := by
    have iso : (restrictProbePassage V (reverseEndPassage (checkerboardMatePassage c)))ᴴ *
        restrictProbePassage V (reverseEndPassage (checkerboardMatePassage c)) = 1 := by
      rw [← hXr]; exact Xr.iso
    intro x z d l t
    rw [leftSquare_of_restrict_isometry crossBlocks V FR.referenceSourceEndInclusion_isometry iso x z d l t,
      ← hXr]
  -- the charts of the palette
  let ls := fun _ : Fin 1 => false
  let rs := fun _ : Fin 1 => true
  let cur := fun x : R.PortCurrent => fun _ : Fin 1 => x
  let Lp := physicalPinChart (leftColourEmbedding q q)
  let Kp := physicalPinChart (controlEmbedding q q)
  let JL := Lp * CR.fineInclusion
  let JR := Kp * CR.referenceMaskInclusion
  let p := placedFieldR.gadget.portCurrent 0
  have lIso : JLᴴ * JL = 1 := by
    rw [show JL = Lp * CR.fineInclusion from rfl, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Lpᴴ Lp, physicalPinChart_isometry, Matrix.one_mul, CR.fineInclusion_isometry]
  have rIso : JRᴴ * JR = 1 := by
    rw [show JR = Kp * CR.referenceMaskInclusion from rfl, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Kpᴴ Kp, physicalPinChart_isometry, Matrix.one_mul,
      CR.referenceMaskInclusion_isometry]
  have lReal : JL.map star = JL :=
    SymmetricCycleRead.finePhysicalChart_real CR (leftColourEmbedding q q)
  have rReal : JR.map star = JR := by
    ext x i
    simp only [JR, Kp, Matrix.map_apply, Matrix.mul_apply, physicalPinChart,
      MaskedHadamardClassNumbering.referenceMaskInclusion, Matrix.of_apply, star_sum, star_mul',
      apply_ite star, star_one, star_zero]
  have rRealE : ∀ x i, star (JR x i) = JR x i := fun x i => congrFun (congrFun rReal x) i
  have fineWire : (1 : Matrix S S ℂ) ∈ R.currentCodeMapBank ls ls (cur 0) (cur 0) JL JL :=
    ⟨QL.rectangular, QL.scalar⁻¹, inv_ne_zero QL.scalarLive, by
      simpa only [Matrix.mul_one] using QL.rectangular_table⟩
  have placeField := placedFieldR.paid_referenceMaskDiagonal (C := CR) offR wire
  have placeFieldAdj := R.currentCodeMapBank_adjoint M edge left right conj keep placeField
  have phaseIso : (Matrix.diagonal w)ᴴ * Matrix.diagonal w = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    exact (congrArg Matrix.diagonal (funext flat)).trans Matrix.diagonal_one
  have rightWire : (1 : Matrix S S ℂ) ∈ R.currentCodeMapBank rs rs (cur p) (cur p) JR JR := by
    have product := R.currentCodeMapBank_series (by convert rIso) placeFieldAdj placeField
    rw [show Matrix.diagonal w * (Matrix.diagonal w)ᴴ = 1 from
      (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl S)).mp phaseIso] at product
    exact product
  have negCurrent : -(cur p) = cur (-p) := funext fun i => Pi.neg_apply (cur p) i
  have rightDual : (1 : Matrix S S ℂ) ∈ R.currentCodeMapBank rs rs (cur (-p)) (cur (-p)) JR JR := by
    simpa only [rReal, negCurrent] using R.currentCodeMapBank_oneSiteDualWire rightWire
  have grade : p.2 = 1 := by
    change (placedFieldR.gadget.portCurrent 0).2 = 1
    rw [← placedFieldR.gadget.unaryCurrent_right]
    exact neg_injective placedFieldR.compensated
  have split := QL.paid_scaledFineSourceEndInclusion FR hadamard M p grade edge rightWire rightDual
  have cross := QL.paid_chargedFineCrossing FR hadamard M power edge left right conj keep placedMaskR
    readMaskR placedFieldR offR wire
  -- `R_L` placed
  have zero2 : (0 : Fin (1 + 1) → R.PortCurrent) = Fin.append (cur 0) (cur 0) := by
    have h : Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent) = 0 := by
      funext i
      exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i
    exact h.symm
  have Rbank : Rx ∈ R.currentCodeMapBank (Fin.append ls ls) (Fin.append ls ls)
      (Fin.append (cur 0) (cur 0)) (Fin.append (cur 0) (cur 0))
      (orderedProductChart JL JL) (orderedProductChart JL JL) := by
    rw [← zero2]
    exact ⟨Xr.placement, Xr.scale, Xr.scaleLive, Xr.read⟩
  -- `W_sq` placed
  have cW := R.currentCodeMapBank_assocInputRight (R.currentCodeMapBank_parallel cross fineWire)
  have rW := R.currentCodeMapBank_assocBothLeft (R.currentCodeMapBank_parallel rightWire Rbank)
  have midIso := orderedProductChart_isometry _ _ (orderedProductChart_isometry JR JL rIso lIso) lIso
  have Wbank : cabledSquare c Rx ∈ R.currentCodeMapBank (Fin.append ls (Fin.append rs ls))
      (Fin.append (Fin.append rs ls) ls) (Fin.append (cur 0) (Fin.append (cur p) (cur 0)))
      (Fin.append (Fin.append (cur p) (cur 0)) (cur 0))
      (orderedProductChart JL (orderedProductChart JR JL))
      (orderedProductChart (orderedProductChart JR JL) JL) := by
    rw [cabledSquare_eq_mul]
    exact R.currentCodeMapBank_series (by convert midIso) cW rW
  -- `Q_sq` placed: `act'` is the cap of `Y` against the conjugate end inclusion
  let t := MaskedDoubleHadamardForm.referenceSourceEndScale CR
  have tReal : star t = t := MaskedDoubleHadamardForm.referenceSourceEndScale_star CR
  let Vbar : Matrix (S × S) S ℂ := V.map star
  have hbar : ∀ s t' l, Vbar (t', s) l = V (s, t') l := by
    intro s t' l
    rw [← hJh]
    rfl
  have vbar : t • Vbar ∈ R.currentCodeMapBank ls (Fin.append rs rs) (cur 0)
      (Fin.append (cur (-p)) (cur p)) JL (orderedProductChart JR JR) := by
    have h := R.currentCodeMapBank_conjugate M conj keep edge left right split
    have e1 : (t • V).map (starRingEnd ℂ) = t • Vbar := by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, starRingEnd_apply, star_mul', tReal,
        Vbar]
    have e2 : JL.map (starRingEnd ℂ) = JL := by
      ext i j
      exact congrFun (congrFun lReal i) j
    have e3 : (orderedProductChart JR JR).map (starRingEnd ℂ) = orderedProductChart JR JR := by
      rw [show (orderedProductChart JR JR).map (starRingEnd ℂ) = (orderedProductChart JR JR).map star
        from rfl, orderedProductChart_mapStar, rReal]
    have e4 : -(cur 0) = cur 0 := by funext i; simp [cur]
    have e5 : -Fin.append (cur p) (cur (-p)) = Fin.append (cur (-p)) (cur p) := by
      rw [fin_append_neg, negCurrent, show -(cur (-p)) = cur p from funext fun _ => neg_neg p]
    rw [e1, e2, e3, e4, e5] at h
    exact h
  have IdV := R.currentCodeMapBank_assocOutputLeft (R.currentCodeMapBank_parallel rightWire vbar)
  have cup : (coordinateCupColumn : Matrix (S × S) Unit ℂ) ∈ R.currentCodeMapBank Fin.elim0
      (Fin.append rs rs) Fin.elim0 (Fin.append (cur p) (cur (-p))) emptyPacketChart
      (orderedProductChart JR JR) := by
    rw [← bentCupInclusion_oneSite JR rRealE]
    exact R.currentCodeMapBank_bendIdentity JR rightWire
  have capId := R.currentCodeMapBank_parallel (R.currentCodeMapBank_adjoint M edge left right conj keep cup)
    rightWire
  have triIso := orderedProductChart_isometry _ _ (orderedProductChart_isometry JR JR rIso rIso) rIso
  have actB := R.currentCodeMapBank_series (by convert triIso) IdV capId
  have outIso := orderedProductChart_isometry (emptyPacketChart (l := q) (r := q)) JR
    (by ext ⟨⟩ ⟨⟩; simp [emptyPacketChart, Matrix.mul_apply]) rIso
  have Qb0 := R.currentCodeMapBank_series (by convert outIso) actB
    (R.currentCodeMapBank_adjoint M edge left right conj keep actB)
  have hact : ((coordinateCupColumn : Matrix (S × S) Unit ℂ)ᴴ ⊗ₖ (1 : Matrix S S ℂ)) *
      (((1 : Matrix S S ℂ) ⊗ₖ (t • Vbar)).submatrix (Equiv.prodAssoc S S S) id) = t • cappedAct Vbar := by
    have e : ((1 : Matrix S S ℂ) ⊗ₖ (t • Vbar)).submatrix (Equiv.prodAssoc S S S) id =
        t • ((1 : Matrix S S ℂ) ⊗ₖ Vbar).submatrix (Equiv.prodAssoc S S S) id := by
      ext i j
      simp only [submatrix_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [e, Matrix.mul_smul]
    rfl
  rw [hact] at Qb0
  let sK : Q.field.K := (q : Q.field.K) ^ 2 / (Fintype.card (Fin (Fintype.card (Fin q) / S.card)) : Q.field.K)
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos CR.anchor.val).ne'
  have : Nonempty (Fin (Fintype.card (Fin q) / S.card)) := ⟨CR.referenceClass⟩
  have hD : (Fintype.card (Fin (Fintype.card (Fin q) / S.card)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have pay : emb sK = t * t := by
    rw [MaskedDoubleHadamardForm.referenceSourceEndScale_sq]
    simp only [sK, emb, map_div₀, map_pow, map_natCast]
  have live : sK ≠ 0 := (map_ne_zero emb).mp (by
    simp only [sK, emb, map_div₀, map_pow, map_natCast]
    exact div_ne_zero (pow_ne_zero _ hq) hD)
  have Qbank : (rightEndAct V)ᴴ * rightEndAct V ∈ R.currentCodeMapBank (Fin.append rs ls) (Fin.append rs ls)
      (Fin.append (cur p) (cur 0)) (Fin.append (cur p) (cur 0))
      (orderedProductChart JR JL) (orderedProductChart JR JL) := by
    apply R.currentCodeMapBank_of_fieldScalar live
    rw [pay, ← cappedAct_gram Vbar hbar]
    simpa only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, tReal] using Qb0
  -- the transport of ranges Lemma 13.3 at the palette
  set A := rightEndAct V with hA
  have Wiso : (cabledSquare c Rx)ᴴ * cabledSquare c Rx = 1 :=
    cabledSquare_isometry crossBlocks.unitary.1 Xr.iso
  have herm : (Aᴴ * A).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have idem : IsIdempotentElem (Aᴴ * A) := by
    change Aᴴ * A * (Aᴴ * A) = Aᴴ * A
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hiso, Matrix.one_mul]
  have anchor : (Aᴴ * A) *ᵥ (Aᴴ *ᵥ w) = Aᴴ *ᵥ w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hiso, Matrix.mul_one]
  have wLive : w ≠ 0 := by
    intro h
    have := flat CR.anchor
    rw [h] at this
    simp at this
  have ηLive : Aᴴ *ᵥ w ≠ 0 := by
    intro h
    apply wLive
    rw [← Matrix.one_mulVec w, ← hiso, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  have εLive : (fun _ : S => (1 : ℂ)) ≠ 0 := fun h => one_ne_zero (congrFun h CR.anchor)
  have hostFlip := cabled_hostFlip w hJh hleft seed hC1 hRsecond
  have probeFlip := cabled_probeFlip crossBlocks.rowSum hRfirst
  have preserves := R.commutes_projection_of_finiteTwoSiteRays (side := false)
    (host := Fin.append rs ls) (hc := Fin.append (cur p) (cur 0)) JL (orderedProductChart JR JL) lIso
    (orderedProductChart_isometry JR JL rIso lIso) (Aᴴ * A) (cabledSquare c Rx) Wiso herm idem
    (Aᴴ *ᵥ w) (fun _ => 1) ηLive εLive anchor hostFlip probeFlip Qbank fineWire Wbank M conj keep edge left
    right (finite _)
  intro x a d l t
  rw [hRL]
  exact rightSquare_apply_of_commute hJsum hRcounit hiso preserves x a d l t

end SymPlGH.TwoSorted
