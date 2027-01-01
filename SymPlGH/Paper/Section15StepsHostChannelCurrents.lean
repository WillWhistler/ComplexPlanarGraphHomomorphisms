module

public import SymPlGH.Paper.Section15StepsHostChannel
public import SymPlGH.Problem.CurrentCodeMapBankChargedTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The closure of a wire beside a label wire, for a wire with currents (Lemma 15.27(i), (ii))

The statements of `Section15StepsHostChannel` for a wire `U` whose boundary carries currents `p`: the identity of
`U` realisable at the currents `p`, the maps of `D ⊗ U` and of `U ⊗ D` realisable with the currents `p` on `U` and
`0` on the one-site label wire `D`. The currents of `U` and of its dual cancel in the closure, so the host channel
and the anchored expectation on `D ⊗ Dᵛ` are realisable at current zero as before.

* `closedPair_memC`, `dualSwap_memC`: the closure of `U` and the dual transpose with the factors exchanged.
* `anchored_of_transportedProjectionC`: Lemma 15.27(ii) for a wire with currents.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Classical Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
attribute [default_instance 101] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "Colour" => Fin l ⊕ Fin r
local notation "emb" => P.field.complexEmbedding

section Words

variable {α : Type}

theorem word_mid_gen {k : ℕ} (a a' : Fin 1 → α) (b b' : Fin k → α) (h : 1 + ((k + k) + 1) = (1 + k) + (1 + k)) :
    Fin.append (Fin.append a b) (Fin.append a' b' ∘ Fin.rev) ∘ Fin.cast h =
      Fin.append a (Fin.append (Fin.append b (b' ∘ Fin.rev)) (a' ∘ Fin.rev)) := by
  funext j
  refine Fin.addCases (fun t => ?_) (fun t' => ?_) j
  · rw [Function.comp_apply, Fin.append_left,
      show Fin.cast h (Fin.castAdd ((k + k) + 1) t) = Fin.castAdd (1 + k) (Fin.castAdd k t) from
        Fin.ext (by simp), Fin.append_left, Fin.append_left]
  · rw [Fin.append_right]
    refine Fin.addCases (fun u => ?_) (fun v => ?_) t'
    · rw [Fin.append_left]
      refine Fin.addCases (fun w => ?_) (fun w => ?_) u
      · rw [Function.comp_apply, Fin.append_left,
          show Fin.cast h (Fin.natAdd 1 (Fin.castAdd 1 (Fin.castAdd k w))) =
            Fin.castAdd (1 + k) (Fin.natAdd 1 w) from Fin.ext (by simp), Fin.append_left,
          Fin.append_right]
      · rw [Function.comp_apply, Fin.append_right,
          show Fin.cast h (Fin.natAdd 1 (Fin.castAdd 1 (Fin.natAdd k w))) =
            Fin.natAdd (1 + k) ⟨w.val, by omega⟩ from Fin.ext (by simp; omega),
          Fin.append_right, Function.comp_apply,
          show Fin.rev (⟨w.val, by omega⟩ : Fin (1 + k)) = Fin.natAdd 1 (Fin.rev w) from
            Fin.ext (by simp [Fin.rev]; omega), Fin.append_right]
        rfl
    · rw [Fin.append_right, Function.comp_apply,
        show Fin.cast h (Fin.natAdd 1 (Fin.natAdd (k + k) v)) = Fin.natAdd (1 + k) ⟨k, by omega⟩ from
          Fin.ext (by simp; omega), Fin.append_right, Function.comp_apply, Function.comp_apply,
        show Fin.rev (⟨k, by omega⟩ : Fin (1 + k)) = Fin.castAdd k (0 : Fin 1) from
          Fin.ext (by simp [Fin.rev]; omega),
        Fin.append_left, show Fin.rev v = 0 from Subsingleton.elim _ _]

end Words

section Currents

theorem neg_append {a b : ℕ} (x : Fin a → R.PortCurrent) (y : Fin b → R.PortCurrent) :
    (fun i => -Fin.append x y i) = Fin.append (fun i => -x i) (fun i => -y i) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem negRev_append_zero {k : ℕ} (p : Fin k → R.PortCurrent) :
    (fun i => -Fin.append (0 : Fin 1 → R.PortCurrent) p i.rev) =
      Fin.append (fun _ : Fin 1 => (0 : R.PortCurrent)) (fun i => -p i) ∘ Fin.rev := by
  funext i
  have := congrFun (neg_append (R := R) (0 : Fin 1 → R.PortCurrent) p) i.rev
  simp only [Function.comp_apply] at this ⊢
  rw [this]
  simp

end Currents

section Host

variable {I Z : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Z] [DecidableEq Z] [Nonempty Z]
  {k : ℕ}

/-- **The closure of a wire with currents beside a one-site label wire is realisable** at current zero. -/
theorem closedPair_memC (side : Bool) (wU : Fin k → Bool) (pU : Fin k → R.PortCurrent)
    (J : Matrix (Fin 1 → Colour) I ℂ)
    (K : Matrix (Fin k → Colour) Z ℂ) (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ t, emb (conj t) = star (emb t))
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (real : ∀ x i, star (J x i) = J x i) (isoJ : Jᴴ * J = 1) (isoK : Kᴴ * K = 1)
    (wireJ : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) 0 0 J J)
    (wireK : (1 : Matrix Z Z ℂ) ∈ R.currentCodeMapBank wU wU pU pU K K)
    {W : Matrix (I × Z) (I × Z) ℂ}
    (actual : W ∈ R.currentCodeMapBank (Fin.append (fun _ : Fin 1 => side) wU)
      (Fin.append (fun _ : Fin 1 => side) wU) (Fin.append 0 pU) (Fin.append 0 pU)
      (orderedProductChart J K) (orderedProductChart J K)) :
    closedPair W ∈ R.currentCodeMapBank (neutralChannelWord side) (neutralChannelWord side) 0 0
      (orderedProductChart J J) (orderedProductChart J J) := by
  have adj := R.currentCodeMapBank_adjoint M edge left right conj keep actual
  have bar := R.currentCodeMapBank_dualTranspose adj
  rw [negRev_append_zero] at bar
  have par := R.currentCodeMapBank_parallel actual bar
  have cup := R.currentCodeMapBank_bendIdentity K wireK
  rw [bentCupInclusion_eq_orderedProductChart] at cup
  have dJ := R.currentCodeMapBank_dualWire wireJ
  rw [neg_rev_zero] at dJ
  have L := R.currentCodeMapBank_parallel wireJ (R.currentCodeMapBank_parallel cup dJ)
  rw [elim0_zero, append_zero_zero, append_zero_zero] at L
  have h : 1 + ((k + k) + 1) = (1 + k) + (1 + k) := by omega
  have z1 : Fin.append (Fin.append (0 : Fin 1 → R.PortCurrent) pU)
      (Fin.append (fun _ : Fin 1 => (0 : R.PortCurrent)) (fun i => -pU i) ∘ Fin.rev) ∘ Fin.cast h =
      Fin.append (0 : Fin 1 → R.PortCurrent) (Fin.append (Fin.append pU (fun i => -pU i.rev)) 0) := by
    rw [word_mid_gen]
    rfl
  have X := R.currentCodeMapBank_recastCuts par h h (word_mid _ wU h) (word_mid _ wU h)
    z1 z1 midEquiv midEquiv (midChart J K h) (midChart J K h)
  have iso := orderedProductChart_isometry J _ isoJ (orderedProductChart_isometry _ _
    (orderedProductChart_isometry K _ isoK (reverseDualProbeChart_isometry K isoK))
    (reverseDualProbeChart_isometry J isoJ))
  have XL := R.currentCodeMapBank_series (by convert iso) L X
  have Ladj := R.currentCodeMapBank_adjoint M edge left right conj keep L
  have Ψ := R.currentCodeMapBank_series (by convert iso) XL Ladj
  have h2 : 2 = 1 + (0 + 1) := by omega
  have z2 : (0 : Fin (1 + (0 + 1)) → R.PortCurrent) ∘ Fin.cast h2 = 0 := rfl
  have fin := R.currentCodeMapBank_recastCuts Ψ h2 h2 (word_pair side h2) (word_pair side h2)
    z2 z2 pairEquiv pairEquiv (pairChart J real h2) (pairChart J real h2)
  rw [← closedPair_sandwich]
  convert fin using 1
  rw [Matrix.mul_assoc]
  rfl

end Host

section Dual

variable {I Z : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Z] [DecidableEq Z] [Nonempty Z]
  {k : ℕ}

theorem negRev_append_cast (p : Fin k → R.PortCurrent) :
    (fun i => -(Fin.append p (0 : Fin 1 → R.PortCurrent)) i.rev) ∘ Fin.cast (Nat.add_comm 1 k) =
      Fin.append (0 : Fin 1 → R.PortCurrent) (fun i => -p i.rev) := by
  have e : (fun i => -(Fin.append p (0 : Fin 1 → R.PortCurrent)) i.rev) =
      Fin.append (fun i => -p i) (fun _ : Fin 1 => (0 : R.PortCurrent)) ∘ Fin.rev := by
    funext i
    have := congrFun (neg_append (R := R) p (0 : Fin 1 → R.PortCurrent)) i.rev
    simp only [Function.comp_apply] at this ⊢
    rw [this]
    simp
  rw [e, append_rev_cast']
  rfl

omit [DecidableEq I] [Nonempty I] [DecidableEq Z] [Nonempty Z] in
/-- **A map of `U ⊗ D` read as a map of `D ⊗ Uᵛ`**, for a wire `U` with currents. -/
theorem dualSwap_memC (side : Bool) (wU : Fin k → Bool) (pU : Fin k → R.PortCurrent)
    (J : Matrix (Fin 1 → Colour) I ℂ) (K : Matrix (Fin k → Colour) Z ℂ) (real : ∀ x i, star (J x i) = J x i)
    {Q : Matrix (Z × I) (Z × I) ℂ}
    (actual : Q ∈ R.currentCodeMapBank (Fin.append wU (fun _ : Fin 1 => side))
      (Fin.append wU (fun _ : Fin 1 => side)) (Fin.append pU 0) (Fin.append pU 0)
      (orderedProductChart K J) (orderedProductChart K J)) :
    Qᵀ.submatrix (Equiv.prodComm I Z) (Equiv.prodComm I Z) ∈ R.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => side) (wU ∘ Fin.rev)) (Fin.append (fun _ : Fin 1 => side) (wU ∘ Fin.rev))
      (Fin.append 0 (fun i => -pU i.rev)) (Fin.append 0 (fun i => -pU i.rev))
      (orderedProductChart J (reverseDualProbeChart K)) (orderedProductChart J (reverseDualProbeChart K)) := by
  have turned := R.currentCodeMapBank_dualTranspose actual
  have site : ((fun _ : Fin 1 => side) ∘ Fin.rev) = fun _ : Fin 1 => side := rfl
  have chart := reverseDualProbeChart_orderedProductChart K J
  rw [reverseDualProbeChart_oneSite J real] at chart
  have w := append_rev_cast' wU (fun _ : Fin 1 => side)
  rw [site] at w
  exact R.currentCodeMapBank_recastCuts turned (Nat.add_comm 1 k) (Nat.add_comm 1 k) w w
    (negRev_append_cast pU) (negRev_append_cast pU) (Equiv.prodComm I Z) (Equiv.prodComm I Z) chart chart

end Dual

section Anchored

variable {I Z : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Z] [DecidableEq Z] [Nonempty Z]

open SymPlGH.ChannelProjection (entries)

/-- **Lemma 15.27(ii) at a wire with currents**: the anchored expectation of a transported projection. -/
theorem anchored_of_transportedProjectionC {side : Bool} {k : ℕ} (wU : Fin k → Bool)
    (pU : Fin k → R.PortCurrent) (J : Matrix (Fin 1 → Colour) I ℂ)
    (K : Matrix (Fin k → Colour) Z ℂ) (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ t, emb (conj t) = star (emb t))
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (real : ∀ x i, star (J x i) = J x i) (isoJ : Jᴴ * J = 1) (isoK : Kᴴ * K = 1)
    (wireJ : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) 0 0 J J)
    (wireK : (1 : Matrix Z Z ℂ) ∈ R.currentCodeMapBank wU wU pU pU K K)
    {Q : Matrix (Z × I) (Z × I) ℂ}
    (actual : Q ∈ R.currentCodeMapBank (Fin.append wU (fun _ : Fin 1 => side))
      (Fin.append wU (fun _ : Fin 1 => side)) (Fin.append pU 0) (Fin.append pU 0)
      (orderedProductChart K J) (orderedProductChart K J))
    (herm : Qᴴ = Q) (idem : Q * Q = Q) (q : Matrix Z Z ℂ) (qherm : qᴴ = q) (qidem : q * q = q) (qne : q ≠ 0)
    (carry : ∀ c : Z → ℂ, Q *ᵥ (fun p => c p.1) = fun p => (q *ᵥ c) p.1)
    (tr : Q.trace = (Fintype.card I : ℂ) * q.trace)
    (finiteSite : (ResidueBoundaryGadget.rays R
      (operatorContour (fun _ : Fin 1 => side) (fun _ : Fin 1 => side))).Finite)
    (finite : (ResidueBoundaryGadget.rays R
      (operatorContour (neutralChannelWord side) (neutralChannelWord side))).Finite) :
    SupportedAnchoredExpectation (I := I) R (neutralChannelWord side) 0 (orderedProductChart J J)
      (normalizedGramChannel (blockKraus Q) q.rank) := by
  set m := q.rank with hmdef
  have trq : q.trace = m := trace_eq_rank_of_proj qidem
  have qq : qᴴ * q = q := by rw [qherm, qidem]
  have mpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have t : (qᴴ * q).trace = 0 := by rw [qq, trq, h]; simp
      rw [Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at t
      exact qne t
    · exact h
  have mC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr mpos.ne'
  -- the channel is realisable
  have Qt := dualSwap_memC side wU pU J K real actual
  have dK := R.currentCodeMapBank_dualWire wireK
  have cp := closedPair_memC side (wU ∘ Fin.rev) (fun i => -pU i.rev) J (reverseDualProbeChart K) M conj keep edge
    left right real isoJ
    (reverseDualProbeChart_isometry K isoK) wireJ dK Qt
  have sw := pairSwap_mem side J real cp
  have placed := R.currentCodeMapBank_invNatSmul sw mpos.ne'
  rw [← closedPair_dualSwap Q herm m mpos.ne'] at placed
  -- the partial trace `a = tr_U Q` is `m` times the identity
  have QQ : Qᴴ * Q = Q := by rw [herm, idem]
  have QQ' : Q * Qᴴ = Q := by rw [herm, idem]
  set a := traceFirstFactor Q with hadef
  have aMem : (m : ℂ)⁻¹ • a ∈ R.currentCodeMapBank (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) 0 0 J J :=
    R.currentCodeMapBank_invNatSmul (R.currentCodeMapBank_traceFirstCharged isoK actual) mpos.ne'
  have psd : ((m : ℂ)⁻¹ • a).PosSemidef := by
    have e : a = (Matrix.of fun (wk : (Z × I) × Z) (y : I) => Q wk.1 (wk.2, y))ᴴ *
        Matrix.of fun (wk : (Z × I) × Z) (y : I) => Q wk.1 (wk.2, y) := by
      rw [hadef]
      conv_lhs => rw [← QQ]
      ext y x
      simp only [traceFirstFactor, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
    rw [e]
    refine (Matrix.posSemidef_conjTranspose_mul_self _).smul ?_
    rw [inv_nonneg]
    exact_mod_cast Nat.zero_le m
  have fixOnes : ((m : ℂ)⁻¹ • a) *ᵥ (fun _ => 1) = fun _ => 1 := by
    funext y
    have row : ∑ x, a y x = m := by
      rw [← trq]
      simp only [hadef, traceFirstFactor, Matrix.of_apply, Matrix.trace, Matrix.diag]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      have h := congrFun (carry (Pi.single t 1)) (t, y)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
      rw [Finset.sum_comm] at h
      simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h
    simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, row,
      inv_mul_cancel₀ mC]
  obtain ⟨G, sc, scLive, read⟩ := aMem
  have powers := G.finite_serialPowerRays_of_supportedRead emb J isoJ ((m : ℂ)⁻¹ • a) (emb sc)
    ((map_ne_zero emb).mpr scLive) (by simpa only [Matrix.mul_assoc] using read) finiteSite
  have ones : (fun _ : I => (1 : ℂ)) ≠ 0 := by
    intro zero
    obtain ⟨x⟩ := (inferInstance : Nonempty I)
    exact one_ne_zero (congrFun zero x)
  have aIdem := psd_idempotent_of_finite_fixed_powerRays _ psd _ ones fixOnes powers
  have aTrace : ((m : ℂ)⁻¹ • a).trace = (Fintype.card I : ℂ) := by
    have t : a.trace = Q.trace := by
      simp only [hadef, traceFirstFactor, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [Matrix.trace_smul, t, tr, trq, smul_eq_mul, mul_comm, mul_assoc, mul_inv_cancel₀ mC, mul_one]
  have aOne := eq_one_of_proj_trace psd.1.eq aIdem.eq aTrace
  have aEq : a = (m : ℂ) • 1 := by
    have := congrArg (fun A : Matrix I I ℂ => (m : ℂ) • A) aOne
    simpa only [smul_smul, mul_inv_cancel₀ mC, one_smul] using this
  -- the anchors
  have cov1 : (∑ z, adjacentKraus (blockKraus Q) z * (adjacentKraus (blockKraus Q) z)ᴴ) = (m : ℂ) • 1 := by
    rw [sum_blockKraus_mul_adj, QQ', ← hadef, aEq]
  have cov2 : (∑ z, (adjacentKraus (blockKraus Q) z)ᴴ * adjacentKraus (blockKraus Q) z) = (m : ℂ) • 1 := by
    rw [sum_adj_mul_blockKraus, QQ, ← hadef, aEq]
  have forward := normalizedGramChannel_identity _ mpos cov1
  have backward := normalizedGramChannel_adjoint_identity _ mpos cov2
  have normq : (∑ z : Z × Z, q z.1 z.2 * star (q z.1 z.2)) = (m : ℂ) := by
    have t := congrArg Matrix.trace qq
    rw [trq] at t
    rw [← t, Fintype.sum_prod_type, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have lineK : ∀ z : Z × Z, adjacentKraus (blockKraus Q) z *ᵥ (fun _ : I => (1 : ℂ)) =
      q z.1 z.2 • (fun _ : I => (1 : ℂ)) := by
    rintro ⟨s, t⟩
    funext x
    have h := congrFun (carry (Pi.single t 1)) (s, x)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [Finset.sum_comm] at h
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    simpa [Matrix.mulVec, dotProduct, adjacentKraus, blockKraus] using h
  have entryOnes : entries (Matrix.vecMulVec (fun _ : I => (1 : ℂ)) (star fun _ : I => (1 : ℂ))) = fun _ => 1 := by
    funext p
    change (1 : ℂ) * star 1 = 1
    rw [star_one, mul_one]
  have uniform : normalizedGramChannel (blockKraus Q) m *ᵥ (fun _ => 1) = fun _ => 1 := by
    simpa only [entryOnes] using
      normalizedGramChannel_eigenline _ mpos _ (fun z : Z × Z => q z.1 z.2) lineK normq
  have lineK' : ∀ z : Z × Z, adjacentKraus (adjointAdjacentFactor (blockKraus Q)) z *ᵥ (fun _ : I => (1 : ℂ)) =
      q z.2 z.1 • (fun _ : I => (1 : ℂ)) := by
    rintro ⟨s, t⟩
    funext x
    have h := congrFun (carry (Pi.single s 1)) (t, x)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [Finset.sum_comm] at h
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    have hQ : ∀ a b, star (Q a b) = Q b a := by
      intro a b
      have := congrFun (congrFun herm b) a
      rwa [Matrix.conjTranspose_apply] at this
    simp only [adjacentKraus_adjointAdjacentFactor, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      adjacentKraus, blockKraus, Matrix.of_apply, mul_one, Pi.smul_apply, smul_eq_mul, adjointAdjacentFactor]
    have hQ' : ∀ a b, (starRingEnd ℂ) (Q a b) = Q b a := fun a b => hQ a b
    simpa only [hQ'] using h
  have normq' : (∑ z : Z × Z, q z.2 z.1 * star (q z.2 z.1)) = (m : ℂ) := by
    rw [← normq, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  have adjUniform : (normalizedGramChannel (blockKraus Q) m)ᴴ *ᵥ (fun _ => 1) = fun _ => 1 := by
    rw [normalizedGramChannel_adjoint]
    simpa only [entryOnes] using
      normalizedGramChannel_eigenline _ mpos _ (fun z : Z × Z => q z.2 z.1) lineK' normq'
  -- the channel is an idempotent
  set A := normalizedGramChannel (blockKraus Q) m
  have back := R.currentCodeMapBank_adjoint M edge left right conj keep placed
  have occupied := orderedProductChart_isometry J J isoJ isoJ
  have both := R.currentCodeMapBank_series (B := orderedProductChart J J) (by convert occupied) placed back
  obtain ⟨G', s', s'Live, read'⟩ := both
  have powersA := G'.finite_serialPowerRays_of_supportedRead emb (orderedProductChart J J) occupied (Aᴴ * A)
    (emb s') ((map_ne_zero emb).mpr s'Live) read' finite
  have nonzero : (1 : I × I → ℂ) ≠ 0 := by
    intro zero
    obtain ⟨x⟩ := (inferInstance : Nonempty I)
    exact one_ne_zero (congrFun zero (x, x))
  have idemA := (channel_returns_of_finite_fixed_powerRays A _ _ nonzero uniform adjUniform powersA).1
  have span : (1 : Matrix I I ℂ) ∈ Submodule.span ℂ (Set.range (adjacentKraus (blockKraus Q))) := by
    have e : (∑ t : Z, adjacentKraus (blockKraus Q) (t, t)) = a := by
      ext x y
      simp only [Matrix.sum_apply, adjacentKraus, blockKraus, Matrix.of_apply, hadef, traceFirstFactor]
    have mem : (∑ t : Z, adjacentKraus (blockKraus Q) (t, t)) ∈
        Submodule.span ℂ (Set.range (adjacentKraus (blockKraus Q))) :=
      Submodule.sum_mem _ fun t _ => Submodule.subset_span (Set.mem_range_self (t, t))
    rw [e, aEq] at mem
    simpa only [smul_smul, inv_mul_cancel₀ mC, one_smul] using Submodule.smul_mem _ ((m : ℂ)⁻¹) mem
  have same : A = Aᴴ * A :=
    normalizedGramChannel_eq_return_of_identity_in_krausSpan (blockKraus Q) mpos forward backward idemA span
  have hermA := Matrix.isHermitian_conjTranspose_mul_self A
  rw [← same] at hermA idemA
  exact ⟨placed, hermA, idemA, ⟨Z × Z, inferInstance, blockKraus Q, m, mpos, rfl⟩, forward, uniform⟩

end Anchored

end SymPlGH.Paper.Section15Steps
