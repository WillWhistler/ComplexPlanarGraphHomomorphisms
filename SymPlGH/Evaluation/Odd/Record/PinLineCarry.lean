module

public import SymPlGH.Evaluation.Odd.Fine.PairOpenedPins
public import SymPlGH.Evaluation.Odd.Record.PositionMapCentral
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameChain
public import SymPlGH.Evaluation.Odd.Fine.OpenedBimodule
public import SymPlGH.Evaluation.Odd.Record.NewCodeOuterCarrier

/-!
# The line of a new code carries the pins of the old reference (Lemmas 13.19 and 15.17)

Lemma 13.19 (passages through the line of a code; the passage of the frame through a carrier),
Lemma 13.27 (the passage through a carrier intertwines the slot action), Lemma 15.17 (the old slot pair at its
slots of the regular reference; an old passage can move points).

* At the frame of the old codes, the passage of a carrier summed over the tuples with a point pair `t` at the last two
  slots is the passage of the last two slots at `t`: the slots before them pass the unit
  (`Fine.sum_cableBlocks_cellTup`). So the adjoint compressed passage of the old frame carries the pin of `t`, beside
  `z`, to the sum over the point pairs `t'` of the pins of `t'` beside `x`, with the conjugate coefficients of the
  passage of the last two slots (`Fine.compPass_adj_pairPinCol`).
* The chain of the old reference into the regular frame turns the adjoint passage of the regular frame into the adjoint
  passage of the old frame (`FrameChain.frameChainOf_pass_adj`).
* For codes on their whole spaces, the passage of the regular frame through the line of a new code `t` is the passage
  through its line carrier, whose old passages are the mixed crossings. Hence the line carries the images of the old
  pins, twisted by a slot permutation, into themselves, with the coefficients of the passage of the last two old slots
  through the new code (`FrameChain.lineCompress_pins_carried`). This is the premise `hd` of
  `pinsRev_basis_of_family` at the pins `α_g K p_s`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open scoped Kronecker

namespace SymPlGH.Evaluation.Odd.Fine

/-- An entry of a product with `1 ⊗ B` on the right. -/
theorem mul_one_kronecker_entry {I Y U W : Type} [Fintype Y] [DecidableEq Y] [Fintype U] (A : Matrix I (Y × U) ℂ)
    (B : Matrix U W ℂ) (i : I) (z : Y) (w : W) :
    (A * ((1 : Matrix Y Y ℂ) ⊗ₖ B)) i (z, w) = ∑ v, A i (z, v) * B v w := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- An entry of a product with `B ⊗ 1` on the left. -/
theorem kronecker_one_mul_entry {U V Y J : Type} [Fintype V] [Fintype Y] [DecidableEq Y] (B : Matrix U V ℂ)
    (A : Matrix (V × Y) J ℂ) (u : U) (x : Y) (j : J) :
    ((B ⊗ₖ (1 : Matrix Y Y ℂ)) * A) (u, x) j = ∑ v, B u v * A (v, x) j := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

section Pins

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]
  (V : F.Carrier Y)

/-- **The cable blocks summed over the tuples with a point pair at the last two slots are the cable blocks of the last
two slots** (Lemma 13.19): the slots before the last two pass the unit, since the blocks of each column sum to `1`. -/
theorem sum_cableBlocks_cellTup (n : ℕ) :
    ∀ (sort : Fin (n + 2) → σ) (t : F.Tup (lastTwo sort)) (c : F.Tup sort),
      ∑ a : F.Tup sort, (if cellTup F sort a = t then (1 : ℂ) else 0) • cableBlocks (fun i => V.pass (sort i)) a c =
        cableBlocks (fun i => V.pass (lastTwo sort i)) t (cellTup F sort c) := by
  induction n with
  | zero =>
    intro sort t c
    simp only [ite_smul, one_smul, zero_smul]
    exact (Finset.sum_ite_eq' (Finset.univ : Finset (F.Tup (lastTwo sort))) t
      (fun a => cableBlocks (fun i => V.pass (sort i)) a c)).trans (by simp only [Finset.mem_univ, ite_true]; rfl)
  | succ n ih =>
    intro sort t c
    rw [← (Fin.consEquiv (fun i => F.X (sort i))).sum_comp, Fintype.sum_prod_type]
    have key : ∀ (a₀ : F.X (sort 0)) (a' : ∀ i : Fin (n + 2), F.X (sort i.succ)),
        (if cellTup F sort (Fin.consEquiv (fun i => F.X (sort i)) (a₀, a')) = t then (1 : ℂ) else 0) •
            cableBlocks (fun i => V.pass (sort i)) (Fin.consEquiv (fun i => F.X (sort i)) (a₀, a')) c =
          passageBlock (V.pass (sort 0)) a₀ (c 0) *
            ((if cellTup F (slotTail sort) a' = (show F.Tup (lastTwo (slotTail sort)) from t) then (1 : ℂ) else 0) •
              cableBlocks (fun i => V.pass (slotTail sort i)) a' (Fin.tail c)) := by
      intro a₀ a'
      rw [cableBlocks_succ, Matrix.mul_smul]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
      rfl
    simp only [key, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [ih (slotTail sort) t (Fin.tail c), (V.magic (sort 0)).columnSum (c 0), Matrix.one_mul]
    rfl

/-- **The passage of the frame summed over the tuples with a point pair at the last two slots** is the passage of the
last two slots at that pair Lemma 13.19. -/
theorem sum_framePassage_cellTup {n : ℕ} (sort : Fin (n + 2) → σ) (t : F.Tup (lastTwo sort)) (z : Y)
    (c : F.Tup sort) (y : Y) :
    ∑ a : F.Tup sort, (if cellTup F sort a = t then (1 : ℂ) else 0) * F.framePassage V sort (z, a) (c, y) =
      F.framePassage V (lastTwo sort) (z, t) (cellTup F sort c, y) := by
  have h := congrFun (congrFun (sum_cableBlocks_cellTup V n sort t c) z) y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  exact h

variable {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)

/-- The adjoint compressed passage after the compression of the tuples is the compression after the adjoint passage:
`cᴴ (1 ⊗ ιᴴ) = (ιᴴ ⊗ 1) Pᴴ`, since the regular projection `ι ιᴴ` passes the frame. -/
theorem compPass_adj_mul_one_kron :
    (F.compPass V sort R.ι)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ R.ιᴴ) =
      (R.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (F.framePassage V sort)ᴴ := by
  have hc := congrArg Matrix.conjTranspose (R.comm V)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose] at hc
  have hiso : R.ιᴴ * (R.ι * R.ιᴴ) = R.ιᴴ := by rw [← Matrix.mul_assoc, R.iso, Matrix.one_mul]
  rw [CodeFamily.compPass]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← hc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hiso,
    Matrix.one_mul]

/-- **The adjoint compressed passage of the old frame carries the pins** (Lemma 15.17): beside `z`, the pin of
a point pair `t` of the last two slots goes to the sum over the point pairs `t'` of the pins of `t'` beside `x`, with
the conjugate coefficients of the passage of the last two slots, `∑_v cᴴ((u, x), (z, v)) p_t(v) =
∑_(t') P̄_(last two)((z, t), (t', x)) p_(t')(u)`. -/
theorem compPass_adj_pairPinCol (t : F.Tup (lastTwo sort)) (z x : Y) (u : Fin k) :
    ∑ v, (F.compPass V sort R.ι)ᴴ (u, x) (z, v) * pairPinCol R t v () =
      ∑ t', star (F.framePassage V (lastTwo sort) (z, t) (t', x)) * pairPinCol R t' u () := by
  set f : F.Tup (lastTwo sort) → Matrix (F.Tup sort) Unit ℂ := fun t => Matrix.of fun τ (_ : Unit) =>
    (if cellTup F sort τ = t then (1 : ℂ) else 0) * F.frameUnit sort τ with hf
  have hpin : ∀ t, pairPinCol R t = R.ιᴴ * f t := fun _ => rfl
  have hA := compPass_adj_mul_one_kron V R
  have lhs : ∑ v, (F.compPass V sort R.ι)ᴴ (u, x) (z, v) * pairPinCol R t v () =
      ∑ τ, ((R.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (F.framePassage V sort)ᴴ) (u, x) (z, τ) * f t τ () := by
    rw [← hA]
    simp only [mul_one_kronecker_entry]
    simp only [hpin, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have step : ∀ τ, ((R.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (F.framePassage V sort)ᴴ) (u, x) (z, τ) =
      ∑ c, star (R.ι c u) * star (F.framePassage V sort (z, τ) (c, x)) := by
    intro τ
    rw [kronecker_one_mul_entry]
    simp only [Matrix.conjTranspose_apply]
  rw [lhs]
  simp only [step, Finset.sum_mul]
  rw [Finset.sum_comm]
  have inner : ∀ c, ∑ τ, star (R.ι c u) * star (F.framePassage V sort (z, τ) (c, x)) * f t τ () =
      star (R.ι c u) * star (F.framePassage V (lastTwo sort) (z, t) (cellTup F sort c, x)) := by
    intro c
    rw [← sum_framePassage_cellTup V sort t z c x, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [hf, Matrix.of_apply, CodeFamily.frameUnit, mul_one, star_mul', mul_assoc]
    split_ifs <;> simp [mul_comm]
  simp only [inner]
  have rhs : ∀ t', star (F.framePassage V (lastTwo sort) (z, t) (t', x)) * pairPinCol R t' u () =
      ∑ c, star (R.ι c u) * ((if cellTup F sort c = t' then (1 : ℂ) else 0) *
        star (F.framePassage V (lastTwo sort) (z, t) (t', x))) := by
    intro t'
    simp only [hpin, hf, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, CodeFamily.frameUnit,
      mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  simp only [rhs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Pins

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

/-- **A line passing the images of a family of vectors** (Lemma 13.19): if `ℓᴴ (1 ⊗ B) = (B ⊗ 1) cᴴ`
and `cᴴ` carries the
vectors `p_s` beside `z` into the vectors `p_(s')` beside `x` with coefficients `d`, then `ℓᴴ` carries the images
`B p_s` in the same way. -/
theorem lineAdj_carries_of_chain {Λ G Q T : Type} [Fintype Λ] [DecidableEq Λ] [Fintype G] [DecidableEq G]
    [Fintype Q] [DecidableEq Q] [Fintype T] (line : Matrix (Λ × G) (G × Λ) ℂ) (B : Matrix G Q ℂ)
    (c : Matrix (Λ × Q) (Q × Λ) ℂ)
    (hB : lineᴴ * ((1 : Matrix Λ Λ ℂ) ⊗ₖ B) = (B ⊗ₖ (1 : Matrix Λ Λ ℂ)) * cᴴ)
    (p : T → Matrix Q Unit ℂ) (d : T → Λ → Λ → T → ℂ)
    (hp : ∀ s z x u, ∑ v, cᴴ (u, x) (z, v) * p s v () = ∑ s', d s z x s' * p s' u ())
    (s : T) (z x : Λ) (u : G) :
    ∑ w, lineᴴ (u, x) (z, w) * (B * p s) w () = ∑ s', d s z x s' * (B * p s') u () := by
  have e1 : ∑ w, lineᴴ (u, x) (z, w) * (B * p s) w () =
      ∑ v, (lineᴴ * ((1 : Matrix Λ Λ ℂ) ⊗ₖ B)) (u, x) (z, v) * p s v () := by
    simp only [Fine.mul_one_kronecker_entry]
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have e2 : ∀ v, ((B ⊗ₖ (1 : Matrix Λ Λ ℂ)) * cᴴ) (u, x) (z, v) = ∑ v', B u v' * cᴴ (v', x) (z, v) :=
    fun v => Fine.kronecker_one_mul_entry B cᴴ u x (z, v)
  rw [e1, hB]
  simp only [e2, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, hp]
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun v' _ => ?_
  ring

/-- **A unitary passage natural for `A` passes `A` in the adjoint**: `ℓ (A ⊗ 1) = (1 ⊗ A) ℓ` and `ℓ ℓᴴ = 1` give
`ℓᴴ (1 ⊗ A) = (A ⊗ 1) ℓᴴ`. -/
theorem lineAdj_comm_of_natural {Λ G : Type} [Fintype Λ] [DecidableEq Λ] [Fintype G] [DecidableEq G]
    (line : Matrix (Λ × G) (G × Λ) ℂ) (A : Matrix G G ℂ) (hu : lineᴴ * line = 1) (hu' : line * lineᴴ = 1)
    (hA : line * (A ⊗ₖ (1 : Matrix Λ Λ ℂ)) = ((1 : Matrix Λ Λ ℂ) ⊗ₖ A) * line) :
    lineᴴ * ((1 : Matrix Λ Λ ℂ) ⊗ₖ A) = (A ⊗ₖ (1 : Matrix Λ Λ ℂ)) * lineᴴ := by
  calc lineᴴ * ((1 : Matrix Λ Λ ℂ) ⊗ₖ A) = lineᴴ * ((1 : Matrix Λ Λ ℂ) ⊗ₖ A) * (line * lineᴴ) := by
        rw [hu', Matrix.mul_one]
    _ = lineᴴ * (((1 : Matrix Λ Λ ℂ) ⊗ₖ A) * line) * lineᴴ := by simp only [Matrix.mul_assoc]
    _ = lineᴴ * line * (A ⊗ₖ (1 : Matrix Λ Λ ℂ)) * lineᴴ := by rw [← hA]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hu, Matrix.one_mul]

/-- The adjoint passage law composes: `ℓᴴ (1 ⊗ A) = (A ⊗ 1) ℓᴴ` and `ℓᴴ (1 ⊗ K) = (K ⊗ 1) cᴴ` give
`ℓᴴ (1 ⊗ A K) = (A K ⊗ 1) cᴴ`. -/
theorem lineAdj_chain_comp {Λ G Q : Type} [Fintype Λ] [DecidableEq Λ] [Fintype G] [DecidableEq G] [Fintype Q]
    [DecidableEq Q] (line : Matrix (Λ × G) (G × Λ) ℂ) (A : Matrix G G ℂ) (K : Matrix G Q ℂ)
    (c : Matrix (Λ × Q) (Q × Λ) ℂ)
    (hA : lineᴴ * ((1 : Matrix Λ Λ ℂ) ⊗ₖ A) = (A ⊗ₖ (1 : Matrix Λ Λ ℂ)) * lineᴴ)
    (hK : lineᴴ * ((1 : Matrix Λ Λ ℂ) ⊗ₖ K) = (K ⊗ₖ (1 : Matrix Λ Λ ℂ)) * cᴴ) :
    lineᴴ * ((1 : Matrix Λ Λ ℂ) ⊗ₖ (A * K)) = ((A * K) ⊗ₖ (1 : Matrix Λ Λ ℂ)) * cᴴ := by
  rw [show (1 : Matrix Λ Λ ℂ) ⊗ₖ (A * K) = ((1 : Matrix Λ Λ ℂ) ⊗ₖ A) * ((1 : Matrix Λ Λ ℂ) ⊗ₖ K) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    show (A * K) ⊗ₖ (1 : Matrix Λ Λ ℂ) = (A ⊗ₖ (1 : Matrix Λ Λ ℂ)) * (K ⊗ₖ (1 : Matrix Λ Λ ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hK, Matrix.mul_assoc]

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Codes

namespace FrameChain

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords)
  (O : OuterOpening F) {k' : ℕ} (R'' : C.FrameResolution k')

/-- **The adjoint passage tie of the chain** (Lemma 15.17): `cᴴ_W (1 ⊗ K) = (K ⊗ 1) cᴴ_V` for the compressed passages
of the regular frame through `W` and of the old frame through `V`, when `W` is passed by the old codes as `V`. -/
theorem frameChainOf_pass_adj {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y)
    (W : (F.toFrob.sum G M).Carrier Y) (hW : ∀ c, W.pass (Sum.inl c) = V.pass c) :
    (R''.carrierPass W)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (frameChainOf F G M C O R'').K) =
      ((frameChainOf F G M C O R'').K ⊗ₖ (1 : Matrix Y Y ℂ)) * (F.compPass V O.sort O.res.ι)ᴴ := by
  have h : R''.carrierPass W * ((frameChainOf F G M C O R'').K ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (frameChainOf F G M C O R'').K) * F.compPass V O.sort O.res.ι :=
    frameChainOf_pass F G M C O R'' V W hW
  have hu := (R''.carrierPass_unitary W).1
  have hv := (O.res.compPass_unitary' V).2
  calc (R''.carrierPass W)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (frameChainOf F G M C O R'').K)
      = (R''.carrierPass W)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (frameChainOf F G M C O R'').K) *
          (F.compPass V O.sort O.res.ι * (F.compPass V O.sort O.res.ι)ᴴ) := by rw [hv, Matrix.mul_one]
    _ = (R''.carrierPass W)ᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ (frameChainOf F G M C O R'').K) *
          F.compPass V O.sort O.res.ι) * (F.compPass V O.sort O.res.ι)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (R''.carrierPass W)ᴴ * R''.carrierPass W * ((frameChainOf F G M C O R'').K ⊗ₖ (1 : Matrix Y Y ℂ)) *
          (F.compPass V O.sort O.res.ι)ᴴ := by rw [← h]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hu, Matrix.one_mul]

/-- **The line of a new code carries the twisted images of the old pins** (Lemmas 13.19, 13.27 and 15.17):
for codes on their whole spaces, a new code `t` passed by the old codes as the carrier `V` (the mixed crossings) and a
slot permutation `g`, the adjoint passage `c_Dᴴ` of the regular frame through the line of `t` carries
`b_s = α_g K p_s` beside `z` to `∑_(s', x) P̄((z, s), (s', x)) b_(s')` beside `x`, with `P` the passage of the last two
old slots through `V`. -/
theorem lineCompress_pins_carried (hP : ∀ s, ((F.toFrob.sum G M).code s).P = 1) (t : τ) (V : F.Carrier (G.code t).H)
    (hV : ∀ c, V.pass c = M.mix c t) (g : C.SlotPerm) (s : F.Tup (Fine.lastTwo O.sort)) (z x : (G.code t).H)
    (u : Fin k') :
    ∑ w, (R''.lineCompress (Sum.inr t))ᴴ (u, x) (z, w) *
        (R''.α g * ((frameChainOf F G M C O R'').K * Fine.pairPinCol O.res s)) w () =
      ∑ s', star (F.framePassage V (Fine.lastTwo O.sort) (z, s) (s', x)) *
        (R''.α g * ((frameChainOf F G M C O R'').K * Fine.pairPinCol O.res s')) u () := by
  have hl : R''.lineCompress (Sum.inr t) = R''.carrierPass ((F.toFrob.sum G M).lineCarrier (Sum.inr t)) :=
    Record.lineCompress_eq_carrierPass_of_full R'' hP (Sum.inr t)
  have hW : ∀ c, ((F.toFrob.sum G M).lineCarrier (Sum.inr t)).pass (Sum.inl c) = V.pass c := fun c => (hV c).symm
  have hK := frameChainOf_pass_adj F G M C O R'' V _ hW
  have hu := R''.carrierPass_unitary ((F.toFrob.sum G M).lineCarrier (Sum.inr t))
  have hα := Record.lineAdj_comm_of_natural (R''.carrierPass ((F.toFrob.sum G M).lineCarrier (Sum.inr t))) (R''.α g)
    hu.1 hu.2 (R''.carrierPass_natural_α _ g)
  have hAK := Record.lineAdj_chain_comp _ (R''.α g) (frameChainOf F G M C O R'').K _ hα hK
  rw [hl]
  simp only [← Matrix.mul_assoc]
  exact Record.lineAdj_carries_of_chain _ (R''.α g * (frameChainOf F G M C O R'').K) _ hAK
    (Fine.pairPinCol O.res) (fun s z x s' => star (F.framePassage V (Fine.lastTwo O.sort) (z, s) (s', x)))
    (fun s z x u => Fine.compPass_adj_pairPinCol V O.res s z x u) s z x u

end FrameChain

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- **The line of a new code carries the twisted images of the old pins** (Lemmas 13.19, 13.27 and 15.17), for the new
codes of the verification component on their whole spaces: the coefficients are the conjugate entries of the passage of
the last two old slots through the new code `t`, a carrier of the old codes by the mixed crossings. -/
theorem FrobNewCodes.lineCompress_pins_carried (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ}
    (R' : Cd.FrameResolution k') (O : OuterOpening S.outer) (hP : ∀ s, (N.family.code s).P = 1) (t : N.τ)
    (g : Cd.SlotPerm) (s : S.outer.Tup (Fine.lastTwo O.sort)) (z x : (N.G.code t).H) (u : Fin k') :
    ∑ w, (R'.lineCompress (Sum.inr t))ᴴ (u, x) (z, w) *
        (R'.α g * ((FrameChain.frameChainOf S.outer N.G N.mixed Cd O R').K * Fine.pairPinCol O.res s)) w () =
      ∑ s', star (S.outer.framePassage (N.newCodeCarrier t) (Fine.lastTwo O.sort) (z, s) (s', x)) *
        (R'.α g * ((FrameChain.frameChainOf S.outer N.G N.mixed Cd O R').K * Fine.pairPinCol O.res s')) u () :=
  FrameChain.lineCompress_pins_carried S.outer N.G N.mixed Cd O R' hP t (N.newCodeCarrier t) (fun _ => rfl) g s z x u

end SymPlGH.Evaluation.Odd.Record
