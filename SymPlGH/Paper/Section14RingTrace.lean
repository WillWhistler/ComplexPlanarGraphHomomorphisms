module

public import SymPlGH.Paper.Section14RingClosure
public import SymPlGH.Evaluation.Odd.Record.Core.CoreProbeSlice
public import SymPlGH.Evaluation.Odd.Record.RightLinVectors
public import SymPlGH.Evaluation.Odd.Record.LoopProbe

/-!
# The ring of four discs read at a station (Lemma 14.55, 'Its value')

* `trace_gram_station`: for right linear maps `X`, `Y` of a port, with the station a self-adjoint idempotent `P_u` on
  the port and `P_v` on the front, `tr(X^*X Y^*Y P_u) = tr((XP_u)^*(XP_u) (YP_u)^*(YP_u))`;
* `trace_discP_mul`: the trace of the product of two operators `𝔓_{Δ,ω}` is the image in `ℂ` of
  `tr(val^* val val'^* val' · 1_ω)`;
* `ringClosed`, `ringClosedMask`, `ringClosedL`: the ring closed by the cup and the pairing of the port drawn round its
  left (Lemma 14.49);
* `unitL_ringClosed`, `ringClosed_station`: its value is the closure of `val^* val val'^* val'`, the left
  multiplication by a central element whose coordinate at the summand `ω` is
  `δ_ω^{-2} tr(val^* val val'^* val' · 1_ω)` (14.closure).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Paper.LoopsBridge
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker ComplexOrder

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The trace of two source Gram operators at a station.** -/
theorem trace_gram_station {U V : Type} [Fintype U] [Fintype V]
    (X Y : Matrix V U L.K) (Pu : Matrix U U L.K) (Pv : Matrix V V L.K) (hPu : R.adj Pu = Pu) (hPuu : Pu * Pu = Pu)
    (hPv : R.adj Pv = Pv) (hX : X * Pu = Pv * X) (hY : Y * Pu = Pv * Y) :
    ((R.adj X * X) * (R.adj Y * Y) * Pu).trace =
      ((R.adj (X * Pu) * (X * Pu)) * (R.adj (Y * Pu) * (Y * Pu))).trace := by
  have h1 : ∀ Z : Matrix V U L.K, Z * Pu = Pv * Z → Pu * R.adj Z = R.adj Z * Pv := by
    intro Z hZ
    have := congrArg R.adj hZ
    rw [R.adj_mul, R.adj_mul, hPu, hPv] at this
    exact this
  have hc : ∀ Z : Matrix V U L.K, Z * Pu = Pv * Z → R.adj (Z * Pu) * (Z * Pu) = R.adj Z * Z * Pu := by
    intro Z hZ
    rw [R.adj_mul, hPu]
    calc Pu * R.adj Z * (Z * Pu) = R.adj Z * Pv * (Z * Pu) := by rw [h1 Z hZ]
      _ = R.adj Z * (Pv * Z) * Pu := by simp only [Matrix.mul_assoc]
      _ = R.adj Z * (Z * Pu) * Pu := by rw [hZ]
      _ = R.adj Z * Z * Pu := by simp only [Matrix.mul_assoc, hPuu]
  have hcomm : ∀ Z : Matrix V U L.K, Z * Pu = Pv * Z → R.adj Z * Z * Pu = Pu * (R.adj Z * Z) := by
    intro Z hZ
    rw [Matrix.mul_assoc, hZ, ← Matrix.mul_assoc, ← h1 Z hZ, Matrix.mul_assoc]
  rw [hc X hX, hc Y hY]
  have hb := hcomm Y hY
  calc ((R.adj X * X) * (R.adj Y * Y) * Pu).trace = ((R.adj X * X) * (R.adj Y * Y * Pu)).trace := by
        rw [Matrix.mul_assoc]
    _ = ((R.adj X * X) * (Pu * (R.adj Y * Y))).trace := by rw [hb]
    _ = ((R.adj X * X) * (Pu * Pu * (R.adj Y * Y))).trace := by rw [hPuu]
    _ = ((R.adj X * X * Pu) * (R.adj Y * Y * Pu)).trace := by rw [hb]; simp only [Matrix.mul_assoc]

variable {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

include laws in
/-- **The space of the port at a summand is cut out by a self-adjoint idempotent.** -/
theorem adj_portStation (M : MoritaLines R laws) (ρ : H) (u : List (Fin n)) (c : Fin M.blocks) :
    R.adj (portStation T laws M ρ u c) = portStation T laws M ρ u c := by
  unfold portStation
  refine adj_passRightAct_of_unitary laws (T.wordPassageAt_cinv_eq_adj laws u _) ?_
  rw [← rightMul_eq_rightMulR _ laws, adj_rightMul_star laws, MultLines.star_blockUnit (M := M)]

theorem portStation_mul_self (M : MoritaLines R laws) (ρ : H) (u : List (Fin n)) (c : Fin M.blocks) :
    portStation T laws M ρ u c * portStation T laws M ρ u c = portStation T laws M ρ u c := by
  unfold portStation
  rw [RightLinVec.passRightAct_mul laws, M.blockUnit_mul, if_pos rfl]

/-- **The trace of the product of two operators `𝔓_{Δ,ω}`** (Lemma 14.55, 'Its value'): the image in `ℂ` of
`tr(val_Δ(z)^* val_Δ(z) val_Δ(z')^* val_Δ(z') · 1_ω)`, the trace on the part of the port at `ω`. -/
theorem trace_discP_mul (hA : TwistLaws R A act) (M : MoritaLines R laws) (ρ : H) (c : Fin M.blocks)
    {u v : List (Fin n)} (D : Expr S u v) (μ ν : Expr.Labels R.Perms readers D) :
    (discP T laws mat A readers hreaders M ρ c D μ * discP T laws mat A readers hreaders M ρ c D ν).trace =
      L.complexEmbedding
        (((R.adj (T.unitL laws mat A readers hreaders ρ D μ) * T.unitL laws mat A readers hreaders ρ D μ) *
          (R.adj (T.unitL laws mat A readers hreaders ρ D ν) * T.unitL laws mat A readers hreaders ρ D ν) *
            portStation T laws M ρ u c).trace) := by
  have hX : ∀ μ' : Expr.Labels R.Perms readers D,
      T.unitL laws mat A readers hreaders ρ D μ' * portStation T laws M ρ u c =
        portStation T laws M ρ v c * T.unitL laws mat A readers hreaders ρ D μ' :=
    fun μ' => T.unitL_rightLin hA ρ D μ' (M.blockUnit c)
  rw [trace_gram_station (R := R) _ _ _ (portStation T laws M ρ v c) (adj_portStation laws M ρ u c)
    (portStation_mul_self laws M ρ u c) (adj_portStation laws M ρ v c) (hX μ) (hX ν)]
  unfold discP discValAt discVal
  rw [← R.map_adj_embedding laws, ← R.map_adj_embedding laws, ← Matrix.map_mul, ← Matrix.map_mul,
    ← Matrix.map_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]

section Closed

variable {laws} (K : LoopCaps R laws T S mat A) (Mr : LiftMirrors R T.dim S mat)

/-- **The ring of four discs closed round its left** by the cup and the pairing of the port (Lemma 14.55, 'The ring';
Lemma 14.49): a closed expression. -/
abbrev ringClosed {u v : List (Fin n)} (D : Expr S u v) (h : Mr.Good D) : Expr S [] [] :=
  closeString K u (ringE T Mr D h)

/-- The mask of the closed ring: the nodes of the two mirror images. -/
abbrev ringClosedMask {u v : List (Fin n)} (D : Expr S u v) (h : Mr.Good D) : ℕ → Bool :=
  closeStringMask K u (ringE T Mr D h) (ringEMask T Mr D h)

/-- The labels of the closed ring at two tuples of labels of the disc. -/
abbrev ringClosedL {u v : List (Fin n)} (D : Expr S u v) (h : Mr.Good D) (μ ν : Expr.Labels R.Perms readers D) :
    Expr.Labels R.Perms readers (ringClosed K Mr D h) :=
  closeStringL K u (ringEL T Mr D h μ ν)

/-- **The value of the closed ring**: the closure round the left of `val^* val val'^* val'`. -/
theorem unitL_ringClosed (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {u v : List (Fin n)}
    (D : Expr S u v) (h : Mr.Good D) (μ ν : Expr.Labels R.Perms readers D) :
    T.unitL laws mat A readers hreaders ρ (ringClosed K Mr D h)
        (Expr.twInvAt T.σ act ρ (ringClosed K Mr D h) (ringClosedMask K Mr D h) (ringClosedL K Mr D h μ ν)) =
      Matrix.of fun p q => wordLoopP (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ))
        ((R.adj (T.unitL laws mat A readers hreaders ρ D μ) * T.unitL laws mat A readers hreaders ρ D μ) *
          (R.adj (T.unitL laws mat A readers hreaders ρ D ν) * T.unitL laws mat A readers hreaders ρ D ν)) p.1 q.1 := by
  rw [twInvAt_closeString, unitL_closeString K hA hT ρ u _ _ (top_ringEL Mr ρ D h μ ν), unitL_ringE Mr hA hT]

include K in
/-- **The closed ring at a summand** (14.closure): the closure of `Ψ = val^* val val'^* val'` is the left
multiplication by a central element whose coordinate at the summand `ω` is `δ_ω^{-2} tr(Ψ · 1_ω)`. -/
theorem ringClosed_station (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (M : MoritaLines R laws) (ρ : H)
    {u v : List (Fin n)} (D : Expr S u v) (h : Mr.Good D) (μ ν : Expr.Labels R.Perms readers D) (c : Fin M.blocks) :
    M.coord (wordLoopP (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ))
        ((R.adj (T.unitL laws mat A readers hreaders ρ D μ) * T.unitL laws mat A readers hreaders ρ D μ) *
          (R.adj (T.unitL laws mat A readers hreaders ρ D ν) * T.unitL laws mat A readers hreaders ρ D ν)) *ᵥ R.unit)
        c (M.i0 c) (M.i0 c) =
      ((M.size c : L.K) ^ 2)⁻¹ *
        ((R.adj (T.unitL laws mat A readers hreaders ρ D μ) * T.unitL laws mat A readers hreaders ρ D μ) *
          (R.adj (T.unitL laws mat A readers hreaders ρ D ν) * T.unitL laws mat A readers hreaders ρ D ν) *
            portStation T laws M ρ u c).trace := by
  set ℓ := Expr.twInvAt T.σ act ρ (ringE T Mr D h) (ringEMask T Mr D h) (ringEL T Mr D h μ ν)
  have hv := unitL_ringE (hreaders := hreaders) Mr hA hT ρ D h μ ν
  have hR := T.unitL_rightLin (laws := laws) (mat := mat) (hreaders := hreaders) hA ρ (ringE T Mr D h) ℓ
  have htw := T.unitL_twistedBy (laws := laws) (mat := mat) (hreaders := hreaders) hA ρ (ringE T Mr D h) ℓ
  rw [top_ringEL Mr ρ D h μ ν, nodeTwist_self, hA.one, laws.slotAction_one, Matrix.one_mul] at htw
  change T.unitL laws mat A readers hreaders ρ (ringE T Mr D h) ℓ = _ at hv
  rw [hv] at hR htw
  have hL : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *
      ((R.adj (T.unitL laws mat A readers hreaders ρ D μ) * T.unitL laws mat A readers hreaders ρ D μ) *
        (R.adj (T.unitL laws mat A readers hreaders ρ D ν) * T.unitL laws mat A readers hreaders ρ D ν)) =
      ((R.adj (T.unitL laws mat A readers hreaders ρ D μ) * T.unitL laws mat A readers hreaders ρ D μ) *
        (R.adj (T.unitL laws mat A readers hreaders ρ D ν) * T.unitL laws mat A readers hreaders ρ D ν)) *
      (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) := by
    intro x
    have := htw x
    rw [Matrix.one_mulVec] at this
    exact this.symm
  exact (wordLoop_closure K M hA u (leftLift T.σ u ρ) hL hR).2.2 c

/-- The closed ring has the top list `1` after the edges of its mirror images are reversed. -/
theorem top_ringClosed (ρ : H) {u v : List (Fin n)} (D : Expr S u v) (h : Mr.Good D)
    (μ ν : Expr.Labels R.Perms readers D) :
    Expr.top (ringClosed K Mr D h)
      (Expr.twInvAt T.σ act ρ (ringClosed K Mr D h) (ringClosedMask K Mr D h) (ringClosedL K Mr D h μ ν)) = 1 := by
  rw [twInvAt_closeString]
  exact top_closeStringL K u _ (top_ringEL Mr ρ D h μ ν)

/-- **The reading of the closed ring at a summand** `ω` and the lift `ρ`: `δ_ω^{-2} tr(val^* val val'^* val' · 1_ω)`. -/
theorem twReadAt_ringClosed (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (M : MoritaLines R laws)
    (ρ : H) {u v : List (Fin n)} (D : Expr S u v) (h : Mr.Good D) (μ ν : Expr.Labels R.Perms readers D)
    (c : Fin M.blocks) :
    twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c ρ (ringClosed K Mr D h)
        (Expr.twInvAt T.σ act ρ (ringClosed K Mr D h) (ringClosedMask K Mr D h) (ringClosedL K Mr D h μ ν)) =
      ((M.size c : L.K) ^ 2)⁻¹ *
        ((R.adj (T.unitL laws mat A readers hreaders ρ D μ) * T.unitL laws mat A readers hreaders ρ D μ) *
          (R.adj (T.unitL laws mat A readers hreaders ρ D ν) * T.unitL laws mat A readers hreaders ρ D ν) *
            portStation T laws M ρ u c).trace := by
  rw [← ringClosed_station K Mr hA hT M ρ D h μ ν c]
  unfold twReadAt twValue
  rw [T.twX_liftedReader, unitL_ringClosed K Mr hA hT ρ D h μ ν]
  congr 1
  funext s
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, twUnitVec, Fintype.sum_prod_type, Fintype.sum_unique]

/-- **The record of the ring enclosed in the loops of a word** (Lemma 14.55, 'The base point'): the ring at the
inner lift `leftLift W 1`, enclosed in the nested loops of a word of selected line letters with the reader slots `pos`,
has the record `∑_c w(c, c₀) δ_c^{-2} tr(val^* val val'^* val' · 1_c)`, the weight nonzero only at the block that the
matching of the word assigns to the reading block `c₀`. -/
theorem twRecord_ringTest (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (M : MoritaLines R laws)
    (W : List (Fin n))
    (pos : (i : Fin (T.word W (leftLift T.σ W 1)).length) →
      Fin (R.readerCount ((T.word W (leftLift T.σ W 1)).get i)))
    (hline : ∀ x ∈ T.word W (leftLift T.σ W 1), M.isLine x) {u v : List (Fin n)} (D : Expr S u v) (h : Mr.Good D)
    (μ ν : Expr.Labels R.Perms readers D) :
    twRecord R laws T mat A readers (T.liftedReader readers hreaders) (K.loopS W (ringClosed K Mr D h))
        (Expr.twInvAt T.σ act 1 (K.loopS W (ringClosed K Mr D h))
          (loopM W (ringClosed K Mr D h) (ringClosedMask K Mr D h))
          (K.loopLS hreaders W (leftLift T.σ W 1) pos (ringClosedL K Mr D h μ ν))) =
      ∑ c, (if M.leftOf (selectedAt (T.word W (leftLift T.σ W 1)) pos) M.readingBlock = some c then
          T.selWeight M W (leftLift T.σ W 1) pos c M.readingBlock else 0) *
        (((M.size c : L.K) ^ 2)⁻¹ *
          ((R.adj (T.unitL laws mat A readers hreaders (leftLift T.σ W 1) D μ) *
              T.unitL laws mat A readers hreaders (leftLift T.σ W 1) D μ) *
            (R.adj (T.unitL laws mat A readers hreaders (leftLift T.σ W 1) D ν) *
              T.unitL laws mat A readers hreaders (leftLift T.σ W 1) D ν) *
              portStation T laws M (leftLift T.σ W 1) u c).trace) := by
  have htopR := top_ringClosed K Mr (act := act) (leftLift T.σ W 1) D h μ ν
  rw [K.twInvAt_loopS W (leftLift T.σ W 1) pos 1 _ _,
    T.twRecord_eq_twReadAt M hA _ _ (K.top_loopLS W _ pos _ htopR),
    K.twReadAt_loopS_line M hA hT W 1 pos hline _ _ htopR M.readingBlock]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [twReadAt_ringClosed K Mr hA hT M]

/-- **The ring at a station read at the base point** (Lemma 14.55, 'Its value' and 'The base point'): for a station
`(leftLift W 1, ω)` reached from the base point by the numbered word `W` (its matching assigns `ω` to the reading
block), the record of the ring enclosed in the loops of `W` is a positive multiple of
`tr(𝔓_{Δ,ω}(z) 𝔓_{Δ,ω}(z'))`, the multiple depending on the station alone. -/
theorem ringTest_record_eq (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (M : MoritaLines R laws)
    (W : List (Fin n))
    (pos : (i : Fin (T.word W (leftLift T.σ W 1)).length) →
      Fin (R.readerCount ((T.word W (leftLift T.σ W 1)).get i)))
    (hline : ∀ x ∈ T.word W (leftLift T.σ W 1), M.isLine x) {ω : Fin M.blocks}
    (hω : M.leftOf (selectedAt (T.word W (leftLift T.σ W 1)) pos) M.readingBlock = some ω)
    {u v : List (Fin n)} (D : Expr S u v) (h : Mr.Good D) (μ ν : Expr.Labels R.Perms readers D) :
    L.complexEmbedding (twRecord R laws T mat A readers (T.liftedReader readers hreaders)
        (K.loopS W (ringClosed K Mr D h))
        (Expr.twInvAt T.σ act 1 (K.loopS W (ringClosed K Mr D h))
          (loopM W (ringClosed K Mr D h) (ringClosedMask K Mr D h))
          (K.loopLS hreaders W (leftLift T.σ W 1) pos (ringClosedL K Mr D h μ ν)))) =
      L.complexEmbedding (T.selWeight M W (leftLift T.σ W 1) pos ω M.readingBlock * ((M.size ω : L.K) ^ 2)⁻¹) *
        (discP T laws mat A readers hreaders M (leftLift T.σ W 1) ω D μ *
          discP T laws mat A readers hreaders M (leftLift T.σ W 1) ω D ν).trace := by
  rw [twRecord_ringTest K Mr hA hT M W pos hline D h μ ν, Finset.sum_eq_single_of_mem ω (Finset.mem_univ ω)
    (fun c _ hc => by rw [if_neg (fun e => hc (Option.some.inj (e.symm.trans hω))), zero_mul]), if_pos hω,
    trace_discP_mul laws hA, ← map_mul]
  congr 1
  ring

/-- **The multiple is positive.** -/
theorem ringTest_weight_pos (M : MoritaLines R laws) (W : List (Fin n))
    (pos : (i : Fin (T.word W (leftLift T.σ W 1)).length) →
      Fin (R.readerCount ((T.word W (leftLift T.σ W 1)).get i)))
    (hline : ∀ x ∈ T.word W (leftLift T.σ W 1), M.isLine x) {ω : Fin M.blocks}
    (hω : M.leftOf (selectedAt (T.word W (leftLift T.σ W 1)) pos) M.readingBlock = some ω) :
    0 < L.complexEmbedding (T.selWeight M W (leftLift T.σ W 1) pos ω M.readingBlock * ((M.size ω : L.K) ^ 2)⁻¹) := by
  rw [map_mul, map_inv₀, map_pow, map_natCast]
  refine mul_pos (LoopCaps.selWeight_pos_line (T := T) M W _ pos hline hω) ?_
  have hs : (0 : ℝ) < (M.size ω : ℝ) ^ 2 := by
    have := M.size_pos ω
    positivity
  have : ((M.size ω : ℂ) ^ 2)⁻¹ = (((M.size ω : ℝ) ^ 2)⁻¹ : ℝ) := by push_cast; rfl
  rw [this]
  exact Complex.zero_lt_real.mpr (inv_pos.mpr hs)

end Closed

end SymPlGH.Paper.StepsDiscs
