module

public import SymPlGH.Paper.Section14RingTrace

/-!
# The value of a disc at a station and the reading of its closed ring (Lemma 14.36, the visible classes)

The nonvanishing of the value of a disc at a station is the nonvanishing of the reading of a closed test: the ring of
four discs of Lemma 14.55 at the labels of the disc twice, closed round its left by the cup and the pairing of its port
(`ringClosed`), has the list `1` at its root (`top_ringClosed`), and its reading at the summand `ω` and the lift `ρ` is
`δ_ω^{-2} tr(𝔓_{Δ,ω}(z)²)` up to the embedding, which vanishes exactly when `𝔓_{Δ,ω}(z)`, and so the value, does.
Whether a closed test reading with the list `1` at its root vanishes depends on the visible class of the station only;
so does, by this identity, whether the value of a disc at a station vanishes.

* `discP_eq_zero_iff`: `𝔓_{Δ,ω}(z) = 0` exactly when the value at the station is zero;
* `discValAt_ne_zero_iff_ringRead`: **the value of a disc at a station does not vanish exactly when the reading of
  its closed ring at the station does not**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped ComplexOrder

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **The operator of a disc at a station vanishes exactly when its value at the station does.** -/
theorem discP_eq_zero_iff (M : MoritaLines R laws) (ρ : H) (c : Fin M.blocks) {u v : List (Fin n)}
    (D : Expr S u v) (μ : Expr.Labels R.Perms readers D) :
    discP T laws mat A readers hreaders M ρ c D μ = 0 ↔ discValAt T laws mat A readers hreaders M ρ c D μ = 0 := by
  unfold discP
  constructor
  · intro h
    have h0 := (Matrix.trace_conjTranspose_mul_self_eq_zero_iff
      (A := (discValAt T laws mat A readers hreaders M ρ c D μ).map L.complexEmbedding)).mp (by rw [h, trace_zero])
    ext i j
    have := congrFun (congrFun h0 i) j
    simpa [Matrix.map_apply] using this
  · intro h
    rw [h, Matrix.map_zero _ (map_zero _), Matrix.conjTranspose_zero, Matrix.zero_mul]

/-- The operator of a disc at a station is self-adjoint. -/
theorem discP_conjTranspose (M : MoritaLines R laws) (ρ : H) (c : Fin M.blocks) {u v : List (Fin n)}
    (D : Expr S u v) (μ : Expr.Labels R.Perms readers D) :
    (discP T laws mat A readers hreaders M ρ c D μ)ᴴ = discP T laws mat A readers hreaders M ρ c D μ := by
  unfold discP
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

variable (K : LoopCaps R laws T S mat A) (Mr : LiftMirrors R T.dim S mat)

/-- **The value of a disc at a station does not vanish exactly when the reading of its closed ring does not**
(Lemma 14.55 and Lemma 14.36, the visible classes): the ring of four discs at the labels `μ` twice, closed round its
left, a closed test with the list `1` at its root (`top_ringClosed`), read at the summand `ω = c` and the lift `ρ`. -/
theorem discValAt_ne_zero_iff_ringRead (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (M : MoritaLines R laws) (ρ : H) {u v : List (Fin n)} (D : Expr S u v) (h : Mr.Good D)
    (μ : Expr.Labels R.Perms readers D) (c : Fin M.blocks) :
    discValAt T laws mat A readers hreaders M ρ c D μ ≠ 0 ↔
      twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c ρ (ringClosed K Mr D h)
        (Expr.twInvAt T.σ act ρ (ringClosed K Mr D h) (ringClosedMask K Mr D h) (ringClosedL K Mr D h μ μ)) ≠ 0 := by
  rw [twReadAt_ringClosed K Mr hA hT M ρ D h μ μ c]
  have : CharZero L.K := algebraRat.charZero L.K
  have hδ : ((M.size c : L.K) ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (M.size_pos c).ne'))
  rw [mul_ne_zero_iff, and_iff_right hδ, ← map_ne_zero L.complexEmbedding, ← trace_discP_mul laws hA M ρ c D μ μ]
  have hsa := discP_conjTranspose M ρ c D μ (T := T) (mat := mat) (A := A) (hreaders := hreaders)
  have e : (discP T laws mat A readers hreaders M ρ c D μ * discP T laws mat A readers hreaders M ρ c D μ).trace =
      ((discP T laws mat A readers hreaders M ρ c D μ)ᴴ * discP T laws mat A readers hreaders M ρ c D μ).trace := by
    rw [hsa]
  rw [e, ne_eq, ne_eq, Matrix.trace_conjTranspose_mul_self_eq_zero_iff, discP_eq_zero_iff]

end SymPlGH.Paper.StepsDiscs
