module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftKernelTest
public import SymPlGH.Paper.Section14LoopsClosureWord

/-!
# The value of a disc, its value at a station, and the ring of four discs (Section 14.10, Steps 5, 6, 10, 14)

The labelled frame of Section 14.10: a record datum `R` (the algebra `𝒩` of numberings with its coordinates, the
passages of the letters, the readers that insert the projection of a label at the start of a run), lifted letters
`T` (the offsets of Section 14.10, 'Lifts and names'), the coupon matrices `mat` of the local tensors, the twists `A`
of the resolutions, mirror coupons `Mr` (the mirror image of a disc) and the simple summands of `𝒩` (`M`, Morita
lines). A term `D : u → v` of a disc, its port `u` and its front `v`, is an expression over the datum, labelled at
every node of its renumbering tree.

* `discVal`: **the value of the disc** at its labels, `val_Δ`: the completion of its term, at every edge the
  component of the renumbering that its list gives, at the start of every run the projection of its label
  (Lemma 14.44), at the right offset `ρ`.
* `portStation`, `discValAt`: the right action of `1_ω` on the port, the space `(𝒩 ⊗ S) · 1_ω`, and **the value of
  the disc at the station** `(ρ, ω)`, `val_Δ(z, ω)`: the value restricted to the range of `1_ω` from the right.
* `discP`: the positive semidefinite operator `𝔓_{Δ,ω}(z) = val_Δ(z, ω)^* val_Δ(z, ω)` on the port.
* `ringB`, `ringE`, `ringEL`, `ringEMask`: **the ring of four discs** of Lemma 14.55: the disc followed by its mirror
  image, twice, `Ξ = T_Δ^* T_Δ T_Δ^* T_Δ`, with its labels (those of `z'` on the first two factors, those of `z` on the
  last two, the new composites at the list `1`) and the mask of the mirror images, whose edges are reversed.
* `unitL_ringB`, `unitL_ringE`, `top_ringEL`: the value of the labelled ring is
  `val_Δ(z)^* val_Δ(z) val_Δ(z')^* val_Δ(z')`, and its top list is `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open SymPlGH.Evaluation.Odd.Overlap (IsGram)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker ComplexOrder

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (laws : R.Laws)
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The value of a disc** `val_Δ` at the labels `μ` of its term `D : u → v` and the right offset `ρ`: the completion
of the term with the component of the renumbering of its list at every edge and the projection of its label at the
start of every run (Section 14.10, 'The value of a disc'). -/
abbrev discVal (ρ : H) {u v : List (Fin n)} (D : Expr S u v) (μ : Expr.Labels R.Perms readers D) :
    Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K :=
  T.unitL laws mat A readers hreaders ρ D μ

/-- **The space of the port at the summand `ω`**: the right action of `1_ω` on `𝒩 ⊗ S`, `S` the port string at its
left offset. -/
def portStation (M : MoritaLines R laws) (ρ : H) (u : List (Fin n)) (c : Fin M.blocks) :
    Matrix (R.Reg × WordIdx T.dim u) (R.Reg × WordIdx T.dim u) L.K :=
  passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ)) (M.blockUnit c)

/-- **The value of a disc at the station** `(ρ, ω)`, `val_Δ(z, ω)`: the value restricted to the range of `1_ω` from the
right. -/
def discValAt (M : MoritaLines R laws) (ρ : H) (c : Fin M.blocks) {u v : List (Fin n)} (D : Expr S u v)
    (μ : Expr.Labels R.Perms readers D) : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K :=
  discVal T laws mat A readers hreaders ρ D μ * portStation T laws M ρ u c

/-- **The operator `𝔓_{Δ,ω}(z) = val_Δ(z, ω)^* val_Δ(z, ω)`** on the port (Section 14.10, 'Positive tests'), read in
`ℂ`. -/
def discP (M : MoritaLines R laws) (ρ : H) (c : Fin M.blocks) {u v : List (Fin n)} (D : Expr S u v)
    (μ : Expr.Labels R.Perms readers D) : Matrix (R.Reg × WordIdx T.dim u) (R.Reg × WordIdx T.dim u) ℂ :=
  ((discValAt T laws mat A readers hreaders M ρ c D μ).map L.complexEmbedding)ᴴ *
    (discValAt T laws mat A readers hreaders M ρ c D μ).map L.complexEmbedding

/-- `𝔓_{Δ,ω}(z)` is a Gram matrix: positive semidefinite. -/
theorem discP_isGram (M : MoritaLines R laws) (ρ : H) (c : Fin M.blocks) {u v : List (Fin n)} (D : Expr S u v)
    (μ : Expr.Labels R.Perms readers D) : IsGram (discP T laws mat A readers hreaders M ρ c D μ) := by
  set Z := (discValAt T laws mat A readers hreaders M ρ c D μ).map L.complexEmbedding
  let e := Fintype.equivFin (R.Reg × WordIdx T.dim v)
  refine ⟨Fintype.card (R.Reg × WordIdx T.dim v), Z.submatrix e.symm id, ?_⟩
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ id e.symm id, Matrix.submatrix_id_id]
  rfl

/-- **The trace of the product of two operators `𝔓_{Δ,ω}`** is a nonnegative real number. -/
theorem trace_discP_mul_nonneg (M : MoritaLines R laws) (ρ : H) (c : Fin M.blocks) {u v : List (Fin n)}
    (D : Expr S u v) (μ ν : Expr.Labels R.Perms readers D) :
    0 ≤ (discP T laws mat A readers hreaders M ρ c D μ * discP T laws mat A readers hreaders M ρ c D ν).trace :=
  (discP_isGram T laws mat A readers hreaders M ρ c D μ).trace_mul_nonneg
    (discP_isGram T laws mat A readers hreaders M ρ c D ν)

/-! ## The ring of four discs -/

section Ring

variable {mat readers} (Mr : LiftMirrors R T.dim S mat)

/-- **A disc followed by its mirror image**, `T_Δ^* T_Δ : u → u`. -/
abbrev ringB {u v : List (Fin n)} (D : Expr S u v) (h : Mr.Good D) : Expr S u u :=
  .comp D (Mr.adjE D h)

/-- **The ring of four discs** `Ξ = T_Δ^* T_Δ T_Δ^* T_Δ : u → u` (Lemma 14.55, 'The ring'). -/
abbrev ringE {u v : List (Fin n)} (D : Expr S u v) (h : Mr.Good D) : Expr S u u :=
  .comp (ringB T Mr D h) (ringB T Mr D h)

/-- The labels of a disc and its mirror image at the labels `μ` of the disc, the composite at the list `1`. -/
def ringBL {u v : List (Fin n)} (D : Expr S u v) (h : Mr.Good D) (μ : Expr.Labels R.Perms readers D) :
    Expr.Labels R.Perms readers (ringB T Mr D h) :=
  ((1 : R.Perms), μ, Mr.adjLM D h μ)

/-- **The labels of the ring** at two tuples: those of `ν` on the first disc and its mirror image, those of `μ` on the
second, the composites at the list `1`. -/
def ringEL {u v : List (Fin n)} (D : Expr S u v) (h : Mr.Good D) (μ ν : Expr.Labels R.Perms readers D) :
    Expr.Labels R.Perms readers (ringE T Mr D h) :=
  ((1 : R.Perms), ringBL T Mr D h ν, ringBL T Mr D h μ)

/-- The mask of a disc and its mirror image: the nodes of the mirror image. -/
abbrev ringBMask {u v : List (Fin n)} (D : Expr S u v) : ℕ → Bool :=
  Expr.maskComp false (fun _ => false) (fun _ => true) (Expr.arity D)

/-- **The mask of the ring**: the nodes of the two mirror images. -/
abbrev ringEMask {u v : List (Fin n)} (D : Expr S u v) (h : Mr.Good D) : ℕ → Bool :=
  Expr.maskComp false (ringBMask D) (ringBMask D) (Expr.arity (ringB T Mr D h))

variable {T}
variable {laws A hreaders} {act : H → R.Perms → R.Perms}

theorem twInvAt_ringBL (ρ : H) {u v : List (Fin n)} (D : Expr S u v) (h : Mr.Good D)
    (μ : Expr.Labels R.Perms readers D) :
    Expr.twInvAt T.σ act ρ (ringB T Mr D h) (ringBMask D) (ringBL T Mr D h μ) =
      ((1 : R.Perms), μ, Expr.twInvAt T.σ act ρ (Mr.adjE D h) (fun _ => true) (Mr.adjLM D h μ)) := by
  rw [Expr.twInvAt_comp_maskComp, Expr.twInvAt_unmasked]
  rfl

theorem twInvAt_ringEL (ρ : H) {u v : List (Fin n)} (D : Expr S u v) (h : Mr.Good D)
    (μ ν : Expr.Labels R.Perms readers D) :
    Expr.twInvAt T.σ act ρ (ringE T Mr D h) (ringEMask T Mr D h) (ringEL T Mr D h μ ν) =
      ((1 : R.Perms), Expr.twInvAt T.σ act ρ (ringB T Mr D h) (ringBMask D) (ringBL T Mr D h ν),
        Expr.twInvAt T.σ act ρ (ringB T Mr D h) (ringBMask D) (ringBL T Mr D h μ)) := by
  rw [Expr.twInvAt_comp_maskComp]
  rfl

/-- **A disc followed by its mirror image** has the value `val_Δ(z)^* val_Δ(z)` at the reversed labels. -/
theorem unitL_ringB (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {u v : List (Fin n)}
    (D : Expr S u v) (h : Mr.Good D) (μ : Expr.Labels R.Perms readers D) :
    T.unitL laws mat A readers hreaders ρ (ringB T Mr D h)
        (Expr.twInvAt T.σ act ρ (ringB T Mr D h) (ringBMask D) (ringBL T Mr D h μ)) =
      R.adj (T.unitL laws mat A readers hreaders ρ D μ) * T.unitL laws mat A readers hreaders ρ D μ := by
  rw [twInvAt_ringBL, T.unitL_comp_ite hA, T.top_adjE Mr ρ D h μ, ← act_mul laws hA, inv_mul_cancel,
    act_one_right laws hA, if_pos rfl, T.unitL_adjE Mr hA hT ρ D h μ]

/-- **The value of the labelled ring** (Lemma 14.55, 'Its value'):
`val_Δ(z)^* val_Δ(z) val_Δ(z')^* val_Δ(z')`, a map of the port. -/
theorem unitL_ringE (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {u v : List (Fin n)}
    (D : Expr S u v) (h : Mr.Good D) (μ ν : Expr.Labels R.Perms readers D) :
    T.unitL laws mat A readers hreaders ρ (ringE T Mr D h)
        (Expr.twInvAt T.σ act ρ (ringE T Mr D h) (ringEMask T Mr D h) (ringEL T Mr D h μ ν)) =
      (R.adj (T.unitL laws mat A readers hreaders ρ D μ) * T.unitL laws mat A readers hreaders ρ D μ) *
        (R.adj (T.unitL laws mat A readers hreaders ρ D ν) * T.unitL laws mat A readers hreaders ρ D ν) := by
  rw [twInvAt_ringEL, T.unitL_comp_ite hA, twInvAt_ringBL, twInvAt_ringBL]
  simp only [Expr.top, nodeTwist_self, one_act laws hA, mul_one, ite_true]
  rw [← twInvAt_ringBL Mr ρ D h μ, ← twInvAt_ringBL Mr ρ D h ν, unitL_ringB Mr hA hT,
    unitL_ringB Mr hA hT]

/-- **The ring has the top list `1`.** -/
theorem top_ringEL (ρ : H) {u v : List (Fin n)} (D : Expr S u v) (h : Mr.Good D)
    (μ ν : Expr.Labels R.Perms readers D) :
    Expr.top (ringE T Mr D h)
      (Expr.twInvAt T.σ act ρ (ringE T Mr D h) (ringEMask T Mr D h) (ringEL T Mr D h μ ν)) = 1 := by
  rw [twInvAt_ringEL]
  rfl

end Ring

end SymPlGH.Paper.StepsDiscs
