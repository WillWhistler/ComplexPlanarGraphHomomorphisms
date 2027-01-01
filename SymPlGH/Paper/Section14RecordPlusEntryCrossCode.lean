module

public import SymPlGH.Paper.Section14RecordPlusEntryEvalCross
public import SymPlGH.Even.Direct.Typed.TypedLetterSquare
public import SymPlGH.Even.Direct.TransportSkipCoupon
public import SymPlGH.Even.Direct.Route.RouteRailSel
public import SymPlGH.Even.Direct.RailPassSel

/-!
# The reader square of a letter at a forward crossing with a colour (Section 14.10)

Along a crossing the name of a letter does not change (Section 14.10): at the crossing `[x, A] → [A, x]` of the colour
`A` of a side from the right with a letter `x`, the reader of the travelling letter `x` passes the crossing.

* **Bending the square of the dual rail** (`readerSquareAt_forward_of_dual`): the reader square of a reader at the
  gate of the dual rail, `h_m ρ_(x') = Σ conj(r(x, x')_(m' m)) ρ_x h_(m')`, read with the passage `σ` of the code
  through the strand (`r(j, l)_(a b) = σ(b, l, j, a)`), gives the square at the gate of the forward rail, which reads
  the strand by the transposed passage (`r(j, l)_(a b) = σ(a, j, l, b)`): the adjoint of the first square, the blocks
  of the strand and the projections of the reader being self-adjoint, moves the reader back through the strand, and the
  unitarity of `σ` contracts the two passages.
* **The crossings from the right** (`plusCross_letterCode`, `plusCross_swapSkip`): at every right lift the typed
  crossing `[x, A] → [A, x]` of the colour of a side, or of its dual, with an old letter carries the code reader of
  `x`; so it keeps the selected parts away from its output colour.
* **The crossings from the left** (`plusCrossL_letterCodeMirror`): the typed crossing `[A, x] → [x, A']` has the
  mirrored square, the adjoint of the square of the letter, the passages of the colours being self-adjoint in the
  colours (`LetterCodeMirror`, `letterSquareMirror_datum`, `selMapS_coupon_swapMirror`).
* **The crossing entries** (`plusCrossTable_keepsSelS`): every coupon of an entry of the
  table of the crossings is a crossing coupon (`couponsIn_crossTable`), so its typed image keeps the selected parts off
  the summed letters, for outputs that keep the slot of the travelling letter (`plusCross_selMapS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
open scoped Matrix Kronecker

/-! ## The square at the gate of the forward rail -/

section Forward

variable {R : Type} [Fintype R] [DecidableEq R] {F₀ : CodeFamily EntranceCode}

/-- **The reader square at the gate of the forward rail, from the square at the gate of the dual rail** (bending for the reverse orientation): with the passage `σ` of the code through the strand, unitary, the
dual rail reading it as `r(j, l)_(a b) = σ(b, l, j, a)` and the forward rail as `r(j, l)_(a b) = σ(a, j, l, b)`, and
self-adjoint blocks of the strand through the letter. -/
theorem readerSquareAt_forward_of_dual {n : ℕ} {P : (localFamily (R := R) F₀).Carrier (Fin n)} {t : LocalCode R}
    (ρ : (localFamily (R := R) F₀).Reader P t) {q p qb : ℕ} (σ : ℕ → ℕ → ℕ → ℕ → ℂ) (hσ : UnitaryPassage q p σ)
    (num : ∀ c : EntranceCode, F₀.X c → ℕ) (atom : (localFamily (R := R) F₀).X t ≃ Fin p)
    (hnum : ∀ x, num (LocalCode.forget t) x = (atom x).val)
    (railD railF : LocalCode R → ℕ → ℕ → ℕ → ℕ → ℂ)
    (hD : ∀ j l a b, railD t j l a b = σ b l j a) (hF : ∀ j l a b, railF t j l a b = σ a j l b)
    (hA : ℕ → ℕ → ℕ → ℕ → ℂ) (hself : ∀ (i : Fin qb) (m : Fin q) (a b : Fin n), star (hA i m a b) = hA i m b a)
    (h : ReaderSquareAt ρ q qb railD num hA) : ReaderSquareAt ρ q qb railF num hA := by
  have hD' : ∀ (x y : (localFamily (R := R) F₀).X t) (a b : ℕ),
      railD t (num (LocalCode.forget t) x) (num (LocalCode.forget t) y) a b = σ b (atom y) (atom x) a :=
    fun x y a b => by rw [hD]; exact congrArg₂ (fun u v => σ b u v a) (hnum y) (hnum x)
  have hF' : ∀ (x y : (localFamily (R := R) F₀).X t) (a b : ℕ),
      railF t (num (LocalCode.forget t) x) (num (LocalCode.forget t) y) a b = σ a (atom x) (atom y) b :=
    fun x y a b => by rw [hF]; exact congrArg₂ (fun u v => σ a u v b) (hnum x) (hnum y)
  intro x' m i a' a
  set H : Fin q → Matrix (Fin n) (Fin n) ℂ := fun k => Matrix.of fun a b => hA i k a b with hH
  have hHh : ∀ k : Fin q, (H k)ᴴ = H k := by
    intro k
    ext a1 a2
    simp only [hH, Matrix.conjTranspose_apply, Matrix.of_apply, hself]
  -- the square at the dual rail, as matrices
  have hR : ∀ (y : (localFamily (R := R) F₀).X t) (k : Fin q),
      H k * ρ.proj y = ∑ x, ∑ m' : Fin q, σ m' (atom y) (atom x) k • (ρ.proj x * H m') := by
    intro y k
    ext a1 a2
    have e := h y k i a1 a2
    rw [Matrix.mul_apply]
    simp only [hH, Matrix.of_apply]
    rw [e]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m' _ => ?_
    rw [hD' x y, hσ.hermitian k (atom y) (atom x) m']
  -- its adjoint: the reader moves back through the strand
  have hRa : ∀ (y : (localFamily (R := R) F₀).X t) (k : Fin q),
      ρ.proj y * H k = ∑ x, ∑ m' : Fin q, σ k (atom y) (atom x) m' • (H m' * ρ.proj x) := by
    intro y k
    have e := congrArg Matrix.conjTranspose (hR y k)
    rw [Matrix.conjTranspose_mul, hHh, (ρ.herm y).eq] at e
    rw [e]
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hHh,
      fun x => (ρ.herm x).eq]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m' _ => ?_
    rw [hσ.hermitian m' (atom y) (atom x) k]
  -- the contraction of the two passages
  have hcon : ∀ (y : (localFamily (R := R) F₀).X t) (k : Fin q),
      ∑ x, ∑ m' : Fin q, σ m (atom x) (atom x') m' * σ m' (atom x) (atom y) k =
        if atom x' = atom y ∧ m = k then 1 else 0 := by
    intro y k
    rw [← hσ.iso (atom x') m (atom y) k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← atom.sum_comp (fun w : Fin p => star (σ z w (atom x') m) * σ z w (atom y) k)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hσ.hermitian z (atom x) (atom x') m]
  have main : H m * ρ.proj x' = ∑ x, ∑ m' : Fin q, σ m (atom x) (atom x') m' • (ρ.proj x * H m') := by
    have e1 : ∑ x, ∑ m' : Fin q, σ m (atom x) (atom x') m' • (ρ.proj x * H m') =
        ∑ y, ∑ k : Fin q, (∑ x, ∑ m' : Fin q, σ m (atom x) (atom x') m' * σ m' (atom x) (atom y) k) •
          (H k * ρ.proj y) := by
      simp only [hRa, Finset.smul_sum, smul_smul, Finset.sum_smul]
      refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans ?_
      refine Finset.sum_comm.trans ?_
      refine Finset.sum_congr rfl fun y _ => ?_
      refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans ?_
      exact Finset.sum_comm
    rw [e1]
    simp only [hcon, ite_smul, one_smul, zero_smul, atom.injective.eq_iff]
    rw [Finset.sum_eq_single x']
    · rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  have e := congrFun (congrFun main a') a
  rw [Matrix.mul_apply] at e
  simp only [hH, Matrix.of_apply] at e
  rw [e]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m' _ => ?_
  rw [hF' x x', hσ.hermitian m' (atom x) (atom x') m]

end Forward

/-! ## The crossing of a forward rail with a typed letter -/

section TypedLetterCodeF

variable {R : Type} [Fintype R] [DecidableEq R] {F₀ : CodeFamily EntranceCode} {names : List ℕ} {dimOf : ℕ → ℕ}
  (σ' : ℕ → Equiv.Perm R) (s₀ : ℕ → LocalCode R) (N : ∀ n, n ∈ names → LabelledName F₀ (dimOf n) (σ' n) (s₀ n))
  {K' : Type} [Field K'] {e : K' →+* ℂ} (names_pos : 0 < names.length) {m : ℕ}
  (sort : Fin (m + 2) → LocalCode R) {k : ℕ} (Rs : (localFamily (R := R) F₀).SlotResolution sort k)
  (full : ∀ s, (localFamily (R := R) F₀).slotCount sort s = Fintype.card ((localFamily (R := R) F₀).X s))
  (cross_algebraic : ∀ s t x y, IsAlgebraic ℚ ((localFamily (R := R) F₀).cross s t x y))
  (ι_algebraic : ∀ x i, IsAlgebraic ℚ (Rs.ι x i))
  (carrier_algebraic : ∀ n hn o s u v, IsAlgebraic ℚ (((N n hn).carrier o).pass s u v))
  (reader_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).reader.proj x u v))
  (readerDual_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).readerDual.proj x u v))
  (coupons : ℕ) (couponWords : Fin coupons → Word × Word) (couponTable : Fin coupons → List ℕ → List ℕ → K')
  (table_algebraic : ∀ x, IsAlgebraic ℚ (e x)) (Aact : RangeActuals Rs)

/-- **The crossing of a forward rail with a typed letter has the code form of the reader square of the letter**
(10.1–10.2, 14.1): when the names among the letters `old` pass every local code by the blocks
`tab` of a table, the rail `r` is among them, the matrix `B : [(z, l), (r, ρ)] → [(r, l), (z, l)]` has the strand
blocks `hA` of the letter `z`, and the orientation `z.2` of the name of `z` has the reader square at the gate of the
forward rail, read at the local codes. -/
theorem typedDatum_letterCode_of_squaresF (s : Letter → Equiv.Perm R) (hcons : ∀ n, s (n, false) = σ' n)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (old : ℕ → Prop)
    (tab : LocalCode R → Letter → ℕ → ℕ → ℕ → ℕ → ℂ) (num : ∀ c : EntranceCode, F₀.X c → ℕ)
    (hN : ∀ n (hn : n ∈ names), old n → ∀ (o : Bool) (c : LocalCode R) (j l : (localFamily (R := R) F₀).X c)
      (a b : Fin (dimOf n)),
      passageBlock (((N n hn).carrier o).pass c) j l a b = tab c (n, o) (num (LocalCode.forget c) j)
        (num (LocalCode.forget c) l) a b)
    (r : ℕ) (hr : r ∈ names) (hro : old r) (z : Letter) (hz : z.1 ∈ names) (l ρ : Equiv.Perm R)
    (B : Matrix (WordIdx (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
        reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        [(typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, false) l),
         (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s z l)])
      (WordIdx (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
        reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        [(typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s z l),
         (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, false) ρ)])
      ℂ)
    (hA : ℕ → ℕ → ℕ → ℕ → ℂ) (hB : ∀ m a' a'' i, B (m, (a', ())) (a'', (i, ())) = hA i m a' a'')
    (hF : z.2 = false → ReaderSquareAt (N z.1 hz).reader
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, false) l)))
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, false) ρ)))
      (fun t => tab t (r, false)) num hA)
    (hD : z.2 = true → ReaderSquareAt (N z.1 hz).readerDual
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, false) l)))
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, false) ρ)))
      (fun t => tab t (r, false)) num hA) :
    (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).LetterCode
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s z l))
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, false) ρ))
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, false) l))
      B := by
  have hT : ReaderSquareAt (((N z.1 hz).typed (if z.2 then s z * l else l)).reader z.2)
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, false) l)))
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, false) ρ)))
      (fun t => tab (LocalCode.relabel l t) (r, false)) num hA := by
    obtain ⟨n, o⟩ := z
    cases o
    · exact ((N n hz).readerSquareAt_typed l _ _ _ num hA hA).1 (hF rfl)
    · have hl : σ' n * (s (n, true) * l) = l := by
        have hm : s (n, true) = (s (n, false))⁻¹ := mate (n, false)
        rw [hm, hcons, ← mul_assoc, mul_inv_cancel, one_mul]
      have h := ((N n hz).readerSquareAt_typed (s (n, true) * l) _ _ _ num hA hA).2 (hD rfl)
      simp only [hl] at h
      exact h
  have hsq := typedDatum_letterReader_readerSquareAt σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic
    carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact s z
    hz l _ _ (fun t => tab (LocalCode.relabel l t) (r, false)) num hA hT
  refine letterCode_of_readerSquareAt _ _ _ B hA hB fun x' m' i a' a'' => ?_
  refine (hsq x' m' i a' a'').trans (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m'' _ => ?_)
  exact congrArg (fun w => star w * _) (typedDatum_letterCarrier_block σ' s₀ N names_pos sort Rs full cross_algebraic
    ι_algebraic carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords couponTable
    table_algebraic Aact s hcons mate old tab num hN (r, false) hr hro l _ x x' m'' m').symm

end TypedLetterCodeF


end SymPlGH.Record.Direct

/-! ## The mirrored reader square of the travelling letter -/

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Kronecker

/-! ## The selections at a mirrored swap -/

section MirrorSel

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A map with the mirrored reader square of its letter keeps its selection, the strand summed**: a map `b a → a c` with `c` summed, when the output keeps the position of the letter (`q 0 = p 1`). -/
theorem selMapS_of_letterSquareMirror (laws : R.Laws) (sm : Fin R.letters → Bool) {a b c : Fin R.letters}
    (U : Matrix (R.Reg × WordIdx R.letterDim [a, c]) (R.Reg × WordIdx R.letterDim [b, a]) L.K)
    (hA : LetterSquareMirror laws U) (hc : sm c = true) (p q : ℕ → ℕ) (hq : q 0 = p 1) :
    SelMapS laws sm U p q := by
  intro r hr
  have h1 : r 0 ≠ p 1 := by
    intro h
    apply hr
    intro k hk hsm
    match k, hk with
    | 0, _ => rw [hq, h]
    | 1, _ =>
        change sm c = false at hsm
        rw [hc] at hsm
        exact Bool.noConfusion hsm
  rw [selAt_pair laws b a p, selAt_pair_comm laws b a (p 0) (p 1), selAt_pair laws a c r,
    selAt_pair_comm laws a c (r 0) (r 1), ← Matrix.mul_assoc U, hA (p 1)]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (firstOn (R.readerAt a (r 0)) (WordIdx R.letterDim [c])), firstOn_mul,
    R.readerAt_mul laws a (r 0) (p 1), ite_eq_right h1, firstOn_zero, Matrix.zero_mul, Matrix.mul_zero]

/-- **A mirrored swap coupon keeps the selection of its letter, the strand summed**: a
coupon with words `b a → a c`, whose matrix passes the reference and has the mirrored reader square of its letter, at a
consistent label. -/
theorem selMapS_coupon_swapMirror (laws : R.Laws) (sm : Fin R.letters → Bool) (k : Fin R.signature.coupons)
    {a b c : Fin R.letters} (hin : R.signature.input k = [b, a]) (hout : R.signature.output k = [a, c])
    (B : Matrix (WordIdx R.letterDim [a, c]) (WordIdx R.letterDim [b, a]) L.K) (hB : HEq (R.signatureMat k) B)
    (hpass : PassesReference [b, a] [a, c] B) (hA : LetterSquareMirror laws ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B))
    (hc : sm c = true) (g : R.Perms)
    (hcons : R.ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g) (p q : ℕ → ℕ) (hq : q 0 = p 1) :
    SelMapS laws sm (R.unitOf laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g) p q := by
  have hnat : R.NaturalCoupon laws k :=
    naturalCoupon_of_passes laws k (passesReference_of_heq hin.symm hout.symm B (R.signatureMat k) hB.symm hpass)
  rw [unitOf_coupon_natural laws k hnat g hcons]
  have key : ∀ {u v : List (Fin R.letters)}, u = [b, a] → v = [a, c] →
      ∀ M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K, HEq M B →
        SelMapS laws sm (conjugate (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) M) p q := by
    intro u v hu hv M hMB
    subst hu hv
    obtain rfl := eq_of_heq hMB
    rw [conjugate_eq_of_passes laws hpass]
    exact selMapS_of_letterSquareMirror laws sm _ hA hc p q hq
  exact key hin hout _ hB

end MirrorSel

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  {C : EvenDatumCore K' e names dimOf} {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}

variable (C) in
/-- **The code form of the mirrored reader square of the travelling letter** (bending for the reverse
orientation): the complex matrix of `B : b a → a c` carries the code reader of `a` passed through the code passage of
`b` at every point `x'` to the code reader of `a`. -/
def LetterCodeMirror (a b c : Fin (2 * names.length))
    (B : Matrix (WordIdx C.dim [a, c]) (WordIdx C.dim [b, a]) ℂ) : Prop :=
  ∀ x' : C.family.X (C.inputs.letterSort a),
    B * (∑ x, (passageBlock ((C.letterCarrier b).pass (C.inputs.letterSort a)) x x')ᴴ ⊗ₖ
        ((C.letterReader a).proj x ⊗ₖ (1 : Matrix Unit Unit ℂ))) =
      ((C.letterReader a).proj x' ⊗ₖ (1 : Matrix (WordIdx C.dim [c]) (WordIdx C.dim [c]) ℂ)) * B

/-- **The mirrored reader square of the travelling letter over the even datum**, from its code form. -/
theorem letterSquareMirror_datum (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
    (laws : (C.datum f conj).Laws) (a b c : Fin (2 * names.length))
    (B : Matrix (WordIdx (C.datum f conj).letterDim [a, c]) (WordIdx (C.datum f conj).letterDim [b, a]) L.K)
    (hB : C.LetterCodeMirror a b c (B.map L.complexEmbedding)) :
    LetterSquareMirror laws ((1 : Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K) ⊗ₖ B) := by
  intro n
  apply Matrix.map_injective L.complexEmbedding.injective
  show Matrix.map _ _ = Matrix.map _ _
  rw [Matrix.map_mul, Matrix.map_mul, one_kron_map, passOn_map, firstOn_map, firstOn_map]
  by_cases h : n < C.family.slotCount C.sort (C.inputs.letterSort a)
  · rw [readerAt_map_pos (conj := conj) hf a n h]
    have hcm := C.complexData_laws.to_reference_laws.hcm b
    rw [← refPassage_map_cinv hf hc laws b] at hcm
    have passes := passage_slotGamma b (C.inputs.letterSort a) ⟨n, h⟩
    rw [← (refPassage_map_c hf laws b).trans (congrFun C.complexData_passage b)] at passes
    exact currentSquare_of_code _ _ _ _ _ hcm ((C.letterCarrier b).unitary _).2 passes _ hB
  · rw [readerAt_map_neg (conj := conj) a n h, firstOn_zero, firstOn_zero, passOn_zero, Matrix.mul_zero,
      Matrix.zero_mul]

/-- **The code form of the mirrored reader square, from the reader square of the letter** (bending for the
reverse orientation): for a matrix `B : b a → a c` whose entries are self-adjoint strand blocks,
`B((a', m'), (m, a'')) = h_(m' m)(a', a'')`, with the passage of the code through `b` self-adjoint in the colours, the
adjoint of the reader square `h_(i m) ρ_(x') = Σ conj(r(x, x')_(m₂ m)) ρ_x h_(i m₂)` is the mirrored square. -/
theorem letterCodeMirror_of_square {T : EvenDatumCore K' e names dimOf} (a b c : Fin (2 * names.length))
    (B : Matrix (WordIdx T.dim [a, c]) (WordIdx T.dim [b, a]) ℂ) (hA : ℕ → ℕ → ℕ → ℕ → ℂ)
    (hB : ∀ (a' : Fin (T.dim a)) (m' : Fin (T.dim c)) (m : Fin (T.dim b)) (a'' : Fin (T.dim a)),
      B (a', (m', ())) (m, (a'', ())) = hA m' m a' a'')
    (hself : ∀ (i : Fin (T.dim c)) (m : Fin (T.dim b)) (a' a'' : Fin (T.dim a)),
      star (hA i m a' a'') = hA i m a'' a')
    (hherm : ∀ (x x' : T.family.X (T.inputs.letterSort a)) (m m₂ : Fin (T.dim b)),
      star (passageBlock ((T.letterCarrier b).pass (T.inputs.letterSort a)) x x' m m₂) =
        passageBlock ((T.letterCarrier b).pass (T.inputs.letterSort a)) x x' m₂ m)
    (square : ∀ (x' : T.family.X (T.inputs.letterSort a)) (m : Fin (T.dim b)) (i : Fin (T.dim c))
      (a' a'' : Fin (T.dim a)),
      ∑ a3 : Fin (T.dim a), hA i m a' a3 * (T.letterReader a).proj x' a3 a'' =
        ∑ x, ∑ m₂ : Fin (T.dim b), star (passageBlock ((T.letterCarrier b).pass (T.inputs.letterSort a)) x x' m₂ m) *
          ∑ a3 : Fin (T.dim a), (T.letterReader a).proj x a' a3 * hA i m₂ a3 a'') :
    T.LetterCodeMirror a b c B := by
  have hθ : ∀ x (u v : Fin (T.dim a)), star ((T.letterReader a).proj x u v) = (T.letterReader a).proj x v u :=
    fun x u v => ((T.letterReader a).herm x).apply v u
  intro x'
  ext ⟨a', m', ⟨⟩⟩ ⟨m, a'', ⟨⟩⟩
  have lhs : (B * (∑ x, (passageBlock ((T.letterCarrier b).pass (T.inputs.letterSort a)) x x')ᴴ ⊗ₖ
        ((T.letterReader a).proj x ⊗ₖ (1 : Matrix Unit Unit ℂ)))) (a', (m', ())) (m, (a'', ())) =
      ∑ x, ∑ m₂ : Fin (T.dim b), ∑ a3 : Fin (T.dim a),
        star (passageBlock ((T.letterCarrier b).pass (T.inputs.letterSort a)) x x' m m₂) *
          (hA m' m₂ a' a3 * (T.letterReader a).proj x a3 a'') := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, mul_one, hB, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun m₂ _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun a3 _ => ?_
    ring
  have rhs : (((T.letterReader a).proj x' ⊗ₖ (1 : Matrix (WordIdx T.dim [c]) (WordIdx T.dim [c]) ℂ)) * B)
      (a', (m', ())) (m, (a'', ())) =
      ∑ a3 : Fin (T.dim a), (T.letterReader a).proj x' a' a3 * hA m' m a3 a'' := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a3 _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single m']
    · simp [Matrix.kroneckerMap_apply, hB]
    · intro m3 _ hm3
      simp [Matrix.kroneckerMap_apply, Ne.symm hm3]
    · simp
  have e1 : ∑ a3 : Fin (T.dim a), (T.letterReader a).proj x' a' a3 * hA m' m a3 a'' =
      star (∑ a3 : Fin (T.dim a), hA m' m a'' a3 * (T.letterReader a).proj x' a3 a') := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun a3 _ => ?_
    rw [star_mul', hself, hθ, mul_comm]
  have e2 : star (∑ x, ∑ m₂ : Fin (T.dim b),
      star (passageBlock ((T.letterCarrier b).pass (T.inputs.letterSort a)) x x' m₂ m) *
        ∑ a3 : Fin (T.dim a), (T.letterReader a).proj x a'' a3 * hA m' m₂ a3 a') =
      ∑ x, ∑ m₂ : Fin (T.dim b), passageBlock ((T.letterCarrier b).pass (T.inputs.letterSort a)) x x' m₂ m *
        ∑ a3 : Fin (T.dim a), hA m' m₂ a' a3 * (T.letterReader a).proj x a3 a'' := by
    simp only [star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m₂ _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun a3 _ => ?_
    rw [hθ, hself, mul_comm]
  rw [lhs, rhs, e1, square x' m m' a'' a', e2]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m₂ _ => ?_
  rw [hherm, Finset.mul_sum]


variable (C) in
/-- The complex matrix of a coupon of the table on datum words equal to `u` and `v`. -/
def couponMatrixAt (k : Fin C.coupons) {u v : List (Fin (2 * names.length))}
    (hin : (C.couponWords k).1.map C.lo = u) (hout : (C.couponWords k).2.map C.lo = v) :
    Matrix (WordIdx C.dim v) (WordIdx C.dim u) ℂ :=
  cast (by rw [hin, hout]) (C.couponMatrixC k)

/-- The entries of the complex matrix of a coupon of the table are the entries of its table. -/
theorem couponMatrixAt_apply (k : Fin C.coupons) {u v : List (Fin (2 * names.length))}
    (hin : (C.couponWords k).1.map C.lo = u) (hout : (C.couponWords k).2.map C.lo = v) (o : WordIdx C.dim v)
    (i : WordIdx C.dim u) :
    C.couponMatrixAt k hin hout o i = e (C.couponTable k (idxList C.dim v o) (idxList C.dim u i)) := by
  subst hin hout
  rfl

/-- **The matrix of a natural coupon of the table in the datum**: it passes the reference, and read in `ℂ` it is the
complex matrix of the coupon. -/
theorem tableCoupon_matrixAt (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (k : Fin C.coupons)
    {u v : List (Fin (2 * names.length))} (hin : (C.couponWords k).1.map C.lo = u)
    (hout : (C.couponWords k).2.map C.lo = v) (nat : C.CodeNatural k) :
    ∃ B : Matrix (WordIdx (C.datum f conj).letterDim v) (WordIdx (C.datum f conj).letterDim u) L.K,
      HEq ((C.datum f conj).signatureMat (C.tableCoupon f conj k)) B ∧ PassesReference (R := C.datum f conj) u v B ∧
        B.map L.complexEmbedding = C.couponMatrixAt k hin hout := by
  have hBCh : HEq (C.couponMatrixC k) (C.couponMatrixAt k hin hout) := (cast_heq _ _).symm
  have hk : (C.tableCoupon f conj k).val < (C.datum f conj).coupons := k.2
  refine ⟨(C.couponMatrixAt k hin hout).map f, ((C.datum f conj).signatureMat_heq_coupon _ hk).trans
      (heq_map_of_heq (dim := C.dim) f hin hout (C.couponMatrixC k) _ hBCh),
    passesReference_of_heq (R := C.datum f conj) hin hout ((C.datum f conj).coupon k) _
      (heq_map_of_heq (dim := C.dim) f hin hout (C.couponMatrixC k) _ hBCh)
      (C.passesReference_tableCoupon hf k nat), ?_⟩
  ext o i
  obtain ⟨o', i', e'⟩ := entries_of_heq hin hout (C.couponMatrixC k) _ hBCh o i
  change L.complexEmbedding (f (C.couponMatrixAt k hin hout o i)) = C.couponMatrixAt k hin hout o i
  rw [e']
  exact hf _ (C.complexData.coupon_mem k o' i')

/-- **A swap coupon of the table keeps the selection of its travelling letter, the output strand summed**: a natural coupon with words `a b → d a` whose complex matrix has the code form of the
reader square of `a`. -/
theorem selMapS_tableCoupon_swap (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
    (laws : (C.datum f conj).Laws) (sm : Fin (C.datum f conj).letters → Bool) (k : Fin C.coupons)
    (a b d : Fin (2 * names.length)) (hin : (C.couponWords k).1.map C.lo = [a, b])
    (hout : (C.couponWords k).2.map C.lo = [d, a]) (nat : C.CodeNatural k)
    (hL : C.LetterCode a b d (C.couponMatrixAt k hin hout)) (hsm : sm d = true) (g : (C.datum f conj).Perms)
    (hcn : (C.datum f conj).ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon (C.tableCoupon f conj k)) g)
    (p q : ℕ → ℕ) (hq : q 1 = p 0) :
    SelMapS laws sm ((C.datum f conj).unitOf laws
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon (C.tableCoupon f conj k)) g) p q := by
  obtain ⟨B, hB, hp, hm⟩ := tableCoupon_matrixAt (conj := conj) hf k hin hout nat
  exact selMapS_coupon_swap laws sm _ ((C.tableCoupon_input k).trans hin) ((C.tableCoupon_output k).trans hout) B hB
    hp (letterSquare_datum hf hc laws a b d B (by rw [hm]; exact hL)) hsm g hcn p q hq

/-- **A mirrored swap coupon of the table keeps the selection of its travelling letter, the output strand summed**: a natural coupon with words `b a → a d` whose complex matrix has the code form of the
mirrored reader square of `a`. -/
theorem selMapS_tableCoupon_swapMirror (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
    (laws : (C.datum f conj).Laws) (sm : Fin (C.datum f conj).letters → Bool) (k : Fin C.coupons)
    (a b d : Fin (2 * names.length)) (hin : (C.couponWords k).1.map C.lo = [b, a])
    (hout : (C.couponWords k).2.map C.lo = [a, d]) (nat : C.CodeNatural k)
    (hL : C.LetterCodeMirror a b d (C.couponMatrixAt k hin hout)) (hsm : sm d = true) (g : (C.datum f conj).Perms)
    (hcn : (C.datum f conj).ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon (C.tableCoupon f conj k)) g)
    (p q : ℕ → ℕ) (hq : q 0 = p 1) :
    SelMapS laws sm ((C.datum f conj).unitOf laws
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon (C.tableCoupon f conj k)) g) p q := by
  obtain ⟨B, hB, hp, hm⟩ := tableCoupon_matrixAt (conj := conj) hf k hin hout nat
  exact selMapS_coupon_swapMirror laws sm _ ((C.tableCoupon_input k).trans hin) ((C.tableCoupon_output k).trans hout)
    B hB hp (letterSquareMirror_datum hf hc laws a b d B (by rw [hm]; exact hL)) hsm g hcn p q hq

end EvenDatumCore

/-! ## The typed images whose coupons keep the selected parts -/

section CouponsIn

variable {n : ℕ} {S : CouponSignature n}

/-- **Every coupon of an expression satisfies `Q`.** -/
def couponsIn (Q : Fin S.coupons → Prop) : {u v : List (Fin n)} → SymPlGH.Evaluation.Odd.Record.Expr S u v → Prop
  | _, _, .coupon k => Q k
  | _, _, .id _ => True
  | _, _, .read _ => True
  | _, _, .comp f g => couponsIn Q f ∧ couponsIn Q g
  | _, _, .tensor f g => couponsIn Q f ∧ couponsIn Q g

theorem couponsIn_castSource (Q : Fin S.coupons → Prop) {u u' v : List (Fin n)} (h : u = u') (e : OExpr S u v) :
    couponsIn Q (castSource h e) ↔ couponsIn Q e := by
  subst h
  rfl

theorem couponsIn_castTarget (Q : Fin S.coupons → Prop) {u v v' : List (Fin n)} (h : v = v') (e : OExpr S u v) :
    couponsIn Q (castTarget h e) ↔ couponsIn Q e := by
  subst h
  rfl

variable {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H] {T : LiftedLetters R n H}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K} (I : T.CouponImage mat)
  {laws : R.Laws} {sm : Fin R.letters → Bool}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

theorem keepsSelS_castExpr {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    (e : SymPlGH.Evaluation.Odd.Record.Expr R.signature u v) :
    KeepsSelS laws sm couponOut (Bend.castExpr hu hv e) ↔ KeepsSelS laws sm couponOut e := by
  subst hu hv
  rfl

variable (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
  (couponOut k g su).letters = R.signature.output k)

include couponLetters in
/-- **A typed image keeps the selected parts off the summed letters when the typed coupons of its coupons do**, every coupon carrying the positions off the summed letters: an identity and a reader keep
them, a composite composes, a tensor product tensors. -/
theorem keepsSelS_typedImage_of_couponsIn (hk : CouponFlowS sm couponOut) (Q : Fin S.coupons → Prop)
    (hQ : ∀ (ρ : H) (k : Fin S.coupons), Q k → ∀ (g : R.Perms) (su : SelWord R),
      su.letters = R.signature.input (I.coupon ρ k) →
      R.ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k)) g →
      SelMapS laws sm (R.unitOf laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k)) g) (R.posOf su)
        (R.posOf (couponOut (I.coupon ρ k) g su))) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : SymPlGH.Evaluation.Odd.Record.Expr S u v) (h : Expr.Untwisted T.σ e),
      couponsIn Q e → KeepsSelS laws sm couponOut (LiftedLetters.typedImage I ρ e h)
  | ρ, _, _, .coupon k, _, hq => (keepsSelS_castExpr _ _ _).mpr fun g su hsu hc => hQ ρ k hq g su hsu hc
  | _, _, _, .id _, _, _ => keepsSelS_of_keepsSel (keepsSel_id _)
  | ρ, _, _, .read a, _, _ => keepsSelS_of_keepsSel (show KeepsSel laws couponOut
      (SymPlGH.Evaluation.Odd.Record.Expr.read (S := R.signature) (T.lo (leftLift T.σ [a] ρ) a)) from
        fun ℓ su _ hc => by
      rw [R.unitOf_read laws _ ℓ hc]
      exact R.selMap_wordReader laws _ ℓ.2 _ _ (by simp [outSel, RecordDatum.posOf]))
  | ρ, _, _, .comp f g, h, hq =>
      keepsSelS_comp couponLetters (keepsSelS_typedImage_of_couponsIn hk Q hQ ρ f h.1 hq.1)
        (keepsSelS_typedImage_of_couponsIn hk Q hQ ρ g h.2 hq.2) (flowRespS_of_coupons couponLetters hk _)
  | ρ, _, _, .tensor (v' := v') f g, h, hq =>
      (keepsSelS_castExpr _ _ _).mpr (keepsSelS_tensor couponLetters
        (keepsSelS_typedImage_of_couponsIn hk Q hQ (leftLift T.σ v' ρ) f h.1 hq.1)
        (keepsSelS_typedImage_of_couponsIn hk Q hQ ρ g h.2 hq.2))

/-- A map whose output letters are all summed keeps the selected parts off them. -/
theorem selMapS_of_summedOut {u v : List (Fin R.letters)} (hs : ∀ a ∈ v, sm a = true)
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (p q : ℕ → ℕ) :
    SelMapS laws sm X p q :=
  fun r hr => absurd (agreeS_of_summed hs q r) hr

end CouponsIn

/-! ## The crossing of a rail from the left with a typed letter -/

section TypedLetterCodeM

variable {R : Type} [Fintype R] [DecidableEq R] {F₀ : CodeFamily EntranceCode} {names : List ℕ} {dimOf : ℕ → ℕ}
  (σ' : ℕ → Equiv.Perm R) (s₀ : ℕ → LocalCode R) (N : ∀ n, n ∈ names → LabelledName F₀ (dimOf n) (σ' n) (s₀ n))
  {K' : Type} [Field K'] {e : K' →+* ℂ} (names_pos : 0 < names.length) {m : ℕ}
  (sort : Fin (m + 2) → LocalCode R) {k : ℕ} (Rs : (localFamily (R := R) F₀).SlotResolution sort k)
  (full : ∀ s, (localFamily (R := R) F₀).slotCount sort s = Fintype.card ((localFamily (R := R) F₀).X s))
  (cross_algebraic : ∀ s t x y, IsAlgebraic ℚ ((localFamily (R := R) F₀).cross s t x y))
  (ι_algebraic : ∀ x i, IsAlgebraic ℚ (Rs.ι x i))
  (carrier_algebraic : ∀ n hn o s u v, IsAlgebraic ℚ (((N n hn).carrier o).pass s u v))
  (reader_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).reader.proj x u v))
  (readerDual_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).readerDual.proj x u v))
  (coupons : ℕ) (couponWords : Fin coupons → Word × Word) (couponTable : Fin coupons → List ℕ → List ℕ → K')
  (table_algebraic : ∀ x, IsAlgebraic ℚ (e x)) (Aact : RangeActuals Rs)

/-- **The crossing of a rail from the left with a typed letter has the code form of the mirrored reader square of
the letter** (bending for the reverse orientation, 10.1–10.2, 14.1): with the names among the
letters `old` passing every local code by the blocks `tab` of a table, the rail `r` among them and its passages
self-adjoint in the colours, the matrix `B : [(r, l), (z, l)] → [(z, l), (r, ρ)]` with the self-adjoint strand blocks
`hA` of the letter `z`, `B((a', m'), (m, a)) = h_(m' m)(a', a)`, and the reader square of the orientation `z.2` of the
name of `z` at the gate of the rail. -/
theorem typedDatum_letterCodeMirror_of_squares (s : Letter → Equiv.Perm R) (hcons : ∀ n, s (n, false) = σ' n)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (old : ℕ → Prop)
    (tab : LocalCode R → Letter → ℕ → ℕ → ℕ → ℕ → ℂ) (num : ∀ c : EntranceCode, F₀.X c → ℕ)
    (hN : ∀ n (hn : n ∈ names), old n → ∀ (o : Bool) (c : LocalCode R) (j l : (localFamily (R := R) F₀).X c)
      (a b : Fin (dimOf n)),
      passageBlock (((N n hn).carrier o).pass c) j l a b = tab c (n, o) (num (LocalCode.forget c) j)
        (num (LocalCode.forget c) l) a b)
    (r : ℕ) (hr : r ∈ names) (hro : old r) (ro : Bool) (z : Letter) (hz : z.1 ∈ names) (l ρ : Equiv.Perm R)
    (B : Matrix (WordIdx (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
        reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        [(typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s z l),
         (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, ro) ρ)])
      (WordIdx (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
        reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        [(typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, ro) l),
         (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s z l)])
      ℂ)
    (hA : ℕ → ℕ → ℕ → ℕ → ℂ) (hB : ∀ a' m' m a'', B (a', (m', ())) (m, (a'', ())) = hA m' m a' a'')
    (hself : ∀ (i : Fin ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, ro) ρ))))
      (m : Fin ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, ro) l))))
      (a' a'' : Fin ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s z l)))),
      star (hA i m a' a'') = hA i m a'' a')
    (hherm : ∀ (x x' : (localFamily (R := R) F₀).X ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).inputs.letterSort
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s z l))))
      (m m₂ : Fin ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, ro) l)))),
      star (passageBlock (((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).letterCarrier ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, ro) l))).pass
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).inputs.letterSort ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s z l)))) x x' m m₂) =
      passageBlock (((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).letterCarrier ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, ro) l))).pass
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).inputs.letterSort ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s z l)))) x x' m₂ m)
    (hF : z.2 = false → ReaderSquareAt (N z.1 hz).reader
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, ro) l)))
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, ro) ρ)))
      (fun t => tab t (r, ro)) num hA)
    (hD : z.2 = true → ReaderSquareAt (N z.1 hz).readerDual
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, ro) l)))
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, ro) ρ)))
      (fun t => tab t (r, ro)) num hA) :
    (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).LetterCodeMirror
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s z l))
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, ro) l))
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, ro) ρ))
      B := by
  have hT : ReaderSquareAt (((N z.1 hz).typed (if z.2 then s z * l else l)).reader z.2)
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, ro) l)))
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).dim
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s (r, ro) ρ)))
      (fun t => tab (LocalCode.relabel l t) (r, ro)) num hA := by
    obtain ⟨n, o⟩ := z
    cases o
    · exact ((N n hz).readerSquareAt_typed l _ _ _ num hA hA).1 (hF rfl)
    · have hl : σ' n * (s (n, true) * l) = l := by
        have hm : s (n, true) = (s (n, false))⁻¹ := mate (n, false)
        rw [hm, hcons, ← mul_assoc, mul_inv_cancel, one_mul]
      have h := ((N n hz).readerSquareAt_typed (s (n, true) * l) _ _ _ num hA hA).2 (hD rfl)
      simp only [hl] at h
      exact h
  have hsq := typedDatum_letterReader_readerSquareAt σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic
    carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact s z
    hz l _ _ (fun t => tab (LocalCode.relabel l t) (r, ro)) num hA hT
  refine EvenDatumCore.letterCodeMirror_of_square _ _ _ B hA hB hself hherm fun x' m' i a' a'' => ?_
  refine (hsq x' m' i a' a'').trans (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m'' _ => ?_)
  exact congrArg (fun w => star w * _) (typedDatum_letterCarrier_block σ' s₀ N names_pos sort Rs full cross_algebraic
    ι_algebraic carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords couponTable
    table_algebraic Aact s hcons mate old tab num hN (r, ro) hr hro l _ x x' m'' m').symm

end TypedLetterCodeM

end SymPlGH.Record.Direct

/-! ## The forward reader squares of the keys -/

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
open scoped Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

set_option hygiene false in
local notation "𝐍" => (routeKeyData X R).names
set_option hygiene false in
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite

/-- **Every key has the reader square at the gates of the dual rails of both strands, in both orientations**: the carriers and the bank keys. -/
theorem routeKeyGateSquare_all (k : EntranceTableKey D period phasePeriod DL DR) (o s : Bool) :
    RouteKeyGateSquare X R k o s := by
  rcases k with ((tag | k) | k)
  · exact routeKeyGateSquare_tag X R tag o s
  · exact routeKeyGateSquare_bank X R _ (fun tag h => by cases h) o s
  · exact routeKeyGateSquare_bank X R _ (fun tag h => by cases h) o s

/-- **The reader square of a key at the gate of the forward rail of a strand**: the reader of
the orientation `o` of the labelled name of the key `k`, read at its local code, with the strand blocks of the letter
`(k, o)` in the table and the passage of the reading code through the forward rail of `s` read in the table. -/
def RouteKeyGateSquareF (k : EntranceTableKey D period phasePeriod DL DR) (o s : Bool) : Prop :=
  match o with
  | false => ReaderSquareAt (routeKeyLabelledName X k).reader q q
      (fun t => (routeLetters X).railTab s t ((routeTable X R).L.strand s, false))
      (fun c j => (routeLetters X).Ts.eZ c j)
      (fun i m a' a => (routeLetters X).K.complexEmbedding
        ((routeLetters X).pass s (tableLetterIndex D DL DR k, false) i m a' a))
  | true => ReaderSquareAt (routeKeyLabelledName X k).readerDual q q
      (fun t => (routeLetters X).railTab s t ((routeTable X R).L.strand s, false))
      (fun c j => (routeLetters X).Ts.eZ c j)
      (fun i m a' a => (routeLetters X).K.complexEmbedding
        ((routeLetters X).pass s (tableLetterIndex D DL DR k, true) i m a' a))

/-- **Every key has the reader square at the gates of the forward rails** (bending for the
reverse orientation), from its square at the gates of the dual rails: the strand blocks are self-adjoint and the
passages of the codes through the strands are unitary. -/
theorem routeKeyGateSquareF_all (k : EntranceTableKey D period phasePeriod DL DR) (o s : Bool) :
    RouteKeyGateSquareF X R k o s := by
  have h := routeKeyGateSquare_all X R k o s
  have hold : tableLetterIndex D DL DR k ∈ (routeLetters X).oldLetters :=
    ((routeLetters X).mem_oldLetters _).mpr ⟨k, rfl⟩
  have hself : ∀ (o' : Bool) (i m : Fin q) (a b : Fin ((routeLetters X).dim (tableLetterIndex D DL DR k))),
      star ((routeLetters X).K.complexEmbedding ((routeLetters X).pass s (tableLetterIndex D DL DR k, o') i m a b)) =
        (routeLetters X).K.complexEmbedding ((routeLetters X).pass s (tableLetterIndex D DL DR k, o') i m b a) :=
    fun o' i m a b => by
      rw [← (routeLetters X).star_emb, ((routeLetters X).magic s).selfAdjoint (tableLetterIndex D DL DR k, o') hold]
  cases o
  · exact readerSquareAt_forward_of_dual (qb := q) (routeKeyLabelledName X k).reader
      ((routeLetters X).localPassage s _) ((routeLetters X).localPassage_unitary s _) (fun c j => (routeLetters X).Ts.eZ c j)
      ((routeLetters X).Ts.eZ _) (fun _ => rfl)
      (fun t => (routeLetters X).railTab s t ((routeTable X R).L.strand s, true))
      (fun t => (routeLetters X).railTab s t ((routeTable X R).L.strand s, false))
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun i m a' a => (routeLetters X).K.complexEmbedding
        ((routeLetters X).pass s (tableLetterIndex D DL DR k, false) i m a' a)) (hself false) h
  · exact readerSquareAt_forward_of_dual (qb := q) (routeKeyLabelledName X k).readerDual
      ((routeLetters X).localPassage s _) ((routeLetters X).localPassage_unitary s _) (fun c j => (routeLetters X).Ts.eZ c j)
      ((routeLetters X).Ts.eZ _) (fun _ => rfl)
      (fun t => (routeLetters X).railTab s t ((routeTable X R).L.strand s, true))
      (fun t => (routeLetters X).railTab s t ((routeTable X R).L.strand s, false))
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun i m a' a => (routeLetters X).K.complexEmbedding
        ((routeLetters X).pass s (tableLetterIndex D DL DR k, true) i m a' a)) (hself true) h

/-! ## The reader square of the travelling letter at a crossing of a colour -/

section Crossing

variable (ex : List PlusKey)

set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K

/-- The input letters of a typed crossing from the right. -/
theorem plusCrossR_in (s c : Bool) (y : Letter) (hy : y.1 ∈ 𝐍) (h : PlusKey.cross s c true false y ∈ plusKeysAt X R ex)
    (ρ : Equiv.Perm 𝐕) :
    ((plusTD X R ex).couponWords ((plusTypedCouponsOf X R ex).num
      (.inl (plusKeyIdx X R ex (.cross s c true false y) h, ρ)))).1.map (plusTD X R ex).lo =
      [(plusTD X R ex).lo (typedLetter 𝐬 y ((𝐬 y)⁻¹ * ρ)),
        (plusTD X R ex).lo (typedLetter 𝐬 (colourAt X R s c) (𝐬 y * ((𝐬 y)⁻¹ * ρ)))] := by
  rw [plusTD_crossR_words X R ex s c y hy h ρ]
  rfl

/-- The output letters of a typed crossing from the right. -/
theorem plusCrossR_out (s c : Bool) (y : Letter) (hy : y.1 ∈ 𝐍) (h : PlusKey.cross s c true false y ∈ plusKeysAt X R ex)
    (ρ : Equiv.Perm 𝐕) :
    ((plusTD X R ex).couponWords ((plusTypedCouponsOf X R ex).num
      (.inl (plusKeyIdx X R ex (.cross s c true false y) h, ρ)))).2.map (plusTD X R ex).lo =
      [(plusTD X R ex).lo (typedLetter 𝐬 (colourAt X R s c) ((𝐬 y)⁻¹ * ρ)),
        (plusTD X R ex).lo (typedLetter 𝐬 y ((𝐬 y)⁻¹ * ρ))] := by
  rw [plusTD_crossR_words X R ex s c y hy h ρ]
  rfl

/-- The colour of a side and its dual have `q` coordinates at every lift of the typed datum. -/
theorem plusTD_dim_colour (s o : Bool) (μ : Equiv.Perm 𝐕) :
    (plusTD X R ex).dim ((plusTD X R ex).lo (typedLetter 𝐬 ((routeTable X R).L.strand s, o) μ)) = q :=
  (typedDatum_dim_typedLetter (fun n => 𝐬 (n, false))
    (routeNameSort X) (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X)
    (routeSort_full X) (routeFamily_cross_algebraic X) (routeResolution_algebraic X)
    (routeLabelled_carrier_algebraic X R) (routeLabelled_reader_algebraic X R)
    (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon 𝐕 (plusCore X R ex).coupons 𝐍))
    (fun c => typedCouponWords 𝐬 (plusCore X R ex).couponWords
      (typedCouponNumbering 𝐕 (plusCore X R ex).coupons 𝐍 c))
    (fun c => typedCouponTable (plusCore X R ex).couponTable
      (typedCouponNumbering 𝐕 (plusCore X R ex).coupons 𝐍 c))
    (plusCore X R ex).table_algebraic (routeActualsAt X) 𝐬
    ((routeTable X R).L.strand s, o) (routeStrand_names X R s).1 μ).trans ((routeTable X R).dim_strand s)

/-- **The colour of a side passes a code by the passage of the rail read in the table**. -/
theorem plusTD_colourBlock (s o : Bool) (μ : Equiv.Perm 𝐕) (t : VariantCode D DL DR C)
    (j p : (localFamily (R := 𝐕) (routeCodes X)).X t)
    (a b : Fin ((plusTD X R ex).dim ((plusTD X R ex).lo (typedLetter 𝐬 ((routeTable X R).L.strand s, o) μ)))) :
    passageBlock (((plusTD X R ex).letterCarrier ((plusTD X R ex).lo
        (typedLetter 𝐬 ((routeTable X R).L.strand s, o) μ))).pass t) j p a b =
      (routeLetters X).railTab s (LocalCode.relabel μ t) ((routeTable X R).L.strand s, o)
        ((routeLetters X).Ts.eZ (LocalCode.forget t) j) ((routeLetters X).Ts.eZ (LocalCode.forget t) p) a b := by
  obtain ⟨hAn, hAold⟩ := routeStrand_names X R s
  have hσr : ∀ w, 𝐬 ((routeTable X R).L.strand s, false) w = w := fun w => by
    rw [tablePerm_of_not_old X hAold false]
    rfl
  have hR := routeLabelledName_railIdentified X R _ hAn s (Or.inl rfl)
  exact typedDatum_letterCarrier_block (fun n => 𝐬 (n, false))
    (routeNameSort X) (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X)
    (routeSort_full X) (routeFamily_cross_algebraic X) (routeResolution_algebraic X)
    (routeLabelled_carrier_algebraic X R) (routeLabelled_reader_algebraic X R)
    (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon 𝐕 (plusCore X R ex).coupons 𝐍))
    (fun c => typedCouponWords 𝐬 (plusCore X R ex).couponWords
      (typedCouponNumbering 𝐕 (plusCore X R ex).coupons 𝐍 c))
    (fun c => typedCouponTable (plusCore X R ex).couponTable
      (typedCouponNumbering 𝐕 (plusCore X R ex).coupons 𝐍 c))
    (plusCore X R ex).table_algebraic (routeActualsAt X) 𝐬 (fun _ => rfl)
    (tablePerm_dual D DL DR C X.fixed X.finite) (· = (routeTable X R).L.strand s) ((routeLetters X).railTab s)
    (fun c j => (routeLetters X).Ts.eZ c j)
    (fun n hn hnr => by
      subst hnr
      exact (routeLetters X).railNameIdentified_both X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right
        X.conjK X.keep X.finite s (routeLabelledName X R _ hn) hσr hR _)
    ((routeTable X R).L.strand s, o) hAn rfl μ t j p a b

/-- **The passages of the colours are self-adjoint in the colours** (the passages of the codes through the strands
are unitary). -/
theorem plusTD_colourBlock_star (s o : Bool) (μ : Equiv.Perm 𝐕) (t : VariantCode D DL DR C)
    (j p : (localFamily (R := 𝐕) (routeCodes X)).X t)
    (a b : Fin ((plusTD X R ex).dim ((plusTD X R ex).lo (typedLetter 𝐬 ((routeTable X R).L.strand s, o) μ)))) :
    star (passageBlock (((plusTD X R ex).letterCarrier ((plusTD X R ex).lo
        (typedLetter 𝐬 ((routeTable X R).L.strand s, o) μ))).pass t) j p a b) =
      passageBlock (((plusTD X R ex).letterCarrier ((plusTD X R ex).lo
        (typedLetter 𝐬 ((routeTable X R).L.strand s, o) μ))).pass t) j p b a := by
  rw [plusTD_colourBlock X R ex s o μ t j p a b, plusTD_colourBlock X R ex s o μ t j p b a]
  have hu := (routeLetters X).localPassage_unitary s (LocalCode.relabel μ t)
  rw [LocalCode.forget_relabel] at hu
  have hd := plusTD_dim_colour X R ex s o μ
  cases o
  · exact hu.hermitian (Fin.cast hd a) ((routeLetters X).Ts.eZ (LocalCode.forget t) j)
      ((routeLetters X).Ts.eZ (LocalCode.forget t) p) (Fin.cast hd b)
  · exact hu.hermitian (Fin.cast hd b) ((routeLetters X).Ts.eZ (LocalCode.forget t) p)
      ((routeLetters X).Ts.eZ (LocalCode.forget t) j) (Fin.cast hd a)

/-- **The reader of the travelling letter passes a crossing of a colour** (Section 14.10: the name of a letter does not
change at a crossing): at every right lift `ρ`, the typed crossing `[x, A] → [A, x]` of the
colour `A` of the side `s`, or of its dual, from the right with an old letter `x` carries the code reader of `x` at the lift
`(s x)⁻¹ ρ` to the code reader of `x` passed through the colour at that lift. -/
theorem plusCross_letterCode (s c : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    (h : PlusKey.cross s c true false y ∈ plusKeysAt X R ex) (ρ : Equiv.Perm 𝐕) :
    (plusTD X R ex).LetterCode
      ((plusTD X R ex).lo (typedLetter 𝐬 y ((𝐬 y)⁻¹ * ρ)))
      ((plusTD X R ex).lo (typedLetter 𝐬 (colourAt X R s c) (𝐬 y * ((𝐬 y)⁻¹ * ρ))))
      ((plusTD X R ex).lo (typedLetter 𝐬 (colourAt X R s c) ((𝐬 y)⁻¹ * ρ)))
      ((plusTD X R ex).transportMatrix ((plusTypedCouponsOf X R ex).num
          (.inl (plusKeyIdx X R ex (.cross s c true false y) h, ρ)))
        (plusCrossR_in X R ex s c y (routeNames_old X R _ hy) h ρ)
        (plusCrossR_out X R ex s c y (routeNames_old X R _ hy) h ρ)) := by
  have hyn : y.1 ∈ 𝐍 := routeNames_old X R _ hy
  obtain ⟨hAn, hAold⟩ := routeStrand_names X R s
  have hσr : ∀ w, 𝐬 ((routeTable X R).L.strand s, false) w = w := fun w => by
    rw [tablePerm_of_not_old X hAold false]
    rfl
  have hR := routeLabelledName_railIdentified X R _ hAn s (Or.inl rfl)
  have hold' : y.1 ∈ (routeTable X R).oldLetters := hy
  have hk := (routeLetters X).index_keyOf hy
  have hrn : routeLabelledName X R _ hyn = (routeKeyLabelledName X ((routeLetters X).keyOf y.1)).cast
      (routeName_dim_key X R hold')
      ((tablePerm_index_routeKey X _).symm.trans
        (congrArg (fun m => 𝐬 (m, false)) ((routeLetters X).index_keyOf hy)))
      (routeNameSort_old X hold').symm := by
    unfold routeLabelledName
    rw [dite_eq_left hold']
  have hy' : y = (tableLetterIndex D DL DR ((routeLetters X).keyOf y.1), y.2) := Prod.ext hk.symm rfl
  cases c
  · have hkz := routeKeyGateSquareF_all X R ((routeLetters X).keyOf y.1) y.2 s
    refine typedDatum_letterCode_of_squaresF (fun n => 𝐬 (n, false))
      (routeNameSort X) (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X)
      (routeSort_full X) (routeFamily_cross_algebraic X) (routeResolution_algebraic X)
      (routeLabelled_carrier_algebraic X R) (routeLabelled_reader_algebraic X R)
      (routeLabelled_readerDual_algebraic X R)
      (Fintype.card (TypedCoupon 𝐕 (plusCore X R ex).coupons 𝐍))
      (fun c => typedCouponWords 𝐬 (plusCore X R ex).couponWords
        (typedCouponNumbering 𝐕 (plusCore X R ex).coupons 𝐍 c))
      (fun c => typedCouponTable (plusCore X R ex).couponTable
        (typedCouponNumbering 𝐕 (plusCore X R ex).coupons 𝐍 c))
      (plusCore X R ex).table_algebraic (routeActualsAt X) 𝐬 (fun _ => rfl)
      (tablePerm_dual D DL DR C X.fixed X.finite) (· = (routeTable X R).L.strand s) ((routeLetters X).railTab s)
      (fun c j => (routeLetters X).Ts.eZ c j)
      (fun n hn hnr => by
        subst hnr
        exact (routeLetters X).railNameIdentified_both X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right
          X.conjK X.keep X.finite s (routeLabelledName X R _ hn) hσr hR _)
      ((routeTable X R).L.strand s) hAn rfl y hyn ((𝐬 y)⁻¹ * ρ) (𝐬 y * ((𝐬 y)⁻¹ * ρ)) _
      (fun i m a' a => (routeLetters X).K.complexEmbedding ((routeLetters X).pass s
        (tableLetterIndex D DL DR ((routeLetters X).keyOf y.1), y.2) i m a' a))
      (fun m a' a'' i => ?_) (fun ho => ?_) (fun ho => ?_)
    · refine (transportMatrix_apply _ _ _ _ _ _).trans ?_
      exact ((congrArg (routeLetters X).K.complexEmbedding (plusTD_cross_table X R ex _ h ρ _ _)).trans
        (plusCrossR_entry X R ex s _ y hy h m a' a'' i)).trans
        (congrArg (fun z => (routeLetters X).K.complexEmbedding ((routeLetters X).pass s z i m a' a'')) hy')
    · rw [hrn]
      refine ((routeKeyLabelledName X _).readerSquareAt_cast _ _ _ _ _ _ _ _).1
        (readerSquareAt_congr_dims (plusTD_dim_colour X R ex s _ _) (plusTD_dim_colour X R ex s _ _) ?_)
      revert hkz
      rw [ho]
      exact id
    · rw [hrn]
      refine ((routeKeyLabelledName X _).readerSquareAt_cast _ _ _ _ _ _ _ _).2
        (readerSquareAt_congr_dims (plusTD_dim_colour X R ex s _ _) (plusTD_dim_colour X R ex s _ _) ?_)
      revert hkz
      rw [ho]
      exact id
  · have hkz := routeKeyGateSquare_all X R ((routeLetters X).keyOf y.1) y.2 s
    refine typedDatum_letterCode_of_squares (fun n => 𝐬 (n, false))
      (routeNameSort X) (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X)
      (routeSort_full X) (routeFamily_cross_algebraic X) (routeResolution_algebraic X)
      (routeLabelled_carrier_algebraic X R) (routeLabelled_reader_algebraic X R)
      (routeLabelled_readerDual_algebraic X R)
      (Fintype.card (TypedCoupon 𝐕 (plusCore X R ex).coupons 𝐍))
      (fun c => typedCouponWords 𝐬 (plusCore X R ex).couponWords
        (typedCouponNumbering 𝐕 (plusCore X R ex).coupons 𝐍 c))
      (fun c => typedCouponTable (plusCore X R ex).couponTable
        (typedCouponNumbering 𝐕 (plusCore X R ex).coupons 𝐍 c))
      (plusCore X R ex).table_algebraic (routeActualsAt X) 𝐬 (fun _ => rfl)
      (tablePerm_dual D DL DR C X.fixed X.finite) (· = (routeTable X R).L.strand s) ((routeLetters X).railTab s)
      (fun c j => (routeLetters X).Ts.eZ c j)
      (fun n hn hnr => by
        subst hnr
        exact (routeLetters X).railNameIdentified_both X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right
          X.conjK X.keep X.finite s (routeLabelledName X R _ hn) hσr hR _)
      ((routeTable X R).L.strand s) hAn rfl y hyn ((𝐬 y)⁻¹ * ρ) (𝐬 y * ((𝐬 y)⁻¹ * ρ)) _
      (fun i m a' a => (routeLetters X).K.complexEmbedding ((routeLetters X).pass s
        (tableLetterIndex D DL DR ((routeLetters X).keyOf y.1), y.2) i m a' a))
      (fun m a' a'' i => ?_) (fun ho => ?_) (fun ho => ?_)
    · refine (transportMatrix_apply _ _ _ _ _ _).trans ?_
      exact ((congrArg (routeLetters X).K.complexEmbedding (plusTD_cross_table X R ex _ h ρ _ _)).trans
        (plusCrossR_entry X R ex s _ y hy h m a' a'' i)).trans
        (congrArg (fun z => (routeLetters X).K.complexEmbedding ((routeLetters X).pass s z i m a' a'')) hy')
    · rw [hrn]
      refine ((routeKeyLabelledName X _).readerSquareAt_cast _ _ _ _ _ _ _ _).1
        (readerSquareAt_congr_dims (plusTD_dim_colour X R ex s _ _) (plusTD_dim_colour X R ex s _ _) ?_)
      revert hkz
      rw [ho]
      exact id
    · rw [hrn]
      refine ((routeKeyLabelledName X _).readerSquareAt_cast _ _ _ _ _ _ _ _).2
        (readerSquareAt_congr_dims (plusTD_dim_colour X R ex s _ _) (plusTD_dim_colour X R ex s _ _) ?_)
      revert hkz
      rw [ho]
      exact id


/-- The input letters of a typed crossing from the left. -/
theorem plusCrossL_in (s c : Bool) (y : Letter) (hy : y.1 ∈ 𝐍) (h : PlusKey.cross s c false false y ∈ plusKeysAt X R ex)
    (ρ : Equiv.Perm 𝐕) :
    ((plusTD X R ex).couponWords ((plusTypedCouponsOf X R ex).num
      (.inl (plusKeyIdx X R ex (.cross s c false false y) h, ρ)))).1.map (plusTD X R ex).lo =
      [(plusTD X R ex).lo (typedLetter 𝐬 (colourAt X R s c) ((𝐬 y)⁻¹ * ρ)),
        (plusTD X R ex).lo (typedLetter 𝐬 y ((𝐬 y)⁻¹ * ρ))] := by
  rw [plusTD_crossL_words X R ex s c y hy h ρ]
  rfl

/-- The output letters of a typed crossing from the left. -/
theorem plusCrossL_out (s c : Bool) (y : Letter) (hy : y.1 ∈ 𝐍) (h : PlusKey.cross s c false false y ∈ plusKeysAt X R ex)
    (ρ : Equiv.Perm 𝐕) :
    ((plusTD X R ex).couponWords ((plusTypedCouponsOf X R ex).num
      (.inl (plusKeyIdx X R ex (.cross s c false false y) h, ρ)))).2.map (plusTD X R ex).lo =
      [(plusTD X R ex).lo (typedLetter 𝐬 y ((𝐬 y)⁻¹ * ρ)),
        (plusTD X R ex).lo (typedLetter 𝐬 (colourAt X R s c) (𝐬 y * ((𝐬 y)⁻¹ * ρ)))] := by
  rw [plusTD_crossL_words X R ex s c y hy h ρ]
  rfl

/-- **The reader of the travelling letter passes a crossing of a colour from the left** (Section 14.10: the name of a
letter does not change at a crossing; bending for the reverse orientation): at every right lift `ρ`, the
typed crossing `[A, x] → [x, A]` of the colour of the side `s`, or of its dual, from the left with an old letter `x`
carries the code reader of `x` at `(s x)⁻¹ ρ`, passed through the input colour, to the code reader of `x`. -/
theorem plusCrossL_letterCodeMirror (s c : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    (h : PlusKey.cross s c false false y ∈ plusKeysAt X R ex) (ρ : Equiv.Perm 𝐕) :
    (plusTD X R ex).LetterCodeMirror
      ((plusTD X R ex).lo (typedLetter 𝐬 y ((𝐬 y)⁻¹ * ρ)))
      ((plusTD X R ex).lo (typedLetter 𝐬 (colourAt X R s c) ((𝐬 y)⁻¹ * ρ)))
      ((plusTD X R ex).lo (typedLetter 𝐬 (colourAt X R s c) (𝐬 y * ((𝐬 y)⁻¹ * ρ))))
      ((plusTD X R ex).couponMatrixAt ((plusTypedCouponsOf X R ex).num
          (.inl (plusKeyIdx X R ex (.cross s c false false y) h, ρ)))
        (plusCrossL_in X R ex s c y (routeNames_old X R _ hy) h ρ)
        (plusCrossL_out X R ex s c y (routeNames_old X R _ hy) h ρ)) := by
  have hyn : y.1 ∈ 𝐍 := routeNames_old X R _ hy
  obtain ⟨hAn, hAold⟩ := routeStrand_names X R s
  have hσr : ∀ w, 𝐬 ((routeTable X R).L.strand s, false) w = w := fun w => by
    rw [tablePerm_of_not_old X hAold false]
    rfl
  have hR := routeLabelledName_railIdentified X R _ hAn s (Or.inl rfl)
  have hold' : y.1 ∈ (routeTable X R).oldLetters := hy
  have hk := (routeLetters X).index_keyOf hy
  have hrn : routeLabelledName X R _ hyn = (routeKeyLabelledName X ((routeLetters X).keyOf y.1)).cast
      (routeName_dim_key X R hold')
      ((tablePerm_index_routeKey X _).symm.trans
        (congrArg (fun m => 𝐬 (m, false)) ((routeLetters X).index_keyOf hy)))
      (routeNameSort_old X hold').symm := by
    unfold routeLabelledName
    rw [dite_eq_left hold']
  have hy' : y = (tableLetterIndex D DL DR ((routeLetters X).keyOf y.1), y.2) := Prod.ext hk.symm rfl
  have hR' : PlusKey.cross s c true false y ∈ plusKeysAt X R ex := cross_mem_plusKeys _ _ _ s c true false hyn
  have hold : (tableLetterIndex D DL DR ((routeLetters X).keyOf y.1), y.2).1 ∈ (routeLetters X).oldLetters := by
    rw [show (tableLetterIndex D DL DR ((routeLetters X).keyOf y.1), y.2).1 = y.1 from hk]
    exact hy
  have hself : ∀ (i m a' a'' : ℕ), star ((routeLetters X).K.complexEmbedding ((routeLetters X).pass s
      (tableLetterIndex D DL DR ((routeLetters X).keyOf y.1), y.2) i m a' a'')) =
      (routeLetters X).K.complexEmbedding ((routeLetters X).pass s
        (tableLetterIndex D DL DR ((routeLetters X).keyOf y.1), y.2) i m a'' a') := fun i m a' a'' => by
    rw [← (routeLetters X).star_emb, ((routeLetters X).magic s).selfAdjoint _ hold]
  have hentry : ∀ (a' m' m a'' : ℕ), (routeLetters X).K.complexEmbedding ((plusTD X R ex).couponTable
      ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex (.cross s c false false y) h, ρ))) [a', m'] [m, a'']) =
      (routeLetters X).K.complexEmbedding ((routeLetters X).pass s
        (tableLetterIndex D DL DR ((routeLetters X).keyOf y.1), y.2) m' m a' a'') := fun a' m' m a'' => by
    rw [plusTD_cross_table, plusCrossL_entry X R ex s c y hy h hR', plusCrossR_entry X R ex s c y hy hR', ← hy', ← (routeLetters X).star_emb, ((routeLetters X).magic s).selfAdjoint y hy]
  cases c
  · have hkz := routeKeyGateSquareF_all X R ((routeLetters X).keyOf y.1) y.2 s
    refine typedDatum_letterCodeMirror_of_squares (fun n => 𝐬 (n, false))
      (routeNameSort X) (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X)
      (routeSort_full X) (routeFamily_cross_algebraic X) (routeResolution_algebraic X)
      (routeLabelled_carrier_algebraic X R) (routeLabelled_reader_algebraic X R)
      (routeLabelled_readerDual_algebraic X R)
      (Fintype.card (TypedCoupon 𝐕 (plusCore X R ex).coupons 𝐍))
      (fun c => typedCouponWords 𝐬 (plusCore X R ex).couponWords
        (typedCouponNumbering 𝐕 (plusCore X R ex).coupons 𝐍 c))
      (fun c => typedCouponTable (plusCore X R ex).couponTable
        (typedCouponNumbering 𝐕 (plusCore X R ex).coupons 𝐍 c))
      (plusCore X R ex).table_algebraic (routeActualsAt X) 𝐬 (fun _ => rfl)
      (tablePerm_dual D DL DR C X.fixed X.finite) (· = (routeTable X R).L.strand s) ((routeLetters X).railTab s)
      (fun c j => (routeLetters X).Ts.eZ c j)
      (fun n hn hnr => by
        subst hnr
        exact (routeLetters X).railNameIdentified_both X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right
          X.conjK X.keep X.finite s (routeLabelledName X R _ hn) hσr hR _)
      ((routeTable X R).L.strand s) hAn rfl false y hyn ((𝐬 y)⁻¹ * ρ) (𝐬 y * ((𝐬 y)⁻¹ * ρ)) _
      (fun i m a' a => (routeLetters X).K.complexEmbedding ((routeLetters X).pass s
        (tableLetterIndex D DL DR ((routeLetters X).keyOf y.1), y.2) i m a' a))
      (fun a' m' m a'' => ?_) (fun i m a' a'' => hself i m a' a'')
      (fun x x' m m₂ => plusTD_colourBlock_star X R ex s false _ _ x x' m m₂) (fun ho => ?_) (fun ho => ?_)
    · exact (EvenDatumCore.couponMatrixAt_apply _ _ _ _ _).trans (hentry a' m' m a'')
    · rw [hrn]
      refine ((routeKeyLabelledName X _).readerSquareAt_cast _ _ _ _ _ _ _ _).1
        (readerSquareAt_congr_dims (plusTD_dim_colour X R ex s _ _) (plusTD_dim_colour X R ex s _ _) ?_)
      revert hkz
      rw [ho]
      exact id
    · rw [hrn]
      refine ((routeKeyLabelledName X _).readerSquareAt_cast _ _ _ _ _ _ _ _).2
        (readerSquareAt_congr_dims (plusTD_dim_colour X R ex s _ _) (plusTD_dim_colour X R ex s _ _) ?_)
      revert hkz
      rw [ho]
      exact id
  · have hkz := routeKeyGateSquare_all X R ((routeLetters X).keyOf y.1) y.2 s
    refine typedDatum_letterCodeMirror_of_squares (fun n => 𝐬 (n, false))
      (routeNameSort X) (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X)
      (routeSort_full X) (routeFamily_cross_algebraic X) (routeResolution_algebraic X)
      (routeLabelled_carrier_algebraic X R) (routeLabelled_reader_algebraic X R)
      (routeLabelled_readerDual_algebraic X R)
      (Fintype.card (TypedCoupon 𝐕 (plusCore X R ex).coupons 𝐍))
      (fun c => typedCouponWords 𝐬 (plusCore X R ex).couponWords
        (typedCouponNumbering 𝐕 (plusCore X R ex).coupons 𝐍 c))
      (fun c => typedCouponTable (plusCore X R ex).couponTable
        (typedCouponNumbering 𝐕 (plusCore X R ex).coupons 𝐍 c))
      (plusCore X R ex).table_algebraic (routeActualsAt X) 𝐬 (fun _ => rfl)
      (tablePerm_dual D DL DR C X.fixed X.finite) (· = (routeTable X R).L.strand s) ((routeLetters X).railTab s)
      (fun c j => (routeLetters X).Ts.eZ c j)
      (fun n hn hnr => by
        subst hnr
        exact (routeLetters X).railNameIdentified_both X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right
          X.conjK X.keep X.finite s (routeLabelledName X R _ hn) hσr hR _)
      ((routeTable X R).L.strand s) hAn rfl true y hyn ((𝐬 y)⁻¹ * ρ) (𝐬 y * ((𝐬 y)⁻¹ * ρ)) _
      (fun i m a' a => (routeLetters X).K.complexEmbedding ((routeLetters X).pass s
        (tableLetterIndex D DL DR ((routeLetters X).keyOf y.1), y.2) i m a' a))
      (fun a' m' m a'' => ?_) (fun i m a' a'' => hself i m a' a'')
      (fun x x' m m₂ => plusTD_colourBlock_star X R ex s true _ _ x x' m m₂) (fun ho => ?_) (fun ho => ?_)
    · exact (EvenDatumCore.couponMatrixAt_apply _ _ _ _ _).trans (hentry a' m' m a'')
    · rw [hrn]
      refine ((routeKeyLabelledName X _).readerSquareAt_cast _ _ _ _ _ _ _ _).1
        (readerSquareAt_congr_dims (plusTD_dim_colour X R ex s _ _) (plusTD_dim_colour X R ex s _ _) ?_)
      revert hkz
      rw [ho]
      exact id
    · rw [hrn]
      refine ((routeKeyLabelledName X _).readerSquareAt_cast _ _ _ _ _ _ _ _).2
        (readerSquareAt_congr_dims (plusTD_dim_colour X R ex s _ _) (plusTD_dim_colour X R ex s _ _) ?_)
      revert hkz
      rw [ho]
      exact id

/-- **A crossing of a colour keeps the selected parts away from the colour after it** (Section 14.10): at every right lift, the typed crossing `[x, A] → [A, x]` of the colour of a side from the right with an
old letter (or of its dual) has the clause `CouponSwapSkipAt` at its output colour, its port `0`. -/
theorem plusCross_swapSkip (s c : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    (h : PlusKey.cross s c true false y ∈ plusKeysAt X R ex) (ρ : Equiv.Perm 𝐕) :
    CouponSwapSkipAt (plusTD_laws X R ex) ((plusTD X R ex).tableCoupon 𝐟 𝐜 ((plusTypedCouponsOf X R ex).num
        (.inl (plusKeyIdx X R ex (.cross s c true false y) h, ρ))))
      ((plusTD X R ex).lo (typedLetter 𝐬 (colourAt X R s c) ((𝐬 y)⁻¹ * ρ))) 0 := by
  have hAn := (routeStrand_names X R s).1
  refine (plusTD X R ex).couponSwapSkipAt_transport_of_code (plusTD_rangeSection X R ex) (routeLetters X).conj_emb
    (plusTD_laws X R ex) _ _ _ _ (plusCrossR_in X R ex s c y (routeNames_old X R _ hy) h ρ)
    (plusCrossR_out X R ex s c y (routeNames_old X R _ hy) h ρ) ?_
    (plusTD_codeNatural_crossR X R ex s c y hy h ρ) (plusCross_letterCode X R ex s c y hy h ρ)
  rw [readerCount_typedLetter (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 𝐬
      (fun a => ((plusCore X R ex).datum 𝐟 𝐜).readerCount a) (plusTD_readerCount_lifted X R ex 𝐟 𝐜 𝐬) hAn,
    readerCount_typedLetter (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 𝐬
      (fun a => ((plusCore X R ex).datum 𝐟 𝐜).readerCount a) (plusTD_readerCount_lifted X R ex 𝐟 𝐜 𝐬) hAn]

end Crossing

/-! ## The crossing entries keep the selected parts off the colours -/

section CrossKeeps

variable (ex : List PlusKey)

set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X) (plusCore X R ex)

/-- **The letters a crossing of the table passes**: old letters and the colours. -/
abbrev CrossGuard (a : Letter) : Prop :=
  a.1 ∈ (routeLetters X).oldLetters ∨ a.1 = (routeTable X R).L.strand false ∨ a.1 = (routeTable X R).L.strand true

/-- **A crossing coupon of the expansion**: the crossing of a colour or of its dual, from either side, with an old
letter or a colour. -/
def PlusCrossCoupon (k : Fin (plusRD X R ex).signature.coupons) : Prop :=
  ∃ (s c dir : Bool) (y : Letter) (h : PlusKey.cross s c dir false y ∈ plusKeysAt X R ex),
    k = keyCoupon X R ex _ h ∧ CrossGuard X R y

theorem couponsIn_crossOneR (s c : Bool) {y : Letter} (hy : CrossGuard X R y)
    {e : OExpr (plusRD X R ex).signature [plusLo X R ex y, plusLo X R ex (colourAt X R s c)]
      [plusLo X R ex (colourAt X R s c), plusLo X R ex y]} (he : crossOneR X R ex s c false y = some e) :
    couponsIn (PlusCrossCoupon X R ex) e := by
  unfold crossOneR at he
  split_ifs at he with h
  obtain rfl := Option.some.inj he
  rw [couponsIn_castSource, couponsIn_castTarget]
  unfold keyExpr
  rw [couponsIn_castTarget, couponsIn_castSource]
  exact ⟨s, c, true, y, h, rfl, hy⟩

theorem couponsIn_crossOneL (s c : Bool) {y : Letter} (hy : CrossGuard X R y)
    {e : OExpr (plusRD X R ex).signature [plusLo X R ex (colourAt X R s c), plusLo X R ex y]
      [plusLo X R ex y, plusLo X R ex (colourAt X R s c)]} (he : crossOneL X R ex s c false y = some e) :
    couponsIn (PlusCrossCoupon X R ex) e := by
  unfold crossOneL at he
  split_ifs at he with h
  obtain rfl := Option.some.inj he
  rw [couponsIn_castSource, couponsIn_castTarget]
  unfold keyExpr
  rw [couponsIn_castTarget, couponsIn_castSource]
  exact ⟨s, c, false, y, h, rfl, hy⟩

theorem couponsIn_crossWordR (s c : Bool) : ∀ (Y : Word), (∀ a ∈ Y, CrossGuard X R a) →
    ∀ e, crossWordR X R ex s c false Y = some e → couponsIn (PlusCrossCoupon X R ex) e
  | [], _, e, he => by
      obtain rfl := Option.some.inj he
      rw [couponsIn_castSource]
      trivial
  | y :: Y, hY, e, he => by
      obtain ⟨e₁, he₁, rest⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨e₂, he₂, rfl⟩ := Option.map_eq_some_iff.mp rest
      rw [couponsIn_castSource, couponsIn_castTarget]
      refine ⟨⟨trivial, couponsIn_crossWordR s c Y (fun a ha => hY a (List.mem_cons_of_mem _ ha)) e₂ he₂⟩, ?_⟩
      rw [couponsIn_castSource]
      exact ⟨couponsIn_crossOneR X R ex s c (hY y List.mem_cons_self) he₁, trivial⟩

theorem couponsIn_crossWordL (s c : Bool) : ∀ (Y : Word), (∀ a ∈ Y, CrossGuard X R a) →
    ∀ e, crossWordL X R ex s c false Y = some e → couponsIn (PlusCrossCoupon X R ex) e
  | [], _, e, he => by
      obtain rfl := Option.some.inj he
      rw [couponsIn_castTarget]
      trivial
  | y :: Y, hY, e, he => by
      obtain ⟨e₁, he₁, rest⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨e₂, he₂, rfl⟩ := Option.map_eq_some_iff.mp rest
      rw [couponsIn_castSource, couponsIn_castTarget]
      refine ⟨⟨couponsIn_crossOneL X R ex s c (hY y List.mem_cons_self) he₁, trivial⟩, ?_⟩
      rw [couponsIn_castSource]
      exact ⟨trivial, couponsIn_crossWordL s c Y (fun a ha => hY a (List.mem_cons_of_mem _ ha)) e₂ he₂⟩

theorem couponsIn_plusTableX (s c dir : Bool) {u v : Word}
    (hu : ∀ a ∈ (if dir then u.dropLast else u.tail), CrossGuard X R a)
    {e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))}
    (he : plusTableX X R ex (crossLabel s c dir false) u v = some e) : couponsIn (PlusCrossCoupon X R ex) e := by
  unfold plusTableX at he
  rw [crossDecode_label] at he
  cases dir
  · simp only [Bool.false_eq_true, ↓reduceIte] at he
    split_ifs at he with h
    obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
    rw [couponsIn_castSource, couponsIn_castTarget]
    exact couponsIn_crossWordL X R ex s c u.tail hu e' he'
  · simp only [↓reduceIte] at he
    split_ifs at he with h
    obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
    rw [couponsIn_castSource, couponsIn_castTarget]
    exact couponsIn_crossWordR X R ex s c u.dropLast hu e' he'

/-- **Every coupon of an entry of the table of the crossings is a crossing coupon**: a read crossing is the crossing
of the colour with the word, then a bounded read. -/
theorem couponsIn_crossTable {u v : Word}
    {e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))}
    (he : crossTable X R ex u v = some e) : couponsIn (PlusCrossCoupon X R ex) e := by
  obtain ⟨s, Y, rfl, rfl, hY, e', he', hee⟩ := crossTable_shape X R ex he
  obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he'
  have h0 : couponsIn (PlusCrossCoupon X R ex) e₀ :=
    couponsIn_crossWordR X R ex s false Y (fun a ha => Or.inl (hY a ha)) e₀ he₀
  rw [eq_of_heq hee]
  exact ⟨h0, ⟨trivial, trivial⟩, trivial⟩

variable (sm : Fin (plusTDatum X R ex).letters → Bool)
  (couponOut : Fin (plusTDatum X R ex).signature.coupons → (plusTDatum X R ex).Perms →
    SelWord (plusTDatum X R ex) → SelWord (plusTDatum X R ex))

/-- **The typed crossing coupons keep the selected parts off the colours** (Section 14.10):
when the colours are summed and the output selected words keep the slot of the travelling letter (from port `0` to
port `1` from the right, from port `1` to port `0` from the left), every typed coupon of a crossing coupon keeps the
selected parts off the summed letters at every consistent label. -/
theorem plusCross_selMapS
    (hsm : ∀ (s o : Bool) (μ : Equiv.Perm 𝐕),
      sm ((plusTD X R ex).lo (typedLetter 𝐬 ((routeTable X R).L.strand s, o) μ)) = true)
    (hposR : ∀ (s c : Bool) (y : Letter), y.1 ∈ (routeLetters X).oldLetters →
      ∀ (h : PlusKey.cross s c true false y ∈ plusKeysAt X R ex) (ρ : Equiv.Perm 𝐕) (g : (plusTDatum X R ex).Perms)
        (su : SelWord (plusTDatum X R ex)),
        su.letters = (plusTDatum X R ex).signature.input ((plusTD X R ex).tableCoupon 𝐟 𝐜
          ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex (.cross s c true false y) h, ρ)))) →
        (plusTDatum X R ex).posOf (couponOut ((plusTD X R ex).tableCoupon 𝐟 𝐜
          ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex (.cross s c true false y) h, ρ)))) g su) 1 =
          (plusTDatum X R ex).posOf su 0)
    (hposL : ∀ (s c : Bool) (y : Letter), y.1 ∈ (routeLetters X).oldLetters →
      ∀ (h : PlusKey.cross s c false false y ∈ plusKeysAt X R ex) (ρ : Equiv.Perm 𝐕) (g : (plusTDatum X R ex).Perms)
        (su : SelWord (plusTDatum X R ex)),
        su.letters = (plusTDatum X R ex).signature.input ((plusTD X R ex).tableCoupon 𝐟 𝐜
          ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex (.cross s c false false y) h, ρ)))) →
        (plusTDatum X R ex).posOf (couponOut ((plusTD X R ex).tableCoupon 𝐟 𝐜
          ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex (.cross s c false false y) h, ρ)))) g su) 0 =
          (plusTDatum X R ex).posOf su 1)
    (I : (𝐓𝐋𝐔).CouponImage (routeMat (plusCore X R ex) 𝐟 𝐜))
    (hI : I.coupon = routeTypedCoupon (f := 𝐟) (conj := 𝐜) (plusTypedCouponsOf X R ex))
    (ρ : Equiv.Perm 𝐕) (k : Fin (plusRD X R ex).signature.coupons) (hk : PlusCrossCoupon X R ex k)
    (g : (plusTDatum X R ex).Perms) (su : SelWord (plusTDatum X R ex))
    (hsu : su.letters = (plusTDatum X R ex).signature.input (I.coupon ρ k))
    (hcn : (plusTDatum X R ex).ConsistentNode (plusTD_laws X R ex)
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k)) g) :
    SelMapS (plusTD_laws X R ex) sm ((plusTDatum X R ex).unitOf (plusTD_laws X R ex)
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k)) g) ((plusTDatum X R ex).posOf su)
      ((plusTDatum X R ex).posOf (couponOut (I.coupon ρ k) g su)) := by
  obtain ⟨s, c, dir, y, h, rfl, hy⟩ := hk
  rw [hI] at hsu hcn ⊢
  unfold keyCoupon at hsu hcn ⊢
  rw [routeTypedCoupon_table] at hsu hcn ⊢
  have hyn : y.1 ∈ 𝐍 := by
    rcases hy with hy | hy | hy
    · exact routeNames_old X R _ hy
    · rw [hy]; exact (routeStrand_names X R false).1
    · rw [hy]; exact (routeStrand_names X R true).1
  rcases hy with hold | hcol
  · cases dir
    · exact (plusTD X R ex).selMapS_tableCoupon_swapMirror (plusTD_rangeSection X R ex) (routeLetters X).conj_emb
        (plusTD_laws X R ex) sm _ _ _ _ (plusCrossL_in X R ex s c y hyn h ρ) (plusCrossL_out X R ex s c y hyn h ρ)
        (plusTD_codeNatural_crossL X R ex s c y hold h (cross_mem_plusKeys _ _ _ s c true false hyn) ρ)
        (plusCrossL_letterCodeMirror X R ex s c y hold h ρ) (hsm s c _) g hcn _ _ (hposL s c y hold h ρ g su hsu)
    · exact (plusTD X R ex).selMapS_tableCoupon_swap (plusTD_rangeSection X R ex) (routeLetters X).conj_emb
        (plusTD_laws X R ex) sm _ _ _ _ (plusCrossR_in X R ex s c y hyn h ρ) (plusCrossR_out X R ex s c y hyn h ρ)
        (plusTD_codeNatural_crossR X R ex s c y hold h ρ)
        (plusCross_letterCode X R ex s c y hold h ρ) (hsm s c _) g hcn _ _ (hposR s c y hold h ρ g su hsu)
  · obtain ⟨s', hs'⟩ : ∃ s' : Bool, y.1 = (routeTable X R).L.strand s' := by
      rcases hcol with hc | hc
      · exact ⟨false, hc⟩
      · exact ⟨true, hc⟩
    have hy' : y = ((routeTable X R).L.strand s', y.2) := Prod.ext hs' rfl
    refine selMapS_of_summedOut (fun a ha => ?_) _ _ _
    rw [EvenDatumCore.tableCoupon_output] at ha
    cases dir
    · rw [plusCrossL_out X R ex s c y hyn h ρ] at ha
      rcases List.mem_pair.mp ha with rfl | rfl
      · rw [hy']; exact hsm s' y.2 _
      · exact hsm s c _
    · rw [plusCrossR_out X R ex s c y hyn h ρ] at ha
      rcases List.mem_pair.mp ha with rfl | rfl
      · exact hsm s c _
      · rw [hy']; exact hsm s' y.2 _

/-- **The crossing entries of the table keep the selected parts off the colours at every lift** (Section 14.10): when the colours are summed, every coupon carries the positions off them, and the
output selected words of the typed crossings keep the slot of the travelling letter, the typed image of every entry of
the table of the crossings keeps the selected parts off the summed letters. -/
theorem plusCrossTable_keepsSelS
    (couponLetters : ∀ k g (su : SelWord (plusTDatum X R ex)), su.letters = (plusTDatum X R ex).signature.input k →
      (couponOut k g su).letters = (plusTDatum X R ex).signature.output k)
    (hk : CouponFlowS sm couponOut)
    (hsm : ∀ (s o : Bool) (μ : Equiv.Perm 𝐕),
      sm ((plusTD X R ex).lo (typedLetter 𝐬 ((routeTable X R).L.strand s, o) μ)) = true)
    (hposR : ∀ (s c : Bool) (y : Letter), y.1 ∈ (routeLetters X).oldLetters →
      ∀ (h : PlusKey.cross s c true false y ∈ plusKeysAt X R ex) (ρ : Equiv.Perm 𝐕) (g : (plusTDatum X R ex).Perms)
        (su : SelWord (plusTDatum X R ex)),
        su.letters = (plusTDatum X R ex).signature.input ((plusTD X R ex).tableCoupon 𝐟 𝐜
          ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex (.cross s c true false y) h, ρ)))) →
        (plusTDatum X R ex).posOf (couponOut ((plusTD X R ex).tableCoupon 𝐟 𝐜
          ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex (.cross s c true false y) h, ρ)))) g su) 1 =
          (plusTDatum X R ex).posOf su 0)
    (hposL : ∀ (s c : Bool) (y : Letter), y.1 ∈ (routeLetters X).oldLetters →
      ∀ (h : PlusKey.cross s c false false y ∈ plusKeysAt X R ex) (ρ : Equiv.Perm 𝐕) (g : (plusTDatum X R ex).Perms)
        (su : SelWord (plusTDatum X R ex)),
        su.letters = (plusTDatum X R ex).signature.input ((plusTD X R ex).tableCoupon 𝐟 𝐜
          ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex (.cross s c false false y) h, ρ)))) →
        (plusTDatum X R ex).posOf (couponOut ((plusTD X R ex).tableCoupon 𝐟 𝐜
          ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex (.cross s c false false y) h, ρ)))) g su) 0 =
          (plusTDatum X R ex).posOf su 1)
    (I : (𝐓𝐋𝐔).CouponImage (routeMat (plusCore X R ex) 𝐟 𝐜))
    (hI : I.coupon = routeTypedCoupon (f := 𝐟) (conj := 𝐜) (plusTypedCouponsOf X R ex))
    {u v : Word} {e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))}
    (he : crossTable X R ex u v = some e) (ρ : Equiv.Perm 𝐕) (h : Expr.Untwisted (𝐓𝐋𝐔).σ e) :
    KeepsSelS (plusTD_laws X R ex) sm couponOut (LiftedLetters.typedImage I ρ e h) :=
  keepsSelS_typedImage_of_couponsIn I couponLetters hk (PlusCrossCoupon X R ex)
    (fun ρ' k hk' g su hsu hcn => plusCross_selMapS X R ex sm couponOut hsm hposR hposL I hI ρ' k hk' g su hsu hcn)
    ρ e h (couponsIn_crossTable X R ex he)

end CrossKeeps

end SymPlGH.Paper.Section14Record
