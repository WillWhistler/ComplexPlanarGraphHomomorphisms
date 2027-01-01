module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentCoupon
public import SymPlGH.Evaluation.Odd.Record.ExteriorClasses
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftKernelTest
public import SymPlGH.Evaluation.Odd.Record.TwistSortFrame

/-!
# The permitted lists are the support of a native test

Section 14 (at every pair of `C_0` the sets `S_f` are supports of native tests: at a right block the result is
a squared norm, positive exactly when the column is nonzero, the tests are enclosed in the loops of the word, and the
supports are the required unions over `B_f`; the kernel test of a state), read in the labelled frame of Section 14.

* `twKernAt_self_nonneg`, `twKernAt_self_ne_zero_iff`: **the kernel of a state at a column, at one reading on both
  sides, is a nonnegative real, nonzero exactly when the state has a nonzero column there** (the trace identity of
  Lemma 12.7 at the column: `Tr(G G) = ζ(kern) Tr(col)`, `G` a Gram operator);
* `PreservesRelation.project`: a preserved relation stays preserved when read on a block of its coordinates;
* `Expr.coordPerm_twInvAt`, `LiftedLetters.liftKinds_getElem?_of_coordCoupon`, `ofSlots_perm_block`: the label at an
  unmasked coordinate is kept by the reversal of the masked edges, a coupon coordinate has the kind of a slot
  permutation, and its legs on the slots are the slot block of its list;
* `preserves_slotBlockRel_of_test`: **the slot blocks of the lists at a coupon coordinate of the nonzero labellings of
  a test whose record is zero or a scaled member are preserved** by every operation preserving the supports of the
  members.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH

/-- **A preserved relation read on a block of its coordinates is preserved** (the projection of a primitive positive
definition). -/
theorem PreservesRelation.project {D : Type*} {N m : ℕ} {op : D → D → D → D} {rel : (Fin N → D) → Prop}
    (h : PreservesRelation op rel) (emb : Fin m → Fin N) :
    PreservesRelation op (fun t => ∃ x, rel x ∧ t = x ∘ emb) := by
  rintro _ _ _ ⟨x₁, h₁, rfl⟩ ⟨x₂, h₂, rfl⟩ ⟨x₃, h₃, rfl⟩
  exact ⟨fun i => op (x₁ i) (x₂ i) (x₃ i), h _ _ _ h₁ h₂ h₃, rfl⟩

end SymPlGH

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker ComplexOrder

/-! ## The kernel of a state at one reading -/

section Kernel

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx T.dim [a]) (R.Reg × WordIdx T.dim [a]) L.K}
  {M : MoritaLines R laws}

/-- In the complex order, a factor of a nonnegative product with a positive factor is nonnegative. -/
theorem complex_nonneg_of_mul_nonneg {a b : ℂ} (h : 0 ≤ a * b) (hb : 0 < b) : 0 ≤ a := by
  rw [Complex.le_def] at h ⊢
  rw [Complex.lt_def] at hb
  simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im] at h hb ⊢
  obtain ⟨hre, him⟩ := h
  obtain ⟨hbre, hbim⟩ := hb
  rw [← hbim] at hre him
  simp only [mul_zero, sub_zero, zero_add] at hre him
  have ha_im : a.im = 0 := by
    have := him
    rcases mul_eq_zero.mp this.symm with h0 | h0
    · exact h0
    · exact absurd h0 hbre.ne'
  refine ⟨?_, ha_im.symm⟩
  by_contra hneg
  push Not at hneg
  have : a.re * b.re < 0 := mul_neg_of_neg_of_pos hneg hbre
  linarith

/-- The Gram operator of a state at a column is self-adjoint. -/
theorem twGramAt_conjTranspose (ρ : H) (c : Fin M.blocks) {w : List (Fin n)} (P : Expr S [] w)
    (lam : Expr.Labels R.Perms readers P) :
    (twGramAt R laws T mat A readers Θ M ρ c P lam)ᴴ = twGramAt R laws T mat A readers Θ M ρ c P lam := by
  unfold twGramAt
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- **The kernel of a state at a column, at one reading, is a nonnegative real** (Lemma 12.7: a trace of the square of a
Gram operator over the positive trace of the column). -/
theorem twKernAt_self_nonneg {act : H → R.Perms → R.Perms} (hA : TwistLaws R A act)
    (hΘ : ∀ l a i, RightLin (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) [a] l)
      (wordPassageAt T.σ (T.passage laws) [a] l) (Θ l a i))
    (ρ : H) (c : Fin M.blocks) {w : List (Fin n)} (P : Expr S [] w) (lam : Expr.Labels R.Perms readers P) :
    0 ≤ L.complexEmbedding (twKernAt R laws T mat A readers Θ M ρ c P lam lam) := by
  have htr := twTrace_gram_at (mat := mat) hA hΘ ρ c P lam lam rfl
  have hG := twGramAt_conjTranspose (T := T) (mat := mat) (A := A) (Θ := Θ) (M := M) ρ c P lam
  have hpos : 0 ≤
      (twGramAt R laws T mat A readers Θ M ρ c P lam * twGramAt R laws T mat A readers Θ M ρ c P lam).trace := by
    have := (Matrix.posSemidef_conjTranspose_mul_self (twGramAt R laws T mat A readers Θ M ρ c P lam)).trace_nonneg
    rwa [hG] at this
  rw [htr] at hpos
  exact complex_nonneg_of_mul_nonneg hpos (emb_trace_twColMat_pos M c)

/-- **The kernel of a state at a column, at one reading, is nonzero exactly when the state has a nonzero column
there** (Section 14: a squared norm, positive exactly when the column is nonzero). -/
theorem twKernAt_self_ne_zero_iff {act : H → R.Perms → R.Perms} (hA : TwistLaws R A act)
    (hΘ : ∀ l a i, RightLin (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) [a] l)
      (wordPassageAt T.σ (T.passage laws) [a] l) (Θ l a i))
    (ρ : H) (c : Fin M.blocks) {w : List (Fin n)} (P : Expr S [] w) (lam : Expr.Labels R.Perms readers P) :
    twKernAt R laws T mat A readers Θ M ρ c P lam lam ≠ 0 ↔
      twX R laws T mat A readers Θ ρ P lam * twColMat (T := T) M c ≠ 0 := by
  have htr := twTrace_gram_at (mat := mat) hA hΘ ρ c P lam lam rfl
  have hG := twGramAt_conjTranspose (T := T) (mat := mat) (A := A) (Θ := Θ) (M := M) ρ c P lam
  have hscale := (emb_trace_twColMat_pos (T := T) M c).ne'
  have hGZ : twGramAt R laws T mat A readers Θ M ρ c P lam =
      (twX R laws T mat A readers Θ ρ P lam * twColMat (T := T) M c).map L.complexEmbedding *
        ((twX R laws T mat A readers Θ ρ P lam * twColMat (T := T) M c).map L.complexEmbedding)ᴴ := rfl
  constructor
  · intro hk h0
    apply hk
    have hG0 : twGramAt R laws T mat A readers Θ M ρ c P lam = 0 := by
      rw [hGZ, h0, Matrix.map_zero _ (map_zero L.complexEmbedding), Matrix.zero_mul]
    rw [hG0, Matrix.zero_mul, Matrix.trace_zero] at htr
    rcases mul_eq_zero.mp htr.symm with h | h
    · exact (map_eq_zero L.complexEmbedding).mp h
    · exact absurd h hscale
  · intro hX hk
    apply hX
    rw [hk, map_zero, zero_mul] at htr
    have hG0 : twGramAt R laws T mat A readers Θ M ρ c P lam = 0 := by
      apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      rw [hG]
      exact htr
    rw [hGZ] at hG0
    have hZ := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp (by rw [hG0, Matrix.trace_zero])
    ext p q
    have := congrFun (congrFun hZ p) q
    simp only [Matrix.map_apply, Matrix.zero_apply] at this
    exact (map_eq_zero L.complexEmbedding).mp this

end Kernel

/-! ## The legs of a coupon in the record of a closed expression -/

namespace Expr

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {G : Type} [Group G] {readers : Fin n → ℕ}

end Expr

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n}

/-- **A coupon coordinate has the kind of a slot permutation.** -/
theorem liftKinds_getElem?_of_coordCoupon :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (j : ℕ) (k : Fin S.coupons), Expr.coordCoupon e j = some k →
      (T.liftKinds ρ e)[j]? = some LabShape.perm
  | _, _, _, .coupon _, 0, _, _ => rfl
  | _, _, _, .coupon _, _ + 1, _, h => by simp [Expr.coordCoupon] at h
  | _, _, _, .id _, _, _, h => by simp [Expr.coordCoupon] at h
  | _, _, _, .read _, _, _, h => by simp [Expr.coordCoupon] at h
  | _, _, _, .comp _ _, 0, _, h => by simp [Expr.coordCoupon] at h
  | ρ, _, _, .comp f g, j + 1, k, h => by
      simp only [Expr.coordCoupon] at h
      simp only [liftKinds, List.getElem?_cons_succ]
      split_ifs at h with hj
      · rw [List.getElem?_append_left (by rw [T.length_liftKinds]; exact hj)]
        exact liftKinds_getElem?_of_coordCoupon ρ f j k h
      · rw [List.getElem?_append_right (by rw [T.length_liftKinds]; omega), T.length_liftKinds]
        exact liftKinds_getElem?_of_coordCoupon ρ g (j - Expr.arity f) k h
  | _, _, _, .tensor _ _, 0, _, h => by simp [Expr.coordCoupon] at h
  | ρ, _, _, .tensor (v' := v') f g, j + 1, k, h => by
      simp only [Expr.coordCoupon] at h
      simp only [liftKinds, List.getElem?_cons_succ]
      split_ifs at h with hj
      · rw [List.getElem?_append_left (by rw [T.length_liftKinds]; exact hj)]
        exact liftKinds_getElem?_of_coordCoupon (leftLift T.σ v' ρ) f j k h
      · rw [List.getElem?_append_right (by rw [T.length_liftKinds]; omega), T.length_liftKinds]
        exact liftKinds_getElem?_of_coordCoupon ρ g (j - Expr.arity f) k h

end LiftedLetters

section Legs

open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q d : ℕ} (hq : R.slotWidth ≤ q)
  (code : R.Perms ↪ Fin d)

/-- The block of a slot permutation on the slot legs is its slot block. -/
theorem ofSlots_perm_block {σ : LabShape R.letters} (hσ : σ = LabShape.perm)
    (hw : (RecordCodeLegs.ofSlots R hq laws).legWidth σ = R.slotWidth) (g : R.Perms)
    (b : Fin ((RecordCodeLegs.ofSlots R hq laws).legWidth σ) → Fin q)
    (h : (RecordCodeLegs.ofSlots R hq laws).atomBlock code σ (code g) = some b)
    (p : Fin ((RecordCodeLegs.ofSlots R hq laws).legWidth σ)) :
    b p = R.slotBlock hq g (Fin.cast hw p) := by
  subst hσ
  simp only [RecordCodeLegs.atomBlock, Expr.decodePerm_code] at h
  have h' : some ((RecordCodeLegs.ofSlots R hq laws).resBlock g) = some b := h
  rw [← Option.some.inj h']
  rfl

/-- **A slot-block relation read off the support of a test** (Section 14: the supports are the required unions over
`B_f`): when the block record of a closed expression is zero or a scaled member of a closed family, the lists at a
coupon coordinate (read through its code) of its nonzero labellings are exactly a set `G`, and every labelling has a
list there, the slot blocks of `G` are preserved by every operation preserving the supports of the members (the
projection of the support onto the legs of the coupon). -/
theorem preserves_slotBlockRel_of_test {fam : ClosedRecordFamily (L.toMatrixValuePresentation q)}
    {op : Fin q → Fin q → Fin q → Fin q}
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K), F ∈ fam.functions m → PreservesRelation op (fun a => F a ≠ 0))
    {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ} (hr : ∀ a, readers a ≤ d) (E : Expr S [] [])
    {σ : LabShape R.letters}
    (C : (RecordCodeLegs.ofSlots R hq laws).LegCoding code σ (Expr.Labels R.Perms readers E) (Expr.arity E))
    (hcodes : C.codes = Expr.codeTuple code hr E) (F : Expr.Labels R.Perms readers E → L.K)
    (hmem : blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j)) (Expr.tupleRecord code F) = 0 ∨
      blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j)) (Expr.tupleRecord code F) ∈
          fam.scaled.functions (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j)))
    (j₀ : Fin (Expr.arity E)) (hkind : C.kind j₀ = LabShape.perm) (G : Set R.Perms)
    (hcoord : ∀ ℓ : Expr.Labels R.Perms readers E, ∃ g, Expr.codeTuple code hr E ℓ j₀ = code g)
    (hsub : ∀ ℓ : Expr.Labels R.Perms readers E, F ℓ ≠ 0 → ∀ g, Expr.codeTuple code hr E ℓ j₀ = code g → g ∈ G)
    (hsup : ∀ g ∈ G, ∃ ℓ : Expr.Labels R.Perms readers E, Expr.codeTuple code hr E ℓ j₀ = code g ∧ F ℓ ≠ 0) :
    PreservesRelation op (SlotBlockRel R hq G) := by
  classical
  have hw : (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j₀) = R.slotWidth := by
    rw [hkind]
    exact R.length_slotWord
  let emb : Fin R.slotWidth → Fin (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j)) :=
    fun p => finSigmaFinEquiv ⟨j₀, Fin.cast hw.symm p⟩
  have hpres := (preserves_support_of_member fam hfam hmem).project emb
  have inj : ∀ j a a' x, (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j) a = some x →
      (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j) a' = some x → a = a' :=
    fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock_injective code (C.kind j)
  -- the coupon block of a decoded tuple is the slot block of the coupon's list
  have hblock : ∀ (ℓ : Expr.Labels R.Perms readers E)
      (x : Fin (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j)) → Fin q) (g : R.Perms),
      Decodes (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j)) (Expr.codeTuple code hr E ℓ) x →
      Expr.codeTuple code hr E ℓ j₀ = code g → x ∘ emb = R.slotBlock hq g := by
    intro ℓ x g hd hcode
    have hd0 := hd j₀
    rw [hcode] at hd0
    funext p
    have := ofSlots_perm_block hq code hkind hw g _ hd0 (Fin.cast hw.symm p)
    show blocksOf _ x j₀ (Fin.cast hw.symm p) = _
    rw [this]
    congr 1
  have hrel : (fun t => ∃ x, blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j))
      (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j)) (Expr.tupleRecord code F) x ≠ 0 ∧
        t = x ∘ emb) = SlotBlockRel R hq G := by
    funext t
    apply propext
    constructor
    · rintro ⟨x, hx, rfl⟩
      unfold blockRecord at hx
      split_ifs at hx with hd
      · rw [Expr.tupleRecord_eq_sum code hr E F] at hx
        obtain ⟨ℓ, hℓ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
        have hd' := Classical.choose_spec hd
        rw [← hℓ] at hd'
        obtain ⟨g, hg⟩ := hcoord ℓ
        exact ⟨g, hsub ℓ hne g hg, hblock ℓ x g hd' hg⟩
      · exact absurd rfl hx
    · rintro ⟨g, hgG, rfl⟩
      obtain ⟨ℓ, hg, hne⟩ := hsup g hgG
      refine ⟨C.legTuple ℓ, ?_, (hblock ℓ (C.legTuple ℓ) g (hcodes ▸ C.decodes_legTuple ℓ) hg).symm⟩
      rw [RecordCodeLegs.LegCoding.legTuple, blockRecord_expand inj, hcodes, Expr.tupleRecord_eq_sum code hr E F]
      have hs : Finset.univ.filter (fun ℓ' => Expr.codeTuple code hr E ℓ' = Expr.codeTuple code hr E ℓ) = {ℓ} := by
        ext ℓ'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => Expr.codeTuple_injective code hr E h, fun h => h ▸ rfl⟩
      rw [hs, Finset.sum_singleton]
      exact hne
  rw [← hrel]
  exact hpres

end Legs

end SymPlGH.Evaluation.Odd.Record
