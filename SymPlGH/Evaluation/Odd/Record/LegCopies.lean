module

public import SymPlGH.Evaluation.Odd.Record.LoopProbe
public import SymPlGH.Evaluation.Odd.Record.ExprSignatureMap

@[expose] public section

attribute [local simp] Function.swap

/-!
# The legs of the closed tests commute with the operation

Section 12 (the supports are pulled back through the positions and lists of `v`, slot images of group words, which
commute with `phi_kappa`), Lemma 13.27 (a list read on one leg per slot), read in the labelled frame of Section 14.

A closed test built from a node of the text carries, at every coordinate not fixed by consistency, a constant code or a
code of the node, with the kind it has in the node, since the tests keep the lifts of the node: the mirror of a tensor
product `f ⊗ g` is `(f† ⊗ 1) ; (1 ⊗ g†)`, whose arms sit at the lifts of `f` and `g`. The codes of the node are copies
of blocks of the tuples (the variables of the text) or labels of positions (group words of the lists applied to the
starts); both commute with the operation.

* `LiftedLetters.kindAt`: the kind of the label at a coordinate at the lifts;
* `LiftedLetters.CommutingLegs`: **at every coordinate not fixed by consistency, one map of the tuples reads the block
  of legs of the code of the labelling and carries the combination of three tuples to the combination of their
  blocks**; `commutingLegs_of_copy`: blocks read from the coordinates of the tuples, or constant, commute with every
  Mal'tsev operation;
* `commutingLegs_comp_iff`, `commutingLegs_tensor_iff`, `commutingLegs_const`, `commutingLegs_id`,
  `commutingLegs_adjE`, `commutingLegs_kernel`, `commutingLegs_probeLabels`, `commutingLegs_loop1S`,
  `commutingLegs_loopS`, `commutingLegs_mapSig`: the property passes through composites, tensor products, constant
  labellings, identities, mirrors, kernel tests, bent probes, loops and maps of coupon types;
* `LiftedLetters.natural_mirror_of_natural`: the mirror of a natural coupon is natural, so a mirrored coupon is fixed
  by consistency exactly when the coupon is.
-/
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (readsOn)

/-! ## Codes of composites and of retyped expressions -/

namespace Expr

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ}

/-- The code of a tensor product at a coordinate of its second arm. -/
theorem encode_tensor_getElem?_right (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) {u v u' v' : List (Fin n)}
    (f : Expr S u v) (g : Expr S u' v') (ℓ : Labels G readers (tensor f g)) (j : ℕ) (hj : arity f ≤ j) :
    (encode code hr (tensor f g) ℓ)[j + 1]? = (encode code hr g ℓ.2.2)[j - arity f]? := by
  simp only [encode, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [length_encode]; exact hj), length_encode]

/-- The encoding of an expression cast along equalities of its words, at a heterogeneously equal labelling, is the
encoding of the expression. -/
theorem encode_cast (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) {a b u v : List (Fin n)} (ha : a = u) (hb : b = v)
    (e : Expr S a b) (ℓ : Labels G readers (hb ▸ ha ▸ e : Expr S u v)) (ℓ' : Labels G readers e) (h : HEq ℓ ℓ') :
    encode code hr (hb ▸ ha ▸ e : Expr S u v) ℓ = encode code hr e ℓ' := by
  subst ha hb
  cases h
  rfl

/-- Casting an expression along equalities of its words keeps its arity. -/
theorem arity_cast {a b u v : List (Fin n)} (ha : a = u) (hb : b = v) (e : Expr S a b) :
    arity (hb ▸ ha ▸ e : Expr S u v) = arity e := by
  subst ha hb
  rfl

variable {S' : CouponSignature n}

/-- **An expression along a map of coupon types has the codes of the expression** at corresponding labels. -/
theorem encode_mapSig (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) (f : Fin S.coupons → Fin S'.coupons)
    (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Labels G readers e),
      encode code hr (mapSig f hin hout e) (labelsMap G readers f hin hout e ℓ) = encode code hr e ℓ
  | _, _, coupon k, g => encode_cast code hr (hin k) (hout k) (coupon (f k)) _ g (cast_heq _ _)
  | _, _, id _, _ => rfl
  | _, _, read _, _ => rfl
  | _, _, comp e e', ℓ => by
    change code ℓ.1 :: (encode code hr (mapSig f hin hout e) (labelsMap G readers f hin hout e ℓ.2.1) ++
      encode code hr (mapSig f hin hout e') (labelsMap G readers f hin hout e' ℓ.2.2)) = _
    rw [encode_mapSig code hr f hin hout e, encode_mapSig code hr f hin hout e']
    rfl
  | _, _, tensor e e', ℓ => by
    change code ℓ.1 :: (encode code hr (mapSig f hin hout e) (labelsMap G readers f hin hout e ℓ.2.1) ++
      encode code hr (mapSig f hin hout e') (labelsMap G readers f hin hout e' ℓ.2.2)) = _
    rw [encode_mapSig code hr f hin hout e, encode_mapSig code hr f hin hout e']
    rfl

end Expr

/-! ## Kinds and free coordinates of composites -/

namespace LiftedLetters

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n}

/-- **The kind of the label at a coordinate at the lifts** (`.unit` off the coordinates). -/
def kindAt (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (j : ℕ) : LabShape R.letters :=
  (T.liftKinds ρ e).getD j .unit

/-- The kind of label `j + 1` of a composition with `j` below the arity of `f` is the kind of label `j` of `f`. -/
theorem kindAt_comp_left (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) (j : ℕ)
    (hj : j < Expr.arity f) : T.kindAt ρ (Expr.comp f g) (j + 1) = T.kindAt ρ f j := by
  unfold kindAt
  simp only [liftKinds, List.getD_cons_succ]
  rw [List.getD_append _ _ _ _ (by rw [length_liftKinds]; exact hj)]

/-- The kind of label `j + 1` of a composition with `j` past the arity of `f` is the kind of label `j - arity f` of
`g`. -/
theorem kindAt_comp_right (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) (j : ℕ)
    (hj : Expr.arity f ≤ j) : T.kindAt ρ (Expr.comp f g) (j + 1) = T.kindAt ρ g (j - Expr.arity f) := by
  unfold kindAt
  simp only [liftKinds, List.getD_cons_succ]
  rw [List.getD_append_right _ _ _ _ (by rw [length_liftKinds]; exact hj), length_liftKinds]

/-- The kind of label `j + 1` of a tensor product with `j` below the arity of `f` is the kind of label `j` of `f` at
the lift moved past the right output. -/
theorem kindAt_tensor_left (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (j : ℕ)
    (hj : j < Expr.arity f) : T.kindAt ρ (Expr.tensor f g) (j + 1) = T.kindAt (leftLift T.σ v' ρ) f j := by
  unfold kindAt
  simp only [liftKinds, List.getD_cons_succ]
  rw [List.getD_append _ _ _ _ (by rw [length_liftKinds]; exact hj)]

/-- The kind of label `j + 1` of a tensor product with `j` past the arity of `f` is the kind of label `j - arity f` of
`g`. -/
theorem kindAt_tensor_right (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (j : ℕ)
    (hj : Expr.arity f ≤ j) : T.kindAt ρ (Expr.tensor f g) (j + 1) = T.kindAt ρ g (j - Expr.arity f) := by
  unfold kindAt
  simp only [liftKinds, List.getD_cons_succ]
  rw [List.getD_append_right _ _ _ _ (by rw [length_liftKinds]; exact hj), length_liftKinds]

variable {laws : R.Laws} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K}

/-- Coordinate `j + 1` of a composition is free exactly when the corresponding coordinate of `f` or of `g` is free. -/
theorem freeCoord_comp_succ (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) (j : ℕ) :
    T.FreeCoord laws mat A ρ (Expr.comp f g) (j + 1) ↔
      (j < Expr.arity f ∧ T.FreeCoord laws mat A ρ f j) ∨
        (Expr.arity f ≤ j ∧ T.FreeCoord laws mat A ρ g (j - Expr.arity f)) := by
  change (j + 1 = 0 ∨ (1 ≤ j + 1 ∧ j + 1 < 1 + Expr.arity f ∧ T.FreeCoord laws mat A ρ f (j + 1 - 1)) ∨
      (1 + Expr.arity f ≤ j + 1 ∧ T.FreeCoord laws mat A ρ g (j + 1 - 1 - Expr.arity f))) ↔ _
  rw [show j + 1 - 1 = j by omega]
  constructor
  · rintro (h | ⟨-, h1, h2⟩ | ⟨h1, h2⟩)
    · omega
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr ⟨by omega, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega, h2⟩)
    · exact Or.inr (Or.inr ⟨by omega, h2⟩)

/-- Coordinate `j + 1` of a tensor product is free exactly when the corresponding coordinate of `f`, at the moved
lift, or of `g` is free. -/
theorem freeCoord_tensor_succ (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (j : ℕ) :
    T.FreeCoord laws mat A ρ (Expr.tensor f g) (j + 1) ↔
      (j < Expr.arity f ∧ T.FreeCoord laws mat A (leftLift T.σ v' ρ) f j) ∨
        (Expr.arity f ≤ j ∧ T.FreeCoord laws mat A ρ g (j - Expr.arity f)) := by
  change (j + 1 = 0 ∨ (1 ≤ j + 1 ∧ j + 1 < 1 + Expr.arity f ∧
      T.FreeCoord laws mat A (leftLift T.σ v' ρ) f (j + 1 - 1)) ∨
      (1 + Expr.arity f ≤ j + 1 ∧ T.FreeCoord laws mat A ρ g (j + 1 - 1 - Expr.arity f))) ↔ _
  rw [show j + 1 - 1 = j by omega]
  constructor
  · rintro (h | ⟨-, h1, h2⟩ | ⟨h1, h2⟩)
    · omega
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr ⟨by omega, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega, h2⟩)
    · exact Or.inr (Or.inr ⟨by omega, h2⟩)

/-- The top coordinate of a composition is free. -/
theorem freeCoord_zero_comp (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) :
    T.FreeCoord laws mat A ρ (Expr.comp f g) 0 := Or.inl rfl

/-- The top coordinate of a tensor product is free. -/
theorem freeCoord_zero_tensor (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') :
    T.FreeCoord laws mat A ρ (Expr.tensor f g) 0 := Or.inl rfl

/-- A coordinate of a cast coupon is free exactly when it is the top coordinate and the coupon is natural at the lift.
-/
theorem freeCoord_couponCast (ρ : H) (k : Fin S.coupons) {u v : List (Fin n)} (hu : S.input k = u)
    (hv : S.output k = v) (j : ℕ) :
    T.FreeCoord laws mat A ρ (Expr.couponCast k hu hv) j ↔
      j = 0 ∧ R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k := by
  subst hu hv
  rfl

end LiftedLetters

/-! ## The legs of a family of labellings as copies -/

namespace LiftedLetters

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws} {readers : Fin n → ℕ}
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {q d : ℕ} (CL : RecordCodeLegs R laws q)
  (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (op : Fin q → Fin q → Fin q → Fin q)

/-- **The legs of a family of labellings commute with an operation at the coordinates not fixed by consistency**
(Section 12 and Lemma 13.27): at every such coordinate one map of the tuples reads the block of legs of the code of
the labelling at every tuple of `D`, and carries the combination of three tuples of `D` to the combination of their
blocks. -/
def CommutingLegs (ρ : H) {u v : List (Fin n)} (e : Expr S u v) {N : ℕ} (D : (Fin N → Fin q) → Prop)
    (lab : (Fin N → Fin q) → Expr.Labels R.Perms readers e) : Prop :=
  ∀ j, j < Expr.arity e → ¬ T.FreeCoord laws mat A ρ e j →
    ∃ B : (Fin N → Fin q) → Fin (CL.legWidth (T.kindAt ρ e j)) → Fin q,
      (∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ →
        B (combineTuple op z₁ z₂ z₃) = fun i => op (B z₁ i) (B z₂ i) (B z₃ i)) ∧
      ∀ z, D z → ∃ c, (Expr.encode code hr e (lab z))[j]? = some c ∧ CL.atomBlock code (T.kindAt ρ e j) c = some (B z)

variable {N : ℕ} (D : (Fin N → Fin q) → Prop)

/-- **The legs of a composite are copies exactly when those of its two maps are.** -/
theorem commutingLegs_comp_iff (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (lab : (Fin N → Fin q) → Expr.Labels R.Perms readers (Expr.comp f g)) :
    T.CommutingLegs CL code hr mat A op ρ (Expr.comp f g) D lab ↔
      T.CommutingLegs CL code hr mat A op ρ f D (fun z => (lab z).2.1) ∧
        T.CommutingLegs CL code hr mat A op ρ g D (fun z => (lab z).2.2) := by
  constructor
  · intro h
    refine ⟨fun j hj hfree => ?_, fun j hj hfree => ?_⟩
    · obtain ⟨B, hBc, hB⟩ := h (j + 1) (by simp only [Expr.arity]; omega)
        (fun hc => hfree (by
          rcases (T.freeCoord_comp_succ ρ f g j).mp hc with ⟨-, hc⟩ | ⟨hc', -⟩
          · exact hc
          · omega))
      rw [← T.kindAt_comp_left ρ f g j hj]
      refine ⟨B, hBc, fun z hz => ?_⟩
      rw [← Expr.encode_comp_getElem?_left code hr f g (lab z) j hj]
      exact hB z hz
    · have hj' : Expr.arity f ≤ j + Expr.arity f := Nat.le_add_left _ _
      obtain ⟨B, hBc, hB⟩ := h (j + Expr.arity f + 1) (by simp only [Expr.arity]; omega)
        (fun hc => hfree (by
          rcases (T.freeCoord_comp_succ ρ f g (j + Expr.arity f)).mp hc with ⟨hc', -⟩ | ⟨-, hc⟩
          · omega
          · rwa [Nat.add_sub_cancel] at hc))
      have hk : T.kindAt ρ g j = T.kindAt ρ (Expr.comp f g) (j + Expr.arity f + 1) := by
        rw [T.kindAt_comp_right ρ f g _ hj', Nat.add_sub_cancel]
      rw [hk]
      refine ⟨B, hBc, fun z hz => ?_⟩
      have e := Expr.encode_comp_getElem?_right code hr f g (lab z) (j + Expr.arity f) hj'
      rw [Nat.add_sub_cancel] at e
      rw [← e]
      exact hB z hz
  · rintro ⟨hf, hg⟩ j hj hfree
    rcases j with _ | j
    · exact absurd (T.freeCoord_zero_comp ρ f g) hfree
    · rw [T.freeCoord_comp_succ] at hfree
      by_cases hjf : j < Expr.arity f
      · obtain ⟨B, hBc, hB⟩ := hf j hjf (fun h => hfree (Or.inl ⟨hjf, h⟩))
        rw [T.kindAt_comp_left ρ f g j hjf]
        refine ⟨B, hBc, fun z hz => ?_⟩
        rw [Expr.encode_comp_getElem?_left code hr f g (lab z) j hjf]
        exact hB z hz
      · push Not at hjf
        have hjg : j - Expr.arity f < Expr.arity g := by
          simp only [Expr.arity] at hj
          omega
        obtain ⟨B, hBc, hB⟩ := hg (j - Expr.arity f) hjg (fun h => hfree (Or.inr ⟨hjf, h⟩))
        rw [T.kindAt_comp_right ρ f g j hjf]
        refine ⟨B, hBc, fun z hz => ?_⟩
        rw [Expr.encode_comp_getElem?_right code hr f g (lab z) j hjf]
        exact hB z hz

/-- **The legs of a tensor product are copies exactly when those of its two arms are**, the first arm at its lift. -/
theorem commutingLegs_tensor_iff (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (lab : (Fin N → Fin q) → Expr.Labels R.Perms readers (Expr.tensor f g)) :
    T.CommutingLegs CL code hr mat A op ρ (Expr.tensor f g) D lab ↔
      T.CommutingLegs CL code hr mat A op (leftLift T.σ v' ρ) f D (fun z => (lab z).2.1) ∧
        T.CommutingLegs CL code hr mat A op ρ g D (fun z => (lab z).2.2) := by
  constructor
  · intro h
    refine ⟨fun j hj hfree => ?_, fun j hj hfree => ?_⟩
    · obtain ⟨B, hBc, hB⟩ := h (j + 1) (by simp only [Expr.arity]; omega)
        (fun hc => hfree (by
          rcases (T.freeCoord_tensor_succ ρ f g j).mp hc with ⟨-, hc⟩ | ⟨hc', -⟩
          · exact hc
          · omega))
      rw [← T.kindAt_tensor_left ρ f g j hj]
      refine ⟨B, hBc, fun z hz => ?_⟩
      rw [← Expr.encode_tensor_getElem?_left code hr f g (lab z) j hj]
      exact hB z hz
    · have hj' : Expr.arity f ≤ j + Expr.arity f := Nat.le_add_left _ _
      obtain ⟨B, hBc, hB⟩ := h (j + Expr.arity f + 1) (by simp only [Expr.arity]; omega)
        (fun hc => hfree (by
          rcases (T.freeCoord_tensor_succ ρ f g (j + Expr.arity f)).mp hc with ⟨hc', -⟩ | ⟨-, hc⟩
          · omega
          · rwa [Nat.add_sub_cancel] at hc))
      have hk : T.kindAt ρ g j = T.kindAt ρ (Expr.tensor f g) (j + Expr.arity f + 1) := by
        rw [T.kindAt_tensor_right ρ f g _ hj', Nat.add_sub_cancel]
      rw [hk]
      refine ⟨B, hBc, fun z hz => ?_⟩
      have e := Expr.encode_tensor_getElem?_right code hr f g (lab z) (j + Expr.arity f) hj'
      rw [Nat.add_sub_cancel] at e
      rw [← e]
      exact hB z hz
  · rintro ⟨hf, hg⟩ j hj hfree
    rcases j with _ | j
    · exact absurd (T.freeCoord_zero_tensor ρ f g) hfree
    · rw [T.freeCoord_tensor_succ] at hfree
      by_cases hjf : j < Expr.arity f
      · obtain ⟨B, hBc, hB⟩ := hf j hjf (fun h => hfree (Or.inl ⟨hjf, h⟩))
        rw [T.kindAt_tensor_left ρ f g j hjf]
        refine ⟨B, hBc, fun z hz => ?_⟩
        rw [Expr.encode_tensor_getElem?_left code hr f g (lab z) j hjf]
        exact hB z hz
      · push Not at hjf
        have hjg : j - Expr.arity f < Expr.arity g := by
          simp only [Expr.arity] at hj
          omega
        obtain ⟨B, hBc, hB⟩ := hg (j - Expr.arity f) hjg (fun h => hfree (Or.inr ⟨hjf, h⟩))
        rw [T.kindAt_tensor_right ρ f g j hjf]
        refine ⟨B, hBc, fun z hz => ?_⟩
        rw [Expr.encode_tensor_getElem?_right code hr f g (lab z) j hjf]
        exact hB z hz

include hreaders in
/-- **The legs of a constant family commute with a Mal'tsev operation**: the constant blocks of its codes, fixed by
idempotence. -/
theorem commutingLegs_const (hmal : SymPlGH.IsMalTsev op) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (lab : (Fin N → Fin q) → Expr.Labels R.Perms readers e) (ℓ₀ : Expr.Labels R.Perms readers e)
    (h : ∀ z, D z → lab z = ℓ₀) : T.CommutingLegs CL code hr mat A op ρ e D lab := by
  intro j hj _
  have hlen : j < ((T.liftKinds ρ e).zip (Expr.encode code hr e ℓ₀)).length := by
    simp [length_liftKinds, Expr.length_encode, hj]
  have hsome := T.atomBlock_isSome_lift CL code readers hreaders hr ρ e ℓ₀ _ (List.getElem_mem hlen)
  rw [List.getElem_zip] at hsome
  have hk : T.kindAt ρ e j = (T.liftKinds ρ e)[j]'(by rw [length_liftKinds]; exact hj) := by
    unfold kindAt
    exact List.getD_eq_getElem _ _ _
  rw [hk]
  refine ⟨fun _ => (CL.atomBlock code _ _).get hsome, fun _ _ _ _ _ _ => funext fun i => (hmal.1 _ _).symm,
    fun z hz => ⟨(Expr.encode code hr e ℓ₀)[j]'(by rw [Expr.length_encode]; exact hj), ?_, ?_⟩⟩
  · rw [h z hz]
    exact List.getElem?_eq_getElem _
  · exact (Option.some_get hsome).symm

/-- The legs of an identity commute: its label is fixed by consistency. -/
theorem commutingLegs_id (ρ : H) (w : List (Fin n))
    (lab : (Fin N → Fin q) → Expr.Labels R.Perms readers (Expr.id (S := S) w)) :
    T.CommutingLegs CL code hr mat A op ρ (Expr.id w) D lab := by
  intro j hj hfree
  exact absurd (show j = 0 by simp only [Expr.arity] at hj; omega) hfree

/-! ### Mirrors -/

/-- **The mirror of a natural coupon is natural** (Lemma 17.24): the completion of the mirror is the adjoint of the
completion of the coupon, and the adjoint of a map twisted by `A_t` is twisted by `A_t⁻¹`, the twist of the reversed
node. -/
theorem natural_mirror_of_natural {act : H → R.Perms → R.Perms} (hA : TwistLaws R A act)
    (Mr : LiftMirrors R T.dim S mat) (ρ : H) (k : Fin S.coupons) (hk : Mr.good k)
    (h : R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) :
    R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ (Mr.mir k hk) := by
  have key : ∀ (u' v' : List (Fin n)) (X : Matrix (WordIdx T.dim v') (WordIdx T.dim u') L.K),
      u' = S.output k → v' = S.input k → HEq X (R.adj (mat k)) →
      R.TwistedBy laws (A (nodeTwist T.σ u' v' ρ))
        (conjugate (wordPassageAt T.σ (T.passage laws) u' (leftLift T.σ u' ρ))
          (wordPassageAt T.σ (T.passage laws) v' (leftLift T.σ v' ρ)) X) := by
    intro u' v' X hu hv hX
    subst hu hv
    obtain rfl := eq_of_heq hX
    have h2 := h.adj laws (hA.mul_hom _) (hA.adj_mul _)
    rw [hA.adj_eq, adj_conjugate_of_unitary laws (T.wordPassageAt_cinv_eq_adj laws _ _)
      (T.wordPassageAt_cinv_eq_adj laws _ _)] at h2
    rw [nodeTwist_swap T.σ (S.input k) (S.output k) ρ]
    exact h2
  exact key _ _ (mat (Mr.mir k hk)) (Mr.input_mir k hk) (Mr.output_mir k hk) (Mr.mat_mir k hk)

/-- **The legs of the mirror of an expression are copies** when those of the expression are: the mirror keeps the lifts
of the nodes (the arms of `(f† ⊗ 1) ; (1 ⊗ g†)` sit at the lifts of `f` and `g`), copies the codes, and its new nodes
are fixed by consistency. -/
theorem commutingLegs_adjE {act : H → R.Perms → R.Perms} (hA : TwistLaws R A act) (Mr : LiftMirrors R T.dim S mat) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (he : Mr.Good e)
      (lab : (Fin N → Fin q) → Expr.Labels R.Perms readers e),
      T.CommutingLegs CL code hr mat A op ρ e D lab →
        T.CommutingLegs CL code hr mat A op ρ (Mr.adjE e he) D (fun z => Mr.adjLM e he (lab z))
  | ρ, _, _, .coupon k, he, lab, hc => by
      intro j hj hfree
      change ¬ T.FreeCoord laws mat A ρ (Expr.couponCast (Mr.mir k he) (Mr.input_mir k he) (Mr.output_mir k he)) j
        at hfree
      have hj0 : j = 0 := by
        change j < Expr.arity (Expr.couponCast (Mr.mir k he) (Mr.input_mir k he) (Mr.output_mir k he)) at hj
        rw [Expr.arity_couponCast] at hj
        omega
      subst hj0
      have hnat : ¬ R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k := fun hk =>
        hfree ((T.freeCoord_couponCast ρ _ _ _ 0).mpr ⟨rfl, T.natural_mirror_of_natural mat A hA Mr ρ k he hk⟩)
      obtain ⟨B, hBc, hB⟩ := hc 0 (by simp [Expr.arity]) (fun hf => hnat hf.2)
      have hkc : ∀ {u' v' : List (Fin n)} (hu : S.input (Mr.mir k he) = u') (hv : S.output (Mr.mir k he) = v'),
          T.liftKinds ρ (Expr.couponCast (Mr.mir k he) hu hv) = [.perm] := by
        intro u' v' hu hv
        subst hu hv
        rfl
      have hk : T.kindAt ρ (Mr.adjE (.coupon k) he) 0 = T.kindAt ρ (.coupon k) 0 := by
        change T.kindAt ρ (Expr.couponCast (Mr.mir k he) (Mr.input_mir k he) (Mr.output_mir k he)) 0 = _
        unfold kindAt
        rw [hkc]
        rfl
      rw [hk]
      refine ⟨B, hBc, fun z hz => ?_⟩
      obtain ⟨c, hc1, hc2⟩ := hB z hz
      refine ⟨c, ?_, hc2⟩
      change (Expr.encode code hr (Expr.couponCast (Mr.mir k he) (Mr.input_mir k he) (Mr.output_mir k he))
        (Expr.couponCastLabel (Mr.mir k he) (Mr.input_mir k he) (Mr.output_mir k he) (lab z)))[0]? = some c
      rw [Expr.encode_couponCast]
      exact hc1
  | _, _, _, .id _, _, _, hc => hc
  | _, _, _, .read _, _, _, hc => hc
  | ρ, _, _, .comp f g, he, lab, hc => by
      obtain ⟨hf, hg⟩ := (T.commutingLegs_comp_iff CL code hr mat A op D ρ f g lab).mp hc
      exact (T.commutingLegs_comp_iff CL code hr mat A op D ρ (Mr.adjE g he.2) (Mr.adjE f he.1) _).mpr
        ⟨commutingLegs_adjE hA Mr ρ g he.2 _ hg, commutingLegs_adjE hA Mr ρ f he.1 _ hf⟩
  | ρ, _, _, .tensor (u := u) (v' := v') f g, he, lab, hc => by
      obtain ⟨hf, hg⟩ := (T.commutingLegs_tensor_iff CL code hr mat A op D ρ f g lab).mp hc
      refine (T.commutingLegs_comp_iff CL code hr mat A op D ρ _ _ _).mpr
        ⟨(T.commutingLegs_tensor_iff CL code hr mat A op D ρ _ _ _).mpr
          ⟨commutingLegs_adjE hA Mr (leftLift T.σ v' ρ) f he.1 _ hf, T.commutingLegs_id CL code hr mat A op D ρ v' _⟩,
         (T.commutingLegs_tensor_iff CL code hr mat A op D ρ _ _ _).mpr
          ⟨T.commutingLegs_id CL code hr mat A op D _ u _, commutingLegs_adjE hA Mr ρ g he.2 _ hg⟩⟩

/-! ### Kernel tests, bent probes and loops -/

/-- **The legs of the kernel test at two families of readings are copies** when those of the families are. -/
theorem commutingLegs_kernel {act : H → R.Perms → R.Perms} (hA : TwistLaws R A act) (Mr : LiftMirrors R T.dim S mat)
    (ρ : H) {w : List (Fin n)} (P : Expr S [] w) (h : Mr.Good P)
    (μ lam : (Fin N → Fin q) → Expr.Labels R.Perms readers P)
    (hμ : T.CommutingLegs CL code hr mat A op ρ P D μ) (hlam : T.CommutingLegs CL code hr mat A op ρ P D lam) :
    T.CommutingLegs CL code hr mat A op ρ (Mr.kernelE P h) D (fun z => Mr.kernelLabels T.σ act ρ P h (μ z) (lam z)) :=
  (T.commutingLegs_comp_iff CL code hr mat A op D ρ _ _ _).mpr
    ⟨(T.commutingLegs_comp_iff CL code hr mat A op D ρ _ _ _).mpr
      ⟨(T.commutingLegs_comp_iff CL code hr mat A op D ρ _ _ _).mpr
        ⟨hμ, T.commutingLegs_adjE CL code hr mat A op D hA Mr ρ P h lam hlam⟩, hlam⟩,
     T.commutingLegs_adjE CL code hr mat A op D hA Mr ρ P h μ hμ⟩

include hreaders in
/-- **The legs of the loop of a selected letter commute** when those of the enclosed expression do: the cup, the cap,
the identity and the reader carry constant labels. -/
theorem commutingLegs_loop1S (hmal : SymPlGH.IsMalTsev op) (K : LoopCaps R laws T S mat A) (ρ : H) (a : Fin n)
    (D₀ : Expr S [] [])
    (j : Fin (readers a)) (lab : (Fin N → Fin q) → Expr.Labels R.Perms readers D₀)
    (hD : T.CommutingLegs CL code hr mat A op (leftLift T.σ [a] ρ) D₀ D lab) :
    T.CommutingLegs CL code hr mat A op ρ (K.loop1S a D₀) D (fun z => K.loop1LS a j (lab z)) :=
  (T.commutingLegs_comp_iff CL code hr mat A op D ρ _ _ _).mpr
    ⟨T.commutingLegs_const hreaders CL code hr mat A op D hmal ρ _ _ _ (fun _ _ => rfl),
     (T.commutingLegs_comp_iff CL code hr mat A op D ρ _ _ _).mpr
      ⟨(T.commutingLegs_tensor_iff CL code hr mat A op D ρ _ _ _).mpr
        ⟨T.commutingLegs_id CL code hr mat A op D _ _ _,
         (T.commutingLegs_tensor_iff CL code hr mat A op D ρ _ _ _).mpr
          ⟨hD, T.commutingLegs_const hreaders CL code hr mat A op D hmal ρ _ _ ((1 : R.Perms), j) (fun _ _ => rfl)⟩⟩,
       T.commutingLegs_const hreaders CL code hr mat A op D hmal ρ _ _ _ (fun _ _ => rfl)⟩⟩

include hreaders in
/-- **The legs of the nested selected loops of a word commute** when those of the enclosed expression do, at the inner
lift `l = leftLift W ρ`. -/
theorem commutingLegs_loopS (hmal : SymPlGH.IsMalTsev op) (K : LoopCaps R laws T S mat A) :
    ∀ (W : List (Fin n)) (ρ l : H), leftLift T.σ W ρ = l →
      ∀ (pos : (i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i))) (D₀ : Expr S [] [])
        (lab : (Fin N → Fin q) → Expr.Labels R.Perms readers D₀),
        T.CommutingLegs CL code hr mat A op l D₀ D lab →
          T.CommutingLegs CL code hr mat A op ρ (K.loopS W D₀) D (fun z => K.loopLS hreaders W l pos (lab z))
  | [], ρ, l, hl, _, _, _, h => by
      rw [leftLift_nil] at hl
      subst hl
      exact h
  | a :: W, ρ, l, hl, pos, D₀, lab, h => by
      have hl' : leftLift T.σ W ρ = T.σ a * l := by
        rw [← hl, ← T.σ_mul_leftLift_cons a W ρ]
      have hl1 : leftLift T.σ [a] (T.σ a * l) = l := by
        simp [leftLift]
      exact commutingLegs_loopS hmal K W ρ (T.σ a * l) hl' (T.posTail pos) (K.loop1S a D₀) _
        (T.commutingLegs_loop1S hreaders CL code hr mat A op D hmal K (T.σ a * l) a D₀ _ lab
          (by rw [hl1]; exact h))

end LiftedLetters

/-! ## Maps of coupon types -/

namespace Expr

variable {n : ℕ} {S S' : CouponSignature n}

/-- Mapping the coupons of an expression to another signature keeps its arity. -/
theorem arity_mapSig (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), arity (mapSig f hin hout e) = arity e
  | _, _, coupon k => arity_cast (hin k) (hout k) (coupon (f k))
  | _, _, id _ => rfl
  | _, _, read _ => rfl
  | _, _, comp e e' => by
    change 1 + arity (mapSig f hin hout e) + arity (mapSig f hin hout e') = _
    rw [arity_mapSig f hin hout e, arity_mapSig f hin hout e']
    rfl
  | _, _, tensor e e' => by
    change 1 + arity (mapSig f hin hout e) + arity (mapSig f hin hout e') = _
    rw [arity_mapSig f hin hout e, arity_mapSig f hin hout e']
    rfl

end Expr

namespace LiftedLetters

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S S' : CouponSignature n}

/-- Casting an expression along equalities of its words keeps its lift kinds. -/
theorem liftKinds_cast (ρ : H) {a b u v : List (Fin n)} (ha : a = u) (hb : b = v) (e : Expr S' a b) :
    T.liftKinds ρ (hb ▸ ha ▸ e : Expr S' u v) = T.liftKinds ρ e := by
  subst ha hb
  rfl

/-- **An expression along a map of coupon types has the kinds of the expression** at every lift. -/
theorem liftKinds_mapSig (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v), T.liftKinds ρ (Expr.mapSig f hin hout e) = T.liftKinds ρ e
  | ρ, _, _, .coupon k => T.liftKinds_cast ρ (hin k) (hout k) (.coupon (f k))
  | _, _, _, .id _ => rfl
  | _, _, _, .read _ => rfl
  | ρ, _, _, .comp e e' => by
    change .perm :: (T.liftKinds ρ (Expr.mapSig f hin hout e) ++ T.liftKinds ρ (Expr.mapSig f hin hout e')) = _
    rw [liftKinds_mapSig f hin hout ρ e, liftKinds_mapSig f hin hout ρ e']
    rfl
  | ρ, _, _, .tensor (v' := v') e e' => by
    change .perm :: (T.liftKinds (leftLift T.σ v' ρ) (Expr.mapSig f hin hout e) ++
      T.liftKinds ρ (Expr.mapSig f hin hout e')) = _
    rw [liftKinds_mapSig f hin hout _ e, liftKinds_mapSig f hin hout ρ e']
    rfl

variable {laws : R.Laws} {A : H → Matrix R.Reg R.Reg L.K}

/-- Casting an expression along equalities of its words keeps its free coordinates. -/
theorem freeCoord_cast (mat' : ∀ k, Matrix (WordIdx T.dim (S'.output k)) (WordIdx T.dim (S'.input k)) L.K)
    (ρ : H) {a b u v : List (Fin n)} (ha : a = u) (hb : b = v) (e : Expr S' a b) (j : ℕ) :
    T.FreeCoord laws mat' A ρ (hb ▸ ha ▸ e : Expr S' u v) j ↔ T.FreeCoord laws mat' A ρ e j := by
  subst ha hb
  rfl

/-- **A coupon and its image along a map of coupon types are natural together** when the matrix of the image is that
of the coupon. -/
theorem liftNatural_congr (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
    (mat' : ∀ k, Matrix (WordIdx T.dim (S'.output k)) (WordIdx T.dim (S'.input k)) L.K) (ρ : H) (k : Fin S.coupons)
    (k' : Fin S'.coupons) (hin : S'.input k' = S.input k) (hout : S'.output k' = S.output k)
    (hmat : HEq (mat' k') (mat k)) :
    R.LiftNatural laws T.dim T.σ (T.passage laws) mat' A ρ k' ↔
      R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k := by
  have key : ∀ (u v : List (Fin n)) (hu : S'.input k' = u) (hv : S'.output k' = v)
      (M : Matrix (WordIdx T.dim v) (WordIdx T.dim u) L.K), HEq (mat' k') M →
      (R.LiftNatural laws T.dim T.σ (T.passage laws) mat' A ρ k' ↔
        R.TwistedBy laws (A (nodeTwist T.σ u v ρ))
          (conjugate (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ))
            (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v ρ)) M)) := by
    intro u v hu hv M hM
    subst hu hv
    cases hM
    rfl
  exact key _ _ hin hout (mat k) hmat

/-- **An expression along a map of coupon types has the free coordinates of the expression**, when the matrix of the
image of every coupon is that of the coupon. -/
theorem freeCoord_mapSig (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
    (mat' : ∀ k, Matrix (WordIdx T.dim (S'.output k)) (WordIdx T.dim (S'.input k)) L.K)
    (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) (hmat : ∀ k, HEq (mat' (f k)) (mat k)) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (j : ℕ),
      T.FreeCoord laws mat' A ρ (Expr.mapSig f hin hout e) j ↔ T.FreeCoord laws mat A ρ e j
  | ρ, _, _, .coupon k, j => by
    rw [show Expr.mapSig f hin hout (.coupon k) = (hout k ▸ hin k ▸ Expr.coupon (f k) : Expr S' _ _) from rfl,
      T.freeCoord_cast mat' ρ (hin k) (hout k) (.coupon (f k)) j]
    exact and_congr Iff.rfl (T.liftNatural_congr mat mat' ρ k (f k) (hin k) (hout k) (hmat k))
  | _, _, _, .id _, _ => Iff.rfl
  | _, _, _, .read _, _ => Iff.rfl
  | ρ, _, _, .comp e e', j => by
    change (j = 0 ∨ (1 ≤ j ∧ j < 1 + Expr.arity (Expr.mapSig f hin hout e) ∧
        T.FreeCoord laws mat' A ρ (Expr.mapSig f hin hout e) (j - 1)) ∨
        (1 + Expr.arity (Expr.mapSig f hin hout e) ≤ j ∧
          T.FreeCoord laws mat' A ρ (Expr.mapSig f hin hout e') (j - 1 - Expr.arity (Expr.mapSig f hin hout e)))) ↔
      (j = 0 ∨ (1 ≤ j ∧ j < 1 + Expr.arity e ∧ T.FreeCoord laws mat A ρ e (j - 1)) ∨
        (1 + Expr.arity e ≤ j ∧ T.FreeCoord laws mat A ρ e' (j - 1 - Expr.arity e)))
    rw [Expr.arity_mapSig, freeCoord_mapSig mat mat' f hin hout hmat ρ e,
      freeCoord_mapSig mat mat' f hin hout hmat ρ e']
  | ρ, _, _, .tensor (v' := v') e e', j => by
    change (j = 0 ∨ (1 ≤ j ∧ j < 1 + Expr.arity (Expr.mapSig f hin hout e) ∧
        T.FreeCoord laws mat' A (leftLift T.σ v' ρ) (Expr.mapSig f hin hout e) (j - 1)) ∨
        (1 + Expr.arity (Expr.mapSig f hin hout e) ≤ j ∧
          T.FreeCoord laws mat' A ρ (Expr.mapSig f hin hout e') (j - 1 - Expr.arity (Expr.mapSig f hin hout e)))) ↔
      (j = 0 ∨ (1 ≤ j ∧ j < 1 + Expr.arity e ∧ T.FreeCoord laws mat A (leftLift T.σ v' ρ) e (j - 1)) ∨
        (1 + Expr.arity e ≤ j ∧ T.FreeCoord laws mat A ρ e' (j - 1 - Expr.arity e)))
    rw [Expr.arity_mapSig, freeCoord_mapSig mat mat' f hin hout hmat _ e,
      freeCoord_mapSig mat mat' f hin hout hmat ρ e']

variable {readers : Fin n → ℕ} {q d : ℕ} (CL : RecordCodeLegs R laws q) (code : R.Perms ↪ Fin d)
  (hr : ∀ a, readers a ≤ d) (op : Fin q → Fin q → Fin q → Fin q)

/-- **The legs of a family of labellings along a map of coupon types are copies** when those of the family are, the
matrix of the image of every coupon being that of the coupon. -/
theorem commutingLegs_mapSig (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
    (mat' : ∀ k, Matrix (WordIdx T.dim (S'.output k)) (WordIdx T.dim (S'.input k)) L.K)
    (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) (hmat : ∀ k, HEq (mat' (f k)) (mat k)) (ρ : H)
    {u v : List (Fin n)} (e : Expr S u v) {N : ℕ} (D : (Fin N → Fin q) → Prop)
    (lab : (Fin N → Fin q) → Expr.Labels R.Perms readers e)
    (h : T.CommutingLegs CL code hr mat A op ρ e D lab) :
    T.CommutingLegs CL code hr mat' A op ρ (Expr.mapSig f hin hout e) D
      (fun z => Expr.labelsMap R.Perms readers f hin hout e (lab z)) := by
  intro j hj hfree
  rw [Expr.arity_mapSig] at hj
  rw [T.freeCoord_mapSig mat mat' f hin hout hmat] at hfree
  obtain ⟨B, hBc, hB⟩ := h j hj hfree
  have hk : T.kindAt ρ (Expr.mapSig f hin hout e) j = T.kindAt ρ e j := by
    unfold kindAt
    rw [T.liftKinds_mapSig f hin hout ρ e]
  rw [hk]
  refine ⟨B, hBc, fun z hz => ?_⟩
  rw [Expr.encode_mapSig code hr f hin hout e (lab z)]
  exact hB z hz

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
