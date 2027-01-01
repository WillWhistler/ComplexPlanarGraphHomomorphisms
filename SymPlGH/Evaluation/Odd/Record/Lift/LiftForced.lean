module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntryLifted
public import SymPlGH.Evaluation.Odd.Record.RootColumn
public import SymPlGH.Evaluation.Odd.Record.RowsEvalEq
public import SymPlGH.Evaluation.Odd.Record.TwistRootTerm
public import SymPlGH.Evaluation.Odd.Record.TypeLift

/-!
# The forced labelling of a closed term with lifts

Section 12 (lists at the occurrences, the list `1` at gates, host passages, transports and junctions; the reading at
the character of the root pair), Section 14 (natural coupons carry only the identity list), read in the labelled frame
of Section 14 (all other selections are forced, inconsistent returns contributing zero).

For a closed expression with lifts, at the root lift `1`, with the twisted resolutions and the readers of the typed
letters:

* `LiftedLetters.cons_of_twRecord_ne_zero`: a labelling with a nonzero record is consistent and has the top list `1`;
* `LiftedLetters.twRecord_eq_rootRead`: the record of every labelling is the root reading of its full row at the
  column of the block of the reading;
* `LiftedLetters.FreeCoord`, `LiftedLetters.eq_of_cons_of_agree`: **consistent labellings are determined by their
  codes at the coordinates that consistency does not fix**: the labels of composites, tensor products and identities,
  the lists of reads and the labels of coupons natural at their lifts are fixed by consistency;
  `LiftedLetters.eq_of_cons_of_agrees`: in the form of agreement with two lists of coordinates (the variables of the
  text and the coordinates of the word nodes) that cover every coordinate not fixed by consistency;
* `routeLift_cons_of_ne_zero`, `routeLift_eq_rootRead`, `routeLift_eq_of_agrees`: the three statements for the lifted
  records of the route (`routeLiftRecord` over the typed datum, the untyped signature of the route and the twisted
  resolutions), the inputs `hcons`, `hroot` and `huniq` of `sum_agrees_eq_evalOL`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-! ## A nonzero record is consistent -/

/-- **A labelling with a nonzero record is consistent and has the top list `1`** (Sections 12 and 14): the
record vanishes off the consistent labels and at a root list other than `1`. -/
theorem cons_of_twRecord_ne_zero (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (e : Expr S [] [])
    (ℓ : Expr.Labels R.Perms readers e)
    (h : twRecord R laws T mat A readers (T.liftedReader readers hreaders) e ℓ ≠ 0) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1 e ℓ ∧ Expr.top e ℓ = 1 := by
  by_contra hn
  exact h (R.liftRecord_eq_zero_of_not_consistent laws T.dim T.σ (T.passage laws) mat A act readers
    (T.liftedReader readers hreaders) hA.one hA.mul hA.mul_adj hA.mul_hom hA.slotAction (T.passLeft_passage laws)
    (fun w b d g => wordPassageAt_twist hT hA w b d g)
    (fun l a i => T.twistedBy_liftedReader laws readers hreaders l a i) e ℓ hn)

/-! ## The record is the root reading of the full row -/

/-- **The record of a closed expression with lifts is the root reading of its full row at the block of the reading**
(Lemma 14.34): only the column of the block `c₀` on which the reading is the character contributes. -/
theorem twRecord_eq_rootRead {M : MoritaLines R laws} (W : WordLines M) (hsize : ∀ b, 0 < M.size b)
    (hA : TwistLaws R A act) {c₀ : Fin M.blocks} (h₀ : ∀ c, c ≠ c₀ → R.readOf (M.blockUnit c) = 0)
    (e : Expr S [] []) (ℓ : Expr.Labels R.Perms readers e) :
    twRecord R laws T mat A readers (T.liftedReader readers hreaders) e ℓ =
      M.rootRead hsize c₀ (W.fullRowOfL T readers hreaders mat A hsize 1 e ℓ 1 1 [] [] rfl rfl c₀) := by
  unfold twRecord twTerm
  rw [T.liftTerm_eq_leftExtend readers hreaders 1 e ℓ]
  refine (W.readRoot_eq_rows hsize (T.unitL laws mat A readers hreaders 1 e ℓ)
    (T.unitL_rightLin hA 1 e ℓ)).trans ?_
  rw [Finset.sum_eq_single c₀ (fun c _ hc => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => by
    rw [WordLines.rootConst_off laws c₀ h₀ c hc, mul_zero]) (by simp)]
  unfold MoritaLines.rootRead WordLines.fullRowOfL
  simp only [W.trueRowL_nil T readers hreaders hsize hA 1 e ℓ]

/-! ## Consistent labellings are determined by their free codes -/

variable (laws mat A) in
/-- **The coordinates fixed by consistency** (Section 14–3, Section 14): the labels of composites, tensor
products and identities, the lists of reads, and the labels of coupons natural at their lifts; the coordinates are
those of `Expr.encode`, at the lifts of the reference tree. -/
def FreeCoord : H → ∀ {u v : List (Fin n)}, Expr S u v → ℕ → Prop
  | ρ, _, _, .coupon k, j => j = 0 ∧ R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k
  | _, _, _, .id _, j => j = 0
  | _, _, _, .read _, j => j = 0
  | ρ, _, _, .comp f g, j => j = 0 ∨ (1 ≤ j ∧ j < 1 + Expr.arity f ∧ FreeCoord ρ f (j - 1)) ∨
      (1 + Expr.arity f ≤ j ∧ FreeCoord ρ g (j - 1 - Expr.arity f))
  | ρ, _, _, .tensor (v' := v') f g, j => j = 0 ∨
      (1 ≤ j ∧ j < 1 + Expr.arity f ∧ FreeCoord (leftLift T.σ v' ρ) f (j - 1)) ∨
      (1 + Expr.arity f ≤ j ∧ FreeCoord ρ g (j - 1 - Expr.arity f))

/-- Entry `1 + j` of `a :: (l₁ ++ l₂)` with `j < |l₁|` is entry `j` of `l₁`. -/
theorem getElem?_cons_append_left {α : Type} (a : α) (l₁ l₂ : List α) {j : ℕ} (hj : j < l₁.length) :
    (a :: (l₁ ++ l₂))[1 + j]? = l₁[j]? := by
  rw [Nat.add_comm, List.getElem?_cons_succ, List.getElem?_append_left hj]

/-- Entry `1 + |l₁| + j` of `a :: (l₁ ++ l₂)` is entry `j` of `l₂`. -/
theorem getElem?_cons_append_right {α : Type} (a : α) (l₁ l₂ : List α) (j : ℕ) :
    (a :: (l₁ ++ l₂))[1 + l₁.length + j]? = l₂[j]? := by
  rw [show 1 + l₁.length + j = (l₁.length + j) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by omega)]
  congr 1
  omega

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **Consistent labellings with equal codes at the coordinates not fixed by consistency are equal** (Lemma 13.27: all
other selections are forced): when every coordinate is fixed by consistency or is one of the coordinates
`fix`, two consistent labellings agreeing at those coordinates are equal. -/
theorem eq_of_cons_of_agree :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (fix : ℕ → Prop),
      (∀ j, j < Expr.arity e → fix j ∨ T.FreeCoord laws mat A ρ e j) →
      ∀ ℓ ℓ' : Expr.Labels R.Perms readers e,
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ →
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ' →
        (∀ j, fix j → (Expr.encode code hr e ℓ)[j]? = (Expr.encode code hr e ℓ')[j]?) → ℓ = ℓ'
  | ρ, _, _, .coupon k, fix, hcov, g, g', hc, hc', hag => by
      rcases hcov 0 (by simp [Expr.arity]) with hf | ⟨-, hnat⟩
      · have e0 := hag 0 hf
        simp only [Expr.encode, List.getElem?_cons_zero, Option.some.injEq] at e0
        exact code.injective e0
      · exact (hc hnat).trans (hc' hnat).symm
  | _, _, _, .id _, fix, hcov, g, g', hc, hc', hag => by
      rcases hcov 0 (by simp [Expr.arity]) with hf | -
      · have e0 := hag 0 hf
        simp only [Expr.encode, List.getElem?_cons_zero, Option.some.injEq] at e0
        exact code.injective e0
      · exact hc.trans hc'.symm
  | _, _, _, .read a, fix, hcov, ℓ, ℓ', hc, hc', hag => by
      have h1 : ℓ.1 = ℓ'.1 := hc.trans hc'.symm
      rcases hcov 1 (by simp [Expr.arity]) with hf | hfree
      · have e1 := hag 1 hf
        simp only [Expr.encode, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Expr.readerLetter] at e1
        have h2 : ℓ.2 = ℓ'.2 := Fin.castLE_injective (hr a) e1
        exact Prod.ext h1 h2
      · exact absurd hfree (by simp [FreeCoord])
  | ρ, _, _, .comp (v := v) (w := w) f g, fix, hcov, ℓ, ℓ', hc, hc', hag => by
      have hf : ℓ.2.1 = ℓ'.2.1 := by
        refine eq_of_cons_of_agree ρ f (fun j => fix (1 + j)) (fun j hj => ?_) ℓ.2.1 ℓ'.2.1 hc.1 hc'.1
          (fun j hj => ?_)
        · rcases hcov (1 + j) (by simp only [Expr.arity]; omega) with h | h
          · exact Or.inl h
          · right
            simp only [FreeCoord] at h
            rcases h with h | ⟨-, -, h⟩ | ⟨h1, -⟩
            · omega
            · simpa using h
            · omega
        · have e := hag (1 + j) hj
          by_cases hlt : j < Expr.arity f
          · simp only [Expr.encode] at e
            rw [getElem?_cons_append_left _ _ _ (by rw [Expr.length_encode]; exact hlt),
              getElem?_cons_append_left _ _ _ (by rw [Expr.length_encode]; exact hlt)] at e
            exact e
          · rw [List.getElem?_eq_none (by rw [Expr.length_encode]; omega),
              List.getElem?_eq_none (by rw [Expr.length_encode]; omega)]
      have hg : ℓ.2.2 = ℓ'.2.2 := by
        refine eq_of_cons_of_agree ρ g (fun j => fix (1 + Expr.arity f + j)) (fun j hj => ?_) ℓ.2.2 ℓ'.2.2 hc.2.1
          hc'.2.1 (fun j hj => ?_)
        · rcases hcov (1 + Expr.arity f + j) (by simp only [Expr.arity]; omega) with h | h
          · exact Or.inl h
          · right
            simp only [FreeCoord] at h
            rcases h with h | ⟨-, h2, -⟩ | ⟨-, h⟩
            · omega
            · omega
            · rwa [show 1 + Expr.arity f + j - 1 - Expr.arity f = j by omega] at h
        · have e := hag (1 + Expr.arity f + j) hj
          simp only [Expr.encode] at e
          have h1 := getElem?_cons_append_right (code ℓ.1) (Expr.encode code hr f ℓ.2.1) (Expr.encode code hr g ℓ.2.2) j
          have h2 := getElem?_cons_append_right (code ℓ'.1) (Expr.encode code hr f ℓ'.2.1)
            (Expr.encode code hr g ℓ'.2.2) j
          rw [Expr.length_encode] at h1 h2
          rw [h1, h2] at e
          exact e
      have hk : ℓ.1 = ℓ'.1 := by rw [hc.2.2, hc'.2.2, hf, hg]
      exact Prod.ext hk (Prod.ext hf hg)
  | ρ, _, _, .tensor (u := u) (v := v) (v' := v') f g, fix, hcov, ℓ, ℓ', hc, hc', hag => by
      have hf : ℓ.2.1 = ℓ'.2.1 := by
        refine eq_of_cons_of_agree (leftLift T.σ v' ρ) f (fun j => fix (1 + j)) (fun j hj => ?_) ℓ.2.1 ℓ'.2.1 hc.1
          hc'.1 (fun j hj => ?_)
        · rcases hcov (1 + j) (by simp only [Expr.arity]; omega) with h | h
          · exact Or.inl h
          · right
            simp only [FreeCoord] at h
            rcases h with h | ⟨-, -, h⟩ | ⟨h1, -⟩
            · omega
            · simpa using h
            · omega
        · have e := hag (1 + j) hj
          by_cases hlt : j < Expr.arity f
          · simp only [Expr.encode] at e
            rw [getElem?_cons_append_left _ _ _ (by rw [Expr.length_encode]; exact hlt),
              getElem?_cons_append_left _ _ _ (by rw [Expr.length_encode]; exact hlt)] at e
            exact e
          · rw [List.getElem?_eq_none (by rw [Expr.length_encode]; omega),
              List.getElem?_eq_none (by rw [Expr.length_encode]; omega)]
      have hg : ℓ.2.2 = ℓ'.2.2 := by
        refine eq_of_cons_of_agree ρ g (fun j => fix (1 + Expr.arity f + j)) (fun j hj => ?_) ℓ.2.2 ℓ'.2.2 hc.2.1
          hc'.2.1 (fun j hj => ?_)
        · rcases hcov (1 + Expr.arity f + j) (by simp only [Expr.arity]; omega) with h | h
          · exact Or.inl h
          · right
            simp only [FreeCoord] at h
            rcases h with h | ⟨-, h2, -⟩ | ⟨-, h⟩
            · omega
            · omega
            · rwa [show 1 + Expr.arity f + j - 1 - Expr.arity f = j by omega] at h
        · have e := hag (1 + Expr.arity f + j) hj
          simp only [Expr.encode] at e
          have h1 := getElem?_cons_append_right (code ℓ.1) (Expr.encode code hr f ℓ.2.1) (Expr.encode code hr g ℓ.2.2) j
          have h2 := getElem?_cons_append_right (code ℓ'.1) (Expr.encode code hr f ℓ'.2.1)
            (Expr.encode code hr g ℓ'.2.2) j
          rw [Expr.length_encode] at h1 h2
          rw [h1, h2] at e
          exact e
      have hk : ℓ.1 = ℓ'.1 := by rw [hc.2.2, hc'.2.2, hf, hg]
      exact Prod.ext hk (Prod.ext hf hg)

/-- If `l₁` is related entrywise to `l₂` by both `P` and `Q`, every entry of `l₁` has a partner satisfying both. -/
theorem getElem?_eq_of_forall₂ {α β : Type} {P Q : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ P l₁ l₂) (h' : List.Forall₂ Q l₁ l₂) : ∀ a ∈ l₁, ∃ b, P a b ∧ Q a b := by
  induction h with
  | nil => intro a ha; exact absurd ha List.not_mem_nil
  | cons hab _ ih =>
    intro a ha
    cases h' with
    | cons hq hrest =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨_, hab, hq⟩
      · exact ih hrest a ha

/-- **Consistent labellings agreeing with the tuple at the variables and with one turn tuple at the word coordinates
are equal** (Sections 12 and 14), when every coordinate is a variable, a word coordinate, or fixed by
consistency. -/
theorem eq_of_cons_of_agrees (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ps ws : List ℕ)
    (hcover : ∀ j, j < Expr.arity e → (j ∈ ps ∨ j ∈ ws) ∨ T.FreeCoord laws mat A ρ e j)
    (ℓ ℓ' : Expr.Labels R.Perms readers e) (y τ : List (Fin d))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
    (hc' : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ')
    (hy : Agrees code hr e ℓ ps y) (hy' : Agrees code hr e ℓ' ps y) (hτ : Agrees code hr e ℓ ws τ)
    (hτ' : Agrees code hr e ℓ' ws τ) : ℓ = ℓ' := by
  refine T.eq_of_cons_of_agree code hr ρ e (fun j => j ∈ ps ∨ j ∈ ws) hcover ℓ ℓ' hc hc' fun j hj => ?_
  rcases hj with hj | hj
  · obtain ⟨b, hb, hb'⟩ := getElem?_eq_of_forall₂ hy hy' j hj
    rw [hb, hb']
  · obtain ⟨b, hb, hb'⟩ := getElem?_eq_of_forall₂ hτ hτ' j hj
    rw [hb, hb']

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  {f : ℂ → L.K} {conj : L.K →+* L.K} (s : Letter → Equiv.Perm V) (C : EvenDatumCore K' e names dimOf)
  (laws : (TD.datum f conj).Laws) {A : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms} (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)

/-- **A lifted record of the route with a nonzero value is at a consistent labelling** (`hcons` of
`sum_agrees_eq_evalOL`; Sections 12 and 14). -/
theorem routeLift_cons_of_ne_zero (hA : TwistLaws (TD.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted TD f conj s) laws)
    (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignature C f conj) [] [])
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers E)
    (h : routeLiftRecord TD s laws C (twistedResolution (TD.datum f conj) A) readers hreaders 1 E ℓ ≠ 0) :
    (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
      ((routeLifted TD f conj s).passage laws) (routeMat C f conj) A act readers 1 E ℓ :=
  ((routeLifted TD f conj s).cons_of_twRecord_ne_zero hA hT E ℓ h).1

/-- **The lifted record of the route is the root reading of the full row at the block of the reading** (`hroot` of
`sum_agrees_eq_evalOL`; Lemma 14.34), at every labelling. -/
theorem routeLift_eq_rootRead {M : MoritaLines (TD.datum f conj) laws} (W : WordLines M)
    (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws (TD.datum f conj) A act) {c₀ : Fin M.blocks}
    (h₀ : ∀ c, c ≠ c₀ → (TD.datum f conj).readOf (M.blockUnit c) = 0)
    (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignature C f conj) [] [])
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers E) :
    routeLiftRecord TD s laws C (twistedResolution (TD.datum f conj) A) readers hreaders 1 E ℓ =
      M.rootRead hsize c₀ (W.fullRowOfL (routeLifted TD f conj s) readers hreaders (routeMat C f conj) A hsize 1 E ℓ
        1 1 [] [] rfl rfl c₀) :=
  (routeLifted TD f conj s).twRecord_eq_rootRead W hsize hA h₀ E ℓ

/-- **Consistent labellings of a closed expression of the route agreeing with a tuple at the variables and with a turn
tuple at the word coordinates are equal** (`huniq` of `sum_agrees_eq_evalOL`; Sections 12 and 14),
when every coordinate is a variable, a word coordinate, or fixed by consistency. -/
theorem routeLift_eq_of_agrees {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d)
    (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignature C f conj) [] []) (ps ws : List ℕ)
    (hcover : ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity E → (j ∈ ps ∨ j ∈ ws) ∨
      (routeLifted TD f conj s).FreeCoord laws (routeMat C f conj) A 1 E j)
    (ℓ ℓ' : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers E) (y τ : List (Fin d))
    (hc : (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
      ((routeLifted TD f conj s).passage laws) (routeMat C f conj) A act readers 1 E ℓ)
    (hc' : (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
      ((routeLifted TD f conj s).passage laws) (routeMat C f conj) A act readers 1 E ℓ')
    (hy : Agrees code hrL E ℓ ps y) (hy' : Agrees code hrL E ℓ' ps y) (hτ : Agrees code hrL E ℓ ws τ)
    (hτ' : Agrees code hrL E ℓ' ws τ) : ℓ = ℓ' :=
  (routeLifted TD f conj s).eq_of_cons_of_agrees code hrL 1 E ps ws hcover ℓ ℓ' y τ hc hc' hy hy' hτ hτ'

end SymPlGH.Record.Direct
