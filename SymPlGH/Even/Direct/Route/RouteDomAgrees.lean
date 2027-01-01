module

public import SymPlGH.Even.Direct.ConsistentCompletion
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftForced

/-!
# The tuples read by the consistent labellings lie in the domain of the entry

Lemma 14.34 (the record with lifts vanishes off the domain of the entry), Lemmas 14.36 and 14.37, read
in the labelled frame of Lemma 14.24.

The code of a labelling has at every coordinate a symbol that fits the kind of the coordinate: the code of a slot
permutation at a label of a node, a number below the slots of the letter at a reader slot (`forall₂_kindIdx_encode`).
A consistent labelling has the list `1` at every coupon natural at its lift (`encode_couponLifts_of_consistent`). So
the tuple a consistent labelling reads at the coordinates of the variables lies in the domain of the entry
(`routeDom_of_consistent_agrees`), and the record with lifts, summed over the labellings reading a tuple off the
domain, vanishes (`LiftedLetters.sum_agrees_twRecord_eq_zero`): a labelling with a nonzero record is consistent
(`LiftedLetters.cons_of_twRecord_ne_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram RouteDom LabelDecodesL kindCode)

variable {n : ℕ} {S : CouponSignature n}

namespace Expr

variable {G : Type} {readers : Fin n → ℕ} {d : ℕ} (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **The code of a labelling fits the kinds of its coordinates**: at a coordinate of kind `kindCode k` the symbol
decodes at `k` (a code of a slot permutation at a label of a node, a number below `readers a` at a reader slot of
the letter `a`). -/
theorem forall₂_kindIdx_encode : ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Labels G readers e),
    List.Forall₂ (fun κ t => ∀ k, κ = kindCode k → LabelDecodesL readers code k t) (kindIdx e)
      (encode code hr e ℓ)
  | _, _, .coupon _, g => List.Forall₂.cons (node g) List.Forall₂.nil
  | _, _, .id _, g => List.Forall₂.cons (node g) List.Forall₂.nil
  | _, _, .read a, ℓ => List.Forall₂.cons (node ℓ.1) (List.Forall₂.cons (fun k hk => by
      cases k with
      | none => exact absurd hk (Fin.succ_ne_zero a)
      | some b =>
          obtain rfl : a = b := Fin.succ_injective _ hk
          exact ℓ.2.isLt) List.Forall₂.nil)
  | _, _, .comp f g, ℓ => List.Forall₂.cons (node ℓ.1)
      (List.rel_append (forall₂_kindIdx_encode f ℓ.2.1) (forall₂_kindIdx_encode g ℓ.2.2))
  | _, _, .tensor f g, ℓ => List.Forall₂.cons (node ℓ.1)
      (List.rel_append (forall₂_kindIdx_encode f ℓ.2.1) (forall₂_kindIdx_encode g ℓ.2.2))
where
  /-- The code of a slot permutation decodes at the kind of a label of a node. -/
  node (g : G) : ∀ k, (0 : Fin (n + 1)) = kindCode k → LabelDecodesL readers code k (code g) := fun k hk => by
    cases k with
    | none => exact ⟨g, rfl⟩
    | some a => exact absurd hk.symm (Fin.succ_ne_zero a)

/-- **The symbol of the code of a labelling at a coordinate of kind `kindCode k` decodes at `k`.** -/
theorem labelDecodesL_of_encode {u v : List (Fin n)} (e : Expr S u v) (ℓ : Labels G readers e) {p : ℕ}
    {k : Option (Fin n)} {t : Fin d} (hk : (kindIdx e)[p]? = some (kindCode k))
    (ht : (encode code hr e ℓ)[p]? = some t) : LabelDecodesL readers code k t := by
  have h := forall₂_kindIdx_encode code hr e ℓ
  have hp : p < (kindIdx e).length := (List.getElem?_eq_some_iff.mp hk).1
  have hp' : p < (encode code hr e ℓ).length := (List.getElem?_eq_some_iff.mp ht).1
  have hget := (List.forall₂_iff_get.mp h).2 p hp hp'
  simp only [List.get_eq_getElem] at hget
  have e1 : (kindIdx e)[p] = kindCode k := Option.some.inj ((List.getElem?_eq_getElem hp).symm.trans hk)
  have e2 : (encode code hr e ℓ)[p] = t := Option.some.inj ((List.getElem?_eq_getElem hp').symm.trans ht)
  rw [← e2]
  exact hget k e1

end Expr

namespace RecordDatum

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L) {H : Type} [Group H]

/-- **A consistent labelling has the list `1` at every coupon natural at its lift** (Lemmas 13.27 and 14.24): the
consistency at a coupon is the condition that a coupon natural at its lift carries `1`. -/
theorem encode_couponLifts_of_consistent (laws : R.Laws) (dim : Fin n → ℕ) (σ : Fin n → H)
    (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (B : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms) {readers : Fin n → ℕ} {d : ℕ}
    (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
      R.LiftConsistentNode laws dim σ P mat B act readers ρ e ℓ →
      ∀ t ∈ Expr.couponLifts σ ρ e, R.LiftNatural laws dim σ P mat B t.2.2 t.2.1 →
        (Expr.encode code hr e ℓ)[t.1]? = some (code 1)
  | ρ, _, _, .coupon k, g, h, t, ht, hn => by
      simp only [Expr.couponLifts, List.mem_singleton] at ht
      subst ht
      have hg : g = 1 := h hn
      subst hg
      rfl
  | _, _, _, .id _, _, _, t, ht, _ => by simp [Expr.couponLifts] at ht
  | _, _, _, .read _, _, _, t, ht, _ => by simp [Expr.couponLifts] at ht
  | ρ, _, _, .comp f g, ℓ, h, t, ht, hn => by
      simp only [Expr.couponLifts, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
      · have h1 := (Expr.couponLifts_spec σ ρ f t' ht').1
        have hf := encode_couponLifts_of_consistent laws dim σ P mat B act code hr ρ f ℓ.2.1 h.1 t' ht' hn
        change (code ℓ.1 :: (Expr.encode code hr f ℓ.2.1 ++ Expr.encode code hr g ℓ.2.2))[t'.1 + 1]? = _
        rw [List.getElem?_cons_succ, List.getElem?_append_left (by rw [Expr.length_encode]; exact h1)]
        exact hf
      · have hg := encode_couponLifts_of_consistent laws dim σ P mat B act code hr ρ g ℓ.2.2 h.2.1 t' ht' hn
        change (code ℓ.1 :: (Expr.encode code hr f ℓ.2.1 ++ Expr.encode code hr g ℓ.2.2))[t'.1 +
          (1 + Expr.arity f)]? = _
        rw [← Expr.length_encode code hr f ℓ.2.1, SymPlGH.Record.Direct.getElem?_kindIdx_append_right]
        exact hg
  | ρ, _, _, .tensor (v' := v') f g, ℓ, h, t, ht, hn => by
      simp only [Expr.couponLifts, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
      · have h1 := (Expr.couponLifts_spec σ (leftLift σ v' ρ) f t' ht').1
        have hf := encode_couponLifts_of_consistent laws dim σ P mat B act code hr (leftLift σ v' ρ) f ℓ.2.1
          h.1 t' ht' hn
        change (code ℓ.1 :: (Expr.encode code hr f ℓ.2.1 ++ Expr.encode code hr g ℓ.2.2))[t'.1 + 1]? = _
        rw [List.getElem?_cons_succ, List.getElem?_append_left (by rw [Expr.length_encode]; exact h1)]
        exact hf
      · have hg := encode_couponLifts_of_consistent laws dim σ P mat B act code hr ρ g ℓ.2.2 h.2.1 t' ht' hn
        change (code ℓ.1 :: (Expr.encode code hr f ℓ.2.1 ++ Expr.encode code hr g ℓ.2.2))[t'.1 +
          (1 + Expr.arity f)]? = _
        rw [← Expr.length_encode code hr f ℓ.2.1, SymPlGH.Record.Direct.getElem?_kindIdx_append_right]
        exact hg

end RecordDatum

section Domain

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L) {H : Type} [Group H]

/-- **The tuple a consistent labelling reads at the coordinates of the variables lies in the domain of the entry**
(Lemmas 14.24, 14.36 and 14.37): one symbol per variable; each fits the kind of its variable, the kind
of the coordinate of the variable (`kindIdx_vars`); at an occurrence whose coupon is natural at its right lift the
code of `1`, the occurrence sitting at a coupon of the expansion at that lift (`occLifts_couponLifts`). -/
theorem routeDom_of_consistent_agrees (laws : R.Laws) (dim : Fin n → ℕ) (σ : Fin n → H)
    (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (B : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms) {readers : Fin n → ℕ} {d : ℕ}
    (code : R.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d) (X : CompressedExpansion S) (ws : WordProgram)
    (outP : CExpr S → H)
    (houtP : ∀ (g : CExpr S) {E : Σ u v, OExpr S u v} {qs : List ℕ},
      CExpr.expandVars X ws g = some (E, qs) → outP g = wordPerm σ E.2.1)
    {c : CExpr S} {e : OExpr S [] []} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))
    {y : List (Fin d)} (ℓ : Expr.Labels R.Perms readers e)
    (hc : R.LiftConsistentNode laws dim σ P mat B act readers 1 e ℓ) (hy : Agrees code hrL e ℓ ps y) :
    RouteDom readers code (fun k ρ => R.LiftNatural laws dim σ P mat B ρ k) outP c y := by
  have hlk : (CExpr.varKinds c).length = ps.length := CExpr.length_varKinds X ws c hE
  have hly : ps.length = y.length := hy.length_eq
  have hkv := SymPlGH.Record.Direct.kindIdx_vars X ws c hE
  -- the symbol of `y` at a variable is the code of the labelling at the coordinate of the variable
  have hyj : ∀ j (hj : j < ps.length) (hj' : j < y.length),
      (Expr.encode code hrL e ℓ)[ps[j]]? = some y[j] := fun j hj hj' => by
    have h := (List.forall₂_iff_get.mp hy).2 j hj hj'
    simpa only [List.get_eq_getElem] using h
  refine ⟨by rw [hlk, hly], fun j k t hk ht => ?_, fun j k ρ hocc hnat => ?_⟩
  · have hj' : j < y.length := (List.getElem?_eq_some_iff.mp ht).1
    have hj : j < ps.length := by omega
    have hjk : j < (CExpr.varKinds c).length := by omega
    have hkind : (Expr.kindIdx e)[ps[j]]? = some (kindCode k) := by
      have h := (List.forall₂_iff_get.mp hkv).2 j hjk hj
      simp only [List.get_eq_getElem] at h
      rwa [Option.some.inj ((List.getElem?_eq_getElem hjk).symm.trans hk)] at h
    have htj : y[j] = t := Option.some.inj ((List.getElem?_eq_getElem hj').symm.trans ht)
    have h := hyj j hj hj'
    rw [htj] at h
    exact Expr.labelDecodesL_of_encode code hrL e ℓ hkind h
  · obtain ⟨p, hp, hpc⟩ := occLifts_couponLifts σ X ws outP houtP c hE 1 j k ρ hocc
    have hj : j < ps.length := (List.getElem?_eq_some_iff.mp hp).1
    have hj' : j < y.length := by omega
    have hpj : ps[j] = p := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hp)
    have h1 := R.encode_couponLifts_of_consistent laws dim σ P mat B act code hrL 1 e ℓ hc (p, k, ρ) hpc hnat
    have h2 := hyj j hj hj'
    rw [hpj, h1] at h2
    rw [List.getElem?_eq_getElem hj', ← Option.some.inj h2]

end Domain

namespace LiftedLetters

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters R n H) {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

open Classical in
/-- **Off the domain of the entry the record with lifts sums to zero over the labellings reading the tuple**
(Lemmas 14.24 and 14.34: inconsistent returns contribute zero): a labelling with a nonzero record is consistent
(`cons_of_twRecord_ne_zero`), so the tuple it reads lies in the domain (`routeDom_of_consistent_agrees`). -/
theorem sum_agrees_twRecord_eq_zero (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {d : ℕ}
    (code : R.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d) (X : CompressedExpansion S) (ws : WordProgram)
    (outP : CExpr S → H)
    (houtP : ∀ (g : CExpr S) {E : Σ u v, OExpr S u v} {qs : List ℕ},
      CExpr.expandVars X ws g = some (E, qs) → outP g = wordPerm T.σ E.2.1)
    {c : CExpr S} {e : OExpr S [] []} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))
    {y : List (Fin d)}
    (hy : ¬ RouteDom readers code (fun k ρ => R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) outP c y) :
    ∑ ℓ, (if Agrees code hrL e ℓ ps y then
      twRecord R laws T mat A readers (T.liftedReader readers hreaders) e ℓ else 0) = 0 := by
  refine Finset.sum_eq_zero fun ℓ _ => ?_
  by_cases hag : Agrees code hrL e ℓ ps y
  · rw [ite_eq_left hag]
    by_contra h0
    exact hy (routeDom_of_consistent_agrees R laws T.dim T.σ (T.passage laws) mat A act code hrL X ws outP houtP hE
      ℓ (T.cons_of_twRecord_ne_zero hA hT e ℓ h0).1 hag)
  · rw [ite_eq_right hag]

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
