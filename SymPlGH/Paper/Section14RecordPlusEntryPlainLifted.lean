module

public import SymPlGH.Paper.Section14RecordPlusEntryPlainExprs
public import SymPlGH.Even.Direct.Compile.CompileCupNatural
public import SymPlGH.Even.Direct.Even.EvenRouteForced
public import SymPlGH.Evaluation.Odd.Record.TypeLift

/-!
# Plain maps at the lifted letters (Lemma 14.37, Section 14.10)

A matrix passing the reference of the datum between two typed words is plain between the passages of the datum
through them (`plain_wordPassage_of_passesReference`). The passage of an untyped word at a lift is that of its typed
word, so an untyped matrix whose reading on the typed words of two untyped words at two lifts passes the reference
is plain between the passages of the untyped words at these lifts (`plain_wordPassageAt_of_passesReference`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A matrix passing the reference is plain** between the passages of the datum through its two words. -/
theorem plain_wordPassage_of_passesReference (laws : R.Laws) {u v : List (Fin R.letters)}
    {f : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K} (h : PassesReference (R := R) u v f) :
    Plain (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v) f := by
  unfold Plain
  rw [wordPassage_c, wordPassage_c]
  ext ⟨y', s⟩ ⟨l, x⟩
  have e := h (l, x) (y', s)
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact (e.symm.trans (Finset.sum_congr rfl fun _ _ => rfl)).trans (Finset.sum_congr rfl fun _ _ => rfl)

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)

/-- **An untyped matrix whose reading on the typed words passes the reference is plain** between the passages of the
untyped words at their lifts. -/
theorem plain_wordPassageAt_of_passesReference (laws : R.Laws) {u v : List (Fin n)} (lu lv : H)
    (N : Matrix (WordIdx T.dim v) (WordIdx T.dim u) L.K)
    (h : PassesReference (R := R) (T.word u lu) (T.word v lv) (N.submatrix (T.wordEquiv v lv) (T.wordEquiv u lu))) :
    Plain (wordPassageAt T.σ (T.passage laws) u lu) (wordPassageAt T.σ (T.passage laws) v lv) N := by
  rw [T.wordPassageAt_eq_reindex laws u lu, T.wordPassageAt_eq_reindex laws v lv]
  have hp := (plain_wordPassage_of_passesReference laws h).reindex (T.wordEquiv u lu).symm (T.wordEquiv v lv).symm
    (PY₀ := (wordPassage (R.refPassage laws) (T.word u lu)).reindex (T.wordEquiv u lu).symm)
    (PV₀ := (wordPassage (R.refPassage laws) (T.word v lv)).reindex (T.wordEquiv v lv).symm) rfl rfl
  simpa using hp

/-- **A datum matrix read from a table at the typed words of two untyped words and passing the reference** makes the
untyped matrix read from the same table plain between the passages of the untyped words at the lifts. -/
theorem plain_of_table (laws : R.Laws) {u v : List (Fin n)} {lu lv : H} {tu tv : List (Fin R.letters)}
    (hu : tu = T.word u lu) (hv : tv = T.word v lv) {M : Matrix (WordIdx R.letterDim tv) (WordIdx R.letterDim tu) L.K}
    (hM : PassesReference (R := R) tu tv M) (F : List ℕ → List ℕ → L.K)
    (hMF : ∀ o i, M o i = F (idxList R.letterDim tv o) (idxList R.letterDim tu i))
    {N : Matrix (WordIdx T.dim v) (WordIdx T.dim u) L.K}
    (hNF : ∀ o i, N o i = F (idxList T.dim v o) (idxList T.dim u i)) :
    Plain (wordPassageAt T.σ (T.passage laws) u lu) (wordPassageAt T.σ (T.passage laws) v lv) N := by
  subst hu hv
  refine plain_wordPassageAt_of_passesReference T laws lu lv N ?_
  have e : N.submatrix (T.wordEquiv v lv) (T.wordEquiv u lu) = M := by
    ext o i
    rw [Matrix.submatrix_apply, hNF, hMF, T.idxList_wordEquiv v lv, T.idxList_wordEquiv u lu]
  rw [e]
  exact hM

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {R : Type} [Fintype R] [DecidableEq R]
variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  {f : ℂ → L.K} {conj : L.K →+* L.K} (s : Letter → Equiv.Perm R)

/-- **A coupon of the untyped datum whose typed coupon at a right lift is natural for every code is plain at that
right lift** between the passages of its words at their left lifts. -/
theorem routeLifted_plain_coupon (laws : (C.datum f conj).Laws) (C₀ : EvenDatumCore K' e names dimOf)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (φ : K' →+* L.K) (hφ : ∀ x, L.complexEmbedding (φ x) = e x)
    (k : Fin C₀.coupons) (ρ : Equiv.Perm R) (c : Fin C.coupons)
    (hcw : C.couponWords c = (typedWord s ((C₀.couponWords k).1.map (canonLetter names))
          ((LiftedCodes.walk s ((C₀.couponWords k).1.map (canonLetter names)))⁻¹ * ρ),
        typedWord s ((C₀.couponWords k).2.map (canonLetter names))
          ((LiftedCodes.walk s ((C₀.couponWords k).2.map (canonLetter names)))⁻¹ * ρ)))
    (hct : C.couponTable c = C₀.couponTable k) (hnat : C.CodeNatural c)
    {N : Matrix (WordIdx (routeLifted C f conj s).dim ((C₀.couponWords k).2.map C₀.lo))
      (WordIdx (routeLifted C f conj s).dim ((C₀.couponWords k).1.map C₀.lo)) L.K}
    (hN : ∀ o i, N o i = φ (C₀.couponTable k (idxList (routeLifted C f conj s).dim _ o)
      (idxList (routeLifted C f conj s).dim _ i))) :
    Plain (wordPassageAt (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws)
        ((C₀.couponWords k).1.map C₀.lo)
        (leftLift (routeLifted C f conj s).σ ((C₀.couponWords k).1.map C₀.lo) ρ))
      (wordPassageAt (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws)
        ((C₀.couponWords k).2.map C₀.lo)
        (leftLift (routeLifted C f conj s).σ ((C₀.couponWords k).2.map C₀.lo) ρ)) N := by
  refine plain_of_table (routeLifted C f conj s) laws (tu := (C.datum f conj).couponIn c)
    (tv := (C.datum f conj).couponOut c) ?_ ?_ (C.passesReference_tableCoupon hf c hnat)
    (fun o i => φ (C₀.couponTable k o i)) ?_ hN
  · rw [EvenDatumCore.datum_couponIn, hcw, leftLift, routeLifted_wordPerm C f conj s C₀,
      routeLifted_word C f conj s C₀]
  · rw [EvenDatumCore.datum_couponOut, hcw, leftLift, routeLifted_wordPerm C f conj s C₀,
      routeLifted_word C f conj s C₀]
  · intro o i
    rw [EvenDatumCore.coupon_entry C hf φ hφ c o i, hct]
    rfl

/-- **The genuine cup of an untyped letter is plain at every right lift.** -/
theorem routeLifted_plain_cup (laws : (C.datum f conj).Laws) (C₀ : EvenDatumCore K' e names dimOf)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (b : Fin (2 * names.length))
    (ρ : Equiv.Perm R) :
    Plain (wordPassageAt (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) []
        (leftLift (routeLifted C f conj s).σ [] ρ))
      (wordPassageAt (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) [b, dualAt b]
        (leftLift (routeLifted C f conj s).σ [b, dualAt b] ρ)) ((C₀.datum f conj).cup b) := by
  set l := leftLift (routeLifted C f conj s).σ [b, dualAt b] ρ
  refine plain_of_table (routeLifted C f conj s) laws (tu := [])
    (tv := [(routeLifted C f conj s).lo l b, (C.datum f conj).dual ((routeLifted C f conj s).lo l b)]) rfl ?_
    (fun p q => laws.cup_natural _ p q)
    (fun o _ => match o with
      | [p, q] => if p = q then 1 else 0
      | _ => 0) ?_ ?_
  · rw [routeLifted_dual C s mate l b]
    rfl
  · rintro ⟨x, y, ⟨⟩⟩ ⟨⟩
    rw [C.cupsGenuine hf]
    simp [idxList]
  · rintro ⟨x, y, ⟨⟩⟩ ⟨⟩
    exact (C₀.cupsGenuine hf₀ b x y).trans (by simp [idxList])

/-- **The genuine cap of an untyped letter is plain at every right lift.** -/
theorem routeLifted_plain_cap (laws : (C.datum f conj).Laws) (C₀ : EvenDatumCore K' e names dimOf)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (b : Fin (2 * names.length))
    (ρ : Equiv.Perm R) :
    Plain (wordPassageAt (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) [dualAt b, b]
        (leftLift (routeLifted C f conj s).σ [dualAt b, b] ρ))
      (wordPassageAt (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) []
        (leftLift (routeLifted C f conj s).σ [] ρ)) ((C₀.datum f conj).cap b) := by
  set l := leftLift (routeLifted C f conj s).σ [dualAt b, b] ρ
  set B := (routeLifted C f conj s).lo ((routeLifted C f conj s).σ (dualAt b) * l) b
  have hσ : (routeLifted C f conj s).σ b * ((routeLifted C f conj s).σ (dualAt b) * l) = l := by
    change s (untypedLetter b) * (s (untypedLetter (dualAt b)) * l) = l
    rw [untypedLetter_dualAt]
    have hm := mate (untypedLetter b)
    simp only [dualLetter] at hm ⊢
    rw [hm, mul_inv_cancel_left]
  refine plain_of_table (routeLifted C f conj s) laws (tu := [(C.datum f conj).dual B, B]) (tv := [])
    ?_ rfl (fun p q => laws.cap_natural _ p q)
    (fun _ i => match i with
      | [p, q] => if p = q then 1 else 0
      | _ => 0) ?_ ?_
  · rw [routeLifted_dual C s mate _ b, hσ]
    rfl
  · rintro ⟨⟩ ⟨x, y, ⟨⟩⟩
    rw [C.capsGenuine hf]
    simp [idxList]
  · rintro ⟨⟩ ⟨x, y, ⟨⟩⟩
    exact (C₀.capsGenuine hf₀ b x y).trans (by simp [idxList])

/-- Plainness transports along equalities of the untyped words, the lifts read from a common right lift. -/
theorem plain_ofHEq {n : ℕ} {H : Type} [Group H] {dim : Fin n → ℕ} (σ : Fin n → H)
    (P : H → ∀ a, RefPassage (C.datum f conj).Reg (Fin (dim a)) L.K) {u u' v v' : List (Fin n)}
    (hu : u = u') (hv : v = v') {ρ : H}
    {N : Matrix (WordIdx dim v) (WordIdx dim u) L.K} {N' : Matrix (WordIdx dim v') (WordIdx dim u') L.K}
    (h : HEq N N') (hN' : Plain (wordPassageAt σ P u' (leftLift σ u' ρ)) (wordPassageAt σ P v' (leftLift σ v' ρ)) N') :
    Plain (wordPassageAt σ P u (leftLift σ u ρ)) (wordPassageAt σ P v (leftLift σ v ρ)) N := by
  subst hu hv
  cases h
  exact hN'

/-- **A coupon of the untyped signature of the route is plain at every right lift** when, if it is a coupon of the
table, its typed coupons at every right lift are natural for every code: the genuine cups and caps always are. -/
theorem routeLifted_plainAt (laws : (C.datum f conj).Laws) (C₀ : EvenDatumCore K' e names dimOf)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (φ : K' →+* L.K) (hφ : ∀ x, L.complexEmbedding (φ x) = e x)
    (k : Fin (routeSignature C₀ f conj).coupons)
    (hnat : ∀ (h : k.val < C₀.coupons) (ρ : Equiv.Perm R), ∃ c : Fin C.coupons,
      C.couponWords c = (typedWord s ((C₀.couponWords ⟨k.val, h⟩).1.map (canonLetter names))
          ((LiftedCodes.walk s ((C₀.couponWords ⟨k.val, h⟩).1.map (canonLetter names)))⁻¹ * ρ),
        typedWord s ((C₀.couponWords ⟨k.val, h⟩).2.map (canonLetter names))
          ((LiftedCodes.walk s ((C₀.couponWords ⟨k.val, h⟩).2.map (canonLetter names)))⁻¹ * ρ)) ∧
      C.couponTable c = C₀.couponTable ⟨k.val, h⟩ ∧ C.CodeNatural c) :
    PlainAt (routeLifted C f conj s).dim (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws)
      (routeMat C₀ f conj) (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := routeSignature C₀ f conj) k) := by
  intro ρ
  show Plain _ _ (routeMat C₀ f conj k)
  by_cases h1 : k.val < C₀.coupons
  · have h1' : k.val < (C₀.datum f conj).coupons := h1
    obtain ⟨c, hcw, hct, hn⟩ := hnat h1 ρ
    refine plain_ofHEq C (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws)
      (u' := (C₀.couponWords ⟨k.val, h1⟩).1.map C₀.lo) (v' := (C₀.couponWords ⟨k.val, h1⟩).2.map C₀.lo)
      (by simp only [routeSignature, RecordDatum.signature]; simp only [h1', dite_true]; rfl)
      (by simp only [routeSignature, RecordDatum.signature]; simp only [h1', dite_true]; rfl)
      (RecordDatum.signatureMat_heq_coupon (C₀.datum f conj) k h1)
      (routeLifted_plain_coupon C s laws C₀ hf φ hφ ⟨k.val, h1⟩ ρ c hcw hct hn
        (fun o i => EvenDatumCore.coupon_entry C₀ hf₀ φ hφ ⟨k.val, h1⟩ o i))
  have h1' : ¬ k.val < (C₀.datum f conj).coupons := h1
  by_cases h2 : k.val < C₀.coupons + 2 * names.length
  · have h2' : k.val < (C₀.datum f conj).coupons + (C₀.datum f conj).letters := h2
    exact plain_ofHEq C (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) (u' := [])
      (v' := [⟨k.val - C₀.coupons, by omega⟩, dualAt ⟨k.val - C₀.coupons, by omega⟩])
      (by simp only [routeSignature, RecordDatum.signature]; simp only [h1', h2', dite_true, dite_false]; rfl)
      (by simp only [routeSignature, RecordDatum.signature]; simp only [h1', h2', dite_true, dite_false]; rfl)
      (RecordDatum.signatureMat_heq_cup (C₀.datum f conj) k h1 h2)
      (routeLifted_plain_cup C s laws C₀ mate hf₀ hf _ ρ)
  have h2' : ¬ k.val < (C₀.datum f conj).coupons + (C₀.datum f conj).letters := h2
  have hk : k.val < C₀.coupons + 2 * names.length + 2 * names.length := k.2
  exact plain_ofHEq C (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws)
    (u' := [dualAt ⟨k.val - C₀.coupons - 2 * names.length, by omega⟩,
      ⟨k.val - C₀.coupons - 2 * names.length, by omega⟩]) (v' := [])
    (by simp only [routeSignature, RecordDatum.signature]; simp only [h1', h2', dite_false]; rfl)
    (by simp only [routeSignature, RecordDatum.signature]; simp only [h1', h2', dite_false]; rfl)
    (RecordDatum.signatureMat_heq_cap (C₀.datum f conj) k h1 h2)
    (routeLifted_plain_cap C s laws C₀ mate hf₀ hf _ ρ)

end SymPlGH.Record.Direct
