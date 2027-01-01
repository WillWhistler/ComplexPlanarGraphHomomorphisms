module

public import SymPlGH.Even.Direct.Route.RouteSelections

/-!
# The selection laws of the typed datum

Lemmas 13.25, 14.24, 14.34 and 14.37 (the coupons of the typed datum: every coupon of the route at every right lift,
and
the retypings).

At the typed datum the summed letters are the typed copies of the rail letters, at every lift (`typedSm`): a typed
letter is summed exactly when its untyped letter is a rail letter (`typedSm_lo`, `typedSm_routeLifted`), and the dual
of a summed letter is summed (`typedSm_dual`).

Every coupon of the typed datum is the typed coupon of a coupon of the route at a right lift, a retyping, a genuine cup
or a genuine cap (`typedCoupon_cases`); a typed coupon of the route has the typed words of its key (`typedTable_input`,
`typedTable_output`). So:

* the carrying coupons keep the selected parts off the summed letters (`typedCouponSelS`), given the clause at the
  typed passages of the dual rails: the typed COPY coupons and the genuine cups of the rail letters output summed
  letters only, and the genuine caps output none (Lemma 14.37);
* every coupon carries the positions off the summed letters (`typedCouponFlowS`): a typed passage of a rail keeps the
  untyped letter it passes and moves a typed rail letter to a typed copy of it, a typed letter transport moves a summed
  current only to a summed current, a retyping keeps its untyped letter, and the typed occurrences have no input or as
  many input letters as output letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The summed letters and the coupons of the typed datum -/

section Typed

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]

variable (κ V) in
/-- **The summed letters of the typed datum** (Lemma 14.37): the typed copies of the rail letters, at every lift. -/
def typedSm (b : Fin (2 * (typedNames V κ.names).length)) : Bool :=
  decide (untypedOfTyped (V := V) (κ := κ) b ∈ κ.railLetters)

variable (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (f : ℂ → L.K) (conj : L.K →+* L.K)
  {s : Letter → Equiv.Perm V} {T : ReplayTable L.K} (H : RouteCoupons κ (T := T) C) (hTC : TypedCouponsOf TD s C)

/-- **A typed letter is summed exactly when its letter is a rail letter.** -/
theorem typedSm_lo {x : Letter} (hx : x.1 ∈ κ.names) (l : Equiv.Perm V) :
    typedSm κ V (TD.lo (typedLetter s x l)) = decide (x ∈ κ.railLetters) := by
  unfold typedSm
  rw [untypedOfTyped_lo TD hx s l]

/-- **A typed copy of the canonical letter of a letter is summed exactly when that canonical letter is a rail
letter.** -/
theorem typedSm_canon (hn : 0 < κ.names.length) (y : Letter) (l : Equiv.Perm V) :
    typedSm κ V (TD.lo (typedLetter s (canonLetter κ.names y) l)) = decide (canonLetter κ.names y ∈ κ.railLetters) :=
  typedSm_lo TD (canonName_mem hn y.1) l

/-- **A lifted letter of the route is summed exactly when its datum letter is a rail letter** (Lemma 14.37). -/
theorem typedSm_routeLifted (j : Fin (2 * κ.names.length)) (l : Equiv.Perm V) :
    typedSm κ V ((routeLifted TD f conj s).lo l j) = RouteCoupons.routeSm κ j := by
  change typedSm κ V (TD.lo (typedLetter s (untypedLetter j) l)) = _
  rw [typedSm_lo TD (List.getElem_mem _) l]
  rfl

/-- **The dual of a typed rail letter is a typed rail letter** when the rail letters are closed under duality. -/
theorem typedSm_dual (railDual : ∀ a ∈ κ.railLetters, (a.1, !a.2) ∈ κ.railLetters)
    (b : Fin (2 * (typedNames V κ.names).length)) (hb : typedSm κ V b = true) :
    typedSm κ V ((TD.datum f conj).dual b) = true := by
  have e : untypedOfTyped (V := V) (κ := κ) ((TD.datum f conj).dual b) =
      ((untypedOfTyped (V := V) (κ := κ) b).1, !(untypedOfTyped (V := V) (κ := κ) b).2) := by
    rw [TD.datum_dual]
    unfold untypedOfTyped
    rw [untypedLetter_dualAt]
  unfold typedSm at hb ⊢
  rw [e]
  exact decide_eq_true (railDual _ (of_decide_eq_true hb))

/-- **The summed letters of a route datum are its rail letters**, read at the canonical letter. -/
theorem routeSm_lo_eq (w : Letter) :
    RouteCoupons.routeSm κ (C.lo w) = decide (canonLetter κ.names w ∈ κ.railLetters) := by
  unfold RouteCoupons.routeSm
  rw [← C.lo_canonLetter w, RouteCoupons.nameLetterOf_lo (C := C) (canonName_mem C.names_pos w.1)]

/-- The typed coupon of a coupon of the typed datum at its numbering. -/
theorem num_typedCouponOf (c : Fin TD.coupons) : hTC.num (typedCouponOf TD hTC c) = c := by
  unfold typedCouponOf TypedCouponsOf.num
  simp

/-- **Every coupon of the typed datum is a typed coupon, a genuine cup or a genuine cap** (Lemma 13.25): the typed
coupon of a coupon of the route at a right lift or a retyping. -/
theorem typedCoupon_cases (k : Fin (TD.datum f conj).signature.coupons) :
    (∃ c : TypedCoupon V C.coupons κ.names, k = TD.tableCoupon f conj (hTC.num c)) ∨
      (∃ b : Fin (TD.datum f conj).letters, k = datumCup (TD.datum f conj) b) ∨
        ∃ b : Fin (TD.datum f conj).letters, k = datumCap (TD.datum f conj) b := by
  rcases TD.datum_coupon_cases f conj k with ⟨k₀, rfl⟩ | h | h
  · exact Or.inl ⟨typedCouponOf TD hTC k₀, by rw [num_typedCouponOf]⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- **The input word of a typed coupon** in the signature of the typed datum. -/
theorem typedTable_input (c : TypedCoupon V C.coupons κ.names) :
    (TD.datum f conj).signature.input (TD.tableCoupon f conj (hTC.num c)) =
      (typedCouponWords s C.couponWords c).1.map TD.lo := by
  rw [TD.tableCoupon_input, (hTC.num_spec c).1]

/-- **The output word of a typed coupon** in the signature of the typed datum. -/
theorem typedTable_output (c : TypedCoupon V C.coupons κ.names) :
    (TD.datum f conj).signature.output (TD.tableCoupon f conj (hTC.num c)) =
      (typedCouponWords s C.couponWords c).2.map TD.lo := by
  rw [TD.tableCoupon_output, (hTC.num_spec c).1]

/-- A letter of a typed word is a typed letter of a letter of the word. -/
theorem mem_map_typedWord : ∀ {w : Word} {μ : Equiv.Perm V} {a : Fin (2 * (typedNames V κ.names).length)},
    a ∈ (typedWord s w μ).map TD.lo → ∃ y ∈ w, ∃ μ' : Equiv.Perm V, a = TD.lo (typedLetter s y μ')
  | [], _, _, h => by simp [typedWord] at h
  | x :: w, μ, a, h => by
      simp only [typedWord, List.map_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨x, List.mem_cons_self, μ, rfl⟩
      · obtain ⟨y, hy, μ', rfl⟩ := mem_map_typedWord h
        exact ⟨y, List.mem_cons_of_mem _ hy, μ', rfl⟩

/-- **A letter of the output word of the typed coupon of a coupon of the route is a typed copy of the canonical letter
of a letter of the output word of its key.** -/
theorem mem_typedTable_output {k₀ : Fin C.coupons} {ρ : Equiv.Perm V} {a : Fin (2 * (typedNames V κ.names).length)}
    (ha : a ∈ (TD.datum f conj).signature.output (TD.tableCoupon f conj (hTC.num (.inl (k₀, ρ))))) :
    ∃ y ∈ (κ.words (T := T) (H.idxKey k₀)).2, ∃ μ : Equiv.Perm V,
      a = TD.lo (typedLetter s (canonLetter κ.names y) μ) := by
  rw [typedTable_output] at ha
  obtain ⟨y', hy', μ, rfl⟩ := mem_map_typedWord TD ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
  rw [H.idxKey_words] at hy
  exact ⟨y, hy, μ, rfl⟩

/-- **The input word of the typed coupon of a coupon of the route is the typed word of the canonical letters of the
input word of its key**, at the left lift of that word (Lemma 13.25: `b = σ_Y⁻¹ ρ`). -/
theorem typedTable_input_key (k₀ : Fin C.coupons) (ρ : Equiv.Perm V) :
    (TD.datum f conj).signature.input (TD.tableCoupon f conj (hTC.num (.inl (k₀, ρ)))) =
      (typedWord s ((κ.words (T := T) (H.idxKey k₀)).1.map (canonLetter κ.names))
        ((LiftedCodes.walk s ((κ.words (T := T) (H.idxKey k₀)).1.map (canonLetter κ.names)))⁻¹ * ρ)).map TD.lo := by
  refine (typedTable_input TD f conj hTC _).trans ?_
  change List.map TD.lo (typedWord s ((C.couponWords k₀).1.map (canonLetter κ.names))
    ((LiftedCodes.walk s ((C.couponWords k₀).1.map (canonLetter κ.names)))⁻¹ * ρ)) = _
  rw [H.idxKey_words]

/-- **The output word of the typed coupon of a coupon of the route is the typed word of the canonical letters of the
output word of its key**, at the left lift of that word (Lemma 13.25: `a = σ_V⁻¹ ρ`). -/
theorem typedTable_output_key (k₀ : Fin C.coupons) (ρ : Equiv.Perm V) :
    (TD.datum f conj).signature.output (TD.tableCoupon f conj (hTC.num (.inl (k₀, ρ)))) =
      (typedWord s ((κ.words (T := T) (H.idxKey k₀)).2.map (canonLetter κ.names))
        ((LiftedCodes.walk s ((κ.words (T := T) (H.idxKey k₀)).2.map (canonLetter κ.names)))⁻¹ * ρ)).map TD.lo := by
  refine (typedTable_output TD f conj hTC _).trans ?_
  change List.map TD.lo (typedWord s ((C.couponWords k₀).2.map (canonLetter κ.names))
    ((LiftedCodes.walk s ((C.couponWords k₀).2.map (canonLetter κ.names)))⁻¹ * ρ)) = _
  rw [H.idxKey_words]

/-- **The retypings carry no position.** -/
theorem typedCarries_retype (x : Fin κ.names.length × Bool × Equiv.Perm V × Equiv.Perm V) :
    typedCarries TD f conj H hTC (TD.tableCoupon f conj (hTC.num (.inr x))) = false := by
  have h₁ : ((TD.tableCoupon f conj (hTC.num (.inr x))) : ℕ) < TD.coupons := (hTC.num (.inr x)).isLt
  unfold typedCarries
  rw [dite_eq_left h₁]
  have hc : (⟨((TD.tableCoupon f conj (hTC.num (.inr x))) : ℕ), h₁⟩ : Fin TD.coupons) = hTC.num (.inr x) := rfl
  rw [hc, typedCouponOf_num]

/-- **The genuine cup of a typed letter carries positions exactly at a typed rail letter.** -/
theorem typedCarries_cup (b : Fin (TD.datum f conj).letters) :
    typedCarries TD f conj H hTC (datumCup (TD.datum f conj) b) = typedSm κ V b := by
  have hlt : b.val < 2 * (typedNames V κ.names).length := b.isLt
  have h₁ : ¬ (datumCup (TD.datum f conj) b).val < TD.coupons := by
    change ¬ TD.coupons + b.val < TD.coupons
    omega
  have h₂ : (datumCup (TD.datum f conj) b).val < TD.coupons + 2 * (typedNames V κ.names).length := by
    change TD.coupons + b.val < TD.coupons + 2 * (typedNames V κ.names).length
    omega
  unfold typedCarries
  rw [dite_eq_right h₁, dite_eq_left h₂]
  have e : (⟨(datumCup (TD.datum f conj) b).val - TD.coupons, by omega⟩ : Fin (2 * (typedNames V κ.names).length)) =
      b := by
    apply Fin.ext
    change TD.coupons + b.val - TD.coupons = b.val
    omega
  rw [e]
  rfl

/-- **The genuine caps carry positions** (their output is empty). -/
theorem typedCarries_cap (b : Fin (TD.datum f conj).letters) :
    typedCarries TD f conj H hTC (datumCap (TD.datum f conj) b) = true := by
  have hlt : b.val < 2 * (typedNames V κ.names).length := b.isLt
  have h₁ : ¬ (datumCap (TD.datum f conj) b).val < TD.coupons := by
    change ¬ TD.coupons + 2 * (typedNames V κ.names).length + b.val < TD.coupons
    omega
  have h₂ : ¬ (datumCap (TD.datum f conj) b).val < TD.coupons + 2 * (typedNames V κ.names).length := by
    change ¬ TD.coupons + 2 * (typedNames V κ.names).length + b.val < TD.coupons + 2 * (typedNames V κ.names).length
    omega
  unfold typedCarries
  rw [dite_eq_right h₁, dite_eq_right h₂]

/-- **The output letters of a typed coupon of a key whose output letters are rail letters are summed.** -/
theorem typedSm_of_railOutput (railNames : ∀ a ∈ κ.railLetters, a.1 ∈ κ.names) {k₀ : Fin C.coupons}
    (hrail : ∀ y ∈ (κ.words (T := T) (H.idxKey k₀)).2, y ∈ κ.railLetters) (ρ : Equiv.Perm V)
    {a : Fin (2 * (typedNames V κ.names).length)}
    (ha : a ∈ (TD.datum f conj).signature.output (TD.tableCoupon f conj (hTC.num (.inl (k₀, ρ))))) :
    typedSm κ V a = true := by
  obtain ⟨y, hy, μ, rfl⟩ := mem_typedTable_output TD f conj H hTC ha
  have hc : canonLetter κ.names y = y := Prod.ext (canonName_of_mem (railNames y (hrail y hy))) rfl
  rw [typedSm_canon TD C.names_pos y μ, hc]
  exact decide_eq_true (hrail y hy)

/-! ## The carrying coupons keep the selected parts off the summed letters -/

variable (hpos : ∀ a, 0 < (TD.datum f conj).readerCount a)

/-- **The carrying coupons of the typed datum keep the selected parts off the summed letters**
(Lemmas 14.24, 14.34 and 14.37): at the typed passages of the dual rails by their clauses; the typed
COPY coupons and the
genuine cups of the rail letters output summed letters only, and the genuine caps output none. -/
theorem typedCouponSelS (laws : (TD.datum f conj).Laws) (railNames : ∀ a ∈ κ.railLetters, a.1 ∈ κ.names)
    (railDual : ∀ a ∈ κ.railLetters, (a.1, !a.2) ∈ κ.railLetters)
    (selRot : ∀ (k₀ : Fin C.coupons) (sh : Bool) (z : Letter) (ρ : Equiv.Perm V), H.idxKey k₀ = CouponKey.rot sh z →
      CouponSelSAt laws (typedSm κ V) (typedCouponOut TD f conj hpos)
        (TD.tableCoupon f conj (hTC.num (.inl (k₀, ρ))))) :
    CouponSelS laws (typedSm κ V) (typedCouponOut TD f conj hpos) (typedCarries TD f conj H hTC) := by
  refine couponSelS_of_unsummed fun k hk hex g su hsu hcn => ?_
  rcases typedCoupon_cases TD f conj hTC k with ⟨c, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rcases c with ⟨k₀, ρ⟩ | x
    · rw [typedCarries_table] at hk
      have hmem := H.idxKey_mem k₀
      obtain ⟨a, ha, hsa⟩ := hex
      cases hkey : H.idxKey k₀ with
      | rot sh z => exact selRot k₀ sh z ρ hkey g su hsu hcn
      | one a₁ =>
          exfalso
          rw [hkey] at hmem
          have h := typedSm_of_railOutput TD f conj H hTC railNames (k₀ := k₀) (fun y hy => by
            rw [hkey] at hy
            simp only [RouteKeyData.words, List.mem_singleton] at hy
            rw [hy]
            exact RouteKeyData.one_mem_keys hmem) ρ ha
          rw [hsa] at h
          exact Bool.noConfusion h
      | dup a₁ b₁ =>
          exfalso
          rw [hkey] at hmem
          obtain ⟨h₁, h₂⟩ := RouteKeyData.dup_mem_keys hmem
          have h := typedSm_of_railOutput TD f conj H hTC railNames (k₀ := k₀) (fun y hy => by
            rw [hkey] at hy
            simp only [RouteKeyData.words, List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact h₁
            · exact h₂) ρ ha
          rw [hsa] at h
          exact Bool.noConfusion h
      | occ _ _ _ =>
          rw [hkey] at hk
          simp [CouponKey.IsCarrying] at hk
      | rail _ _ =>
          rw [hkey] at hk
          simp [CouponKey.IsCarrying] at hk
      | trans _ _ =>
          rw [hkey] at hk
          simp [CouponKey.IsCarrying] at hk
    · rw [typedCarries_retype] at hk
      exact Bool.noConfusion hk
  · exfalso
    rw [typedCarries_cup] at hk
    obtain ⟨a, ha, hsa⟩ := hex
    rw [datumCup_output] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rw [hk] at hsa
      exact Bool.noConfusion hsa
    · rw [typedSm_dual TD f conj railDual b hk] at hsa
      exact Bool.noConfusion hsa
  · exfalso
    obtain ⟨a, ha, -⟩ := hex
    rw [datumCap_output] at ha
    exact absurd ha List.not_mem_nil

/-! ## Every coupon carries the positions off the summed letters -/

include H hTC in
/-- **Every coupon of the typed datum carries the positions off the summed letters** (Lemmas 14.24 and 14.37): a typed
passage of a rail keeps the untyped letter it passes, so a summed letter it moves goes to a
summed letter; a typed letter transport moves a summed current only to a summed current; a retyping keeps its untyped
letter; the typed occurrences have no input or as many input letters as output letters. -/
theorem typedCouponFlowS
    (hcur : ∀ x M, RouteCoupons.routeSm κ (C.lo (M, false)) = true →
      RouteCoupons.routeSm κ (C.lo (routeTr κ x M, false)) = true)
    (hocc : ∀ l u v, CouponKey.occ l u v ∈ κ.keys (T := T) → u = [] ∨ u.length ≠ v.length)
    (hrot : ∀ sh z, z.1 ∈ κ.names → ∃ a ∈ κ.railLetters, κ.rotW sh z = ([z, a], [a, z])) :
    CouponFlowS (typedSm κ V) (typedCouponOut TD f conj hpos) := by
  refine couponFlowS_kindOutSel (TD.datum f conj) hpos (typedSm κ V) (fun k a b c hin hout _ hb => ?_)
    (fun k x c hin hout hx => ?_)
  · rcases typedCoupon_cases TD f conj hTC k with ⟨cp, rfl⟩ | ⟨b', rfl⟩ | ⟨b', rfl⟩
    · rcases cp with ⟨k₀, ρ⟩ | ⟨i, o, l, l'⟩
      · have hmem := H.idxKey_mem k₀
        have ein := (typedTable_input_key TD f conj H hTC k₀ ρ).symm.trans hin
        have eout := (typedTable_output_key TD f conj H hTC k₀ ρ).symm.trans hout
        cases hkey : H.idxKey k₀ with
        | occ l u v =>
            exfalso
            rw [hkey] at hmem ein eout
            have hu : u.length = 2 := by
              simpa [RouteKeyData.words, length_typedWord] using
                length_eq_of_map_eq (β := Fin (TD.datum f conj).letters) TD.lo ein
            have hv : v.length = 2 := by
              simpa [RouteKeyData.words, length_typedWord] using
                length_eq_of_map_eq (β := Fin (TD.datum f conj).letters) TD.lo eout
            rcases hocc l u v hmem with rfl | hne
            · simp at hu
            · exact hne (hu.trans hv.symm)
        | rail sh y =>
            rw [hkey] at ein eout
            change [TD.lo (typedLetter s (canonLetter κ.names (T.L.strand sh, false)) _),
              TD.lo (typedLetter s (canonLetter κ.names y) _)] = [a, b] at ein
            change [TD.lo (typedLetter s (canonLetter κ.names y) _),
              TD.lo (typedLetter s (canonLetter κ.names (T.L.strand sh, false)) _)] = [c, a] at eout
            have h := (congrArg (typedSm κ V) (List.cons.inj (List.cons.inj ein).2).1).trans hb
            rw [← congrArg (typedSm κ V) (List.cons.inj eout).1]
            rw [typedSm_canon TD C.names_pos y] at h ⊢
            exact h
        | rot sh z =>
            rw [hkey] at hmem ein eout
            obtain ⟨a₀, -, hw⟩ := hrot sh z (RouteKeyData.rot_mem_keys hmem)
            simp only [RouteKeyData.words, hw] at ein eout
            change [TD.lo (typedLetter s (canonLetter κ.names z) _),
              TD.lo (typedLetter s (canonLetter κ.names a₀) _)] = [a, b] at ein
            change [TD.lo (typedLetter s (canonLetter κ.names a₀) _),
              TD.lo (typedLetter s (canonLetter κ.names z) _)] = [c, a] at eout
            have h := (congrArg (typedSm κ V) (List.cons.inj (List.cons.inj ein).2).1).trans hb
            rw [← congrArg (typedSm κ V) (List.cons.inj eout).1]
            rw [typedSm_canon TD C.names_pos a₀] at h ⊢
            exact h
        | one a₁ =>
            exfalso
            rw [hkey] at ein
            have h := length_eq_of_map_eq (β := Fin (TD.datum f conj).letters) TD.lo ein
            simp [RouteKeyData.words, typedWord] at h
        | dup a₁ b₁ =>
            exfalso
            rw [hkey] at ein
            have h := length_eq_of_map_eq (β := Fin (TD.datum f conj).letters) TD.lo ein
            simp [RouteKeyData.words, length_typedWord] at h
        | trans y M =>
            rw [hkey] at hmem ein eout
            obtain ⟨hy, hM⟩ := RouteKeyData.trans_mem_keys hmem
            change [TD.lo (typedLetter s (canonLetter κ.names y) _),
              TD.lo (typedLetter s (canonLetter κ.names (M, false)) _)] = [a, b] at ein
            change [TD.lo (typedLetter s (canonLetter κ.names (κ.tr y M, false)) _),
              TD.lo (typedLetter s (canonLetter κ.names y) _)] = [c, a] at eout
            have hb' := (congrArg (typedSm κ V) (List.cons.inj (List.cons.inj ein).2).1).trans hb
            rw [← congrArg (typedSm κ V) (List.cons.inj eout).1]
            rw [typedSm_canon TD C.names_pos (M, false)] at hb'
            rw [typedSm_canon TD C.names_pos (κ.tr y M, false)]
            have h := hcur y M (by rw [routeSm_lo_eq]; exact hb')
            rw [routeSm_lo_eq, RouteCoupons.routeTr_of_mem hy hM] at h
            exact h
      · exfalso
        have h := length_eq_of_map_eq (β := Fin (TD.datum f conj).letters) TD.lo
          ((typedTable_input TD f conj hTC _).symm.trans hin)
        simp [typedCouponWords] at h
    · exfalso
      rw [datumCup_input] at hin
      exact List.cons_ne_nil _ _ hin.symm
    · exfalso
      rw [datumCap_output] at hout
      exact List.cons_ne_nil _ _ hout.symm
  · rcases typedCoupon_cases TD f conj hTC k with ⟨cp, rfl⟩ | ⟨b', rfl⟩ | ⟨b', rfl⟩
    · rcases cp with ⟨k₀, ρ⟩ | ⟨i, o, l, l'⟩
      · exfalso
        have hmem := H.idxKey_mem k₀
        have hu := length_eq_of_map_eq (β := Fin (TD.datum f conj).letters) TD.lo
          ((typedTable_input_key TD f conj H hTC k₀ ρ).symm.trans hin)
        have hv := length_eq_of_map_eq (β := Fin (TD.datum f conj).letters) TD.lo
          ((typedTable_output_key TD f conj H hTC k₀ ρ).symm.trans hout)
        rw [length_typedWord, List.length_map] at hu hv
        cases hkey : H.idxKey k₀ with
        | occ l u v =>
            rw [hkey] at hmem hu hv
            simp only [RouteKeyData.words, List.length_cons, List.length_nil] at hu hv
            rcases hocc l u v hmem with rfl | hne
            · simp at hu
            · exact hne (hu.trans hv.symm)
        | rail sh y =>
            rw [hkey] at hu
            simp [RouteKeyData.words] at hu
        | rot sh z =>
            rw [hkey] at hmem hu
            obtain ⟨a₀, -, hw⟩ := hrot sh z (RouteKeyData.rot_mem_keys hmem)
            simp [RouteKeyData.words, hw] at hu
        | one a₁ =>
            rw [hkey] at hu
            simp [RouteKeyData.words] at hu
        | dup a₁ b₁ =>
            rw [hkey] at hv
            simp [RouteKeyData.words] at hv
        | trans y M =>
            rw [hkey] at hu
            simp [RouteKeyData.words] at hu
      · have ein := (typedTable_input TD f conj hTC _).symm.trans hin
        have eout := (typedTable_output TD f conj hTC _).symm.trans hout
        change [TD.lo (typedLetter s (κ.names[i], o) l)] = [x] at ein
        change [TD.lo (typedLetter s (κ.names[i], o) l')] = [c] at eout
        obtain ⟨rfl, -⟩ := List.cons.inj ein
        obtain ⟨rfl, -⟩ := List.cons.inj eout
        rw [typedSm_lo TD (List.getElem_mem _) l] at hx
        rw [typedSm_lo TD (List.getElem_mem _) l']
        exact hx
    · exfalso
      rw [datumCup_input] at hin
      exact List.cons_ne_nil _ _ hin.symm
    · exfalso
      rw [datumCap_output] at hout
      exact List.cons_ne_nil _ _ hout.symm

end Typed

end SymPlGH.Record.Direct
