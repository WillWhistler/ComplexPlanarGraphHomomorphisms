module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegments

/-!
# The island core holding a token, as a program

Lemma 14.36 (the nested fold of an island core read as a leaf of the
walk) and Section 14 (the postfix tokens).

The sites of the tokens of a subterm of an expression are the sites of the subterm at some site, or none at all
(`tokenSitesOf_slice`): inside a node read as one block the tokens have no site. So the tokens of a visited island core
below its root have no site (`visitedCores_inner_none`), and the first token with a site at or after a token of the
enlarged root of the core is the root token of the core (`coreTokProgram`, `coreTokProgram_core`); its site carries the right lift
of the core (`coreLiftProgram`, `coreLiftP_core`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits liftPairBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (flatMapWithProgram flatMapWithProgram_run)
open EvenProg (SubAt rootAt tokens_length_comp tokens_length_tensor tokens_length_pos)

/-! ## The sites of the tokens of a subterm -/

section Slice

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)

/-- **The sites of the tokens of a subterm** of an expression read at a site: those of the subterm at some site, or
none at all. -/
theorem tokenSitesOf_slice (c : CExpr S) (ρ₀ σ₀ : H) {s : CExpr S} {q v : ℕ} (h : SubAt c 0 0 s q v) :
    (∃ ρ σ : H, ∀ i < s.tokens.length, (tokenSitesOf inProgram outP carries island c ρ₀ σ₀).getD (q + i) none =
      (tokenSitesOf inProgram outP carries island s ρ σ).getD i none) ∨
    (∀ i < s.tokens.length, (tokenSitesOf inProgram outP carries island c ρ₀ σ₀).getD (q + i) none = none) := by
  induction h with
  | refl => exact Or.inl ⟨ρ₀, σ₀, fun i _ => by rw [Nat.zero_add]⟩
  | @compL f g q' v' _ ih =>
      rcases ih with ⟨ρ, σ, hs⟩ | hn
      · by_cases hi : (island (.comp f g) || occReadNode carries f g) = true
        · refine Or.inr fun i hi' => ?_
          rw [hs i (by rw [tokens_length_comp]; omega), tokenSitesOf.eq_1, ite_eq_left hi, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by rw [List.length_replicate]; omega), List.getElem?_replicate]
          simp [show i < f.tokens.length + g.tokens.length by omega]
        · refine Or.inl ⟨ρ, σ, fun i hi' => ?_⟩
          have hlf := length_tokenSitesOf inProgram outP carries island f ρ σ
          rw [hs i (by rw [tokens_length_comp]; omega), tokenSitesOf.eq_1, ite_eq_right hi, List.append_assoc,
            List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      · exact Or.inr fun i hi' => hn i (by rw [tokens_length_comp]; omega)
  | @compR f g q' v' _ ih =>
      rcases ih with ⟨ρ, σ, hs⟩ | hn
      · by_cases hi : (island (.comp f g) || occReadNode carries f g) = true
        · refine Or.inr fun i hi' => ?_
          rw [Nat.add_assoc, hs _ (by rw [tokens_length_comp]; omega), tokenSitesOf.eq_1, ite_eq_left hi,
            List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_replicate]; omega),
            List.getElem?_replicate]
          simp [show f.tokens.length + i < f.tokens.length + g.tokens.length by omega]
        · refine Or.inl ⟨ρ, 1, fun i hi' => ?_⟩
          have hlf := length_tokenSitesOf inProgram outP carries island f ρ σ
          rw [Nat.add_assoc, hs _ (by rw [tokens_length_comp]; omega), tokenSitesOf.eq_1, ite_eq_right hi,
            List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by
              rw [List.length_append, length_tokenSitesOf, length_tokenSitesOf]; omega),
            List.getElem?_append_right (by omega), hlf,
            Nat.add_sub_cancel_left]
      · exact Or.inr fun i hi' => by rw [Nat.add_assoc]; exact hn _ (by rw [tokens_length_comp]; omega)
  | @tens_l f g q' v' _ ih =>
      rcases ih with ⟨ρ, σ, hs⟩ | hn
      · refine Or.inl ⟨permLift (outP g) ρ, permTwist (inProgram g) (outP g) ρ * σ, fun i hi' => ?_⟩
        have hlf := length_tokenSitesOf inProgram outP carries island f (permLift (outP g) ρ)
          (permTwist (inProgram g) (outP g) ρ * σ)
        rw [hs i (by rw [tokens_length_tensor]; omega), tokenSitesOf.eq_2, List.append_assoc,
          List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      · exact Or.inr fun i hi' => hn i (by rw [tokens_length_tensor]; omega)
  | @tens_r f g q' v' _ ih =>
      rcases ih with ⟨ρ, σ, hs⟩ | hn
      · refine Or.inl ⟨ρ, σ, fun i hi' => ?_⟩
        have hlf := length_tokenSitesOf inProgram outP carries island f (permLift (outP g) ρ)
          (permTwist (inProgram g) (outP g) ρ * σ)
        rw [Nat.add_assoc, hs _ (by rw [tokens_length_tensor]; omega), tokenSitesOf.eq_2,
          List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by
            rw [List.length_append, length_tokenSitesOf, length_tokenSitesOf]; omega),
          List.getElem?_append_right (by omega), hlf,
          Nat.add_sub_cancel_left]
      · exact Or.inr fun i hi' => by rw [Nat.add_assoc]; exact hn _ (by rw [tokens_length_tensor]; omega)

/-- **The tokens of a visited island core below its root have no site.** -/
theorem visitedCores_inner_none {c : CExpr S} {ρ₀ σ₀ : H} {x : ℕ × CExpr S × ℕ × H}
    (hx : x ∈ visitedCores inProgram outP carries island c ρ₀ σ₀) {t : ℕ} (ht : x.2.2.1 ≤ t) (ht' : t < x.1) :
    (tokenSitesOf inProgram outP carries island c ρ₀ σ₀).getD t none = none := by
  obtain ⟨cl, q, v, σ, hsub, hisl, hroot, ha, hsite⟩ := mem_visitedCores inProgram outP carries island hx
  have hlen := tokens_length_comp cl x.2.1
  have hi : (island (.comp cl x.2.1) || occReadNode carries cl x.2.1) = true := by simp [hisl]
  rcases tokenSitesOf_slice inProgram outP carries island c ρ₀ σ₀ hsub with ⟨ρ, σ', hs⟩ | hn
  · have e := hs (t - q) (by simp only [rootAt] at hroot; omega)
    rw [show q + (t - q) = t by omega] at e
    rw [e, tokenSitesOf.eq_1, ite_eq_left hi, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [List.length_replicate]; simp only [rootAt] at hroot; omega),
      List.getElem?_replicate]
    simp [show t - q < cl.tokens.length + x.2.1.tokens.length by simp only [rootAt] at hroot; omega]
  · have e := hn (t - q) (by simp only [rootAt] at hroot; omega)
    rwa [show q + (t - q) = t by omega] at e

end Slice

/-! ## The first token with a site -/

section First

/-- **The first entry of a range satisfying a test** is the first number at which it holds. -/
theorem filter_range_getD {N k : ℕ} (P : ℕ → Bool) (hk : k < N) (hP : P k = true) (hlt : ∀ p < k, P p = false) :
    ((List.range N).filter P).getD 0 0 = k := by
  rw [List.range_eq_range', show N = k + (N - k) by omega, ← List.range'_append_1, List.filter_append]
  have h1 : (List.range' 0 k).filter P = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    rw [List.mem_range'_1] at hp
    simp [hlt p (by omega)]
  rw [h1, List.nil_append, Nat.zero_add, show N - k = (N - k - 1) + 1 by omega, List.range'_succ, List.filter_cons]
  simp only [hP, ↓reduceIte]
  rfl

/-- A filter as the lists of the entries passing the test. -/
theorem flatMap_ite_singleton (P : ℕ → Bool) (l : List ℕ) :
    l.flatMap (fun p => if P p = true then [p] else []) = l.filter P := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.flatMap_cons, ih, List.filter_cons]
      by_cases h : P a = true <;> simp [h]

end First

/-! ## The core holding a token, as a program -/

section Programs

variable {H : Type} [Group H] [Fintype H] {E A : Type} (eE : BitEncoding E) (eA : BitEncoding A)
  (toksP : Program E (List A) eE (listBitEncoding eA))
  (tagP startP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H)) (ρ₀ σ₀ : H)

/-- **The first token with a site at or after a token, as a program** (`0` when there is none): the root token of the
island core holding the token. -/
def coreTokProgram : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB :=
  let I := prodBitEncoding NB (prodBitEncoding eE NB)
  let pP : Program (ℕ × (E × ℕ)) ℕ I NB := projectFirst _ _
  let tP : Program (ℕ × (E × ℕ)) ℕ I NB := (projectSecond _ _).comp (projectSecond _ _)
  let sP : Program (ℕ × (E × ℕ)) (List (Option (H × H))) I (listBitEncoding (optionBitEncoding (liftPairBits H))) :=
    (EvenProg.sitesP eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀).comp ((projectFirst _ _).comp (projectSecond _ _))
  EvenProg.getDP (constant _ NB 0) (flatMapWithProgram ((EvenProg.rangeOfProgram eA).comp (toksP.comp (projectFirst _ _)))
    (ifProgram (EvenProg.andBP (EvenProg.notP (EvenProg.ltP pP tP))
        ((optionIsSome (liftPairBits H)).comp (EvenProg.getDP pP sP none)))
      (EvenProg.singleProgram pP) (constant _ _ []))) 0

/-- **The right lift of the site of the first token with a site at or after a token, as a program**: the right lift
of the island core holding the token. -/
def coreLiftProgram : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H) :=
  (projectFirst _ _).comp ((optionGetD (liftPairBits H) (1, 1)).comp
    (EvenProg.getDP (coreTokProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
      ((EvenProg.sitesP eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀).comp (projectFirst _ _)) none))

/-- The core token program finds the island core of a token. -/
theorem coreTokProgram_run (e : E) (t : ℕ) :
    (coreTokProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀).run (e, t) =
      ((List.range (toksP.run e).length).filter fun p =>
        !decide (p < t) &&
          (((EvenProg.sitesP eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀).run e).getD p none).isSome).getD 0 0 := by
  simp only [coreTokProgram, EvenProg.getDP_run, constant_run, flatMapWithProgram_run, Program.comp_run, projectFirst_run,
    EvenProg.rangeOfProgram_run]
  congr 1
  rw [← flatMap_ite_singleton]
  refine List.flatMap_congr fun p _ => ?_
  simp only [ifProgram_run, EvenProg.andBP_run, EvenProg.notP_run, EvenProg.ltP_run, Program.comp_run, projectFirst_run,
    projectSecond_run, optionIsSome_run, EvenProg.getDP_run, EvenProg.singleProgram_run, constant_run]
  by_cases hpt : p < t <;> simp [hpt]

/-- **At a token of the enlarged root of a visited island core, the program reads the root token of the core and the
right lift of its site**, when the data at the tokens are those of the subterms of the expression of the
environment. -/
theorem coreTokProgram_core {n : ℕ} {S : CouponSignature n} (offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
    (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) (e : E) (c : CExpr S)
    (hlen : (toksP.run e).length = c.tokens.length)
    (Ht : SegTokens tagP startP offP islP inPtP outPtP inProgram outP carries island e c 0 0)
    {x : ℕ × CExpr S × ℕ × H} (hx : x ∈ visitedCores inProgram outP carries island c ρ₀ σ₀) {t : ℕ}
    (ht : x.2.2.1 ≤ t) (ht' : t < x.1) :
    (coreTokProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀).run (e, t) = x.1 ∧
      (coreLiftProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀).run (e, t) = x.2.2.2 := by
  have hsites : (EvenProg.sitesP eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀).run e =
      tokenSitesOf inProgram outP carries island c ρ₀ σ₀ := by
    rw [EvenProg.sitesP_run, hlen]
    exact tokenSites_eq inProgram outP carries island _ _ _ _ _ c Ht.tagC Ht.tagT Ht.tagL Ht.isl Ht.start Ht.inPt Ht.outPt
      ρ₀ σ₀
  obtain ⟨cl, q, v, σ, hsub, -, hroot, -, hsite⟩ := mem_visitedCores inProgram outP carries island hx
  have hlt : x.1 < (toksP.run e).length := by
    rw [hlen, hroot]
    have := subAt_tokens_le hsub
    have := tokens_length_pos (.comp cl x.2.1)
    simp only [rootAt]
    omega
  have htok : (coreTokProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀).run (e, t) = x.1 := by
    rw [coreTokProgram_run, hsites]
    refine filter_range_getD _ hlt ?_ fun p hp => ?_
    · rw [hsite]
      simp [show ¬ x.1 < t by omega]
    · by_cases hpt : p < t
      · simp [hpt]
      · rw [visitedCores_inner_none inProgram outP carries island hx (by omega) hp]
        simp
  refine ⟨htok, ?_⟩
  simp only [coreLiftProgram, Program.comp_run, projectFirst_run, optionGetD_run, EvenProg.getDP_run, htok, hsites, hsite]
  rfl

end Programs

end SymPlGH.Evaluation.Odd.Record
