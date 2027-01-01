module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC3Pair
public import SymPlGH.Even.Direct.Compile.CompileWordCaps
public import SymPlGH.Evaluation.Odd.Record.LiftedReadRows

/-!
# The pairing of a closing as it is expanded (Lemma 14.52, in the proof of Lemma 14.36)

The pairing of a closing caps the two parts `Y Y^∨` of the front with the genuine cap of the word, nested from the
inside (the cap of its first letter innermost), after the readers of `Y Y^∨`. The pairing of Lemma 14.52 nests the caps
of its letters from the outside (`stringCap`). Both are trees of natural coupons; their values are the identity pairing of
the coordinates (`mapRep_stringCap`, `mapRep_wordCap`), so at consistent labels their values at every lift agree
(`unitL_castCap_eq_stringCap`).

* `mapRep_capE`, `mapRep_stringCap`: **the pairing of a string is the identity pairing** of the coordinates;
* `unitL_castCap_eq_stringCap`: **a tree of natural coupons with the value of the identity pairing** has at consistent
  labels the value of the pairing of the string, and the top label `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum LiftedLetters
open SymPlGH.Record.Direct (readsOn MapRep mapRep_comp mapRep_tensor mapRep_id capRep cupRep castSource ForcedBy
  lsum_pair idxList idxList_three sum_pairing cupRep_succ)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}

/-! ## The genuine cap of a letter -/

/-- The genuine caps of the pair words are natural at every lift. -/
theorem capE_forcedBy (a : Fin n) :
    ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (K.capE a) := by
  have key : ∀ {u v : List (Fin n)} (hu : S.input (K.cap a) = u) (hv : S.output (K.cap a) = v),
      ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k)
        (Expr.couponCast (K.cap a) hu hv) := by
    intro u v hu hv
    subst hu hv
    exact K.cap_natural a
  exact key _ _

/-- The genuine caps of the pair words are untwisted. -/
theorem capE_untwisted (a : Fin n) : Expr.Untwisted T.σ (K.capE a) := by
  have key : ∀ {u v : List (Fin n)} (hu : S.input (K.cap a) = u) (hv : S.output (K.cap a) = v),
      wordPerm T.σ u = wordPerm T.σ v → Expr.Untwisted T.σ (Expr.couponCast (K.cap a) hu hv) := by
    intro u v hu hv h
    subst hu hv
    exact h
  exact key _ _ (by rw [K.wordPerm_pair a]; rfl)

/-- The genuine cap of a pair word is the cap matrix of the pair. -/
theorem value_capE_pairCap (a : Fin n) : Expr.value T.dim mat (K.capE a) = pairCap (L := L) T.dim (K.dual a) a := by
  have key : ∀ {u v : List (Fin n)} (hu : S.input (K.cap a) = u) (hv : S.output (K.cap a) = v)
      (N : Matrix (WordIdx T.dim v) (WordIdx T.dim u) L.K), HEq (mat (K.cap a)) N →
      Expr.value T.dim mat (Expr.couponCast (K.cap a) hu hv) = N := by
    intro u v hu hv N hN
    subst hu hv
    cases hN
    rfl
  exact key _ _ _ (K.cap_mat a)

/-- **The genuine cap of a pair word is the identity pairing** of its two coordinates. -/
theorem mapRep_capE (a : Fin n) : MapRep T.dim mat (K.capE a) (capRep 1) := by
  intro y x
  rw [value_capE_pairCap]
  obtain ⟨i, j, ⟨⟩⟩ := x
  obtain ⟨⟩ := y
  change (if i.val = j.val then (1 : L.K) else 0) =
    if ([] : List ℕ) = [] ∧ List.drop 1 [i.val, j.val] = (List.take 1 [i.val, j.val]).reverse then 1 else 0
  simp [eq_comm]

/-! ## The pairing of a string is the identity pairing -/

omit K in
/-- The cap representation at the empty output is the cup representation at the empty input. -/
theorem capRep_nil_eq_cupRep {K' : Type} [CommRing K'] (len : ℕ) (m : List ℕ) :
    (capRep len [] m : K') = cupRep len m [] := rfl

/-- **The pairing of a string is the identity pairing** of the coordinates of its bend word. -/
theorem mapRep_stringCap : ∀ U : List (Fin n), MapRep T.dim mat (stringCap K U) (capRep U.length)
  | [] => by
    intro y x
    obtain ⟨⟩ := y
    obtain ⟨⟩ := x
    change (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K) () () = _
    simp only [capRep]
    simp [idxList]
    rfl
  | a :: W => by
    have rep := mapRep_comp (mapRep_tensor (mapRep_id (S := S) (dim := T.dim) (mat := mat) [K.dual a])
      (mapRep_tensor (mapRep_stringCap W) (mapRep_id [a]))) (mapRep_capE K a)
    refine rep.congr fun y x => ?_
    obtain ⟨o0, mid, oz, ho, hmid, h0, hz⟩ := idxList_three (dim := T.dim) (p := K.dual a) (X := bendWord K W)
      (p' := a) x
    have ho' : idxList T.dim ([K.dual a] ++ (bendWord K W ++ [a])) x = o0 :: (mid ++ [oz]) := ho
    have hy : idxList T.dim ([] : List (Fin n)) y = [] := rfl
    have hbl : (bendWord K W).length = 2 * W.length := length_bendWord K W
    rw [hbl] at hmid
    rw [ho', hy, show ([K.dual a] ++ ([] ++ [a]) : List (Fin n)) = [K.dual a, a] from rfl, lsum_pair]
    have e1 : (mid ++ [oz]).take (bendWord K W).length = mid := by
      rw [hbl, ← hmid]; exact List.take_left' rfl
    have e2 : (mid ++ [oz]).drop (bendWord K W).length = [oz] := by
      rw [hbl, ← hmid]; exact List.drop_left' rfl
    simp only [List.length_cons, List.length_nil, Nat.zero_add, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, e1, e2]
    rw [capRep_nil_eq_cupRep (W.length + 1), cupRep_succ W.length o0 oz mid hmid,
      ← sum_pairing T.dim (K.dual a) a o0 oz h0 hz]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [capRep, List.take, List.drop, List.reverse_cons, List.reverse_nil, List.nil_append, true_and,
      List.cons.injEq, and_true]
    rw [show (cupRep W.length mid [] : L.K) =
      if List.drop W.length mid = (List.take W.length mid).reverse then 1 else 0 by simp [cupRep]]
    simp only [eq_comm (a := o0), eq_comm (a := oz)]
    ring

/-! ## Trees of natural coupons with the value of the identity pairing -/

/-- The pairing of a string is a tree of natural coupons. -/
theorem stringCap_forcedBy : ∀ U : List (Fin n),
    ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (stringCap K U)
  | [] => trivial
  | a :: W => ⟨⟨trivial, stringCap_forcedBy W, trivial⟩, capE_forcedBy K a⟩

/-- The pairing of a string is untwisted. -/
theorem stringCap_untwisted : ∀ U : List (Fin n), Expr.Untwisted T.σ (stringCap K U)
  | [] => trivial
  | a :: W => ⟨⟨trivial, stringCap_untwisted W, trivial⟩, capE_untwisted K a⟩

include hreaders in
/-- **The value of the pairing of a string at every lift** is `1 ⊗` its value. -/
theorem unitL_stringCap_natural (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (U : List (Fin n)) :
    T.unitL laws mat A readers hreaders ρ (stringCap K U) (stringCapL K U) =
      (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value T.dim mat (stringCap K U) := by
  rw [T.unitL_natural hA hT _ (stringCap_forcedBy K U) (stringCap_untwisted K U) ρ _,
    ite_eq_left (T.isOnes_of_forcedBy readers hA ρ _ (stringCap_forcedBy K U) _ (lcn_stringCap K hA U ρ))]

/-- **A tree of natural coupons with the value of the identity pairing, on the bend word of a string** (Lemma 14.52):
at consistent labels its value at every lift is the value of the pairing of the string, and its top label is `1`. -/
theorem unitL_castCap_eq_stringCap (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {u : List (Fin n)}
    (C : Expr S u []) (U : List (Fin n)) (h : u = bendWord K U)
    (hF : ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) C)
    (hU : Expr.Untwisted T.σ C) (hrep : MapRep T.dim mat C (capRep U.length)) (ρ : H)
    (ν : Expr.Labels R.Perms readers (castSource h C))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (castSource h C) ν) :
    T.unitL laws mat A readers hreaders ρ (castSource h C) ν =
        T.unitL laws mat A readers hreaders ρ (stringCap K U) (stringCapL K U) ∧
      Expr.top (castSource h C) ν = 1 := by
  subst h
  change R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ C ν at hc
  change T.unitL laws mat A readers hreaders ρ C ν = _ ∧ Expr.top C ν = 1
  have hones := T.isOnes_of_forcedBy readers hA ρ C hF ν hc
  refine ⟨?_, Expr.top_of_isOnes C ν hones⟩
  rw [T.unitL_natural hA hT C hF hU ρ ν, ite_eq_left hones, unitL_stringCap_natural K (hreaders := hreaders) hA hT]
  congr 1
  ext y x
  rw [hrep y x, mapRep_stringCap K U y x]

/-- The properties of the genuine cap of a letter pass to an expression equal to it. -/
theorem capE_props_of_heq {u : List (Fin n)} (e : Expr S u []) (b : Fin n) (hu : u = [K.dual b, b])
    (h : HEq e (K.capE b)) :
    ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) e ∧
      Expr.Untwisted T.σ e ∧ MapRep T.dim mat e (capRep 1) := by
  subst hu
  cases eq_of_heq h
  exact ⟨capE_forcedBy K b, capE_untwisted K b, mapRep_capE K b⟩

/-! ## The value of a pairing of any map with the value of the pairing of the string -/

section PairGen

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **A pairing of the parts `Y Y^∨` of a front by a map `C'`**, between the identities of the rest of the front. -/
abbrev pairGenE (L₀ R₀ U : List (Fin n)) (C' : Expr S (bendWord K U) []) :
    Expr S (L₀ ++ (bendWord K U ++ R₀)) (L₀ ++ ([] ++ R₀)) :=
  Expr.tensor (Expr.id L₀) (Expr.tensor C' (Expr.id R₀))

set_option maxHeartbeats 1600000 in
/-- **The value at a station of a pairing by a map with the value of the pairing of the string after readers**
(Lemma 14.52, in the proof of Lemma 14.36): let the map `C'` on the paired part `Y Y^∨` have, at its labels, the top
label `1` and the value of the pairing of the string after the transported readers of the bend word at the slots `twg`.
Then at consistent labels and the numbers `tw₁`, `tw₃` of the remaining front, the value of the disc whose term is `D'`
followed by the pairing by `C'` is `κ'` times the value of the paired disc at the numbers `tw₁`, `twg`, `tw₃`; `κ'` is the
constant of Lemma 14.52. -/
theorem stationRow_pairGen (hcl : Rule3Clauses ML K hreaders act) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) (ρ : H) {p L₀ R₀ : List (Fin n)} (U : List (Fin n)) (C' : Expr S (bendWord K U) [])
    (D' : Expr S p (L₀ ++ (bendWord K U ++ R₀)))
    (μ : Expr.Labels R.Perms readers (Expr.comp D' (pairGenE K L₀ R₀ U C')))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp D' (pairGenE K L₀ R₀ U C')) μ)
    (twg : TSel readers) (hg : TSel.letters twg = bendWord K U) (htop : Expr.top C' μ.2.2.2.2.2.1 = 1)
    (hC : T.unitL laws mat A readers hreaders (leftLift T.σ R₀ ρ) C' μ.2.2.2.2.2.1 =
      T.unitL laws mat A readers hreaders (leftLift T.σ R₀ ρ) (stringCap K U) (stringCapL K U) *
        T.selAtL laws (bendWord K U) (leftLift T.σ (bendWord K U ++ R₀) ρ) (TSel.pos twg))
    (tw₁ tw₃ : TSel readers) (h₁ : TSel.letters tw₁ = L₀) (h₃ : TSel.letters tw₃ = R₀)
    (hl : ∀ a ∈ L₀ ++ (bendWord K U ++ R₀), ∀ l, M.isLine (T.lo l a)) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ (Expr.comp D' (pairGenE K L₀ R₀ U C')) μ (tw₁ ++ tw₃)
        (by rw [tsel_letters_append, h₁, h₃]; rfl) c =
      capConst ML K hreaders (leftLift T.σ R₀ ρ) U
          (T.selWord readers hreaders twg (leftLift T.σ (bendWord K U) (leftLift T.σ R₀ ρ)))
          ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ R₀ ρ)) c).getD c) •
        stationRow ML T mat A readers hreaders ρ D' μ.2.1 (tw₁ ++ (twg ++ tw₃))
          (by rw [tsel_letters_append, tsel_letters_append, h₁, hg, h₃]) c := by
  have hall : TSel.letters (tw₁ ++ (twg ++ tw₃)) = L₀ ++ (bendWord K U ++ R₀) := by
    rw [tsel_letters_append, tsel_letters_append, h₁, hg, h₃]
  rw [← (hcl.2.2.1 ρ U D' μ.2.1 tw₁ twg tw₃ h₁ hg h₃ hl c).1]
  have hcR : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp D' (Expr.comp (readsOn _) (pairingE K L₀ R₀ U)))
      (pairingLabels K act ρ U D' μ.2.1 (tw₁ ++ (twg ++ tw₃)) hall) :=
    ⟨hc.1, ⟨lcn_readsL hA ρ _ _ _, lcn_pairingE K hA ρ L₀ R₀ U, rfl⟩, rfl⟩
  have hl₁ : tw₁.length = L₀.length := by
    have := congrArg List.length h₁
    simpa [TSel.letters] using this
  have hlg : twg.length = (bendWord K U).length := by
    have := congrArg List.length hg
    simpa [TSel.letters] using this
  have hC' : T.unitL laws mat A readers hreaders (leftLift T.σ R₀ ρ) (stringCap K U) (stringCapL K U) *
        T.selAtL laws (bendWord K U) (leftLift T.σ (bendWord K U ++ R₀) ρ)
          (fun k => TSel.pos (tw₁ ++ (twg ++ tw₃)) (k + L₀.length)) =
      T.unitL laws mat A readers hreaders (leftLift T.σ R₀ ρ) C' μ.2.2.2.2.2.1 := by
    rw [hC]
    congr 1
    refine selAtL_congr_pos (T := T) (laws := laws) _ _ fun k hk => ?_
    simp only [TSel.pos]
    rw [List.getElem?_append_right (by omega), show k + L₀.length - tw₁.length = k by omega,
      List.getElem?_append_left (by omega)]
  have key := sandwich_cap_mul_selAtL (hreaders := hreaders) hA hT ρ L₀ R₀ (stringCap K U) C'
    (pairingEL K L₀ R₀ U) μ.2.2 (lcn_pairingE K hA ρ L₀ R₀ U) hc.2.1 (top_stringCapL K U) htop
    (wordPerm_bendWord K U) (TSel.pos (tw₁ ++ (twg ++ tw₃))) hC'
  unfold stationRow
  rw [T.typedVal_one hA, T.typedVal_one hA, T.unitL_comp hA ρ _ _ μ hc, T.unitL_comp hA ρ _ _ _ hcR,
    T.unitL_comp hA ρ _ _ _ hcR.2.1, T.unitL_readsOn readers hreaders hA hT ρ _ _ hcR.2.1.1]
  have e1 : (pairingLabels K act ρ U D' μ.2.1 (tw₁ ++ (twg ++ tw₃)) hall).2.2.2.1 =
      readsL _ (tw₁ ++ (twg ++ tw₃)) hall := rfl
  have e2 : (pairingLabels K act ρ U D' μ.2.1 (tw₁ ++ (twg ++ tw₃)) hall).2.2.2.2 =
      pairingEL (readers := readers) K L₀ R₀ U := rfl
  have e3 : (pairingLabels K act ρ U D' μ.2.1 (tw₁ ++ (twg ++ tw₃)) hall).2.1 = μ.2.1 := rfl
  rw [e1, e2, e3, readsPosL_readsL, key, Matrix.mul_assoc, submatrix_selAtL_mul, mrow_selAt_mul ML,
    T.posOf_selWord readers hreaders]
  have hagree : R.Agree (T.word (L₀ ++ ([] ++ R₀)) (leftLift T.σ (L₀ ++ ([] ++ R₀)) ρ)) (TSel.pos (tw₁ ++ tw₃))
      (outerPos L₀ (bendWord K U) (TSel.pos (tw₁ ++ (twg ++ tw₃)))) := by
    intro k hk
    unfold outerPos
    simp only [TSel.pos]
    split_ifs with h
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega)]
      congr 3
      omega
  simp only [hagree, ↓reduceIte]

/-- **The set identity of Rule 3 at a pairing by a map** (Lemma 14.52): under the hypotheses of `stationRow_pairGen`,
the value of the disc at the station does not vanish exactly where `κ' ≠ 0` and the value of the paired disc at the
numbers `tw₁`, `twg`, `tw₃` does not vanish; where the two legs of every letter carry the same number, `κ' ≠ 0`. -/
theorem stationRow_pairGen_ne_zero_iff (hcl : Rule3Clauses ML K hreaders act) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) (ρ : H) {p L₀ R₀ : List (Fin n)} (U : List (Fin n)) (C' : Expr S (bendWord K U) [])
    (D' : Expr S p (L₀ ++ (bendWord K U ++ R₀)))
    (μ : Expr.Labels R.Perms readers (Expr.comp D' (pairGenE K L₀ R₀ U C')))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp D' (pairGenE K L₀ R₀ U C')) μ)
    (twg : TSel readers) (hg : TSel.letters twg = bendWord K U) (htop : Expr.top C' μ.2.2.2.2.2.1 = 1)
    (hC : T.unitL laws mat A readers hreaders (leftLift T.σ R₀ ρ) C' μ.2.2.2.2.2.1 =
      T.unitL laws mat A readers hreaders (leftLift T.σ R₀ ρ) (stringCap K U) (stringCapL K U) *
        T.selAtL laws (bendWord K U) (leftLift T.σ (bendWord K U ++ R₀) ρ) (TSel.pos twg))
    (tw₁ tw₃ : TSel readers) (h₁ : TSel.letters tw₁ = L₀) (h₃ : TSel.letters tw₃ = R₀)
    (hl : ∀ a ∈ L₀ ++ (bendWord K U ++ R₀), ∀ l, M.isLine (T.lo l a)) (c : Fin M.blocks) :
    (stationRow ML T mat A readers hreaders ρ (Expr.comp D' (pairGenE K L₀ R₀ U C')) μ (tw₁ ++ tw₃)
        (by rw [tsel_letters_append, h₁, h₃]; rfl) c ≠ 0 ↔
      capConst ML K hreaders (leftLift T.σ R₀ ρ) U
          (T.selWord readers hreaders twg (leftLift T.σ (bendWord K U) (leftLift T.σ R₀ ρ)))
          ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ R₀ ρ)) c).getD c) ≠ 0 ∧
        stationRow ML T mat A readers hreaders ρ D' μ.2.1 (tw₁ ++ (twg ++ tw₃))
          (by rw [tsel_letters_append, tsel_letters_append, h₁, hg, h₃]) c ≠ 0) ∧
    (LegsAgree K (leftLift T.σ R₀ ρ) U
        (T.selWord readers hreaders twg (leftLift T.σ (bendWord K U) (leftLift T.σ R₀ ρ)))
        ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ R₀ ρ)) c).getD c) →
      capConst ML K hreaders (leftLift T.σ R₀ ρ) U
          (T.selWord readers hreaders twg (leftLift T.σ (bendWord K U) (leftLift T.σ R₀ ρ)))
          ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ R₀ ρ)) c).getD c) ≠ 0) := by
  refine ⟨?_, (hcl.2.2.1 ρ U D' μ.2.1 tw₁ twg tw₃ h₁ hg h₃ hl c).2.2.2⟩
  rw [stationRow_pairGen K ML hcl hA hT ρ U C' D' μ hc twg hg htop hC tw₁ tw₃ h₁ h₃ hl c, smul_ne_zero_iff]

/-! ## The pairing of a closing: readers, then a tree of natural coupons with the value of the identity pairing -/

/-- The readers of the paired part followed by the map `C`, on the bend word of `U`. -/
abbrev readCastCap (U : List (Fin n)) {u : List (Fin n)} (C : Expr S u []) (h : u = bendWord K U) :
    Expr S (bendWord K U) [] :=
  Expr.comp (readsOn (bendWord K U)) (castSource h C)

/-- The map after readers satisfies the hypotheses of `stationRow_pairGen` at the numbers read by its readers. -/
theorem readCastCap_hyps (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (R₀ : List (Fin n))
    (U : List (Fin n)) {u : List (Fin n)} (C : Expr S u []) (h : u = bendWord K U)
    (hF : ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) C)
    (hU : Expr.Untwisted T.σ C) (hrep : MapRep T.dim mat C (capRep U.length))
    (ν : Expr.Labels R.Perms readers (readCastCap K U C h))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ R₀ ρ)
      (readCastCap K U C h) ν) :
    Expr.top (readCastCap K U C h) ν = 1 ∧
      T.unitL laws mat A readers hreaders (leftLift T.σ R₀ ρ) (readCastCap K U C h) ν =
        T.unitL laws mat A readers hreaders (leftLift T.σ R₀ ρ) (stringCap K U) (stringCapL K U) *
          T.selAtL laws (bendWord K U) (leftLift T.σ (bendWord K U ++ R₀) ρ)
            (TSel.pos (tselOfReads (bendWord K U) ν.2.1)) := by
  obtain ⟨hv, ht⟩ := unitL_castCap_eq_stringCap K (hreaders := hreaders) hA hT C U h hF hU hrep _ ν.2.2 hc.2.1
  refine ⟨?_, ?_⟩
  · have h2 : ν.1 = Expr.top (castSource h C) ν.2.2 *
        act _ (Expr.top (readsOn (S := S) (bendWord K U)) ν.2.1) := hc.2.2
    change ν.1 = 1
    rw [h2, top_readsOn_consistent hA _ _ _ hc.1, RecordDatum.act_one_right laws hA, mul_one, ht]
  · rw [T.unitL_comp hA _ _ _ _ hc, T.unitL_readsOn readers hreaders hA hT _ _ _ hc.1, hv, leftLift_append,
      pos_tselOfReads]

end PairGen

/-! ## The pairing of a closing as it is expanded -/

section CloseExp

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

omit K in
/-- **The value of a disc at a station depends on the value of its term only.** -/
theorem stationRow_congr_unitL (hA : TwistLaws R A act) (ρ : H) {u v : List (Fin n)} (D D' : Expr S u v)
    (μ : Expr.Labels R.Perms readers D) (μ' : Expr.Labels R.Perms readers D')
    (h : T.unitL laws mat A readers hreaders ρ D μ = T.unitL laws mat A readers hreaders ρ D' μ')
    (tw : TSel readers) (hw : tw.letters = v) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ D μ tw hw c = stationRow ML T mat A readers hreaders ρ D' μ' tw hw c := by
  unfold stationRow
  rw [T.typedVal_one hA, T.typedVal_one hA, h]

omit K in
/-- **The pairing of a closing as it is expanded**: the idle wires `EL`, `ER` of the rest of the front around the
readers `Rd` of the paired part followed by the cap `C`. -/
abbrev closeExpE {L₀ R₀ bw : List (Fin n)} (EL : Expr S L₀ L₀) (Rd : Expr S bw bw) (C : Expr S bw [])
    (ER : Expr S R₀ R₀) : Expr S (L₀ ++ (bw ++ R₀)) (L₀ ++ ([] ++ R₀)) :=
  Expr.tensor EL (Expr.tensor (Expr.comp Rd C) ER)

set_option maxHeartbeats 1600000 in
/-- **Rule 3 at the pairing of a closing as it is expanded** (Lemma 14.52, in the proof of Lemma 14.36): let the term of
a disc be `D'` followed by the idle wires `EL`, `ER` of the rest of the front around the readers `Rd` of the paired
part `Y Y^∨`, the bend word of the string `U`, and a tree `C` of natural coupons with the value of the identity pairing.
At consistent labels where the idle wires reduce to identities and the readers are the transported readers at the
slots `twg`, and at the numbers `tw₁`, `tw₃` of the remaining front, the value of the disc at every station is `κ'`
times the value of the paired disc at the numbers `tw₁`, `twg`, `tw₃`; `κ'` is the constant of Lemma 14.52. -/
theorem stationRow_closeExp (hcl : Rule3Clauses ML K hreaders act) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) (ρ : H) {p L₀ R₀ bw : List (Fin n)} (U : List (Fin n)) (hbw : bw = bendWord K U)
    (D' : Expr S p (L₀ ++ (bw ++ R₀))) (EL : Expr S L₀ L₀) (Rd : Expr S bw bw) (C : Expr S bw [])
    (ER : Expr S R₀ R₀)
    (hF : ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) C)
    (hU : Expr.Untwisted T.σ C) (hrep : MapRep T.dim mat C (capRep U.length))
    (μ : Expr.Labels R.Perms readers (Expr.comp D' (closeExpE EL Rd C ER)))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp D' (closeExpE EL Rd C ER)) μ)
    (hEL : IdleReduction EL (Expr.id L₀) μ.2.2.2.1 1) (hER : IdleReduction ER (Expr.id R₀) μ.2.2.2.2.2.2 1)
    (twg : TSel readers) (hg : TSel.letters twg = bw)
    (hRd : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ R₀ ρ) Rd
        μ.2.2.2.2.2.1.2.1 →
      Expr.top Rd μ.2.2.2.2.2.1.2.1 = 1 ∧
        T.unitL laws mat A readers hreaders (leftLift T.σ R₀ ρ) Rd μ.2.2.2.2.2.1.2.1 =
          T.selAtL laws bw (leftLift T.σ bw (leftLift T.σ R₀ ρ)) (TSel.pos twg))
    (tw₁ tw₃ : TSel readers) (h₁ : TSel.letters tw₁ = L₀) (h₃ : TSel.letters tw₃ = R₀)
    (hl : ∀ a ∈ L₀ ++ (bw ++ R₀), ∀ l, M.isLine (T.lo l a)) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ (Expr.comp D' (closeExpE EL Rd C ER)) μ (tw₁ ++ tw₃)
        (by rw [tsel_letters_append, h₁, h₃]; rfl) c =
      capConst ML K hreaders (leftLift T.σ R₀ ρ) U
          (T.selWord readers hreaders twg (leftLift T.σ bw (leftLift T.σ R₀ ρ)))
          ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ R₀ ρ)) c).getD c) •
        stationRow ML T mat A readers hreaders ρ D' μ.2.1 (tw₁ ++ (twg ++ tw₃))
          (by rw [tsel_letters_append, tsel_letters_append, h₁, hg, h₃]) c := by
  subst hbw
  have hred : IdleReduction (Expr.comp D' (closeExpE EL Rd C ER)) (Expr.comp D' (pairGenE K L₀ R₀ U (Expr.comp Rd C)))
      μ ((μ.1, μ.2.1, (μ.2.2.1, (1 : R.Perms), (μ.2.2.2.2.1, μ.2.2.2.2.2.1, (1 : R.Perms)))) :
        Expr.Labels R.Perms readers (Expr.comp D' (pairGenE K L₀ R₀ U (Expr.comp Rd C)))) :=
    .comp .keep (.tensor hEL (.tensor .keep hER))
  obtain ⟨hc', -, hv⟩ := T.idleReduction_sound laws hA hT hred ρ hc
  rw [stationRow_congr_unitL ML hA ρ _ _ μ _ hv]
  have hcRC : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ R₀ ρ)
      (Expr.comp Rd C) μ.2.2.2.2.2.1 := hc'.2.1.2.1.1
  obtain ⟨htR, hvR⟩ := hRd hcRC.1
  obtain ⟨hvC, htC⟩ := unitL_castCap_eq_stringCap K (hreaders := hreaders) hA hT C U rfl hF hU hrep _
    μ.2.2.2.2.2.1.2.2 hcRC.2.1
  have htop : Expr.top (Expr.comp Rd C) μ.2.2.2.2.2.1 = 1 := by
    have h2 : μ.2.2.2.2.2.1.1 = Expr.top C μ.2.2.2.2.2.1.2.2 * act _ (Expr.top Rd μ.2.2.2.2.2.1.2.1) := hcRC.2.2
    change μ.2.2.2.2.2.1.1 = 1
    rw [h2, htR, RecordDatum.act_one_right laws hA, mul_one]
    exact htC
  have hC : T.unitL laws mat A readers hreaders (leftLift T.σ R₀ ρ) (Expr.comp Rd C) μ.2.2.2.2.2.1 =
      T.unitL laws mat A readers hreaders (leftLift T.σ R₀ ρ) (stringCap K U) (stringCapL K U) *
        T.selAtL laws (bendWord K U) (leftLift T.σ (bendWord K U ++ R₀) ρ) (TSel.pos twg) := by
    rw [T.unitL_comp hA _ _ _ _ hcRC, hvR, leftLift_append]
    exact congrArg (· * _) hvC
  exact stationRow_pairGen K ML hcl hA hT ρ U (Expr.comp Rd C) D' _ hc' twg hg htop hC tw₁ tw₃ h₁ h₃ hl c

/-- **Where the two legs of every letter of a pairing carry the same number, `κ' ≠ 0`** (Lemma 14.52), at the numbers
`twg` of the paired part, a bend word, and `tw₃` of the rest `R₀` of the front on its right, a string of line letters. -/
theorem capConst_ne_zero_of_legsAgree (hcl : Rule3Clauses ML K hreaders act) (ρ : H) {R₀ bw : List (Fin n)}
    (U : List (Fin n)) (hbw : bw = bendWord K U) (twg tw₃ : TSel readers) (hg : TSel.letters twg = bw)
    (h₃ : TSel.letters tw₃ = R₀) (hl : ∀ a ∈ bw ++ R₀, ∀ l, M.isLine (T.lo l a)) (c : Fin M.blocks)
    (hd : LegsAgree K (leftLift T.σ R₀ ρ) U
        (T.selWord readers hreaders twg (leftLift T.σ bw (leftLift T.σ R₀ ρ)))
        ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ R₀ ρ)) c).getD c)) :
    capConst ML K hreaders (leftLift T.σ R₀ ρ) U
        (T.selWord readers hreaders twg (leftLift T.σ bw (leftLift T.σ R₀ ρ)))
        ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ R₀ ρ)) c).getD c) ≠ 0 := by
  subst hbw
  exact (hcl.2.2.1 ρ (L₀ := []) U (Expr.id (S := S) ([] ++ (bendWord K U ++ R₀))) (1 : R.Perms) [] twg tw₃ rfl hg h₃
    (by simpa using hl) c).2.2.2 hd

end CloseExp

end SymPlGH.Paper.StepsDiscs
