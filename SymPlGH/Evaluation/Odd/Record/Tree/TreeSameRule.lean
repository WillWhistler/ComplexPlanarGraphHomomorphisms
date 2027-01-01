module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSameSupport
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeKeepRule
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelPair

/-!
# The kernel test of the tree steps on legs

Lemma 15.23 (the kernel `Tr(M_z M_w)` of the local operators of a step), Lemmas 12.7 and 12.8.

The kernel of two tuples of legs before a step of the tree of a record expression is nonzero exactly when their keys
agree and the kernel of the passed states of the partial tree before the step, at labels read from the two tuples, is
nonzero (`trace_mLoc_mul`, `StepData.k0Loc_append`); that kernel is a sum of squared pairings of the passed states
(`trace_reducedOperator_mul`, `sum_mul_star_ne_zero_iff`). The passed states are ladder bond values of the complete
parts (`passedState_ladder`); the ladder carries no window letter but the letters of the window (`ladSeg_ne_window`,
`ladSeg_win_none`, `ladSeg_win_some_ge`, `closedLad_eq_zero`), so the pairing over the window line and the
coordinates of the window letter is the pairing over the window lines and letters of the closed ladder bond values
(`statePairing_passed`, `trace_passed_ne_zero_iff`), which is the reading of the record tree of the kernel test
(`sameTree_support`, `rootK0at_ne_zero_iff`, `treeRule_same_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Record SymPlGH.Evaluation.Summation
open SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Phase (sumCodes)
open scoped BigOperators ComplexOrder

/-- **A sum of squared moduli vanishes only when every term does.** -/
theorem sum_mul_star_ne_zero_iff {ι κ : Type} [Fintype ι] [Fintype κ] (z : ι → κ → ℂ) :
    ∑ p, ∑ p', z p p' * star (z p p') ≠ 0 ↔ ∃ p p', z p p' ≠ 0 := by
  have h := sum_mul_star_eq_zero_iff (fun q : ι × κ => z q.1 q.2)
  simp only [Fintype.sum_prod_type, funext_iff, Pi.zero_apply, Prod.forall] at h
  simp only [ne_eq, h, not_forall]

namespace RecordDatum

namespace StepData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {d q : ℕ} {code : R.Perms ↪ Fin d}
  {hr : ∀ a, R.readerCount a ≤ d} {CL : RecordCodeLegs R laws q} {e : Expr R.signature [] []} {Κ : Type} {N : ℕ}
  (D : StepData code hr CL e Κ N)

/-- **The kernel of two tuples read at labels** under the conditions of both. -/
theorem k0Loc_append {j : ℕ} {a b : Fin (R.legArity laws CL e) → Fin q}
    {ℓa ℓb : Expr.Labels R.Perms R.readerCount e} (ha : D.labels j a = some ℓa) (hb : D.labels j b = some ℓb)
    (hc : D.cond j ℓa ∧ D.cond j ℓb) : D.k0Loc j (Fin.append a b) = D.K0 j ℓa ℓb := by
  classical
  have hl : (fun i => Fin.append a b (Fin.castAdd _ i)) = a := funext fun i => Fin.append_left a b i
  have hr' : (fun i => Fin.append a b (Fin.natAdd _ i)) = b := funext fun i => Fin.append_right a b i
  unfold k0Loc
  simp only [hl, hr', ha, hb]
  exact ite_eq_left hc

end StepData

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-! ## The window letter of the ladder -/

/-- **Without a window letter ahead, the ladder carries the window letter unchanged.** -/
theorem ladSeg_ne_window : ∀ (ts : List (Option (Fin R.letters))) (cs : List ℕ) (k : ℕ) (β γ : ℕ) (w : Option ℕ)
    (β' γ' : ℕ) (w' : Option ℕ) (ys : List ℕ), w ≠ w' → R.ladSeg laws ts cs k false β γ w β' γ' w' ys = 0
  | [], [], _, β, γ, w, β', γ', w', [], h => by simp [ladSeg, h]
  | [], [], _, _, _, _, _, _, _, _ :: _, _ => by simp [ladSeg]
  | [], _ :: _, _, _, _, _, _, _, _, _, _ => by simp [ladSeg]
  | _ :: _, [], _, _, _, _, _, _, _, _, _ => by simp [ladSeg]
  | none :: ts, c :: cs, k, β, γ, w, β', γ', w', ys, h => by
    simp only [ladSeg]
    exact Finset.sum_eq_zero fun σ _ => by rw [ladSeg_ne_window ts cs k σ γ w β' γ' w' ys h, mul_zero]
  | some a :: ts, c :: cs, k + 1, β, γ, w, β', γ', w', y :: ys, h => by
    simp only [ladSeg]
    exact Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun t _ => by
      rw [ladSeg_ne_window ts cs k σ t w β' γ' w' ys h, mul_zero]
  | some a :: ts, c :: cs, k + 1, _, _, _, _, _, _, [], _ => by simp [ladSeg]
  | some a :: ts, c :: cs, 0, β, γ, w, β', γ', w', y :: ys, h => by
    simp only [ladSeg]
    exact Finset.sum_eq_zero fun σ _ => by rw [ladSeg_ne_window ts cs 0 σ γ w β' γ' w' ys h, mul_zero]
  | some a :: ts, c :: cs, 0, _, _, _, _, _, _, [], _ => by simp [ladSeg]

/-- **With the window letter ahead, the ladder ends with a window letter.** -/
theorem ladSeg_win_none : ∀ (ts : List (Option (Fin R.letters))) (cs : List ℕ) (k : ℕ) (β γ : ℕ) (w : Option ℕ)
    (β' γ' : ℕ) (ys : List ℕ), k + 1 ≤ R.nLetters ts → R.ladSeg laws ts cs k true β γ w β' γ' none ys = 0
  | [], _, _, _, _, _, _, _, _, h => by simp [nLetters] at h
  | _ :: _, [], _, _, _, _, _, _, _, _ => by simp [ladSeg]
  | none :: ts, c :: cs, k, β, γ, w, β', γ', ys, h => by
    simp only [ladSeg]
    exact Finset.sum_eq_zero fun σ _ => by
      rw [ladSeg_win_none ts cs k σ γ w β' γ' ys (by rwa [R.nLetters_cons_none] at h), mul_zero]
  | some a :: ts, c :: cs, k + 1, β, γ, w, β', γ', y :: ys, h => by
    simp only [ladSeg]
    exact Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun t _ => by
      rw [ladSeg_win_none ts cs k σ t w β' γ' ys (by rw [R.nLetters_cons_some] at h; omega), mul_zero]
  | some a :: ts, c :: cs, k + 1, _, _, _, _, _, [], _ => by simp [ladSeg]
  | some a :: ts, c :: cs, 0, β, γ, w, β', γ', ys, _ => by
    simp only [ladSeg]
    split_ifs
    · exact Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun u _ => by
        rw [R.ladSeg_ne_window laws ts cs 0 σ γ (some u) β' γ' none ys (by simp), mul_zero]
    · rfl

/-- **The window letter code ends below the dimension of the window letter.** -/
theorem ladSeg_win_some_ge : ∀ (ts : List (Option (Fin R.letters))) (cs : List ℕ) (k : ℕ) (β γ : ℕ)
    (w : Option ℕ) (β' γ' : ℕ) (u : ℕ) (ys : List ℕ) (a : Fin R.letters),
    (ts.filterMap id)[k]? = some a → R.letterDim a ≤ u → R.ladSeg laws ts cs k true β γ w β' γ' (some u) ys = 0
  | [], _, _, _, _, _, _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _ => by simp [ladSeg]
  | none :: ts, c :: cs, k, β, γ, w, β', γ', u, ys, a, h, hu => by
    simp only [ladSeg]
    exact Finset.sum_eq_zero fun σ _ => by
      rw [ladSeg_win_some_ge ts cs k σ γ w β' γ' u ys a (by simpa using h) hu, mul_zero]
  | some b :: ts, c :: cs, k + 1, β, γ, w, β', γ', u, y :: ys, a, h, hu => by
    simp only [ladSeg]
    exact Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun t _ => by
      rw [ladSeg_win_some_ge ts cs k σ t w β' γ' u ys a (by
        rw [R.filterMap_cons_some_id] at h
        simpa using h) hu, mul_zero]
  | some b :: ts, c :: cs, k + 1, _, _, _, _, _, _, [], _, _, _ => by simp [ladSeg]
  | some b :: ts, c :: cs, 0, β, γ, w, β', γ', u, ys, a, h, hu => by
    rw [R.filterMap_cons_some_id] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [ladSeg]
    split_ifs
    · exact Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun u' hu' => by
        have : u' ≠ u := by
          have := Finset.mem_range.mp hu'
          omega
        rw [R.ladSeg_ne_window laws ts cs 0 σ γ (some u') β' γ' (some u) ys (by simpa using this), mul_zero]
    · rfl

/-! ## The closed ladder off the window -/

/-- **The closed ladder bond value vanishes** at a window line and letter where every ladder ending there vanishes. -/
theorem closedLad_eq_zero (As : List (DTree (DNode R) × List (Option (Fin R.letters))))
    (hf : ∀ A ∈ As, R.TreeFacts laws A) (k : ℕ) (win : Bool) (s : R.Reg) (ys : List ℕ)
    (hy : ys.length + (if win then 1 else 0) = R.lettersL As) (hk : k + (if win then 1 else 0) ≤ R.lettersL As)
    (ρ : R.Reg) (wv : Option (Fin R.choiceBound))
    (h0 : ∀ cs β γ β', R.ladSeg laws (R.joinT laws As).2 cs k win β γ none β' ρ.val (R.wCode wv) ys = 0) :
    R.closedLad laws As k win s ys ρ wv = 0 := by
  obtain ⟨-, -, hdims, -, -⟩ := R.treeFacts_joinT laws As hf
  have hn' : R.nLetters (R.joinT laws As).2 = R.lettersL As := by
    rw [nLetters, R.joinT_letters, R.length_wordL]
  unfold closedLad
  refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun τ _ => mul_eq_zero_of_right _ ?_
  rw [R.semB_ladMats laws _ _ k win ys hdims (by rw [hn', ← hy]) (by rw [hn']; exact hk), sumCodes_eq_codeSet]
  exact Finset.sum_eq_zero fun cs _ => mul_eq_zero_of_right _ (h0 cs r'.val r'.val τ.val)

/-- Without a window letter, the closed ladder carries no window letter. -/
theorem closedLad_false_some (As : List (DTree (DNode R) × List (Option (Fin R.letters))))
    (hf : ∀ A ∈ As, R.TreeFacts laws A) (k : ℕ) (s : R.Reg) (ys : List ℕ) (hy : ys.length = R.lettersL As)
    (hk : k ≤ R.lettersL As) (ρ : R.Reg) (u : Fin R.choiceBound) :
    R.closedLad laws As k false s ys ρ (some u) = 0 :=
  R.closedLad_eq_zero laws As hf k false s ys (by simpa using hy) (by simpa using hk) ρ (some u)
    fun cs β γ β' => R.ladSeg_ne_window laws _ cs k β γ none β' ρ.val (R.wCode (some u)) ys (by simp [wCode])

/-- With a window letter, the closed ladder carries a window letter. -/
theorem closedLad_true_none (As : List (DTree (DNode R) × List (Option (Fin R.letters))))
    (hf : ∀ A ∈ As, R.TreeFacts laws A) (k : ℕ) (s : R.Reg) (ys : List ℕ) (hy : ys.length + 1 = R.lettersL As)
    (hk : k + 1 ≤ R.lettersL As) (ρ : R.Reg) :
    R.closedLad laws As k true s ys ρ none = 0 := by
  have hn' : R.nLetters (R.joinT laws As).2 = R.lettersL As := by
    rw [nLetters, R.joinT_letters, R.length_wordL]
  exact R.closedLad_eq_zero laws As hf k true s ys (by simpa using hy) (by simpa using hk) ρ none
    fun cs β γ β' => R.ladSeg_win_none laws _ cs k β γ none β' ρ.val ys (by rw [hn']; exact hk)

/-- With a window letter, the closed ladder carries a code below the dimension of the window letter. -/
theorem closedLad_true_ge (As : List (DTree (DNode R) × List (Option (Fin R.letters))))
    (hf : ∀ A ∈ As, R.TreeFacts laws A) (k : ℕ) (s : R.Reg) (ys : List ℕ) (hy : ys.length + 1 = R.lettersL As)
    (hk : k + 1 ≤ R.lettersL As) (ρ : R.Reg) (a : Fin R.letters) (ha : (R.wordL As)[k]? = some a)
    (u : Fin R.choiceBound) (hu : R.letterDim a ≤ u.val) :
    R.closedLad laws As k true s ys ρ (some u) = 0 :=
  R.closedLad_eq_zero laws As hf k true s ys (by simpa using hy) (by simpa using hk) ρ (some u)
    fun cs β γ β' => R.ladSeg_win_some_ge laws _ cs k β γ none β' ρ.val u.val ys a
      (by rw [R.joinT_letters]; exact ha) hu

/-! ## The pairing of two passed states -/

/-- **The pairing of two passed states represented in codes** (Section 15): over the window line and the coordinates
of the window letter, it is the pairing over the window lines and letters of the closed ladder bond value of the first
parts with the conjugate of that of the second. -/
theorem statePairing_passed {wP : List (Fin R.letters)}
    (M M' : Matrix (R.Reg × WordIdx R.letterDim wP) (R.Reg × WordIdx R.letterDim []) L.K)
    (As As' : List (DTree (DNode R) × List (Option (Fin R.letters)))) (h : R.CodeRepL laws M As)
    (h' : R.CodeRepL laws M' As') (l x r : List (Fin R.letters)) (hw : wP = (l ++ x) ++ r) (win : Bool)
    (hx : x.length = if win then 1 else 0) (s s' : R.Reg) (xl xl' : WordIdx R.letterDim l)
    (xr xr' : WordIdx R.letterDim r) :
    statePairing (R.passedState laws l x r (R.castState hw (M *ᵥ R.rootStart s)))
        (R.passedState laws l x r (R.castState hw (M' *ᵥ R.rootStart s'))) (xl, xr) (xl', xr') =
      L.complexEmbedding (∑ ρ : R.Reg, ∑ wv : Option (Fin R.choiceBound),
        R.closedLad laws As l.length win s (R.wordCodes l xl ++ R.wordCodes r xr) ρ wv *
          R.conj (R.closedLad laws As' l.length win s' (R.wordCodes l xl' ++ R.wordCodes r xr') ρ wv)) := by
  obtain ⟨hf, hwd, -⟩ := id h
  obtain ⟨hf', hwd', -⟩ := id h'
  have hlen : ∀ Bs : List (DTree (DNode R) × List (Option (Fin R.letters))), R.wordL Bs = wP →
      R.lettersL Bs = l.length + x.length + r.length := fun Bs hB => by
    rw [← R.length_wordL, hB, hw]
    simp only [List.length_append]
  have hys : ∀ (yl : WordIdx R.letterDim l) (yr : WordIdx R.letterDim r),
      (R.wordCodes l yl ++ R.wordCodes r yr).length = l.length + r.length := fun yl yr => by
    rw [List.length_append, R.length_wordCodes, R.length_wordCodes]
  have hL : ∀ (N : Matrix (R.Reg × WordIdx R.letterDim wP) (R.Reg × WordIdx R.letterDim []) L.K)
      (Bs : List (DTree (DNode R) × List (Option (Fin R.letters)))), R.CodeRepL laws N Bs → ∀ (σ ρ : R.Reg)
      (yl : WordIdx R.letterDim l) (xu : WordIdx R.letterDim x) (yr : WordIdx R.letterDim r) (u : ℕ)
      (wv : Option (Fin R.choiceBound)), R.wordCodes x xu = (if win then [u] else []) →
      R.wCode wv = (if win then some u else none) →
      R.passedState laws l x r (R.castState hw (N *ᵥ R.rootStart σ)) (yl, (ρ, xu), yr) =
        L.complexEmbedding (R.closedLad laws Bs l.length win σ (R.wordCodes l yl ++ R.wordCodes r yr) ρ wv) :=
    fun N Bs hN σ ρ yl xu yr u wv hxu hwv =>
      R.passedState_ladder laws N Bs hN l x r hw win σ ρ yl xu yr u wv hxu hwv
  have hstar : ∀ z z' : L.K, L.complexEmbedding z * Star.star (L.complexEmbedding z') =
      L.complexEmbedding (z * R.conj z') := fun z z' => by
    rw [map_mul, laws.conj_embedding]
    rfl
  unfold statePairing
  rw [Fintype.sum_prod_type, map_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [map_sum]
  cases win with
  | false =>
    obtain rfl : x = [] := by simpa using hx
    refine Fintype.sum_of_injective (fun _ => (none : Option (Fin R.choiceBound))) (fun _ _ _ => rfl) _ _
      (fun wv hw0 => ?_) (fun xu => ?_)
    · rcases wv with _ | u
      · exact absurd ⟨(), rfl⟩ hw0
      · rw [R.closedLad_false_some laws As hf l.length s _ (by rw [hys, hlen As hwd]; simp)
          (by rw [hlen As hwd]; omega) ρ u, zero_mul, map_zero]
    · rw [hL M As h s ρ xl xu xr 0 none rfl rfl, hL M' As' h' s' ρ xl' xu xr' 0 none rfl rfl, hstar]
  | true =>
    obtain ⟨a, rfl⟩ : ∃ a, x = [a] := List.length_eq_one_iff.mp (by simpa using hx)
    have hka : (R.wordL As)[l.length]? = some a := by
      rw [hwd, hw, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]
      rfl
    have hy1 : (R.wordCodes l xl ++ R.wordCodes r xr).length + 1 = R.lettersL As := by
      rw [hys, hlen As hwd, List.length_singleton]
      omega
    have hk1 : l.length + 1 ≤ R.lettersL As := by
      rw [hlen As hwd, List.length_singleton]
      omega
    refine Fintype.sum_of_injective (fun xu : WordIdx R.letterDim [a] =>
        some (⟨xu.1.val, lt_trans xu.1.isLt (R.letterDim_lt_choiceBound a)⟩ : Fin R.choiceBound))
      (fun xu xu' he => ?_) _ _ (fun wv hw0 => ?_) (fun xu => ?_)
    · simp only [Option.some.injEq, Fin.mk.injEq] at he
      exact Prod.ext (Fin.ext he) rfl
    · rcases wv with _ | u
      · rw [R.closedLad_true_none laws As hf l.length s _ hy1 hk1 ρ, zero_mul, map_zero]
      · have hge : R.letterDim a ≤ u.val := by
          by_contra hlt
          exact hw0 ⟨(⟨u.val, by omega⟩, ()), rfl⟩
        rw [R.closedLad_true_ge laws As hf l.length s _ hy1 hk1 ρ a hka u hge, zero_mul, map_zero]
    · have hv : xu.1.val < R.choiceBound := lt_trans xu.1.isLt (R.letterDim_lt_choiceBound a)
      rw [hL M As h s ρ xl xu xr xu.1.val (some ⟨xu.1.val, hv⟩) (by simp [wordCodes]) rfl,
        hL M' As' h' s' ρ xl' xu xr' xu.1.val (some ⟨xu.1.val, hv⟩) (by simp [wordCodes]) rfl, hstar]

/-- **Two passed states represented in codes have a nonzero kernel** (Section 15) exactly when some letter
coordinates left and right of the window give a nonzero pairing of the closed ladder bond values. -/
theorem trace_passed_ne_zero_iff {wP : List (Fin R.letters)}
    (M M' : Matrix (R.Reg × WordIdx R.letterDim wP) (R.Reg × WordIdx R.letterDim []) L.K)
    (As As' : List (DTree (DNode R) × List (Option (Fin R.letters)))) (h : R.CodeRepL laws M As)
    (h' : R.CodeRepL laws M' As') (l x r : List (Fin R.letters)) (hw : wP = (l ++ x) ++ r) (win : Bool)
    (hx : x.length = if win then 1 else 0) (s s' : R.Reg) :
    (reducedOperator (R.passedState laws l x r (R.castState hw (M *ᵥ R.rootStart s))) *
        reducedOperator (R.passedState laws l x r (R.castState hw (M' *ᵥ R.rootStart s')))).trace ≠ 0 ↔
      ∃ (xl xl' : WordIdx R.letterDim l) (xr xr' : WordIdx R.letterDim r),
        ∑ ρ : R.Reg, ∑ wv : Option (Fin R.choiceBound),
          R.closedLad laws As l.length win s (R.wordCodes l xl ++ R.wordCodes r xr) ρ wv *
            R.conj (R.closedLad laws As' l.length win s' (R.wordCodes l xl' ++ R.wordCodes r xr') ρ wv) ≠ 0 := by
  rw [trace_reducedOperator_mul, sum_mul_star_ne_zero_iff]
  constructor
  · rintro ⟨⟨xl, xr⟩, ⟨xl', xr'⟩, hp⟩
    rw [R.statePairing_passed laws M M' As As' h h' l x r hw win hx s s' xl xl' xr xr', map_ne_zero] at hp
    exact ⟨xl, xl', xr, xr', hp⟩
  · rintro ⟨xl, xl', xr, xr', hp⟩
    refine ⟨(xl, xr), (xl', xr'), ?_⟩
    rw [R.statePairing_passed laws M M' As As' h h' l x r hw win hx s s' xl xl' xr xr', map_ne_zero]
    exact hp

/-! ## The kernel test of a step -/

open Bend

variable {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)
variable {w : List (Fin R.letters)} (m : Expr R.signature [] w) (c : Expr R.signature w [])
variable {pc : R.Perms → Fin d}

/-- **The kernel of the passed states before a step** (Section 15) at labels of the record expression is nonzero
exactly when the complete parts of the partial tree at both labels are nonzero and the record tree of the kernel test
of these parts has a completion with a nonzero reading. -/
theorem rootK0at_ne_zero_iff (hpc : Function.Injective pc) (hm : IsFlatTreeState m) {j : ℕ}
    (hj : j ≤ R.treeStepCount m) (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) (win : Bool)
    (hwin : (R.rootMove m c j).x.length = if win then 1 else 0) (i₀ : Fin (R.sameWidth laws pc)) :
    R.rootK0at m c laws j ((R.rootPart m c j).lab ℓ) ((R.rootPart m c j).lab ℓ') ≠ 0 ↔
      ∃ As As', optAll (R.piecesT laws m ℓ.2.1 j) = some As ∧ optAll (R.piecesT laws m ℓ'.2.1 j) = some As' ∧
        ∃ a' : (R.sameTree laws pc As As' (R.rootMove m c j).l.length win).Completion,
          (R.sameTree laws pc As As' (R.rootMove m c j).l.length win).message (R.sameTables laws pc i₀) a' i₀ ≠ 0 := by
  have hw := R.root_window m c laws hm hj
  have hpass : ∀ (lab : Expr.Labels R.Perms R.readerCount (R.rootPart m c j).P) (s : R.Reg),
      R.rootPassed m c laws j lab s =
        R.passedState laws _ _ _ (R.castState hw (R.termX laws (R.rootPart m c j).P lab *ᵥ R.rootStart s)) := by
    intro lab s
    unfold rootPassed
    rw [dite_eq_left hw]
  have hnn : ∀ (t t' : WordIdx R.letterDim (R.rootMove m c j).l × (R.Reg × WordIdx R.letterDim (R.rootMove m c j).x) ×
      WordIdx R.letterDim (R.rootMove m c j).r → ℂ), 0 ≤ (reducedOperator t * reducedOperator t').trace :=
    fun t t' => IsGram.trace_mul_nonneg (isGram_reducedOperator _) (isGram_reducedOperator _)
  have h1 : R.rootK0at m c laws j ((R.rootPart m c j).lab ℓ) ((R.rootPart m c j).lab ℓ') ≠ 0 ↔
      ∃ s s', (reducedOperator (R.rootPassed m c laws j ((R.rootPart m c j).lab ℓ) s) *
        reducedOperator (R.rootPassed m c laws j ((R.rootPart m c j).lab ℓ') s')).trace ≠ 0 := by
    unfold rootK0at
    rw [Ne, Finset.sum_eq_zero_iff_of_nonneg fun s _ => Finset.sum_nonneg fun s' _ => hnn _ _]
    simp only [Finset.mem_univ, true_implies, not_forall]
    refine exists_congr fun s => ?_
    rw [Finset.sum_eq_zero_iff_of_nonneg fun s' _ => hnn _ _]
    simp only [Finset.mem_univ, true_implies, not_forall, ne_eq]
  rw [h1]
  simp only [hpass]
  have hrep : R.CodeRepO laws (R.termX laws (R.rootPart m c j).P ((R.rootPart m c j).lab ℓ))
      (optAll (R.piecesT laws m ℓ.2.1 j)) := R.codeRep_treePart laws hm j hj ℓ.2.1
  have hrep' : R.CodeRepO laws (R.termX laws (R.rootPart m c j).P ((R.rootPart m c j).lab ℓ'))
      (optAll (R.piecesT laws m ℓ'.2.1 j)) := R.codeRep_treePart laws hm j hj ℓ'.2.1
  have hzero : ∀ (lab : Expr.Labels R.Perms R.readerCount (R.rootPart m c j).P),
      R.termX laws (R.rootPart m c j).P lab = 0 → ∀ s,
        reducedOperator (R.passedState laws _ _ _
          (R.castState hw (R.termX laws (R.rootPart m c j).P lab *ᵥ R.rootStart s))) = 0 := by
    intro lab h0 s
    rw [reducedOperator_eq_zero_iff, R.passedState_eq_zero_iff laws, castState_eq_zero_iff, h0,
      Matrix.zero_mulVec]
  rcases ho : optAll (R.piecesT laws m ℓ.2.1 j) with _ | As
  · rw [ho] at hrep
    constructor
    · rintro ⟨s, s', hs⟩
      rw [hzero _ hrep s, Matrix.zero_mul, Matrix.trace_zero] at hs
      exact absurd rfl hs
    · rintro ⟨As, As', h, -⟩
      exact absurd h (by simp)
  rcases ho' : optAll (R.piecesT laws m ℓ'.2.1 j) with _ | As'
  · rw [ho'] at hrep'
    constructor
    · rintro ⟨s, s', hs⟩
      rw [hzero _ hrep' s', Matrix.mul_zero, Matrix.trace_zero] at hs
      exact absurd rfl hs
    · rintro ⟨As₁, As₁', -, h, -⟩
      exact absurd h (by simp)
  rw [ho] at hrep
  rw [ho'] at hrep'
  obtain ⟨hf, hwd, -⟩ := id hrep
  obtain ⟨hf', hwd', -⟩ := id hrep'
  have hS := R.sameTree_support laws hpc i₀ As As' hf hf' _ _ _ (hwd.trans hw) (hwd'.trans hw) win hwin
  constructor
  · rintro ⟨s, s', hs⟩
    obtain ⟨xl, xl', xr, xr', hp⟩ :=
      (R.trace_passed_ne_zero_iff laws _ _ As As' hrep hrep' _ _ _ hw win hwin s s').mp hs
    exact ⟨As, As', rfl, rfl, hS.mpr ⟨s, s', xl, xl', xr, xr', hp⟩⟩
  · rintro ⟨As₁, As₁', h, h', ha⟩
    obtain rfl := Option.some.inj h
    obtain rfl := Option.some.inj h'
    obtain ⟨s, s', xl, xl', xr, xr', hp⟩ := hS.mp ha
    exact ⟨s, s', (R.trace_passed_ne_zero_iff laws _ _ As As' hrep hrep' _ _ _ hw win hwin s s').mpr
      ⟨xl, xl', xr, xr', hp⟩⟩

/-- **The kernel test of a step of the tree** (Lemmas 12.7, 12.8 and 15.23): for labels agreeing with two tuples of legs
on the positions read before the step, the kernel of the tuples is nonzero exactly when their keys agree, the complete
parts of the partial tree at both labels are nonzero, and the record tree of the kernel test of these parts has a
completion with a nonzero reading. -/
theorem treeRule_same_iff (hpc : Function.Injective pc) (hm : IsFlatTreeState m) {j : ℕ}
    (hj : j ≤ R.treeStepCount m) (a b : Fin (R.legArity laws CL (Expr.comp m c)) → Fin q)
    (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp m c))
    (hℓ : ∀ i, (R.rootData code hr CL m c).pre j i →
      CL.termBlocks code _ i (Expr.codeTuple code hr _ ℓ i) = some (blocksOf (CL.termWidth _) a i))
    (hℓ' : ∀ i, (R.rootData code hr CL m c).pre j i →
      CL.termBlocks code _ i (Expr.codeTuple code hr _ ℓ' i) = some (blocksOf (CL.termWidth _) b i))
    (win : Bool) (hwin : (R.rootMove m c j).x.length = if win then 1 else 0) (i₀ : Fin (R.sameWidth laws pc)) :
    ((R.treeRule code hr CL m c hm).M j a * (R.treeRule code hr CL m c hm).M j b).trace ≠ 0 ↔
      R.rootKey CL m c j a = R.rootKey CL m c j b ∧
        ∃ As As', optAll (R.piecesT laws m ℓ.2.1 j) = some As ∧ optAll (R.piecesT laws m ℓ'.2.1 j) = some As' ∧
          ∃ a' : (R.sameTree laws pc As As' (R.rootMove m c j).l.length win).Completion,
            (R.sameTree laws pc As As' (R.rootMove m c j).l.length win).message (R.sameTables laws pc i₀) a' i₀ ≠
              0 := by
  obtain ⟨ℓa, hℓa, hlaba⟩ := R.exists_labels_of_agree code hr CL m c hm j a ℓ hℓ
  obtain ⟨ℓb, hℓb, hlabb⟩ := R.exists_labels_of_agree code hr CL m c hm j b ℓ' hℓ'
  have hK0 : (R.treeRule code hr CL m c hm).K0 j (Fin.append a b) =
      R.rootK0at m c laws j ((R.rootPart m c j).lab ℓ) ((R.rootPart m c j).lab ℓ') := by
    change (R.rootData code hr CL m c).k0Loc j (Fin.append a b) = _
    rw [(R.rootData code hr CL m c).k0Loc_append hℓa hℓb ⟨trivial, trivial⟩, ← hlaba, ← hlabb]
    rfl
  rw [(R.treeRule code hr CL m c hm).kernel j (by change j < R.treeStepCount m + 1; omega) a b, hK0,
    ← R.rootK0at_ne_zero_iff laws m c hpc hm hj ℓ ℓ' win hwin i₀]
  by_cases hk : R.rootKey CL m c j a = R.rootKey CL m c j b
  · rw [ite_eq_left (show (R.treeRule code hr CL m c hm).window j a b from hk)]
    exact ⟨fun h => ⟨hk, h⟩, fun h => h.2⟩
  · rw [ite_eq_right (show ¬ (R.treeRule code hr CL m c hm).window j a b from hk)]
    exact ⟨fun h => absurd rfl h, fun h => absurd h.1 hk⟩

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
