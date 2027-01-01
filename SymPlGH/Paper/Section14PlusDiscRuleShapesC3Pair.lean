module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC3Bend

/-!
# The pairing of a disc as it is expanded (Lemma 14.52, in the proof of Lemma 14.36)

Written out, the pairing of the two parts `Y Y^∨` of the front `L₀ Y Y^∨ R₀` of a disc reads the numbers of the letters
of `Y Y^∨` only, then pairs them, the identities of `L₀` and `R₀` beside it (`pairReadE`). Lemma 14.52 reads the numbers
of the whole front first (`pairingE` after `readsOn`). At the numbers `tw₁`, `tw₃` of the remaining front the two agree:
the readers of `L₀` and `R₀` pass the pairing and are absorbed by the probe row there (`sandwich_cap_mul_selAtL`). So the
value of the pairing at a station is `κ'` times the value of the paired disc at the numbers `tw₁`, the slots of the
readers of `Y Y^∨`, `tw₃` (`stationRow_pairRead`).

* `sandwich_cap_mul_selAtL`: **the readers of the outer words pass a map into the empty word between identities**;
* `pairReadE`: the pairing that reads the paired part only;
* `tselOfReads`: the numbers read by a layer of readers;
* `stationRow_pairRead`: **the value of the pairing at a station** in the form of Lemma 14.52.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum LiftedLetters
open SymPlGH.Record.Direct (readsOn)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}

/-- The positions of the outer words of a word with a middle part removed. -/
def outerPos (l c : List (Fin n)) (P : ℕ → ℕ) : ℕ → ℕ := fun k => if k < l.length then P k else P (k + c.length)

/-- **The readers of the outer words pass a map into the empty word between identities** (Lemma 13.19 at the lifts):
the identities of `l` and `r` around a map `C` from a word of trivial permutation to the empty word, after the readers
of the whole word, are the readers of `l` and `r` after the identities around `C` after the readers of its source. -/
theorem sandwich_cap_mul_selAtL (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (l r : List (Fin n))
    {c : List (Fin n)} (C C' : Expr S c [])
    (ℓC : Expr.Labels R.Perms readers (Expr.tensor (Expr.id (S := S) l) (Expr.tensor C (Expr.id r))))
    (ℓC' : Expr.Labels R.Perms readers (Expr.tensor (Expr.id (S := S) l) (Expr.tensor C' (Expr.id r))))
    (hcC : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id l) (Expr.tensor C (Expr.id r))) ℓC)
    (hcC' : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id l) (Expr.tensor C' (Expr.id r))) ℓC')
    (htC : Expr.top C ℓC.2.2.2.1 = 1) (htC' : Expr.top C' ℓC'.2.2.2.1 = 1) (hc : wordPerm T.σ c = 1)
    (P : ℕ → ℕ)
    (hC : T.unitL laws mat A readers hreaders (leftLift T.σ r ρ) C ℓC.2.2.2.1 *
        T.selAtL laws c (leftLift T.σ (c ++ r) ρ) (fun k => P (k + l.length)) =
      T.unitL laws mat A readers hreaders (leftLift T.σ r ρ) C' ℓC'.2.2.2.1) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id l) (Expr.tensor C (Expr.id r))) ℓC *
        T.selAtL laws (l ++ (c ++ r)) (leftLift T.σ (l ++ (c ++ r)) ρ) P =
      T.selAtL laws (l ++ ([] ++ r)) (leftLift T.σ (l ++ ([] ++ r)) ρ) (outerPos l c P) *
        T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id l) (Expr.tensor C' (Expr.id r))) ℓC' := by
  have htw : nodeTwist T.σ c [] (leftLift T.σ r ρ) = 1 := by
    simp only [nodeTwist, leftLift, hc, wordPerm_nil, inv_one, one_mul, inv_mul_cancel]
  have hsC : storedList R A (Expr.top C ℓC.2.2.2.1) (nodeTwist T.σ c [] (leftLift T.σ r ρ)) = 1 := by
    rw [htC, htw, storedList_one_one (laws := laws) hA]
  have hsC' : storedList R A (Expr.top C' ℓC'.2.2.2.1) (nodeTwist T.σ c [] (leftLift T.σ r ρ)) = 1 := by
    rw [htC', htw, storedList_one_one (laws := laws) hA]
  have hl₂ : leftLift T.σ (c ++ r) ρ = wordPerm T.σ l * leftLift T.σ (l ++ (c ++ r)) ρ :=
    (wordPerm_mul_leftLift_append T.σ l (c ++ r) ρ).symm
  have hl₃ : leftLift T.σ r ρ = wordPerm T.σ c * leftLift T.σ (c ++ r) ρ :=
    (wordPerm_mul_leftLift_append T.σ c r ρ).symm
  have hl₂' : leftLift T.σ ([] ++ r) ρ = wordPerm T.σ l * leftLift T.σ (l ++ ([] ++ r)) ρ :=
    (wordPerm_mul_leftLift_append T.σ l ([] ++ r) ρ).symm
  have hl₃' : leftLift T.σ r ρ = wordPerm T.σ [] * leftLift T.σ ([] ++ r) ρ := by
    rw [wordPerm_nil, one_mul]; rfl
  have hl₁ : leftLift T.σ (l ++ ([] ++ r)) ρ = leftLift T.σ (l ++ (c ++ r)) ρ := by
    simp only [leftLift, wordPerm_append, hc, wordPerm_nil, mul_one]
  refine matrix_eq_of_relL₃ (T := T) (laws := laws) l c r (leftLift T.σ (l ++ (c ++ r)) ρ)
    (leftLift T.σ (c ++ r) ρ) _ _ fun x y z => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    T.selAtL_relL₃ laws l c r _ _ _ hl₂ hl₃ P x y z,
    T.unitL_sandwich_relL laws hA hT ρ l r C ℓC hcC, hsC, Matrix.one_kronecker_one, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, hC,
    T.unitL_sandwich_relL laws hA hT ρ l r C' ℓC' hcC', hsC', Matrix.one_kronecker_one, Matrix.one_mulVec,
    T.selAtL_relL₃ laws l [] r _ _ _ hl₂' hl₃' (outerPos l c P), T.selAtL_nil, Matrix.one_mulVec, hl₁]
  congr 2
  · exact selAtL_congr_pos (T := T) (laws := laws) l _ fun k hk => by
      simp only [outerPos, hk, ↓reduceIte]
  · exact congrArg (· *ᵥ z) (selAtL_congr_pos (T := T) (laws := laws) r _ fun k hk => by
      simp only [outerPos, List.length_nil, add_zero]
      rw [ite_eq_right (by omega)]
      congr 1
      omega)

/-! ## The pairing that reads the paired part only -/

section PairRead

variable (K : LoopCaps R laws T S mat A)

/-- **The pairing of the parts `Y Y^∨` of a front as it is expanded**: the readers of `Y Y^∨` and the pairing, between
the identities of the rest of the front. -/
abbrev pairReadE (L₀ R₀ U : List (Fin n)) : Expr S (L₀ ++ (bendWord K U ++ R₀)) (L₀ ++ ([] ++ R₀)) :=
  Expr.tensor (Expr.id L₀) (Expr.tensor (Expr.comp (readsOn (bendWord K U)) (stringCap K U)) (Expr.id R₀))

omit K in
/-- **The numbers read by a layer of readers.** -/
def tselOfReads : (w : List (Fin n)) → Expr.Labels R.Perms readers (readsOn (S := S) w) → TSel readers
  | [], _ => []
  | a :: w, ℓ => ⟨a, ℓ.2.1.2⟩ :: tselOfReads w ℓ.2.2

omit K in
theorem letters_tselOfReads : ∀ (w : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (readsOn (S := S) w)),
    TSel.letters (tselOfReads w ℓ) = w
  | [], _ => rfl
  | a :: w, ℓ => congrArg (a :: ·) (letters_tselOfReads w ℓ.2.2)

omit K in
theorem pos_tselOfReads : ∀ (w : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (readsOn (S := S) w)),
    TSel.pos (tselOfReads w ℓ) = LiftedLetters.readsPosL readers w ℓ
  | [], _ => by funext k; simp [tselOfReads, TSel.pos, LiftedLetters.readsPosL]
  | a :: w, ℓ => by
      funext k
      cases k with
      | zero => simp [tselOfReads, TSel.pos, LiftedLetters.readsPosL]
      | succ k =>
          have ih := congrFun (pos_tselOfReads w ℓ.2.2) k
          simp only [TSel.pos, tselOfReads, List.getElem?_cons_succ] at ih ⊢
          rw [ih]
          rfl

/-- A consistent label of the pairing of a string is its label `1` at every node. -/
theorem eq_stringCapL_of_consistent (hA : TwistLaws R A act) : ∀ (ρ : H) (U : List (Fin n))
    (μ : Expr.Labels R.Perms readers (stringCap K U)),
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (stringCap K U) μ →
      μ = stringCapL K U
  | _, [], μ, h => h
  | ρ, a :: W, ⟨g, ⟨g1, μi, g2, μW, μi2⟩, μc⟩, h => by
      obtain ⟨⟨hi, ⟨hW, hi2, h2⟩, h1⟩, hc, h0⟩ := h
      have hi' : μi = 1 := hi
      have hi2' : μi2 = 1 := hi2
      have hW' := eq_stringCapL_of_consistent hA _ W μW hW
      have hc' : μc = capEL K a := by
        have key : ∀ {u v : List (Fin n)} (hu : S.input (K.cap a) = u) (hv : S.output (K.cap a) = v)
            (μ : Expr.Labels R.Perms readers (Expr.couponCast (K.cap a) hu hv)),
            R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
              (Expr.couponCast (K.cap a) hu hv) μ → μ = Expr.couponCastLabel (K.cap a) hu hv (1 : R.Perms) := by
          intro u v hu hv μ hc
          subst hu hv
          exact hc (K.cap_natural a ρ)
        exact key _ _ μc hc
      have hact := RecordDatum.act_one_right laws hA
      have e2 : g2 = 1 := by
        have h2' : g2 = Expr.top (stringCap K W) μW * act _ μi2 := h2
        rw [h2', hW', top_stringCapL, hi2', hact, one_mul]
      have e1 : g1 = 1 := by
        have h1' : g1 = μi * act _ g2 := h1
        rw [h1', hi', e2, hact, one_mul]
      have e0 : g = 1 := by
        have h0' : g = Expr.top (K.capE a) μc * act _ g1 := h0
        rw [h0', e1, hact, mul_one, hc']
        exact Expr.top_couponCastLabel _ _ _ _
      subst hi' hi2' hW' hc' e2 e1 e0
      rfl

end PairRead

/-- The transported readers at a lift, read in the typed coordinates, are the readers of the typed word. -/
theorem submatrix_selAtL_mul (w : List (Fin n)) (l : H) (P : ℕ → ℕ) {Z Z' : Type}
    (X : Matrix (R.Reg × WordIdx T.dim w) Z L.K) (e : Z' → Z) :
    (T.selAtL laws w l P * X).submatrix (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv w l)) e =
      R.selAt laws (T.word w l) P * X.submatrix (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv w l)) e := by
  rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv w l)) _]
  congr 1
  unfold LiftedLetters.selAtL
  rw [Matrix.submatrix_submatrix]
  convert Matrix.submatrix_id_id _ using 2 <;> funext x <;> rcases x with ⟨r, y⟩ <;>
    exact Prod.ext rfl (Equiv.symm_apply_apply _ y)

section PairValue

variable (K : LoopCaps R laws T S mat A) {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

set_option maxHeartbeats 1600000 in
/-- **The value of the pairing at a station, as it is expanded** (Lemma 14.52, in the proof of Lemma 14.36): at
consistent labels and the numbers `tw₁`, `tw₃` of the remaining front `L₀ R₀`, the value of the disc whose term is the
term `D'` of the paired disc followed by the readers of the paired part `Y Y^∨` and the pairing is `κ'` times the value
of the paired disc at the numbers `tw₁`, the numbers `twg` read by the readers, `tw₃`; `κ'` is the constant of Lemma
14.52. -/
theorem stationRow_pairRead (hcl : Rule3Clauses ML K hreaders act) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) (ρ : H) {p L₀ R₀ : List (Fin n)} (U : List (Fin n))
    (D' : Expr S p (L₀ ++ (bendWord K U ++ R₀)))
    (μ : Expr.Labels R.Perms readers (Expr.comp D' (pairReadE K L₀ R₀ U)))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp D' (pairReadE K L₀ R₀ U)) μ)
    (tw₁ tw₃ : TSel readers) (h₁ : TSel.letters tw₁ = L₀) (h₃ : TSel.letters tw₃ = R₀)
    (hl : ∀ a ∈ L₀ ++ (bendWord K U ++ R₀), ∀ l, M.isLine (T.lo l a)) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ (Expr.comp D' (pairReadE K L₀ R₀ U)) μ (tw₁ ++ tw₃)
        (by rw [tsel_letters_append, h₁, h₃]; rfl) c =
      capConst ML K hreaders (leftLift T.σ R₀ ρ) U
          (T.selWord readers hreaders (tselOfReads (bendWord K U) μ.2.2.2.2.2.1.2.1)
            (leftLift T.σ (bendWord K U) (leftLift T.σ R₀ ρ)))
          ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ R₀ ρ)) c).getD c) •
        stationRow ML T mat A readers hreaders ρ D' μ.2.1
          (tw₁ ++ (tselOfReads (bendWord K U) μ.2.2.2.2.2.1.2.1 ++ tw₃))
          (by rw [tsel_letters_append, tsel_letters_append, h₁, letters_tselOfReads, h₃]) c := by
  set twg := tselOfReads (bendWord K U) μ.2.2.2.2.2.1.2.1 with htwg
  have hg : TSel.letters twg = bendWord K U := letters_tselOfReads _ _
  have hall : TSel.letters (tw₁ ++ (twg ++ tw₃)) = L₀ ++ (bendWord K U ++ R₀) := by
    rw [tsel_letters_append, tsel_letters_append, h₁, hg, h₃]
  rw [← (hcl.2.2.1 ρ U D' μ.2.1 tw₁ twg tw₃ h₁ hg h₃ hl c).1]
  have hcR : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp D' (Expr.comp (readsOn _) (pairingE K L₀ R₀ U)))
      (pairingLabels K act ρ U D' μ.2.1 (tw₁ ++ (twg ++ tw₃)) hall) :=
    ⟨hc.1, ⟨lcn_readsL hA ρ _ _ _, lcn_pairingE K hA ρ L₀ R₀ U, rfl⟩, rfl⟩
  have hcomp : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ R₀ ρ)
      (Expr.comp (readsOn (bendWord K U)) (stringCap K U)) μ.2.2.2.2.2.1 := hc.2.1.2.1.1
  have hreads : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ R₀ ρ)
      (readsOn (S := S) (bendWord K U)) μ.2.2.2.2.2.1.2.1 := hcomp.1
  have hcap : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ R₀ ρ)
      (stringCap K U) μ.2.2.2.2.2.1.2.2 := hcomp.2.1
  have hcapL := eq_stringCapL_of_consistent K hA _ U _ hcap
  have htop' : Expr.top (Expr.comp (readsOn (S := S) (bendWord K U)) (stringCap K U)) μ.2.2.2.2.2.1 = 1 := by
    have h2 : μ.2.2.2.2.2.1.1 = Expr.top (stringCap K U) μ.2.2.2.2.2.1.2.2 *
        act _ (Expr.top (readsOn (S := S) (bendWord K U)) μ.2.2.2.2.2.1.2.1) := hcomp.2.2
    change μ.2.2.2.2.2.1.1 = 1
    rw [h2, top_readsOn_consistent hA _ _ _ hreads, RecordDatum.act_one_right laws hA, mul_one, hcapL,
      top_stringCapL]
  have hC : T.unitL laws mat A readers hreaders (leftLift T.σ R₀ ρ) (stringCap K U) (stringCapL K U) *
        T.selAtL laws (bendWord K U) (leftLift T.σ (bendWord K U ++ R₀) ρ)
          (fun k => TSel.pos (tw₁ ++ (twg ++ tw₃)) (k + L₀.length)) =
      T.unitL laws mat A readers hreaders (leftLift T.σ R₀ ρ)
        (Expr.comp (readsOn (bendWord K U)) (stringCap K U)) μ.2.2.2.2.2.1 := by
    rw [T.unitL_comp hA _ _ _ _ hcomp, T.unitL_readsOn readers hreaders hA hT _ _ _ hreads, hcapL,
      leftLift_append]
    congr 1
    refine selAtL_congr_pos (T := T) (laws := laws) _ _ fun k hk => ?_
    have hk' : k < twg.length := by
      have := congrArg List.length hg
      simp only [TSel.letters, List.length_map] at this
      omega
    have hl₁ : tw₁.length = L₀.length := by
      have := congrArg List.length h₁
      simpa [TSel.letters] using this
    rw [← pos_tselOfReads, ← htwg]
    simp only [TSel.pos]
    rw [List.getElem?_append_right (by omega), show k + L₀.length - tw₁.length = k by omega,
      List.getElem?_append_left hk']
  have key := sandwich_cap_mul_selAtL (hreaders := hreaders) hA hT ρ L₀ R₀ (stringCap K U)
    (Expr.comp (readsOn (bendWord K U)) (stringCap K U)) (pairingEL K L₀ R₀ U) μ.2.2 (lcn_pairingE K hA ρ L₀ R₀ U)
    hc.2.1 (top_stringCapL K U) htop' (wordPerm_bendWord K U) (TSel.pos (tw₁ ++ (twg ++ tw₃))) hC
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
  have hl₁ : tw₁.length = L₀.length := by
    have := congrArg List.length h₁
    simpa [TSel.letters] using this
  have hlg : twg.length = (bendWord K U).length := by
    have := congrArg List.length hg
    simpa [TSel.letters] using this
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

end PairValue

end SymPlGH.Paper.StepsDiscs
