module

public import SymPlGH.Paper.Section14DiscRule3
public import SymPlGH.Paper.Section14DiscRules
public import SymPlGH.Paper.Section14Rule3Lemma
public import SymPlGH.Paper.Section14PlusIdle
public import SymPlGH.Evaluation.Odd.Record.LiftedStripRead

/-!
# The disc of a bend as it is expanded (Lemma 14.52, in the proof of Lemma 14.36)

Written out, the cup of a string of letters is nested from the cups of its letters, the outer one first, each the
genuine cup of its letter followed by the identities of its two legs and by the readers of the two legs
(`plusCupE`, the read cup of a word of one letter), the inner string between the identities of the two legs of the outer
letter (`readCupChain`). The readers of the inner letters are carried out through the identities of the outer legs: at
consistent labels the value of the nested read cups is the transported readers of the whole bend word at the slots of
its readers, after the nested genuine cups (`unitL_readCupChain`). So its value at a station is that of the nested genuine
cups of Lemma 14.52 where the numbers of the front are the slots of its readers, and zero elsewhere
(`stationRow_readCupChain`).

* `plusCupE`, `readCupChain`: the read cup of a letter and the nested read cups of a string;
* `readCupChainPos`: the slots of the readers of the nested read cups, on the bend word;
* `unitL_readCupChain`: **the value of the nested read cups** is the readers at their slots after the nested genuine cups;
* `stationRow_readCupChain`: **the value of the disc of a bend at a station**, the value of Lemma 14.52 where the numbers of
  the front agree with the slots of the readers, zero where they do not.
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
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}

/-! ## The nested read cups -/

/-- The identities of the two legs of the cup of a letter, as the cup of a word of one letter writes them. -/
abbrev bendIdle (a : Fin n) : Expr S [K.dual a, a] [K.dual a, a] :=
  Expr.tensor (Expr.tensor (Expr.id [K.dual a]) (Expr.id [])) (Expr.id [a])

/-- **The read cup of a letter as it is expanded**: the genuine cup, the identities of its two legs, the readers of its
two legs. -/
abbrev plusCupE (a : Fin n) : Expr S [] [K.dual a, a] :=
  Expr.comp (Expr.comp (K.cupE a) (bendIdle K a)) (readsOn [K.dual a, a])

/-- **The nested read cups of a string**, the outer letter first, the inner string between the identities of the two
legs of the outer letter. -/
def readCupChain : (U : List (Fin n)) → Expr S [] (bendWord K U)
  | [] => Expr.id []
  | [a] => plusCupE K a
  | a :: b :: W => Expr.comp (plusCupE K a)
      (Expr.tensor (Expr.id [K.dual a]) (Expr.tensor (readCupChain (b :: W)) (Expr.id [a])))

/-- **The slots of the readers of the nested read cups** on the bend word: the outer letter at the two ends, the inner
string between them. -/
def readCupChainPos : (U : List (Fin n)) → Expr.Labels R.Perms readers (readCupChain K U) → ℕ → ℕ
  | [], _ => fun _ => 0
  | [a], μ => LiftedLetters.readsPosL readers [K.dual a, a] μ.2.2
  | a :: b :: W, μ => fun k =>
      if k = 0 then LiftedLetters.readsPosL readers [K.dual a, a] μ.2.1.2.2 0
      else if k ≤ (bendWord K (b :: W)).length then readCupChainPos (b :: W) μ.2.2.2.2.2.1 (k - 1)
      else LiftedLetters.readsPosL readers [K.dual a, a] μ.2.1.2.2 1

/-! ## Lists and lifts -/

theorem length_bendWord : ∀ U : List (Fin n), (bendWord K U).length = 2 * U.length
  | [] => rfl
  | _ :: W => by
      simp only [bendWord, List.length_cons, List.length_append, length_bendWord W, List.length_nil]
      omega

/-- The list at the root of a consistent layer of readers is `1`. -/
theorem top_readsOn_consistent (hA : TwistLaws R A act) : ∀ (ρ : H) (ls : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (readsOn (S := S) ls)),
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (readsOn ls) ℓ →
      Expr.top (readsOn (S := S) ls) ℓ = 1
  | _, [], _, h => h
  | ρ, a :: w, ℓ, h => by
      have h' : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
          (Expr.tensor (Expr.read (S := S) a) (readsOn w)) ℓ := h
      obtain ⟨h1, h2, h3⟩ := h'
      have h1' : ℓ.2.1.1 = 1 := h1
      change ℓ.1 = 1
      rw [h3, top_readsOn_consistent hA ρ w ℓ.2.2 h2, RecordDatum.act_one_right laws hA]
      change ℓ.2.1.1 * 1 = 1
      rw [h1', mul_one]

/-- A consistent label of the genuine cup of a letter is its label `1`. -/
theorem eq_cupEL_of_consistent (ρ : H) (a : Fin n) (μ : Expr.Labels R.Perms readers (K.cupE a))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (K.cupE a) μ) :
    μ = cupEL K a := by
  have key : ∀ {u v : List (Fin n)} (hu : S.input (K.cup a) = u) (hv : S.output (K.cup a) = v)
      (μ : Expr.Labels R.Perms readers (Expr.couponCast (K.cup a) hu hv)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.couponCast (K.cup a) hu hv) μ →
        μ = Expr.couponCastLabel (K.cup a) hu hv (1 : R.Perms) := by
    intro u v hu hv μ hc
    subst hu hv
    exact hc (K.cup_natural a ρ)
  exact key _ _ μ hc

/-- The list at the root of a consistent read cup of a letter is `1`. -/
theorem top_plusCupE (hA : TwistLaws R A act) (ρ : H) (a : Fin n) (μ : Expr.Labels R.Perms readers (plusCupE K a))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (plusCupE K a) μ) :
    Expr.top (plusCupE K a) μ = 1 := by
  obtain ⟨g, ⟨g', μc, gi, ⟨gi', i1, i2⟩, i3⟩, μr⟩ := μ
  obtain ⟨⟨hcup, ⟨⟨hi1, hi2, hi3⟩, hi4, hi5⟩, h2⟩, hr, h1⟩ := hc
  have hi1' : i1 = 1 := hi1
  have hi2' : i2 = 1 := hi2
  have hi4' : i3 = 1 := hi4
  have hi3' : gi' = i1 * act _ i2 := hi3
  have hi5' : gi = gi' * act _ i3 := hi5
  have h2' : g' = gi * act _ (Expr.top (K.cupE a) μc) := h2
  have h1' : g = Expr.top (readsOn (S := S) [K.dual a, a]) μr * act _ g' := h1
  have hcup' : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (K.cupE a) μc := hcup
  have hr' : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (readsOn [K.dual a, a]) μr := hr
  have hact := RecordDatum.act_one_right laws hA
  change g = 1
  rw [h1', top_readsOn_consistent hA ρ _ _ hr', one_mul, h2', eq_cupEL_of_consistent K ρ a _ hcup',
    show Expr.top (K.cupE a) (cupEL (readers := readers) K a) = 1 from Expr.top_couponCastLabel _ _ _ _, hact,
    mul_one, hi5', hi4', hact, mul_one, hi3', hi1', hi2', hact, mul_one, hact]

/-- The list at the root of consistent nested read cups is `1`. -/
theorem top_readCupChain (hA : TwistLaws R A act) : ∀ (ρ : H) (U : List (Fin n)) (μ : Expr.Labels R.Perms readers (readCupChain K U)),
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (readCupChain K U) μ →
      Expr.top (readCupChain K U) μ = 1
  | _, [], _, h => h
  | ρ, [a], μ, h => top_plusCupE K hA ρ a μ h
  | ρ, a :: b :: W, ⟨g, μP, g1, μid, g2, μch, μid2⟩, h => by
      obtain ⟨hP, ⟨hid, ⟨hch, hid2, ht2⟩, ht1⟩, ht⟩ := h
      have hid' : μid = 1 := hid
      have hid2' : μid2 = 1 := hid2
      have ht2' : g2 = Expr.top (readCupChain K (b :: W)) μch * act _ μid2 := ht2
      have ht1' : g1 = μid * act _ g2 := ht1
      have ht' : g = g1 * act _ (Expr.top (plusCupE K a) μP) := ht
      have hP' : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (plusCupE K a) μP := hP
      have hch' : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ [a] ρ)
        (readCupChain K (b :: W)) μch := hch
      have hact := RecordDatum.act_one_right laws hA
      change g = 1
      rw [ht', top_plusCupE K hA ρ a μP hP', hact, mul_one, ht1', hid', ht2', top_readCupChain hA _ (b :: W) μch hch',
        hid2', hact, mul_one, hact, mul_one]

/-! ## The value of the nested read cups -/

/-- Two matrices on a concatenation of three words agree when they agree on the nested relative tensor products. -/
theorem matrix_eq_of_relL₃ {Z : Type} (u v w : List (Fin n)) (l l' : H)
    (M M' : Matrix Z (R.Reg × WordIdx T.dim (u ++ (v ++ w))) L.K)
    (h : ∀ x y z, M *ᵥ T.relL laws u (v ++ w) l x (T.relL laws v w l' y z) =
      M' *ᵥ T.relL laws u (v ++ w) l x (T.relL laws v w l' y z)) : M = M' := by
  refine T.matrix_eq_of_relL laws l M M' fun p i j => ?_
  rw [T.unitVec_split laws v w l' j]
  exact h _ _ _

/-- **The value of the read cup of a letter**: the readers of its two legs at their slots after the genuine cup. -/
theorem unitL_plusCupE (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (a : Fin n)
    (μ : Expr.Labels R.Perms readers (plusCupE K a))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (plusCupE K a) μ) :
    T.unitL laws mat A readers hreaders ρ (plusCupE K a) μ =
      T.selAtL laws [K.dual a, a] (leftLift T.σ [K.dual a, a] ρ)
          (LiftedLetters.readsPosL readers [K.dual a, a] μ.2.2) *
        T.unitL laws mat A readers hreaders ρ (K.cupE a) (cupEL K a) := by
  have hred : IdleReduction (bendIdle K a) (Expr.id ([K.dual a] ++ [] ++ [a])) μ.2.1.2.2 1 :=
    .join (.join .wire .wire) .wire
  have hi := (T.idleReduction_sound laws (hreaders := hreaders) hA hT hred ρ hc.1.2.1)
  have hi1 : T.unitL laws mat A readers hreaders ρ (bendIdle K a) μ.2.1.2.2 = 1 := by
    rw [hi.2.2]
    exact T.unitL_id hA ρ _ 1 rfl
  rw [T.unitL_comp hA ρ _ _ μ hc, T.unitL_comp hA ρ _ _ μ.2.1 hc.1,
    T.unitL_readsOn readers hreaders hA hT ρ _ μ.2.2 hc.2.1, hi1, Matrix.one_mul,
    eq_cupEL_of_consistent K ρ a _ hc.1.1]

/-- The value of the cup of a string of one letter is the genuine cup of the letter. -/
theorem unitL_stringCup_single (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (a : Fin n) :
    T.unitL laws mat A readers hreaders ρ (stringCup K [a]) (stringCupL K [a]) =
      T.unitL laws mat A readers hreaders ρ (K.cupE a) (cupEL K a) := by
  have hc := lcn_stringCup (readers := readers) K hA [a] ρ
  have hred : IdleReduction (Expr.tensor (Expr.id (S := S) [K.dual a]) (Expr.tensor (stringCup K []) (Expr.id [a])))
      (Expr.id ([K.dual a] ++ ([] ++ [a]))) (stringCupL (readers := readers) K [a]).2.2 1 :=
    .join .wire (.join .wire .wire)
  have hi := (T.idleReduction_sound laws (hreaders := hreaders) hA hT hred ρ hc.2.1)
  erw [T.unitL_comp hA ρ (K.cupE a) _ _ hc, hi.2.2,
    T.unitL_id (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ
      ([K.dual a] ++ ([] ++ [a])) 1 hi.1, Matrix.one_mul]
  rfl

/-- The lifts at the two legs of the bend of a letter around a bend word. -/
theorem leftLift_bend_cons (a : Fin n) (W : List (Fin n)) (ρ : H) :
    leftLift T.σ (bendWord K (a :: W)) ρ = leftLift T.σ [K.dual a, a] ρ := by
  simp only [leftLift, bendWord, wordPerm_cons, wordPerm_append, wordPerm_bendWord, wordPerm_nil, one_mul, mul_one]

/-- The transported readers of a word depend on the positions at its letters only. -/
theorem selAtL_congr_pos (u : List (Fin n)) (l : H) {p q : ℕ → ℕ} (h : ∀ k < u.length, p k = q k) :
    T.selAtL laws u l p = T.selAtL laws u l q := by
  unfold LiftedLetters.selAtL
  rw [selAt_congr_agree (laws := laws) _ (fun k hk => h k (by rwa [T.length_word] at hk))]

omit K in
include laws in
/-- The stored list of a node with the list `1` at its root and no twist is the identity. -/
theorem storedList_one_one (hA : TwistLaws R A act) : storedList R A 1 1 = 1 := by
  rw [storedList, laws.slotAction_one, hA.one, Matrix.mul_one]

/-- **The readers of the outer letter pass the nested cups of the inner string** (Lemma 13.19 at the lifts): the
identities of the outer legs around a map without a port, after the readers of the outer legs, are the readers of the
outer legs of the whole word after the identities around the map. -/
theorem sandwich_mul_selAtL (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (a : Fin n)
    {e : List (Fin n)} (X Y : Expr S [] e)
    (ℓX : Expr.Labels R.Perms readers (Expr.tensor (Expr.id (S := S) [K.dual a]) (Expr.tensor X (Expr.id [a]))))
    (ℓY : Expr.Labels R.Perms readers (Expr.tensor (Expr.id (S := S) [K.dual a]) (Expr.tensor Y (Expr.id [a]))))
    (hcX : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id [K.dual a]) (Expr.tensor X (Expr.id [a]))) ℓX)
    (hcY : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id [K.dual a]) (Expr.tensor Y (Expr.id [a]))) ℓY)
    (htX : Expr.top X ℓX.2.2.2.1 = 1) (htY : Expr.top Y ℓY.2.2.2.1 = 1) (he : wordPerm T.σ e = 1)
    (q : ℕ → ℕ) (p P : ℕ → ℕ)
    (hX : T.unitL laws mat A readers hreaders (leftLift T.σ [a] ρ) X ℓX.2.2.2.1 =
      T.selAtL laws e (leftLift T.σ e (leftLift T.σ [a] ρ)) q *
        T.unitL laws mat A readers hreaders (leftLift T.σ [a] ρ) Y ℓY.2.2.2.1)
    (hP0 : P 0 = p 0) (hPm : ∀ k < e.length, P (k + 1) = q k) (hPe : P (e.length + 1) = p 1) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id [K.dual a]) (Expr.tensor X (Expr.id [a]))) ℓX *
        T.selAtL laws ([K.dual a] ++ ([] ++ [a])) (leftLift T.σ ([K.dual a] ++ ([] ++ [a])) ρ) p =
      T.selAtL laws ([K.dual a] ++ (e ++ [a])) (leftLift T.σ ([K.dual a] ++ (e ++ [a])) ρ) P *
        T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id [K.dual a]) (Expr.tensor Y (Expr.id [a]))) ℓY := by
  have htw : nodeTwist T.σ [] e (leftLift T.σ [a] ρ) = 1 := by
    simp only [nodeTwist, leftLift, he, wordPerm_nil, inv_one, one_mul, inv_mul_cancel]
  have hsX : storedList R A (Expr.top X ℓX.2.2.2.1) (nodeTwist T.σ [] e (leftLift T.σ [a] ρ)) = 1 := by
    rw [htX, htw, storedList_one_one (laws := laws) hA]
  have hsY : storedList R A (Expr.top Y ℓY.2.2.2.1) (nodeTwist T.σ [] e (leftLift T.σ [a] ρ)) = 1 := by
    rw [htY, htw, storedList_one_one (laws := laws) hA]
  have hl₂ : leftLift T.σ ([] ++ [a]) ρ = wordPerm T.σ [K.dual a] * leftLift T.σ ([K.dual a] ++ ([] ++ [a])) ρ :=
    (wordPerm_mul_leftLift_append T.σ [K.dual a] ([] ++ [a]) ρ).symm
  have hl₃ : leftLift T.σ [a] ρ = wordPerm T.σ [] * leftLift T.σ ([] ++ [a]) ρ := by
    rw [wordPerm_nil, one_mul]; rfl
  have hl₂' : leftLift T.σ (e ++ [a]) ρ = wordPerm T.σ [K.dual a] * leftLift T.σ ([K.dual a] ++ (e ++ [a])) ρ :=
    (wordPerm_mul_leftLift_append T.σ [K.dual a] (e ++ [a]) ρ).symm
  have hl₃' : leftLift T.σ [a] ρ = wordPerm T.σ e * leftLift T.σ (e ++ [a]) ρ :=
    (wordPerm_mul_leftLift_append T.σ e [a] ρ).symm
  have hl₁ : leftLift T.σ ([K.dual a] ++ ([] ++ [a])) ρ = leftLift T.σ ([K.dual a] ++ (e ++ [a])) ρ := by
    simp only [leftLift, wordPerm_append, he, wordPerm_nil, mul_one]
  have hle : leftLift T.σ e (leftLift T.σ [a] ρ) = leftLift T.σ (e ++ [a]) ρ := (leftLift_append T.σ e [a] ρ).symm
  refine matrix_eq_of_relL₃ (T := T) (laws := laws) [K.dual a] [] [a] (leftLift T.σ ([K.dual a] ++ ([] ++ [a])) ρ)
    (leftLift T.σ ([] ++ [a]) ρ) _ _ fun x y z => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    T.selAtL_relL₃ laws [K.dual a] [] [a] _ _ _ hl₂ hl₃ p x y z, T.selAtL_nil, Matrix.one_mulVec,
    T.unitL_sandwich_relL laws hA hT ρ [K.dual a] [a] X ℓX hcX, hsX, Matrix.one_kronecker_one, Matrix.one_mulVec, hX,
    ← Matrix.mulVec_mulVec, T.unitL_sandwich_relL laws hA hT ρ [K.dual a] [a] Y ℓY hcY, hsY, Matrix.one_kronecker_one,
    Matrix.one_mulVec, T.selAtL_relL₃ laws [K.dual a] e [a] _ _ _ hl₂' hl₃' P, hl₁, hle]
  congr 2
  · exact selAtL_congr_pos (T := T) (laws := laws) [K.dual a] _ fun k hk => by
      have : k = 0 := by simpa using hk
      subst this; exact hP0.symm
  · exact congrArg (· *ᵥ _) (selAtL_congr_pos (T := T) (laws := laws) e _ fun k hk => by simpa using (hPm k hk).symm)
  · exact congrArg (· *ᵥ z) (selAtL_congr_pos (T := T) (laws := laws) [a] _ fun k hk => by
      have : k = 0 := by simpa using hk
      subst this; simpa [add_comm] using hPe.symm)

set_option maxHeartbeats 1600000 in
/-- **The value of the nested read cups** (Lemma 14.52, in the proof of Lemma 14.36): at consistent labels, the nested
read cups of a string are the transported readers of its bend word at the slots of their readers, after the nested
genuine cups of Lemma 14.52. -/
theorem unitL_readCupChain (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) :
    ∀ (ρ : H) (U : List (Fin n)) (μ : Expr.Labels R.Perms readers (readCupChain K U)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (readCupChain K U) μ →
      T.unitL laws mat A readers hreaders ρ (readCupChain K U) μ =
        T.selAtL laws (bendWord K U) (leftLift T.σ (bendWord K U) ρ) (readCupChainPos K U μ) *
          T.unitL laws mat A readers hreaders ρ (stringCup K U) (stringCupL K U)
  | ρ, [], μ, hc => by
      change T.unitL laws mat A readers hreaders ρ (Expr.id []) μ =
        T.selAtL laws [] (leftLift T.σ [] ρ) _ * T.unitL laws mat A readers hreaders ρ (Expr.id []) (1 : R.Perms)
      rw [T.unitL_id hA ρ [] μ hc, T.selAtL_nil, T.unitL_id hA ρ [] 1 (lcn_stringCup (readers := readers) K hA [] ρ),
        Matrix.one_mul]
  | ρ, [a], μ, hc => by
      rw [unitL_stringCup_single K hA hT ρ a]
      exact unitL_plusCupE K hA hT ρ a μ hc
  | ρ, a :: b :: W, μ, hc => by
      have hcS := lcn_stringCup (readers := readers) K hA (a :: b :: W) ρ
      have hch : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ [a] ρ)
          (readCupChain K (b :: W)) μ.2.2.2.2.2.1 := hc.2.1.2.1.1
      have IH := unitL_readCupChain hA hT (leftLift T.σ [a] ρ) (b :: W) μ.2.2.2.2.2.1 hch
      have hP0 : readCupChainPos K (a :: b :: W) μ 0 = LiftedLetters.readsPosL readers [K.dual a, a] μ.2.1.2.2 0 := by
        simp only [readCupChainPos, ↓reduceIte]
      have hPm : ∀ k < (bendWord K (b :: W)).length,
          readCupChainPos K (a :: b :: W) μ (k + 1) = readCupChainPos K (b :: W) μ.2.2.2.2.2.1 k := by
        intro k hk
        simp only [readCupChainPos, Nat.add_one_ne_zero, ↓reduceIte, Nat.succ_le_of_lt hk, Nat.add_sub_cancel]
      have hPe : readCupChainPos K (a :: b :: W) μ ((bendWord K (b :: W)).length + 1) =
          LiftedLetters.readsPosL readers [K.dual a, a] μ.2.1.2.2 1 := by
        simp only [readCupChainPos, Nat.add_one_ne_zero, ↓reduceIte, Nat.not_succ_le_self]
      have key := sandwich_mul_selAtL K hA hT ρ a (readCupChain K (b :: W)) (stringCup K (b :: W)) μ.2.2
        (stringCupL (readers := readers) K (a :: b :: W)).2.2 hc.2.1 hcS.2.1
        (top_readCupChain K hA _ (b :: W) _ hch) (top_stringCupL K (b :: W)) (wordPerm_bendWord K (b :: W))
        (readCupChainPos K (b :: W) μ.2.2.2.2.2.1) (LiftedLetters.readsPosL readers [K.dual a, a] μ.2.1.2.2)
        (readCupChainPos K (a :: b :: W) μ) IH hP0 hPm hPe
      have e1 := T.unitL_comp (hreaders := hreaders) hA ρ (plusCupE K a)
        (Expr.tensor (Expr.id [K.dual a]) (Expr.tensor (readCupChain K (b :: W)) (Expr.id [a]))) μ hc
      have e2 := T.unitL_comp (hreaders := hreaders) hA ρ (K.cupE a)
        (Expr.tensor (Expr.id [K.dual a]) (Expr.tensor (stringCup K (b :: W)) (Expr.id [a])))
        (stringCupL (readers := readers) K (a :: b :: W)) hcS
      refine e1.trans ?_
      rw [show T.unitL laws mat A readers hreaders ρ (stringCup K (a :: b :: W)) (stringCupL K (a :: b :: W)) = _
        from e2, unitL_plusCupE K hA hT ρ a μ.2.1 hc.1, ← Matrix.mul_assoc]
      have key' := congrArg (fun Mx => Mx * (show Matrix (R.Reg × WordIdx T.dim ([K.dual a] ++ ([] ++ [a])))
        (R.Reg × WordIdx T.dim []) L.K from T.unitL laws mat A readers hreaders ρ (K.cupE a) (cupEL K a))) key
      exact key'.trans (Matrix.mul_assoc _ _ _)

/-! ## The value at a station -/

section Station

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

open Classical in
/-- **The probe row of a map after readers** at an output selected word: that of the map where the positions of the
readers agree with those of the selected word, zero where they do not. -/
theorem mrow_selAt_mul {u v : List (Fin R.letters)} (p : ℕ → ℕ)
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (sv : SelWord R)
    (ev : sv.letters = v) (c : Fin M.blocks) :
    ML.mrow (R.selAt laws v p * V) sv ev c = if R.Agree v (R.posOf sv) p then ML.mrow V sv ev c else 0 := by
  have hm := R.selAt_mul laws v (R.posOf sv) p
  split_ifs with h
  · refine ML.mrow_absorb _ _ sv ev (fun y => ?_) c
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hm]
    simp only [h, ↓reduceIte, Matrix.mulVec_mulVec]
  · rw [ML.mrow_absorb (R.selAt laws v p * V) 0 sv ev (fun y => by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hm]
      simp only [h, ↓reduceIte, Matrix.zero_mul, Matrix.zero_mulVec, Matrix.mulVec_zero]) c]
    exact mrow_zero (ML := ML) sv ev c

open Classical in
/-- **The value of the disc of a bend at a station, as it is expanded** (Lemma 14.52, in the proof of Lemma 14.36): at
consistent labels, the value of the nested read cups of a string at the numbers `tw` of its front is the value of the
nested genuine cups of Lemma 14.52 there where the numbers of the front agree with the slots of the readers, and zero
where they do not. -/
theorem stationRow_readCupChain (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (U : List (Fin n))
    (μ : Expr.Labels R.Perms readers (readCupChain K U))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (readCupChain K U) μ)
    (tw : TSel readers) (hw : tw.letters = bendWord K U) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ (readCupChain K U) μ tw hw c =
      if R.Agree (T.word (bendWord K U) (leftLift T.σ (bendWord K U) ρ)) tw.pos (readCupChainPos K U μ) then
        stationRow ML T mat A readers hreaders ρ (stringCup K U) (stringCupL K U) tw hw c
      else 0 := by
  unfold stationRow
  rw [T.typedVal_one hA, T.typedVal_one hA, unitL_readCupChain K hA hT ρ U μ hc]
  have e : (T.selAtL laws (bendWord K U) (leftLift T.σ (bendWord K U) ρ) (readCupChainPos K U μ) *
        T.unitL laws mat A readers hreaders ρ (stringCup K U) (stringCupL K U)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv (bendWord K U) (leftLift T.σ (bendWord K U) ρ)))
        (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv [] (leftLift T.σ [] ρ * 1))) =
      R.selAt laws (T.word (bendWord K U) (leftLift T.σ (bendWord K U) ρ)) (readCupChainPos K U μ) *
        (T.unitL laws mat A readers hreaders ρ (stringCup K U) (stringCupL K U)).submatrix
          (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv (bendWord K U) (leftLift T.σ (bendWord K U) ρ)))
          (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv [] (leftLift T.σ [] ρ * 1))) := by
    rw [← Matrix.submatrix_mul_equiv _ _ _
      (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv (bendWord K U) (leftLift T.σ (bendWord K U) ρ))) _]
    congr 1
    unfold LiftedLetters.selAtL
    rw [Matrix.submatrix_submatrix]
    convert Matrix.submatrix_id_id _ using 2 <;> funext x <;> rcases x with ⟨r, y⟩ <;>
      exact Prod.ext rfl (Equiv.symm_apply_apply _ y)
  rw [e, mrow_selAt_mul ML, T.posOf_selWord readers hreaders]

/-- **The unit row of the empty port at a station is not zero.** -/
theorem mrow_one_nil_ne_zero (c : Fin M.blocks) :
    ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K) [] rfl c ≠ 0 := by
  intro h
  have h1 := mrow_one_self ML ([] : SelWord R) rfl c c rfl ⟨0, hsize c⟩ ⟨0, hsize c⟩
  rw [h] at h1
  exact one_ne_zero h1.symm

open Classical in
/-- **Rule 3 at the disc of a bend as it is expanded** (Lemma 14.52, in the proof of Lemma 14.36): at consistent labels
and the numbers `tw` of its front, a string of line letters, the value of the nested read cups at every station is
`κ` times the unit row of the empty port, `κ` the constant of Lemma 14.52 where the numbers agree with the slots of the
readers and zero where they do not. -/
theorem stationRow_readCupChain_rule3 (hcl : Rule3Clauses ML K hreaders act) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) (ρ : H) (U : List (Fin n)) (μ : Expr.Labels R.Perms readers (readCupChain K U))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (readCupChain K U) μ)
    (tw : TSel readers) (hw : tw.letters = bendWord K U) (hl : ∀ a ∈ bendWord K U, ∀ l, M.isLine (T.lo l a))
    (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ (readCupChain K U) μ tw hw c =
      (if R.Agree (T.word (bendWord K U) (leftLift T.σ (bendWord K U) ρ)) tw.pos (readCupChainPos K U μ) then
          cupConst ML K hreaders ρ U (T.selWord readers hreaders tw (leftLift T.σ (bendWord K U) ρ)) c else 0) •
        ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim (T.word [] (leftLift T.σ [] ρ)))
          (R.Reg × WordIdx R.letterDim (T.word [] (leftLift T.σ [] ρ))) L.K) [] rfl c := by
  rw [stationRow_readCupChain K ML hA hT ρ U μ hc tw hw c]
  split_ifs
  · exact (hcl.2.1 ρ U tw hw hl c).1
  · rw [zero_smul]

open Classical in
/-- **The set identity of Rule 3 at the disc of a bend** (Lemma 14.52, in the proof of Lemma 14.36): the value of the
nested read cups at a station does not vanish exactly where the numbers of the front agree with the slots of the
readers and `κ ≠ 0`; where the two legs of every letter carry the same number, `κ ≠ 0`. -/
theorem stationRow_readCupChain_ne_zero_iff (hcl : Rule3Clauses ML K hreaders act) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) (ρ : H) (U : List (Fin n)) (μ : Expr.Labels R.Perms readers (readCupChain K U))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (readCupChain K U) μ)
    (tw : TSel readers) (hw : tw.letters = bendWord K U) (hl : ∀ a ∈ bendWord K U, ∀ l, M.isLine (T.lo l a))
    (c : Fin M.blocks) :
    (stationRow ML T mat A readers hreaders ρ (readCupChain K U) μ tw hw c ≠ 0 ↔
      R.Agree (T.word (bendWord K U) (leftLift T.σ (bendWord K U) ρ)) tw.pos (readCupChainPos K U μ) ∧
        cupConst ML K hreaders ρ U (T.selWord readers hreaders tw (leftLift T.σ (bendWord K U) ρ)) c ≠ 0) ∧
    (LegsAgree K ρ U (T.selWord readers hreaders tw (leftLift T.σ (bendWord K U) ρ)) c →
      cupConst ML K hreaders ρ U (T.selWord readers hreaders tw (leftLift T.σ (bendWord K U) ρ)) c ≠ 0) := by
  refine ⟨?_, (hcl.2.1 ρ U tw hw hl c).2.2.2⟩
  rw [stationRow_readCupChain_rule3 K ML hcl hA hT ρ U μ hc tw hw hl c, smul_ne_zero_iff]
  have h1 := mrow_one_nil_ne_zero ML c
  split_ifs with h
  · exact ⟨fun hh => ⟨h, hh.1⟩, fun hh => ⟨hh.2, h1⟩⟩
  · exact ⟨fun hh => absurd rfl hh.1, fun hh => absurd hh.1 h⟩

end Station

end SymPlGH.Paper.StepsDiscs
