module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC3Close

/-!
# The pairing of a rotation as it is expanded (Lemma 14.52, in the proof of Lemma 14.36)

The pairing of a rotation caps the two parts `Y^∨ Y` of the front letter by letter, the first letter of `Y` innermost:
the readers of the two legs of a letter followed by its genuine cap, between the identities of the legs of the outer
letters (`PlusCatalogue.capPorts` of the leaf ports). The readers of the outer letters act after the caps of the inner
ones; they pass these caps (`sandwich_cap_mul_selAtL`), so at consistent labels the value of the pairing is the value of
the identity pairing of the coordinates after the transported readers of the whole word at the numbers the readers
read (`capChain_step`), the mirrored form of `unitL_readCupChain`.

* `capRep_mul_idCapId`: **the identity pairing of the outer letters after the cap of a letter between identities** is the
  identity pairing of the whole word;
* `CapChainVal`: a map into the empty word with the top label `1` and the value of the identity pairing after the
  transported readers at the numbers given by its labels;
* `capChain_base`, `capChain_castSource`, `capChain_step`: **the value of the pairing of a rotation**, letter by letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum LiftedLetters
open SymPlGH.Record.Direct (readsOn MapRep mapRep_comp mapRep_tensor mapRep_id capRep capRep_succ castSource
  ForcedBy lsum lsum_delta idxList idxList_append length_idxList)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}

/-! ## The identity pairing, one letter more -/

/-- **The identity pairing of the outer letters after the cap of a letter between identities** is the identity pairing
of the whole word. -/
theorem capRep_mul_idCapId {p p' : Fin n} (k : ℕ) (l r : List (Fin n)) (hl : l.length = k) (hr : r.length = k)
    (V' : Matrix (WordIdx T.dim []) (WordIdx T.dim (l ++ ([] ++ r))) L.K)
    (hV : ∀ y m, V' y m = capRep k [] (idxList T.dim _ m)) (C : Expr S [p, p'] [])
    (hC : MapRep T.dim mat C (capRep 1)) (y : WordIdx T.dim []) (x : WordIdx T.dim (l ++ ([p, p'] ++ r))) :
    (V' * Expr.value T.dim mat (Expr.tensor (Expr.id l) (Expr.tensor C (Expr.id r)))) y x =
      capRep (k + 1) [] (idxList T.dim _ x) := by
  have rep := mapRep_tensor (mapRep_id (S := S) (dim := T.dim) (mat := mat) l) (mapRep_tensor hC (mapRep_id r))
  rw [Matrix.mul_apply]
  simp_rw [hV, rep _ x]
  set x1 := (appendEquiv T.dim l ([p, p'] ++ r) x).1 with hx1
  set xt := (appendEquiv T.dim l ([p, p'] ++ r) x).2 with hxt
  set x2 := (appendEquiv T.dim [p, p'] r xt).1 with hx2
  set x3 := (appendEquiv T.dim [p, p'] r xt).2 with hx3
  have hx : idxList T.dim (l ++ ([p, p'] ++ r)) x =
      idxList T.dim l x1 ++ (idxList T.dim [p, p'] x2 ++ idxList T.dim r x3) := by
    rw [idxList_append, idxList_append]
  have hc2 : idxList T.dim [p, p'] x2 = [x2.1.val, x2.2.1.val] := rfl
  have hD : (idxList T.dim l x1).length = l.length := length_idxList _ _ _
  have hW : (idxList T.dim r x3).length = r.length := length_idxList _ _ _
  let y0 : WordIdx T.dim (l ++ ([] ++ r)) := (appendEquiv T.dim l ([] ++ r)).invFun (x1, x3)
  have hy0 : idxList T.dim (l ++ ([] ++ r)) y0 = idxList T.dim l x1 ++ idxList T.dim r x3 := by
    rw [idxList_append]
    have e := (appendEquiv T.dim l ([] ++ r)).right_inv (x1, x3)
    simp only [y0]
    exact congrArg (fun z : WordIdx T.dim l × WordIdx T.dim ([] ++ r) =>
      idxList T.dim l z.1 ++ idxList T.dim ([] ++ r) z.2) e
  rw [hx, hc2]
  rw [Finset.sum_eq_single y0]
  · rw [hy0]
    simp only [List.length_cons, List.length_nil, List.take_left' hD, List.drop_left' hD, List.take_zero,
      List.drop_zero, List.take_left' (show [x2.1.val, x2.2.1.val].length = 2 from rfl),
      List.drop_left' (show [x2.1.val, x2.2.1.val].length = 2 from rfl), ite_true, one_mul, mul_one]
    rw [show idxList T.dim l x1 ++ ([x2.1.val, x2.2.1.val] ++ idxList T.dim r x3) =
        idxList T.dim l x1 ++ [x2.1.val, x2.2.1.val] ++ idxList T.dim r x3 by rw [List.append_assoc],
      capRep_succ k _ _ _ _ (hD.trans hl) (hW.trans hr)]
    simp only [capRep, List.drop, List.take, List.reverse_cons, List.reverse_nil, List.nil_append, true_and,
      List.cons.injEq, and_true]
    split_ifs <;> simp
  · intro m _ hm
    have hne : idxList T.dim _ m ≠ idxList T.dim l x1 ++ idxList T.dim r x3 := by
      rw [← hy0]
      exact fun h => hm (SymPlGH.Record.Direct.idxList_injective T.dim _ h)
    have hml : (idxList T.dim (l ++ ([] ++ r)) m).length = l.length + r.length := by
      rw [length_idxList]; simp
    simp only [List.length_cons, List.length_nil, List.take_left' hD, List.drop_left' hD, List.take_zero,
      List.drop_zero, List.take_left' (show [x2.1.val, x2.2.1.val].length = 2 from rfl),
      List.drop_left' (show [x2.1.val, x2.2.1.val].length = 2 from rfl)]
    split_ifs with h1 h2
    · exact absurd (by rw [← h1, ← h2, List.take_append_drop]) hne
    all_goals simp
  · simp

/-! ## Maps with the value of the identity pairing after readers -/

variable (T laws mat A act readers hreaders) in
/-- **A map into the empty word with the value of the identity pairing after readers**: at consistent labels `ν` at
every right lift, the numbers `f ν` are a selection of its word, its top label is `1`, and its value is `1 ⊗ V` after the
transported readers of its word at the numbers `f ν`, where `V` is the identity pairing of the coordinates of the two
halves of its word (`capRep k`). -/
def CapChainVal (k : ℕ) {u : List (Fin n)} (e : Expr S u []) (f : Expr.Labels R.Perms readers e → TSel readers) :
    Prop :=
  ∀ (ρ : H) (ν : Expr.Labels R.Perms readers e),
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ν →
      TSel.letters (f ν) = u ∧ Expr.top e ν = 1 ∧
        ∃ V : Matrix (WordIdx T.dim []) (WordIdx T.dim u) L.K, (∀ y x, V y x = capRep k [] (idxList T.dim u x)) ∧
          T.unitL laws mat A readers hreaders ρ e ν =
            ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ V) * T.selAtL laws u (leftLift T.σ u ρ) (TSel.pos (f ν))

/-- The labels of an expression with a cast source are the labels of the expression. -/
def labelsOfCastSource {G : Type} {r : Fin n → ℕ} {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (ν : Expr.Labels G r (castSource h e)) : Expr.Labels G r e := by
  subst h
  exact ν

/-- **The value of the identity pairing after readers survives a cast of the source.** -/
theorem capChain_castSource (k : ℕ) {u u' : List (Fin n)} (h : u = u') (e : Expr S u [])
    (f : Expr.Labels R.Perms readers e → TSel readers)
    (hE : CapChainVal laws T mat A readers hreaders act k e f) :
    CapChainVal laws T mat A readers hreaders act k (castSource h e) (fun ν => f (labelsOfCastSource h e ν)) := by
  subst h
  exact hE

/-- **The read cap of a letter**: readers, then a tree of natural coupons with the value of the identity pairing. -/
theorem capChain_base (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (k : ℕ) {c : List (Fin n)}
    (Rd : Expr S c c) (g : Expr.Labels R.Perms readers Rd → TSel readers)
    (hRd : ∀ (ρ : H) (ν : Expr.Labels R.Perms readers Rd),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ Rd ν →
        TSel.letters (g ν) = c ∧ Expr.top Rd ν = 1 ∧
          T.unitL laws mat A readers hreaders ρ Rd ν = T.selAtL laws c (leftLift T.σ c ρ) (TSel.pos (g ν)))
    (C : Expr S c []) (hF : ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) C)
    (hU : Expr.Untwisted T.σ C) (hrep : MapRep T.dim mat C (capRep k)) :
    CapChainVal laws T mat A readers hreaders act k (Expr.comp Rd C) (fun ν => g ν.2.1) := by
  intro ρ ν hc
  obtain ⟨hl, ht, hv⟩ := hRd ρ ν.2.1 hc.1
  have hones := T.isOnes_of_forcedBy readers hA ρ C hF ν.2.2 hc.2.1
  refine ⟨hl, ?_, Expr.value T.dim mat C, fun y x => hrep y x, ?_⟩
  · have h2 : ν.1 = Expr.top C ν.2.2 * act _ (Expr.top Rd ν.2.1) := hc.2.2
    change ν.1 = 1
    rw [h2, ht, RecordDatum.act_one_right laws hA, mul_one, Expr.top_of_isOnes C ν.2.2 hones]
  · rw [T.unitL_comp hA _ _ _ _ hc, hv, T.unitL_natural hA hT C hF hU ρ ν.2.2, ite_eq_left hones]

/-- The numbers of a selection with a middle part inserted: the first `m` numbers, the middle, the rest. -/
def tselInsert (m : ℕ) (tw g : TSel readers) : TSel readers := tw.take m ++ (g ++ tw.drop m)

theorem letters_tselInsert (m : ℕ) (tw g : TSel readers) :
    TSel.letters (tselInsert m tw g) = (TSel.letters tw).take m ++ (TSel.letters g ++ (TSel.letters tw).drop m) := by
  simp [tselInsert, TSel.letters, List.map_take, List.map_drop]

set_option maxHeartbeats 1600000 in
/-- **The pairing of a rotation, one letter more** (Lemma 14.52, in the proof of Lemma 14.36): the idle wires `I`, `J`
of the outer letters around the read cap of a letter (readers `Rd` of its two legs, then a tree `C` of natural coupons
with the value of the cap), followed by a map `E'` with the value of the identity pairing after readers, has the value of
the identity pairing after readers, one letter more: the readers of the outer letters pass the cap of the letter. -/
theorem capChain_step (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (k : ℕ) {p p' : Fin n}
    (l r : List (Fin n)) (hl : l.length = k) (hr : r.length = k) (I : Expr S l l) (J : Expr S r r)
    (hI : ∀ ν : Expr.Labels R.Perms readers I, IdleReduction I (Expr.id l) ν 1)
    (hJ : ∀ ν : Expr.Labels R.Perms readers J, IdleReduction J (Expr.id r) ν 1)
    (Rd : Expr S [p, p'] [p, p']) (g : Expr.Labels R.Perms readers Rd → TSel readers)
    (hRd : ∀ (ρ : H) (ν : Expr.Labels R.Perms readers Rd),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ Rd ν →
        TSel.letters (g ν) = [p, p'] ∧ Expr.top Rd ν = 1 ∧
          T.unitL laws mat A readers hreaders ρ Rd ν =
            T.selAtL laws [p, p'] (leftLift T.σ [p, p'] ρ) (TSel.pos (g ν)))
    (C : Expr S [p, p'] []) (hF : ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) C)
    (hU : Expr.Untwisted T.σ C) (hrep : MapRep T.dim mat C (capRep 1)) (hperm : wordPerm T.σ [p, p'] = 1)
    (E' : Expr S (l ++ ([] ++ r)) []) (fE : Expr.Labels R.Perms readers E' → TSel readers)
    (hE : CapChainVal laws T mat A readers hreaders act k E' fE) :
    CapChainVal laws T mat A readers hreaders act (k + 1)
      (Expr.comp (Expr.tensor I (Expr.tensor (Expr.comp Rd C) J)) E')
      (fun ν => tselInsert l.length (fE ν.2.2) (g ν.2.1.2.2.2.1.2.1)) := by
  intro ρ ν hc
  obtain ⟨hlE, htE, V', hV', hvE⟩ := hE ρ ν.2.2 hc.2.1
  have hred : IdleReduction (Expr.tensor I (Expr.tensor (Expr.comp Rd C) J))
      (Expr.tensor (Expr.id l) (Expr.tensor (Expr.comp Rd C) (Expr.id r))) ν.2.1
      ((ν.2.1.1, (1 : R.Perms), (ν.2.1.2.2.1, ν.2.1.2.2.2.1, (1 : R.Perms))) :
        Expr.Labels R.Perms readers (Expr.tensor (Expr.id l) (Expr.tensor (Expr.comp Rd C) (Expr.id r)))) :=
    .tensor (hI _) (.tensor .keep (hJ _))
  obtain ⟨hcT', htT, hvT⟩ := T.idleReduction_sound laws hA hT hred ρ hc.1
  have hcRC : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ r ρ)
      (Expr.comp Rd C) ν.2.1.2.2.2.1 := hcT'.2.1.1
  obtain ⟨hlg, htR, hvR⟩ := hRd _ _ hcRC.1
  have hones := T.isOnes_of_forcedBy readers hA _ C hF _ hcRC.2.1
  have htC : Expr.top C ν.2.1.2.2.2.1.2.2 = 1 := Expr.top_of_isOnes C _ hones
  have hact := RecordDatum.act_one_right laws hA
  have htRC : Expr.top (Expr.comp Rd C) ν.2.1.2.2.2.1 = 1 := by
    have h2 : ν.2.1.2.2.2.1.1 = Expr.top C ν.2.1.2.2.2.1.2.2 * act _ (Expr.top Rd ν.2.1.2.2.2.1.2.1) := hcRC.2.2
    change ν.2.1.2.2.2.1.1 = 1
    rw [h2, htR, hact, mul_one, htC]
  have hfl : (fE ν.2.2).length = l.length + r.length := by
    have := congrArg List.length hlE
    simpa [TSel.letters] using this
  have hgl : (g ν.2.1.2.2.2.1.2.1).length = 2 := by
    have := congrArg List.length hlg
    simpa [TSel.letters] using this
  refine ⟨?_, ?_, ?_⟩
  · rw [letters_tselInsert, hlE, hlg, List.take_left' rfl, List.drop_left' rfl]
    rfl
  · have htT' : Expr.top (Expr.tensor I (Expr.tensor (Expr.comp Rd C) J)) ν.2.1 = 1 := by
      rw [htT]
      have h1 : ν.2.1.2.2.1 = Expr.top (Expr.comp Rd C) ν.2.1.2.2.2.1 * act _ (1 : R.Perms) := hcT'.2.1.2.2
      have h0 : ν.2.1.1 = (1 : R.Perms) * act _ ν.2.1.2.2.1 := hcT'.2.2
      change ν.2.1.1 = 1
      rw [h0, h1, htRC, hact, mul_one, hact, mul_one]
    have h2 : ν.1 = Expr.top E' ν.2.2 * act _ (Expr.top _ ν.2.1) := hc.2.2
    change ν.1 = 1
    rw [h2, htT', hact, mul_one, htE]
  · set P := TSel.pos (tselInsert l.length (fE ν.2.2) (g ν.2.1.2.2.2.1.2.1)) with hP
    let ℓC : Expr.Labels R.Perms readers (Expr.tensor (Expr.id (S := S) l) (Expr.tensor C (Expr.id r))) :=
      ((1 : R.Perms), (1 : R.Perms), ((1 : R.Perms), ν.2.1.2.2.2.1.2.2, (1 : R.Perms)))
    have hcC : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
        (Expr.tensor (Expr.id (S := S) l) (Expr.tensor C (Expr.id r))) ℓC :=
      ⟨rfl, ⟨hcRC.2.1, rfl, by change (1 : R.Perms) = Expr.top C ν.2.1.2.2.2.1.2.2 * act _ 1; rw [htC, hact, mul_one]⟩,
        by change (1 : R.Perms) = 1 * act _ 1; rw [hact, mul_one]⟩
    have hC : T.unitL laws mat A readers hreaders (leftLift T.σ r ρ) C ν.2.1.2.2.2.1.2.2 *
        T.selAtL laws [p, p'] (leftLift T.σ ([p, p'] ++ r) ρ) (fun k => P (k + l.length)) =
        T.unitL laws mat A readers hreaders (leftLift T.σ r ρ) (Expr.comp Rd C) ν.2.1.2.2.2.1 := by
      rw [T.unitL_comp hA _ _ _ _ hcRC, hvR, leftLift_append]
      congr 1
      refine selAtL_congr_pos (T := T) (laws := laws) _ _ fun j hj => ?_
      have hj' : j < 2 := by simpa using hj
      simp only [hP, tselInsert, TSel.pos]
      have htl : (List.take l.length (fE ν.2.2)).length = l.length := by
        rw [List.length_take]; omega
      rw [List.getElem?_append_right (by omega), show j + l.length - (List.take l.length (fE ν.2.2)).length = j by
        omega, List.getElem?_append_left (by omega)]
    have key := sandwich_cap_mul_selAtL (hreaders := hreaders) hA hT ρ l r C (Expr.comp Rd C) ℓC
      ((ν.2.1.1, (1 : R.Perms), (ν.2.1.2.2.1, ν.2.1.2.2.2.1, (1 : R.Perms))) :
        Expr.Labels R.Perms readers (Expr.tensor (Expr.id l) (Expr.tensor (Expr.comp Rd C) (Expr.id r))))
      hcC hcT' htC htRC hperm P hC
    have hsel : T.selAtL laws (l ++ ([] ++ r)) (leftLift T.σ (l ++ ([] ++ r)) ρ) (TSel.pos (fE ν.2.2)) =
        T.selAtL laws (l ++ ([] ++ r)) (leftLift T.σ (l ++ ([] ++ r)) ρ) (outerPos l [p, p'] P) := by
      refine selAtL_congr_pos (T := T) (laws := laws) _ _ fun j hj => ?_
      have hj' : j < l.length + r.length := by simpa using hj
      have htl : (List.take l.length (fE ν.2.2)).length = l.length := by
        rw [List.length_take]; omega
      simp only [outerPos, hP, tselInsert, TSel.pos]
      split_ifs with h
      · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt h]
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by simp; omega),
          List.getElem?_drop]
        congr 2
        simp only [List.length_cons, List.length_nil, htl, hgl]
        congr 1
        omega
    have hnat : T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id (S := S) l) (Expr.tensor C (Expr.id r))) ℓC =
        (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value T.dim mat (Expr.tensor (Expr.id (S := S) l) (Expr.tensor C (Expr.id r))) := by
      have hF' : ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k)
          (Expr.tensor (Expr.id (S := S) l) (Expr.tensor C (Expr.id r))) := ⟨trivial, hF, trivial⟩
      have hU' : Expr.Untwisted T.σ (Expr.tensor (Expr.id (S := S) l) (Expr.tensor C (Expr.id r))) := ⟨trivial, hU, trivial⟩
      rw [T.unitL_natural hA hT _ hF' hU' ρ ℓC, ite_eq_left (T.isOnes_of_forcedBy readers hA ρ _ hF' ℓC hcC)]
    refine ⟨V' * Expr.value T.dim mat (Expr.tensor (Expr.id (S := S) l) (Expr.tensor C (Expr.id r))),
      fun y x => capRep_mul_idCapId k l r hl hr V' hV' C hrep y x, ?_⟩
    rw [T.unitL_comp hA _ _ _ _ hc, hvE, hvT, hsel, Matrix.mul_assoc, ← key, ← Matrix.mul_assoc, hnat,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-! ## Rule 3 at a pairing with the value of the identity pairing after readers -/

section ChainExp

variable (K : LoopCaps R laws T S mat A) {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

set_option maxHeartbeats 1600000 in
/-- **Rule 3 at a pairing with the value of the identity pairing after readers** (Lemma 14.52, in the proof of Lemma
14.36): let the term of a disc be `D'` followed by the idle wires `EL`, `ER` of the rest of the front around a map `C'` on
the paired part `Y Y^∨`, the bend word of the string `U`, whose value at consistent labels `ν` is the identity pairing
after the transported readers at the numbers `f ν`. At consistent labels and the numbers `tw₁`, `tw₃` of the remaining
front, the value of the disc at every station is `κ'` times the value of the paired disc at the numbers `tw₁`, `f ν`,
`tw₃`; `κ'` is the constant of Lemma 14.52. -/
theorem stationRow_chainExp (hcl : Rule3Clauses ML K hreaders act) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) (ρ : H) {p L₀ R₀ bw : List (Fin n)} (U : List (Fin n)) (hbw : bw = bendWord K U)
    (D' : Expr S p (L₀ ++ (bw ++ R₀))) (EL : Expr S L₀ L₀) (C' : Expr S bw []) (ER : Expr S R₀ R₀)
    (f : Expr.Labels R.Perms readers C' → TSel readers)
    (hC' : CapChainVal laws T mat A readers hreaders act U.length C' f)
    (μ : Expr.Labels R.Perms readers (Expr.comp D' (Expr.tensor EL (Expr.tensor C' ER))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.comp D' (Expr.tensor EL (Expr.tensor C' ER))) μ)
    (hEL : IdleReduction EL (Expr.id L₀) μ.2.2.2.1 1) (hER : IdleReduction ER (Expr.id R₀) μ.2.2.2.2.2.2 1)
    (tw₁ tw₃ : TSel readers) (h₁ : TSel.letters tw₁ = L₀) (h₃ : TSel.letters tw₃ = R₀)
    (hl : ∀ a ∈ L₀ ++ (bw ++ R₀), ∀ l, M.isLine (T.lo l a)) (c : Fin M.blocks) :
    ∃ hg : TSel.letters (f μ.2.2.2.2.2.1) = bw,
    stationRow ML T mat A readers hreaders ρ (Expr.comp D' (Expr.tensor EL (Expr.tensor C' ER))) μ (tw₁ ++ tw₃)
        (by rw [tsel_letters_append, h₁, h₃]; rfl) c =
      capConst ML K hreaders (leftLift T.σ R₀ ρ) U
          (T.selWord readers hreaders (f μ.2.2.2.2.2.1) (leftLift T.σ bw (leftLift T.σ R₀ ρ)))
          ((M.leftOf (T.selWord readers hreaders tw₃ (leftLift T.σ R₀ ρ)) c).getD c) •
        stationRow ML T mat A readers hreaders ρ D' μ.2.1 (tw₁ ++ (f μ.2.2.2.2.2.1 ++ tw₃))
          (by rw [tsel_letters_append, tsel_letters_append, h₁, hg, h₃]) c := by
  subst hbw
  have hred : IdleReduction (Expr.comp D' (Expr.tensor EL (Expr.tensor C' ER))) (Expr.comp D' (pairGenE K L₀ R₀ U C'))
      μ ((μ.1, μ.2.1, (μ.2.2.1, (1 : R.Perms), (μ.2.2.2.2.1, μ.2.2.2.2.2.1, (1 : R.Perms)))) :
        Expr.Labels R.Perms readers (Expr.comp D' (pairGenE K L₀ R₀ U C'))) :=
    .comp .keep (.tensor hEL (.tensor .keep hER))
  obtain ⟨hc', -, hv⟩ := T.idleReduction_sound laws hA hT hred ρ hc
  have hcC : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ R₀ ρ) C'
      μ.2.2.2.2.2.1 := hc'.2.1.2.1.1
  obtain ⟨hg, htop, V, hV, hval⟩ := hC' _ _ hcC
  refine ⟨hg, ?_⟩
  rw [stationRow_congr_unitL ML hA ρ _ _ μ _ hv]
  have hVv : V = Expr.value T.dim mat (stringCap K U) := by
    ext y x
    rw [hV y x, mapRep_stringCap K U y x]
    rfl
  have hC : T.unitL laws mat A readers hreaders (leftLift T.σ R₀ ρ) C' μ.2.2.2.2.2.1 =
      T.unitL laws mat A readers hreaders (leftLift T.σ R₀ ρ) (stringCap K U) (stringCapL K U) *
        T.selAtL laws (bendWord K U) (leftLift T.σ (bendWord K U ++ R₀) ρ) (TSel.pos (f μ.2.2.2.2.2.1)) := by
    rw [hval, unitL_stringCap_natural K (hreaders := hreaders) hA hT, hVv, leftLift_append]
  exact stationRow_pairGen K ML hcl hA hT ρ U C' D' _ hc' _ hg htop hC tw₁ tw₃ h₁ h₃ hl c

end ChainExp

end SymPlGH.Paper.StepsDiscs
