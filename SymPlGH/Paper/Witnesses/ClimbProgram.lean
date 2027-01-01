module

public import SymPlGH.Paper.Witnesses.DescendProgram
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.FramedListCons

/-!
# Ascending in polynomial time

The ascent of the prefix lemma (Section 48) from a leaf `p` and a rank
`r`, as a structured program. One level is processed per step, from the
deepest: the interval rule at the node applied to the current rank, and at the
first cancellation the descent in the other child. The state keeps the
reversed node, one marker per processed level and the current result.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

/-- One level of the ascent: the result at the node `u`, from the result at its
child on side `b`, whose subtree has depth `m`. -/
def climbStep (f : List Bool → ℤ) (u : List Bool) (b : Bool) (m : ℕ) : ClimbResult → ClimbResult
  | .root k =>
      match step (f (u ++ [false])) (f (u ++ [true])) b k with
      | .up k' => .root k'
      | .pair j => .partner (descend f (u ++ [!b]) m j).1 (descend f (u ++ [!b]) m j).2
  | .partner p r => .partner p r

theorem climb_cons (f : List Bool → ℤ) (u : List Bool) (b : Bool) (s : List Bool) (r : ℕ) :
    climb f u (b :: s) r = climbStep f u b s.length (climb f (u ++ [b]) s r) := by
  simp only [climb]
  cases climb f (u ++ [b]) s r <;> rfl

/-- The tagged form of a result: `true` with the partner, or `false` with the
rank. -/
def climbCode : ClimbResult → Bool × (List Bool × ℕ)
  | .root k => (false, ([], k))
  | .partner p r => (true, (p, r))

/-- Encoding of tagged results. -/
abbrev resultBits : BitEncoding (Bool × (List Bool × ℕ)) :=
  prodBitEncoding boolBitEncoding (prodBitEncoding pathBits natBitEncoding)

variable {X : Type} {eX : BitEncoding X} [Inhabited X]
  (Fp : Program (X × List Bool) ℤ (prodBitEncoding eX pathBits) intBitEncoding)

/-- The states of the ascent. -/
abbrev climbStateBits (eX : BitEncoding X) : BitEncoding
    (X × (List Bool × (List Unit × (Bool × (List Bool × ℕ))))) :=
  prodBitEncoding eX (prodBitEncoding pathBits (prodBitEncoding levelBits resultBits))

/-- One level of the ascent. -/
noncomputable def climbClient :
    Program ((X × (List Bool × (List Unit × (Bool × (List Bool × ℕ))))) × Unit)
      (X × (List Bool × (List Unit × (Bool × (List Bool × ℕ)))))
      (prodBitEncoding (climbStateBits eX) unitBitEncoding) (climbStateBits eX) := by
  let I := prodBitEncoding (climbStateBits eX) unitBitEncoding
  let st := projectFirst (climbStateBits eX) unitBitEncoding
  let x := (projectFirst eX _).comp st
  let r2 := (projectSecond eX _).comp st
  let rev := (projectFirst pathBits _).comp r2
  let r3 := (projectSecond pathBits _).comp r2
  let done := (projectFirst levelBits resultBits).comp r3
  let code := (projectSecond levelBits resultBits).comp r3
  let tag := (projectFirst boolBitEncoding _).comp code
  let k := (projectSecond pathBits natBitEncoding).comp
      ((projectSecond boolBitEncoding _).comp code)
  let b := (selectFramedListGetD boolBitEncoding false).comp
      ((constant I natBitEncoding 0).fanout rev)
  let rev' := (dropFirstFramedList boolBitEncoding).comp rev
  let u' := (reverseFramedList boolBitEncoding).comp rev'
  let sc := stepProgram.comp ((childValues Fp x u').fanout (b.fanout k))
  let nb := (ofFiniteDomain boolBitEncoding boolBitEncoding not).comp b
  let desc := (descendProgram Fp).comp (x.fanout ((snocProgram u' nb).fanout
    (done.fanout ((projectSecond boolBitEncoding natBitEncoding).comp sc))))
  let partnerCode := (constant I boolBitEncoding true).fanout desc
  let upCode := (constant I boolBitEncoding false).fanout
    ((constant I pathBits []).fanout ((projectSecond boolBitEncoding natBitEncoding).comp sc))
  let fresh := (selectByBool resultBits).comp
    (((projectFirst boolBitEncoding natBitEncoding).comp sc).fanout (partnerCode.fanout upCode))
  let newCode := (selectByBool resultBits).comp (tag.fanout (code.fanout fresh))
  let done' := (consFramedList unitBitEncoding).comp ((constant I unitBitEncoding ()).fanout done)
  exact x.fanout (rev'.fanout (done'.fanout newCode))

theorem climbClient_run (x : X) (b : Bool) (rv : List Bool) (done : List Unit) (res : ClimbResult) :
    (climbClient Fp).run ((x, (b :: rv, (done, climbCode res))), ()) =
      (x, (rv, (() :: done, climbCode (climbStep
          (readAt Fp x) rv.reverse b done.length res)))) := by
  simp +zetaDelta only [climbClient, Program.fanout_run, Program.comp_run, projectFirst_run,
    projectSecond_run, constant_run, selectFramedListGetD_run, dropFirstFramedList_run,
    reverseFramedList_run, childValues_run, stepProgram_run, ofFiniteDomain_run, snocProgram_run,
    descendProgram_run, selectByBool_run, consFramedList_run]
  cases res with
  | partner p r => simp [climbCode, climbStep]
  | root k =>
      simp only [climbCode, climbStep, readAt]
      cases hs : step (Fp.run (x, rv.reverse ++ [false])) (Fp.run (x, rv.reverse ++ [true])) b k <;>
        simp [hs, stepCode]

/-- The state after the levels below depth `i` are processed. -/
def climbState (Fp : Program (X × List Bool) ℤ (prodBitEncoding eX pathBits) intBitEncoding)
    (x : X) (p : List Bool) (r : ℕ) (i : ℕ) :
    X × (List Bool × (List Unit × (Bool × (List Bool × ℕ)))) :=
  (x, ((p.take i).reverse, (List.replicate (p.length - i) (),
    climbCode (climb (readAt Fp x) (p.take i) (p.drop i) r))))

theorem climbClient_climbState (x : X) (p : List Bool) (r : ℕ) (i : ℕ) (hi : i < p.length) :
    (climbClient Fp).run (climbState Fp x p r (i + 1), ()) = climbState Fp x p r i := by
  have ht : p.take (i + 1) = p.take i ++ [p[i]] := List.take_succ_eq_append_getElem hi
  have hd : p.drop i = p[i] :: p.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hrep : List.replicate (p.length - i) () = () :: List.replicate (p.length - (i + 1)) () := by
    rw [← List.replicate_succ]; congr 1; omega
  unfold climbState
  rw [ht, List.reverse_append]
  simp only [List.reverse_singleton, List.singleton_append]
  rw [climbClient_run, List.reverse_reverse, hd, climb_cons, hrep, ← ht]
  simp

theorem stateAfter_climbClient (x : X) (p : List Bool) (r : ℕ) :
    ∀ t, t ≤ p.length →
      stateAfter (climbClient Fp).run (climbState Fp x p r p.length) (List.replicate t ()) =
        climbState Fp x p r (p.length - t) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
      intro ht
      have e : stateAfter (climbClient Fp).run (climbState Fp x p r p.length)
          (List.replicate (t + 1) ()) =
          (climbClient Fp).run
            (stateAfter (climbClient Fp).run (climbState Fp x p r p.length) (List.replicate t ()),
                ()) := by
        rw [List.replicate_succ']
        simp only [stateAfter, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [e, ih (by omega)]
      have e2 : p.length - t = (p.length - (t + 1)) + 1 := by omega
      rw [e2, climbClient_climbState Fp x p r _ (by omega)]

theorem step_up_le {a b : ℤ} {s : Bool} {r r' : ℕ} (h : step a b s r = .up r') : r' ≤
    r + a.natAbs := by
  unfold step at h
  split_ifs at h <;> cases h <;> cases s <;> (try simp) <;> omega

theorem step_pair_eq {a b : ℤ} {s : Bool} {r j : ℕ} (h : step a b s r = .pair j) : j = r := by
  unfold step at h
  split_ifs at h; simp_all

/-- Size bounds on a result: a rank below `B₁`, or a partner leaf at depth
`L` with a rank below `B₂`. -/
def ResultFits (L B₁ B₂ : ℕ) : ClimbResult → Prop
  | .root k => natBitEncoding.size k ≤ B₁
  | .partner p r => p.length = L ∧ natBitEncoding.size r ≤ B₂

/-- The ranks of the ascent grow by at most one child imbalance per level, and
twice that after a descent. -/
theorem climb_fits (f : List Bool → ℤ) (K : ℕ) :
    ∀ (s u : List Bool) (r : ℕ),
      (∀ w : List Bool, w.length ≤ u.length + s.length + 1 → natBitEncoding.size (f w).natAbs ≤ K) →
      ResultFits (u.length + s.length) (max (natBitEncoding.size r) K + s.length)
        (max (natBitEncoding.size r) K + 2 * s.length) (climb f u s r) := by
  intro s
  induction s with
  | nil => intro u r _; simp [climb, ResultFits]
  | cons b s ih =>
      intro u r hK
      have ih' := ih (u ++ [b]) r (fun w hw => hK w (by simp at hw ⊢; omega))
      rw [climb_cons]
      cases hc : climb f (u ++ [b]) s r with
      | partner p r' =>
          rw [hc] at ih'
          obtain ⟨h1, h2⟩ := ih'
          refine ⟨by rw [h1]; simp; omega, by simp only [List.length_cons]; omega⟩
      | root k1 =>
          rw [hc] at ih'
          change natBitEncoding.size k1 ≤ _ at ih'
          simp only [climbStep]
          cases hs : step (f (u ++ [false])) (f (u ++ [true])) b k1 with
          | up k' =>
              have hle := step_up_le hs
              have hKa : natBitEncoding.size (f (u ++ [false])).natAbs ≤ K := hK _ (by simp)
              change natBitEncoding.size k' ≤ _
              simp only [natBitEncoding_size_eq_natSize] at hKa ih' ⊢
              have := Nat.size_le_size hle
              have := natSize_add_le_max k1 (f (u ++ [false])).natAbs
              simp only [List.length_cons]
              omega
          | pair j =>
              have hj := step_pair_eq hs
              subst hj
              obtain ⟨h1, h2⟩ := descend_size f K s.length (u ++ [!b]) j
                (fun w hw => hK w (by simp at hw ⊢; omega))
              refine ⟨by rw [h1]; simp; omega, ?_⟩
              simp only [List.length_cons]
              omega

omit [Inhabited X] in
theorem climb_state_size (x : X) (p : List Bool) (r : ℕ) (i : ℕ) (hi : i ≤ p.length) :
    (climbStateBits eX).size (climbState Fp x p r i) ≤
      (22 + fpConst Fp * 2 ^ fpExp Fp) *
        ((prodBitEncoding eX (prodBitEncoding pathBits natBitEncoding)).size (x, (p, r)) + 1) ^
            (fpExp Fp + 1) := by
  set T := (prodBitEncoding eX (prodBitEncoding pathBits natBitEncoding)).size (x, (p, r)) with hT
  have eT : T = 2 * eX.size x + 1 + (2 * (4 * p.length + 2) + 1 + natBitEncoding.size r) := by
    rw [hT]; simp only [prodBitEncoding_size, pathBits_size]
  set K := fpConst Fp * (2 * (T + 1)) ^ fpExp Fp with hK
  have hKw : ∀ w : List Bool, w.length ≤ (p.take i).length + (p.drop i).length + 1 →
      natBitEncoding.size (readAt Fp x w).natAbs ≤ K := by
    intro w hw
    simp only [List.length_take, List.length_drop] at hw
    refine (natSize_natAbs_le _).trans ((fp_size Fp (x, w)).trans ?_)
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    rw [prodBitEncoding_size, pathBits_size]
    simp only
    omega
  have hfit := climb_fits (readAt Fp x) K (p.drop i) (p.take i) r hKw
  have hL : (p.take i).length + (p.drop i).length = p.length := by simp; omega
  rw [hL] at hfit
  have hdl : (p.drop i).length ≤ p.length := by simp
  set M := max (natBitEncoding.size r) K
  have hR : resultBits.size (climbCode (climb (readAt Fp x) (p.take i) (p.drop i) r)) ≤
      8 + 8 * p.length + M + 2 * p.length := by
    revert hfit
    cases climb (readAt Fp x) (p.take i) (p.drop i) r with
    | root k =>
        intro hk
        change natBitEncoding.size k ≤ _ at hk
        simp only [climbCode, resultBits, prodBitEncoding_size, pathBits_size, List.length_nil]
        have : boolBitEncoding.size false = 1 := boolBitEncoding_size _
        omega
    | partner q r' =>
        rintro ⟨h1, h2⟩
        simp only [climbCode, resultBits, prodBitEncoding_size, pathBits_size, h1]
        have : boolBitEncoding.size true = 1 := boolBitEncoding_size _
        omega
  have e1 : (climbStateBits eX).size (climbState Fp x p r i) =
      2 * eX.size x + 1 + (2 * (4 * (p.take i).length + 2) + 1 +
          (2 * (2 * ((p.length - i) + 1)) + 1 +
        resultBits.size (climbCode (climb (readAt Fp x) (p.take i) (p.drop i) r)))) := by
    simp only [climbState, climbStateBits, prodBitEncoding_size, pathBits_size, levelBits_size,
      List.length_replicate, List.length_reverse]
  rw [e1]
  have htk : (p.take i).length ≤ p.length := by simp
  have hpow : (T + 1) ^ fpExp Fp ≤ (T + 1) ^ (fpExp Fp + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hone : T + 1 ≤ (T + 1) ^ (fpExp Fp + 1) := by
    calc T + 1 = (T + 1) ^ 1 := (pow_one _).symm
      _ ≤ (T + 1) ^ (fpExp Fp + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hKle : K ≤ fpConst Fp * 2 ^ fpExp Fp * (T + 1) ^ (fpExp Fp + 1) := by
    rw [hK, mul_pow, ← mul_assoc]
    exact Nat.mul_le_mul_left _ hpow
  have hM : M ≤ T + K := by omega
  refine le_trans (b := 22 * (T + 1) + K) ?_ ?_
  · omega
  · rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left 22 hone) hKle

/-- The inputs of the ascent: the input, the leaf and the rank. -/
abbrev climbInputBits (eX : BitEncoding X) : BitEncoding (X × (List Bool × ℕ)) :=
  prodBitEncoding eX (prodBitEncoding pathBits natBitEncoding)

/-- **The ascent in polynomial time**: from the input `x`, the leaf `p` and the
rank `r`, the tagged result of the ascent from `p` to the root. -/
noncomputable def climbProgram :
    Program (X × (List Bool × ℕ)) (Bool × (List Bool × ℕ)) (climbInputBits eX) resultBits := by
  let I := climbInputBits eX
  let x := projectFirst eX (prodBitEncoding pathBits natBitEncoding)
  let p := (projectFirst pathBits natBitEncoding).comp
      (projectSecond eX (prodBitEncoding pathBits natBitEncoding))
  let r := (projectSecond pathBits natBitEncoding).comp
      (projectSecond eX (prodBitEncoding pathBits natBitEncoding))
  let init := x.fanout (((reverseFramedList boolBitEncoding).comp p).fanout
      ((constant I levelBits []).fanout
    ((constant I boolBitEncoding false).fanout ((constant I pathBits []).fanout r))))
  let entries := (mapFramedList (constant boolBitEncoding unitBitEncoding ())).comp p
  let cap := physicalMonomialBudget I (22 + fpConst Fp * 2 ^ fpExp Fp) (fpExp Fp + 1)
  let folded := (cappedThreadFold (climbStateBits eX) unitBitEncoding (climbClient Fp)
    (default, ([], ([], (false, ([], 0)))))).comp ((cap.fanout init).fanout entries)
  exact (projectSecond levelBits resultBits).comp ((projectSecond pathBits _).comp
    ((projectSecond eX _).comp ((projectSecond unaryNatBitEncoding (climbStateBits eX)).comp
        folded)))

set_option backward.isDefEq.respectTransparency false in
theorem climbProgram_run (x : X) (p : List Bool) (r : ℕ) :
    (climbProgram Fp).run (x, (p, r)) = climbCode (climb (readAt Fp x) [] p r) := by
  have h0 : climbState Fp x p r p.length = (x, (p.reverse, ([], (false, ([], r))))) := by
    simp [climbState, climb, climbCode]
  have fit (consumed remaining : List Unit) (hs : p.map (fun _ => ()) = consumed ++ remaining) :
      (climbStateBits eX).size (stateAfter (climbClient Fp).run
          (climbState Fp x p r p.length) consumed) ≤
        (22 + fpConst Fp * 2 ^ fpExp Fp) *
          ((climbInputBits eX).size (x, (p, r)) + 1) ^ (fpExp Fp + 1) := by
    have hlen : consumed.length ≤ p.length := by
      have := congrArg List.length hs; simp at this; omega
    rw [list_unit_eq_replicate consumed, stateAfter_climbClient Fp x p r _ hlen]
    exact climb_state_size Fp x p r _ (by omega)
  rw [h0] at fit
  simp only [climbProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run,
    physicalMonomialBudget_run, constant_run, reverseFramedList_run, mapFramedList_run]
  refine (congrArg (fun q => q.2.2.2.2)
    (cappedThreadFold_run_of_prefixBound (climbStateBits eX) unitBitEncoding
        (climbClient Fp) _ _ _ _
      fit)).trans ?_
  change (foldWords (climbClient Fp).run ((x, (p.reverse, ([], (false, ([], r))))),
    p.map (fun _ => ()))).2.2.2 = _
  rw [foldWords_eq_stateAfter, list_unit_eq_replicate (p.map _), ← h0,
    stateAfter_climbClient Fp x p r _ (by simp)]
  simp [climbState]

end SymPlGH.Paper.Witnesses
