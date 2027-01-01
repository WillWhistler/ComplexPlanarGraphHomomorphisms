module

public import SymPlGH.Paper.Witnesses.Prefix
public import SymPlGH.Paper.Witnesses.IntervalProgram
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Encoding.NaturalSizeSum

/-!
# Descending in polynomial time

The descent of the prefix lemma (Section 48) from a node `u` and a rank
`j` through `m` levels, as a structured program, for a prefix imbalance given by
a polynomial-time program `Fp` on an input `x` and a node. Each level asks for
the two child imbalances and applies `down`. The ranks grow by at most one
child imbalance per level, so every state has polynomial size and a capped fold
computes the descent exactly.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

/-- Nodes of the choice tree as framed bit lists. -/
abbrev pathBits : BitEncoding (List Bool) := listBitEncoding boolBitEncoding

theorem pathBits_size (l : List Bool) : pathBits.size l = 4 * l.length + 2 := by
  rw [listBitEncoding_size]
  induction l with
  | nil => rfl
  | cons b l ih =>
      simp only [listEncodingTokenCount, List.length_cons] at ih ⊢
      have : boolBitEncoding.size b = 1 := boolBitEncoding_size b
      omega

/-- Numbers of levels as lists of markers. -/
abbrev levelBits : BitEncoding (List Unit) := listBitEncoding unitBitEncoding

theorem levelBits_size (l : List Unit) : levelBits.size l = 2 * (l.length + 1) := by
  rw [listBitEncoding_size]
  induction l with
  | nil => rfl
  | cons b l ih =>
      simp only [listEncodingTokenCount, List.length_cons, unitBitEncoding_size] at ih ⊢
      omega

/-- Append one computed bit to a computed node. -/
noncomputable def snocProgram {Input : Type} {I : BitEncoding Input}
    (u : Program Input (List Bool) I pathBits) (b : Program Input Bool I boolBitEncoding) :
    Program Input (List Bool) I pathBits :=
  (appendFramedList boolBitEncoding).comp (u.fanout ((singletonFramedList boolBitEncoding).comp b))

@[simp] theorem snocProgram_run {Input : Type} {I : BitEncoding Input}
    (u : Program Input (List Bool) I pathBits) (b : Program Input Bool I boolBitEncoding)
        (x : Input) :
    (snocProgram u b).run x = u.run x ++ [b.run x] := rfl

variable {X : Type} {eX : BitEncoding X}
  (Fp : Program (X × List Bool) ℤ (prodBitEncoding eX pathBits) intBitEncoding)

/-- The two child imbalances of a computed node. -/
noncomputable def childValues {Input : Type} {I : BitEncoding Input}
    (x : Program Input X I eX) (u : Program Input (List Bool) I pathBits) :
    Program Input (ℤ × ℤ) I (prodBitEncoding intBitEncoding intBitEncoding) :=
  (Fp.comp (x.fanout (snocProgram u (constant I boolBitEncoding false)))).fanout
    (Fp.comp (x.fanout (snocProgram u (constant I boolBitEncoding true))))

@[simp] theorem childValues_run {Input : Type} {I : BitEncoding Input}
    (x : Program Input X I eX) (u : Program Input (List Bool) I pathBits) (y : Input) :
    (childValues Fp x u).run y =
      (Fp.run (x.run y, u.run y ++ [false]), Fp.run (x.run y, u.run y ++ [true])) := rfl

/-- The states of the descent: the input, the node and the rank. -/
abbrev descendStateBits (eX : BitEncoding X) : BitEncoding (X × (List Bool × ℕ)) :=
  prodBitEncoding eX (prodBitEncoding pathBits natBitEncoding)

/-- One level of the descent. -/
noncomputable def descendClient :
    Program ((X × (List Bool × ℕ)) × Unit) (X × (List Bool × ℕ))
      (prodBitEncoding (descendStateBits eX) unitBitEncoding) (descendStateBits eX) := by
  let st := projectFirst (descendStateBits eX) unitBitEncoding
  let x := (projectFirst eX _).comp st
  let ur := (projectSecond eX _).comp st
  let u := (projectFirst pathBits natBitEncoding).comp ur
  let r := (projectSecond pathBits natBitEncoding).comp ur
  let d := downProgram.comp ((childValues Fp x u).fanout r)
  exact x.fanout ((snocProgram u ((projectFirst boolBitEncoding natBitEncoding).comp d)).fanout
    ((projectSecond boolBitEncoding natBitEncoding).comp d))

/-- The imbalance read through the program at the input `x`. -/
def readAt (x : X) : List Bool → ℤ := fun v => Fp.run (x, v)

theorem descendClient_run (x : X) (u : List Bool) (r : ℕ) :
    (descendClient Fp).run ((x, (u, r)), ()) =
      (x, (u ++ [(down (readAt Fp x (u ++ [false])) (readAt Fp x (u ++ [true])) r).1],
        (down (readAt Fp x (u ++ [false])) (readAt Fp x (u ++ [true])) r).2)) := rfl

theorem stateAfter_descendClient (x : X) :
    ∀ (n : ℕ) (u : List Bool) (r : ℕ),
      stateAfter (descendClient Fp).run (x, (u, r)) (List.replicate n ()) =
        (x, descend (readAt Fp x) u n r) := by
  intro n
  induction n with
  | zero => intro u r; rfl
  | succ n ih =>
      intro u r
      change stateAfter (descendClient Fp).run ((descendClient Fp).run ((x, (u, r)), ()))
        (List.replicate n ()) = _
      rw [descendClient_run, ih]
      rfl

/-- The ranks of the descent grow by at most one child imbalance per level. -/
theorem descend_size (f : List Bool → ℤ) (K : ℕ) :
    ∀ (t : ℕ) (u : List Bool) (j : ℕ),
      (∀ w : List Bool, w.length ≤ u.length + t → natBitEncoding.size (f w).natAbs ≤ K) →
      (descend f u t j).1.length = u.length + t ∧
        natBitEncoding.size (descend f u t j).2 ≤ max (natBitEncoding.size j) K + t := by
  intro t
  induction t with
  | zero => intro u j _; simp [descend]
  | succ t ih =>
      intro u j hK
      set d := down (f (u ++ [false])) (f (u ++ [true])) j with hd
      have hle : d.2 ≤ j + (f (u ++ [false])).natAbs := by
        rw [hd]; unfold down
        split_ifs <;> simp; omega
      have hKa : natBitEncoding.size (f (u ++ [false])).natAbs ≤ K := hK _ (by simp)
      have hsz : natBitEncoding.size d.2 ≤ max (natBitEncoding.size j) K + 1 := by
        simp only [natBitEncoding_size_eq_natSize] at hKa ⊢
        calc Nat.size d.2 ≤ Nat.size (j + (f (u ++ [false])).natAbs) := Nat.size_le_size hle
          _ ≤ max (Nat.size j) (Nat.size (f (u ++ [false])).natAbs) + 1 := natSize_add_le_max _ _
          _ ≤ max (Nat.size j) K + 1 := by omega
      obtain ⟨h1, h2⟩ := ih (u ++ [d.1]) d.2 (fun w hw => hK w (by simp at hw; omega))
      change (descend f (u ++ [d.1]) t d.2).1.length = _ ∧
        natBitEncoding.size (descend f (u ++ [d.1]) t d.2).2 ≤ _
      refine ⟨by rw [h1]; simp; omega, ?_⟩
      omega

theorem natSize_natAbs_le (z : ℤ) : natBitEncoding.size z.natAbs ≤ intBitEncoding.size z := by
  cases z with
  | ofNat n =>
      rw [intBitEncoding_size_ofNat]
      simp [natBitEncoding_size]
  | negSucc n =>
      rw [intBitEncoding_size_negSucc, Int.natAbs_negSucc]
      have e : (Computability.encodeNat n).length = natBitEncoding.size n := rfl
      rw [e, natBitEncoding_size_eq_natSize, natBitEncoding_size_eq_natSize]
      apply Nat.size_le.mpr
      have h := Nat.lt_size_self n
      rw [Nat.pow_succ]
      omega

/-- The constant of the polynomial output bound of `Fp`. -/
noncomputable def fpConst : ℕ := Fp.outputSize.choose

/-- The exponent of the polynomial output bound of `Fp`. -/
noncomputable def fpExp : ℕ := Fp.outputSize.choose_spec.choose

theorem fp_size (y : X × List Bool) :
    intBitEncoding.size (Fp.run y) ≤
      fpConst Fp * ((prodBitEncoding eX pathBits).size y + 1) ^ fpExp Fp :=
  Fp.outputSize.choose_spec.choose_spec y

/-- The inputs of the descent: the input, the node, one marker per level and
the rank. -/
abbrev descendInputBits (eX : BitEncoding X) : BitEncoding (X × (List Bool × (List Unit × ℕ))) :=
  prodBitEncoding eX (prodBitEncoding pathBits (prodBitEncoding levelBits natBitEncoding))

theorem descend_state_size (x : X) (u : List Bool) (lv : List Unit) (j t : ℕ) (ht : t ≤ lv.length) :
    (descendStateBits eX).size (x, descend (readAt Fp x) u t j) ≤
      (4 + fpConst Fp) * ((descendInputBits eX).size (x, (u, (lv, j))) + 1) ^ (fpExp Fp + 1) := by
  set m := lv.length with hm
  set T := (descendInputBits eX).size (x, (u, (lv, j))) with hT
  have eT : T = 2 * eX.size x + 1 + (2 * (4 * u.length + 2) + 1 +
      (2 * (2 * (m + 1)) + 1 + natBitEncoding.size j)) := by
    rw [hT]; simp only [prodBitEncoding_size, pathBits_size, levelBits_size, hm]
  set K := fpConst Fp * (T + 1) ^ fpExp Fp with hK
  have hKw : ∀ w : List Bool, w.length ≤ u.length + t →
      natBitEncoding.size (readAt Fp x w).natAbs ≤ K := by
    intro w hw
    refine (natSize_natAbs_le _).trans ((fp_size Fp (x, w)).trans ?_)
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    rw [prodBitEncoding_size, pathBits_size]
    simp only
    omega
  obtain ⟨h1, h2⟩ := descend_size (readAt Fp x) K t u j hKw
  have e1 : (descendStateBits eX).size (x, descend (readAt Fp x) u t j) =
      2 * eX.size x + 1 + (2 * (4 * (descend (readAt Fp x) u t j).1.length + 2) + 1 +
        natBitEncoding.size (descend (readAt Fp x) u t j).2) := by
    simp only [prodBitEncoding_size, pathBits_size]
  rw [e1, h1]
  have hpow : (T + 1) ^ fpExp Fp ≤ (T + 1) ^ (fpExp Fp + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hone : T + 1 ≤ (T + 1) ^ (fpExp Fp + 1) := by
    calc T + 1 = (T + 1) ^ 1 := (pow_one _).symm
      _ ≤ (T + 1) ^ (fpExp Fp + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hKle : K ≤ fpConst Fp * (T + 1) ^ (fpExp Fp + 1) := Nat.mul_le_mul_left _ hpow
  have hsj : natBitEncoding.size j ≤ T := by omega
  have : max (natBitEncoding.size j) K ≤ T + K := by omega
  rw [Nat.add_mul]
  nlinarith

variable [Inhabited X]

/-- **The descent in polynomial time**: from the input `x`, the node `u`, one
marker per level and the rank `j`, the leaf and rank reached. -/
noncomputable def descendProgram :
    Program (X × (List Bool × (List Unit × ℕ))) (List Bool × ℕ) (descendInputBits eX)
      (prodBitEncoding pathBits natBitEncoding) := by
  let I := descendInputBits eX
  let x := projectFirst eX (prodBitEncoding pathBits (prodBitEncoding levelBits natBitEncoding))
  let rest := projectSecond eX (prodBitEncoding pathBits (prodBitEncoding levelBits natBitEncoding))
  let u := (projectFirst pathBits (prodBitEncoding levelBits natBitEncoding)).comp rest
  let mj := (projectSecond pathBits (prodBitEncoding levelBits natBitEncoding)).comp rest
  let lv := (projectFirst levelBits natBitEncoding).comp mj
  let j := (projectSecond levelBits natBitEncoding).comp mj
  let cap := physicalMonomialBudget I (4 + fpConst Fp) (fpExp Fp + 1)
  let init := x.fanout (u.fanout j)
  let folded := (cappedThreadFold (descendStateBits eX) unitBitEncoding (descendClient Fp)
    (default, ([], 0))).comp ((cap.fanout init).fanout lv)
  exact (projectSecond eX _).comp ((projectSecond unaryNatBitEncoding (descendStateBits eX)).comp
      folded)

theorem list_unit_eq_replicate (l : List Unit) : l = List.replicate l.length () := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.length_cons, List.replicate_succ, ← ih]

set_option backward.isDefEq.respectTransparency false in
theorem descendProgram_run (x : X) (u : List Bool) (lv : List Unit) (j : ℕ) :
    (descendProgram Fp).run (x, (u, (lv, j))) = descend (readAt Fp x) u lv.length j := by
  have fit (consumed remaining : List Unit) (hs : lv = consumed ++ remaining) :
      (descendStateBits eX).size (stateAfter (descendClient Fp).run (x, (u, j)) consumed) ≤
        (4 + fpConst Fp) * ((descendInputBits eX).size (x, (u, (lv, j))) + 1) ^ (fpExp Fp + 1) := by
    have hlen : consumed.length ≤ lv.length := by
      have := congrArg List.length hs; simp at this; omega
    rw [list_unit_eq_replicate consumed, stateAfter_descendClient]
    exact descend_state_size Fp x u lv j _ (by simpa using hlen)
  simp only [descendProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run,
    physicalMonomialBudget_run]
  refine (congrArg (fun p => p.2.2)
    (cappedThreadFold_run_of_prefixBound (descendStateBits eX) unitBitEncoding
        (descendClient Fp) _ _ _ _
      fit)).trans ?_
  change (foldWords (descendClient Fp).run ((x, (u, j)), lv)).2 = _
  rw [foldWords_eq_stateAfter, list_unit_eq_replicate lv, stateAfter_descendClient]
  simp

end SymPlGH.Paper.Witnesses
