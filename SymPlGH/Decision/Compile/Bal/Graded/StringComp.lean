module

public import SymPlGH.Decision.Compile.Bal.Graded.StringProg
public import SymPlGH.Decision.Lists

/-!
# The string programs are primitive recursive

Lemma 44.1: the list of legal rules, the first available
rule, the first-rule procedure with its bound, the critical overlaps and their two complete reductions are
primitive recursive functions of the codes (`allRules_primrec`, `firstAt_primrec`, `reducePath_primrec`,
`overlaps_primrec`, `overlapPaths_primrec`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

section
variable {α : Type} [Primcodable α]

/-- Taking the component `.1` of a tuple is primitive recursive. -/
theorem pr_r1 : Primrec fun r : RuleC => r.1 := Primrec.fst
/-- Taking the component `.2.1` of a tuple is primitive recursive. -/
theorem pr_ra : Primrec fun r : RuleC => r.2.1 := Primrec.fst.comp Primrec.snd
/-- Taking the component `.2.2` of a tuple is primitive recursive. -/
theorem pr_rb : Primrec fun r : RuleC => r.2.2 := Primrec.snd.comp Primrec.snd

/-- The function `ordAt` is primitive recursive. -/
theorem ordAt_primrec : Primrec₂ ordAt := Primrec.list_getD 0

/-- The function `rLhs` is primitive recursive. -/
theorem rLhs_primrec : Primrec₂ rLhs := by
  have r1 : Primrec fun x : List ℕ × RuleC => x.2.1 := pr_r1.comp Primrec.snd
  have ra : Primrec fun x : List ℕ × RuleC => x.2.2.1 := pr_ra.comp Primrec.snd
  have rb : Primrec fun x : List ℕ × RuleC => x.2.2.2 := pr_rb.comp Primrec.snd
  have ri : Primrec fun x : List ℕ × RuleC => x.2.2.1.1 := Primrec.fst.comp ra
  have rs : Primrec fun x : List ℕ × RuleC => x.2.2.1.2 := Primrec.snd.comp ra
  refine (Primrec.ite (Primrec.eq.comp r1 (Primrec.const 0))
    (Primrec.list_cons.comp ra (Primrec.list_cons.comp rb (Primrec.const [])))
    (Primrec.ite (Primrec.eq.comp r1 (Primrec.const 1))
      (Primrec.list_cons.comp ra (Primrec.list_cons.comp (Primrec.pair ri (Primrec.not.comp rs))
        (Primrec.const [])))
      (Primrec.list_replicate.comp (ordAt_primrec.comp Primrec.fst ri)
        (Primrec.pair ri (Primrec.const true))))).to₂.of_eq fun x => ?_
  simp [rLhs]

/-- The function `rRhs` is primitive recursive. -/
theorem rRhs_primrec : Primrec rRhs :=
  (Primrec.ite (Primrec.eq.comp pr_r1 (Primrec.const 0))
    (Primrec.list_cons.comp pr_rb (Primrec.list_cons.comp pr_ra (Primrec.const [])))
    (Primrec.const [])).of_eq fun r => by simp [rRhs]

/-- The function `exchRules` is primitive recursive. -/
theorem exchRules_primrec : Primrec exchRules := by
  have h3 : Primrec₂ fun (x : ((ℕ × ℕ) × ℕ) × Bool) (s' : Bool) =>
      ((0 : ℕ), ((x.1.1.2, x.2), (x.1.2, s'))) :=
    Primrec.pair (Primrec.const 0) (Primrec.pair
      (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
  have h2 : Primrec₂ fun (x : (ℕ × ℕ) × ℕ) (s : Bool) =>
      ([true, false] : List Bool).map fun s' => ((0 : ℕ), ((x.1.2, s), (x.2, s'))) :=
    (Primrec.list_map (Primrec.const ([true, false] : List Bool)) h3).to₂
  have h1 : Primrec₂ fun (x : ℕ × ℕ) (j : ℕ) =>
      ([true, false] : List Bool).flatMap fun s => ([true, false] : List Bool).map fun s' =>
        ((0 : ℕ), ((x.2, s), (j, s'))) :=
    (Primrec.list_flatMap (Primrec.const ([true, false] : List Bool)) h2).to₂
  have h0 : Primrec₂ fun (n : ℕ) (i : ℕ) => (List.range i).flatMap fun j =>
      ([true, false] : List Bool).flatMap fun s => ([true, false] : List Bool).map fun s' =>
        ((0 : ℕ), ((i, s), (j, s'))) :=
    (Primrec.list_flatMap (Primrec.list_range.comp Primrec.snd) h1).to₂
  exact (Primrec.list_flatMap Primrec.list_range h0).of_eq fun n => rfl

/-- The function `cancelRules` is primitive recursive. -/
theorem cancelRules_primrec : Primrec cancelRules := by
  have hi : Primrec₂ fun (fac : List ℕ) (i : ℕ) => if ordAt fac i = 0 then
      [((1 : ℕ), ((i, true), ((0 : ℕ), false))), (1, ((i, false), (0, false)))] else [] :=
    (Primrec.ite (Primrec.eq.comp ordAt_primrec (Primrec.const 0))
      (Primrec.list_cons.comp (Primrec.pair (Primrec.const 1) (Primrec.pair
          (Primrec.pair Primrec.snd (Primrec.const true)) (Primrec.const (0, false))))
        (Primrec.list_cons.comp (Primrec.pair (Primrec.const 1) (Primrec.pair
          (Primrec.pair Primrec.snd (Primrec.const false)) (Primrec.const (0, false)))) (Primrec.const [])))
      (Primrec.const []))
  exact (Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length) hi).of_eq fun _ => rfl

/-- The function `delRules` is primitive recursive. -/
theorem delRules_primrec : Primrec delRules := by
  have hi : Primrec₂ fun (fac : List ℕ) (i : ℕ) => if 2 ≤ ordAt fac i then
      [((2 : ℕ), ((i, true), ((0 : ℕ), false)))] else [] :=
    (Primrec.ite (Primrec.nat_le.comp (Primrec.const 2) ordAt_primrec)
      (Primrec.list_cons.comp (Primrec.pair (Primrec.const 2) (Primrec.pair
          (Primrec.pair Primrec.snd (Primrec.const true)) (Primrec.const (0, false)))) (Primrec.const []))
      (Primrec.const []))
  exact (Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length) hi).of_eq fun _ => rfl

/-- **The legal rules are primitive recursive in the factor list.** -/
theorem allRules_primrec : Primrec allRules :=
  Primrec.list_append.comp (Primrec.list_append.comp (exchRules_primrec.comp Primrec.list_length)
    cancelRules_primrec) delRules_primrec

/-- `occursAt` is primitive recursive as a function of the tuple of its arguments. -/
theorem occursAt_primrec : Primrec fun x : List ℕ × List LetC × ℕ × RuleC =>
    occursAt x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hl : Primrec fun x : List ℕ × List LetC × ℕ × RuleC => rLhs x.1 x.2.2.2 :=
    rLhs_primrec.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact (Primrec.eq.comp (Primrec.list_take.comp (Primrec.list_length.comp hl)
    (Primrec.list_drop.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.fst.comp Primrec.snd)))
    hl).decide.of_eq fun _ => rfl

/-- **The first available rule is primitive recursive.** -/
theorem firstAt_primrec : Primrec₂ firstAt := by
  have hin : Primrec₂ fun (x : (List ℕ × List LetC) × ℕ) (r : RuleC) =>
      if occursAt x.1.1 x.1.2 x.2 r then some (x.2, r) else none :=
    Primrec.ite (PrimrecPred.of_eq (Primrec.eq.comp (occursAt_primrec.comp (Primrec.pair
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp
          Primrec.fst)) (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))) (Primrec.const true))
        fun _ => Iff.rfl)
      (Primrec.option_some.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)) (Primrec.const none)
  have hp : Primrec₂ fun (x : List ℕ × List LetC) (p : ℕ) =>
      (allRules x.1).filterMap fun r => if occursAt x.1 x.2 p r then some (p, r) else none :=
    (Primrec.listFilterMap (allRules_primrec.comp (Primrec.fst.comp Primrec.fst)) hin).to₂
  exact (Primrec.list_head?.comp (Primrec.list_flatMap (Primrec.list_range.comp
    (Primrec.list_length.comp Primrec.snd)) hp)).to₂.of_eq fun _ _ => rfl

/-- `applyAt` is primitive recursive as a function of the tuple of its arguments. -/
theorem applyAt_primrec : Primrec fun x : List ℕ × List LetC × ℕ × RuleC =>
    applyAt x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have w : Primrec fun x : List ℕ × List LetC × ℕ × RuleC => x.2.1 := Primrec.fst.comp Primrec.snd
  have p : Primrec fun x : List ℕ × List LetC × ℕ × RuleC => x.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have r : Primrec fun x : List ℕ × List LetC × ℕ × RuleC => x.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_take.comp p w) (rRhs_primrec.comp r))
    (Primrec.list_drop.comp (Primrec.nat_add.comp p (Primrec.list_length.comp
      (rLhs_primrec.comp Primrec.fst r))) w)

/-- The function `stepR` is primitive recursive. -/
theorem stepR_primrec : Primrec₂ stepR := by
  have hf : Primrec fun x : List ℕ × (List (ℕ × RuleC) × List LetC) => firstAt x.1 x.2.2 :=
    firstAt_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  have hs : Primrec₂ fun (x : List ℕ × (List (ℕ × RuleC) × List LetC)) (pr : ℕ × RuleC) =>
      (x.2.1 ++ [pr], applyAt x.1 x.2.2 pr.1 pr.2) :=
    Primrec.pair (Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
      (applyAt_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.pair (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.snd)))))
  refine (Primrec.option_casesOn hf Primrec.snd hs).to₂.of_eq fun fac acc => ?_
  simp only [stepR]
  cases firstAt fac acc.2 <;> rfl

/-- The function `fuel` is primitive recursive. -/
theorem fuel_primrec : Primrec fuel := by
  have hl : Primrec fun w : List LetC => w.length := Primrec.list_length
  exact Primrec.nat_mul.comp (Primrec.succ.comp hl)
    (Primrec.succ.comp (Primrec.nat_mul.comp hl hl))

/-- **The first-rule procedure is primitive recursive.** -/
theorem reducePath_primrec : Primrec₂ reducePath :=
  (Primrec.nat_iterate (fuel_primrec.comp Primrec.snd)
    (Primrec.pair (Primrec.const []) Primrec.snd) (stepR_primrec.comp (Primrec.fst.comp Primrec.fst)
      Primrec.snd).to₂).to₂.of_eq fun _ _ => rfl

/-- `overlapAt` is primitive recursive as a function of the tuple of its arguments. -/
theorem overlapAt_primrec : Primrec fun x : List ℕ × RuleC × RuleC × ℕ =>
    overlapAt x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have fac : Primrec fun x : List ℕ × RuleC × RuleC × ℕ => x.1 := Primrec.fst
  have r₁ : Primrec fun x : List ℕ × RuleC × RuleC × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have r₂ : Primrec fun x : List ℕ × RuleC × RuleC × ℕ => x.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have k : Primrec fun x : List ℕ × RuleC × RuleC × ℕ => x.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have l₁ := rLhs_primrec.comp fac r₁
  have l₂ := rLhs_primrec.comp fac r₂
  have hc : PrimrecPred fun x : List ℕ × RuleC × RuleC × ℕ =>
      ((rLhs x.1 x.2.1).drop x.2.2.2).take (rLhs x.1 x.2.2.1).length =
        (rLhs x.1 x.2.2.1).take ((rLhs x.1 x.2.1).length - x.2.2.2) ∧ ¬ (x.2.1 = x.2.2.1 ∧ x.2.2.2 = 0) :=
    PrimrecPred.and (Primrec.eq.comp (Primrec.list_take.comp (Primrec.list_length.comp l₂)
        (Primrec.list_drop.comp k l₁)) (Primrec.list_take.comp (Primrec.nat_sub.comp
          (Primrec.list_length.comp l₁) k) l₂))
      (PrimrecPred.not (PrimrecPred.and (Primrec.eq.comp r₁ r₂) (Primrec.eq.comp k (Primrec.const 0))))
  exact (Primrec.ite hc (Primrec.option_some.comp (Primrec.list_append.comp l₁
    (Primrec.list_drop.comp (Primrec.nat_sub.comp (Primrec.list_length.comp l₁) k) l₂)))
    (Primrec.const none)).of_eq fun _ => rfl

/-- **The critical overlaps are primitive recursive in the factor list.** -/
theorem overlaps_primrec : Primrec overlaps := by
  have hk : Primrec₂ fun (x : (List ℕ × RuleC) × RuleC) (k : ℕ) =>
      (overlapAt x.1.1 x.1.2 x.2 k).map fun w => (w, ((0 : ℕ), x.1.2), (k, x.2)) :=
    (Primrec.option_map (overlapAt_primrec.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.pair
          (Primrec.snd.comp Primrec.fst) Primrec.snd))))
      (Primrec.pair Primrec.snd (Primrec.pair (Primrec.pair (Primrec.const 0)
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp (Primrec.fst.comp
          Primrec.fst))))).to₂)
  have h2 : Primrec₂ fun (x : List ℕ × RuleC) (r₂ : RuleC) =>
      (List.range (rLhs x.1 x.2).length).filterMap fun k =>
        (overlapAt x.1 x.2 r₂ k).map fun w => (w, ((0 : ℕ), x.2), (k, r₂)) :=
    (Primrec.listFilterMap (Primrec.list_range.comp (Primrec.list_length.comp
      (rLhs_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)))) hk).to₂
  have h1 : Primrec₂ fun (fac : List ℕ) (r₁ : RuleC) => (allRules fac).flatMap fun r₂ =>
      (List.range (rLhs fac r₁).length).filterMap fun k =>
        (overlapAt fac r₁ r₂ k).map fun w => (w, ((0 : ℕ), r₁), (k, r₂)) :=
    (Primrec.list_flatMap (allRules_primrec.comp Primrec.fst) h2).to₂
  exact (Primrec.list_flatMap allRules_primrec h1).of_eq fun _ => rfl

/-- **The two complete reductions of an overlap are primitive recursive.** -/
theorem overlapPaths_primrec : Primrec₂ overlapPaths := by
  have hA : Primrec fun x : List ℕ × (List LetC × (ℕ × RuleC) × (ℕ × RuleC)) =>
      reducePath x.1 (applyAt x.1 x.2.1 x.2.2.1.1 x.2.2.1.2) :=
    reducePath_primrec.comp Primrec.fst (applyAt_primrec.comp (Primrec.pair Primrec.fst (Primrec.pair
      (Primrec.fst.comp Primrec.snd) (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp
        Primrec.snd))) (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))))
  have hB : Primrec fun x : List ℕ × (List LetC × (ℕ × RuleC) × (ℕ × RuleC)) =>
      reducePath x.1 (applyAt x.1 x.2.1 x.2.2.2.1 x.2.2.2.2) :=
    reducePath_primrec.comp Primrec.fst (applyAt_primrec.comp (Primrec.pair Primrec.fst (Primrec.pair
      (Primrec.fst.comp Primrec.snd) (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
        Primrec.snd))) (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))))
  exact (Primrec.pair
    (Primrec.pair (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp hA)) (Primrec.snd.comp hA))
    (Primrec.pair (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp hB)) (Primrec.snd.comp hB))).to₂.of_eq fun _ _ => rfl

end

end SymPlGH.Decision.Compile.Bal.Graded
