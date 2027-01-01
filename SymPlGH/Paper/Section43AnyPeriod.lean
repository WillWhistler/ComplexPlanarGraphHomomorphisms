module

public import SymPlGH.Paper.OddMomentShapesPrinted

/-!
# Theorem 43.9 (shapes) at every period

Section 43.1 fixes a period `ℓ` of the choice with unit diagonal, once; it need not be the least. Theorem 43.9 holds
for every such `ℓ`: the certificates, the palette and the bounds of the theorem are those at `ℓ`, with
`m' = m ^ (mixedPrefix ℓ + 1)` colours of the power (four or six copies as `3` divides `ℓ` or not),
`n_rep = 3^(φ(ℓ) m'⁴)`, `ℓ_rep = 5 · 2^n_rep`, `ℓ_pre = 3 ℓ_rep`, `n_Z = 2 m'²`, `n_rk' = (4 m' n_Z)²`, and the stable
length `len_{n_rk' + β'}` of the function `G(λ) = 4 (λ + 4) + 3 ℓ_pre + 2 λ` (the display (313) before Theorem 43.9).

The period enters through the period function `PeriodFn.atPeriod ℓ`, which is `ℓ` at every code at which `ℓ` is a
period and the period `2 n_tor(b)` of the field of the code elsewhere; the size bound is a computable function of the
code for each `ℓ`. At a denoted sheet, an even `ℓ ≥ 2` is a period of some choice with unit diagonal exactly when it
passes the test `periodB` on the numbers of the code (`periodB_iff_exists_lift`), so the theorem is stated both at
the test (`theorem_43_9_atPeriod`) and at a choice with unit diagonal and a period of it (`theorem_43_9_ofChoice`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddMomentSharp

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded SymPlGH.Decision.Branch
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.OrdPal
open SymPlGH.Algorithm.Language SymPlGH.Paper.OddMomentBounds SymPlGH.Decision.Arithmetic
open SymPlGH.Assembly (EdgeProblem)

/-- The order of the power at the period function `atPeriod ℓ`, at a code at which `ℓ` is a period. -/
theorem qOfAt_atPeriod {c : SheetCode} {ℓ : ℕ} (h1 : 1 < ℓ) (h2 : ℓ % 2 = 0) (hp : periodB c ℓ = true) :
    qOfAt (PeriodFn.atPeriod ℓ) c = nCls c ^ (mixedPrefix ℓ + 1) := by
  unfold qOfAt ordDegAt
  rw [show ordLAt (PeriodFn.atPeriod ℓ) c = ℓ from PeriodFn.atPeriod_per h1 h2 hp]

/-- **Theorem 43.9 (shapes) at a period `ℓ`.** For every `ℓ`, the size bound
`c ↦ pairNormAtIdx paperIdx (paperPrmAt (PeriodFn.atPeriod ℓ) c)` is a computable function of the code. At every code
of a nonbipartite twinned Hadamard matrix whose Hadamard factor has order at least two, with a nonzero moment at an
odd degree (the branch `ordinaryOdd`), denoting a sheet of finite type, at which `ℓ` is even, at least `2` and a
period (`periodB c ℓ`), some valid shape of a certificate of this case at the period `ℓ` of size at most the value of
the function has, completed, a true sentence; and the shape can be taken with no numbering; with at most `n_rep`
representatives, on strings of length at most `ℓ_rep`; with an exchangeable wire of dimension at most
`1 + n_Z + n_Z²`; with at most four remainders, each of dimension at most `m' n_Z`; with comparisons into at most
two standard strings of at most three exchangeable wires each; and with at most `n_rk'` listed maps besides the
identities, the strings of the listed maps and of the further tensors having length at most `len_{n_rk' + β'}`;
here `m' = m ^ (mixedPrefix ℓ + 1)` and every bound is formed from `ℓ` and `m'`. -/
theorem theorem_43_9_atPeriod (ℓ : ℕ) :
    Computable (fun c => pairNormAtIdx paperIdx (paperPrmAt (PeriodFn.atPeriod ℓ) c)) ∧
    ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ), branchOf c = .ordinaryOdd → Denotes c S → S.IsSheet →
      S.FRT → Described c S L → 1 < ℓ → ℓ % 2 = 0 → periodB c ℓ = true →
    ∃ s : Shape, tyNorm Prog.shapeT s ≤ pairNormAtIdx paperIdx (paperPrmAt (PeriodFn.atPeriod ℓ) c) ∧
      (rowsSpec (ordDataAt (PeriodFn.atPeriod ℓ) (ordMoreAt (PeriodFn.atPeriod ℓ))
        (ordMore_computableAt (PeriodFn.atPeriod ℓ)))).valid c s.fillUniv = true ∧
      (s.fillUniv.compileV ((rowsSpec (ordDataAt (PeriodFn.atPeriod ℓ) (ordMoreAt (PeriodFn.atPeriod ℓ))
        (ordMore_computableAt (PeriodFn.atPeriod ℓ)))).tests c s.fillUniv)).Holds (envOf L) ∧
      s.kdim = 1 ∧
      LeafBound (repCount ℓ (nCls c ^ (mixedPrefix ℓ + 1))) (repLen ℓ (nCls c ^ (mixedPrefix ℓ + 1))) s ∧
      (∀ g < 2, s.dim g ≤ exwDim (nCls c ^ (mixedPrefix ℓ + 1))) ∧
      s.nrem + 1 ≤ remCount ∧ (∀ g, 2 ≤ g → s.dim g ≤ remDim (nCls c ^ (mixedPrefix ℓ + 1))) ∧
      CmpRows s cmpWires ∧ s.bmaps.length ≤ rhoBound (nCls c ^ (mixedPrefix ℓ + 1)) ∧
      (∀ x ∈ s.bmaps, tokLen x.2.2.1 ≤
        oddMomentLen (preLen ℓ (nCls c ^ (mixedPrefix ℓ + 1)))
          (rhoBound (nCls c ^ (mixedPrefix ℓ + 1)) + oddMomentβ ℓ (nCls c ^ (mixedPrefix ℓ + 1)))) ∧
      (∀ x ∈ s.symGens,
        tokLen x.1 ≤ oddMomentLen (preLen ℓ (nCls c ^ (mixedPrefix ℓ + 1)))
          (rhoBound (nCls c ^ (mixedPrefix ℓ + 1)) + oddMomentβ ℓ (nCls c ^ (mixedPrefix ℓ + 1))) ∧
        tokLen x.2.1 ≤ oddMomentLen (preLen ℓ (nCls c ^ (mixedPrefix ℓ + 1)))
          (rhoBound (nCls c ^ (mixedPrefix ℓ + 1)) + oddMomentβ ℓ (nCls c ^ (mixedPrefix ℓ + 1)))) := by
  refine ⟨(theorem_43_9At (PeriodFn.atPeriod ℓ)).1, fun c S L hb hd hS hF hL h1 h2 hp => ?_⟩
  have e : ordLAt (PeriodFn.atPeriod ℓ) c = ℓ := PeriodFn.atPeriod_per h1 h2 hp
  have eq := qOfAt_atPeriod h1 h2 hp
  have h := (theorem_43_9At (PeriodFn.atPeriod ℓ)).2 c S L hb hd hS hF hL
  rw [e, eq] at h
  exact h

/-- **Theorem 43.9 (shapes) at a choice with unit diagonal and a period of it.** Let `c` be a code of a nonbipartite
twinned Hadamard matrix `D` whose Hadamard factor has order at least two, with a nonzero moment at an odd degree,
denoting the ordinary sheet of `P`, of finite type. For every choice `(H, θ)` of `D` with unit diagonal and every
period `ℓ` of it (`IsUnitPeriod`), the shapes of Theorem 43.9 at the period `ℓ` exist, with the bounds formed from
`ℓ` and `m' = m ^ (mixedPrefix ℓ + 1)`, of size at most the value at `c` of the computable function of
`theorem_43_9_atPeriod`. -/
theorem theorem_43_9_ofChoice {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (c : SheetCode) (L : List ℝ)
    (hb : branchOf c = .ordinaryOdd) (hd : Denotes c (.ordinary P)) (hS : (EdgeProblem.ordinary P).IsSheet)
    (hF : (EdgeProblem.ordinary P).FRT) (hL : Described c (.ordinary P) L)
    (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y)) (ℓ : ℕ)
    (hℓ : IsUnitPeriod Lf ℓ) :
    ∃ s : Shape, tyNorm Prog.shapeT s ≤ pairNormAtIdx paperIdx (paperPrmAt (PeriodFn.atPeriod ℓ) c) ∧
      (rowsSpec (ordDataAt (PeriodFn.atPeriod ℓ) (ordMoreAt (PeriodFn.atPeriod ℓ))
        (ordMore_computableAt (PeriodFn.atPeriod ℓ)))).valid c s.fillUniv = true ∧
      (s.fillUniv.compileV ((rowsSpec (ordDataAt (PeriodFn.atPeriod ℓ) (ordMoreAt (PeriodFn.atPeriod ℓ))
        (ordMore_computableAt (PeriodFn.atPeriod ℓ)))).tests c s.fillUniv)).Holds (envOf L) ∧
      s.kdim = 1 ∧
      LeafBound (repCount ℓ (nCls c ^ (mixedPrefix ℓ + 1))) (repLen ℓ (nCls c ^ (mixedPrefix ℓ + 1))) s ∧
      (∀ g < 2, s.dim g ≤ exwDim (nCls c ^ (mixedPrefix ℓ + 1))) ∧
      s.nrem + 1 ≤ remCount ∧ (∀ g, 2 ≤ g → s.dim g ≤ remDim (nCls c ^ (mixedPrefix ℓ + 1))) ∧
      CmpRows s cmpWires ∧ s.bmaps.length ≤ rhoBound (nCls c ^ (mixedPrefix ℓ + 1)) ∧
      (∀ x ∈ s.bmaps, tokLen x.2.2.1 ≤
        oddMomentLen (preLen ℓ (nCls c ^ (mixedPrefix ℓ + 1)))
          (rhoBound (nCls c ^ (mixedPrefix ℓ + 1)) + oddMomentβ ℓ (nCls c ^ (mixedPrefix ℓ + 1)))) ∧
      (∀ x ∈ s.symGens,
        tokLen x.1 ≤ oddMomentLen (preLen ℓ (nCls c ^ (mixedPrefix ℓ + 1)))
          (rhoBound (nCls c ^ (mixedPrefix ℓ + 1)) + oddMomentβ ℓ (nCls c ^ (mixedPrefix ℓ + 1))) ∧
        tokLen x.2.1 ≤ oddMomentLen (preLen ℓ (nCls c ^ (mixedPrefix ℓ + 1)))
          (rhoBound (nCls c ^ (mixedPrefix ℓ + 1)) + oddMomentβ ℓ (nCls c ^ (mixedPrefix ℓ + 1)))) :=
  (theorem_43_9_atPeriod ℓ).2 c _ L hb hd hS hF hL hℓ.1 hℓ.2.1
    ((periodB_iff_exists_lift hd hS hℓ.1 hℓ.2.1).2 ⟨Lf, hℓ⟩)

end SymPlGH.Paper.OddMomentSharp
