module

public import SymPlGH.Evaluation.Odd.Record.CombNodeBounds
public import SymPlGH.Evaluation.Odd.Record.CombFoldCap

/-!
# The values of the comb within the cap

See Section 15.

The values of the fold of the comb over the prefixes of a word (`mem_evals_combTreeK`) are the value of the first
letter, the values of the right letters, and the values of the joins. A join is the value of a node of the member of
the fold with its bounds (`nodeBounds_of_join`): its tables are those of its linearly independent corner family at the
keys of the join (`NodeFacts`), whose entries have size `O((ℓ + 1)³)` when the matrices behind the keys are operators
of the cubic budget (`keyEntries_nodeList`), and whose number is polynomial when the static keys and the flagged
members are.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum JoinCore JoinProg
open scoped BigOperators
open CombExt (pfx clsPfx length_pfx clsPfx_refines)

namespace VerificationData

open SymPlGH.Evaluation.Odd.Record.Height

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
variable {V : VerificationData R laws}
variable {Fam : VerFamily V.toLetters} {i₀ : Fam.ι} {C : Type} [Fintype C] [DecidableEq C] {d : ℕ}

/-- **The values of the fold of a comb**: the value of the first letter, the value of a right letter, or the value of
a join. -/
theorem mem_evals_combTreeK (St : V.ElemStatic Fam i₀ C d) (a : ℕ → Fin V.pieces) (cl : ℕ → C) :
    ∀ (k : ℕ) (x : NodeVal (recPres L).K × (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces).E),
      x ∈ (combTreeK St a cl (k + 1)).evals R.conj (Fintype.card R.Reg)
        (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces) →
      x = St.fval (a 0) (cl 0) ∨
        (∃ j < k, x = St.rval (St.jOf (pfx a (j + 1))) (a (j + 1)) (cl (j + 1))) ∨
        ∃ j < k, x = (combTreeK St a cl (j + 2)).eval R.conj (Fintype.card R.Reg)
          (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)
  | 0, x, hx => by
    simp only [combTreeK, JVTreeX.evals, List.mem_singleton] at hx
    exact Or.inl (hx.trans Prod.mk.eta)
  | k + 1, x, hx => by
    have hT : combTreeK St a cl (k + 1 + 1) = .node (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.vsch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.tests (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.gram (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) (combTreeK St a cl (k + 1))
        (.leaf (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).1
          (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).2) := rfl
    rw [hT] at hx
    simp only [JVTreeX.evals, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | hx
    · rcases mem_evals_combTreeK St a cl k x hx with h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨j, by omega, h⟩)
      · exact Or.inr (Or.inr ⟨j, by omega, h⟩)
    · exact Or.inr (Or.inl ⟨k, by omega, hx.trans Prod.mk.eta⟩)
    · exact Or.inr (Or.inr ⟨k, by omega, hx⟩)

/-- The number of keys of a join with mapped static keys and mapped candidates. -/
theorem length_nodeList_candList {M M' : Type} [Zero M'] [One M'] {p d n₁ n : ℕ} (F : M → M') (S : List M)
    (X : Fin n₁ → Fin d → M) (Pi : Fin p → Fin d → Fin d → M') (Dr : Fin n → Fin p → Fin d → Fin d → M') :
    (CombExt.nodeList (S.map F) ((CombExt.candList X).map F) Pi Dr []).length =
      S.length + 1 + n₁ * d + p * d * d + n * (p * d * d) := by
  rw [length_nodeList, List.length_map, List.length_map, CombExt.length_candList, List.length_nil, Nat.add_zero]

/-- **The bounds of the data of a comb** (Theorem 15.20): the corner projections of the prefixes within the quadratic
budget `Kq`, the families of the joins within the family budget `Kf`, the static keys, the passage coefficients and the
vectors within the cubic budgets `Ko`, `Kv` with polynomially many static keys and at most `cv` vectors, the entries
of the labels of the letters at most `cr`, the first letter with at most `cf` flagged members, the values of the
letters of size at most `c₁`, and the static data of the combs within polynomial bounds. -/
structure CombBounds (St : V.ElemStatic Fam i₀ C d) (a : ℕ → Fin V.pieces) (cl : ℕ → C)
    (Dn : ∀ k, (V.memberOf Fam i₀).NMor [] (pfx a k)) (Kq Kf Ko Kv cv cr cS kS cf c₁ cS' kS' Kl : ℕ) : Prop where
  corner : ∀ k, ∃ D B : ℕ, MatBound (recPres L) D B ((V.memberOf Fam i₀).stateMat (pfx a k) (Dn k)) ∧
    D ≤ 2 ^ (Kq * (k + 1) ^ 2) ∧ B ≤ 2 ^ (Kq * (k + 1) ^ 2)
  fam : ∀ k, FamBounded Kf (k + 2) ((V.memberOf Fam i₀).labelFamily (pfx a (k + 2)) (Dn (k + 2))
    ((combTreeK St a cl (k + 2)).eval R.conj (Fintype.card R.Reg)
      (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)).1.2.2)
  ops : ∀ k, ∀ Y ∈ St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2)), OpBounded Ko (k + 2) Y
  opsLen : ∀ k, (St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).length ≤ cS * (k + 3) ^ kS
  pi : ∀ (A : List (Fin V.pieces)) (a' : Fin V.pieces) (k' g : Fin d), OpBounded Ko A.length (St.Pi A a' k' g)
  vops : ∀ k, ∀ u ∈ St.vops (pfx a (k + 2)) (clsPfx cl a (k + 2)), OpBounded Kv (k + 2) u
  vopsLen : ∀ k, (St.vops (pfx a (k + 2)) (clsPfx cl a (k + 2))).length ≤ cv
  fvalLab : ∀ ℓ ∈ (St.fval (a 0) (cl 0)).1.2.2, ∀ p ∈ ℓ, p.1 ≤ cr ∧ p.2 ≤ cr
  rvalLab : ∀ (j : Fam.ι) (b : Fin V.pieces) (c : C), ∀ ℓ ∈ (St.rval j b c).1.2.2, ∀ p ∈ ℓ, p.1 ≤ cr ∧ p.2 ≤ cr
  fvalFlags : CChain.nAt (St.fval (a 0) (cl 0)).2.2.2 1 ≤ cf
  fvalSize : (valXBits (recPres L) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)).size
    (St.fval (a 0) (cl 0)) ≤ c₁
  rvalSize : ∀ (j : Fam.ι) (b : Fin V.pieces) (c : C),
    (valXBits (recPres L) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)).size
      (St.rval j b c) ≤ c₁
  static : ∀ k N, k + 1 ≤ N → CombExt.StaticOK (recPres L) R.conj (Fintype.card R.Reg) d V.pieces
    (cS' * (N + 1) ^ kS') (Kl * (N + 1) ^ Kl) (combTreeK St a cl (k + 1))

/-- **The entries of the labels of the comb** are at most `cr` when those of the letters are: every label of a join is
a label of the prefix followed by a label of the letter. -/
theorem labels_combTreeK (hcp : Fam.ClassParity) {xs : (b : Fin V.pieces) → ℕ → (V.memberOf Fam i₀).St laws [b]}
    {St : V.ElemStatic Fam i₀ C d} {a : ℕ → Fin V.pieces} {cl : ℕ → C}
    {Dn : ∀ k, (V.memberOf Fam i₀).NMor [] (pfx a k)} (Λ : ElemLaws St a cl Dn xs) (hd : 0 < d) {cr : ℕ}
    (hf : ∀ ℓ ∈ (St.fval (a 0) (cl 0)).1.2.2, ∀ p ∈ ℓ, p.1 ≤ cr ∧ p.2 ≤ cr)
    (hr : ∀ (j : Fam.ι) (b : Fin V.pieces) (c : C), ∀ ℓ ∈ (St.rval j b c).1.2.2, ∀ p ∈ ℓ, p.1 ≤ cr ∧ p.2 ≤ cr) :
    ∀ k, ∀ ℓ ∈ ((combTreeK St a cl (k + 1)).eval R.conj (Fintype.card R.Reg)
      (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)).1.2.2, ∀ p ∈ ℓ, p.1 ≤ cr ∧ p.2 ≤ cr
  | 0 => hf
  | k + 1 => by
    obtain ⟨-, hfacts⟩ := elemInv_step (hcp := hcp) Λ hd k _ (elemInv_combTreeK (hcp := hcp) Λ hd k)
    obtain ⟨D₂, ℓ₂, -, -, -, hl₂, -, -, hcat, -⟩ := hfacts
    intro ℓ hℓ p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := hcat ℓ hℓ
    rcases List.mem_append.mp hp with hp | hp
    · exact labels_combTreeK (hcp := hcp) Λ hd hf hr k x hx p hp
    · exact hr _ _ _ y (hl₂ ▸ hy) p hp

/-- **The flagged members of a join of the comb** are at most the square of the bound of the members of a corner family
of a node of the length of its prefix. -/
theorem flags_combTreeK (hcp : Fam.ClassParity) (snake : R.Snake) (hb : R.StandardBends) {d' : ℕ}
    (hd' : ∀ a, (V.memberOf Fam i₀).spin a ≤ d') (hd : 0 < d)
    {xs : (b : Fin V.pieces) → ℕ → (V.memberOf Fam i₀).St laws [b]} {St : V.ElemStatic Fam i₀ C d}
    {a : ℕ → Fin V.pieces} {cl : ℕ → C} {Dn : ∀ k, (V.memberOf Fam i₀).NMor [] (pfx a k)}
    (Λ : ElemLaws St a cl Dn xs) (j : ℕ) :
    CChain.nAt ((combTreeK St a cl (j + 2)).eval R.conj (Fintype.card R.Reg)
        (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)).2.2.2 (j + 2) ≤
      (Fintype.card R.Reg * (2 ^ Fintype.card C * (R.leftMul (V.memberOf Fam i₀).comp).rank)) *
        (Fintype.card R.Reg * (2 ^ Fintype.card C * (R.leftMul (V.memberOf Fam i₀).comp).rank)) *
          (j + 3) ^ (2 * (d' * Fintype.card C)) := by
  obtain ⟨hinv, hfacts⟩ := elemInv_step (hcp := hcp) Λ hd j _ (elemInv_combTreeK (hcp := hcp) Λ hd j)
  obtain ⟨-, -, -, labs, Cs, n', -, -, hcorner, hv, -⟩ := hinv
  obtain ⟨D₂, ℓ₂, -, -, -, -, hli, -, -, hflag, -⟩ := hfacts
  have hlv := congrArg (fun x => x.2.2) hv
  simp only at hlv
  rw [hlv] at hli hflag
  have hcount := famCount_le_of_node snake hb C hd' (j + 2) (pfx a (j + 2)) (clsPfx cl a (j + 2)) (Dn (j + 2)) _ _
    (le_of_eq (length_pfx a (j + 2))) (clsPfx_refines cl a Λ.hcl (j + 2)) (Λ.hD (j + 2)) hcorner hli
  refine hflag.trans ((Nat.mul_le_mul hcount hcount).trans (le_of_eq ?_))
  ring

end VerificationData

end SymPlGH.Evaluation.Odd.Record
