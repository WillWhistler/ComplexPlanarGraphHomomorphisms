module

public import SymPlGH.Evaluation.Odd.Record.CountCapAt
public import SymPlGH.Evaluation.Odd.Record.HeightLevelsR
public import SymPlGH.Evaluation.Odd.Record.CombCap
public import SymPlGH.Evaluation.Odd.Record.NeutralEntriesAt

@[expose] public section

attribute [local simp] Function.swap

/-!
# The values of the comb over a representation within the cap

Theorem 15.20 and Lemma 15.24 with its proof (all resulting bit lengths are polynomial).

The values of the fold of the comb over a representation `ρ` at a member (`PhaseComp.mem_evals_combTreeKR`) are the
value of the first letter, the values of the right letters, and the values of the joins. The level of a prefix is
`ρ.level`, the length of its word under the word map of `ρ` plus its length. A join is the value of a node with a
bounded number of members (`PhaseComp.nodeCount_of_joinR`, a `Height.NodeCount`): its tables are those of its linearly
independent corner family at the keys of the join (`PhaseComp.NodeFactsR`), with at most `|R| rank 𝔇` members for the
corner projection `𝔇` (`card_le_mul_rank`); the static keys and the identity are operators of the cubic budget, and the
candidate keys, the hatted passage coefficients and the derived keys have entries of size `O((ℓ + 1)³)` on the
family. With these bounds for every join and a polynomial bound of the ranks of the corner projections
(`PhaseComp.CombBoundsR`), every value of the comb has encoded size at most `K (N + 1)^K` for the level `N` of the
word, when the word map sends every piece to a nonempty word (`PhaseComp.exists_combTreeKR_cap`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum JoinCore JoinProg
open scoped BigOperators
open CombExt (pfx clsPfx length_pfx clsPfx_refines)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

local notation "c₀" => Fintype.card R.Reg

namespace PhaseComp

open VerificationData (length_nodeList_candList)
open VerShared (opCoords classAverageOp)
open _root_.SymPlGH.Evaluation.Odd.Record.Height (FamBounded OpBounded KeyEntries NodeCount entryConst
  keyEntries_mkey_of_le mem_nodeList exists_opBounded_one combX_capCount card_le_mul_rank)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A} {ρ : ElemRep A}
  {Rch : List (Fin V.pieces) → Prop} {Cl : Type} [Fintype Cl] [DecidableEq Cl] {d : ℕ}

/-- **The values of the fold of a comb over a representation**: the value of the first letter, the value of a right
letter, or the value of a join. -/
theorem mem_evals_combTreeKR (St : ElemStaticR C ρ Rch Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) :
    ∀ (k : ℕ) (x : NodeVal (recPres L).K × (CombExt.combX (recPres L) R.conj c₀ d V.pieces).E),
      x ∈ (combTreeKR St a cl (k + 1)).evals R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces) →
      x = St.fval (a 0) (cl 0) ∨
        (∃ j < k, x = St.rval (pfx a (j + 1)) (a (j + 1)) (cl (j + 1))) ∨
        ∃ j < k, x = (combTreeKR St a cl (j + 2)).eval R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces)
  | 0, x, hx => by
    simp only [combTreeKR, JVTreeX.evals, List.mem_singleton] at hx
    exact Or.inl (hx.trans Prod.mk.eta)
  | k + 1, x, hx => by
    have hT : combTreeKR St a cl (k + 1 + 1) = .node (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.vsch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.tests (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.gram (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) (combTreeKR St a cl (k + 1))
        (.leaf (St.rval (pfx a (k + 1)) (a (k + 1)) (cl (k + 1))).1
          (St.rval (pfx a (k + 1)) (a (k + 1)) (cl (k + 1))).2) := rfl
    rw [hT] at hx
    simp only [JVTreeX.evals, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | hx
    · rcases mem_evals_combTreeKR St a cl k x hx with h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨j, by omega, h⟩)
      · exact Or.inr (Or.inr ⟨j, by omega, h⟩)
    · exact Or.inr (Or.inl ⟨k, by omega, hx.trans Prod.mk.eta⟩)
    · exact Or.inr (Or.inr ⟨k, by omega, hx⟩)

/-- The comb tree over a representation at level `k + 1` has size `2 (k + 1) - 1`. -/
alias size_combTreeKR' := SymPlGH.Evaluation.Odd.Record.PhaseComp.size_combTreeKR

/-- **A join of the comb over a representation is the value of a node with a bounded number of
members** (Section 15): from the invariant and the facts of the join at its level `ℓ`, the rank of
its corner projection, the bound of
its family, the budget of its static keys and of the identity, the entries of its candidate keys, hatted passage
coefficients and derived keys on its family, its vectors, the entries of its labels and the numbers of its static
keys and of the flagged members of its two levels. -/
theorem nodeCount_of_joinR {G : List (Fin V.pieces) → Prop} {St : ElemStaticR C ρ Rch Cl d}
    {a : ℕ → Fin V.pieces} {cl : ℕ → Cl} {Dn : ∀ k, C.NMor [] (pfx a k)} {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    {k : ℕ} {v₁ v : NodeVal L.K × CombExt.CombE L.K}
    (hinv : ElemInvR G St a cl Dn xs (k + 2) v) (hfacts : NodeFactsR St a cl Dn xs k v₁ v)
    {dmax Kf Ko eK eV cv cr cS kS cn kn cρ kρ N ℓ : ℕ} (hdmax : ∀ x, R.letterDim x ≤ dmax)
    (hℓ : (ρ.wm.w (pfx a (k + 2))).length ≤ ℓ) (hℓ2 : ℓ ≤ 2 * (ρ.wm.w (pfx a (k + 2))).length) (hN : ℓ ≤ N)
    (hrank : (ρ.cor (pfx a (k + 2)) (Dn (k + 2)).1).rank ≤ cρ * (N + 1) ^ kρ)
    (hfb : FamBounded Kf ℓ (ρ.labelFamily (pfx a (k + 2)) (Dn (k + 2)).1 v.1.2.2))
    (h1 : OpBounded Ko ℓ (1 : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 2))))
      (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 2)))) L.K))
    (hops : ∀ X ∈ St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2)), OpBounded Ko ℓ X)
    (hcand : ∀ (e : ℕ) (g : Fin d), KeyEntries (eK * (ℓ + 1) ^ 3)
      (ρ.labelFamily (pfx a (k + 2)) (Dn (k + 2)).1 v.1.2.2)
      (mkey R (ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs)
        (elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1) e) (xs (a (k + 1)) g)))))
    (hPi : ∀ (a' : Fin V.pieces) (k' g : Fin d), KeyEntries (eK * (ℓ + 1) ^ 3)
      (ρ.labelFamily (pfx a (k + 2)) (Dn (k + 2)).1 v.1.2.2)
      (hatKey R laws (ρ.wm.w (pfx a (k + 2))) (St.Pi (pfx a (k + 2)) a' k' g)))
    (hder : ∀ (c : ℕ) (a' : Fin V.pieces) (k' g : Fin d), KeyEntries (eK * (ℓ + 1) ^ 3)
      (ρ.labelFamily (pfx a (k + 2)) (Dn (k + 2)).1 v.1.2.2)
      (mkey R (ρ.rep (pfx a (k + 2)) (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs)
        (elemOne a (fun j => (Dn j).1)) v.2.2.2 (k + 2) c)) *
        hatKey R laws (ρ.wm.w (pfx a (k + 2))) (St.Pi (pfx a (k + 2)) a' k' g)))
    (hvec : ∀ u ∈ St.vops (pfx a (k + 2)) (clsPfx cl a (k + 2)), ∀ j p q, (recPres L).bitEncoding.size
      ((R.adj (ρ.labelFamily (pfx a (k + 2)) (Dn (k + 2)).1 v.1.2.2 j) * u) p q) ≤ eV * (ℓ + 1) ^ 3)
    (hcv : (St.vops (pfx a (k + 2)) (clsPfx cl a (k + 2))).length ≤ cv)
    (hlab : ∀ ℓ' ∈ v.1.2.2, ∀ p ∈ ℓ', p.1 ≤ cr ∧ p.2 ≤ cr)
    (hSlen : (St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).length ≤ cS * (ℓ + 1) ^ kS)
    (hn₁ : CChain.nAt v₁.2.2.2 (k + 1) ≤ cn * (ℓ + 1) ^ kn) (hn : CChain.nAt v.2.2.2 (k + 2) ≤ cn * (ℓ + 1) ^ kn) :
    NodeCount R (entryConst L R dmax (8 * Kf) (8 * Ko) + eK)
      (cS + 1 + cn * d + V.pieces * d * d + cn * (V.pieces * d * d)) (kS + kn) eV cv cr (c₀ * cρ) kρ N v.1 := by
  obtain ⟨-, -, -, labs, Cs, n', -, hlabs, hcorner, hv, -⟩ := hinv
  obtain ⟨ℓ₂, -, -, -, hli, -, -, -, n₁, n, hn₁eq, hneq, htab⟩ := hfacts
  have hlv : v.1.2.2 = labs := congrArg (fun x => x.2.2) hv
  have hvt : v.1.2.1 = vTab R (ρ.labelFamily (pfx a (k + 2)) (Dn (k + 2)).1 labs)
      (St.vops (pfx a (k + 2)) (clsPfx cl a (k + 2))) := congrArg (fun x => x.2.1) hv
  rw [← hlv] at hvt hcorner hlabs
  have hcount : v.1.2.2.length ≤ c₀ * cρ * (N + 1) ^ kρ := by
    have h := card_le_mul_rank (ρ.cor (pfx a (k + 2)) (Dn (k + 2)).1)
      (ρ.labelFamily (pfx a (k + 2)) (Dn (k + 2)).1 v.1.2.2) hli fun s => (hcorner.1 s).2
    have hc : Fintype.card (R.Reg × Unit) = c₀ := by simp
    rw [hc] at h
    calc v.1.2.2.length ≤ c₀ * (ρ.cor (pfx a (k + 2)) (Dn (k + 2)).1).rank := h
      _ ≤ c₀ * (cρ * (N + 1) ^ kρ) := Nat.mul_le_mul_left _ hrank
      _ = c₀ * cρ * (N + 1) ^ kρ := by ring
  have hm : ∀ X, OpBounded Ko ℓ X →
      KeyEntries ((entryConst L R dmax (8 * Kf) (8 * Ko) + eK) * (ℓ + 1) ^ 3)
        (ρ.labelFamily (pfx a (k + 2)) (Dn (k + 2)).1 v.1.2.2) (mkey R X) := fun X hX =>
    (keyEntries_mkey_of_le hdmax hℓ hℓ2 _ hfb hX).mono (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have hle : eK * (ℓ + 1) ^ 3 ≤ (entryConst L R dmax (8 * Kf) (8 * Ko) + eK) * (ℓ + 1) ^ 3 :=
    Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  refine ⟨ρ.wm.w (pfx a (k + 2)), ℓ, v.1.2.2.length, ρ.labelFamily (pfx a (k + 2)) (Dn (k + 2)).1 v.1.2.2, _,
    St.vops (pfx a (k + 2)) (clsPfx cl a (k + 2)), hN, hcount, htab, hvt, rfl, fun K hK => ?_, ?_, hvec, hcv,
    fun ℓ' hℓ' => ⟨(hlabs ℓ' hℓ').trans_le (hℓ.trans hN), hlab ℓ' hℓ'⟩⟩
  · -- the entries of the keys
    rcases mem_nodeList hK with hS' | h1' | hC' | ⟨a', k', g, rfl⟩ | ⟨c, a', k', g, rfl⟩ | hL
    · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hS'
      exact hm X (hops X hX)
    · rw [h1', ← mkey_one]
      exact hm 1 h1
    · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hC'
      unfold CombExt.candList at hX
      obtain ⟨e, -, hX⟩ := List.mem_flatMap.mp hX
      obtain ⟨g, -, rfl⟩ := List.mem_map.mp hX
      exact (hcand e g).mono hle
    · exact (hPi a' k' g).mono hle
    · exact (hder c a' k' g).mono hle
    · simp at hL
  · -- the number of keys
    refine (length_nodeList_candList (mkey R) _ _ _ _).trans_le ?_
    have hq : 1 ≤ (ℓ + 1) ^ kn := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hq' : 1 ≤ (ℓ + 1) ^ kS := Nat.one_le_pow _ _ (Nat.succ_pos _)
    rw [hn₁eq, hneq]
    calc (St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).length + 1 + CChain.nAt v₁.2.2.2 (k + 1) * d +
          V.pieces * d * d + CChain.nAt v.2.2.2 (k + 2) * (V.pieces * d * d)
        ≤ cS * (ℓ + 1) ^ kS * (ℓ + 1) ^ kn + 1 * ((ℓ + 1) ^ kS * (ℓ + 1) ^ kn) +
            cn * (ℓ + 1) ^ kn * (ℓ + 1) ^ kS * d + V.pieces * d * d * ((ℓ + 1) ^ kS * (ℓ + 1) ^ kn) +
            cn * (ℓ + 1) ^ kn * (ℓ + 1) ^ kS * (V.pieces * d * d) := by
          have hQ : 1 ≤ (ℓ + 1) ^ kS * (ℓ + 1) ^ kn := Nat.mul_le_mul hq' hq
          have t1 : (St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).length ≤ cS * (ℓ + 1) ^ kS * (ℓ + 1) ^ kn :=
            hSlen.trans (Nat.le_mul_of_pos_right _ hq)
          have t2 : 1 ≤ 1 * ((ℓ + 1) ^ kS * (ℓ + 1) ^ kn) := by rw [one_mul]; exact hQ
          have t3 : CChain.nAt v₁.2.2.2 (k + 1) * d ≤ cn * (ℓ + 1) ^ kn * (ℓ + 1) ^ kS * d :=
            Nat.mul_le_mul_right _ (hn₁.trans (Nat.le_mul_of_pos_right _ hq'))
          have t4 : V.pieces * d * d ≤ V.pieces * d * d * ((ℓ + 1) ^ kS * (ℓ + 1) ^ kn) :=
            Nat.le_mul_of_pos_right _ hQ
          have t5 : CChain.nAt v.2.2.2 (k + 2) * (V.pieces * d * d) ≤
              cn * (ℓ + 1) ^ kn * (ℓ + 1) ^ kS * (V.pieces * d * d) :=
            Nat.mul_le_mul_right _ (hn.trans (Nat.le_mul_of_pos_right _ hq'))
          exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t1 t2) t3) t4) t5
      _ = (cS + 1 + cn * d + V.pieces * d * d + cn * (V.pieces * d * d)) * (ℓ + 1) ^ (kS + kn) := by ring

/-- **The flagged members of a join of the comb over a representation** are at most the square of `|R|` times the
rank of its corner projection. -/
theorem flags_combTreeKR {G : List (Fin V.pieces) → Prop} {letCut : List (Fin V.pieces) → R.Reg → L.K}
    (hd : 0 < d) {St : ElemStaticR C ρ Rch Cl d} {a : ℕ → Fin V.pieces} {cl : ℕ → Cl}
    {Dn : ∀ k, C.NMor [] (pfx a k)} {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    (Λ : ElemLawsR G letCut St a cl Dn xs) (j : ℕ) :
    CChain.nAt ((combTreeKR St a cl (j + 2)).eval R.conj c₀
        (CombExt.combX (recPres L) R.conj c₀ d V.pieces)).2.2.2 (j + 2) ≤
      (c₀ * (ρ.cor (pfx a (j + 2)) (Dn (j + 2)).1).rank) * (c₀ * (ρ.cor (pfx a (j + 2)) (Dn (j + 2)).1).rank) := by
  obtain ⟨-, -, -, labs, Cs, n', -, -, hcorner, hv, -⟩ := elemInvR_combTreeKR Λ hd (j + 1)
  obtain ⟨ℓ₂, -, -, -, hli, -, -, hflag, -⟩ := nodeFactsR_combTreeKR Λ hd j
  have hlv := congrArg (fun x => x.2.2) hv
  simp only at hlv
  rw [hlv] at hli hflag
  have h := card_le_mul_rank (ρ.cor (pfx a (j + 2)) (Dn (j + 2)).1) (ρ.labelFamily (pfx a (j + 2)) (Dn (j + 2)).1 labs)
    hli fun s => (hcorner.1 s).2
  have hc : Fintype.card (R.Reg × Unit) = c₀ := by simp
  rw [hc] at h
  exact hflag.trans (Nat.mul_le_mul h h)

/-- **The entries of the labels of the comb over a representation** are at most `cr` when those of the letters are:
every label of a join is a label of the prefix followed by a label of the letter. -/
theorem labels_combTreeKR {G : List (Fin V.pieces) → Prop} {letCut : List (Fin V.pieces) → R.Reg → L.K}
    {St : ElemStaticR C ρ Rch Cl d} {a : ℕ → Fin V.pieces} {cl : ℕ → Cl} {Dn : ∀ k, C.NMor [] (pfx a k)}
    {xs : (b : Fin V.pieces) → ℕ → A.St [b]} (Λ : ElemLawsR G letCut St a cl Dn xs) (hd : 0 < d) {cr : ℕ}
    (hf : ∀ ℓ ∈ (St.fval (a 0) (cl 0)).1.2.2, ∀ p ∈ ℓ, p.1 ≤ cr ∧ p.2 ≤ cr)
    (hr : ∀ (A' : List (Fin V.pieces)) (b : Fin V.pieces) (c : Cl), ∀ ℓ ∈ (St.rval A' b c).1.2.2, ∀ p ∈ ℓ,
      p.1 ≤ cr ∧ p.2 ≤ cr) :
    ∀ k, ∀ ℓ ∈ ((combTreeKR St a cl (k + 1)).eval R.conj c₀
      (CombExt.combX (recPres L) R.conj c₀ d V.pieces)).1.2.2, ∀ p ∈ ℓ, p.1 ≤ cr ∧ p.2 ≤ cr
  | 0 => hf
  | k + 1 => by
    obtain ⟨ℓ₂, -, -, hl₂, -, -, hcat, -⟩ := nodeFactsR_combTreeKR Λ hd k
    intro ℓ hℓ p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := hcat ℓ hℓ
    rcases List.mem_append.mp hp with hp | hp
    · exact labels_combTreeKR Λ hd hf hr k x hx p hp
    · exact hr _ _ _ y (hl₂ ▸ hy) p hp

/-- The value of the comb over a representation over the prefix of `k` letters. -/
abbrev combEvalR (St : ElemStaticR C ρ Rch Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (k : ℕ) :
    NodeVal (recPres L).K × (CombExt.combX (recPres L) R.conj c₀ d V.pieces).E :=
  (combTreeKR St a cl k).eval R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces)

/-- **The bounds of the data of a comb over a representation** (Theorem 15.20), at the levels `ρ.level` of the prefixes:
the families of the joins within the family budget `Kf`, the ranks of
their corner projections at most `cρ (ℓ + 1)^kρ`, the static keys within the cubic budget `Ko` with polynomially many
static keys, the candidate keys, hatted passage coefficients and derived keys with entries `O((ℓ + 1)³)` on the
families, the vectors with pairings `O((ℓ + 1)³)` and at most `cv` of them, the entries of the labels of the letters
at most `cr`, the first letter with at most `cf` flagged members, the values of the letters of size at most `c₁`, and
the static data of the combs within polynomial bounds. -/
structure CombBoundsR (St : ElemStaticR C ρ Rch Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl)
    (Dn : ∀ k, C.NMor [] (pfx a k)) (xs : (b : Fin V.pieces) → ℕ → A.St [b])
    (Kf cρ kρ Ko eK eV cv cr cS kS cf c₁ cS' kS' Kl : ℕ) : Prop where
  fam : ∀ k, FamBounded Kf (ρ.level (pfx a (k + 2)))
    (ρ.labelFamily (pfx a (k + 2)) (Dn (k + 2)).1 (combEvalR St a cl (k + 2)).1.2.2)
  rank : ∀ k, (ρ.cor (pfx a (k + 2)) (Dn (k + 2)).1).rank ≤ cρ * (ρ.level (pfx a (k + 2)) + 1) ^ kρ
  ops : ∀ k, ∀ Y ∈ St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2)), OpBounded Ko (ρ.level (pfx a (k + 2))) Y
  opsLen : ∀ k, (St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).length ≤
    cS * (ρ.level (pfx a (k + 2)) + 1) ^ kS
  cand : ∀ k (e : ℕ) (g : Fin d), KeyEntries (eK * (ρ.level (pfx a (k + 2)) + 1) ^ 3)
    (ρ.labelFamily (pfx a (k + 2)) (Dn (k + 2)).1 (combEvalR St a cl (k + 2)).1.2.2)
    (mkey R (ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs)
      (elemOne a (fun j => (Dn j).1)) (combEvalR St a cl (k + 1)).2.2.2 (k + 1) e) (xs (a (k + 1)) g))))
  pi : ∀ k (a' : Fin V.pieces) (k' g : Fin d), KeyEntries (eK * (ρ.level (pfx a (k + 2)) + 1) ^ 3)
    (ρ.labelFamily (pfx a (k + 2)) (Dn (k + 2)).1 (combEvalR St a cl (k + 2)).1.2.2)
    (hatKey R laws (ρ.wm.w (pfx a (k + 2))) (St.Pi (pfx a (k + 2)) a' k' g))
  der : ∀ k (c : ℕ) (a' : Fin V.pieces) (k' g : Fin d), KeyEntries (eK * (ρ.level (pfx a (k + 2)) + 1) ^ 3)
    (ρ.labelFamily (pfx a (k + 2)) (Dn (k + 2)).1 (combEvalR St a cl (k + 2)).1.2.2)
    (mkey R (ρ.rep (pfx a (k + 2)) (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs)
      (elemOne a (fun j => (Dn j).1)) (combEvalR St a cl (k + 2)).2.2.2 (k + 2) c)) *
      hatKey R laws (ρ.wm.w (pfx a (k + 2))) (St.Pi (pfx a (k + 2)) a' k' g))
  vec : ∀ k, ∀ u ∈ St.vops (pfx a (k + 2)) (clsPfx cl a (k + 2)), ∀ j p q, (recPres L).bitEncoding.size
    ((R.adj (ρ.labelFamily (pfx a (k + 2)) (Dn (k + 2)).1 (combEvalR St a cl (k + 2)).1.2.2 j) * u) p q) ≤
      eV * (ρ.level (pfx a (k + 2)) + 1) ^ 3
  vopsLen : ∀ k, (St.vops (pfx a (k + 2)) (clsPfx cl a (k + 2))).length ≤ cv
  fvalLab : ∀ ℓ ∈ (St.fval (a 0) (cl 0)).1.2.2, ∀ p ∈ ℓ, p.1 ≤ cr ∧ p.2 ≤ cr
  rvalLab : ∀ (A' : List (Fin V.pieces)) (b : Fin V.pieces) (c : Cl), ∀ ℓ ∈ (St.rval A' b c).1.2.2, ∀ p ∈ ℓ,
    p.1 ≤ cr ∧ p.2 ≤ cr
  fvalFlags : CChain.nAt (St.fval (a 0) (cl 0)).2.2.2 1 ≤ cf
  fvalSize : (valXBits (recPres L) (CombExt.combX (recPres L) R.conj c₀ d V.pieces)).size (St.fval (a 0) (cl 0)) ≤ c₁
  rvalSize : ∀ (A' : List (Fin V.pieces)) (b : Fin V.pieces) (c : Cl),
    (valXBits (recPres L) (CombExt.combX (recPres L) R.conj c₀ d V.pieces)).size (St.rval A' b c) ≤ c₁
  static : ∀ k N, ρ.level (pfx a (k + 1)) ≤ N → k + 1 ≤ N →
    CombExt.StaticOK (recPres L) R.conj c₀ d V.pieces (cS' * (N + 1) ^ kS') (Kl * (N + 1) ^ Kl)
      (combTreeKR St a cl (k + 1))

/-- **The cap of the fold of the comb over a representation** (Section 15): for one constant `K`, every value of
the fold of the comb over a prefix of at most `N` letters of level at most `N` has encoded size at most
`K (N + 1)^K`, for every comb with the element laws and the bounds of its data
(`CombBoundsR`). -/
theorem exists_combTreeKR_cap {dmax : ℕ} (hdmax : ∀ x, R.letterDim x ≤ dmax) (hd : 0 < d)
    (hwm : ∀ b : Fin V.pieces, 1 ≤ (ρ.wm.w [b]).length)
    (Kf cρ kρ Ko eK eV cv cr cS kS cf c₁ cS' kS' Kl : ℕ) :
    ∃ K : ℕ, ∀ {G : List (Fin V.pieces) → Prop} {letCut : List (Fin V.pieces) → R.Reg → L.K}
      (St : ElemStaticR C ρ Rch Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (Dn : ∀ k, C.NMor [] (pfx a k))
      (xs : (b : Fin V.pieces) → ℕ → A.St [b]), ElemLawsR G letCut St a cl Dn xs →
      CombBoundsR St a cl Dn xs Kf cρ kρ Ko eK eV cv cr cS kS cf c₁ cS' kS' Kl →
      ∀ N k, ρ.level (pfx a (k + 1)) ≤ N → k + 1 ≤ N →
        ∀ x ∈ (combTreeKR St a cl (k + 1)).evals R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces),
          (valXBits (recPres L) (CombExt.combX (recPres L) R.conj c₀ d V.pieces)).size x ≤ K * (N + 1) ^ K := by
  classical
  obtain ⟨K₁, hK₁⟩ := exists_opBounded_one (L := L)
  obtain ⟨nA, hnA⟩ : ∃ nA : ℕ, nA = c₀ * cρ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := combX_capCount R (entryConst L R dmax (8 * Kf) (8 * (Ko + K₁)) + eK)
    (cS + 1 + (nA * nA + cf) * d + V.pieces * d * d + (nA * nA + cf) * (V.pieces * d * d))
    (kS + 2 * kρ) eV cv cr nA kρ cS' kS' Kl c₁ R.conj R.conj c₀ c₀ d V.pieces
  refine ⟨K, fun {G letCut} St a cl Dn xs Λ hB N k hkw hk x hx => hK N (combTreeKR St a cl (k + 1)) ?_
    (hB.static k N hkw hk) ?_ x hx⟩
  · have := size_combTreeKR' St a cl k
    omega
  intro y hy
  rcases mem_evals_combTreeKR St a cl k y hy with rfl | ⟨j, -, rfl⟩ | ⟨j, hj, rfl⟩
  · exact Or.inr hB.fvalSize
  · exact Or.inr (hB.rvalSize _ _ _)
  -- a join of the comb
  have hlev : ∀ i, i ≤ k + 1 → ρ.level (pfx a i) ≤ N := fun i hi =>
    (ElemRep.level_pfx_le a hi).trans hkw
  have hflag : ∀ i, i + 1 ≤ k → CChain.nAt (combEvalR St a cl (i + 2)).2.2.2 (i + 2) ≤
      nA * nA * (ρ.level (pfx a (i + 2)) + 1) ^ (2 * kρ) := fun i _ => by
    refine (flags_combTreeKR hd Λ i).trans ?_
    have hr := hB.rank i
    calc c₀ * (ρ.cor (pfx a (i + 2)) (Dn (i + 2)).1).rank * (c₀ * (ρ.cor (pfx a (i + 2)) (Dn (i + 2)).1).rank)
        ≤ c₀ * (cρ * (ρ.level (pfx a (i + 2)) + 1) ^ kρ) *
            (c₀ * (cρ * (ρ.level (pfx a (i + 2)) + 1) ^ kρ)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) (Nat.mul_le_mul_left _ hr)
      _ = nA * nA * (ρ.level (pfx a (i + 2)) + 1) ^ (2 * kρ) := by rw [hnA]; ring
  have hq : ∀ i, 1 ≤ (i + 1) ^ (2 * kρ) := fun i => Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hinv := elemInvR_combTreeKR Λ hd (j + 1)
  have hfacts := nodeFactsR_combTreeKR Λ hd j
  have hNj : ρ.level (pfx a (j + 2)) ≤ N := hlev (j + 2) (by omega)
  have hrank : (ρ.cor (pfx a (j + 2)) (Dn (j + 2)).1).rank ≤ cρ * (N + 1) ^ kρ :=
    (hB.rank j).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have h := nodeCount_of_joinR hinv hfacts (Kf := Kf) (Ko := Ko + K₁) (eK := eK) (eV := eV) (cv := cv) (cr := cr)
    (cS := cS) (kS := kS) (cn := nA * nA + cf) (kn := 2 * kρ) (cρ := cρ) (kρ := kρ) (N := N) hdmax
    (ElemRep.length_wm_le_level _) (ElemRep.level_le_two_mul hwm _) hNj hrank
    (hB.fam j) ((hK₁ _ _).mono (by omega)) (fun Y hY => (hB.ops j Y hY).mono (by omega)) (hB.cand j)
    (hB.pi j) (hB.der j) (hB.vec j) (hB.vopsLen j) (labels_combTreeKR Λ hd hB.fvalLab hB.rvalLab (j + 1))
    (hB.opsLen j) ?_ ?_
  · rw [← hnA] at h
    exact Or.inl h
  · -- the flagged members of the prefix
    rcases j with _ | j
    · calc CChain.nAt (St.fval (a 0) (cl 0)).2.2.2 1 ≤ cf := hB.fvalFlags
        _ ≤ (nA * nA + cf) * 1 := by omega
        _ ≤ (nA * nA + cf) * (ρ.level (pfx a (0 + 2)) + 1) ^ (2 * kρ) := Nat.mul_le_mul_left _ (hq _)
    · calc _ ≤ nA * nA * (ρ.level (pfx a (j + 2)) + 1) ^ (2 * kρ) := hflag j (by omega)
        _ ≤ (nA * nA + cf) * (ρ.level (pfx a (j + 1 + 2)) + 1) ^ (2 * kρ) :=
          Nat.mul_le_mul (Nat.le_add_right _ _)
            (Nat.pow_le_pow_left (Nat.succ_le_succ (ElemRep.level_pfx_le a (by omega))) _)
  · -- the flagged members of the join
    calc _ ≤ nA * nA * (ρ.level (pfx a (j + 2)) + 1) ^ (2 * kρ) := hflag j (by omega)
      _ ≤ (nA * nA + cf) * (ρ.level (pfx a (j + 2)) + 1) ^ (2 * kρ) :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
