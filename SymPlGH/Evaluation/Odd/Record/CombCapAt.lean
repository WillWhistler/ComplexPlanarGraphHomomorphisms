module

public import SymPlGH.Evaluation.Odd.Record.CountCapAt
public import SymPlGH.Evaluation.Odd.Record.ElemCombStepAt
public import SymPlGH.Evaluation.Odd.Record.CombCap

@[expose] public section

attribute [local simp] Function.swap

/-!
# The values of the comb at a member of a family within the cap

Theorem 15.20 and Lemma 15.24 with its proof (all resulting bit lengths are polynomial).

The values of the fold of the comb over the prefixes of a word read at the member `i₀`
(`PhaseFamily.mem_evals_combTreeK`) are the value of the first letter, the values of the right letters, and the values
of the joins. A join is the value of a node with a bounded number of members (`PhaseWire.nodeCount_of_join`, a
`Height.NodeCount`): its tables are those of its linearly independent corner family at the keys of the join
(`PhaseWire.NodeFacts`); the members are at most
`|R| 2^{|C|} dim(e R) (N + 1)^{d |C|}`, the corner projection having polynomial rank (`PhaseComp.famCount_le_of_node`);
the static keys and the identity are operators of the cubic budget, and the candidate keys, the hatted passage
coefficients and the derived keys have entries of size `O((ℓ + 1)³)` on the family. With these bounds for every join
(`PhaseWire.CombBoundsAt`), every value of the comb has encoded size at most `K (N + 1)^K`
(`PhaseWire.exists_combTreeK_capAt`). At a node the member does not reach the family of the join is empty
(`PhaseWire.isEmpty_labels_of_trm_none`).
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

namespace PhaseFamily

variable {V : VerShared R laws} {A : PhaseAction V} {F : PhaseFamily A} {i₀ : F.ι} {Cl : Type}
  [Fintype Cl] [DecidableEq Cl] {d : ℕ}

/-- **The values of the fold of a comb**: the value of the first letter, the value of a right letter, or the value of
a join. -/
theorem mem_evals_combTreeK (St : F.ElemStatic i₀ Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) :
    ∀ (k : ℕ) (x : NodeVal (recPres L).K × (CombExt.combX (recPres L) R.conj c₀ d V.pieces).E),
      x ∈ (combTreeK St a cl (k + 1)).evals R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces) →
      x = St.fval (a 0) (cl 0) ∨
        (∃ j < k, x = St.rval (St.jOf (pfx a (j + 1))) (a (j + 1)) (cl (j + 1))) ∨
        ∃ j < k, x = (combTreeK St a cl (j + 2)).eval R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces)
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

end PhaseFamily

namespace PhaseWire

open VerificationData (length_nodeList_candList)
open VerShared (opCoords classAverageOp)
open _root_.SymPlGH.Evaluation.Odd.Record.Height (FamBounded OpBounded KeyEntries NodeCount entryConst keyEntries_mkey
  mem_nodeList exists_opBounded_one combX_capCount)

variable {V : VerShared R laws} {A : PhaseAction V} {Wa : PhaseWire A} {F : PhaseFamily A} {i₀ : F.ι}
  {Cl : Type} [Fintype Cl] [DecidableEq Cl] {d : ℕ}

/-- **A join of the comb is the value of a node with a bounded number of members** (Section 15): from the invariant
and the facts of the join, the bound of its family, the budget of its static keys (when the member reaches its node)
and of the identity at the length `k + 2` of its prefix, the entries of its candidate keys, hatted passage
coefficients and derived keys on its family, its vectors, the entries of its labels and the numbers of its static keys
and of the flagged members of its two levels. -/
theorem nodeCount_of_join {St : F.ElemStatic i₀ Cl d} {a : ℕ → Fin V.pieces} {cl : ℕ → Cl}
    {Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)} {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    (Λ : ElemLaws Wa St a cl Dn xs) {k : ℕ} {v₁ v : NodeVal L.K × CombExt.CombE L.K}
    (hinv : ElemInv Wa St a cl Dn xs (k + 2) v) (hfacts : NodeFacts Wa St a cl Dn xs k v₁ v)
    {d' dmax Kf Ko eK eV cv cr cS kS cn kn N : ℕ} (hd' : ∀ x, V.spin x ≤ d') (hdmax : ∀ x, R.letterDim x ≤ dmax)
    (hN : k + 2 ≤ N) (hfb : FamBounded Kf (k + 2) (PhaseComp.labelFamily (pfx a (k + 2)) (Dn (k + 2)) v.1.2.2))
    (h1 : OpBounded Ko (k + 2) (1 : Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 2)).map V.base))
      (R.Reg × WordIdx R.letterDim ((pfx a (k + 2)).map V.base)) L.K))
    (hops : (F.trm i₀ (pfx a (k + 2))).isSome → ∀ X ∈ St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2)),
      OpBounded Ko (k + 2) X)
    (hcand : ∀ (e : ℕ) (g : Fin d), KeyEntries (eK * (k + 2 + 1) ^ 3)
      (PhaseComp.labelFamily (pfx a (k + 2)) (Dn (k + 2)) v.1.2.2)
      (mkey R (Wa.sAct (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs)
        (PhaseComp.elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1) e) (xs (a (k + 1)) g)))))
    (hPi : ∀ (a' : Fin V.pieces) (k' g : Fin d), KeyEntries (eK * (k + 2 + 1) ^ 3)
      (PhaseComp.labelFamily (pfx a (k + 2)) (Dn (k + 2)) v.1.2.2)
      (hatKey R laws ((pfx a (k + 2)).map V.base) (St.Pi (pfx a (k + 2)) a' k' g)))
    (hder : ∀ (c : ℕ) (a' : Fin V.pieces) (k' g : Fin d), KeyEntries (eK * (k + 2 + 1) ^ 3)
      (PhaseComp.labelFamily (pfx a (k + 2)) (Dn (k + 2)) v.1.2.2)
      (mkey R (Wa.sAct (pfx a (k + 2)) (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs)
        (PhaseComp.elemOne a (fun j => (Dn j).1)) v.2.2.2 (k + 2) c)) *
        hatKey R laws ((pfx a (k + 2)).map V.base) (St.Pi (pfx a (k + 2)) a' k' g)))
    (hvec : ∀ u ∈ St.vops (pfx a (k + 2)) (clsPfx cl a (k + 2)), ∀ j p q, (recPres L).bitEncoding.size
      ((R.adj (PhaseComp.labelFamily (pfx a (k + 2)) (Dn (k + 2)) v.1.2.2 j) * u) p q) ≤ eV * (k + 2 + 1) ^ 3)
    (hcv : (St.vops (pfx a (k + 2)) (clsPfx cl a (k + 2))).length ≤ cv)
    (hlab : ∀ ℓ ∈ v.1.2.2, ∀ p ∈ ℓ, p.1 ≤ cr ∧ p.2 ≤ cr)
    (hSlen : (St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).length ≤ cS * (k + 3) ^ kS)
    (hn₁ : CChain.nAt v₁.2.2.2 (k + 1) ≤ cn * (k + 3) ^ kn) (hn : CChain.nAt v.2.2.2 (k + 2) ≤ cn * (k + 3) ^ kn) :
    NodeCount R (entryConst L R dmax Kf Ko + eK) (cS + 1 + cn * d + V.pieces * d * d + cn * (V.pieces * d * d))
      (kS + kn) eV cv cr (c₀ * (2 ^ Fintype.card Cl * (R.leftMul (F.F i₀).comp).rank)) (d' * Fintype.card Cl) N
      v.1 := by
  obtain ⟨-, -, -, labs, Cs, n', -, hlabs, hcorner, hv, -⟩ := hinv
  obtain ⟨D₂, ℓ₂, -, -, -, -, hli, -, -, -, n₁, n, hn₁eq, hneq, htab⟩ := hfacts
  have hlv : v.1.2.2 = labs := congrArg (fun x => x.2.2) hv
  have hvt : v.1.2.1 = vTab R (PhaseComp.labelFamily (pfx a (k + 2)) (Dn (k + 2)) labs)
      (St.vops (pfx a (k + 2)) (clsPfx cl a (k + 2))) := congrArg (fun x => x.2.1) hv
  rw [← hlv] at hvt hcorner hlabs
  have hlen : (pfx a (k + 2)).length = k + 2 := length_pfx a (k + 2)
  have hw : ((pfx a (k + 2)).map V.base).length = k + 2 := by rw [List.length_map, hlen]
  have hcount := PhaseComp.famCount_le_of_node Λ.hA (Λ.hAL i₀) Cl hd' N (pfx a (k + 2)) (Λ.liveP (k + 2))
    (clsPfx cl a (k + 2)) (Dn (k + 2)) _ _ (by rw [hlen]; exact hN) (clsPfx_refines cl a Λ.hcl (k + 2))
    (Λ.hD (k + 2)) hcorner hli
  have hm : ∀ X, OpBounded Ko (k + 2) X →
      KeyEntries ((entryConst L R dmax Kf Ko + eK) * (k + 2 + 1) ^ 3)
        (PhaseComp.labelFamily (pfx a (k + 2)) (Dn (k + 2)) v.1.2.2) (mkey R X) := fun X hX =>
    (keyEntries_mkey hdmax hw _ hfb hX).mono (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have hle : eK * (k + 2 + 1) ^ 3 ≤ (entryConst L R dmax Kf Ko + eK) * (k + 2 + 1) ^ 3 :=
    Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  refine ⟨(pfx a (k + 2)).map V.base, k + 2, v.1.2.2.length,
    PhaseComp.labelFamily (pfx a (k + 2)) (Dn (k + 2)) v.1.2.2, _,
    St.vops (pfx a (k + 2)) (clsPfx cl a (k + 2)), hN, hcount, htab, hvt, rfl, fun K hK => ?_, ?_, hvec, hcv,
    fun ℓ hℓ => ⟨(hlabs ℓ hℓ).trans_le (by omega), hlab ℓ hℓ⟩⟩
  · -- the entries of the keys
    rcases mem_nodeList hK with hS' | h1' | hC' | ⟨a', k', g, rfl⟩ | ⟨c, a', k', g, rfl⟩ | hL
    · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hS'
      cases hs : F.trm i₀ (pfx a (k + 2)) with
      | none =>
        -- a node the member does not reach: its family vanishes, and being independent it is empty
        have h0 := PhaseComp.stateMat_eq_zero_of_readers Λ.hA (Dn (k + 2)) (Λ.hF.trm_none i₀ _ hs)
        exact fun j _ _ _ => absurd (by simp only [PhaseComp.labelFamily, h0, Matrix.zero_mul]) (hli.ne_zero j)
      | some j => exact hm X (hops (by rw [hs]; rfl) X hX)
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
    have hq : 1 ≤ (k + 2 + 1) ^ kn := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hq' : 1 ≤ (k + 2 + 1) ^ kS := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have e3 : k + 3 = k + 2 + 1 := rfl
    rw [e3] at hSlen hn₁ hn
    rw [hn₁eq, hneq]
    calc (St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).length + 1 + CChain.nAt v₁.2.2.2 (k + 1) * d +
          V.pieces * d * d + CChain.nAt v.2.2.2 (k + 2) * (V.pieces * d * d)
        ≤ cS * (k + 2 + 1) ^ kS * (k + 2 + 1) ^ kn + 1 * ((k + 2 + 1) ^ kS * (k + 2 + 1) ^ kn) +
            cn * (k + 2 + 1) ^ kn * (k + 2 + 1) ^ kS * d +
            V.pieces * d * d * ((k + 2 + 1) ^ kS * (k + 2 + 1) ^ kn) +
            cn * (k + 2 + 1) ^ kn * (k + 2 + 1) ^ kS * (V.pieces * d * d) := by
          have hQ : 1 ≤ (k + 2 + 1) ^ kS * (k + 2 + 1) ^ kn := Nat.mul_le_mul hq' hq
          have t1 : (St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).length ≤
              cS * (k + 2 + 1) ^ kS * (k + 2 + 1) ^ kn := hSlen.trans (Nat.le_mul_of_pos_right _ hq)
          have t2 : 1 ≤ 1 * ((k + 2 + 1) ^ kS * (k + 2 + 1) ^ kn) := by rw [one_mul]; exact hQ
          have t3 : CChain.nAt v₁.2.2.2 (k + 1) * d ≤ cn * (k + 2 + 1) ^ kn * (k + 2 + 1) ^ kS * d :=
            Nat.mul_le_mul_right _ (hn₁.trans (Nat.le_mul_of_pos_right _ hq'))
          have t4 : V.pieces * d * d ≤ V.pieces * d * d * ((k + 2 + 1) ^ kS * (k + 2 + 1) ^ kn) :=
            Nat.le_mul_of_pos_right _ hQ
          have t5 : CChain.nAt v.2.2.2 (k + 2) * (V.pieces * d * d) ≤
              cn * (k + 2 + 1) ^ kn * (k + 2 + 1) ^ kS * (V.pieces * d * d) :=
            Nat.mul_le_mul_right _ (hn.trans (Nat.le_mul_of_pos_right _ hq'))
          exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t1 t2) t3) t4) t5
      _ = (cS + 1 + cn * d + V.pieces * d * d + cn * (V.pieces * d * d)) * (k + 2 + 1) ^ (kS + kn) := by ring

/-- **The flagged members of a join of the comb** are at most the square of the bound of the members of a corner family
of a node of the length of its prefix. -/
theorem flags_combTreeK {d' : ℕ} (hd' : ∀ x, V.spin x ≤ d') (hd : 0 < d) {St : F.ElemStatic i₀ Cl d}
    {a : ℕ → Fin V.pieces} {cl : ℕ → Cl} {Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)} {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    (Λ : ElemLaws Wa St a cl Dn xs) (j : ℕ) :
    CChain.nAt ((PhaseFamily.combTreeK St a cl (j + 2)).eval R.conj c₀
        (CombExt.combX (recPres L) R.conj c₀ d V.pieces)).2.2.2 (j + 2) ≤
      (c₀ * (2 ^ Fintype.card Cl * (R.leftMul (F.F i₀).comp).rank)) *
        (c₀ * (2 ^ Fintype.card Cl * (R.leftMul (F.F i₀).comp).rank)) *
          (j + 3) ^ (2 * (d' * Fintype.card Cl)) := by
  obtain ⟨hinv, hfacts⟩ := elemInv_step Λ hd j _ (elemInv_combTreeK Λ hd j)
  obtain ⟨-, -, -, labs, Cs, n', -, -, hcorner, hv, -⟩ := hinv
  obtain ⟨D₂, ℓ₂, -, -, -, -, hli, -, -, hflag, -⟩ := hfacts
  have hlv := congrArg (fun x => x.2.2) hv
  simp only at hlv
  rw [hlv] at hli hflag
  have hcount := PhaseComp.famCount_le_of_node Λ.hA (Λ.hAL i₀) Cl hd' (j + 2) (pfx a (j + 2)) (Λ.liveP (j + 2))
    (clsPfx cl a (j + 2)) (Dn (j + 2)) _ _ (le_of_eq (length_pfx a (j + 2))) (clsPfx_refines cl a Λ.hcl (j + 2))
    (Λ.hD (j + 2)) hcorner hli
  refine hflag.trans ((Nat.mul_le_mul hcount hcount).trans (le_of_eq ?_))
  ring

/-- **The entries of the labels of the comb** are at most `cr` when those of the letters are: every label of a join is
a label of the prefix followed by a label of the letter. -/
theorem labels_combTreeK {St : F.ElemStatic i₀ Cl d} {a : ℕ → Fin V.pieces} {cl : ℕ → Cl}
    {Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)} {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    (Λ : ElemLaws Wa St a cl Dn xs) (hd : 0 < d) {cr : ℕ}
    (hf : ∀ ℓ ∈ (St.fval (a 0) (cl 0)).1.2.2, ∀ p ∈ ℓ, p.1 ≤ cr ∧ p.2 ≤ cr)
    (hr : ∀ (j : F.ι) (b : Fin V.pieces) (c : Cl), ∀ ℓ ∈ (St.rval j b c).1.2.2, ∀ p ∈ ℓ, p.1 ≤ cr ∧ p.2 ≤ cr) :
    ∀ k, ∀ ℓ ∈ ((PhaseFamily.combTreeK St a cl (k + 1)).eval R.conj c₀
      (CombExt.combX (recPres L) R.conj c₀ d V.pieces)).1.2.2, ∀ p ∈ ℓ, p.1 ≤ cr ∧ p.2 ≤ cr
  | 0 => hf
  | k + 1 => by
    obtain ⟨-, hfacts⟩ := elemInv_step Λ hd k _ (elemInv_combTreeK Λ hd k)
    obtain ⟨D₂, ℓ₂, -, -, -, hl₂, -, -, hcat, -⟩ := hfacts
    intro ℓ hℓ p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := hcat ℓ hℓ
    rcases List.mem_append.mp hp with hp | hp
    · exact labels_combTreeK Λ hd hf hr k x hx p hp
    · exact hr _ _ _ y (hl₂ ▸ hy) p hp

/-- The value of the comb over the prefix of `k` letters. -/
abbrev combEval (St : F.ElemStatic i₀ Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (k : ℕ) :
    NodeVal (recPres L).K × (CombExt.combX (recPres L) R.conj c₀ d V.pieces).E :=
  (PhaseFamily.combTreeK St a cl k).eval R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces)

/-- **At a node the member does not reach, the family of the comb is empty**: the corner projection of the node
vanishes, so do its members, and they are linearly independent (`NodeFacts`). -/
theorem isEmpty_labels_of_trm_none {St : F.ElemStatic i₀ Cl d} {a : ℕ → Fin V.pieces} {cl : ℕ → Cl}
    {Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)} {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    (Λ : ElemLaws Wa St a cl Dn xs) (hd : 0 < d) (k : ℕ) (hs : F.trm i₀ (pfx a (k + 2)) = none) :
    IsEmpty (Fin (combEval St a cl (k + 2)).1.2.2.length) := by
  obtain ⟨-, hfacts⟩ := elemInv_step Λ hd k _ (elemInv_combTreeK Λ hd k)
  obtain ⟨-, -, -, -, -, -, hli, -⟩ := hfacts
  have h0 := PhaseComp.stateMat_eq_zero_of_readers Λ.hA (Dn (k + 2)) (Λ.hF.trm_none i₀ _ hs)
  exact ⟨fun j => hli.ne_zero j (by simp only [PhaseComp.labelFamily, h0, Matrix.zero_mul])⟩

variable (Wa) in
/-- **The bounds of the data of a comb at a member** (Theorem 15.20): the families of the joins within the family budget
`Kf`, the static keys of the nodes the member reaches within the cubic budget `Ko`, polynomially many static keys, the
candidate keys, hatted passage coefficients and derived keys with entries `O((ℓ + 1)³)` on the families, the vectors
with pairings `O((ℓ + 1)³)` and at most `cv` of them, the entries of the labels of the letters at most `cr`, the first
letter with at most `cf` flagged members, the values of the letters of size at most `c₁`, and the static data of the
combs within polynomial bounds. At a node the member does not reach the family is empty, and the static keys have no
entries on it. -/
structure CombBoundsAt (St : F.ElemStatic i₀ Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl)
    (Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)) (xs : (b : Fin V.pieces) → ℕ → A.St [b])
    (Kf Ko eK eV cv cr cS kS cf c₁ cS' kS' Kl : ℕ) : Prop where
  fam : ∀ k, FamBounded Kf (k + 2) (PhaseComp.labelFamily (pfx a (k + 2)) (Dn (k + 2)) (combEval St a cl (k + 2)).1.2.2)
  ops : ∀ k, (F.trm i₀ (pfx a (k + 2))).isSome → ∀ Y ∈ St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2)),
    OpBounded Ko (k + 2) Y
  opsLen : ∀ k, (St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).length ≤ cS * (k + 3) ^ kS
  cand : ∀ k (e : ℕ) (g : Fin d), KeyEntries (eK * (k + 2 + 1) ^ 3)
    (PhaseComp.labelFamily (pfx a (k + 2)) (Dn (k + 2)) (combEval St a cl (k + 2)).1.2.2)
    (mkey R (Wa.sAct (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs)
      (PhaseComp.elemOne a (fun j => (Dn j).1)) (combEval St a cl (k + 1)).2.2.2 (k + 1) e) (xs (a (k + 1)) g))))
  pi : ∀ k (a' : Fin V.pieces) (k' g : Fin d), KeyEntries (eK * (k + 2 + 1) ^ 3)
    (PhaseComp.labelFamily (pfx a (k + 2)) (Dn (k + 2)) (combEval St a cl (k + 2)).1.2.2)
    (hatKey R laws ((pfx a (k + 2)).map V.base) (St.Pi (pfx a (k + 2)) a' k' g))
  der : ∀ k (c : ℕ) (a' : Fin V.pieces) (k' g : Fin d), KeyEntries (eK * (k + 2 + 1) ^ 3)
    (PhaseComp.labelFamily (pfx a (k + 2)) (Dn (k + 2)) (combEval St a cl (k + 2)).1.2.2)
    (mkey R (Wa.sAct (pfx a (k + 2)) (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs)
      (PhaseComp.elemOne a (fun j => (Dn j).1)) (combEval St a cl (k + 2)).2.2.2 (k + 2) c)) *
      hatKey R laws ((pfx a (k + 2)).map V.base) (St.Pi (pfx a (k + 2)) a' k' g))
  vec : ∀ k, ∀ u ∈ St.vops (pfx a (k + 2)) (clsPfx cl a (k + 2)), ∀ j p q, (recPres L).bitEncoding.size
    ((R.adj (PhaseComp.labelFamily (pfx a (k + 2)) (Dn (k + 2)) (combEval St a cl (k + 2)).1.2.2 j) * u) p q) ≤
      eV * (k + 2 + 1) ^ 3
  vopsLen : ∀ k, (St.vops (pfx a (k + 2)) (clsPfx cl a (k + 2))).length ≤ cv
  fvalLab : ∀ ℓ ∈ (St.fval (a 0) (cl 0)).1.2.2, ∀ p ∈ ℓ, p.1 ≤ cr ∧ p.2 ≤ cr
  rvalLab : ∀ (j : F.ι) (b : Fin V.pieces) (c : Cl), ∀ ℓ ∈ (St.rval j b c).1.2.2, ∀ p ∈ ℓ, p.1 ≤ cr ∧ p.2 ≤ cr
  fvalFlags : CChain.nAt (St.fval (a 0) (cl 0)).2.2.2 1 ≤ cf
  fvalSize : (valXBits (recPres L) (CombExt.combX (recPres L) R.conj c₀ d V.pieces)).size (St.fval (a 0) (cl 0)) ≤ c₁
  rvalSize : ∀ (j : F.ι) (b : Fin V.pieces) (c : Cl),
    (valXBits (recPres L) (CombExt.combX (recPres L) R.conj c₀ d V.pieces)).size (St.rval j b c) ≤ c₁
  static : ∀ k N, k + 1 ≤ N → CombExt.StaticOK (recPres L) R.conj c₀ d V.pieces
    (cS' * (N + 1) ^ kS') (Kl * (N + 1) ^ Kl) (PhaseFamily.combTreeK St a cl (k + 1))

/-- **The cap of the fold of the comb at a member** (Section 15): for one constant `K`, every value of the fold of the
comb over a prefix of at most `N` letters has encoded size at most `K (N + 1)^K`, for every comb with the laws of the
chain and the bounds of its data (`CombBoundsAt`). -/
theorem exists_combTreeK_capAt {d' dmax : ℕ} (hd' : ∀ x, V.spin x ≤ d') (hdmax : ∀ x, R.letterDim x ≤ dmax)
    (hd : 0 < d) (xs : (b : Fin V.pieces) → ℕ → A.St [b]) (Kf Ko eK eV cv cr cS kS cf c₁ cS' kS' Kl : ℕ) :
    ∃ K : ℕ, ∀ (St : F.ElemStatic i₀ Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl)
      (Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)), ElemLaws Wa St a cl Dn xs →
      CombBoundsAt Wa St a cl Dn xs Kf Ko eK eV cv cr cS kS cf c₁ cS' kS' Kl →
      ∀ N k, k + 1 ≤ N → ∀ x ∈ (PhaseFamily.combTreeK St a cl (k + 1)).evals R.conj c₀
        (CombExt.combX (recPres L) R.conj c₀ d V.pieces),
        (valXBits (recPres L) (CombExt.combX (recPres L) R.conj c₀ d V.pieces)).size x ≤ K * (N + 1) ^ K := by
  classical
  obtain ⟨K₁, hK₁⟩ := exists_opBounded_one (L := L)
  obtain ⟨nA, hnA⟩ : ∃ nA : ℕ, nA = c₀ * (2 ^ Fintype.card Cl * (R.leftMul (F.F i₀).comp).rank) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := combX_capCount R (entryConst L R dmax Kf (Ko + K₁) + eK)
    (cS + 1 + (nA * nA + cf) * d + V.pieces * d * d + (nA * nA + cf) * (V.pieces * d * d))
    (kS + 2 * (d' * Fintype.card Cl)) eV cv cr nA (d' * Fintype.card Cl) cS' kS' Kl c₁ R.conj R.conj c₀ c₀ d
    V.pieces
  refine ⟨K, fun St a cl Dn Λ hB N k hk x hx => hK N (PhaseFamily.combTreeK St a cl (k + 1)) ?_ (hB.static k N hk)
    ?_ x hx⟩
  · have := PhaseFamily.size_combTreeK St a cl k
    omega
  intro y hy
  rcases PhaseFamily.mem_evals_combTreeK St a cl k y hy with rfl | ⟨j, -, rfl⟩ | ⟨j, hj, rfl⟩
  · exact Or.inr hB.fvalSize
  · exact Or.inr (hB.rvalSize _ _ _)
  -- a join of the comb
  have hflag := flags_combTreeK hd' hd Λ
  rw [← hnA] at hflag
  have hq : ∀ i, 1 ≤ (i + 3) ^ (2 * (d' * Fintype.card Cl)) := fun i => Nat.one_le_pow _ _ (Nat.succ_pos _)
  obtain ⟨hinv, hfacts⟩ := elemInv_step Λ hd j _ (elemInv_combTreeK Λ hd j)
  have h := nodeCount_of_join Λ hinv hfacts (Kf := Kf) (Ko := Ko + K₁) (eK := eK) (eV := eV) (cv := cv) (cr := cr)
    (cS := cS) (kS := kS) (cn := nA * nA + cf) (kn := 2 * (d' * Fintype.card Cl)) (N := N) hd' hdmax (by omega)
    (hB.fam j) ((hK₁ (j + 2) _).mono (by omega)) (fun hs Y hY => (hB.ops j hs Y hY).mono (by omega)) (hB.cand j)
    (hB.pi j) (hB.der j) (hB.vec j) (hB.vopsLen j) (labels_combTreeK Λ hd hB.fvalLab hB.rvalLab (j + 1))
    (hB.opsLen j) ?_ ?_
  · rw [← hnA] at h
    exact Or.inl h
  · -- the flagged members of the prefix
    rcases j with _ | j
    · calc CChain.nAt (St.fval (a 0) (cl 0)).2.2.2 1 ≤ cf := hB.fvalFlags
        _ ≤ (nA * nA + cf) * 1 := by omega
        _ ≤ (nA * nA + cf) * (0 + 3) ^ (2 * (d' * Fintype.card Cl)) := Nat.mul_le_mul_left _ (hq 0)
    · calc _ ≤ nA * nA * (j + 3) ^ (2 * (d' * Fintype.card Cl)) := hflag j
        _ ≤ (nA * nA + cf) * (j + 1 + 3) ^ (2 * (d' * Fintype.card Cl)) :=
          Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_left (by omega) _)
  · -- the flagged members of the join
    calc _ ≤ nA * nA * (j + 3) ^ (2 * (d' * Fintype.card Cl)) := hflag j
      _ ≤ (nA * nA + cf) * (j + 3) ^ (2 * (d' * Fintype.card Cl)) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
