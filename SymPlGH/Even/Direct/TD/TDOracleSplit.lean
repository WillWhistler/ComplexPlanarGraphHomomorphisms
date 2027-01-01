module

public import SymPlGH.Even.Direct.Lifted.LiftedOracleBridge

/-!
# The typed oracle of the route with separate values of the decorations and of the members

Lemmas 14.34 and 14.37, read at the typed datum (Lemmas 14.24 and 14.37).

The typed reading reads the decorations at the values `pv` of their group words, and the oracle table reads its
members at the values `pvO` of theirs. The two valuations enter at different places: the decorations through the
reading and the typing of the nodes, the members through the values of the table. With the table read at `pvO` the
oracle of the compiled state (`hTm`) and its values typed at the lifts of the turn coordinates with the decorations at
`pv` (`TypedRefsLM`), the route's typed oracle is the oracle of the state read at the lifts
(`den_tdOracleL_eq_nodeOL_tdS`, `oracleTurns_tdOracleL_eq_tdS`). With one valuation `TypedRefsLM` is `TypedRefsL`
(`typedRefsLM_of_typedRefsL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section TDReadS

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv pvO : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)

local notation "𝕄" => RT.Perms ⋊[actHom hτ.act hτ.mul] H
local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ

omit [Fintype H] in
/-- **The values of an oracle table with its members at `pvO` are typed at the lifts**, the decorations at `pv`: at
every word node of `c`, the value of its key with its members at their values is typed at the lifts of the turn
coordinates of the word node (`TypedSelLM`). -/
def TypedRefsLM (Tm : List (ℕ × DecoSel R₀ ℕ)) (lifts : List (List H)) (c : CExpr R₀.signature) : Prop :=
  ∀ off < nWord c, ∀ σ, Tm.lookup off = some σ →
    TypedSelLM hτ st pv P (lo := lo) (σ.map pvO) (lifts.getD off [])

variable (X : CompressedExpansion R₀.signature) (ws : WordProgram) (wp : CExpr R₀.signature → List ℕ)
  (outP : CExpr R₀.signature → H)

/-- **The typed oracle of the route is the oracle of a state read at the lifts, its members at their own values**
(Lemmas 14.24 and 14.37; as `den_tdOracleL_eq_nodeOL_td`): the decorations read at `pv`, the oracle
table read at its members at `pvO` the oracle of the state, its values typed at the lifts of the turn coordinates
(`TypedRefsLM`), and the values at the read cups and read caps with their letters at the running lifts of their turn
coordinates (`CupCapFollows`). -/
theorem den_tdOracleL_eq_nodeOL_tdS [RT.PrincipalReaders] (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st)
    (Tm : List (ℕ × DecoSel R₀ ℕ)) (leaf fr : ℕ → 𝕄) (x : NodeWG R₀.signature R₀)
    (hTm : ∀ k, ((Tm.lookup k).getD (.lit [])).map pvO = nodeO leaf fr x k)
    (hTyped : TypedRefsLM T lo hτ pv pvO P st Tm (slotLiftsC T X ws wp outP 1 x.1) x.1)
    (hcc : ∀ k < nWord x.1, CupCapFollows T lo P X ws wp outP (keyNodeL outP 1 x.1 k).1 (keyNodeL outP 1 x.1 k).2
      ((Tm.lookup k).getD (.lit [])))
    (k : ℕ) (hk : k < nWord x.1) :
    DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
        (tdOracleL T lo hreaders P (tableOracle Tm (fun m => (pvO m).left)) (slotLiftsC T X ws wp outP 1 x.1) k) =
      nodeOL 𝓡 outP (tdWordReader T lo tl loT hτ pv D₀ untyped hcount P κ X ws wp outP) 1 leaf fr x k := by
  rw [den_tdOracleL_eq_nodeOL T lo hreaders P (typedDecoProgram T lo tl P)
    (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ) X ws wp outP 𝓡 (fun x => x.left) Tm pvO leaf fr
    x hTm k hk]
  simp only [nodeOL]
  rw [wordLiftAtL_keyNodeL]
  erw [wordLiftAtL_keyNodeL outP (tdWordReader T lo tl loT hτ pv D₀ untyped hcount P κ X ws wp outP) 1 x.1 k]
  have hls : (slotLiftsC T X ws wp outP 1 x.1).getD k [] =
      nodeSlotLifts T X ws wp (keyNodeL outP 1 x.1 k).1 (keyNodeL outP 1 x.1 k).2 := by
    rw [getD_slotLiftsC_wordLiftAtL T X ws wp outP 1 x.1 k hk, wordLiftAtL_keyNodeL]
  have hty : TypedSelLM hτ st pv P (lo := lo) (((Tm.lookup k).getD (.lit [])).map pvO)
      (nodeSlotLifts T X ws wp (keyNodeL outP 1 x.1 k).1 (keyNodeL outP 1 x.1 k).2) := by
    rw [← hls]
    cases hl : Tm.lookup k with
    | none => trivial
    | some σ => exact hTyped k hk σ hl
  have hc := hcc k hk
  erw [← hTm k]
  generalize keyNodeL outP 1 x.1 k = p at hty hc
  obtain ⟨lam, J⟩ := p
  generalize (Tm.lookup k).getD (.lit []) = σ at hty hc
  have cc : (∃ q, J = .cup q) ∨ (∃ q, J = .cap q) →
      typedSlotReader T lo hreaders P (typedDecoProgram T lo tl P)
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ) X ws wp 𝓡 (fun x => x.left) lam J
          (σ.map pvO) =
        (𝓡).den P ((cupCapLift outP lam J : H) : (𝓡).Lift) (σ.map pvO) := by
    intro hJ
    have hc' : EvenProg.NoDupRef σ ∧ ∀ i < (decoSelLetters lo P σ).length,
        (nodeSlotLifts T X ws wp lam J).getD i 1 = wordPerm T.σ ((decoSelLetters lo P σ).take i) *
          cupCapLift outP lam J := by
      rcases hJ with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> exact hc
    unfold typedSlotReader
    refine den_typedSelL_eq_den T lo tl loT hτ pv D₀ untyped hcount P κ st I (σ.map pvO) _ _
      ((CutGraph.noDupRef_map_iff pvO σ).mpr hc'.1) hty ?_
    rw [decoSelLetters_map]
    exact hc'.2
  cases J with
  | cup q => exact cc (Or.inl ⟨q, rfl⟩)
  | cap q => exact cc (Or.inr ⟨q, rfl⟩)
  | _ => rfl

variable {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)

/-- **The turn tuple of the typed oracle of the route, its members at their own values, is the turn tuple read at the
lifts by `tdWordReader`**, under the hypotheses of `den_tdOracleL_eq_nodeOL_tdS`. -/
theorem oracleTurns_tdOracleL_eq_tdS [RT.PrincipalReaders] (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st)
    (Tm : List (ℕ × DecoSel R₀ ℕ)) (leaf fr : ℕ → 𝕄) (x : NodeWG R₀.signature R₀)
    (hTm : ∀ k, ((Tm.lookup k).getD (.lit [])).map pvO = nodeO leaf fr x k)
    (hTyped : TypedRefsLM T lo hτ pv pvO P st Tm (slotLiftsC T X ws wp outP 1 x.1) x.1)
    (hcc : ∀ k < nWord x.1, CupCapFollows T lo P X ws wp outP (keyNodeL outP 1 x.1 k).1 (keyNodeL outP 1 x.1 k).2
      ((Tm.lookup k).getD (.lit []))) :
    oracleTurns hr (decoAlg (typedDecoProgram T lo tl P)
        (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ))
        (tdOracleL T lo hreaders P (tableOracle Tm (fun m => (pvO m).left)) (slotLiftsC T X ws wp outP 1 x.1)) x.1 0 =
      oracleTurns hr (SelAlg.explicit RT)
        (nodeOL 𝓡 outP (tdWordReader T lo tl loT hτ pv D₀ untyped hcount P κ X ws wp outP) 1 leaf fr x) x.1 0 :=
  oracleTurns_den_congr hr x.1 0 fun k _ hk =>
    den_tdOracleL_eq_nodeOL_tdS T lo tl loT hτ pv pvO D₀ untyped hcount P κ st X ws wp outP I Tm leaf fr x hTm hTyped
      hcc k (by omega)

end TDReadS

end SymPlGH.Record.Direct
