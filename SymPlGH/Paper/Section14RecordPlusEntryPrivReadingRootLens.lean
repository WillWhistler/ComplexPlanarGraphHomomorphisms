module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingAddedReach
public import SymPlGH.Paper.Section14RecordPlusEntryBridgeNodes

/-!
# The sites of the comparison have the right lengths at the root (Section 14.10; proof of Lemma 14.37)

The comparison of a public expression with the evaluation expression of a record is a pair with sites of the right
lengths (`LenGood`) at its root, node by node along the expressions of the record (`lenGood_from`): an ordinary node
puts one context around the pairs of its arguments, a fixed tensor reads its outputs by one reader layer (the chain
sites, `sitesOK_chain`), and a detached tree has its island sites. The public expression may have more readers than
the one the evaluation is taken from, at the outputs of the fixed tensors and in the detached trees.

At a record (`lenGood_plusWith`), `D⁺` against its evaluation expression has sites of the right lengths when its
detached trees and their island cores are good pairs; with readers on the added legs (`lenGood_plusWith_addStarts`)
the island sites refine those of `D⁺` along the new variables (`islandSitesB_detached_refF`), and keep their lengths.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## Pairs with sites of the right lengths -/

section Generic

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} {X : CompressedExpansion S} {ws : WordProgram} {L : ℕ → Prop}
  {special : CExpr S → CExpr S → List (Option ℕ) × List (Option (Fin d))}

theorem lenGood_comp_of {f g f' g' : CExpr S} (hn : NotTable f') (h1 : LenGood X ws (SpecL L) special f f')
    (h2 : LenGood X ws (SpecL L) special g g') : LenGood X ws (SpecL L) special (.comp f g) (.comp f' g') := by
  by_cases he : CExpr.comp f g = .comp f' g'
  · rw [he]; exact lenGood_self _
  have hs : ¬ SpecL L (CExpr.comp f g) (.comp f' g') := by
    rintro ⟨l, s, t, e, hb, -⟩
    obtain ⟨rfl, -⟩ := CExpr.comp.inj hb
    exact hn
  rw [LenGood.eq_def, if_neg he, if_neg hs]
  exact ⟨h1, h2⟩

theorem lenGood_tensor_of {f g f' g' : CExpr S} (h1 : LenGood X ws (SpecL L) special f f')
    (h2 : LenGood X ws (SpecL L) special g g') : LenGood X ws (SpecL L) special (.tensor f g) (.tensor f' g') := by
  by_cases he : CExpr.tensor f g = .tensor f' g'
  · rw [he]; exact lenGood_self _
  have hs : ¬ SpecL L (CExpr.tensor f g) (.tensor f' g') := by
    rintro ⟨l, s, t, e, hb, -⟩
    cases hb
  rw [LenGood.eq_def, if_neg he, if_neg hs]
  exact ⟨h1, h2⟩

theorem lenGood_of_specOK {c c' : CExpr S} (he : c ≠ c') (hs : ¬ SpecL L c c')
    (hc : ∀ f g f' g', c = .comp f g → c' = .comp f' g' → False)
    (ht : ∀ f g f' g', c = .tensor f g → c' = .tensor f' g' → False)
    (h : SpecOK X ws special c c') : LenGood X ws (SpecL L) special c c' := by
  rw [LenGood.eq_def, if_neg he, if_neg hs]
  split
  · exact (hc _ _ _ _ rfl rfl).elim
  · exact (ht _ _ _ _ rfl rfl).elim
  · exact h

theorem specOK_of_lenGood {c c' : CExpr S} (he : c ≠ c') (hs : ¬ SpecL L c c')
    (hc : ∀ f g f' g', c = .comp f g → c' = .comp f' g' → False)
    (ht : ∀ f g f' g', c = .tensor f g → c' = .tensor f' g' → False)
    (h : LenGood X ws (SpecL L) special c c') : SpecOK X ws special c c' :=
  lenGood_of_not he hs hc ht h

/-- **A chain of legs against one reader layer has the chain sites of the right lengths**, each leg carrying a
variable exactly when it is read. -/
theorem sitesOK_chain (lg : ℕ → Letter → CExpr S) (e0 : ℕ × Bool)
    (hl : ∀ o a, nVars (lg o a) = if isReadLeg (lg o a) then 1 else 0) :
    ∀ (o : ℕ) (w : Word), (chainForced (d := d) (legChain lg (.identity e0) o w)).length =
        nVars (legChain lg (.identity e0) o w) ∧ (chainSrc (legChain lg (.identity e0) o w)).length = w.length ∧
      ∀ x ∈ chainSrc (legChain lg (.identity e0) o w), ∀ i ∈ x, i < nVars (legChain lg (.identity e0) o w)
  | o, [] => by simp [legChain, chainSrc, chainForced, nVars, CExpr.varKinds]
  | o, a :: rest => by
      obtain ⟨h1, h2, h3⟩ := sitesOK_chain lg e0 hl (o + 1) rest
      have hn : nVars (legChain lg (.identity e0) o (a :: rest)) =
          nVars (lg o a) + nVars (legChain lg (.identity e0) (o + 1) rest) := by
        simp [legChain, nVars, CExpr.varKinds]
      rw [hn, hl o a]
      simp only [legChain, chainSrc, chainForced]
      cases hr : isReadLeg (lg o a)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.zero_add]
        refine ⟨h1, by rw [h2], fun x hx i hi => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · simp at hi
        · exact h3 x hx i hi
      · simp only [↓reduceIte, List.length_cons, shiftSrc, List.length_map]
        refine ⟨by omega, by rw [h2], fun x hx i hi => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · simp at hi; omega
        · obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
          obtain ⟨i', hi', rfl⟩ := Option.mem_map.mp hi
          have := h3 x' hx' i' hi'
          omega

/-- **A chain of legs against one reader layer is a pair with sites of the right lengths.** -/
theorem lenGood_chain {isl : CExpr S → CExpr S → List (Option ℕ) × List (Option (Fin d))}
    (lg : ℕ → Letter → CExpr S) (e0 : ℕ × Bool)
    (hl : ∀ o a, nVars (lg o a) = if isReadLeg (lg o a) then 1 else 0) (o : ℕ) (w : Word) (ls : List (Fin n))
    (hls : ls.length = w.length) :
    LenGood X ws (SpecL L) (chainOrIsland isl) (legChain lg (.identity e0) o w) (.select ls) := by
  refine lenGood_of_specOK (fun h => ?_) (by rintro ⟨l, s, t, e, h, -⟩; cases h)
    (fun f g f' g' _ h => by cases h) (fun f g f' g' _ h => by cases h) ?_
  · cases w <;> simp [legChain] at h
  · intro E ps _
    obtain ⟨h1, h2, h3⟩ := sitesOK_chain (d := d) lg e0 hl o w
    show SitesOK (chainSrc _, chainForced _) _ _
    refine ⟨h1, ?_, h3⟩
    rw [h2, ← hls]
    simp [nVars, CExpr.varKinds]

end Generic

/-! ## Node by node -/

section Nodes

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (X : CompressedExpansion P.R.signature) (wsP : WordProgram) (L : ℕ → Prop) {d : ℕ}
  (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d)))

/-- **The sides of a rotation of a map are pairs with sites of the right lengths** when the arguments are. -/
theorem lenGood_sideE (ws : WordProgram) (D : List (ℕ × Bool)) (ok : Bool) (wires tgt : List Item)
    {y yA y' : CExpr P.R.signature}
    (h : (CExpr.expandVars X wsP y).isSome → LenGood X wsP (SpecL L) (chainOrIsland isl) yA y')
    (hE : (CExpr.expandVars X wsP (Cat.sideE ws D ok wires tgt y)).isSome) :
    LenGood X wsP (SpecL L) (chainOrIsland isl) (Cat.sideE ws D ok wires tgt yA) (Cat.sideE ws D ok wires tgt y') := by
  rw [sideE_eq_getD, sideE_eq_getD]
  rw [sideE_eq_getD] at hE
  cases hsc : Cat.sideConst ws D ok wires tgt with
  | none => simp only [hsc, Option.getD_none] at hE ⊢; exact h hE
  | some c => simp only [Option.getD_some]; exact lenGood_self _

/-- **The detached nodes are compositions.** -/
theorem nodePlus_detached_comp (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature)) {i : ℕ} {t : RTree}
    {w : ℕ} {c : CExpr P.R.signature} (hc : Cat.nodePlus ws leg K legs env i (.detached t w) = some c) :
    ∃ a b, c = .comp a b := by
  simp only [PlusCatalogue.nodePlus] at hc
  split at hc
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, PlusCatalogue.occAt] at hc
    obtain ⟨incl, ⟨kk, -, rfl⟩, -, -, -, -, -, -, -, -, rfl⟩ := hc
    exact ⟨_, _, rfl⟩
  · cases hc

theorem evalIsland_tensor (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (r : Record) {i : ℕ} {t : RTree} {w : ℕ}
    {c : CExpr P.R.signature} (hc : evalIsland Cat Ev K leg r i t w = some c) : ∃ a b, c = .tensor a b := by
  simp only [evalIsland, Option.bind_eq_some_iff] at hc
  obtain ⟨sg, -, hic⟩ := hc
  obtain ⟨e', -, rfl⟩ := Option.map_eq_some_iff.mp hic
  exact ⟨_, _, rfl⟩

theorem nodePlus_detached_env (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (t : RTree)
    (w : ℕ) : Cat.nodePlus ws leg K legs env i (.detached t w) = Cat.nodePlus ws leg K legs (fun _ => none) i (.detached t w) := by
  simp only [PlusCatalogue.nodePlus]

variable (r : Record) (legs : ℕ → Option (List Item × List Item)) (leg₁ leg₂ : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **One node of the comparison is a pair with sites of the right lengths**, the public expression `leg₂` against
the evaluation expression `leg₁`, wherever the public expression `leg₁` expands: given the pairs of the earlier nodes,
when the source legs of the fixed tensors are the same, every target leg of `leg₂` carries a variable exactly when it
is read, and every detached tree is a pair with sites of the right lengths. -/
theorem lenGood_node
    (hfix : ∀ i t s g, (r.exprs.getD i (.cup 0) = .fixed t s g ∨ r.exprs.getD i (.cup 0) = .fixedMap t s g) →
      ∀ o a, o < (Cat.flatW (legWord r.program s)).length → leg₂ i 0 o a = leg₁ i 0 o a)
    (hone : ∀ i o a, nVars (leg₂ i 0 o a) = if isReadLeg (leg₂ i 0 o a) then 1 else 0)
    (hdet : ∀ (i : ℕ) (t : RTree) (w : ℕ) (env₁ env₂ : ℕ → Option (CExpr P.R.signature)) (c cA c'' : CExpr P.R.signature),
      r.exprs.getD i (.cup 0) = .detached t w → Cat.nodePlus r.program leg₁ K legs env₁ i (.detached t w) = some c →
      Cat.nodePlus r.program leg₂ K legs env₂ i (.detached t w) = some cA →
      evalIsland Cat Ev K leg₁ r i t w = some c'' → (CExpr.expandVars X wsP c).isSome →
      LenGood X wsP (SpecL L) (chainOrIsland isl) cA c'')
    (env₁ env₂ envV : ℕ → Option (CExpr P.R.signature)) (hnt : ∀ j c', envV j = some c' → NotTable c')
    (henv : ∀ j c cA c', env₁ j = some c → env₂ j = some cA → envV j = some c' →
      (CExpr.expandVars X wsP c).isSome → LenGood X wsP (SpecL L) (chainOrIsland isl) cA c')
    (i : ℕ) (e : ENode) (he : r.exprs.getD i (.cup 0) = e) {c cA c' : CExpr P.R.signature}
    (h₁ : Cat.nodePlus r.program leg₁ K legs env₁ i e = some c)
    (h₂ : Cat.nodePlus r.program leg₂ K legs env₂ i e = some cA)
    (hV : evalNode Cat Ev K leg₁ r legs envV i e = some c') (hE : (CExpr.expandVars X wsP c).isSome) :
    LenGood X wsP (SpecL L) (chainOrIsland isl) cA c' := by
  cases e with
  | scalar _ a =>
      simp only [PlusCatalogue.nodePlus] at h₁ h₂
      simp only [evalNode, PlusCatalogue.nodePlus] at hV
      exact henv a c cA c' h₁ h₂ hV hE
  | cup p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at h₂
      simp only [evalNode, PlusCatalogue.nodePlus, Option.some.injEq] at hV
      subst h₂ hV
      exact lenGood_self _
  | ident p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at h₂
      simp only [evalNode, PlusCatalogue.nodePlus, Option.some.injEq] at hV
      subst h₂ hV
      exact lenGood_self _
  | transport p w inv =>
      have heq : Cat.nodePlus r.program leg₁ K legs envV i (.transport p w inv) =
          Cat.nodePlus r.program leg₂ K legs env₂ i (.transport p w inv) := rfl
      simp only [evalNode] at hV
      rw [heq, h₂] at hV
      cases hV
      exact lenGood_self _
  | juxt a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h₁ h₂
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hV
      obtain ⟨x, hx, y, hy, rfl⟩ := h₁
      obtain ⟨xA, hxA, yA, hyA, rfl⟩ := h₂
      obtain ⟨x', hx', y', hy', rfl⟩ := hV
      obtain ⟨hEx, hEy⟩ := expandVars_tensor_isSome X wsP hE
      exact lenGood_tensor_of (henv a _ _ _ hx hxA hx' hEx) (henv b _ _ _ hy hyA hy' hEy)
  | mtensor a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h₁ h₂
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hV
      obtain ⟨x, hx, y, hy, rfl⟩ := h₁
      obtain ⟨xA, hxA, yA, hyA, rfl⟩ := h₂
      obtain ⟨x', hx', y', hy', rfl⟩ := hV
      obtain ⟨hEx, hEy⟩ := expandVars_tensor_isSome X wsP hE
      exact lenGood_tensor_of (henv a _ _ _ hx hxA hx' hEx) (henv b _ _ _ hy hyA hy' hEy)
  | apply m a =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h₁ h₂
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hV
      obtain ⟨x, hx, y, hy, rfl⟩ := h₁
      obtain ⟨xA, hxA, yA, hyA, rfl⟩ := h₂
      obtain ⟨x', hx', y', hy', rfl⟩ := hV
      obtain ⟨hEx, hEy⟩ := expandVars_comp_isSome X wsP hE
      exact lenGood_comp_of (hnt a x' hx') (henv a _ _ _ hx hxA hx' hEx) (henv m _ _ _ hy hyA hy' hEy)
  | mcomp a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h₁ h₂
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hV
      obtain ⟨x, hx, y, hy, rfl⟩ := h₁
      obtain ⟨xA, hxA, yA, hyA, rfl⟩ := h₂
      obtain ⟨x', hx', y', hy', rfl⟩ := hV
      obtain ⟨hEx, hEy⟩ := expandVars_comp_isSome X wsP hE
      exact lenGood_comp_of (hnt a x' hx') (henv a _ _ _ hx hxA hx' hEx) (henv b _ _ _ hy hyA hy' hEy)
  | placeCup p a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h₁ h₂
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hV
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := h₁
      obtain ⟨xA, hxA, la₂, hla₂, cc₂, hcc₂, rfl⟩ := h₂
      obtain ⟨x', hx', la', hla', cc', hcc', rfl⟩ := hV
      rw [hla] at hla₂ hla'; cases hla₂; cases hla'
      rw [hcc] at hcc₂ hcc'; cases hcc₂; cases hcc'
      have hEx := (expandVars_comp_isSome X wsP hE).1
      exact lenGood_comp_of (hnt a x' hx') (henv a _ _ _ hx hxA hx' hEx) (lenGood_self _)
  | close a n p =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h₁ h₂
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hV
      obtain ⟨x, hx, la, hla, cc, hcc, dd, hdd, rfl⟩ := h₁
      obtain ⟨xA, hxA, la₂, hla₂, cc₂, hcc₂, dd₂, hdd₂, rfl⟩ := h₂
      obtain ⟨x', hx', la', hla', cc', hcc', dd', hdd', rfl⟩ := hV
      rw [hla] at hla₂ hla'; cases hla₂; cases hla'
      rw [hcc] at hcc₂ hcc'; cases hcc₂; cases hcc'
      rw [hdd] at hdd₂ hdd'; cases hdd₂; cases hdd'
      have hEx := (expandVars_comp_isSome X wsP hE).1
      exact lenGood_comp_of (hnt a x' hx') (henv a _ _ _ hx hxA hx' hEx) (lenGood_self _)
  | rotate a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h₁ h₂
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hV
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := h₁
      obtain ⟨xA, hxA, la₂, hla₂, cc₂, hcc₂, rfl⟩ := h₂
      obtain ⟨x', hx', la', hla', cc', hcc', rfl⟩ := hV
      rw [hla] at hla₂ hla'; cases hla₂; cases hla'
      rw [hcc] at hcc₂ hcc'; cases hcc₂; cases hcc'
      have hEx := (expandVars_tensor_isSome X wsP (expandVars_tensor_isSome X wsP (expandVars_comp_isSome X wsP
          (expandVars_comp_isSome X wsP hE).2).1).2).1
      exact lenGood_comp_of (notTable_cupPorts Cat r.program _) (lenGood_self _)
        (lenGood_comp_of trivial (lenGood_tensor_of (lenGood_self _)
          (lenGood_tensor_of (henv a _ _ _ hx hxA hx' hEx) (lenGood_self _))) (lenGood_self _))
  | bend a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h₁ h₂
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hV
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := h₁
      obtain ⟨xA, hxA, la₂, hla₂, cc₂, hcc₂, rfl⟩ := h₂
      obtain ⟨x', hx', la', hla', cc', hcc', rfl⟩ := hV
      rw [hla] at hla₂ hla'; cases hla₂; cases hla'
      rw [hcc] at hcc₂ hcc'; cases hcc₂; cases hcc'
      have hEx := (expandVars_tensor_isSome X wsP (expandVars_comp_isSome X wsP hE).2).2
      exact lenGood_comp_of trivial (lenGood_self _)
        (lenGood_tensor_of (lenGood_self _) (henv a _ _ _ hx hxA hx' hEx))
  | rotMap tR tL j k =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h₁ h₂
      simp only [evalNode, PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hV
      obtain ⟨xR, hR, xL, hL, xJ, hJ, lR, hlR, lL, hlL, lJ, hlJ, cJ, hcJ, cR, hcR, cL, hc_l, cLt, hcLt, cRt, hcRt,
        rfl⟩ := h₁
      obtain ⟨xR₂, hR₂, xL₂, hL₂, xJ₂, hJ₂, lR₂, hlR₂, lL₂, hlL₂, lJ₂, hlJ₂, cJ₂, hcJ₂, cR₂, hcR₂, cL₂, hcL₂,
        cLt₂, hcLt₂, cRt₂, hcRt₂, rfl⟩ := h₂
      obtain ⟨xR', hR', xL', hL', xJ', hJ', lR', hlR', lL', hlL', lJ', hlJ', cJ', hcJ', cR', hcR', cL', hcL',
        cLt', hcLt', cRt', hcRt', rfl⟩ := hV
      rw [hlR] at hlR₂ hlR'; cases hlR₂; cases hlR'
      rw [hlL] at hlL₂ hlL'; cases hlL₂; cases hlL'
      rw [hlJ] at hlJ₂ hlJ'; cases hlJ₂; cases hlJ'
      rw [hcJ] at hcJ₂ hcJ'; cases hcJ₂; cases hcJ'
      rw [hcR] at hcR₂ hcR'; cases hcR₂; cases hcR'
      rw [hc_l] at hcL₂ hcL'; cases hcL₂; cases hcL'
      rw [hcLt] at hcLt₂ hcLt'; cases hcLt₂; cases hcLt'
      rw [hcRt] at hcRt₂ hcRt'; cases hcRt₂; cases hcRt'
      have e1 := expandVars_comp_isSome X wsP hE
      have e2 := expandVars_comp_isSome X wsP e1.2
      have e3 := expandVars_tensor_isSome X wsP e2.1
      have e4 := expandVars_comp_isSome X wsP e3.1
      have hxL := (expandVars_tensor_isSome X wsP e4.1).2
      have hxR := (expandVars_tensor_isSome X wsP e4.2).1
      have e5 := expandVars_comp_isSome X wsP e2.2
      have hxJ := (expandVars_tensor_isSome X wsP (expandVars_tensor_isSome X wsP e5.1).2).1
      refine lenGood_comp_of trivial (lenGood_self _) (lenGood_comp_of trivial ?_ ?_)
      · refine lenGood_tensor_of (lenGood_comp_of trivial ?_ ?_) (lenGood_self _)
        · exact lenGood_tensor_of (lenGood_self _)
            (lenGood_sideE Cat X wsP L isl _ _ _ _ _ (fun h => henv tL _ _ _ hL hL₂ hL' h) hxL)
        · exact lenGood_tensor_of
            (lenGood_sideE Cat X wsP L isl _ _ _ _ _ (fun h => henv tR _ _ _ hR hR₂ hR' h) hxR) (lenGood_self _)
      · exact lenGood_comp_of trivial
          (lenGood_tensor_of (lenGood_self _) (lenGood_tensor_of (henv j _ _ _ hJ hJ₂ hJ' hxJ) (lenGood_self _)))
          (lenGood_self _)
  | fixed t sl gl =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at h₂
      simp only [evalNode, evalFixed] at hV
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h₂
      obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hV
      rw [hk] at hk'; cases hk'
      have hR := readsAt_congr Cat r.program (lg := leg₂ i 0) (lg' := leg₁ i 0) 0 (Cat.flatW (legWord r.program sl))
        (fun o a _ ho => hfix i t sl gl (Or.inl he) o a (by omega))
      simp only [PlusCatalogue.wrapOcc]
      rw [hR, readsAt_eq_legChain Cat r.program (leg₂ i 0)]
      exact lenGood_comp_of (notTable_readsAt Cat r.program _ _ _) (lenGood_self _)
        (lenGood_comp_of trivial (lenGood_self _) (lenGood_chain _ _ (hone i) _ _ _ (by simp)))
  | fixedMap t sl gl =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at h₂
      simp only [evalNode, evalFixed] at hV
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h₂
      obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hV
      rw [hk] at hk'; cases hk'
      have hR := readsAt_congr Cat r.program (lg := leg₂ i 0) (lg' := leg₁ i 0) 0 (Cat.flatW (legWord r.program sl))
        (fun o a _ ho => hfix i t sl gl (Or.inr he) o a (by omega))
      simp only [PlusCatalogue.wrapOcc]
      rw [hR, readsAt_eq_legChain Cat r.program (leg₂ i 0)]
      exact lenGood_comp_of (notTable_readsAt Cat r.program _ _ _) (lenGood_self _)
        (lenGood_comp_of trivial (lenGood_self _) (lenGood_chain _ _ (hone i) _ _ _ (by simp)))
  | detached t w =>
      simp only [evalNode] at hV
      exact hdet i t w env₁ env₂ c cA c' he h₁ h₂ hV hE

/-- **The comparison along the expressions of a record has pairs with sites of the right lengths**, node by node,
under the hypotheses of `lenGood_node`. -/
theorem lenGood_from
    (hfix : ∀ i t s g, (r.exprs.getD i (.cup 0) = .fixed t s g ∨ r.exprs.getD i (.cup 0) = .fixedMap t s g) →
      ∀ o a, o < (Cat.flatW (legWord r.program s)).length → leg₂ i 0 o a = leg₁ i 0 o a)
    (hone : ∀ i o a, nVars (leg₂ i 0 o a) = if isReadLeg (leg₂ i 0 o a) then 1 else 0)
    (hdet : ∀ (i : ℕ) (t : RTree) (w : ℕ) (env₁ env₂ : ℕ → Option (CExpr P.R.signature)) (c cA c'' : CExpr P.R.signature),
      r.exprs.getD i (.cup 0) = .detached t w → Cat.nodePlus r.program leg₁ K legs env₁ i (.detached t w) = some c →
      Cat.nodePlus r.program leg₂ K legs env₂ i (.detached t w) = some cA →
      evalIsland Cat Ev K leg₁ r i t w = some c'' → (CExpr.expandVars X wsP c).isSome →
      LenGood X wsP (SpecL L) (chainOrIsland isl) cA c'') :
    ∀ (es : List ENode) (i : ℕ) (acc₁ acc₂ accV : List (Option (CExpr P.R.signature))), r.exprs.drop i = es →
      acc₁.length = accV.length → acc₂.length = accV.length →
      (∀ j c', accV.getD j none = some c' → NotTable c') →
      (∀ j c cA c', acc₁.getD j none = some c → acc₂.getD j none = some cA → accV.getD j none = some c' →
        (CExpr.expandVars X wsP c).isSome → LenGood X wsP (SpecL L) (chainOrIsland isl) cA c') →
      ∀ j c cA c', (Cat.plusFrom r.program leg₁ K legs i acc₁ es).getD j none = some c →
        (Cat.plusFrom r.program leg₂ K legs i acc₂ es).getD j none = some cA →
        (evalFrom Cat Ev K leg₁ r legs i accV es).getD j none = some c' →
        (CExpr.expandVars X wsP c).isSome → LenGood X wsP (SpecL L) (chainOrIsland isl) cA c'
  | [], _, _, _, _, _, _, _, _, hinv => hinv
  | e :: rest, i, acc₁, acc₂, accV, hes, h1, h2, hnt, hinv => by
      have hi : r.exprs.getD i (.cup 0) = e := by
        have h0 := congrArg (fun l : List ENode => l[0]?) hes
        simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at h0
        rw [List.getD_eq_getElem?_getD, h0]
        rfl
      simp only [PlusCatalogue.plusFrom, evalFrom]
      refine lenGood_from hfix hone hdet rest (i + 1) _ _ _ (by rw [← List.drop_drop, hes]; rfl)
        (by simp [h1]) (by simp [h2]) ?_ ?_
      · intro j c' hj
        rw [getD_append_last] at hj
        split_ifs at hj
        · exact hnt j c' hj
        · exact evalNode_notTable Cat Ev K leg₁ r legs _ hnt i e hj
      · intro j c cA c' hc hcA hc' hE
        rw [getD_append_last] at hc hcA hc'
        by_cases ha : j < accV.length
        · rw [if_pos (by omega)] at hc hcA
          rw [if_pos ha] at hc'
          exact hinv j c cA c' hc hcA hc' hE
        · by_cases hb : j = accV.length
          · rw [if_neg (by omega), if_pos (by omega)] at hc hcA
            rw [if_neg ha, if_pos hb] at hc'
            exact lenGood_node Cat Ev K X wsP L isl r legs leg₁ leg₂ hfix hone hdet _ _ _ hnt hinv i e hi hc hcA
              hc' hE
          · rw [if_neg (by omega), if_neg (by omega)] at hc
            cases hc

end Nodes

/-! ## At the root of a record -/

section Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit) (r : Record)
  (L : ℕ → Prop) (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin P.labels)))
  {Λ : Type} [Fintype Λ] [DecidableEq Λ] {H : Type} [Group H]
  (A : RegAlgebra Λ P.L.K) (dim : Fin P.R.letters → ℕ) (σ : Fin P.R.letters → H)
  (Pp : H → ∀ a, RefPassage Λ (Fin (dim a)) P.L.K)
  (mat : ∀ k, Matrix (WordIdx dim (P.R.signature.output k)) (WordIdx dim (P.R.signature.input k)) P.L.K)
  (Pi : H → P.lists → Matrix (Λ × Λ) (Λ × Λ) P.L.K)
  (Θ : H → ∀ a, Fin (P.readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) P.L.K)
  (tbl : ℕ → (u v : Word) → Option (OExpr P.R.signature (u.map P.X.letterOf) (v.map P.X.letterOf)))
  (more : WordProgram)

/-- **A detached tree of `D⁺` and its island core have island sites of the right lengths** where the tree expands,
when they are related entries (`EntryGood`, as in `matchAt_plusWith_evalWith`). -/
theorem sitesOK_detached (starts : ℕ → ℕ → ℕ → Bool) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hdetE : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (t : RTree) (w : ℕ),
      r.exprs.getD i (.cup 0) = .detached t w → Cat.NodeCovered r.program K (.detached t w) →
      (∀ c, Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) env i
        (.detached t w) = some c → Cat.PB r.program c) →
      OptRel (EntryGood Cat r L isl A dim σ Pp mat Pi Θ tbl more)
        (Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) env i
          (.detached t w))
        (evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r i t w))
    {i : ℕ} {t : RTree} {w : ℕ} {env : ℕ → Option (CExpr P.R.signature)} {c c'' : CExpr P.R.signature}
    (hi : r.exprs.getD i (.cup 0) = .detached t w)
    (hc : Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) env i
      (.detached t w) = some c)
    (hc'' : evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r i t w = some c'')
    (hE : (CExpr.expandVars P.X (Cat.plusProgram r.program) c).isSome) :
    SitesOK (isl c c'') c c'' := by
  rw [nodePlus_detached_env] at hc
  have hmem : r.exprs.getD i (.cup 0) ∈ r.exprs := by
    rcases Nat.lt_or_ge i r.exprs.length with hl | hl
    · rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem hl
    · rw [List.getD_eq_default _ _ hl] at hi; cases hi
  have hcovN : Cat.NodeCovered r.program K (.detached t w) := by rw [← hi]; exact hcov _ hmem
  have hpb := Cat.pb_nodePlus (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts)
    (fun i j o a => Cat.pb_stdLegS (ws := r.program) (Record.fwdOut Cat K r) starts i j o a) K (r.exprLegs K)
    (fun _ => none) (fun j c h => by cases h) (Record.exprLegs_inProgram K r hwt) i (.detached t w) hcovN
  have hrel := hdetE (fun _ => none) i t w hi hcovN hpb
  rw [hc, hc''] at hrel
  have hl := lenGood_of_pairGood A dim σ Pp mat Pi P.readers Θ P.code P.readers_le P.X { P.X with table := tbl }
    (Cat.plusProgram r.program) (Cat.plusProgram r.program ++ more) _ (chainOrIsland isl) c c'' hrel.1
  obtain ⟨a, b, rfl⟩ := nodePlus_detached_comp Cat K r.program _ _ _ hc
  obtain ⟨a', b', rfl⟩ := evalIsland_tensor Cat Ev K _ r hc''
  have hs := specOK_of_lenGood (L := L) (fun h => by cases h) (by rintro ⟨l, s, t, e, h, -⟩; cases h)
    (fun f g f' g' _ h => by cases h) (fun f g f' g' h _ => by cases h) hl
  obtain ⟨E, hE'⟩ := Option.isSome_iff_exists.mp hE
  exact hs E.1 E.2 hE'

/-- **The comparison of `D⁺` with its evaluation expression has sites of the right lengths at the root** (the first
clause of the variable invariant at the root), when the detached trees and their island cores are related entries
(as in `matchAt_plusWith_evalWith`), the roots exist and `D⁺` expands. -/
theorem lenGood_plusWith (starts : ℕ → ℕ → ℕ → Bool) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hdetE : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (t : RTree) (w : ℕ),
      r.exprs.getD i (.cup 0) = .detached t w → Cat.NodeCovered r.program K (.detached t w) →
      (∀ c, Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) env i
        (.detached t w) = some c → Cat.PB r.program c) →
      OptRel (EntryGood Cat r L isl A dim σ Pp mat Pi Θ tbl more)
        (Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) env i
          (.detached t w))
        (evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r i t w))
    (hc : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hE : (CExpr.expandVars P.X (Record.tws Cat K r) (Record.plusWith Cat starts K r).2).isSome) :
    LenGood P.X (Record.tws Cat K r) (SpecL L) (chainOrIsland isl) (Record.plusWith Cat starts K r).2
      (Record.evalWith Cat Ev K starts r).2 := by
  set lg := Cat.stdLegS r.program (Record.fwdOut Cat K r) starts with hlg
  have hdet : ∀ (i : ℕ) (t : RTree) (w : ℕ) (env₁ env₂ : ℕ → Option (CExpr P.R.signature))
      (c cA c'' : CExpr P.R.signature), r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program lg K (r.exprLegs K) env₁ i (.detached t w) = some c →
      Cat.nodePlus r.program lg K (r.exprLegs K) env₂ i (.detached t w) = some cA →
      evalIsland Cat Ev K lg r i t w = some c'' → (CExpr.expandVars P.X (Record.tws Cat K r) c).isSome →
      LenGood P.X (Record.tws Cat K r) (SpecL L) (chainOrIsland isl) cA c'' := by
    intro i t w env₁ env₂ c cA c'' hi h1 h2 h3 hEc
    rw [nodePlus_detached_env] at h1 h2
    rw [h1] at h2
    cases h2
    have hok := sitesOK_detached Cat Ev K r L isl A dim σ Pp mat Pi Θ tbl more starts hwt hcov hdetE hi
      h1 h3 hEc
    obtain ⟨a, b, rfl⟩ := nodePlus_detached_comp Cat K r.program _ _ _ h1
    obtain ⟨a', b', rfl⟩ := evalIsland_tensor Cat Ev K _ r h3
    exact lenGood_of_specOK (fun h => by cases h) (by rintro ⟨l, s, t, e, h, -⟩; cases h)
      (fun f g f' g' _ h => by cases h) (fun f g f' g' h _ => by cases h) (fun _ _ _ => hok)
  have H := lenGood_from Cat Ev K P.X (Record.tws Cat K r) L isl r (r.exprLegs K) lg lg
    (fun _ _ _ _ _ _ _ _ => rfl) (fun i o a => (legOne_stdLegS Cat r.program _ _ i 0 o a).2) hdet r.exprs 0 [] [] []
    (by simp) rfl rfl (by simp) (by simp)
  exact H r.rootNode _ _ _ (plusFrom_root_of_isSome Cat K r starts hc) (plusFrom_root_of_isSome Cat K r starts hc)
    (evalFrom_root_of_isSome Cat Ev K r starts hc') hE

/-- **Sites refining sites of the right lengths along the new variables have the right lengths.** -/
theorem sitesOK_of_refF {d : ℕ} {s sp : List (Option ℕ) × List (Option (Fin d))} {emb : ℕ → ℕ} {F : List Bool}
    {c cp c'' : CExpr P.R.signature} (hs : SitesOK s c c'') (h : SiteRefF s sp emb F) (hF : F.length = nVars cp) :
    SitesOK sp cp c'' := by
  obtain ⟨-, h1, -⟩ := hs
  have h2 : sp.2.length = nVars cp := by rw [h.lenF, hF]
  refine ⟨h2, by rw [h.ref.len, h1], fun o ho i hi => ?_⟩
  rw [← h2]
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
  have hjs : j < s.1.length := by rw [← h.ref.len]; exact hj
  cases hsj : s.1[j] with
  | some i₀ =>
      have hk := h.ref.kept j i₀ (by rw [List.getElem?_eq_getElem hjs, hsj])
      rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hk
      rw [hk, Option.mem_def, Option.some.injEq] at hi
      subst hi
      exact h.ref.embLt i₀ (h.ref.bound j i₀ (by rw [List.getElem?_eq_getElem hjs, hsj]))
  | none =>
      obtain ⟨p, hp, hlt, -⟩ := h.ref.added j (by rw [List.getElem?_eq_getElem hjs, hsj])
      rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hp
      rw [hp, Option.mem_def, Option.some.injEq] at hi
      subst hi
      exact hlt

/-- **The comparison of `D⁺` with readers on the added legs with the evaluation expression has sites of the right
lengths at the root** (the hypothesis `hA₀` of `siteA_fixed_plusWith`), the island sites being those with the bank
start at the forced coupons `fc`: when the detached trees of `D⁺` and their island cores are related entries (as in
`matchAt_plusWith_evalWith`), the hypotheses of `siteFrom_plusWith_addStarts_refF` hold, the roots exist and `D⁺`
expands. -/
theorem lenGood_plusWith_addStarts (starts : ℕ → ℕ → ℕ → Bool) (fc : Fin P.R.signature.coupons → Bool)
    (c₁ : Fin P.labels) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hdetE : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (t : RTree) (w : ℕ),
      r.exprs.getD i (.cup 0) = .detached t w → Cat.NodeCovered r.program K (.detached t w) →
      (∀ c, Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) env i
        (.detached t w) = some c → Cat.PB r.program c) →
      OptRel (EntryGood Cat r L (islandSitesB fc c₁) A dim σ Pp mat Pi Θ tbl more)
        (Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) env i
          (.detached t w))
        (evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r i t w))
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (hfc : ∀ (m : Letter) (k : Fin P.R.signature.coupons), m.2 = false → Cat.inclusion (Cat.side m) m = some k →
      fc k = true)
    (hfcE : ∀ s k, (Cat.eqOne s = some k ∨ Cat.eqDup s = some k ∨ Cat.eqTwo s = some k) → fc k = true)
    (hfcR : ∀ s k kk, Cat.readout s k = some kk → fc kk = false)
    (hwire : ∀ s k, Cat.wl (Cat.readoutWire s k) ≠ [Cat.colourLetter s false, Cat.colourLetter s false])
    (hlen : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (t : RTree) (w : ℕ)
      (incl rest r₁ tcl core : CExpr P.R.signature), r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) K
        (r.exprLegs K) env i (.detached t w) = some (.comp incl rest) →
      evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r i t w =
        some (.tensor (.identity (Cat.emptyAddr r.program, false)) (.comp r₁ (.comp tcl core))) →
      ReadsAlignedLen fc (wrapUnits rest) (decoderUnits core))
    (hc : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hE : (CExpr.expandVars P.X (Record.tws Cat K r) (Record.plusWith Cat starts K r).2).isSome) :
    LenGood P.X (Record.tws Cat K r) (SpecL L) (chainOrIsland (islandSitesB fc c₁))
      (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 (Record.evalWith Cat Ev K starts r).2 := by
  set lg₁ := Cat.stdLegS r.program (Record.fwdOut Cat K r) starts with hlg₁
  set lg₂ := Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts) with hlg₂
  have hdet : ∀ (i : ℕ) (t : RTree) (w : ℕ) (env₁ env₂ : ℕ → Option (CExpr P.R.signature))
      (c cA c'' : CExpr P.R.signature), r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program lg₁ K (r.exprLegs K) env₁ i (.detached t w) = some c →
      Cat.nodePlus r.program lg₂ K (r.exprLegs K) env₂ i (.detached t w) = some cA →
      evalIsland Cat Ev K lg₁ r i t w = some c'' → (CExpr.expandVars P.X (Record.tws Cat K r) c).isSome →
      LenGood P.X (Record.tws Cat K r) (SpecL L) (chainOrIsland (islandSitesB fc c₁)) cA c'' := by
    intro i t w env₁ env₂ c cA c'' hi h1 h2 h3 hEc
    have hok := sitesOK_detached Cat Ev K r L (islandSitesB fc c₁) A dim σ Pp mat Pi Θ tbl more starts hwt hcov
      hdetE hi h1 h3 hEc
    obtain ⟨emb, href⟩ := islandSitesB_detached_refF Cat K Ev r fc c₁ starts hK hfc hfcE hfcR hwire hlen hi h1 h2 h3
    rw [nodePlus_detached_env] at h1 h2
    have hrel := nodePlus_legRel Cat r.program (leg₁ := lg₁) (leg₂ := lg₂) K (r.exprLegs K)
      (env₁ := fun _ => none) (env₂ := fun _ => none) (fun _ => .none) i (.detached t w)
    rw [h1, h2] at hrel
    have hLU : LegRel LegUp c cA := by
      cases hrel with
      | some hr => exact LegRel.mono (fun c d h => by
          obtain ⟨i, j, o, a, rfl, rfl⟩ := h; exact stdLegS_legUp Cat K r starts i j o a) hr
    have hokA := sitesOK_of_refF hok href (varFlags_legUp hLU 0).1
    obtain ⟨a, b, rfl⟩ := nodePlus_detached_comp Cat K r.program _ _ _ h2
    obtain ⟨a', b', rfl⟩ := evalIsland_tensor Cat Ev K _ r h3
    exact lenGood_of_specOK (fun h => by cases h) (by rintro ⟨l, s, t, e, h, -⟩; cases h)
      (fun f g f' g' _ h => by cases h) (fun f g f' g' h _ => by cases h) (fun _ _ _ => hokA)
  have H := lenGood_from Cat Ev K P.X (Record.tws Cat K r) L (islandSitesB fc c₁) r (r.exprLegs K) lg₁ lg₂
    (fun i t s g he o a ho => stdLegS_addStarts_eq Cat K r starts (bwdOut_fixed_zero Cat K r he ho) a)
    (fun i o a => (legOne_stdLegS Cat r.program _ _ i 0 o a).2) hdet r.exprs 0 [] [] []
    (by simp) rfl rfl (by simp) (by simp)
  exact H r.rootNode _ _ _ (plusFrom_root_of_isSome Cat K r starts hc) (plusFrom_root_addStarts Cat K r starts hc)
    (evalFrom_root_of_isSome Cat Ev K r starts hc') hE

end Record

end SymPlGH.Paper.Section14Record
