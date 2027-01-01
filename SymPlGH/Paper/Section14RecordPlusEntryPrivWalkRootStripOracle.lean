module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootTyped
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkStart
public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracle
public import SymPlGH.Even.Direct.RouteStrip.RouteStripLetters
public import SymPlGH.Even.Direct.Route.RouteTableLifts
public import SymPlGH.Even.Direct.LetterFitStripPermsRoute
public import SymPlGH.Even.Direct.LetterFitBridge
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkLeafParts
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkPairs

/-!
# The strip oracle values of the evaluation expression (Section 14.10, Lemma 14.47)

At every strip of the island data, of strip word `W`, the oracle of the base on the oracle table of the evaluation
expression (`privTurns`) is the typed value of the strip read by reference: the run of one typed copy of the node of
the copy of `W` and the run of its genuine dual (`typedSelL_stripRefs`). The strip entry is the read gate of `W`
(`RouteIslandC.strip`), reading `W` followed by its reversed dual word in one run from the right lift of the node, so
the value of the oracle table reads these letters (`hlet_privTurns`), the lifts of its turn coordinates run from the
right lift, and the typed value is the far word of `W` at the right lift followed by its reversed duals, its first half
of `|W|` letters (`letters_den_typedSelL_strip`): the strip oracle values (`privRoot_stripOracle_privTurns`, the
premise `hSO` of `privQS_nodesFit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  {C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)} {L : ExactFieldPresentation} [StarRing L.K]
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (C.datum f conj).Laws}
  {C₀ : EvenDatumCore K' e names dimOf} {Bm : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}
  {M : MoritaLines (C.datum f conj) laws} {rail : Letter → Bool}
  {table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo))}
  {Tr : ReplayTable L.K} {NT : NodeTables (C₀.datum f conj).signature} {states : Set MacroState}
  (D : RouteIslandC C₀ C f conj s laws Bm M rail table₀ Tr NT states)
  (hd₀ : ∀ a, C₀.lo (dualLetter a) = (C₀.datum f conj).dual (C₀.lo a))
  (hreaders₀ : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) =
    (C₀.datum f conj).readerCount a)
  (ws : WordProgram) (trL : ℕ) (dlL : ℕ → Bool) (cb : ℕ → ℕ) (tl : Letter → Equiv.Perm V → Letter)
  (val : ℕ → (C.datum f conj).Perms) (Pd : DecoProgram) (lab : NodeLab (C₀.datum f conj))
  (c : CExpr (C₀.datum f conj).signature) (Q : DecoProgram)

set_option hygiene false in
local notation "TT" => routeLiftedU C f conj s C₀
set_option hygiene false in
local notation "XE" => datumExpansionAt (R := C₀.datum f conj) C₀.lo hd₀ rail table₀
set_option hygiene false in
local notation "𝐏₀" => Pd ++ wordExtras ws lab c ++ Q
set_option hygiene false in
local notation "𝐰" => eraseDecorated (Pd ++ wordExtras ws lab c ++ Q)
set_option hygiene false in
local notation "𝐭𝐮" => privTurns ws rail trL D.stripL dlL cb Pd.length c
set_option hygiene false in
local notation "𝐰𝐩" => turnCoords XE (letterCupOf (R := C₀.datum f conj) C₀.lo hd₀) 𝐰

/-- **The value of a strip has no repeated reference.** -/
theorem noDupRef_stripRefsAt_map (P : DecoProgram) (j m : ℕ) {G' : Type} (g : ℕ → G') :
    EvenProg.NoDupRef ((stripRefsAt (R₀ := C₀.datum f conj) P j m).map g) := by
  unfold stripRefsAt
  split_ifs <;> simp [DecoSel.map, EvenProg.NoDupRef]

/-- **The strip oracle values of the oracle of the evaluation expression at every word node** (the premise `hSO` of `privQS_nodesFit`): at every strip of the island data off the transport label, of strip word `W`,
the oracle value is a concatenation `x z` reading the typed far word of `W` at the right lift of the node followed by
the reversed duals of its typed letters, `x` of `|W|` letters. -/
theorem privRoot_stripOracle_privTurns [(C.datum f conj).PrincipalReaders]
    (hmate : ∀ x, (TT).σ (C₀.lo (dualLetter x)) = ((TT).σ (C₀.lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) ((TT).σ (C₀.lo x) * l) = dualLetter (tl x l))
    (DT : DecoReading (C.datum f conj)) (hlo : ∀ x l, DT.lo (tl x l) = (TT).lo l (C₀.lo x))
    (hPd : eraseDecorated Pd = ws) (hports : c.PortsBelow ws.length)
    (htab : ∀ l s t, ∀ (E : Σ u v, OExpr (C₀.datum f conj).signature u v) (ps : List ℕ),
      CExpr.expandVars XE ws (.table l s t) = some (E, ps) →
        Expr.readLetters E.2.2 = islReads trL D.stripL dlL C₀.lo l (portWordAt ws t))
    (hlp : ∀ e ∈ wordNodesFrom c 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ trL →
      IslNodes ws D.stripL dlL cb (𝐏₀) e.1 l t)
    (htrS : ∀ l, D.stripL l = true → l ≠ trL) (fw : Letter → Fin (C₀.datum f conj).letters)
    (hso : ∀ e ∈ wordNodesFrom c 0 0, ∀ l s t, e.2.2 = .table l s t → D.stripL l = true →
      D.stripOf l (portWordAt ws s) (portWordAt ws t) = some ((stripWord (portWordAt ws t)).map fw) ∧
        (portWordAt ws t).length = 2 * (stripWord (portWordAt ws t)).length + (portWordAt ws s).length)
    (isLeaf : ℕ → Bool) {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars XE (𝐰) c = some (E, ps)) :
    WordNodesFit TT XE (𝐰) (routeStripOracle D (𝐰) trL (typedDecoProgram TT C₀.lo tl (𝐏₀)) DT
      (routeOracleExt C₀ f conj rail table₀ TT hreaders₀ (𝐰) (𝐏₀) (𝐭𝐮) val isLeaf c)) 1 c 0 := by
  have hA := hst_privTurns TT XE ws rail trL D.stripL dlL cb Pd lab c Q hPd hports fw D.stripOf htrS hlp hso 1
  have hB := wordNodesFit_expands TT XE (𝐰) c 1 0 hE
  have hC := hlet_privTurns (letterCup := letterCupOf (R := C₀.datum f conj) C₀.lo hd₀)
    (letterCap := letterCapOf (R := C₀.datum f conj) C₀.lo hd₀) rail trL D.stripL dlL cb XE TT (fun _ => rfl)
    (fun a => readSlots_letterCupOf _ _ a) (fun _ => rfl) (fun a => readSlots_letterCapOf _ _ a) Pd lab c Q hPd
    hports htab hlp 1
  have hD := wordNodesFit_nodeSlotLifts (T := TT) XE (𝐰) (𝐰𝐩)
    (slotLiftsC TT XE (𝐰) (𝐰𝐩) (EvenProg.outPC TT XE (𝐰)) 1 c) (nWord c) c 1 0
    (fun k _ => by rw [Nat.zero_add]) (by omega)
  refine WordNodesFit.mono (fun ρ J off h => ?_) 1 c 0
    (WordNodesFit.and 1 c 0 (WordNodesFit.and 1 c 0 hA hB) (WordNodesFit.and 1 c 0 hC hD))
  obtain ⟨⟨hA', hB'⟩, hC', hD'⟩ := h
  intro l a b hJ hsl _ W hW
  subst hJ
  obtain ⟨j, hlk, -, -⟩ := hA' l a b rfl hsl
  obtain ⟨E', ps', hE'⟩ := hB'
  obtain ⟨e', he', rfl⟩ := table_of_expandVars hE'
  obtain ⟨W', hgood, hW', hleg, hv, rfl⟩ := D.strip l _ _ e' hsl he'
  rw [hW] at hW'
  obtain rfl := Option.some.inj hW'
  have hread : Expr.readLetters (castTarget hv (readFold D.far D.dualL D.nextPort D.gate W
      ((portWordAt (𝐰) a).map C₀.lo))) = W ++ (W.map D.dualL).reverse := by
    have key : ∀ {v'} (h : (W.map D.far ++ (innerPort D.nextPort W ((portWordAt (𝐰) a).map C₀.lo) ++
        (W.map D.dualL).reverse)) = v'), Expr.readLetters (castTarget h (readFold D.far D.dualL D.nextPort D.gate W
          ((portWordAt (𝐰) a).map C₀.lo))) = W ++ (W.map D.dualL).reverse := by
      intro v' h
      subst h
      exact readLetters_readFold_good _ D.gateLaws (D.readSlots_gateOf) hgood _
    exact key hv
  have hwp := turnCoords_eq_readSlots (X := XE) (letterCup := letterCupOf (R := C₀.datum f conj) C₀.lo hd₀)
    (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a) (.table l a b) trivial hE'
  have hL0 := letters_eq_readLetters hE' hwp hC'
  rw [hlk, Option.getD_some] at hL0
  dsimp only at hL0
  have hL := hL0.trans hread
  have hrun := readsInRunAt_castTarget TT hv (readsInRunAt_readFold TT D.far D.dualL D.nextPort D.gate
    D.readSlots_gateOf W ((portWordAt (𝐰) a).map C₀.lo)
    (by rw [innerPort_of_leg TT D.gateLaws W _ hleg]; exact D.gateLaws.perm_leg _ hleg))
  have hρ0 := leftLift_readFoldOut TT D.gateLaws hgood hleg ρ
  rw [hv] at hρ0
  have hρ : leftLift (TT).σ ((portWordAt (𝐰) b).map (XE).letterOf) ρ = ρ := hρ0
  have hls : ((slotLiftsC TT XE (𝐰) (𝐰𝐩) (EvenProg.outPC TT XE (𝐰)) 1 c).getD off []).take
      (decoSelLetters (XE).letterOf (𝐏₀) (stripRefsAt (R₀ := C₀.datum f conj) (𝐏₀) j off)).length =
      runLifts ρ ((decoSelLetters (XE).letterOf (𝐏₀)
        (stripRefsAt (R₀ := C₀.datum f conj) (𝐏₀) j off)).map (TT).σ) := by
    have key := hrun ρ
    rw [hρ0] at key
    rw [hD'.1, nodeSlotLifts_eq_readLifts hE' hwp]
    refine (congrArg (List.take _) key).trans ?_
    rw [hL]
    refine (congrArg (fun w => List.take _ (runLifts ρ (List.map (TT).σ w))) hread).trans ?_
    exact List.take_of_length_le (by rw [length_runLifts, List.length_map])
  have hWl : W.length = (𝐏₀).len j := by
    have h := congrArg List.length hL
    unfold stripRefsAt at h
    split_ifs at h <;>
      simp only [decoSelLetters, List.length_append, List.length_map, List.length_reverse, length_decoWordAt,
        List.length_nil] at h <;> omega
  have hT := typedSelL_stripRefs TT (XE).letterOf tl hreaders₀ (𝐏₀) j off val
    ((slotLiftsC TT XE (𝐰) (𝐰𝐩) (EvenProg.outPC TT XE (𝐰)) 1 c).getD off []) ρ hls
  have hden := letters_den_typedSelL_strip TT (XE).letterOf hreaders₀ (𝐏₀) D.ℓ₀ D.gateLaws hmate tl hdual DT hlo
    ((stripRefsAt (R₀ := C₀.datum f conj) (𝐏₀) j off).map val) (noDupRef_stripRefsAt_map (𝐏₀) j off val)
    ((slotLiftsC TT XE (𝐰) (𝐰𝐩) (EvenProg.outPC TT XE (𝐰)) 1 c).getD off []) ρ W hgood
    (by rw [SymPlGH.Record.Direct.decoSelLetters_map]; exact hL)
    (by rw [SymPlGH.Record.Direct.decoSelLetters_map]; exact hls)
  have hOr : routeOracleExt C₀ f conj rail table₀ TT hreaders₀ (𝐰) (𝐏₀) (𝐭𝐮) val isLeaf c off =
      typedSelL TT (XE).letterOf hreaders₀ (𝐏₀) ((stripRefsAt (R₀ := C₀.datum f conj) (𝐏₀) j off).map val)
        ((slotLiftsC TT XE (𝐰) (𝐰𝐩) (EvenProg.outPC TT XE (𝐰)) 1 c).getD off []) := by
    rw [routeOracleExt_of_lt C₀ f conj rail table₀ TT hreaders₀ (𝐰) (𝐏₀) (𝐭𝐮) val isLeaf c hD'.2]
    unfold tdOracleL tableOracle
    rw [hlk, Option.getD_some]
    rfl
  have hk := len_typedDecoProgram_typedAddr TT (XE).letterOf tl (𝐏₀) j (refLiftZ (𝐏₀) j true ρ)
  have hk' := len_typedDecoProgram_typedAddr TT C₀.lo tl (𝐏₀) j (refLiftZ (𝐏₀) j true ρ)
  rw [hOr]
  rw [hT] at hden ⊢
  unfold stripVal at hden ⊢
  split_ifs at hden ⊢ with h0
  · refine ⟨_, _, rfl, hden, ?_⟩
    simp only [DecoSel.len, List.length_nil]
    omega
  · refine ⟨_, _, rfl, hden, ?_⟩
    simp only [DecoSel.len, List.length_nil]
    omega

end SymPlGH.Paper.Section14Record
