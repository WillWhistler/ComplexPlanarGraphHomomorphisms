module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLaws
public import SymPlGH.Even.Direct.Route.RouteNodesCores
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkCondsB
public import SymPlGH.Even.Direct.Route.RouteTableLines
public import SymPlGH.Even.Direct.Route.RouteTableWords

/-!
# The condition of the walk of a private expression of `D⁺` at the root (Lemma 14.37)

The walk of a private expression of an entry of `D⁺` starts at the root on the empty term. Its condition there
(`privTDWalkC_root`, the field `hC0` of the walk) comes from the conditions at every node:

* `privQS` at every node (`privQS_nodesFit`: the closed expansion carries a labelling consistent at the lift `1`
  agreeing with the tuple and with the turns of a fitting oracle, whose values at the word nodes have their typed
  letters, shapes and strip values);
* the shapes of the oracle values at the read caps off the rails, the strip pairs and the readings by reference at the
  word nodes;
* the tables of the labels other than the transport label inside the island cores, the strip labels other than the
  transport label, the tables of the cores (`CoreTab`) and the caps outside the cores off the rails.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Blocks

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {d : ℕ} (outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool)

/-- **The conditions at the blocks hold with a weaker condition at the blocks**, the condition at the nodes of the
island cores unchanged. -/
theorem blocksFit_mono_blocks {Qb Qb' Qo : CExpr S → List (Fin d) → ℕ → H → Prop}
    (hQ : ∀ e y off ρ, Qb e y off ρ → Qb' e y off ρ) :
    ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H),
      BlocksFit outP carries isIslandC Qb Qo c y off ρ → BlocksFit outP carries isIslandC Qb' Qo c y off ρ
  | .comp f g, y, off, ρ, h => by
      cases hi : isIslandC (.comp f g) with
      | true =>
          rw [blocksFit_island outP carries isIslandC hi] at h ⊢
          exact h
      | false =>
          cases ho : occReadNode carries f g with
          | true =>
              rw [blocksFit_occRead outP carries isIslandC hi ho] at h ⊢
              exact hQ _ _ _ _ h
          | false =>
              rw [blocksFit_comp outP carries isIslandC hi ho] at h ⊢
              exact ⟨blocksFit_mono_blocks hQ f _ _ _ h.1, blocksFit_mono_blocks hQ g _ _ _ h.2⟩
  | .tensor f g, _, _, _, h => ⟨blocksFit_mono_blocks hQ f _ _ _ h.1, blocksFit_mono_blocks hQ g _ _ _ h.2⟩
  | .occ _, _, _, _, h => hQ _ _ _ _ h
  | .read _, _, _, _, h => hQ _ _ _ _ h
  | .select _, _, _, _, h => hQ _ _ _ _ h
  | .table _ _ _, _, _, _, h => hQ _ _ _ _ h
  | .identity _, _, _, _, h => hQ _ _ _ _ h
  | .cup _, _, _, _, h => hQ _ _ _ _ h
  | .cap _, _, _, _, h => hQ _ _ _ _ h

end Blocks

section Root

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  {C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)} {L : ExactFieldPresentation} [StarRing L.K]
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (C.datum f conj).Laws}
  {C₀ : EvenDatumCore K' e names dimOf} {Bm : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}
  {M : MoritaLines (C.datum f conj) laws} {rail : Letter → Bool}
  {table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo))}
  {Tr : ReplayTable L.K} {NT : NodeTables (C₀.datum f conj).signature} {states : Set MacroState}
  {D : RouteIslandC C₀ C f conj s laws Bm M rail table₀ Tr NT states}
  {readers : Fin (C₀.datum f conj).letters → ℕ}
  {hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a}
  {un : Fin (C.datum f conj).letters → Fin (C₀.datum f conj).letters}
  {hun : ∀ x, (C.datum f conj).readerCount x = readers (un x)}
  {act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms}
  {PT : DecoProgram} {DT : DecoReading (C.datum f conj)} {hunlo : ∀ l a, un ((routeLiftedU C f conj s C₀).lo l a) = a}
  {hS : (routeLiftedU C f conj s C₀).ActsOnSorts readers hreaders act}
  {hcons : ∀ (a : ℕ) (m : (C.datum f conj).Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    (routeLiftedU C f conj s C₀).word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un)
      (refLift (routeLiftedU C f conj s C₀) un PT DT a b)}
  {hd₀ : ∀ a, C₀.lo (dualLetter a) = (C₀.datum f conj).dual (C₀.lo a)} {ws : WordProgram} {trLabel : ℕ} {d : ℕ}
  {hr : ∀ a, (C.datum f conj).readerCount a ≤ d} {code : (C.datum f conj).Perms ↪ Fin d}
  {A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}
  {lo' : Letter → Fin (C.datum f conj).letters} {tl : Letter → Equiv.Perm V → Letter} {hrL : ∀ a, readers a ≤ d}
  {wp : CExpr (C₀.datum f conj).signature → List ℕ}

set_option hygiene false in
local notation "TT" => routeLiftedU C f conj s C₀
set_option hygiene false in
local notation "XE" => datumExpansionAt (R := C₀.datum f conj) C₀.lo hd₀ rail table₀
set_option hygiene false in
local notation "OPX" => EvenProg.outPC (routeLiftedU C f conj s C₀) (datumExpansionAt (R := C₀.datum f conj) C₀.lo hd₀
  rail table₀) ws

/-- **`privQS` holds at every node from the root** (`routeQt_nodesFit`,
`nodesFit_wordNodes`): the closed expansion carries a labelling consistent at the lift `1` agreeing with the tuple and
with the turns of an oracle fitting the expression at the offset `0`, whose values at the word nodes other than the
caps have their typed letters and shapes, and whose values at the word nodes are the strip oracle values of the
island data. -/
theorem privQS_nodesFit
    (hwb : ∀ c : CExpr (C₀.datum f conj).signature, IsWordNode c → ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v}
      {ps : List ℕ}, CExpr.expandVars XE ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    (Or Ir : ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms) {Qw : CExpr (C₀.datum f conj).signature →
      (decoAlg PT DT).Sel → Prop}
    {c : CExpr (C₀.datum f conj).signature} {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars XE ws c = some (E, ps)) (y : List (Fin d))
    (ℓ : Expr.Labels (C.datum f conj).Perms readers E.2.2)
    (hc : (C.datum f conj).LiftConsistentNode laws (TT).dim (TT).σ ((TT).passage laws) (routeMat C₀ f conj) A act
      readers 1 E.2.2 ℓ)
    (hy : Agrees code hrL E.2.2 ℓ ps y) (hfit : OracleFits wp (decoAlg PT DT) Or Qw c 0)
    (hw : Agrees code hrL E.2.2 ℓ (wordCoords ws XE wp c) (oracleTurns hr (decoAlg PT DT) Or c 0))
    (hO : RouteOracleTyped TT PT DT C₀.lo hd₀ rail table₀ ws trLabel lo' tl Or Ir 1 c 0)
    (hSO : WordNodesFit TT XE ws (routeStripOracle D ws trLabel PT DT Or) 1 c 0) :
    NodesFit OPX (privQS D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp Or Ir) c y 0 1 :=
  nodesFit_wordNodes (T := TT) (lo₀ := C₀.lo) (hd₀ := hd₀) (rail := rail) (table₀ := table₀) (ws := ws) c y 0 1
    (routeQt_nodesFit TT readers act PT DT C₀.lo hd₀ rail table₀ ws trLabel hr code A lo' tl hrL wp hwb Or Ir c hE 1 ℓ
      y 0 hc hy hfit hw hO) hSO

/-- **The condition of the walk of a private expression at the root** (the field `hC0`): on the empty term of an expression with the empty input word, from `privQS`, the shapes
at the read caps off the rails, the transport tables on line letters, and the strip pairs and readings by reference at
every node, the tables of the labels other than the transport label inside the island cores, the strip labels other
than the transport label, the tables of the cores and the caps outside the cores off the rails. -/
theorem privTDWalkC_root (loW : Letter → Fin (C₀.datum f conj).letters) (P : DecoProgram)
    (hrtD : ∀ (l : Equiv.Perm V) (σ : DecoSel (C.datum f conj) (C.datum f conj).Perms), EvenProg.NoDupRef σ →
      untypeSel readers un hun (DecoSel.den PT DT (retypeRef TT readers hreaders un hun act PT DT loW P l σ)) =
        untypeSel readers un hun (DecoSel.den PT DT σ))
    (carriesC : Fin (C₀.datum f conj).signature.coupons → Bool)
    (Or Ir : ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms) {c : CExpr (C₀.datum f conj).signature}
    {y : List (Fin d)}
    (hN : NodesFit OPX (privQS D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp Or Ir) c y 0 1)
    (hCap : NodesFit OPX (CapShapeQ TT ws C₀.lo tl PT trLabel rail Or Ir) c y 0 1)
    (hTL : NodesFit OPX (fun t _ _ _ => privTransLine hd₀ ws trLabel D t) c y 0 1)
    (hSR : NodesFit OPX (fun t _ off _ => IsWordNode t → StripPairW ws D.stripL t (DecoSel.den PT DT (Or off)) ∧
      StripRefAt ws PT (fun y => un (DT.lo y)) D.stripL D.stripOf t (Or off)) c y 0 1)
    (hsc : ∀ l, D.stripL l = true → l ≠ trLabel)
    (hin : CExpr.CoreTablesIn (fun l => decide (l ≠ trLabel)) (isIslandC D.closeL) c)
    (hct : ∀ J, COccurs J c → isIslandC D.closeL J = true → ∀ g, COccurs g J →
      CoreTab D.closeL D.localL D.stripL D.leafL D.Zs ws trLabel g)
    (hcaps : CExpr.CapsOffRailsC (isIslandC D.closeL) ws rail c)
    (h0 : ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps : List ℕ}, CExpr.expandVars XE ws c = some (E, ps) →
      E.1 = []) :
    TDWalkC TT readers hreaders un hun act PT DT hunlo hS hcons loW P hrtD XE ws OPX carriesC (isIslandC D.closeL)
      (fun t y off ρ => privQn D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp Or Ir t y off ρ ∧
        isStripT D.stripL trLabel t = false ∧ TDLeafOK trLabel t)
      (privQb D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp Or Ir)
      (privQo D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp un Or Ir) c y 0 1 1 1
      ((liftSelRelift TT readers hreaders un hun act PT DT hunlo hS hcons loW P hrtD).lit []) := by
  have hQ := nodesFit_conj OPX c y 0 1 (nodesFit_conj OPX c y 0 1 hN (nodesFit_conj OPX c y 0 1 hCap hTL)) hSR
  have B1 := nodesFitB_noStrip OPX (isIslandC D.closeL) trLabel (stripL := D.stripL)
    (coreL := fun l => decide (l ≠ trLabel)) (fun l hl => decide_eq_true (hsc l hl)) c y 0 1 hin hQ
  have B2 := nodesFitB_tdLeafOK OPX (isIslandC D.closeL) (coreL := fun l => decide (l ≠ trLabel)) trLabel
    (fun l hl => decide_eq_true hl) _ _ c y 0 1 hin B1
  have B3 := nodesFitB_mono_cores OPX (isIslandC D.closeL) _ _
    (fun t y off ρ => privQo D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp un Or Ir t y off ρ) c y 0 1
    (fun J hJ hi g _ _ _ hg h => ⟨h.1.1, hct J hJ hi g hg, h.2⟩) B2
  refine tdWalkC_root TT readers hreaders un hun act PT DT hunlo hS hcons loW P hrtD XE ws OPX carriesC
    (isIslandC D.closeL) 1 1 ?_ ?_ h0
  · exact nodesFitB_mono_left OPX (isIslandC D.closeL) _ _ _
      (fun _ _ _ _ h => ⟨⟨h.1.1.1.1, h.1.1.1.2⟩, h.1.2, h.2⟩) c y 0 1 B3
  · have hB1 := blocksFit_of_nodesFitB OPX carriesC (isIslandC D.closeL) _
      (fun t y off ρ => privQS D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp Or Ir t y off ρ ∧
        CapShapeQ TT ws C₀.lo tl PT trLabel rail Or Ir t y off ρ) _
      (fun _ _ _ _ h => ⟨h.1.1.1.1, h.1.1.1.2.1⟩) c y 0 1 B3
    have hB2 := blocksFit_and OPX carriesC (isIslandC D.closeL) _ _ _ _ c y 0 1 hB1
      (blocksFit_capsOff (isIslandC D.closeL) ws rail OPX carriesC c hcaps y 0 1)
    exact blocksFit_mono_blocks OPX carriesC (isIslandC D.closeL) (fun _ _ _ _ h => ⟨h.1.1, h.2, h.1.2⟩) c y 0 1 hB2

/-- **The facts of the word blocks of the walk of a private expression** (the field
`hCwB`): at a word node where a condition implying the condition of the walk holds, the expansion is its expansion
over the datum (the cap at the block is off the rails), a table entry is a transport (`TDLeafOK`), untwisted, on line
letters (`privTransLine`). -/
theorem privWordBlockFacts (loW : Letter → Fin (C₀.datum f conj).letters) (P : DecoProgram)
    (hrtD : ∀ (l : Equiv.Perm V) (σ : DecoSel (C.datum f conj) (C.datum f conj).Perms), EvenProg.NoDupRef σ →
      untypeSel readers un hun (DecoSel.den PT DT (retypeRef TT readers hreaders un hun act PT DT loW P l σ)) =
        untypeSel readers un hun (DecoSel.den PT DT σ))
    (carriesC : Fin (C₀.datum f conj).signature.coupons → Bool)
    (Or Ir : ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)
    (htabU : ∀ l u v e, table₀ l u v = some e → Expr.Untwisted (TT).σ e)
    {Cx : CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ → Equiv.Perm V → (C.datum f conj).Perms →
      Equiv.Perm V → (liftSelRelift TT readers hreaders un hun act PT DT hunlo hS hcons loW P hrtD).Sel → Prop}
    (hCx : ∀ c y off ρ h t σ, Cx c y off ρ h t σ →
      TDWalkC TT readers hreaders un hun act PT DT hunlo hS hcons loW P hrtD XE ws OPX carriesC (isIslandC D.closeL)
        (fun t y off ρ => privQn D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp Or Ir t y off ρ ∧
          isStripT D.stripL trLabel t = false ∧ TDLeafOK trLabel t)
        (privQb D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp Or Ir)
        (privQo D readers act PT DT hd₀ ws trLabel hr code A lo' tl hrL wp un Or Ir) c y off ρ h t σ) :
    ∀ c y off ρ h t σ, IsWordNode c → Cx c y off ρ h t σ →
      WordBlockFacts M TT XE ws C₀.lo hd₀ table₀ (fun c ρ off => IsWordNode c ∧ ∃ y h t σ, Cx c y off ρ h t σ) c ρ
        off := by
  intro c y off ρ h t σ hw hC _
  have hT := hCx c y off ρ h t σ hC
  refine ⟨expandVars_datumExpansionAt_of_capOff C₀.lo hd₀ rail table₀ ws hw
      (fun q hq => (blocksFit_word OPX carriesC (isIslandC D.closeL) hw hT.2.1).2.1 q hq), ?_, ⟨hw, y, h, t, σ, hC⟩⟩
  intro l a b hc E ps hE
  subst hc
  have hq := NodesFitB.here OPX (isIslandC D.closeL) _ y off ρ hT.1
  refine ⟨?_, hq.1.2.2 l a b rfl hq.2.2 hE⟩
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
  obtain ⟨e, he, rfl, rfl⟩ := hE
  exact htabU _ _ _ e he

/-- **The output words of the tables of a private expression other than the transports and the strips are bounded**
(the field `hLWtab`): such a table lies in an island core, where it is a closure or local coupon of the
island data, bounded by the bound of its ports, or a leaf coupon on one of the words of the leaves. -/
theorem privTableWord_le {c : CExpr (C₀.datum f conj).signature} (LW : ℕ)
    (hin : CExpr.CoreTablesIn (fun l => decide (l ≠ trLabel)) (isIslandC D.closeL) c)
    (hct : ∀ J, COccurs J c → isIslandC D.closeL J = true → ∀ g, COccurs g J →
      CoreTab D.closeL D.localL D.stripL D.leafL D.Zs ws trLabel g)
    (hK : D.K ≤ LW) :
    ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → l ≠ trLabel → D.stripL l = false → ∀ e',
      table₀ l (portWordAt ws a) (portWordAt ws b) = some e' → (portWordAt ws b).length ≤ LW :=
  tableWord_le_of_cores table₀ ws trLabel D.closeL D.localL D.stripL D.leafL (isIslandC D.closeL) D.Zs D.K LW c hin
    (fun J hJ hi l a b he => hct J hJ hi _ he) D.hout D.K_leaf hK

end Root

end SymPlGH.Paper.Section14Record
