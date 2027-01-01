module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingSitesAdded
public import SymPlGH.Even.Direct.Route.RouteLiftedNodeInputs
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPos

/-!
# The slots of the tables of a consistent labelling name their labels (Section 14.10; proof of Lemma 14.23)

At a labelling of an expansion consistent at a right lift whose turn slots are the turn tuple, every untwisted entry of
a table forced up to its read layers has labels read from its slots at its own lift (`SlotsSome`,
`slotsSome_of_cons`): the labels of the table node are consistent at the lift of the node and agree with its slots, so
`liftSlotLabels` returns them (`LiftedLetters.liftSlotLabels_eq`). The condition descends along the flow to a subterm
(`slotsSome_subFlow`). This is the first clause of the table clause of the private expression at every reached table.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Slots

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (laws : RT.Laws) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (outP : CExpr R₀.signature → H) {d : ℕ}

open Classical in
/-- **The tables name their labels at their slots** at the right lift `ρ` on the turn tuple `τ`: every untwisted
entry of a table has labels read from its slots at the lift of the table node (the first arm of a tensor product at the
left lift of the output of the second). -/
def SlotsSome : H → CExpr R₀.signature → List (Fin d) → Prop
  | ρ, .table l s t, τ =>
      match X.table l (portWordAt ws s) (portWordAt ws t) with
      | some e => if h : Expr.Untwisted T.σ e then (T.liftSlotLabels I laws hreaders ρ e h τ).isSome else True
      | none => True
  | ρ, .comp f g, τ => SlotsSome ρ f (τ.take (nTurns X ws letterCup f)) ∧ SlotsSome ρ g (τ.drop (nTurns X ws letterCup f))
  | ρ, .tensor f g, τ => SlotsSome (permLift (outP g) ρ) f (τ.take (nTurns X ws letterCup f)) ∧
      SlotsSome ρ g (τ.drop (nTurns X ws letterCup f))
  | _, _, _ => True

variable (B : H → Matrix RT.Reg RT.Reg L.K) (hB1 : B 1 = 1) (act : H → RT.Perms → RT.Perms) (hact : ∀ g, act 1 g = g)
  (code : RT.Perms ↪ Fin d) (hr : ∀ a, R₀.readerCount a ≤ d) (hrT : ∀ a, RT.readerCount a ≤ d)
  (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
  (hXU : ∀ l us vs e, X.table l us vs = some e → Expr.Untwisted T.σ e)
  (hXF : ∀ l us vs e, X.table l us vs = some e → ∀ ρ h, ForcedR RT laws (LiftedLetters.typedImage I ρ e h))
  (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)

include hB1 hact hrT hcupX hXU hXF houtP in
/-- **At a labelling consistent at a right lift whose turn slots are the turn tuple, the tables name their labels at
their slots.** -/
theorem slotsSome_of_cons : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2)
      (t : List (Fin d)),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat B act R₀.readerCount ρ E.2.2 ℓ →
      Agrees code hr E.2.2 ℓ (wordCoords ws X (turnCoords X letterCup ws) c) t →
      SlotsSome T I laws hreaders X ws letterCup outP ρ c t
  | .table l s t', E, ps, hE, ρ, ℓ, t, hc, hw => by
      have hE' := hE
      obtain ⟨e, he, rfl, rfl⟩ := LiftedLetters.expandVars_table_inv hE'
      simp only [wordCoords, turnCoords, he] at hw
      have hU := hXU _ _ _ _ he
      have hsl := T.liftSlotLabels_eq I laws hreaders B hB1 act hact code hr hrT ρ e hU (hXF _ _ _ _ he ρ hU) ℓ t hc hw
      simp only [SlotsSome, he, hU, dite_true, hsl, Option.isSome_some]
  | .comp f g, E, ps, hE, ρ, ℓ, t, hc, hw => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v0 e pf v w e' pg hf hg
        split_ifs at hE with hv
        subst hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        have hwb := turnCoords_lt (ws := ws) (letterCup := letterCup) hcupX
        have hw2 := hw
        simp only [wordCoords, arityC_eq ws hf] at hw2
        obtain ⟨hwf, hwg⟩ := agrees_arms code hr (wordCoords_lt ws hwb f hf) hw2
        exact ⟨slotsSome_of_cons f hf ρ ℓ.2.1 _ hc.1 hwf, slotsSome_of_cons g hg ρ ℓ.2.2 _ hc.2.1 hwg⟩
      · exact absurd hE (by simp)
  | .tensor f g, E, ps, hE, ρ, ℓ, t, hc, hw => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        have hwb := turnCoords_lt (ws := ws) (letterCup := letterCup) hcupX
        have hw2 := hw
        simp only [wordCoords, arityC_eq ws hf] at hw2
        obtain ⟨hwf, hwg⟩ := agrees_arms code hr (wordCoords_lt ws hwb f hf) hw2
        have hl : permLift (outP g) ρ = leftLift T.σ v' ρ := by rw [houtP g hg, permLift_wordPerm]
        refine ⟨?_, slotsSome_of_cons g hg ρ ℓ.2.2 _ hc.2.1 hwg⟩
        rw [hl]
        exact slotsSome_of_cons f hf _ ℓ.2.1 _ hc.1 hwf
      · exact absurd hE (by simp)
  | .occ _, _, _, _, _, _, _, _, _ => trivial
  | .read _, _, _, _, _, _, _, _, _ => trivial
  | .select _, _, _, _, _, _, _, _, _ => trivial
  | .identity _, _, _, _, _, _, _, _, _ => trivial
  | .cup _, _, _, _, _, _, _, _, _ => trivial
  | .cap _, _, _, _, _, _, _, _, _ => trivial

end Slots

section SlotsSub

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {I : T.CouponImage mat} {laws : RT.Laws} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {inProgram outP : CExpr R₀.signature → H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool} {y t : List (Fin d)}

/-- **The tables of a subterm reached along the flow name their labels at their slots** when those of the
expression do, at the slices of the turn tuple. -/
theorem slotsSome_subFlow {e : CExpr R₀.signature} {vbe tbe oe : ℕ} {ρe : H} {σe : TSel R₀.readerCount}
    {c : CExpr R₀.signature} {vb tb o : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : SubFlow T hreaders code act inProgram outP X ws letterCup couponOutL tabF carries y t e vbe tbe oe ρe σe c vb tb o ρ σ)
    (τ : List (Fin d)) :
    SlotsSome T I laws hreaders X ws letterCup outP ρ c ((τ.drop tb).take (nTurns X ws letterCup c)) →
      SlotsSome T I laws hreaders X ws letterCup outP ρe e ((τ.drop tbe).take (nTurns X ws letterCup e)) := by
  induction h with
  | here => exact id
  | @compL f g vb tb o ρ σ _ _ ih =>
      intro hs
      have hnt := nTurns_comp X ws letterCup f g
      simp only [SlotsSome] at hs
      rw [hnt, take_loc] at hs
      exact ih hs.1
  | @compR f g vb tb o ρ σ _ _ ih =>
      intro hs
      have hnt := nTurns_comp X ws letterCup f g
      simp only [SlotsSome] at hs
      rw [hnt, drop_loc] at hs
      exact ih hs.2
  | @tensorL f g vb tb o ρ σ _ ih =>
      intro hs
      have hnt := nTurns_tensor X ws letterCup f g
      simp only [SlotsSome] at hs
      rw [hnt, take_loc] at hs
      exact ih hs.1
  | @tensorR f g vb tb o ρ σ _ ih =>
      intro hs
      have hnt := nTurns_tensor X ws letterCup f g
      simp only [SlotsSome] at hs
      rw [hnt, drop_loc] at hs
      exact ih hs.2

end SlotsSub

/-! ## Conditions at every table, with its lift and offsets -/

section TablesAt

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H]
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (outP : CExpr R₀.signature → H)

/-- **A condition at every table node** of an expression, at its lift (the first arm of a tensor product at the left
lift of the output of the second), its first variable and its first turn slot. -/
def TablesAtV (P : H → ℕ → ℕ → ℕ → ℕ × Bool → ℕ × Bool → Prop) : H → CExpr R₀.signature → ℕ → ℕ → Prop
  | ρ, .comp f g, vb, tb => TablesAtV P ρ f vb tb ∧ TablesAtV P ρ g (vb + nVars f) (tb + nTurns X ws letterCup f)
  | ρ, .tensor f g, vb, tb => TablesAtV P (permLift (outP g) ρ) f vb tb ∧
      TablesAtV P ρ g (vb + nVars f) (tb + nTurns X ws letterCup f)
  | ρ, .table l s t, vb, tb => P ρ vb tb l s t
  | _, _, _, _ => True

variable {X ws letterCup outP}

theorem tablesAtV_mono {P Q : H → ℕ → ℕ → ℕ → ℕ × Bool → ℕ × Bool → Prop}
    (hPQ : ∀ ρ vb tb l s t, P ρ vb tb l s t → Q ρ vb tb l s t) :
    ∀ (ρ : H) (c : CExpr R₀.signature) (vb tb : ℕ), TablesAtV X ws letterCup outP P ρ c vb tb →
      TablesAtV X ws letterCup outP Q ρ c vb tb
  | ρ, .comp f g, vb, tb, h => ⟨tablesAtV_mono hPQ ρ f vb tb h.1, tablesAtV_mono hPQ ρ g _ _ h.2⟩
  | ρ, .tensor f g, vb, tb, h => ⟨tablesAtV_mono hPQ _ f vb tb h.1, tablesAtV_mono hPQ ρ g _ _ h.2⟩
  | ρ, .table l s t, vb, tb, h => hPQ ρ vb tb l s t h
  | _, .occ _, _, _, _ | _, .read _, _, _, _ | _, .select _, _, _, _ | _, .identity _, _, _, _
  | _, .cup _, _, _, _ | _, .cap _, _, _, _ => trivial

theorem tablesAtV_and {P Q : H → ℕ → ℕ → ℕ → ℕ × Bool → ℕ × Bool → Prop} :
    ∀ (ρ : H) (c : CExpr R₀.signature) (vb tb : ℕ), TablesAtV X ws letterCup outP P ρ c vb tb →
      TablesAtV X ws letterCup outP Q ρ c vb tb →
      TablesAtV X ws letterCup outP (fun ρ vb tb l s t => P ρ vb tb l s t ∧ Q ρ vb tb l s t) ρ c vb tb
  | ρ, .comp f g, vb, tb, h, h' => ⟨tablesAtV_and ρ f vb tb h.1 h'.1, tablesAtV_and ρ g _ _ h.2 h'.2⟩
  | ρ, .tensor f g, vb, tb, h, h' => ⟨tablesAtV_and _ f vb tb h.1 h'.1, tablesAtV_and ρ g _ _ h.2 h'.2⟩
  | _, .table _ _ _, _, _, h, h' => ⟨h, h'⟩
  | _, .occ _, _, _, _, _ | _, .read _, _, _, _, _ | _, .select _, _, _, _, _ | _, .identity _, _, _, _, _
  | _, .cup _, _, _, _, _ | _, .cap _, _, _, _, _ => trivial

end TablesAt

section TablesAtUse

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {I : T.CouponImage mat} {laws : RT.Laws} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {inProgram outP : CExpr R₀.signature → H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool} {y t : List (Fin d)}

/-- **A condition at every table descends along the flow to a subterm.** -/
theorem tablesAtV_subFlow {P : H → ℕ → ℕ → ℕ → ℕ × Bool → ℕ × Bool → Prop}
    {e : CExpr R₀.signature} {vbe tbe oe : ℕ} {ρe : H} {σe : TSel R₀.readerCount}
    {c : CExpr R₀.signature} {vb tb o : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : SubFlow T hreaders code act inProgram outP X ws letterCup couponOutL tabF carries y t e vbe tbe oe ρe σe c vb tb o ρ σ) :
    TablesAtV X ws letterCup outP P ρ c vb tb → TablesAtV X ws letterCup outP P ρe e vbe tbe := by
  induction h with
  | here => exact id
  | compL _ _ ih => exact fun hs => ih hs.1
  | compR _ _ ih => exact fun hs => ih hs.2
  | tensorL _ ih => exact fun hs => ih hs.1
  | tensorR _ ih => exact fun hs => ih hs.2

/-- **The tables name their labels at the slices of a turn tuple**, table by table. -/
theorem tablesAtV_of_slotsSome (τ : List (Fin d)) :
    ∀ (ρ : H) (c : CExpr R₀.signature) (vb tb : ℕ),
      SlotsSome T I laws hreaders X ws letterCup outP ρ c ((τ.drop tb).take (nTurns X ws letterCup c)) →
      TablesAtV X ws letterCup outP (fun ρ _ tb l s t' => SlotsSome T I laws hreaders X ws letterCup outP ρ
        (.table l s t') ((τ.drop tb).take (nTurns X ws letterCup (.table l s t')))) ρ c vb tb
  | ρ, .comp f g, vb, tb, h => by
      have hnt := nTurns_comp X ws letterCup f g
      simp only [SlotsSome] at h
      rw [hnt, take_loc, drop_loc] at h
      exact ⟨tablesAtV_of_slotsSome τ ρ f vb tb h.1, tablesAtV_of_slotsSome τ ρ g _ _ h.2⟩
  | ρ, .tensor f g, vb, tb, h => by
      have hnt := nTurns_tensor X ws letterCup f g
      simp only [SlotsSome] at h
      rw [hnt, take_loc, drop_loc] at h
      exact ⟨tablesAtV_of_slotsSome τ _ f vb tb h.1, tablesAtV_of_slotsSome τ ρ g _ _ h.2⟩
  | _, .table _ _ _, _, _, h => h
  | _, .occ _, _, _, _ | _, .read _, _, _, _ | _, .select _, _, _, _ | _, .identity _, _, _, _
  | _, .cup _, _, _, _ | _, .cap _, _, _, _ => trivial

end TablesAtUse

section IslandOf

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H]
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {outP : CExpr R₀.signature → H} {d : ℕ}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {leafL : ℕ → Bool} {y t : List (Fin d)}

/-- **The slots of an island core ask their clauses when every table does**, table by table. -/
theorem islandSlots_of_tablesAtV :
    ∀ (ρ : H) (c : CExpr R₀.signature) (vb tb : ℕ),
      TablesAtV X ws letterCup outP (fun ρ vb tb l s t' => ∀ σ : TSel R₀.readerCount,
        (leafL l = true → ∀ j < (portWordAt ws t').length,
          σ.pos (j + 1) = slotVal y (vb - (portWordAt ws t').length + j)) →
        tabC l s t' ρ ((t.drop tb).take (nTurns X ws letterCup (.table l s t'))) σ) ρ c vb tb →
      IslandSlots outP X ws letterCup tabC leafL y t ρ c vb tb
  | ρ, .comp f g, vb, tb, h => ⟨islandSlots_of_tablesAtV ρ f vb tb h.1, islandSlots_of_tablesAtV ρ g _ _ h.2⟩
  | ρ, .tensor f g, vb, tb, h => ⟨islandSlots_of_tablesAtV _ f vb tb h.1, islandSlots_of_tablesAtV ρ g _ _ h.2⟩
  | _, .table _ _ _, _, _, h => h
  | _, .occ _, _, _, _ | _, .read _, _, _, _ | _, .select _, _, _, _ | _, .identity _, _, _, _
  | _, .cup _, _, _, _ | _, .cap _, _, _, _ => trivial

end IslandOf

section Oracle

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {outP : CExpr R₀.signature → H} {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) {A : SelAlg RT} {O : ℕ → A.Sel}
  {Q : CExpr R₀.signature → A.Sel → Prop}

theorem nTurns_eq_turnLen (c : CExpr R₀.signature) :
    nTurns X ws letterCup c = turnLen (turnCoords X letterCup ws) c :=
  length_wordCoords ws c

/-- **The slots of every table of a turn tuple read from a fitting oracle are the slots of its oracle value**, which
satisfies the condition `Q` of the oracle. -/
theorem tablesAtV_oracle (τ : List (Fin d)) :
    ∀ (ρ : H) (c : CExpr R₀.signature) (vb tb w : ℕ), OracleFits (turnCoords X letterCup ws) A O Q c w →
      (τ.drop tb).take (nTurns X ws letterCup c) = oracleTurns hr A O c w →
      TablesAtV X ws letterCup outP (fun _ _ tb l s t' => ∃ σt : A.Sel,
        (τ.drop tb).take (nTurns X ws letterCup (.table l s t')) = selTurns hr (A.den σt) ∧ Q (.table l s t') σt)
        ρ c vb tb
  | ρ, .comp f g, vb, tb, w, hfit, h => by
      have hnt := nTurns_comp X ws letterCup f g
      have hlf : (oracleTurns hr A O f w).length = nTurns X ws letterCup f := by
        rw [length_oracleTurns hr f w hfit.1, nTurns_eq_turnLen]
      have h1 : (τ.drop tb).take (nTurns X ws letterCup f) = oracleTurns hr A O f w := by
        rw [← take_loc τ tb (nTurns X ws letterCup f) (nTurns X ws letterCup g), ← hnt, h]
        simp only [oracleTurns]
        rw [← hlf, List.take_left' rfl]
      have h2 : (τ.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g) =
          oracleTurns hr A O g (w + nWord f) := by
        rw [← drop_loc τ tb (nTurns X ws letterCup f) (nTurns X ws letterCup g), ← hnt, h]
        simp only [oracleTurns]
        rw [← hlf, List.drop_left' rfl]
      exact ⟨tablesAtV_oracle τ ρ f vb tb w hfit.1 h1, tablesAtV_oracle τ ρ g _ _ _ hfit.2 h2⟩
  | ρ, .tensor f g, vb, tb, w, hfit, h => by
      have hnt := nTurns_tensor X ws letterCup f g
      have hlf : (oracleTurns hr A O f w).length = nTurns X ws letterCup f := by
        rw [length_oracleTurns hr f w hfit.1, nTurns_eq_turnLen]
      have h1 : (τ.drop tb).take (nTurns X ws letterCup f) = oracleTurns hr A O f w := by
        rw [← take_loc τ tb (nTurns X ws letterCup f) (nTurns X ws letterCup g), ← hnt, h]
        simp only [oracleTurns]
        rw [← hlf, List.take_left' rfl]
      have h2 : (τ.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g) =
          oracleTurns hr A O g (w + nWord f) := by
        rw [← drop_loc τ tb (nTurns X ws letterCup f) (nTurns X ws letterCup g), ← hnt, h]
        simp only [oracleTurns]
        rw [← hlf, List.drop_left' rfl]
      exact ⟨tablesAtV_oracle τ _ f vb tb w hfit.1 h1, tablesAtV_oracle τ ρ g _ _ _ hfit.2 h2⟩
  | _, .table _ _ _, _, _, w, hfit, h => ⟨O w, h, hfit.2⟩
  | _, .occ _, _, _, _, _, _ | _, .read _, _, _, _, _, _ | _, .select _, _, _, _, _, _
  | _, .identity _, _, _, _, _, _ | _, .cup _, _, _, _, _, _ | _, .cap _, _, _, _, _, _ => trivial

end Oracle

section StripDiag

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d)

/-- **The slots of a strip read as one node forward and then as its genuine dual are on the diagonal of its read cup**: `m` the length of the far word of its target `Y [Aᵛ, Aᵛ, A] Yᵛ`, the slots `i` and `2m − 1 − i`
agree. -/
theorem stripDiag_of_pair [R.PrincipalReaders] (P : DecoProgram) {D : DecoReading R} (hD : DualStarts D) (i : ℕ)
    (g : R.Perms) (v : Word) (n₀ : ℕ) (hlen : 2 * P.len i + n₀ = v.length) (hn₀ : n₀ = 3) :
    ∀ k < (RouteCoupons.farWordOf v).length,
      slotVal (selTurns hr (DecoSel.den P D (.cat (.ref i g true) (.ref i g false)))) k =
        slotVal (selTurns hr (DecoSel.den P D (.cat (.ref i g true) (.ref i g false))))
          (2 * (RouteCoupons.farWordOf v).length - 1 - k) := by
  have hm : (RouteCoupons.farWordOf v).length = P.len i := by
    simp only [RouteCoupons.farWordOf, List.length_take]
    omega
  intro k hk
  rw [hm] at hk ⊢
  obtain ⟨x, h1, h2⟩ := selTurns_den_stripPair_diag hr P hD i g k hk
  simp only [slotVal, h1, h2]

end StripDiag

section Combine

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H]
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {outP : CExpr R₀.signature → H} {d : ℕ}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {leafL stripL : ℕ → Bool} {y t : List (Fin d)}

/-- **The slots of an island core ask their clauses** when the clause of a table follows from three conditions on
its slots (`htab`): one at its lift (`C1`, the labels named at the slots), the diagonal of a strip, and at a leaf its
slots `4j + i` carrying the variable `j` of its decoder; and these three hold at every table. -/
theorem islandSlots_of_three (C1 : H → ℕ → ℕ × Bool → ℕ × Bool → List (Fin d) → Prop)
    (htab : ∀ (ρ : H) (l : ℕ) (s t' : ℕ × Bool) (τ : List (Fin d)) (σ : TSel R₀.readerCount), C1 ρ l s t' τ →
      (leafL l = true → ∀ j < (portWordAt ws t').length, ∀ i < 4, slotVal τ (4 * j + i) = σ.pos (j + 1)) →
      (stripL l = true → ∀ k < (RouteCoupons.farWordOf (portWordAt ws t')).length,
        slotVal τ k = slotVal τ (2 * (RouteCoupons.farWordOf (portWordAt ws t')).length - 1 - k)) →
      tabC l s t' ρ τ σ)
    (ρ : H) (c : CExpr R₀.signature) (vb tb : ℕ)
    (h1 : TablesAtV X ws letterCup outP (fun ρ _ tb l s t' =>
      C1 ρ l s t' ((t.drop tb).take (nTurns X ws letterCup (.table l s t')))) ρ c vb tb)
    (hS : TablesAtV X ws letterCup outP (fun _ _ tb l s t' => stripL l = true →
      ∀ k < (RouteCoupons.farWordOf (portWordAt ws t')).length,
        slotVal ((t.drop tb).take (nTurns X ws letterCup (.table l s t'))) k =
          slotVal ((t.drop tb).take (nTurns X ws letterCup (.table l s t')))
            (2 * (RouteCoupons.farWordOf (portWordAt ws t')).length - 1 - k)) ρ c vb tb)
    (hL : TablesAtV X ws letterCup outP (fun _ vb tb l s t' => leafL l = true →
      ∀ j < (portWordAt ws t').length, ∀ i < 4,
        slotVal ((t.drop tb).take (nTurns X ws letterCup (.table l s t'))) (4 * j + i) =
          slotVal y (vb - (portWordAt ws t').length + j)) ρ c vb tb) :
    IslandSlots outP X ws letterCup tabC leafL y t ρ c vb tb := by
  refine islandSlots_of_tablesAtV ρ c vb tb (tablesAtV_mono ?_ ρ c vb tb (tablesAtV_and ρ c vb tb h1
    (tablesAtV_and ρ c vb tb hS hL)))
  intro ρ' vb' tb' l s t' ⟨hc, hs, hl⟩ σ hσ
  refine htab ρ' l s t' _ σ hc (fun hlf j hj i hi => ?_) hs
  rw [hl hlf j hj i hi, hσ hlf j hj]

end Combine

section StripTables

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {outP : CExpr R₀.signature → H} {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) {A : SelAlg RT}
  {stripL : ℕ → Bool} {Q' : CExpr R₀.signature → A.Sel → Prop} {t : List (Fin d)}

/-- **The slots of every strip read from a fitting oracle under the strip condition are on the diagonal of its read
cup**, when the source of every strip is the enlarged leg of three letters. -/
theorem tablesAtV_stripDiag [RT.PrincipalReaders] (ρ : H) (c : CExpr R₀.signature) (vb tb : ℕ)
    (hO : TablesAtV X ws letterCup outP (fun _ _ tb l s t' => ∃ σt : A.Sel,
        (t.drop tb).take (nTurns X ws letterCup (.table l s t')) = selTurns hr (A.den σt) ∧
          (StripPairW (S := R₀.signature) ws stripL (.table l s t') (A.den σt) ∧ Q' (.table l s t') σt)) ρ c vb tb)
    (h3 : TablesAtV X ws letterCup outP (fun _ _ _ l s _ => stripL l = true → (portWordAt ws s).length = 3) ρ c vb tb) :
    TablesAtV X ws letterCup outP (fun _ _ tb l s t' => stripL l = true →
      ∀ k < (RouteCoupons.farWordOf (portWordAt ws t')).length,
        slotVal ((t.drop tb).take (nTurns X ws letterCup (.table l s t'))) k =
          slotVal ((t.drop tb).take (nTurns X ws letterCup (.table l s t')))
            (2 * (RouteCoupons.farWordOf (portWordAt ws t')).length - 1 - k)) ρ c vb tb := by
  refine tablesAtV_mono ?_ ρ c vb tb (tablesAtV_and ρ c vb tb hO h3)
  intro ρ' vb' tb' l s t' ⟨⟨σt, hτ, hW, _⟩, h3'⟩ hl
  obtain ⟨P, D, i, g, hD, hden, hlen⟩ := hW hl
  rw [hτ, hden]
  exact stripDiag_of_pair hr P hD i g (portWordAt ws t') _ hlen (h3' hl)

end StripTables

/-! ## The leaf condition at the leaves of an island core -/

section LeafCond

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H]
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])

/-- **A subterm at its variables and turn slots**: `e` itself, or reached in an arm of a composite or a tensor
product. -/
inductive SubAtV (e : CExpr R₀.signature) (vbe tbe : ℕ) : CExpr R₀.signature → ℕ → ℕ → Prop
  | here : SubAtV e vbe tbe e vbe tbe
  | compL {f g : CExpr R₀.signature} {vb tb : ℕ} (h : SubAtV e vbe tbe f vb tb) : SubAtV e vbe tbe (.comp f g) vb tb
  | compR {f g : CExpr R₀.signature} {vb tb : ℕ}
      (h : SubAtV e vbe tbe g (vb + nVars f) (tb + nTurns X ws letterCup f)) : SubAtV e vbe tbe (.comp f g) vb tb
  | tensorL {f g : CExpr R₀.signature} {vb tb : ℕ} (h : SubAtV e vbe tbe f vb tb) :
      SubAtV e vbe tbe (.tensor f g) vb tb
  | tensorR {f g : CExpr R₀.signature} {vb tb : ℕ}
      (h : SubAtV e vbe tbe g (vb + nVars f) (tb + nTurns X ws letterCup f)) : SubAtV e vbe tbe (.tensor f g) vb tb

variable {X ws letterCup} {outP : CExpr R₀.signature → H} {d : ℕ} {leafL : ℕ → Bool} {y t : List (Fin d)}

/-- The condition of a leaf table at its slots: its slots `4j + i` carry the variable `j` of its decoder. -/
abbrev LeafCondAt (vb tb : ℕ) (l : ℕ) (s t' : ℕ × Bool) : Prop :=
  leafL l = true → ∀ j < (portWordAt ws t').length, ∀ i < 4,
    slotVal ((t.drop tb).take (nTurns X ws letterCup (.table l s t'))) (4 * j + i) =
      slotVal y (vb - (portWordAt ws t').length + j)

/-- **The leaf condition at an enlarged leaf** from the equations of its slots: the slots `4j + i` of its table, at
the turn offset `tb` of the leaf, carry the read `j` of its decoder, the variable `vb + 1 + j`. -/
theorem leafCond_decoderLeafC (kd : Fin R₀.signature.coupons) (pV pw pe : ℕ × Bool) (pa l : ℕ) (p₁ : ℕ × Bool)
    (hin : R₀.signature.input kd = []) (hZ : (portWordAt ws pw).length = (R₀.signature.output kd).dropLast.length)
    (ρ : H) (vb tb : ℕ)
    (hlen : ∀ j < (portWordAt ws pw).length, ∀ i < 4,
      4 * j + i < nTurns X ws letterCup (CExpr.table (S := R₀.signature) l p₁ pw))
    (heq : leafL l = true → ∀ j < (portWordAt ws pw).length, ∀ i < 4,
      slotVal t (tb + nTurns X ws letterCup (decoderLeafPre kd pV pw pe pa) + (4 * j + i)) = slotVal y (vb + 1 + j)) :
    TablesAtV X ws letterCup outP (fun _ vb tb l s t' => LeafCondAt (ws := ws) (letterCup := letterCup) (leafL := leafL)
      (y := y) (t := t) vb tb l s t') ρ (decoderLeafC kd pV pw pe pa l p₁ pw) vb tb := by
  rw [decoderLeafC_eq]
  refine ⟨?_, ?_⟩
  · -- no table before the leaf table
    simp only [decoderLeafPre, decoderExpr, TablesAtV, and_true, true_and]
  · intro hl j hj i hi
    rw [slotVal_loc _ _ _ (hlen j hj i hi), heq hl j hj i hi, nVars_decoderLeafPre kd pV pw pe pa hin, hZ]
    congr 1
    omega

end LeafCond

section LeafCondBody

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H]
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {outP : CExpr R₀.signature → H} {d : ℕ} {leafL : ℕ → Bool} {y t : List (Fin d)}
  (I : IslandPorts R₀.signature)

/-- **The slot equations of the leaves of a subterm**: at every enlarged leaf reached in it, at its variables `vb₀`
and turn slots `tb₀`, the slots `4j + i` of its table carry the read `j` of its decoder. -/
def LeafEqs (e : CExpr R₀.signature) (vb tb : ℕ) : Prop :=
  ∀ (l kd : ℕ) (kd' : Fin R₀.signature.coupons) (Zw : Word) (k vb₀ tb₀ : ℕ), I.dec l = some kd' →
    SubAtV X ws letterCup (decoderLeafC kd' I.aV (I.wp k) I.empty I.a (I.labDl Zw) (I.wp (k + 1)) (I.wp k)) vb₀ tb₀
      e vb tb →
    (∀ j < (portWordAt ws (I.wp k)).length, ∀ i < 4,
      4 * j + i < nTurns X ws letterCup (CExpr.table (S := R₀.signature) (I.labDl Zw) (I.wp (k + 1)) (I.wp k))) ∧
    (leafL (I.labDl Zw) = true → ∀ j < (portWordAt ws (I.wp k)).length, ∀ i < 4,
      slotVal t (tb₀ + nTurns X ws letterCup (decoderLeafPre kd' I.aV (I.wp k) I.empty I.a) + (4 * j + i)) =
        slotVal y (vb₀ + 1 + j))

/-- **The leaf condition holds at every table of the enlarged recursion of a tree** when the slot equations of its
leaves do: only the leaves are of the class `leafL`. -/
theorem leafCond_islandBody (hSl : ∀ Y, leafL (I.labSl Y) = false) (hDp : leafL I.labDp = false)
    (hdec : ∀ l kd, I.dec l = some kd → R₀.signature.input kd = [])
    (hZ : ∀ l kd k Zw, I.dec l = some kd → (portWordAt ws (I.wp k)).length = (R₀.signature.output kd).dropLast.length ∨
      leafL (I.labDl Zw) = false) :
    ∀ (g : GTree) (k : ℕ) (e : CExpr R₀.signature), islandBody I g k = some e → ∀ (ρ : H) (vb tb : ℕ),
      LeafEqs (X := X) (ws := ws) (letterCup := letterCup) (leafL := leafL) (y := y) (t := t) I e vb tb →
      TablesAtV X ws letterCup outP (fun _ vb tb l s t' => LeafCondAt (ws := ws) (letterCup := letterCup)
        (leafL := leafL) (y := y) (t := t) vb tb l s t') ρ e vb tb
  | .unit, _, _, h => by simp [islandBody] at h
  | .prod a b, k, e, h => by
      intro ρ vb tb hL
      unfold islandBody at h
      cases ha' : islandBody I a k with
      | none =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none => rw [ha', hb] at h; simp at h
          | some eb =>
              rw [ha', hb] at h
              cases h
              exact leafCond_islandBody hSl hDp hdec hZ b _ _ hb ρ vb tb hL
      | some ea =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none =>
              rw [ha', hb] at h
              cases h
              exact leafCond_islandBody hSl hDp hdec hZ a _ _ ha' ρ vb tb hL
          | some eb =>
              rw [ha', hb] at h
              cases h
              refine ⟨fun hl => absurd hl (by rw [hDp]; simp), ?_, ?_⟩
              · exact leafCond_islandBody hSl hDp hdec hZ a _ _ ha' _ _ _
                  fun l kd kd' Zw k' vb₀ tb₀ hd hs => hL l kd kd' Zw k' vb₀ tb₀ hd (.compR (.tensorL hs))
              · exact leafCond_islandBody hSl hDp hdec hZ b _ _ hb _ _ _
                  fun l kd kd' Zw k' vb₀ tb₀ hd hs => hL l kd kd' Zw k' vb₀ tb₀ hd (.compR (.tensorR hs))
  | .strip Y c, k, e, h => by
      intro ρ vb tb hL
      unfold islandBody at h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨fun hl => absurd hl (by rw [hSl]; simp), trivial, ?_, trivial⟩
      exact leafCond_islandBody hSl hDp hdec hZ c _ _ he' _ _ _
        fun l kd kd' Zw k' vb₀ tb₀ hd hs => hL l kd kd' Zw k' vb₀ tb₀ hd (.compR (.tensorR (.tensorL hs)))
  | .dec l Z, k, e, h => by
      intro ρ vb tb hL
      unfold islandBody at h
      obtain ⟨kd, hkd, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hlen, heq⟩ := hL l 0 kd Z k vb tb hkd .here
      rcases hZ l kd k Z hkd with hz | hz
      · exact leafCond_decoderLeafC kd I.aV (I.wp k) I.empty I.a (I.labDl Z) (I.wp (k + 1)) (hdec l kd hkd) hz ρ vb tb
          hlen heq
      · refine ⟨?_, fun hl => absurd hl (by rw [hz]; simp)⟩
        simp only [decoderExpr, TablesAtV, and_true, true_and]

end LeafCondBody

section LeafCondEval

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H]
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {outP : CExpr R₀.signature → H} {d : ℕ} {leafL : ℕ → Bool} {y t : List (Fin d)}
  (I : IslandPorts R₀.signature)

/-- **The leaf condition holds at every table of the evaluation of a detached node** (the island core after the leg
of the bank wire, beside the identity of the empty word) when the slot equations of its leaves do. -/
theorem leafCond_islandEval (hSl : ∀ Y, leafL (I.labSl Y) = false) (hDp : leafL I.labDp = false)
    (hCl : leafL I.labCl = false) (hCu : leafL I.labCu = false)
    (hdec : ∀ l kd, I.dec l = some kd → R₀.signature.input kd = [])
    (hZ : ∀ l kd k Zw, I.dec l = some kd → (portWordAt ws (I.wp k)).length = (R₀.signature.output kd).dropLast.length ∨
      leafL (I.labDl Zw) = false)
    {pN : ℕ × Bool} {g : GTree} {c : CExpr R₀.signature} (hc : islandCore I pN g = some c)
    (leg : CExpr R₀.signature) (hleg : (∃ a, leg = .read a) ∨ (∃ a, leg = .select [a]) ∨ ∃ q, leg = .identity q)
    (pE pE' : ℕ × Bool) (ρ : H) (vb tb : ℕ)
    (hL : LeafEqs (X := X) (ws := ws) (letterCup := letterCup) (leafL := leafL) (y := y) (t := t) I
      (.tensor (.identity pE) (.comp (.tensor leg (.identity pE')) c)) vb tb) :
    TablesAtV X ws letterCup outP (fun _ vb tb l s t' => LeafCondAt (ws := ws) (letterCup := letterCup)
      (leafL := leafL) (y := y) (t := t) vb tb l s t') ρ
      (.tensor (.identity pE) (.comp (.tensor leg (.identity pE')) c)) vb tb := by
  unfold islandCore at hc
  obtain ⟨body, hbody, rfl⟩ := Option.map_eq_some_iff.mp hc
  have hl0 : TablesAtV X ws letterCup outP (fun _ vb tb l s t' => LeafCondAt (ws := ws) (letterCup := letterCup)
      (leafL := leafL) (y := y) (t := t) vb tb l s t') (permLift (outP (.comp (.tensor leg (.identity pE'))
        (.comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) body)))) ρ) (.identity pE) vb tb := trivial
  refine ⟨hl0, ⟨?_, trivial⟩, fun hl => absurd hl (by rw [hCl]; simp), fun hl => absurd hl (by rw [hCu]; simp), ?_⟩
  · rcases hleg with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨q, rfl⟩ <;> trivial
  · exact leafCond_islandBody I hSl hDp hdec hZ g 0 body hbody _ _ _
      fun l kd kd' Zw k vb₀ tb₀ hd hs => hL l kd kd' Zw k vb₀ tb₀ hd (.tensorR (.compR (.compR (.compR hs))))

end LeafCondEval

section SubAtTrans

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}

/-- **A subterm of a subterm is a subterm**, at the same offsets. -/
theorem SubAtV.trans {d e c : CExpr R₀.signature} {vbd tbd vbe tbe vb tb : ℕ}
    (h₁ : SubAtV X ws letterCup d vbd tbd e vbe tbe) (h₂ : SubAtV X ws letterCup e vbe tbe c vb tb) :
    SubAtV X ws letterCup d vbd tbd c vb tb := by
  induction h₂ with
  | here => exact h₁
  | compL _ ih => exact .compL ih
  | compR _ ih => exact .compR ih
  | tensorL _ ih => exact .tensorL ih
  | tensorR _ ih => exact .tensorR ih

variable {d : ℕ} {leafL : ℕ → Bool} {y t : List (Fin d)}

/-- **The slot equations of the leaves of a site from those of the whole expression**: a leaf reached in the site
is reached in the expression at the same offsets. -/
theorem leafEqs_of_root (I : IslandPorts R₀.signature) {e c : CExpr R₀.signature} {vb tb vbc tbc : ℕ}
    (hsub : SubAtV X ws letterCup e vb tb c vbc tbc)
    (hroot : LeafEqs (X := X) (ws := ws) (letterCup := letterCup) (leafL := leafL) (y := y) (t := t) I c vbc tbc) :
    LeafEqs (X := X) (ws := ws) (letterCup := letterCup) (leafL := leafL) (y := y) (t := t) I e vb tb :=
  fun l kd kd' Zw k vb₀ tb₀ hd hs => hroot l kd kd' Zw k vb₀ tb₀ hd (hs.trans hsub)

end SubAtTrans

section PosOf

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}

/-- **A subterm at its offsets is at a position of the expression** (`PosAt`, the position of `leafSlot_eq`), with the
same first variable. -/
theorem posAt_of_subAtV {c d e : CExpr R₀.signature} {vbd tbd vbe tbe : ℕ}
    (h : SubAtV X ws letterCup d vbd tbd e vbe tbe) :
    ∀ {o i : ℕ}, PosAt c e o i vbe → ∃ o' i', PosAt c d o' i' vbd := by
  induction h with
  | here => exact fun hp => ⟨_, _, hp⟩
  | compL _ ih => exact fun hp => ih hp.compL
  | compR _ ih => exact fun hp => ih hp.compR
  | tensorL _ ih => exact fun hp => ih hp.tens_l
  | tensorR _ ih => exact fun hp => ih hp.tens_r

end PosOf

end SymPlGH.Paper.Section14Record
