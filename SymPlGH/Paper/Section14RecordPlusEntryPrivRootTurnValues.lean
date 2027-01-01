module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesOracle

/-!
# The turn tuple of the oracle of the route at the values of the decorations (Section 14.10, Lemma 14.47;
Lemma 14.37)

As `turnValuesAt_plusOracleR`, for the oracle of the base of the route (`routeOracleExt`) over the expansion with a
table and a rail: at the values in `G ⋊ H` of the leaves of a list of group words for the decorations and the members
after the decorations, the turn tuple read from the oracle is at the values of the products of the members and the
decorations of its slots (`turnValuesAt_routeOracleExt`, from `turnValuesAt_typed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e names dimOf)
  {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))

local notation "𝒳" => C.routeExpansion f conj rail table

local notation "𝒸" => letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))

variable {RT : RecordDatum L} {G : Type} [Group G] [Fintype G] (TL : LiftedLetters RT (C.datum f conj).letters G)
  (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = (C.datum f conj).readerCount a) (ws : WordProgram)
  (Pd : DecoProgram) (turns : List (ℕ × DecoSel (C.datum f conj) ℕ)) (isLeaf : ℕ → Bool)
  (c : CExpr (C.datum f conj).signature)

/-- **The lifts of the turn coordinates of the word nodes of an expression of the route**, read at the right lift `1`. -/
abbrev routeSlotLifts : List (List G) :=
  slotLiftsC TL 𝒳 ws (turnCoords 𝒳 𝒸 ws) (EvenProg.outPC TL 𝒳 ws) 1 c

/-- **The oracle of the base of the route reads the turn tuple of the typed oracle at the lifts of the turn
coordinates.** -/
theorem oracleTurns_routeOracleExt {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (PT : DecoProgram) (DT : DecoReading RT)
    (val : ℕ → RT.Perms) :
    oracleTurns hr (decoAlg PT DT) (routeOracleExt C f conj rail table TL hreaders₀ ws Pd turns val isLeaf c) c 0 =
      oracleTurns hr (decoAlg PT DT) (tdOracleL TL (𝒳).letterOf hreaders₀ Pd (tableOracle turns val)
        (routeSlotLifts C f conj rail table TL ws c)) c 0 :=
  oracleTurns_congr c 0 fun k _ hk =>
    routeOracleExt_of_lt _ _ _ _ _ TL hreaders₀ ws Pd turns val _ c (by omega)

variable {loT : Letter → Fin RT.letters} {A : G → Matrix RT.Reg RT.Reg L.K}
  {act : G → RT.Perms → RT.Perms} {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist TL A act (C.datum f conj).readerCount hreaders₀ τ) (st : ℕ × ℕ → G × Fin (C.datum f conj).letters)

/-- **The turn tuple of the oracle of the base of the route is at the values of the products of the members and the
decorations of its slots** (Lemma 14.47): as `turnValuesAt_plusOracleR`, over the expansion of the route with
a table and a rail. -/
theorem turnValuesAt_routeOracleExt [RT.PrincipalReaders] {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
    (hpos : ∀ a, 0 < (C.datum f conj).readerCount a) {tl : Letter → G → Letter}
    (hlo : ∀ x l, loT (tl x l) = TL.lo l ((𝒳).letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ ((𝒳).letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading (C.datum f conj))
    (untyped : Fin RT.letters → Fin (C.datum f conj).letters)
    (hcount : ∀ a, (C.datum f conj).readerCount (untyped a) = RT.readerCount a)
    (base : List GroupWordNode) (hbase : base[0]? = some .one) (leaf : ℕ → RT.Perms × G) (M : ℕ) (κ : ℕ → G)
    (hκ : ∀ i u, TypesNode TL (𝒳).letterOf st (fun h => (pairValue hτ.act hτ.mul base leaf h).right) Pd i u →
      TypesNode TL (𝒳).letterOf st (fun h => (pairValue hτ.act hτ.mul base leaf h).right) Pd i (κ i))
    (htyped : TypedRefsL TL (𝒳).letterOf st (fun h => (pairValue hτ.act hτ.mul base leaf h).right) Pd
      (renameMembers (· + M) turns) (routeSlotLifts C f conj rail table TL ws c) c)
    (kind : ℕ → LabShape RT.letters) (wc ps : List ℕ) (sv : ℕ → ℕ) (y : List (Fin d))
    (hlen : (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns)
      (routeSlotLifts C f conj rail table TL ws c) Pd c 0).length = wc.length) (refOff : ℕ × DecoLetter → Bool)
    (hstart : ∀ m dl, (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns)
        (routeSlotLifts C f conj rail table TL ws c) Pd c 0)[m]? = some (.inl dl) → refOff dl = true →
      kind (ps.getD (sv m) 0) = .reader (TL.lo (st dl.2.2.1).1 (st dl.2.2.1).2) ∧
        (y[sv m]?).map Fin.val = some (D₀.start dl.2.2.1 (untyped (loT dl.2.1))).val) :
    TurnValuesAt (TurnRefOK refOff (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns)
        (routeSlotLifts C f conj rail table TL ws c) Pd c 0)) kind wc ps sv
      (turnValue G τ base Pd (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns)
        (routeSlotLifts C f conj rail table TL ws c) Pd c 0) leaf)
      (turnLit (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns)
        (routeSlotLifts C f conj rail table TL ws c) Pd c 0)) y
      (oracleTurns hr (decoAlg (typedDecoProgram TL (𝒳).letterOf tl Pd)
          (tdReading D₀ loT untyped hcount (fun h => (pairValue hτ.act hτ.mul base leaf h).left) Pd act κ))
        (routeOracleExt C f conj rail table TL hreaders₀ ws Pd turns
          (fun k => (pairValue hτ.act hτ.mul base leaf (k + M)).left) isLeaf c) c 0) := by
  rw [oracleTurns_routeOracleExt C f conj rail table TL hreaders₀ ws Pd turns isLeaf c hr]
  have hval : (fun k => (pairValue hτ.act hτ.mul base leaf (k + M)).left) =
      (fun m => (pairValue hτ.act hτ.mul base leaf m).left) ∘ (· + M) := rfl
  rw [hval, tableOracle_renameMembers]
  exact turnValuesAt_typed hτ st hr hpos hreaders₀ hlo hdual hsd D₀ untyped hcount Pd base hbase leaf κ hκ
    (renameMembers (· + M) turns) (routeSlotLifts C f conj rail table TL ws c) c htyped kind wc ps sv y hlen refOff
    hstart

end SymPlGH.Paper.Section14Record
