module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootOracleValues
public import SymPlGH.Even.Direct.Route.RouteEnvParts

/-!
# One datum per coordinate and the starts of the turn slots of the oracle (Section 14.10, Lemma 14.47;
Lemma 14.37)

The oracle of the base of the route that fits an expression has one datum per turn coordinate
(`length_routeTurnData_of_fits`, the hypothesis `hlen` of `turnsAtValues_routeOracleExt`): it agrees with the typed
oracle at the word nodes (`routeOracleExt_of_lt`), whose turn data are as long as the coordinates
(`length_turnDataL_of_fits`).

The reading of the start marks (`marksReading`) starts a label at the slot of the variable of its first mark. So when
the label of every reference datum has a first start mark at a reader variable whose label in the tuple is a slot of
the letter of the datum, every reference slot is read at its start variable by the start reader of the route, at the
start of the reading of the marks (`hstart_marksReading`, the hypothesis `hstart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## One datum per coordinate -/

section Fits

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e names dimOf)
  {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))

local notation "𝒳" => C.routeExpansion f conj rail table

local notation "𝒸" => letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))

variable {RT : RecordDatum L} {G : Type} [Group G] [Fintype G] (TL : LiftedLetters RT (C.datum f conj).letters G)
  (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = (C.datum f conj).readerCount a) (ws : WordProgram)
  (Pd : DecoProgram) (turns : List (ℕ × DecoSel (C.datum f conj) ℕ)) (val : ℕ → RT.Perms) (isLeaf : ℕ → Bool)
  (c : CExpr (C.datum f conj).signature)

/-- **The oracle of the base of the route that fits an expression has one datum per turn coordinate.** -/
theorem length_routeTurnData_of_fits {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (tl : Letter → G → Letter)
    (D : DecoReading RT) (Q : CExpr (C.datum f conj).signature → (decoAlg (typedDecoProgram TL (𝒳).letterOf tl Pd) D).Sel → Prop)
    (hfit : OracleFits (turnCoords (𝒳) (𝒸) ws) (decoAlg (typedDecoProgram TL (𝒳).letterOf tl Pd) D)
      (routeOracleExt C f conj rail table TL hreaders₀ ws Pd turns val isLeaf c) Q c 0) :
    (routeTurnData TL tl (𝒳) ws hreaders₀ c turns Pd (turnCoords (𝒳) (𝒸) ws)).length =
      (wordCoords ws (𝒳) (turnCoords (𝒳) (𝒸) ws) c).length := by
  have hfit' := oracleFits_congr c 0 (fun k _ hk => routeOracleExt_of_lt C f conj rail table TL hreaders₀ ws Pd turns
    val isLeaf c (by omega)) hfit
  exact length_turnDataL_of_fits hr hreaders₀ Pd D turns val _ (𝒳) ws (turnCoords (𝒳) (𝒸) ws) Q c hfit'

end Fits

/-! ## The starts of the reference slots -/

section Starts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (a₀ : ℕ × ℕ → Fin R₀.letters)

theorem lookup_of_find? {β : Type} : ∀ (l : List ((ℕ × ℕ) × β)) {lab : ℕ × ℕ} {s : (ℕ × ℕ) × β},
    l.find? (fun s => s.1 == lab) = some s → l.lookup lab = some s.2
  | [], _, _, h => by cases h
  | p :: l, lab, s, h => by
      by_cases hp : p.1 = lab
      · simp only [List.find?_cons, hp, beq_self_eq_true, Option.some.injEq] at h
        subst h
        simp [List.lookup, hp]
      · have h1 : (p.1 == lab) = false := beq_false_of_ne hp
        have h2 : (lab == p.1) = false := beq_false_of_ne (Ne.symm hp)
        simp only [List.find?_cons, h1] at h
        simp only [List.lookup, h2]
        exact lookup_of_find? l h

/-- **The start of every reference slot accepted by `refOff` is read at its start variable by the start reader of the
route, at the reading of the start marks** (the hypothesis `hstart` of `turnsAtValues_routeOracleExt` at
`marksReading`): when the label of every such reference datum has a first start mark at a reader variable whose label
in the tuple is a slot of the letter of the datum. -/
theorem hstart_marksReading {d : ℕ} {c : CExpr R₀.signature} {e : OExpr R₀.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (mk : StartMarks) (lo : Letter → Fin R₀.letters)
    (slot0 : (a : Fin R₀.letters) → Fin (R₀.readerCount a)) (vals : ℕ → R₀.Perms)
    (loT : Letter → Fin RT.letters) (untyped : Fin RT.letters → Fin R₀.letters) (y : List (Fin d))
    (data : List (SlotDatum RT)) (refOff : ℕ × DecoLetter → Bool)
    (hmarks : ∀ (m : ℕ) (dl : ℕ × DecoLetter), data[m]? = some (Sum.inl dl) → refOff dl = true →
      ∃ (s : (ℕ × ℕ) × ℕ) (a : Fin R₀.letters) (π : H),
      mk.1.find? (fun s => s.1 == dl.2.2.1) = some s ∧ (CExpr.liftOffsets T X ws c)[s.2]? = some (some a, π) ∧
      ∃ v : Fin d, y[s.2]? = some v ∧ v.val < R₀.readerCount (untyped (loT dl.2.1))) :
    ∀ (m : ℕ) (dl : ℕ × DecoLetter), data[m]? = some (Sum.inl dl) → refOff dl = true →
      (T.liftKinds 1 e).getD (ps.getD (turnStartVar mk.1 data m) 0) .unit =
          .reader (T.lo (routeStart T X ws c mk a₀ dl.2.2.1).1 (routeStart T X ws c mk a₀ dl.2.2.1).2) ∧
        (y[turnStartVar mk.1 data m]?).map Fin.val =
          some ((marksReading lo slot0 mk.1 y vals).start dl.2.2.1 (untyped (loT dl.2.1))).val := by
  intro m dl hdm hok
  obtain ⟨s, a, π, hfind, hoff, v, hyv, hvlt⟩ := hmarks m dl hdm hok
  have hsv : turnStartVar mk.1 data m = s.2 := by simp [turnStartVar, hdm, hfind]
  have hrs : routeStart T X ws c mk a₀ dl.2.2.1 = (π, a) := by simp [routeStart, hfind, hoff]
  rw [hsv, hrs]
  refine ⟨liftKind_var_of_offset T X ws hE hoff, ?_⟩
  rw [hyv]
  simp only [marksReading, lookup_of_find? mk.1 hfind, Option.bind_some, hyv, Option.map_some,
    EvenProg.startSlot, dif_pos hvlt]

end Starts

end SymPlGH.Paper.Section14Record
