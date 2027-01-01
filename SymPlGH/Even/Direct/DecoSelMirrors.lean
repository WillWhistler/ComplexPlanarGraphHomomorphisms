module

public import SymPlGH.Even.Direct.Typed.TypedSelLifts
public import SymPlGH.Even.Direct.Route.RouteNormP
public import SymPlGH.Even.Direct.MidSegKeys
public import SymPlGH.Evaluation.Odd.Record.MirrorDatum

/-!
# Selected words over a datum read over the datum with mirrors

Lemma 14.37 (the values of the oracle at the word nodes), read along the embedding of the coupons of a
datum into the datum with mirrors Lemma 17.24, which keeps the letters and their readers.

A selected word over a decorated program reads only the letters and the readers of the datum, so it is a selected
word over the datum with mirrors (`DecoSel.toMirrors`), with the same references. The splits of the values at the read
cups, caps and strips (`normAt_toMirrors`), the oracle of a listed table (`tableOracle_toMirrors`) and the typed oracle
at the lifts (`tdOracleL_toMirrors`) are read the same way over both data.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {G : Type}

/-- **A selected word over a datum as a selected word over the datum with mirrors**, which has the same letters and
readers. -/
def DecoSel.toMirrors : DecoSel R G → DecoSel R.withMirrors G
  | .lit s => .lit s
  | .ref i g b => .ref i g b
  | .cat x y => .cat (DecoSel.toMirrors x) (DecoSel.toMirrors y)
  | .dupRef s i g b => .dupRef s i g b

/-- Passing a selection to the datum with mirrors is injective. -/
theorem DecoSel.toMirrors_injective : ∀ {σ τ : DecoSel R G}, σ.toMirrors = τ.toMirrors → σ = τ
  | .lit _, .lit _, h => by cases h; rfl
  | .ref _ _ _, .ref _ _ _, h => by cases h; rfl
  | .cat x y, .cat x' y', h => by
      simp only [DecoSel.toMirrors, DecoSel.cat.injEq] at h
      rw [DecoSel.toMirrors_injective h.1, DecoSel.toMirrors_injective h.2]
  | .dupRef _ _ _ _, .dupRef _ _ _ _, h => by cases h; rfl
  | .lit _, .ref _ _ _, h => by cases h
  | .lit _, .cat _ _, h => by cases h
  | .lit _, .dupRef _ _ _ _, h => by cases h
  | .ref _ _ _, .lit _, h => by cases h
  | .ref _ _ _, .cat _ _, h => by cases h
  | .ref _ _ _, .dupRef _ _ _ _, h => by cases h
  | .cat _ _, .lit _, h => by cases h
  | .cat _ _, .ref _ _ _, h => by cases h
  | .cat _ _, .dupRef _ _ _ _, h => by cases h
  | .dupRef _ _ _ _, .lit _, h => by cases h
  | .dupRef _ _ _ _, .ref _ _ _, h => by cases h
  | .dupRef _ _ _ _, .cat _ _, h => by cases h

/-- Passing a selection to the datum with mirrors keeps its references. -/
theorem DecoSel.refs_toMirrors (σ : DecoSel R G) : σ.toMirrors.refs = σ.refs := by
  induction σ with
  | lit _ => rfl
  | ref _ _ _ => rfl
  | cat x y hx hy => simp only [DecoSel.toMirrors, DecoSel.refs, hx, hy]
  | dupRef _ _ _ _ => rfl

/-- Passing to the datum with mirrors commutes with mapping. -/
theorem DecoSel.map_toMirrors {G' : Type} (f : G → G') (σ : DecoSel R G) :
    σ.toMirrors.map f = (σ.map f).toMirrors := by
  induction σ with
  | lit _ => rfl
  | ref _ _ _ => rfl
  | cat x y hx hy => simp only [DecoSel.toMirrors, DecoSel.map, hx, hy]
  | dupRef _ _ _ _ => rfl

/-- Passing to the datum with mirrors commutes with concatenation. -/
theorem DecoSel.catAll_toMirrors (l : List (DecoSel R G)) :
    (DecoSel.catAll l).toMirrors = DecoSel.catAll (l.map DecoSel.toMirrors) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [DecoSel.catAll, DecoSel.toMirrors, List.map_cons, ih]

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH.Evaluation.Odd.Record

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {G : Type}

/-- Passing to the datum with mirrors keeps the middle references. -/
theorem midRefs_toMirrors (len : ℕ → ℕ) (σ : DecoSel R G) : midRefs len σ.toMirrors = midRefs len σ := by
  unfold midRefs
  rw [DecoSel.refs_toMirrors]

/-- The cup segments pass to the cup segments over the datum with mirrors. -/
theorem cupSegs_toMirrors (ks : List (ℕ × Bool × G)) :
    (cupSegs (R := R) ks).toMirrors = cupSegs (R := R.withMirrors) ks := by
  unfold cupSegs
  rw [DecoSel.catAll_toMirrors, List.map_append, List.map_map, List.map_map]
  rfl

/-- The cap segments pass to the cap segments over the datum with mirrors. -/
theorem capSegs_toMirrors (ks : List (ℕ × Bool × G)) :
    (capSegs (R := R) ks).toMirrors = capSegs (R := R.withMirrors) ks := by
  unfold capSegs
  rw [DecoSel.catAll_toMirrors, List.map_append, List.map_map, List.map_map]
  rfl

/-- The concatenated references pass to those over the datum with mirrors. -/
theorem refsCat_toMirrors (rs : List (ℕ × G × Bool)) :
    (refsCat (R := R) rs).toMirrors = refsCat (R := R.withMirrors) rs := by
  unfold refsCat
  rw [DecoSel.catAll_toMirrors, List.map_map]
  rfl

/-- **The splits of a value at the read cups, caps and strips read over the datum with mirrors.** -/
theorem normAt_toMirrors (len : ℕ → ℕ) (k : ℕ) (σ : DecoSel R G) :
    normAt len k σ.toMirrors = (normAt len k σ).toMirrors := by
  unfold normAt
  split_ifs
  · unfold cupNorm cupMidKeys
    rw [cupSegs_toMirrors, midRefs_toMirrors, DecoSel.refs_toMirrors]
  · unfold capNorm capMidKeys
    rw [capSegs_toMirrors, midRefs_toMirrors, DecoSel.refs_toMirrors]
  · unfold stripNorm
    rw [DecoSel.refs_toMirrors, midRefs_toMirrors]
    split_ifs
    · rfl
    · simp only [DecoSel.toMirrors, refsCat_toMirrors]
  · rfl

/-- The entries of a listed table read over the datum with mirrors. -/
def turnsToMirrors (turns : List (ℕ × DecoSel R G)) : List (ℕ × DecoSel R.withMirrors G) :=
  turns.map fun p => (p.1, p.2.toMirrors)

/-- Looking up mirrored turns is looking up and passing to mirrors. -/
theorem lookup_turnsToMirrors (turns : List (ℕ × DecoSel R G)) (off : ℕ) :
    (turnsToMirrors turns).lookup off = (turns.lookup off).map DecoSel.toMirrors := by
  induction turns with
  | nil => rfl
  | cons p turns ih =>
      rcases p with ⟨a, σ⟩
      unfold turnsToMirrors at ih ⊢
      simp only [List.map_cons, List.lookup]
      cases h : off == a
      · simp only
        exact ih
      · simp only [Option.map_some]

/-- Looking up mirrored turns with default is the mirrored lookup with default. -/
theorem getD_lookup_turnsToMirrors (turns : List (ℕ × DecoSel R G)) (off : ℕ) :
    ((turnsToMirrors turns).lookup off).getD (.lit []) = ((turns.lookup off).getD (.lit [])).toMirrors := by
  rw [lookup_turnsToMirrors]
  cases turns.lookup off <;> rfl

/-- **A key of a listed table reads one node forward and then as its dual over the datum with mirrors exactly when it
does over the datum.** -/
theorem getD_lookup_turnsToMirrors_iff (turns : List (ℕ × DecoSel R ℕ)) (off n : ℕ) :
    ((turnsToMirrors turns).lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) ↔
      (turns.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) := by
  rw [getD_lookup_turnsToMirrors]
  constructor
  · intro h
    exact DecoSel.toMirrors_injective (h.trans rfl)
  · intro h
    rw [h]
    rfl

/-- Normalizing turns commutes with passing to mirrors. -/
theorem normTurns_toMirrors (len : ℕ → ℕ) (kinds : List ℕ) (turns : List (ℕ × DecoSel R G)) :
    normTurns len kinds (turnsToMirrors turns) = turnsToMirrors (normTurns len kinds turns) := by
  unfold normTurns turnsToMirrors
  simp only [List.map_map, Function.comp_def, normAt_toMirrors]

section Oracle

variable {RT : RecordDatum L} {H : Type} [Group H] [Fintype H]

/-- The table oracle of mirrored turns is the mirrored table oracle. -/
theorem tableOracle_toMirrors (turns : List (ℕ × DecoSel R ℕ)) (val : ℕ → RT.Perms) (off : ℕ) :
    tableOracle (turnsToMirrors turns) val off = (tableOracle turns val off).toMirrors := by
  unfold tableOracle
  rw [getD_lookup_turnsToMirrors, DecoSel.map_toMirrors]

/-- Passing to mirrors keeps the letters of a selection. -/
theorem decoSelLetters_toMirrors (lo : Letter → Fin R.letters) (P : DecoProgram) (σ : DecoSel R G) :
    decoSelLetters (R₀ := R.withMirrors) lo P σ.toMirrors = decoSelLetters lo P σ := by
  induction σ with
  | lit _ => rfl
  | ref _ _ _ => rfl
  | cat x y hx hy =>
      show decoSelLetters (R₀ := R.withMirrors) lo P x.toMirrors ++
        decoSelLetters (R₀ := R.withMirrors) lo P y.toMirrors = _
      rw [hx, hy]
      rfl
  | dupRef _ _ _ _ => rfl

/-- Passing to mirrors keeps the typed selection. -/
theorem typedSelL_toMirrors (T : LiftedLetters RT R.letters H) (lo : Letter → Fin R.letters)
    (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R.readerCount a) (P : DecoProgram) (σ : DecoSel R RT.Perms) :
    ∀ ls, typedSelL (R₀ := R.withMirrors) T lo hreaders P σ.toMirrors ls = typedSelL T lo hreaders P σ ls := by
  induction σ with
  | lit _ => intro ls; rfl
  | ref _ _ _ => intro ls; rfl
  | cat x y hx hy =>
      intro ls
      show DecoSel.cat (typedSelL (R₀ := R.withMirrors) T lo hreaders P x.toMirrors ls)
        (typedSelL (R₀ := R.withMirrors) T lo hreaders P y.toMirrors
          (ls.drop (decoSelLetters (R₀ := R.withMirrors) lo P x.toMirrors).length)) = _
      rw [hx, hy, decoSelLetters_toMirrors]
      rfl
  | dupRef _ _ _ _ => intro ls; rfl

/-- **The typed oracle of a listed table at the lifts is read the same over the datum with mirrors.** -/
theorem tdOracleL_tableOracle_toMirrors (T : LiftedLetters RT R.letters H) (lo : Letter → Fin R.letters)
    (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R.readerCount a) (P : DecoProgram) (len : ℕ → ℕ)
    (kinds : List ℕ) (turns : List (ℕ × DecoSel R ℕ)) (vals : ℕ → RT.Perms) (lifts : List (List H)) (off : ℕ) :
    tdOracleL (R₀ := R.withMirrors) T lo hreaders P (tableOracle (normTurns len kinds (turnsToMirrors turns)) vals)
        lifts off =
      tdOracleL T lo hreaders P (tableOracle (normTurns len kinds turns) vals) lifts off := by
  unfold tdOracleL
  rw [normTurns_toMirrors, tableOracle_toMirrors, typedSelL_toMirrors]

end Oracle

end SymPlGH.Record.Direct
