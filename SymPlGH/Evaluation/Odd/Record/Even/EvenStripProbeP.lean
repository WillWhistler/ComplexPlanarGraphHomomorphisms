module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripPassP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkWordP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLeafOK
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripMemoL

/-!
# The strip handle of the probe evaluator as a program

Lemma 14.37; at the lifts of the letters, Lemmas 13.25, 14.24 and 14.37.

At a word subdivision whose oracle value is a node of the decorated program followed by its genuine dual
(`StripOracleRef`), the strip handle of the probe evaluator over the decorated program (`stripSHD`) is the stored value
of the node applied to the entries of the child. The program of the handle reads, at the frame of the coupon of the
subdivision:

* the node, the orientation and the members of the two references off the tokens of the oracle value (`stripRefKey`);
* the top label of the child off the records, at the root of the child, four tokens before the root of the composite;
  the root of the composite is the first token after the coupon whose record starts at the coupon (`stripRoot`,
  `stripTop`);
* the letters of the port word of the coupon off the windows of the short port words;
* the tables of the pass of the stored values over the program at the top label of the child (`stripPassProgram`), read at
  the key of the node (`svLookProgram`).

The pass covers the ports of at most `KQ` letters, so the program reads the strip handle at these ports (`stripSHK`);
the hypotheses of the probe evaluator for the decorated strip handle give those for `stripSHK` when the input words of
the subdivisions are at most `KQ` long (`ProbeHyps.toKeyed`). On an environment of the walk holding the program with its
records, its windows and the oracle values, the program is the handle at every subdivision (`stripVPK_run_eq`).

At the lifts the decorated strip handle at the lifts at the ports of at most `KQ` letters (`stripSHKL`) carries the
hypotheses of the probe evaluator at the lifts in the same way (`ProbeHypsL.toKeyed`, `ProbeHypsL.toKeyedAt₂`,
`ProbeHypsL.toKeyedAt`, through the letter updates at the lifts along words of related ports,
`PortNest.stripELF_congr₂`); the statements over the datum are those at the trivial lifts (`stripSHKL_unit`,
`ProbeHyps.ofOneLift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion DecoProgram DecoNode Letter Word portWordAt)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The strip handle at ports of bounded length -/

section Keyed

variable {d : ℕ} (code : R.Perms ↪ Fin d) (ws : SymPlGH.Record.Direct.WordProgram)
  (X : CompressedExpansion R.signature) (P : ProbeTables M hsize Λ val) (PD : DecoProgram) (D : DecoReading R)
  (O : ℕ → DecoSel R R.Perms) (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
  (gateE : Fin R.letters → List (Fin R.letters) → R.Perms → P.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry)
  (idLE : List (Fin R.letters) → R.Perms → P.LEntry) (KQ : ℕ)

/-- **The decorated strip handle at the ports of at most `KQ` letters** (Lemma 14.37): `stripSHD` at
a strip coupon whose
port word has at most `KQ` letters, nothing otherwise. -/
def stripSHK (f i₁ C i₂ : CExpr R.signature) (y : List (Fin d)) (off : ℕ) (h : R.Perms) (sv : DecoSel R R.Perms)
    (c : Fin M.blocks) (xC : Fin M.blocks → P.Entry) : P.Entry :=
  match f with
  | .table l s t =>
      if ((portWordAt ws s).map X.letterOf).length ≤ KQ then
        stripSHD code ws X P PD D O nextPort gateE idE idLE (.table l s t) i₁ C i₂ y off h sv c xC
      else none
  | _ => none

variable (stripL : ℕ → Bool) (stripOf : ℕ → Word → Word → Option (List (Fin R.letters)))
  (Q : CExpr R.signature → (decoAlg PD D).Sel → Prop)

/-- The input word of a composite whose first arm is a table entry is the port word of the entry. -/
theorem expandVars_comp_table_fst {n : ℕ} {S : CouponSignature n} {X' : CompressedExpansion S} {l : ℕ}
    {s t : ℕ × Bool} {g : CExpr S} {E : Σ u v, SymPlGH.Record.Direct.OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X' ws (.comp (.table l s t) g) = some (E, ps)) :
    E.1 = (portWordAt ws s).map X'.letterOf := by
  simp only [CExpr.expandVars] at h
  split at h
  · rename_i u v0 e pf' v w e' pg hf' hg
    simp only [Option.map_eq_some_iff] at hf'
    obtain ⟨e₀, -, he₀⟩ := hf'
    split_ifs at h with hv
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact (congrArg Sigma.fst (Prod.mk.inj he₀).1).symm
  · exact absurd h (by simp)

end Keyed

/-! ## The strip handle at the lifts at ports of bounded length -/

section KeyedL

variable {R₀ : RecordDatum L} {H : Type} [Group H] {readers : Fin R₀.letters → ℕ} {d : ℕ}
  (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr R₀.signature → H)
  (ws : SymPlGH.Record.Direct.WordProgram) (X : CompressedExpansion R₀.signature)
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  (AL : LiftSelAlg R₀.letters readers R.Perms H mv) (P : ProbeTables M hsize Λ val) (PD : DecoProgram)
  (D : DecoReading R) (O : ℕ → DecoSel R R.Perms) (lift : Fin R₀.letters → H)
  (far dualL : Fin R₀.letters → Fin R₀.letters)
  (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)) (wl : Letter → Fin R₀.letters)
  (sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b)))
  (refL : ℕ → Bool → H) (gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → R.Perms → H → P.LEntry)
  (idEL : (Σ a : Fin R₀.letters, Fin (readers a)) → R.Perms → H → H → Fin M.blocks → P.Entry)
  (idLEL : List (Fin R₀.letters) → H → R.Perms → H → P.LEntry) (KQ : ℕ)

/-- **The decorated strip handle at the lifts at the ports of at most `KQ` letters** (Lemma 14.37):
`stripSHDL` at a strip coupon whose port word has at most `KQ` letters, nothing otherwise. -/
def stripSHKL (f i₁ C i₂ : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H)
    (sv : AL.Sel) (c : Fin M.blocks) (xC : Fin M.blocks → P.Entry) : P.Entry :=
  match f with
  | .table l s₀ t =>
      if ((portWordAt ws s₀).map X.letterOf).length ≤ KQ then
        stripSHDL code act inProgram outP ws X AL P PD D O lift far dualL nextPort wl sF sD refL gateEL idEL idLEL
          (.table l s₀ t) i₁ C i₂ y off ρ h s sv c xC
      else none
  | _ => none

variable (stripL : ℕ → Bool) (stripOf : ℕ → Word → Word → Option (List (Fin R₀.letters)))
  (Q : CExpr R₀.signature → DecoSel R R.Perms → Prop)

/-- **The oracle reads the strips by reference, at the lifts, in either form** (Lemma 14.37): as
`StripOracleRefL`, the oracle value being a node under a member followed by a second reference under another, or the
strip value of the typed oracle (`stripVal`). -/
def StripOracleRefPL : Prop :=
  ∀ l s t σ, stripL l = true → Q (.table l s t) σ → ∃ (j j' : ℕ) (b b' : Bool) (g g' : R.Perms),
    (σ = DecoSel.cat (.ref j g b) (.ref j' g' b') ∨ σ = SymPlGH.Record.Direct.stripVal (PD.len j) j g b j' g' b') ∧
      stripOf l (portWordAt ws s) (portWordAt ws t) = some (stripWord PD wl j b)

end KeyedL

section KeyedLHyps

variable {R₀ : RecordDatum L} {H : Type} [Group H] {readers : Fin R₀.letters → ℕ} {d : ℕ}
  {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr R₀.signature → H}
  {hr : ∀ a, R.readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d} {ws : SymPlGH.Record.Direct.WordProgram}
  {wp : CExpr R₀.signature → List ℕ} {PD : DecoProgram} {D : DecoReading R} {lift : Fin R₀.letters → H}
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {AL : LiftSelAlg R₀.letters readers R.Perms H mv} {P : ProbeTables M hsize Λ val}
  {isLocal isLeafP : CExpr R₀.signature → Bool} {stripL : ℕ → Bool}
  {LH : CExpr R₀.signature → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry}
  {PH : CExpr R₀.signature → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → P.Entry}
  {X : CompressedExpansion R₀.signature} {O : ℕ → (decoAlg PD D).Sel}
  {Q : CExpr R₀.signature → (decoAlg PD D).Sel → Prop} {K : ℕ}
  {Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e → Prop}
  {outSelL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {ty : List (Fin R₀.letters) → H → List (Fin R.letters)}
  {tySel : List (Σ a : Fin R₀.letters, Fin (readers a)) → H → SelWord R}
  {prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
    R.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow}
  {lmatL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
    R.Perms → H → M.LMat}
  {far dualL : Fin R₀.letters → Fin R₀.letters} {wl : Letter → Fin R₀.letters}
  {sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b))}
  {refL : ℕ → Bool → H} {gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → R.Perms → H → P.LEntry}
  {idEL : (Σ a : Fin R₀.letters, Fin (readers a)) → R.Perms → H → H → Fin M.blocks → P.Entry}
  {idLEL : List (Fin R₀.letters) → H → R.Perms → H → P.LEntry} {KQ : ℕ}

end KeyedLHyps

section KeyedHyps

variable {d : ℕ} {code : R.Perms ↪ Fin d} {ws : SymPlGH.Record.Direct.WordProgram}
  {X : CompressedExpansion R.signature} {P : ProbeTables M hsize Λ val} {PD : DecoProgram} {D : DecoReading R}
  {O : ℕ → DecoSel R R.Perms} {nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters)}
  {gateE : Fin R.letters → List (Fin R.letters) → R.Perms → P.LEntry}
  {idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry}
  {idLE : List (Fin R.letters) → R.Perms → P.LEntry} {KQ : ℕ}

end KeyedHyps

/-! ## The stored value of a node beyond the program -/

section Beyond

/-- **Beyond the program the stored value at the lifts is the identity**: a node past the last one is empty. -/
theorem stripMemoL_of_length_le (P : ProbeTables M hsize Λ val) (PD : DecoProgram) (D : DecoReading R) {α π : Type}
    (nextPort : α → π → π) (wl : Letter → α) {R₀ : RecordDatum L} (far dualL : α → π → Fin R₀.letters)
    (portW : π → List (Fin R₀.letters)) {H : Type} [Group H] {readers : Fin R₀.letters → ℕ}
    (lift : Fin R₀.letters → H)
    (sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b)))
    (gateEL : α → π → H → R.Perms → H → P.LEntry)
    (idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → R.Perms → H → H → Fin M.blocks → P.Entry) (tC : R.Perms)
    {j : ℕ} (hj : PD.length ≤ j) (b : Bool) (g g' : R.Perms) (Q : π) (lam ρ : H) (h : R.Perms) (s : H)
    (c : Fin M.blocks) :
    stripMemoL P PD D nextPort wl far dualL portW lift sF sD gateEL idEL tC j b g g' Q lam ρ h s c = idVal P c := by
  have hn : PD.node j = .empty := by
    unfold SymPlGH.Record.Direct.DecoProgram.node
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]
    rfl
  have hw : decoWordAt PD j b = [] := by
    obtain ⟨t, ht, hl⟩ := SymPlGH.Record.Direct.DecoProgram.wordsFrom_prefix [] PD
    have hword : PD.word j = [] := by
      unfold SymPlGH.Record.Direct.DecoProgram.word
      rw [ht, List.nil_append, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    cases b <;> simp [decoWordAt, hword]
  rw [stripMemoL, hn]
  simp only [hw]

variable (P : ProbeTables M hsize Λ val) (PD : DecoProgram) (D : DecoReading R) {α π : Type}
  (nextPort : α → π → π) (wl : Letter → α)
  (sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ a : Fin R.letters, Fin (R.readerCount a)))
  (gateE : α → π → R.Perms → P.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry) (tC : R.Perms)

end Beyond

/-! ## The stored values along words of good letters -/

section CongrL

variable {R₀ : RecordDatum L} {α π : Type} (far dualL : α → π → Fin R₀.letters) (portW : π → List (Fin R₀.letters))
  {H : Type} [Group H] {readers : Fin R₀.letters → ℕ} (lift : Fin R₀.letters → H) (P : ProbeTables M hsize Λ val)
  (gateEL : α → π → H → R.Perms → H → P.LEntry)
  (idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → R.Perms → H → H → Fin M.blocks → P.Entry)
  (xC : Fin M.blocks → P.Entry) (tC : R.Perms) {np₁ np₂ : α → π → π} (S' : List α → π → Prop)
  (hS' : ∀ a W Q, S' (a :: W) Q → np₁ a Q = np₂ a Q ∧ S' W (np₁ a Q))

include hS' in
/-- **The letters along a word from a port agree for two next ports** agreeing at the first letter of every word and
port of a relation `S'` they keep, with the rest of the word at the next port. -/
theorem PortNest.lettersAt_congr₂ {β : Type} (f : α → π → β) :
    ∀ (W : List α) (Q : π), S' W Q → PortNest.lettersAt np₁ f W Q = PortNest.lettersAt np₂ f W Q
  | [], _, _ => rfl
  | a :: W, Q, hQ => by
      obtain ⟨e, hW⟩ := hS' a W Q hQ
      change f a Q :: PortNest.lettersAt np₁ f W (np₁ a Q) = f a Q :: PortNest.lettersAt np₂ f W (np₂ a Q)
      rw [← e, PortNest.lettersAt_congr₂ f W (np₁ a Q) hW]

include hS' in
/-- **The letter updates at the lifts along a word from a port agree for two next ports** agreeing at the first letter
of every word and port of a relation `S'` they keep, with the rest of the word at the next port. -/
theorem PortNest.stripELF_congr₂ :
    ∀ (W : List α) (Q : π) (fs ds : List (Σ b : Fin R₀.letters, Fin (readers b))) (lam ρ : H) (h : R.Perms) (s : H)
      (c : Fin M.blocks), S' W Q →
      PortNest.stripELF far dualL np₁ portW lift P gateEL idEL xC tC W Q fs ds lam ρ h s c =
        PortNest.stripELF far dualL np₂ portW lift P gateEL idEL xC tC W Q fs ds lam ρ h s c
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | a :: W, Q, fs, ds, lam, ρ, h, s, c, hQ => by
      obtain ⟨e, hS''⟩ := hS' a W Q hQ
      rcases fs with _ | ⟨f, fs⟩
      · rfl
      rcases ds with _ | ⟨d, ds⟩
      · rfl
      have IH : ∀ c₁, PortNest.stripELF far dualL np₁ portW lift P gateEL idEL xC tC W (np₁ a Q) fs ds lam
          (leftLift lift [dualL a Q] ρ) 1 1 c₁ =
            PortNest.stripELF far dualL np₂ portW lift P gateEL idEL xC tC W (np₁ a Q) fs ds lam
              (leftLift lift [dualL a Q] ρ) 1 1 c₁ :=
        fun c₁ => PortNest.stripELF_congr₂ W (np₁ a Q) fs ds lam _ 1 1 c₁ hS''
      rw [PortNest.stripELF_cons, PortNest.stripELF_cons, ← e, PortNest.lettersAt_congr₂ S' hS' far W (np₁ a Q) hS'']
      simp only [IH]

end CongrL

section Congr

variable (P : ProbeTables M hsize Λ val) {α π : Type} (gateE : α → π → R.Perms → P.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry)
  (xC : Fin M.blocks → P.Entry) (tC : R.Perms) {np₁ np₂ : α → π → π} (S : π → Prop) (good : α → Prop)

end Congr

/-! ## The strip handle at bounded ports for another next port -/

section KeyedAtL

variable {R₀ : RecordDatum L} {H : Type} [Group H] {readers : Fin R₀.letters → ℕ} {d : ℕ}
  {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr R₀.signature → H}
  {hr : ∀ a, R.readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d} {ws : SymPlGH.Record.Direct.WordProgram}
  {wp : CExpr R₀.signature → List ℕ} {PD : DecoProgram} {D : DecoReading R} {lift : Fin R₀.letters → H}
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {AL : LiftSelAlg R₀.letters readers R.Perms H mv} {P : ProbeTables M hsize Λ val}
  {isLocal isLeafP : CExpr R₀.signature → Bool} {stripL : ℕ → Bool}
  {LH : CExpr R₀.signature → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry}
  {PH : CExpr R₀.signature → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → P.Entry}
  {X : CompressedExpansion R₀.signature} {O : ℕ → (decoAlg PD D).Sel}
  {Q : CExpr R₀.signature → (decoAlg PD D).Sel → Prop} {K : ℕ}
  {Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e → Prop}
  {outSelL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {ty : List (Fin R₀.letters) → H → List (Fin R.letters)}
  {tySel : List (Σ a : Fin R₀.letters, Fin (readers a)) → H → SelWord R}
  {prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
    R.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks → M.PRow}
  {lmatL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels R.Perms readers e →
    R.Perms → H → M.LMat}
  {far dualL : Fin R₀.letters → Fin R₀.letters} {wl : Letter → Fin R₀.letters}
  {sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b))}
  {refL : ℕ → Bool → H} {gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → R.Perms → H → P.LEntry}
  {idEL : (Σ a : Fin R₀.letters, Fin (readers a)) → R.Perms → H → H → Fin M.blocks → P.Entry}
  {idLEL : List (Fin R₀.letters) → H → R.Perms → H → P.LEntry} {KQ : ℕ}

end KeyedAtL

section KeyedAt

variable {d : ℕ} {code : R.Perms ↪ Fin d} {ws : SymPlGH.Record.Direct.WordProgram}
  {X : CompressedExpansion R.signature} {P : ProbeTables M hsize Λ val} {PD : DecoProgram} {D : DecoReading R}
  {O : ℕ → DecoSel R R.Perms} {gateE : Fin R.letters → List (Fin R.letters) → R.Perms → P.LEntry}
  {idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry}
  {idLE : List (Fin R.letters) → R.Perms → P.LEntry} {KQ : ℕ}

end KeyedAt

namespace EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CToken ctokenBits DecoNode decoNodeBits)
open SymPlGH.Record.Direct.CompileProg (NB BB RB ifProgram ifProgram_run portBW)

/-! ## The key of a strip from the tokens of its oracle value -/

section Key

/-- Whether tokens are those of the concatenation of two references. -/
def stripPairForm (ts : List (Tok R)) : Bool :=
  decide (ts.length = 3) && (decide ((ts.getD 0 default).1 = 1) && (decide ((ts.getD 1 default).1 = 1) &&
    decide ((ts.getD 2 default).1 = 2)))

/-- Whether tokens are those of the split form: a reference followed by an explicit word, then a reference followed
by an explicit word. -/
def stripSplit (ts : List (Tok R)) : Bool :=
  decide (ts.length = 7) && (decide ((ts.getD 0 default).1 = 1) && (decide ((ts.getD 1 default).1 = 0) &&
    (decide ((ts.getD 2 default).1 = 2) && (decide ((ts.getD 3 default).1 = 1) &&
      (decide ((ts.getD 4 default).1 = 0) && (decide ((ts.getD 5 default).1 = 2) &&
        decide ((ts.getD 6 default).1 = 2)))))))

/-- Whether tokens are those of the empty-node form: an explicit word, then two references, then an explicit word. -/
def stripEmptyForm (ts : List (Tok R)) : Bool :=
  decide (ts.length = 7) && (decide ((ts.getD 0 default).1 = 0) && (decide ((ts.getD 1 default).1 = 1) &&
    (decide ((ts.getD 2 default).1 = 1) && (decide ((ts.getD 3 default).1 = 0) &&
      (decide ((ts.getD 4 default).1 = 2) && (decide ((ts.getD 5 default).1 = 2) &&
        decide ((ts.getD 6 default).1 = 2)))))))

/-- The position of the token of the first reference: `0`, and `1` at the empty-node form. -/
def stripHead (ts : List (Tok R)) : ℕ := if (stripPairForm ts || stripSplit ts) = true then 0 else 1

/-- The position of the token of the second reference: `1` for two references, `3` at the split form and `2` at the
empty-node form. -/
def stripMate (ts : List (Tok R)) : ℕ := if stripPairForm ts = true then 1 else if stripSplit ts = true then 3 else 2

/-- **The key of a strip from the tokens of its oracle value**: the node, the orientation and the member of its first
reference and the member of its second, when the value is the concatenation of two references, the split form or the
empty-node form. -/
def stripRefKey (ts : List (Tok R)) : Option (ℕ × Bool × R.Perms × R.Perms) :=
  if (stripPairForm ts || (stripSplit ts || stripEmptyForm ts)) = true then
    some ((ts.getD (stripHead ts) default).2.2.1, (ts.getD (stripHead ts) default).2.2.2.2,
      (ts.getD (stripHead ts) default).2.2.2.1, (ts.getD (stripMate ts) default).2.2.2.1)
  else none

/-- The strip key of a term exists exactly when the term has the pair form, the split form or the empty form. -/
theorem stripRefKey_isSome (ts : List (Tok R)) :
    (stripRefKey ts).isSome = (stripPairForm ts || (stripSplit ts || stripEmptyForm ts)) := by
  unfold stripRefKey
  split <;> simp_all

/-- The strip key of the concatenation of two references is the first reference with both labels. -/
theorem stripRefKey_cat_ref (j j' : ℕ) (g g' : R.Perms) (b b' : Bool) :
    stripRefKey (DecoSel.cat (.ref j g b) (.ref j' g' b') : DecoSel R R.Perms).tokens = some (j, b, g, g') := by
  simp [stripRefKey, stripPairForm, stripHead, stripMate, DecoSel.tokens]

/-- The strip key of the split form is the first reference with both labels. -/
theorem stripRefKey_split (j j' : ℕ) (g g' : R.Perms) (b b' : Bool) (w₁ w₂ : SelWord R) :
    stripRefKey (DecoSel.cat (.cat (.ref j g b) (.lit w₁)) (.cat (.ref j' g' b') (.lit w₂)) :
      DecoSel R R.Perms).tokens = some (j, b, g, g') := by
  simp [stripRefKey, stripPairForm, stripSplit, stripHead, stripMate, DecoSel.tokens]

/-- The strip key of the empty form is the first reference with both labels. -/
theorem stripRefKey_empty (j j' : ℕ) (g g' : R.Perms) (b b' : Bool) (w₀ w₁ : SelWord R) :
    stripRefKey (DecoSel.cat (.lit w₀) (.cat (.ref j g b) (.cat (.ref j' g' b') (.lit w₁))) :
      DecoSel R R.Perms).tokens = some (j, b, g, g') := by
  simp [stripRefKey, stripPairForm, stripSplit, stripEmptyForm, stripHead, stripMate, DecoSel.tokens]

/-- The mate of the first reference in the pair form is the token `1`. -/
theorem stripMate_cat_ref (j j' : ℕ) (g g' : R.Perms) (b b' : Bool) :
    stripMate (DecoSel.cat (.ref j g b) (.ref j' g' b') : DecoSel R R.Perms).tokens = 1 := rfl

/-- The mate of the first reference in the split form is the token `3`. -/
theorem stripMate_split (j j' : ℕ) (g g' : R.Perms) (b b' : Bool) (w₁ w₂ : SelWord R) :
    stripMate (DecoSel.cat (.cat (.ref j g b) (.lit w₁)) (.cat (.ref j' g' b') (.lit w₂)) :
      DecoSel R R.Perms).tokens = 3 := rfl

/-- **A key read off the tokens of an oracle value comes from two references**, alone, each followed by an explicit
word, or between two explicit words. -/
theorem stripRefKey_some {σ : DecoSel R R.Perms} {k : ℕ × Bool × R.Perms × R.Perms}
    (h : stripRefKey σ.tokens = some k) :
    (∃ j' b', σ = DecoSel.cat (.ref k.1 k.2.2.1 k.2.1) (.ref j' k.2.2.2 b')) ∨
      (∃ j' b' w₁ w₂,
        σ = DecoSel.cat (.cat (.ref k.1 k.2.2.1 k.2.1) (.lit w₁)) (.cat (.ref j' k.2.2.2 b') (.lit w₂))) ∨
      ∃ j' b' w₀ w₁,
        σ = DecoSel.cat (.lit w₀) (.cat (.ref k.1 k.2.2.1 k.2.1) (.cat (.ref j' k.2.2.2 b') (.lit w₁))) := by
  have hp : DecoSel.parse σ.tokens = some σ := DecoSel.parse_tokens σ
  unfold stripRefKey at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  generalize σ.tokens = ts at hc hp ⊢
  simp only [Bool.or_eq_true, stripPairForm, stripSplit, stripEmptyForm, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨h3, h0, h1, h2⟩ | ⟨h7, h0, h1, h2, h3, h4, h5, h6⟩ | ⟨h7, h0, h1, h2, h3, h4, h5, h6⟩
  · rcases ts with _ | ⟨⟨a0, w0, n0, g0, b0⟩, _ | ⟨⟨a1, w1, n1, g1, b1⟩, _ | ⟨⟨a2, w2, n2, g2, b2⟩, _ | ⟨_, _⟩⟩⟩⟩ <;>
      simp at h3
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2
    subst h0 h1 h2
    simp [DecoSel.parse, DecoSel.parseStep] at hp
    exact Or.inl ⟨n1, b1, by rw [← hp]; rfl⟩
  · rcases ts with _ | ⟨⟨a0, w0, n0, g0, b0⟩, _ | ⟨⟨a1, w1, n1, g1, b1⟩, _ | ⟨⟨a2, w2, n2, g2, b2⟩, _ |
      ⟨⟨a3, w3, n3, g3, b3⟩, _ | ⟨⟨a4, w4, n4, g4, b4⟩, _ | ⟨⟨a5, w5, n5, g5, b5⟩, _ | ⟨⟨a6, w6, n6, g6, b6⟩,
        _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h7
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3 h4 h5 h6
    subst h0 h1 h2 h3 h4 h5 h6
    simp [DecoSel.parse, DecoSel.parseStep] at hp
    exact Or.inr (Or.inl ⟨n3, b3, w1, w4, by rw [← hp]; rfl⟩)
  · rcases ts with _ | ⟨⟨a0, w0, n0, g0, b0⟩, _ | ⟨⟨a1, w1, n1, g1, b1⟩, _ | ⟨⟨a2, w2, n2, g2, b2⟩, _ |
      ⟨⟨a3, w3, n3, g3, b3⟩, _ | ⟨⟨a4, w4, n4, g4, b4⟩, _ | ⟨⟨a5, w5, n5, g5, b5⟩, _ | ⟨⟨a6, w6, n6, g6, b6⟩,
        _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h7
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3 h4 h5 h6
    subst h0 h1 h2 h3 h4 h5 h6
    simp [DecoSel.parse, DecoSel.parseStep] at hp
    exact Or.inr (Or.inr ⟨n2, b2, w0, w3, by rw [← hp]; rfl⟩)

end Key

/-! ## A program chosen by a member -/

section Case

variable {I O : Type} {eI : BitEncoding I} {eO : BitEncoding O}

open Classical in
/-- **A program chosen by the value of a member computed by a program**: the case split over the finitely many members.
-/
def permCaseProgram (g : Program I R.Perms eI permsBits) (F : R.Perms → Program I O eI eO) : Program I O eI eO :=
  (Finset.univ : Finset R.Perms).toList.foldr
    (fun p acc => ifProgram ((ofFiniteDomain permsBits BB fun q => decide (q = p)).comp g) (F p) acc) (F 1)

/-- The case program on a label runs the program of the value of the label. -/
theorem permCaseProgram_run (g : Program I R.Perms eI permsBits) (F : R.Perms → Program I O eI eO) (x : I) :
    (permCaseProgram g F).run x = (F (g.run x)).run x := by
  classical
  unfold permCaseProgram
  have key : ∀ l : List R.Perms, g.run x ∈ l →
      (l.foldr (fun p acc => ifProgram ((ofFiniteDomain permsBits BB fun q => decide (q = p)).comp g) (F p) acc)
        (F 1)).run x = (F (g.run x)).run x := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons p l ih =>
        intro h
        simp only [List.foldr_cons, ifProgram_run, Program.comp_run, ofFiniteDomain_run]
        by_cases hp : g.run x = p
        · subst hp
          simp
        · have hl : g.run x ∈ l := by simpa [hp] using h
          simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ih hl
  exact key _ (Finset.mem_toList.mpr (Finset.mem_univ _))

end Case

/-! ## The tables of the gates, the identities and the next ports -/

section Tables

variable (PT : ProbeTables M hsize Λ val) (LB : LedgerOps Λ)

local notation "FB" => finBitEncoding R.letters
local notation "fLB" => listBitEncoding (finBitEncoding R.letters)

/-- **The identities as a table** on their finitely many arguments. -/
def idTabProgram (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → PT.Entry) :
    Program ((Σ a : Fin R.letters, Fin (R.readerCount a)) × R.Perms × Fin M.blocks) PT.Entry
      (prodBitEncoding slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks))) (peBits PT LB) :=
  ofFiniteDomain _ _ fun x => idE x.1 x.2.1 x.2.2

/-- The identity table program returns the identity entry. -/
@[simp] theorem idTabProgram_run (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → PT.Entry)
    (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (t : R.Perms) (c : Fin M.blocks) :
    (idTabProgram PT LB idE).run (s, t, c) = idE s t c := rfl

/-- The keys of the next ports at the ports of at most `K` letters. -/
def portKeys (K : ℕ) : List (Fin R.letters × List (Fin R.letters)) :=
  (List.finRange R.letters).flatMap fun a => (qWords R K).map fun Q => (a, Q)

/-- **The next ports as a program**: a fixed finite table at the ports of at most `K` letters, the cup extension of the
port by the dual letter in front and the far letter behind beyond them. -/
def nextPortTabProgram (K : ℕ) (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
    (dualL far : Fin R.letters → Fin R.letters) :
    Program (Fin R.letters × List (Fin R.letters)) (List (Fin R.letters)) (prodBitEncoding FB fLB) fLB :=
  let I := prodBitEncoding FB fLB
  let a : Program _ (Fin R.letters) I FB := projectFirst _ _
  let Q : Program _ (List (Fin R.letters)) I fLB := projectSecond _ _
  let ext : Program _ (List (Fin R.letters)) I fLB :=
    (consFramedList FB).comp (((ofFiniteDomain FB FB dualL).comp a).fanout ((appendFramedList FB).comp
      (Q.fanout ((singletonFramedList FB).comp ((ofFiniteDomain FB FB far).comp a)))))
  ifProgram (notP (ltP (constant _ NB K) ((lengthFramedList FB).comp Q)))
    (fixedFiniteValueTableProgram I fLB (portKeys K) (fun k => nextPort k.1 k.2) []) ext

/-- **The capped next ports as a program**: a fixed finite table at the ports of at most `K` letters, the port itself
beyond them. -/
def capPortTabProgram (K : ℕ) (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters)) :
    Program (Fin R.letters × List (Fin R.letters)) (List (Fin R.letters)) (prodBitEncoding FB fLB) fLB :=
  let I := prodBitEncoding FB fLB
  let Q : Program _ (List (Fin R.letters)) I fLB := projectSecond _ _
  ifProgram (notP (ltP (constant _ NB K) ((lengthFramedList FB).comp Q)))
    (fixedFiniteValueTableProgram I fLB (portKeys K) (fun k => nextPort k.1 k.2) []) Q

/-- **The program of the capped next ports is exact** when beyond `K` letters the next port is the port itself. -/
theorem capPortTabProgram_run {K : ℕ} {nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters)}
    (hcap : ∀ a Q, K < Q.length → nextPort a Q = Q) (a : Fin R.letters) (Q : List (Fin R.letters)) :
    (capPortTabProgram K nextPort).run (a, Q) = nextPort a Q := by
  simp only [capPortTabProgram, ifProgram_run, notP_run, ltP_run, constant_run, Program.comp_run, lengthFramedList_run,
    projectSecond_run]
  by_cases hQ : Q.length ≤ K
  · simp only [show ¬ K < Q.length by omega, decide_false, Bool.not_false, ↓reduceIte]
    exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (by simp [portKeys, mem_qWords hQ])
  · simp only [show K < Q.length by omega, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact (hcap a Q (by omega)).symm

end Tables

/-! ## The program -/

section Program

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ) (PT : ProbeTables M hsize Λ val)
  (KQ : ℕ) (letterP : Program Letter (Fin R.letters) letterBits (finBitEncoding R.letters))
  (nextPortP : Program (Fin R.letters × List (Fin R.letters)) (List (Fin R.letters))
    (prodBitEncoding (finBitEncoding R.letters) (listBitEncoding (finBitEncoding R.letters)))
    (listBitEncoding (finBitEncoding R.letters)))
  (wlP : Program Letter (Fin R.letters) letterBits (finBitEncoding R.letters))
  (gateEP : Program (Fin R.letters × List (Fin R.letters) × R.Perms) PT.LEntry
    (prodBitEncoding (finBitEncoding R.letters) (prodBitEncoding (listBitEncoding (finBitEncoding R.letters))
      permsBits)) (plBits PT LB))
  (idEP : Program ((Σ a : Fin R.letters, Fin (R.readerCount a)) × R.Perms × Fin M.blocks) PT.Entry
    (prodBitEncoding slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks))) (peBits PT LB))
  (idLEP : Program (List (Fin R.letters) × R.Perms) PT.LEntry
    (prodBitEncoding (listBitEncoding (finBitEncoding R.letters)) permsBits) (plBits PT LB)) (WG WI : ℕ)

local notation "X" => linBits T LB Gl d
local notation "I" => LIn T Gl d

/-- The root of the composite of a word subdivision whose coupon is at `p`: the first token after `p` whose record
starts at `p`. -/
def stripRoot (recs : List (ARec R.Perms)) (p : ℕ) : ℕ := p + 1 + ((recs.map (·.1)).drop (p + 1)).idxOf p

/-- The top label of the child of a word subdivision whose coupon is at `p`, at the root of the child. -/
def stripTop (recs : List (ARec R.Perms)) (p : ℕ) : R.Perms := (recAt recs (stripRoot recs p - 4)).2.2.2

/-- The root of the composite of the subdivision at the frame, as a program. -/
def stripRootProgram : Program I ℕ X NB :=
  let p1 := addP (lProgram T LB Gl d) (constant _ NB 1)
  addP p1 ((firstIndexFramedList NB).comp ((lProgram T LB Gl d).fanout ((dropVariableFramedList NB).comp
    (p1.fanout ((mapFramedList (projectFirst NB (prodBitEncoding NB (prodBitEncoding NB permsBits)))).comp
      (lRecs T LB Gl d))))))

/-- The program of the root of the strip node returns `stripRoot` of the records at the token. -/
@[simp] theorem stripRootProgram_run (x : I) : (stripRootProgram T LB Gl d).run x = stripRoot x.1.1.1.2 x.2.2.1 := by
  simp [stripRootProgram, stripRoot, firstIndexFramedList_run]
  rfl

/-- The top label of the child of the subdivision at the frame, as a program. -/
def stripTopProgram : Program I R.Perms X permsBits :=
  (projectSecond NB permsBits).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    (lRec T LB Gl d (subP (stripRootProgram T LB Gl d) (constant _ NB 4)))))

/-- The program of the top of the strip node returns `stripTop` of the records at the token. -/
@[simp] theorem stripTopProgram_run (x : I) : (stripTopProgram T LB Gl d).run x = stripTop x.1.1.1.2 x.2.2.1 := by
  simp [stripTopProgram, stripTop]

/-- The token of the oracle value at the frame at a position. -/
def oTokProgram (i : ℕ) : Program I (Tok R) X (tokBits R) := getDP (constant _ NB i) (orTP T LB Gl d) default

/-- Whether the oracle value at the frame is the concatenation of two references (`stripPairForm`). -/
def stripPairFormProgram : Program I Bool X BB :=
  andTP (isNatProgram ((lengthFramedList _).comp (orTP T LB Gl d)) 3) (andTP (isNatProgram (tokTag (oTokProgram T LB Gl d 0)) 1)
    (andTP (isNatProgram (tokTag (oTokProgram T LB Gl d 1)) 1) (isNatProgram (tokTag (oTokProgram T LB Gl d 2)) 2)))

/-- Whether the oracle value at the frame has the split form (`stripSplit`). -/
def stripSplitProgram : Program I Bool X BB :=
  andTP (isNatProgram ((lengthFramedList _).comp (orTP T LB Gl d)) 7) (andTP (isNatProgram (tokTag (oTokProgram T LB Gl d 0)) 1)
    (andTP (isNatProgram (tokTag (oTokProgram T LB Gl d 1)) 0) (andTP (isNatProgram (tokTag (oTokProgram T LB Gl d 2)) 2)
      (andTP (isNatProgram (tokTag (oTokProgram T LB Gl d 3)) 1) (andTP (isNatProgram (tokTag (oTokProgram T LB Gl d 4)) 0)
        (andTP (isNatProgram (tokTag (oTokProgram T LB Gl d 5)) 2) (isNatProgram (tokTag (oTokProgram T LB Gl d 6)) 2)))))))

/-- Whether the oracle value at the frame has the empty-node form (`stripEmptyForm`). -/
def stripEmptyFormProgram : Program I Bool X BB :=
  andTP (isNatProgram ((lengthFramedList _).comp (orTP T LB Gl d)) 7) (andTP (isNatProgram (tokTag (oTokProgram T LB Gl d 0)) 0)
    (andTP (isNatProgram (tokTag (oTokProgram T LB Gl d 1)) 1) (andTP (isNatProgram (tokTag (oTokProgram T LB Gl d 2)) 1)
      (andTP (isNatProgram (tokTag (oTokProgram T LB Gl d 3)) 0) (andTP (isNatProgram (tokTag (oTokProgram T LB Gl d 4)) 2)
        (andTP (isNatProgram (tokTag (oTokProgram T LB Gl d 5)) 2) (isNatProgram (tokTag (oTokProgram T LB Gl d 6)) 2)))))))

/-- Whether the oracle value at the frame is the concatenation of two references, the split form or the empty-node
form. -/
def stripKeyOKP : Program I Bool X BB :=
  ifProgram (stripPairFormProgram T LB Gl d) (constant _ BB true)
    (ifProgram (stripSplitProgram T LB Gl d) (constant _ BB true) (stripEmptyFormProgram T LB Gl d))

/-- The program of the pair form test returns whether the output term has the pair form. -/
theorem stripPairFormProgram_run (x : I) :
    (stripPairFormProgram T LB Gl d).run x = stripPairForm (otAt x.1.2.2.2.1 x.2.2.2.2.1) := by
  simp only [stripPairFormProgram, andTP_run, isNatProgram_run, tokTag_run, oTokProgram, getDP_run, orTP_run, Program.comp_run,
    lengthFramedList_run, constant_run, stripPairForm]

/-- The program of the split form test returns whether the output term has the split form. -/
theorem stripSplitProgram_run (x : I) : (stripSplitProgram T LB Gl d).run x = stripSplit (otAt x.1.2.2.2.1 x.2.2.2.2.1) := by
  simp only [stripSplitProgram, andTP_run, isNatProgram_run, tokTag_run, oTokProgram, getDP_run, orTP_run, Program.comp_run,
    lengthFramedList_run, constant_run, stripSplit]

/-- The program of the empty form test returns whether the output term has the empty form. -/
theorem stripEmptyFormProgram_run (x : I) :
    (stripEmptyFormProgram T LB Gl d).run x = stripEmptyForm (otAt x.1.2.2.2.1 x.2.2.2.2.1) := by
  simp only [stripEmptyFormProgram, andTP_run, isNatProgram_run, tokTag_run, oTokProgram, getDP_run, orTP_run, Program.comp_run,
    lengthFramedList_run, constant_run, stripEmptyForm]

/-- The program of the key test returns whether the output term has one of the three forms. -/
theorem stripKeyOKP_run (x : I) : (stripKeyOKP T LB Gl d).run x =
    (stripPairForm (otAt x.1.2.2.2.1 x.2.2.2.2.1) || (stripSplit (otAt x.1.2.2.2.1 x.2.2.2.2.1) ||
      stripEmptyForm (otAt x.1.2.2.2.1 x.2.2.2.2.1))) := by
  simp only [stripKeyOKP, ifProgram_run, stripPairFormProgram_run, stripSplitProgram_run, stripEmptyFormProgram_run, constant_run]
  cases stripPairForm (otAt x.1.2.2.2.1 x.2.2.2.2.1) <;> cases stripSplit (otAt x.1.2.2.2.1 x.2.2.2.2.1) <;> rfl

/-- The token of the second reference of the oracle value at the frame (`stripMate`). -/
def mateTokProgram : Program I (Tok R) X (tokBits R) :=
  getDP (ifProgram (stripPairFormProgram T LB Gl d) (constant _ NB 1)
    (ifProgram (stripSplitProgram T LB Gl d) (constant _ NB 3) (constant _ NB 2))) (orTP T LB Gl d) default

/-- The program of the mate token returns the token of the output term at the mate position. -/
theorem mateTokProgram_run (x : I) : (mateTokProgram T LB Gl d).run x =
    (otAt x.1.2.2.2.1 x.2.2.2.2.1).getD (stripMate (otAt x.1.2.2.2.1 x.2.2.2.2.1)) default := by
  simp only [mateTokProgram, stripMate, getDP_run, ifProgram_run, stripPairFormProgram_run, stripSplitProgram_run, orTP_run, constant_run]

/-- The port word of the coupon at the frame, when it has at most `KQ` letters. -/
def stripPortProgram : Program I (Option Word) X (optionBitEncoding RB) := portP T LB Gl KQ false

/-- Whether the node of the oracle value at the frame has the empty word: the value starts with an explicit word (the
empty-node form), or the length of its first node, read off the lengths of the context, is zero. -/
def stripEmptyProgram : Program I Bool X BB :=
  ifProgram (isNatProgram (tokTag (oTokProgram T LB Gl d 0)) 0) (constant _ BB true)
    (isNatProgram (getDP (tokNode (oTokProgram T LB Gl d 0))
      ((projectFirst _ (listBitEncoding permsBits)).comp ((projectSecond _ _).comp (lC T LB Gl d))) 0) 0)

/-- The program of the emptiness test returns whether the first token of the output term is a literal or refers to a
node of length `0`. -/
theorem stripEmptyProgram_run (x : I) : (stripEmptyProgram T LB Gl d).run x =
    (decide (((otAt x.1.2.2.2.1 x.2.2.2.2.1).getD 0 default).1 = 0) ||
      decide ((x.1.2.1.1.1.2.1).getD ((otAt x.1.2.2.2.1 x.2.2.2.2.1).getD 0 default).2.2.1 0 = 0)) := by
  simp [stripEmptyProgram, oTokProgram, isNatProgram_run, getDP_run, tokNode_run, orTP_run, lC_run]

end Program

/-! ## The program reads the strip handle -/

section Run

/-- The undefined stored value gives nothing. -/
theorem applyVal_undefVal (P : ProbeTables M hsize Λ val) (c : Fin M.blocks) (xC : Fin M.blocks → P.Entry) :
    applyVal P (undefVal P c) xC = none := by
  unfold applyVal undefVal applyE
  rcases xC c with _ | _ | ⟨g, r⟩ <;> rfl

variable {d : ℕ} (code : R.Perms ↪ Fin d) (ws : SymPlGH.Record.Direct.WordProgram) (y : List (Fin d))

/-- The records of a subterm start at its first token or later. -/
theorem le_start_of_mem_recsOf : ∀ (s : CExpr R.signature) (q v : ℕ), ∀ r ∈ recsOf code ws y s q v, q ≤ r.1
  | .select ls, q, _, r, hr => by
      simp only [recsOf, List.mem_map] at hr
      obtain ⟨i, -, rfl⟩ := hr
      exact le_rfl
  | .comp f g, q, v, r, hr => by
      simp only [recsOf, List.mem_append, List.mem_singleton] at hr
      rcases hr with (hr | hr) | rfl
      · exact le_start_of_mem_recsOf f q v r hr
      · exact le_trans (Nat.le_add_right _ _) (le_start_of_mem_recsOf g _ _ r hr)
      · exact le_rfl
  | .tensor f g, q, v, r, hr => by
      simp only [recsOf, List.mem_append, List.mem_singleton] at hr
      rcases hr with (hr | hr) | rfl
      · exact le_start_of_mem_recsOf f q v r hr
      · exact le_trans (Nat.le_add_right _ _) (le_start_of_mem_recsOf g _ _ r hr)
      · exact le_rfl
  | .occ _, q, v, r, hr => by simp only [recsOf, List.mem_singleton] at hr; subst hr; exact le_rfl
  | .read _, q, v, r, hr => by simp only [recsOf, List.mem_singleton] at hr; subst hr; exact le_rfl
  | .table _ _ _, q, v, r, hr => by simp only [recsOf, List.mem_singleton] at hr; subst hr; exact le_rfl
  | .identity _, q, v, r, hr => by simp only [recsOf, List.mem_singleton] at hr; subst hr; exact le_rfl
  | .cup _, q, v, r, hr => by simp only [recsOf, List.mem_singleton] at hr; subst hr; exact le_rfl
  | .cap _, q, v, r, hr => by simp only [recsOf, List.mem_singleton] at hr; subst hr; exact le_rfl

variable {c : CExpr R.signature}

/-- **The root of the composite of a subdivision from the records**: the first token after the coupon whose record
starts at the coupon. -/
theorem stripRoot_recsOf {l : ℕ} {s t : ℕ × Bool} {g : CExpr R.signature} {q v : ℕ}
    (hs : SubAt c 0 0 (.comp (.table l s t) g) q v) :
    stripRoot (recsOf code ws y c 0 0) q = rootAt q (.comp (.table l s t) g) := by
  obtain ⟨pre, post, e, hl⟩ := recs_decomp code ws y c hs
  have hv : v + nVars (CExpr.table (S := R.signature) l s t) = v := by simp [nVars, CExpr.varKinds]
  have hg : ∀ r ∈ recsOf code ws y g (q + 1) v, q + 1 ≤ r.1 := le_start_of_mem_recsOf code ws y g (q + 1) v
  have hdrop : ((recsOf code ws y c 0 0).map (·.1)).drop (q + 1) =
      (recsOf code ws y g (q + 1) v).map (·.1) ++ (q :: post.map (·.1)) := by
    rw [e]
    simp only [recsOf, CExpr.tokens, List.length_singleton, hv, recOf, List.map_append, List.map_cons,
      List.append_assoc, List.cons_append, List.nil_append]
    rw [List.drop_append, List.drop_eq_nil_of_le (by simp [hl]), List.nil_append,
      show q + 1 - (pre.map (·.1)).length = 1 by simp [hl]]
    rfl
  have hnot : q ∉ (recsOf code ws y g (q + 1) v).map (·.1) := by
    intro hm
    obtain ⟨r, hr, hr1⟩ := List.mem_map.mp hm
    have := hg r hr
    omega
  unfold stripRoot
  rw [hdrop]
  simp only [List.idxOf_append, hnot, ↓reduceIte, List.idxOf_cons_self, List.length_map, length_recsOf, rootAt,
    CExpr.tokens, List.length_append, List.length_singleton]
  omega

end Run

/-! ## The program is the strip handle -/

section Eq

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ) (PT : ProbeTables M hsize Λ val)
  (KQ : ℕ) (letterP : Program Letter (Fin R.letters) letterBits (finBitEncoding R.letters))
  (nextPortP : Program (Fin R.letters × List (Fin R.letters)) (List (Fin R.letters))
    (prodBitEncoding (finBitEncoding R.letters) (listBitEncoding (finBitEncoding R.letters)))
    (listBitEncoding (finBitEncoding R.letters)))
  (wlP : Program Letter (Fin R.letters) letterBits (finBitEncoding R.letters))
  (gateEP : Program (Fin R.letters × List (Fin R.letters) × R.Perms) PT.LEntry
    (prodBitEncoding (finBitEncoding R.letters) (prodBitEncoding (listBitEncoding (finBitEncoding R.letters))
      permsBits)) (plBits PT LB))
  (idEP : Program ((Σ a : Fin R.letters, Fin (R.readerCount a)) × R.Perms × Fin M.blocks) PT.Entry
    (prodBitEncoding slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks))) (peBits PT LB))
  (idLEP : Program (List (Fin R.letters) × R.Perms) PT.LEntry
    (prodBitEncoding (listBitEncoding (finBitEncoding R.letters)) permsBits) (plBits PT LB)) (WG WI : ℕ)

end Eq

end EvenProg

end SymPlGH.Evaluation.Odd.Record
