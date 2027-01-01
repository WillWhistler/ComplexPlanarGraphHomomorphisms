module

public import SymPlGH.Evaluation.Odd.Record.Row.RowVisitLabels
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandHook
public import SymPlGH.Even.Direct.Route.RouteIslandRepL

/-!
# The support of an island core read off its hook

Lemma 14.36 (the support of the enlarged root row `u_c` of Lemma 14.37),
Lemma 14.37, read in the labelled frame of Section 14.

An entry of the evaluator that represents a full row is a line exactly when the row is nonzero
(`EvenTables.represents_ne_zero_iff`). So at a node of the walk that is labelled on the domain and whose entries
represent its full rows at every consistent labelling agreeing with its codes and its turns, the support of the node
at a reached column is the set of tuples of the domain at which the entry is a line (`RowVisit.suppAt_iff_represents`);
at an island core the entry is the island hook of the probe evaluator at the lifts (`RowVisit.coreLeaf_hsv`), which
represents the full rows of the core (`RowVisit.representsRows_islandHPL`, from `routeIHL_rep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)

section Entries

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-- **An entry representing a full row is a line exactly when the row is nonzero**: a defined entry is the zero
entry or a unit multiple of a representative, and the representatives are nonzero. -/
theorem EvenTables.represents_ne_zero_iff (Tb : EvenTables M hsize Λ val) {x : Tb.Entry} {V : M.FullRow}
    (h : Tb.Represents x V) : V ≠ 0 ↔ ∃ g r, x = some (some (g, r)) := by
  obtain ⟨hx, hV⟩ := h
  subst hV
  match x, hx with
  | some none, _ => simp [EvenTables.entryVal]
  | some (some (g, r)), _ =>
      simp only [EvenTables.entryVal, ne_eq, smul_eq_zero, Units.ne_zero, false_or, Tb.rep_ne r, not_false_eq_true,
        true_iff]
      exact ⟨g, r, rfl⟩

end Entries

section Supports

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers) (hsize : ∀ b, 0 < M.size b)
  {q d : ℕ} (CL : RecordCodeLegs R laws q) (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (hrL : ∀ a, readers a ≤ d) (op : Fin q → Fin q → Fin q → Fin q) (X : CompressedExpansion S)
  (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr S → List ℕ) (Asel : SelAlg R) {N : ℕ}
  (O : (Fin N → Fin q) → ℕ → Asel.Sel)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : (Fin N → Fin q) → LiftSelAlg n readers R.Perms H mv) (D : (Fin N → Fin q) → Prop)
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

namespace RowVisit

variable (v : RowVisit S H (Fin N → Fin q) (fun z => (AL z).Sel) d)

/-- **Entries representing the full rows of a node** at every tuple of the domain: at every consistent labelling of
its expansion at its right lift agreeing with its codes and with the turns of the oracle at its word coordinates, the
input selected word of the node has the input letters of the expansion, its output selection at the lifts has the
output letters, and at every column the entry represents the full row at the label and the twist `1`. -/
def RepresentsRows (Tb : EvenTables M hsize Λ val) (ent : (Fin N → Fin q) → Fin M.blocks → Tb.Entry) : Prop :=
  ∀ z, D z → ∀ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws v.node = some (E, ps) →
    ∀ ℓ : Expr.Labels R.Perms readers E.2.2,
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers v.ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ ps (v.y z) →
      Agrees code hrL E.2.2 ℓ (wordCoords ws X wp v.node) (oracleTurns hr Asel (O z) v.node v.off) →
      ∃ (eu : TSel.letters ((AL z).den (v.σ z)) = E.1)
        (ev : (T.outSelL readers hreaders couponOutL v.ρ E.2.2 ℓ
          (T.moveSel readers hreaders 1 (leftLift T.σ E.1 v.ρ) ((AL z).den (v.σ z)))).letters = E.2.1),
        ∀ col, Tb.Represents (ent z col) (W.fullRowOfL T readers hreaders mat A hsize v.ρ E.2.2 ℓ 1 1 _ _ eu ev col)

/-- **The support of a node at a reached column is read off entries representing its rows** (Lemma 14.36: `R(v, c)` is
the set of tuples at which the row of `v` at `c` is nonzero): at a node labelled on the domain whose entries represent
its full rows, a tuple lies in the support at a column exactly when the column is reached at the lift, the tuple lies
in the domain and the entry is a line. The labelling gives a consistent agreeing labelling at every tuple of the
domain; at any such labelling the row is nonzero exactly when the representing entry is a line
(`EvenTables.represents_ne_zero_iff`). -/
theorem suppAt_iff_represents (Tb : EvenTables M hsize Λ val) (ent : (Fin N → Fin q) → Fin M.blocks → Tb.Entry)
    (hlab : v.Labelled T mat A act CL code hr hrL op X ws wp Asel O AL D)
    (hrep : v.RepresentsRows W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D Tb ent) :
    ∀ col z, v.suppAt W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D col z ↔
      T.Reached M v.ρ col ∧ D z ∧ ∃ g r', ent z col = some (some (g, r')) := by
  unfold RepresentsRows at hrep
  intro col z
  unfold suppAt supp rowNZ
  constructor
  · rintro ⟨hR, hz, E, ps, hE, ℓ, eu, ev, hc, hy, hw, hne⟩
    obtain ⟨_, _, hrow⟩ := hrep z hz E ps hE ℓ hc hy hw
    exact ⟨hR, hz, (Tb.represents_ne_zero_iff (hrow col)).mp hne⟩
  · rintro ⟨hR, hz, hent⟩
    obtain ⟨E, ps, hE, ℓ, hl, -⟩ := hlab
    obtain ⟨hc, hy, hw⟩ := hl z hz
    obtain ⟨eu, ev, hrow⟩ := hrep z hz E ps hE (ℓ z) hc hy hw
    exact ⟨hR, hz, E, ps, hE, ℓ z, eu, ev, hc, hy, hw, (Tb.represents_ne_zero_iff (hrow col)).mpr hent⟩

/-- **The support of an island core read off its hook** (Lemma 14.36; Lemma 14.37 at the lifts): at a labelled
island core of the walk whose hook, the island hook of the probe evaluator at the lifts on the input selected word of
the core and an output selected word `sv`, represents its full rows (the conclusion of `routeIHL_rep` at the core), a
tuple lies in the support at a column exactly when the column is reached at the lift, the tuple lies in the domain and
the hook is a line. -/
theorem coreLeaf_hsv (Pt : ProbeTables M hsize Λ val) (Tb : EvenTables M hsize Λ val) (Rd : ReadTables Pt Tb)
    (inProgram outP : CExpr S → H) (closeL localL stripL : ℕ → Bool)
    (LH : (z : Fin N → Fin q) → CExpr S → List (Fin d) → ℕ → H → R.Perms → H → Pt.LEntry)
    (SH : (z : Fin N → Fin q) → CExpr S → CExpr S → CExpr S → CExpr S → List (Fin d) → ℕ → H → R.Perms → H →
      (AL z).Sel → Fin M.blocks → (Fin M.blocks → Pt.Entry) → Pt.Entry)
    (PH : (z : Fin N → Fin q) → CExpr S → List (Fin d) → ℕ → H → R.Perms → H → (AL z).Sel → Fin M.blocks →
      Pt.Entry)
    (sv : (z : Fin N → Fin q) → (AL z).Sel) {J : CExpr S} (hJ : v.node = J)
    (hlab : v.Labelled T mat A act CL code hr hrL op X ws wp Asel O AL D)
    (hrep : v.RepresentsRows W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D Tb
      (fun z col => islandHPL code act inProgram outP ws T.σ (AL z) Pt Rd (T.selWord readers hreaders) closeL localL stripL
        (LH z) (SH z) (PH z) v.node (v.y z) v.off v.ρ (v.σ z) (sv z) col)) :
    ∀ col z, v.suppAt W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D col z ↔
      T.Reached M v.ρ col ∧ D z ∧ ∃ g r', islandHPL code act inProgram outP ws T.σ (AL z) Pt Rd (T.selWord readers hreaders)
        closeL localL stripL (LH z) (SH z) (PH z) J (v.y z) v.off v.ρ (v.σ z) (sv z) col = some (some (g, r')) := by
  subst hJ
  exact v.suppAt_iff_represents W T readers hreaders mat A act couponOutL hsize CL code hr hrL op X ws wp Asel O AL D
    Tb _ hlab hrep

end RowVisit

end Supports

section Bridge

open SymPlGH.Record.Direct (WordProgram routeIHL_rep)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {R₀ : RecordDatum L} {H : Type} [Group H]
  {q d : ℕ} {N : ℕ} (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (act : H → RT.Perms → RT.Perms)
  (code : RT.Perms ↪ Fin d) (inProgram outP : CExpr R₀.signature → H) (ws : WordProgram)
  (AL : (Fin N → Fin q) → LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders))
  (Tb : EvenTables M hsize Λ val) (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb)

namespace RowVisit

end RowVisit

end Bridge

end SymPlGH.Evaluation.Odd.Record
