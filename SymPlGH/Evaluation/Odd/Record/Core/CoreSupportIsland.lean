module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportClosed
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportBlock
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandHook

/-!
# The support of an island core from the entry of its enlarged root

Lemma 14.37 (`J = d_Q^(-1/2) x_(i_0) Λ_N(w)`, `w` the representative of
`u_c` in the fixed list of coordinates indexed by all pairs `(b', b)` and their multiplicities, and `Λ_N(w)` is
`0` or `c' w'`; the support of the column of `J` is the union, over the values `l` of the bounded closure data (the
readings on `b_N` and on `N`), of the intersections of the fibre `{closure data = l}` with the classes on which
`Λ_N^l(w) ≠ 0`).

The hook of the probe evaluator at the lifts at a core `(Λ_N ; U)` with one selected input letter `x` is the read-off
at the typed letter of `[x]` at its left lift of the composite step of the closure on the entry of the enlarged root,
read at the label and the twist `1` (`islandHPL`, `evalPL_comp_local`; Section 14). So its entry at a column is
nonzero exactly when the entry of the root has a representative `r` whose image under the table of the closure has a
nonzero read-off at the typed letter (`islandHPL_nz_iff`). With the closure read through a finite table of its
reading, the support of the core is the union over the triples of a value of the closure reading, an input letter and a
label of the directions of the root (`coreTriples`) of the fibres of the two readings and the direction fibre of the
root (`coreSupport_iff`), the identity `hS` of `denotesAt_coreLeafBlock_of_segment`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)

section ReadOff

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {P : ProbeTables M hsize Λ val} {T : EvenTables M hsize Λ val}

/-- Whether a read-off is a ledger times a representative of the row evaluator. -/
def readIsNZ (x : Option (Option (Λ × Fin T.n))) : Bool :=
  match x with
  | some (some _) => true
  | _ => false

/-- **The nonzero read-offs**: a nonzero probe entry whose representative has a nonzero read-off. -/
theorem readE_eq_some_some_iff (Rd : ReadTables P T) (s : Σ a : Fin R.letters, Fin (R.readerCount a))
    (c : Fin M.blocks) (x : P.Entry) :
    (∃ g r, Rd.readE s c x = some (some (g, r))) ↔ ∃ r', (∃ g, x = some (some (g, r'))) ∧
      readIsNZ (T := T) (Rd.rd s c r') = true := by
  unfold ReadTables.readE readIsNZ
  constructor
  · rintro ⟨g, r, h⟩
    split at h
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · rename_i g₁ r'
      refine ⟨r', ⟨g₁, rfl⟩, ?_⟩
      split at h
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · rename_i g₂ r₂ heq
        rw [heq]
  · rintro ⟨r', ⟨g₁, rfl⟩, h⟩
    simp only
    split at h
    · rename_i g₂ r₂ heq
      rw [heq]
      exact ⟨_, _, rfl⟩
    · exact absurd h (by simp)

end ReadOff

section Island

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
  {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : SymPlGH.Record.Direct.WordProgram) (lift : Fin n → H)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (P : ProbeTables M hsize Λ val) {T : EvenTables M hsize Λ val} (Rd : ReadTables P T)
  (tySel : List (Σ a : Fin n, Fin (readers a)) → H → SelWord R) (closeL localL stripL : ℕ → Bool)

/-- Whether the closure entry `x` sends the representative `r` of the root to a representative with a nonzero read-off
at the letter `s` and the column `c`. -/
def coreCond (x : P.LEntry) (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (c : Fin M.blocks) (r : Fin P.n) :
    Bool :=
  (List.finRange P.n).any fun r' => compTo P x r r' && readIsNZ (T := T) (Rd.rd s c r')

/-- **The entry of the hook at a core is nonzero exactly when the root has a representative read off by the closure**
(Lemma 14.37; Section 14): at a core `cl; U` read at the lifts, with a closure recognised by the local test
and one selected input letter `x`, whose typed selected letter at its left lift is `sx`; the root is read at the label
and the twist `1`. -/
theorem islandHPL_nz_iff (AL : LiftSelAlg n readers R.Perms H mv)
    (LH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry)
    (SH : CExpr S → CExpr S → CExpr S → CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks →
      (Fin M.blocks → P.Entry) → P.Entry)
    (PH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → P.Entry)
    (cl U : CExpr S) (hcl : isLocalC closeL localL cl = true) (ys : List (Fin d)) (off : ℕ) (ρ : H)
    (σ sv : AL.Sel) (x : Σ a : Fin n, Fin (readers a)) (hσ : AL.den σ = [x])
    (sx : Σ a : Fin R.letters, Fin (R.readerCount a)) (hsx : tySel [x] (leftLift lift [x.1] ρ) = [sx])
    (col : Fin M.blocks) :
    (∃ g r, islandHPL code act inProgram outP ws lift AL P Rd tySel closeL localL stripL LH SH PH (.comp cl U) ys off ρ σ sv
        col = some (some (g, r))) ↔
      ∃ r, (∃ g, evalPL code act inProgram outP ws AL P (isLocalC closeL localL) (isStripC stripL) LH SH PH U
          (ys.drop (nVars cl)) (off + nWord cl) ρ 1 1 sv col = some (some (g, r))) ∧
        coreCond P Rd (LH cl (ys.take (nVars cl)) off ρ 1 1) sx col r = true := by
  unfold islandHPL
  rw [hσ]
  simp only
  rw [hsx]
  simp only
  rw [readE_eq_some_some_iff, evalPL_comp_local _ _ hcl]
  constructor
  · rintro ⟨r', hc, hrd⟩
    obtain ⟨r, hy, hto⟩ := (compE_eq_some_some_iff _ _ r').mp hc
    refine ⟨r, hy, ?_⟩
    unfold coreCond
    rw [List.any_eq_true]
    exact ⟨r', List.mem_finRange _, by rw [hto, hrd]; rfl⟩
  · rintro ⟨r, hy, hcond⟩
    unfold coreCond at hcond
    rw [List.any_eq_true] at hcond
    obtain ⟨r', -, h⟩ := hcond
    simp only [Bool.and_eq_true] at h
    exact ⟨r', (compE_eq_some_some_iff _ _ r').mpr ⟨r, hy, h.1⟩, h.2⟩

/-- **The triples of the block of a core at a column** (Lemma 14.37): a value of the closure reading (its fibre at
`clIdx`), an input letter (its fibre at `selIdx`, read in the datum by `tyL`) and a label of the directions of the root
whose representative has an image under the closure with a nonzero read-off at the letter. -/
def coreTriples {α β : Type} (clVals : List α) (clIdx : α → ℕ) (clT : α → P.LEntry) (selVals : List β)
    (selIdx : β → ℕ) (tyL : β → Σ a : Fin R.letters, Fin (R.readerCount a)) (col : Fin M.blocks) :
    List (ℕ × ℕ × Fin (coreDirN P)) :=
  clVals.flatMap fun a => selVals.flatMap fun s =>
    ((List.finRange (coreDirN P)).filter fun i => coreCond P Rd (clT a) (tyL s) col ((coreDirCode P).symm i).1).map
      fun i => (clIdx a, selIdx s, i)

/-- Membership in the core triples. -/
theorem mem_coreTriples {α β : Type} {clVals : List α} {clIdx : α → ℕ} {clT : α → P.LEntry} {selVals : List β}
    {selIdx : β → ℕ} {tyL : β → Σ a : Fin R.letters, Fin (R.readerCount a)} {col : Fin M.blocks}
    {x : ℕ × ℕ × Fin (coreDirN P)} :
    x ∈ coreTriples P Rd clVals clIdx clT selVals selIdx tyL col ↔
      ∃ a ∈ clVals, ∃ s ∈ selVals, x.1 = clIdx a ∧ x.2.1 = selIdx s ∧
        coreCond P Rd (clT a) (tyL s) col ((coreDirCode P).symm x.2.2).1 = true := by
  simp only [coreTriples, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a, ha, s, hs, i, hi, rfl⟩
    exact ⟨a, ha, s, hs, rfl, rfl, hi⟩
  · rintro ⟨a, ha, s, hs, h1, h2, h3⟩
    refine ⟨a, ha, s, hs, x.2.2, h3, ?_⟩
    rw [← h1, ← h2]

/-- **The support of a core is a union over its triples** (Lemma 14.37; the identity `hS` of
`denotesAt_coreLeafBlock_of_segment`):
when the support of the core at a reached column is the support of the entry of its hook at the lifts, its input is one
selected letter read by a reading with fibres at `selIdx`, read in the datum by `tyL` at its left lift, its closure
entry is read through a finite table of a reading with fibres at `clIdx`, and the directions `dr` of the root are the
representatives of its entries with its top label `topU` and its label `twU`. -/
theorem coreSupport_iff {N q : ℕ} (D : (Fin N → Fin q) → Prop)
    (AL : (Fin N → Fin q) → LiftSelAlg n readers R.Perms H mv) (okc : Fin M.blocks → Prop) (cl U : CExpr S)
    (hcl : isLocalC closeL localL cl = true)
    (LHz : (Fin N → Fin q) → CExpr S → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry)
    (SHz : (z : Fin N → Fin q) → CExpr S → CExpr S → CExpr S → CExpr S → List (Fin d) → ℕ → H → R.Perms → H →
      (AL z).Sel → Fin M.blocks → (Fin M.blocks → P.Entry) → P.Entry)
    (PHz : (z : Fin N → Fin q) → CExpr S → List (Fin d) → ℕ → H → R.Perms → H → (AL z).Sel → Fin M.blocks → P.Entry)
    (ys : (Fin N → Fin q) → List (Fin d)) (off : ℕ) (ρ : H) (σ sv : (z : Fin N → Fin q) → (AL z).Sel)
    (sv' : Fin M.blocks → (Fin N → Fin q) → Prop) (rel : ℕ → (Fin N → Fin q) → Prop)
    (dr : Fin M.blocks → Fin (coreDirN P) → (Fin N → Fin q) → Prop)
    (hsv : ∀ col z, sv' col z ↔ okc col ∧ D z ∧ ∃ g r,
      islandHPL code act inProgram outP ws lift (AL z) P Rd tySel closeL localL stripL (LHz z) (SHz z) (PHz z) (.comp cl U)
        (ys z) off ρ (σ z) (sv z) col = some (some (g, r)))
    (inL : (Fin N → Fin q) → Σ a : Fin n, Fin (readers a)) (hσ : ∀ z, D z → (AL z).den (σ z) = [inL z])
    (tyL : (Σ a : Fin n, Fin (readers a)) → Σ a : Fin R.letters, Fin (R.readerCount a))
    (htyL : ∀ x, tySel [x] (leftLift lift [x.1] ρ) = [tyL x])
    (selVals : List (Σ a : Fin n, Fin (readers a))) (selIdx : (Σ a : Fin n, Fin (readers a)) → ℕ)
    (hmemS : ∀ z, D z → inL z ∈ selVals) (hfibS : ∀ s ∈ selVals, ∀ z, rel (selIdx s) z ↔ D z ∧ inL z = s)
    {α : Type} (clVals : List α) (clR : (Fin N → Fin q) → α) (clIdx : α → ℕ) (clT : α → P.LEntry)
    (hclT : ∀ z, D z → LHz z cl ((ys z).take (nVars cl)) off ρ 1 1 = clT (clR z)) (hmemC : ∀ z, D z → clR z ∈ clVals)
    (hfibC : ∀ a ∈ clVals, ∀ z, rel (clIdx a) z ↔ D z ∧ clR z = a) (topU twU : (Fin N → Fin q) → R.Perms)
    (hU : ∀ col i z, dr col i z ↔ okc col ∧ D z ∧ (∃ g,
      evalPL code act inProgram outP ws (AL z) P (isLocalC closeL localL) (isStripC stripL) (LHz z) (SHz z) (PHz z) U
        ((ys z).drop (nVars cl)) (off + nWord cl) ρ 1 1 (sv z) col = some (some (g, ((coreDirCode P).symm i).1))) ∧
      topU z = ((coreDirCode P).symm i).2.1 ∧ twU z = ((coreDirCode P).symm i).2.2) :
    ∀ col z, sv' col z ↔ D z ∧ ∃ x ∈ coreTriples P Rd clVals clIdx clT selVals selIdx tyL col,
      rel x.1 z ∧ rel x.2.1 z ∧ dr col x.2.2 z := by
  intro col z
  rw [hsv col z]
  constructor
  · rintro ⟨hok, hz, hne⟩
    obtain ⟨r, ⟨g, hy⟩, hc⟩ := (islandHPL_nz_iff code act inProgram outP ws lift P Rd tySel closeL localL stripL (AL z)
      (LHz z) (SHz z) (PHz z) cl U hcl (ys z) off ρ (σ z) (sv z) (inL z) (hσ z hz) (tyL (inL z)) (htyL (inL z))
      col).mp hne
    rw [hclT z hz] at hc
    have hd : dr col (coreDirCode P (r, topU z, twU z)) z := by
      rw [hU, Equiv.symm_apply_apply]
      exact ⟨hok, hz, ⟨g, hy⟩, rfl, rfl⟩
    refine ⟨hz, (clIdx (clR z), selIdx (inL z), coreDirCode P (r, topU z, twU z)), (mem_coreTriples P Rd).mpr
      ⟨clR z, hmemC z hz, inL z, hmemS z hz, rfl, rfl, by rw [Equiv.symm_apply_apply]; exact hc⟩,
      (hfibC _ (hmemC z hz) z).mpr ⟨hz, rfl⟩, (hfibS _ (hmemS z hz) z).mpr ⟨hz, rfl⟩, hd⟩
  · rintro ⟨hz, x, hx, h1, h2, h3⟩
    obtain ⟨a, ha, s, hs, e1, e2, hc⟩ := (mem_coreTriples P Rd).mp hx
    rw [e1] at h1
    rw [e2] at h2
    obtain ⟨-, hra⟩ := (hfibC a ha z).mp h1
    obtain ⟨-, hrs⟩ := (hfibS s hs z).mp h2
    obtain ⟨hok, -, ⟨g, hy⟩, -, -⟩ := (hU col x.2.2 z).mp h3
    refine ⟨hok, hz, (islandHPL_nz_iff code act inProgram outP ws lift P Rd tySel closeL localL stripL (AL z) (LHz z)
      (SHz z) (PHz z) cl U hcl (ys z) off ρ (σ z) (sv z) (inL z) (hσ z hz) (tyL (inL z)) (htyL (inL z)) col).mpr
      ⟨_, ⟨g, hy⟩, ?_⟩⟩
    rw [hclT z hz, hra, hrs]
    exact hc

end Island

end SymPlGH.Evaluation.Odd.Record
