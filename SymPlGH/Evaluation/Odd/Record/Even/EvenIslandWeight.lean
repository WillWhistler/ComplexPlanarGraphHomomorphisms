module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripMemo
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandHook
public import SymPlGH.Even.Direct.Compile.CompileProgramTokens
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntryOps
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandTables

/-!
# The weights of the entries of the island hook

Section 14 (along a reused word each result is stored by word node,
orientation, finite local data and accumulated permutation, and the bounds of Section 12 and Lemma 14.37
give polynomially many entries of polynomial bit length, even for exponential expanded words),
Lemma 14.37 (a concatenation passes the intermediate block and direction and multiplies the increments).

The weight of a probe entry is the weight of its ledger (`ProbeTables.pew`, EvenIslandTables, under `LB.wt`). A
composite and a tensor step add at most two to the largest weight of their entries and of the tables (`pew_compE`,
`pew_tensE`), the read-off at most one (`ew_readE`). A stored value of a word subdivision (`StripVal`) weighs at most
its largest entry; a concatenation adds one (`storedW_compVal`), so the stored value of a node of the decorated program
weighs at most the weight of the letter values plus the length of the program (`storedW_stripMemo`), however long its
word, over any letters and ports. Hence the decorated strip handle adds one to the weights of the child and of the
program (`pew_stripSHD`), the probe evaluator on the enlarged form adds two per token (`pew_evalP`), and the island hook
at a core weighs at most a bound of the tables and handles plus twice the number of tokens of the core (`ew_islandH`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion DecoProgram Letter OExpr portWordAt)
open EvenProg (LedgerOps ew wt_mul3)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## Weights of probe entries -/

namespace ProbeTables

variable (P : ProbeTables M hsize Λ val) (LB : LedgerOps Λ)

/-- The weight of a column of probe entries: the largest weight of its entries. -/
def pcw (x : Fin M.blocks → P.Entry) : ℕ := Finset.univ.sup fun c => P.pew LB.wt (x c)

/-- The largest weight of the composite table. -/
def pcompW : ℕ := Finset.univ.sup fun p : Fin P.nL × Fin P.n => P.pew LB.wt (P.comp p.1 p.2)

/-- The largest weight of the tensor table. -/
def ptensW : ℕ := Finset.univ.sup fun p : Fin P.n × Fin P.n => P.pew LB.wt (P.tens p.1 p.2)

variable {P LB}

/-- The weight of an entry of a column is at most the column weight. -/
theorem pew_le_pcw (x : Fin M.blocks → P.Entry) (c : Fin M.blocks) : P.pew LB.wt (x c) ≤ P.pcw LB x :=
  Finset.le_sup (f := fun c => P.pew LB.wt (x c)) (Finset.mem_univ c)

/-- A column with entries of weight at most `w` has weight at most `w`. -/
theorem pcw_le {x : Fin M.blocks → P.Entry} {w : ℕ} (h : ∀ c, P.pew LB.wt (x c) ≤ w) : P.pcw LB x ≤ w :=
  Finset.sup_le fun c _ => h c

/-- A constant column has weight at most the weight of its entry. -/
theorem pcw_const (e : P.Entry) : P.pcw LB (fun _ => e) ≤ P.pew LB.wt e := pcw_le fun _ => le_rfl

/-- The weight of a composite entry is at most the composite bound. -/
theorem pew_comp_le (a : Fin P.nL) (r : Fin P.n) : P.pew LB.wt (P.comp a r) ≤ P.pcompW LB :=
  Finset.le_sup (f := fun p : Fin P.nL × Fin P.n => P.pew LB.wt (P.comp p.1 p.2)) (Finset.mem_univ (a, r))

/-- The weight of a tensor entry is at most the tensor bound. -/
theorem pew_tens_le (r r' : Fin P.n) : P.pew LB.wt (P.tens r r') ≤ P.ptensW LB :=
  Finset.le_sup (f := fun p : Fin P.n × Fin P.n => P.pew LB.wt (P.tens p.1 p.2)) (Finset.mem_univ (r, r'))

/-- **The composite step adds at most two to the largest weight.** -/
theorem pew_compE (x : P.LEntry) (y : P.Entry) :
    P.pew LB.wt (P.compE x y) ≤ max (P.plw LB.wt x) (max (P.pew LB.wt y) (P.pcompW LB)) + 2 := by
  rcases x with _ | _ | ⟨g₁, a⟩
  · rcases y with _ | _ | ⟨g₂, r⟩ <;> simp [compE, pew]
  · simp [compE, pew]
  · rcases y with _ | _ | ⟨g₂, r⟩
    · simp [compE, pew]
    · simp [compE, pew]
    · have ht := pew_comp_le (LB := LB) a r
      rcases hc : P.comp a r with _ | _ | ⟨g₃, r'⟩
      · simp [compE, hc, pew]
      · simp [compE, hc, pew]
      · rw [hc] at ht
        simp only [compE, hc, pew, plw] at ht ⊢
        have := wt_mul3 LB g₁ g₂ g₃
        omega

/-- **The tensor step adds at most two to the largest weight.** -/
theorem pew_tensE (x : Fin M.blocks → P.Entry) (y : P.Entry) :
    P.pew LB.wt (P.tensE x y) ≤ max (P.pcw LB x) (max (P.pew LB.wt y) (P.ptensW LB)) + 2 := by
  rcases y with _ | _ | ⟨g₂, r'⟩
  · simp [tensE, pew]
  · simp [tensE, pew]
  · have hx := pew_le_pcw (LB := LB) x (P.outLeft r')
    rcases hxc : x (P.outLeft r') with _ | _ | ⟨g₁, r⟩
    · simp [tensE, hxc, pew]
    · simp [tensE, hxc, pew]
    · have ht := pew_tens_le (LB := LB) r r'
      rw [hxc] at hx
      rcases htc : P.tens r r' with _ | _ | ⟨g₃, r''⟩
      · simp [tensE, hxc, htc, pew]
      · simp [tensE, hxc, htc, pew]
      · rw [htc] at ht
        simp only [tensE, hxc, htc, pew] at hx ht ⊢
        have := wt_mul3 LB g₁ g₂ g₃
        omega

/-- Multiplying by a ledger adds at most one to the larger weight. -/
theorem pew_scaleE (g : Λ) (x : P.Entry) : P.pew LB.wt (P.scaleE g x) ≤ max (LB.wt g) (P.pew LB.wt x) + 1 := by
  rcases x with _ | _ | ⟨g', r⟩
  · simp [scaleE, pew]
  · simp [scaleE, pew]
  · exact LB.wt_mul g g'

end ProbeTables

/-! ## The read-off -/

namespace ReadTables

variable {P : ProbeTables M hsize Λ val} {T : EvenTables M hsize Λ val} (Rd : ReadTables P T) (LB : LedgerOps Λ)

/-- The largest weight of the read-off table. -/
def rdW : ℕ :=
  Finset.univ.sup fun p : (Σ a : Fin R.letters, Fin (R.readerCount a)) × Fin M.blocks × Fin P.n =>
    ew T LB (Rd.rd p.1 p.2.1 p.2.2)

variable {Rd LB}

end ReadTables

/-! ## Weights of stored values -/

section Stored

variable (P : ProbeTables M hsize Λ val) (LB : LedgerOps Λ)

/-- **The weight of a stored value**: the largest weight of its entries. -/
def storedW (v : StripVal P) : ℕ :=
  max (P.pew LB.wt v.2.1) (max (P.pew LB.wt v.2.2.1) (Finset.univ.sup fun r => P.pew LB.wt (v.2.2.2 r)))

/-- The bound of the stored values of one letter: the gates, the identities of one letter and the tables. -/
def letterW (WG WI : ℕ) : ℕ :=
  max (max WG WI) (max (LB.wt 1) (max (P.ptensW LB) (P.pcompW LB))) + 6

variable {P LB}

/-- The stored weight is bounded by the bounds of its parts. -/
theorem storedW_le {v : StripVal P} {w : ℕ} (h₁ : P.pew LB.wt v.2.1 ≤ w) (h₂ : P.pew LB.wt v.2.2.1 ≤ w)
    (h₃ : ∀ r, P.pew LB.wt (v.2.2.2 r) ≤ w) : storedW P LB v ≤ w :=
  max_le h₁ (max_le h₂ (Finset.sup_le fun r _ => h₃ r))

/-- The table entries have weight at most the stored weight. -/
theorem pew_tab_le_storedW (v : StripVal P) (r : Fin P.n) : P.pew LB.wt (v.2.2.2 r) ≤ storedW P LB v :=
  le_trans (Finset.le_sup (f := fun r => P.pew LB.wt (v.2.2.2 r)) (Finset.mem_univ r))
    (le_trans (le_max_right _ _) (le_max_right _ _))

/-- **A stored map adds at most one to the larger weight.** -/
theorem pew_applyE (v : StripVal P) (x : P.Entry) :
    P.pew LB.wt (applyE P v x) ≤ max (storedW P LB v) (P.pew LB.wt x) + 1 := by
  rcases x with _ | _ | ⟨g, r⟩
  · have : P.pew LB.wt v.2.1 ≤ storedW P LB v := le_max_left _ _
    exact le_trans this (by omega)
  · have : P.pew LB.wt v.2.2.1 ≤ storedW P LB v := le_trans (le_max_left _ _) (le_max_right _ _)
    exact le_trans this (by omega)
  · have h1 := ProbeTables.pew_scaleE (LB := LB) g (v.2.2.2 r)
    have h2 := pew_tab_le_storedW (LB := LB) v r
    have h3 : P.pew LB.wt (some (some (g, r))) = LB.wt g := rfl
    exact le_trans h1 (by omega)

/-- **A concatenation adds at most one to the weights of its parts.** -/
theorem storedW_compVal (v₁ v₂ : StripVal P) :
    storedW P LB (compVal P v₁ v₂) ≤ max (storedW P LB v₁) (storedW P LB v₂) + 1 := by
  have hv₂₁ : P.pew LB.wt v₂.2.1 ≤ storedW P LB v₂ := le_max_left _ _
  have hv₂₂ : P.pew LB.wt v₂.2.2.1 ≤ storedW P LB v₂ := le_trans (le_max_left _ _) (le_max_right _ _)
  refine storedW_le ?_ ?_ fun r => ?_
  · exact le_trans (pew_applyE (LB := LB) v₁ v₂.2.1) (by omega)
  · exact le_trans (pew_applyE (LB := LB) v₁ v₂.2.2.1) (by omega)
  · have h := pew_tab_le_storedW (LB := LB) v₂ r
    exact le_trans (pew_applyE (LB := LB) v₁ (v₂.2.2.2 r)) (by omega)

/-- The stored weight of the identity value is at most the weight of `1`. -/
theorem storedW_idVal (c : Fin M.blocks) : storedW P LB (idVal P c) ≤ LB.wt 1 :=
  storedW_le (Nat.zero_le _) (Nat.zero_le _) fun _ => le_rfl

/-- The weight of `1` is at most the letter weight. -/
theorem wt_one_le_letterW (WG WI : ℕ) : LB.wt 1 ≤ letterW P LB WG WI := by
  unfold letterW
  omega

end Stored

/-! ## The stored values of the decorated program -/

section Memo

variable {P : ProbeTables M hsize Λ val} {LB : LedgerOps Λ} {PD : DecoProgram} {D : DecoReading R} {α π : Type}
  {nextPort : α → π → π} {wl : Letter → α}
  {sF sD : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ a : Fin R.letters, Fin (R.readerCount a))}
  {gateE : α → π → R.Perms → P.LEntry}
  {idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry} {tC : R.Perms}

/-- **The stored value of one letter weighs at most `letterW`**, when the gates weigh at most `WG` and the identities
of one letter at most `WI`. -/
theorem storedW_letterVal {WG WI : ℕ} (hG : ∀ a Q h, P.plw LB.wt (gateE a Q h) ≤ WG)
    (hI : ∀ s t c, P.pew LB.wt (idE s t c) ≤ WI) (a : α) (Q : π)
    (f d : Σ a : Fin R.letters, Fin (R.readerCount a)) (h : R.Perms) (c : Fin M.blocks) :
    storedW P LB (letterVal P gateE idE tC a Q f d h c) ≤ letterW P LB WG WI := by
  have hg := hG a Q h
  have hf : P.pcw LB (fun c₂ => idE f tC c₂) ≤ WI := ProbeTables.pcw_le fun c₂ => hI f tC c₂
  have hk : ∀ e : P.Entry, P.pew LB.wt e ≤ max WI (LB.wt 1) →
      P.pew LB.wt (P.compE (gateE a Q h) (P.tensE (fun c₂ => idE f tC c₂) e)) ≤ letterW P LB WG WI := by
    intro e he
    have h1 := ProbeTables.pew_tensE (LB := LB) (fun c₂ => idE f tC c₂) e
    have h2 := ProbeTables.pew_compE (LB := LB) (gateE a Q h) (P.tensE (fun c₂ => idE f tC c₂) e)
    unfold letterW
    omega
  have hk2 : ∀ e : P.Entry, P.pew LB.wt e ≤ LB.wt 1 → ∀ (g₂ : Λ) (r' : Fin P.n), LB.wt g₂ ≤ WI →
      P.pew LB.wt (P.compE (gateE a Q h) (P.tensE (fun c₂ => idE f tC c₂)
        (P.tensE (fun _ => e) (some (some (g₂, r')))))) ≤ letterW P LB WG WI := by
    intro e he g₂ r' hg₂
    have h0 := ProbeTables.pew_tensE (LB := LB) (fun _ => e) (some (some (g₂, r')))
    have h0' := ProbeTables.pcw_const (LB := LB) e
    have h0'' : P.pew LB.wt (some (some (g₂, r'))) = LB.wt g₂ := rfl
    have h1 := ProbeTables.pew_tensE (LB := LB) (fun c₂ => idE f tC c₂)
      (P.tensE (fun _ => e) (some (some (g₂, r'))))
    have h2 := ProbeTables.pew_compE (LB := LB) (gateE a Q h)
      (P.tensE (fun c₂ => idE f tC c₂) (P.tensE (fun _ => e) (some (some (g₂, r')))))
    unfold letterW
    omega
  unfold letterVal
  rcases hd : idE d 1 c with _ | _ | ⟨g₂, r'⟩
  · dsimp only
    have h0 : P.pew LB.wt (none : P.Entry) ≤ max WI (LB.wt 1) := Nat.zero_le _
    exact storedW_le (hk _ h0) (hk _ h0) fun _ => hk _ h0
  · dsimp only
    have h0 : P.pew LB.wt (some none : P.Entry) ≤ max WI (LB.wt 1) := Nat.zero_le _
    exact storedW_le (hk _ h0) (hk _ h0) fun _ => hk _ h0
  · dsimp only
    have hg₂ : LB.wt g₂ ≤ WI := by
      have := hI d 1 c
      rw [hd] at this
      exact this
    exact storedW_le (hk2 none (Nat.zero_le _) g₂ r' hg₂) (hk2 (some none) (Nat.zero_le _) g₂ r' hg₂)
      fun r => hk2 (some (some (1, r))) le_rfl g₂ r' hg₂

/-- **The stored value of a node weighs at most the letter bound plus the node**: a concatenation adds one to the
weights of its parts, which are earlier nodes. -/
theorem storedW_stripMemo_le_index {WG WI : ℕ} (hG : ∀ a Q h, P.plw LB.wt (gateE a Q h) ≤ WG)
    (hI : ∀ s t c, P.pew LB.wt (idE s t c) ≤ WI) :
    ∀ (j : ℕ) (b : Bool) (g g' : R.Perms) (Q : π) (h : R.Perms) (c : Fin M.blocks),
      storedW P LB (stripMemo P PD D nextPort wl sF sD gateE idE tC j b g g' Q h c) ≤ letterW P LB WG WI + j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro b g g' Q h c
  have hid : storedW P LB (idVal P c) ≤ letterW P LB WG WI + j :=
    le_trans (storedW_idVal c) (le_trans (wt_one_le_letterW WG WI) (Nat.le_add_right _ _))
  rw [stripMemo]
  rcases hn : PD.node j with _ | p | ⟨l, r⟩ | i | ⟨hd, i⟩
  · dsimp only
    split
    · exact le_trans (storedW_letterVal hG hI _ _ _ _ _ _) (Nat.le_add_right _ _)
    · exact hid
  · dsimp only
    split
    · exact le_trans (storedW_letterVal hG hI _ _ _ _ _ _) (Nat.le_add_right _ _)
    · exact hid
  · dsimp only
    by_cases hl : l < j
    · by_cases hr : r < j
      · simp only [hl, hr, ↓reduceDIte]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · exact le_trans (ih l hl _ _ _ _ _ _) (by omega)
          · have h1 := ih r hr false g g' Q h c
            have h2 := ih l hl false g g' (portMemo PD nextPort wl r false Q) 1
              (stripMemo P PD D nextPort wl sF sD gateE idE tC r false g g' Q h c).1
            exact le_trans (storedW_compVal _ _) (by omega)
        · simp only [↓reduceIte]
          split
          · exact le_trans (ih r hr _ _ _ _ _ _) (by omega)
          · have h1 := ih l hl true g g' Q h c
            have h2 := ih r hr true g g' (portMemo PD nextPort wl l true Q) 1
              (stripMemo P PD D nextPort wl sF sD gateE idE tC l true g g' Q h c).1
            exact le_trans (storedW_compVal _ _) (by omega)
      · simp only [hl, hr, ↓reduceDIte]
        exact le_trans (ih l hl _ _ _ _ _ _) (by omega)
    · by_cases hr : r < j
      · simp only [hl, hr, ↓reduceDIte]
        exact le_trans (ih r hr _ _ _ _ _ _) (by omega)
      · simp only [hl, hr, ↓reduceDIte]
        exact hid
  · dsimp only
    by_cases hi : i < j
    · simp only [hi, ↓reduceDIte]
      exact le_trans (ih i hi _ _ _ _ _ _) (by omega)
    · simp only [hi, ↓reduceDIte]
      exact hid
  · dsimp only
    by_cases hi : i < j
    · simp only [hi, ↓reduceDIte]
      exact le_trans (ih i hi _ _ _ _ _ _) (by omega)
    · simp only [hi, ↓reduceDIte]
      exact hid

end Memo

/-! ## The decorated strip handle -/

section Strip

variable {P : ProbeTables M hsize Λ val} {LB : LedgerOps Λ}

end Strip

/-! ## The probe evaluator and the hook -/

section Eval

variable {d : ℕ} {code : R.Perms ↪ Fin d} {ws : SymPlGH.Record.Direct.WordProgram} {A : SelAlg R}
  {P : ProbeTables M hsize Λ val} {LB : LedgerOps Λ} {isLocal isStripP isLeafP : CExpr R.signature → Bool}
  {LH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → P.LEntry}
  {SH : CExpr R.signature → CExpr R.signature → CExpr R.signature → CExpr R.signature → List (Fin d) → ℕ →
    R.Perms → A.Sel → Fin M.blocks → (Fin M.blocks → P.Entry) → P.Entry}
  {PH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → A.Sel → Fin M.blocks → P.Entry}

end Eval

section Hook

variable {d : ℕ} {code : R.Perms ↪ Fin d} {ws : SymPlGH.Record.Direct.WordProgram} {A : SelAlg R}
  {P : ProbeTables M hsize Λ val} {T : EvenTables M hsize Λ val} {Rd : ReadTables P T} {LB : LedgerOps Λ}
  {closeL localL stripL leafL : ℕ → Bool}
  {LH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → P.LEntry}
  {SH : CExpr R.signature → CExpr R.signature → CExpr R.signature → CExpr R.signature → List (Fin d) → ℕ →
    R.Perms → A.Sel → Fin M.blocks → (Fin M.blocks → P.Entry) → P.Entry}
  {PH : CExpr R.signature → List (Fin d) → ℕ → R.Perms → A.Sel → Fin M.blocks → P.Entry}

end Hook


/-! ## The island hook on the tables -/

section Tables

end Tables

end SymPlGH.Evaluation.Odd.Record
