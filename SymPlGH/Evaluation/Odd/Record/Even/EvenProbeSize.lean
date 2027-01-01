module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeOps

/-!
# The weights and sizes of the columns of the probe walk

See Section 14. The weight of a probe entry is the weight of its ledger; the weight of a column of
the probe walk is the largest weight of the entries in its fields (`pcWt`). The composite and the tensor step of the
probe walk add at most two to the largest weight of their arguments and of the tables (`pcWt_pComp`, `pcWt_pTens`),
and the size of a column is linear in its weight (`pcBits_size_le`) and bounds it (`pcWt_le_size`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Weights

variable (PT : ProbeTables M hsize Λ val) (LB : LedgerOps Λ)

/-- The weight of a probe entry: the weight of its ledger. -/
def peWt : PT.Entry → ℕ
  | some (some a) => LB.wt a.1
  | _ => 0

/-- The weight of a local entry: the weight of its ledger. -/
def plWt : PT.LEntry → ℕ
  | some (some a) => LB.wt a.1
  | _ => 0

/-- The weight of a column of probe entries. -/
def pcolWt (x : Fin M.blocks → PT.Entry) : ℕ := Finset.univ.sup fun c => peWt PT LB (x c)

/-- The weight of the entries of a stored value at the representatives. -/
def stabWt (t : Fin PT.n → PT.Entry) : ℕ := Finset.univ.sup fun r => peWt PT LB (t r)

/-- The weight of a stored value. -/
def svWt (v : StripVal PT) : ℕ := max (peWt PT LB v.2.1) (max (peWt PT LB v.2.2.1) (stabWt PT LB v.2.2.2))

/-- The weight of a column of stored values. -/
def svColWt (v : Fin M.blocks → StripVal PT) : ℕ := Finset.univ.sup fun c => svWt PT LB (v c)

/-- **The weight of a column of the probe walk.** -/
def pcWt : PC PT → ℕ
  | .col x => pcolWt PT LB x
  | .loc a => plWt PT LB a
  | .strip v => svColWt PT LB v
  | .pass => 0

/-- The largest weight of the composite and the tensor tables. -/
def pTabW : ℕ :=
  max (Finset.univ.sup fun p : Fin PT.nL × Fin PT.n => peWt PT LB (PT.comp p.1 p.2))
    (Finset.univ.sup fun p : Fin PT.n × Fin PT.n => peWt PT LB (PT.tens p.1 p.2))

variable {PT LB}

/-- The weight of an entry of a column is at most the weight of the column. -/
theorem peWt_le_pcolWt (x : Fin M.blocks → PT.Entry) (c : Fin M.blocks) : peWt PT LB (x c) ≤ pcolWt PT LB x :=
  Finset.le_sup (f := fun c => peWt PT LB (x c)) (Finset.mem_univ c)

/-- A column whose entries all have weight at most `w` has weight at most `w`. -/
theorem pcolWt_le {x : Fin M.blocks → PT.Entry} {w : ℕ} (h : ∀ c, peWt PT LB (x c) ≤ w) : pcolWt PT LB x ≤ w :=
  Finset.sup_le fun c _ => h c

/-- The weight of an entry of a strip table is at most the weight of the table. -/
theorem peWt_le_stabWt (t : Fin PT.n → PT.Entry) (r : Fin PT.n) : peWt PT LB (t r) ≤ stabWt PT LB t :=
  Finset.le_sup (f := fun r => peWt PT LB (t r)) (Finset.mem_univ r)

/-- The weight of a strip value of a column of strip values is at most the weight of the column. -/
theorem svWt_le_svColWt (v : Fin M.blocks → StripVal PT) (c : Fin M.blocks) : svWt PT LB (v c) ≤ svColWt PT LB v :=
  Finset.le_sup (f := fun c => svWt PT LB (v c)) (Finset.mem_univ c)

/-- An entry of the composition table has weight at most the table weight `pTabW`. -/
theorem peWt_comp_le (a : Fin PT.nL) (r : Fin PT.n) : peWt PT LB (PT.comp a r) ≤ pTabW PT LB :=
  le_trans (Finset.le_sup (f := fun p : Fin PT.nL × Fin PT.n => peWt PT LB (PT.comp p.1 p.2)) (Finset.mem_univ (a, r)))
    (le_max_left _ _)

/-- An entry of the tensor table has weight at most the table weight `pTabW`. -/
theorem peWt_tens_le (r r' : Fin PT.n) : peWt PT LB (PT.tens r r') ≤ pTabW PT LB :=
  le_trans (Finset.le_sup (f := fun p : Fin PT.n × Fin PT.n => peWt PT LB (PT.tens p.1 p.2)) (Finset.mem_univ (r, r')))
    (le_max_right _ _)

/-- **The composite step of the probe evaluator adds at most two to the largest weight.** -/
theorem peWt_compE (a : PT.LEntry) (y : PT.Entry) :
    peWt PT LB (PT.compE a y) ≤ max (plWt PT LB a) (max (peWt PT LB y) (pTabW PT LB)) + 2 := by
  rw [pcompE_eq]
  rcases a with _ | _ | ⟨g₁, a⟩
  · simp [peWt]
  · simp [peWt]
  · rcases y with _ | _ | ⟨g₂, r⟩
    · simp [peWt]
    · simp [peWt]
    · simp only [obind_some]
      have ht := peWt_comp_le (LB := LB) a r
      rcases htc : PT.comp a r with _ | _ | ⟨g₃, r'⟩
      · simp [peWt]
      · simp [peWt]
      · rw [htc] at ht
        simp only [obind_some, peWt, plWt] at ht ⊢
        have := wt_mul3 LB g₁ g₂ g₃
        omega

/-- **The tensor step of the probe evaluator adds at most two to the largest weight.** -/
theorem peWt_tensE (x : Fin M.blocks → PT.Entry) (y : PT.Entry) :
    peWt PT LB (PT.tensE x y) ≤ max (pcolWt PT LB x) (max (peWt PT LB y) (pTabW PT LB)) + 2 := by
  rw [ptensE_eq]
  rcases y with _ | _ | ⟨g₂, r'⟩
  · simp [peWt]
  · simp [peWt]
  · simp only [obind_some]
    have hx := peWt_le_pcolWt (LB := LB) x (PT.outLeft r')
    rcases hxc : x (PT.outLeft r') with _ | _ | ⟨g₁, r⟩
    · simp [peWt]
    · simp [peWt]
    · simp only [obind_some]
      rw [hxc] at hx
      have ht := peWt_tens_le (LB := LB) r r'
      rcases htc : PT.tens r r' with _ | _ | ⟨g₃, r''⟩
      · simp [peWt]
      · simp [peWt]
      · rw [htc] at ht
        simp only [obind_some, peWt] at hx ht ⊢
        have := wt_mul3 LB g₁ g₂ g₃
        omega

/-- **A stored map adds at most one to the larger weight.** -/
theorem peWt_applyE (v : StripVal PT) (x : PT.Entry) :
    peWt PT LB (applyE PT v x) ≤ max (svWt PT LB v) (peWt PT LB x) + 1 := by
  rcases x with _ | _ | ⟨g, r⟩
  · simp only [applyE, svWt]
    omega
  · simp only [applyE, svWt]
    omega
  · simp only [applyE]
    have hr := peWt_le_stabWt (LB := LB) v.2.2.2 r
    rcases hv : v.2.2.2 r with _ | _ | ⟨g', r'⟩
    · simp [ProbeTables.scaleE, peWt]
    · simp [ProbeTables.scaleE, peWt]
    · rw [hv] at hr
      simp only [ProbeTables.scaleE, peWt, svWt] at hr ⊢
      have := LB.wt_mul g g'
      omega

/-- Applying a strip value to a column raises the weight by at most one over the larger of the two weights. -/
theorem peWt_applyVal (v : StripVal PT) (x : Fin M.blocks → PT.Entry) :
    peWt PT LB (applyVal PT v x) ≤ max (svWt PT LB v) (pcolWt PT LB x) + 1 := by
  have h1 := peWt_applyE (LB := LB) v (x v.1)
  have h2 := peWt_le_pcolWt (LB := LB) x v.1
  unfold applyVal
  omega

/-- **The composite step of the probe walk adds at most two to the largest weight.** -/
theorem pcWt_pComp (a b : PC PT) :
    pcWt PT LB (pComp none PT.compE (applyVal PT) a b) ≤ max (pcWt PT LB a) (max (pcWt PT LB b) (pTabW PT LB)) + 2 := by
  cases a with
  | loc e =>
      cases b with
      | col x =>
          simp only [pComp, pcWt]
          refine pcolWt_le fun c => le_trans (peWt_compE e (x c)) ?_
          have := peWt_le_pcolWt (LB := LB) x c
          omega
      | _ => simp [pComp, pcWt, pcolWt, peWt]
  | strip v =>
      cases b with
      | col x =>
          simp only [pComp, pcWt]
          refine pcolWt_le fun c => le_trans (peWt_applyVal (v c) x) ?_
          have := svWt_le_svColWt (LB := LB) v c
          omega
      | _ => simp [pComp, pcWt, pcolWt, peWt]
  | col x => cases b <;> simp [pComp, pcWt, pcolWt, peWt]
  | pass => cases b <;> simp [pComp, pcWt, pcolWt, peWt]

/-- **The tensor step of the probe walk adds at most two to the largest weight.** -/
theorem pcWt_pTens (a b : PC PT) :
    pcWt PT LB (pTens none PT.tensE a b) ≤ max (pcWt PT LB a) (max (pcWt PT LB b) (pTabW PT LB)) + 2 := by
  cases a with
  | pass => simp only [pTens]; omega
  | col x =>
      cases b with
      | pass => simp only [pTens, pcWt]; omega
      | col y =>
          simp only [pTens, pcWt]
          refine pcolWt_le fun c => le_trans (peWt_tensE x (y c)) ?_
          have := peWt_le_pcolWt (LB := LB) y c
          omega
      | _ => simp [pTens, pcWt, pcolWt, peWt]
  | loc e => cases b <;> simp [pTens, pcWt, pcolWt, peWt]
  | strip v => cases b <;> simp [pTens, pcWt, pcolWt, peWt]

end Weights

/-! ## Sizes -/

section Sizes

variable (PT : ProbeTables M hsize Λ val) (LB : LedgerOps Λ)

/-- The largest size of a representative of a probe row. -/
def pFinK : ℕ :=
  max (Finset.univ.sup fun r : Fin PT.n => (finBitEncoding PT.n).size r)
    (max (Finset.univ.sup fun a : Fin PT.nL => (finBitEncoding PT.nL).size a)
      (Finset.univ.sup fun c : Fin M.blocks => (finBitEncoding M.blocks).size c))

/-- **A bound of the size of an entry of weight at most `w`.** -/
def peBnd (w : ℕ) : ℕ := 2 * (LB.sizeK * (w + 1)) + pFinK PT + 3

variable {PT LB}

/-- The encoding size of an entry is at most the bound `peBnd` at its weight. -/
theorem peBits_size_le (x : PT.Entry) : (peBits PT LB).size x ≤ peBnd PT LB (peWt PT LB x) := by
  rcases x with _ | _ | ⟨g, r⟩
  · simp [peBnd]
  · simp [peBnd]
  · have hr : (finBitEncoding PT.n).size r ≤ pFinK PT :=
      le_trans (Finset.le_sup (f := fun r : Fin PT.n => (finBitEncoding PT.n).size r) (Finset.mem_univ r))
        (le_max_left _ _)
    have hg := LB.size_le g
    simp only [peBits, optionBitEncoding_size_some, prodBitEncoding_size, peWt, peBnd]
    omega

/-- The encoding size of a lifted entry is at most the bound `peBnd` at its weight. -/
theorem plBits_size_le (x : PT.LEntry) : (plBits PT LB).size x ≤ peBnd PT LB (plWt PT LB x) := by
  rcases x with _ | _ | ⟨g, a⟩
  · simp [peBnd]
  · simp [peBnd]
  · have ha : (finBitEncoding PT.nL).size a ≤ pFinK PT :=
      le_trans (Finset.le_sup (f := fun a : Fin PT.nL => (finBitEncoding PT.nL).size a) (Finset.mem_univ a))
        (le_trans (le_max_left _ _) (le_max_right _ _))
    have hg := LB.size_le g
    simp only [plBits, optionBitEncoding_size_some, prodBitEncoding_size, plWt, peBnd]
    omega

/-- The entry size bound is monotone in the weight. -/
theorem peBnd_mono {w w' : ℕ} (h : w ≤ w') : peBnd PT LB w ≤ peBnd PT LB w' := by
  unfold peBnd
  have := Nat.mul_le_mul_left LB.sizeK (show w + 1 ≤ w' + 1 by omega)
  omega

variable (PT LB)

/-- **A bound of the size of a column of entries of weight at most `w`.** -/
def pcolBnd (w : ℕ) : ℕ := 2 * (M.blocks * (peBnd PT LB w + 1) + 1)

/-- **A bound of the size of a stored value of weight at most `w`.** -/
def svBnd (w : ℕ) : ℕ :=
  2 * pFinK PT + 1 + (2 * peBnd PT LB w + 1 + (2 * peBnd PT LB w + 1 + 2 * (PT.n * (peBnd PT LB w + 1) + 1)))

/-- **A bound of the size of a column of the probe walk of weight at most `w`.** -/
def pcBnd (w : ℕ) : ℕ :=
  2 * Nat.size 3 + 1 + (2 * pcolBnd PT LB w + 1 + (2 * peBnd PT LB w + 1 + 2 * (M.blocks * (svBnd PT LB w + 1) + 1)))

variable {PT LB}

/-- A column of weight at most `w` has encoding size at most `pcolBnd w`. -/
theorem pcolBits_size_le (x : Fin M.blocks → PT.Entry) {w : ℕ} (h : pcolWt PT LB x ≤ w) :
    (pcolBits PT LB).size x ≤ pcolBnd PT LB w := by
  have := finitePiBitEncoding_size_le (fun _ : Fin M.blocks => peBits PT LB) x (peBnd PT LB w) fun c =>
    (peBits_size_le (x c)).trans (peBnd_mono ((peWt_le_pcolWt x c).trans h))
  simpa [pcolBits, pcolBnd] using this

/-- A strip table of weight at most `w` has encoding size at most the list bound of its `n` entries at `peBnd w`. -/
theorem stabBits_size_le (t : Fin PT.n → PT.Entry) {w : ℕ} (h : stabWt PT LB t ≤ w) :
    (stabBits PT LB).size t ≤ 2 * (PT.n * (peBnd PT LB w + 1) + 1) := by
  have := finitePiBitEncoding_size_le (fun _ : Fin PT.n => peBits PT LB) t (peBnd PT LB w) fun r =>
    (peBits_size_le (t r)).trans (peBnd_mono ((peWt_le_stabWt t r).trans h))
  simpa [stabBits] using this

/-- A strip value of weight at most `w` has encoding size at most `svBnd w`. -/
theorem svBits_size_le (v : StripVal PT) {w : ℕ} (h : svWt PT LB v ≤ w) :
    (svBits PT LB).size v ≤ svBnd PT LB w := by
  obtain ⟨c, e₁, e₂, t⟩ := v
  have hc : (finBitEncoding M.blocks).size c ≤ pFinK PT :=
    le_trans (Finset.le_sup (f := fun c : Fin M.blocks => (finBitEncoding M.blocks).size c) (Finset.mem_univ c))
      (le_trans (le_max_right _ _) (le_max_right _ _))
  simp only [svWt] at h
  have h1 := (peBits_size_le e₁).trans (peBnd_mono (LB := LB) (show peWt PT LB e₁ ≤ w by omega))
  have h2 := (peBits_size_le e₂).trans (peBnd_mono (LB := LB) (show peWt PT LB e₂ ≤ w by omega))
  have h3 := stabBits_size_le t (show stabWt PT LB t ≤ w by omega)
  simp only [svBits, prodBitEncoding_size, svBnd]
  omega

/-- A column of strip values of weight at most `w` has encoding size at most the list bound of its entries at `svBnd
w`. -/
theorem svColBits_size_le (v : Fin M.blocks → StripVal PT) {w : ℕ} (h : svColWt PT LB v ≤ w) :
    (svColBits PT LB).size v ≤ 2 * (M.blocks * (svBnd PT LB w + 1) + 1) := by
  have := finitePiBitEncoding_size_le (fun _ : Fin M.blocks => svBits PT LB) v (svBnd PT LB w) fun c =>
    svBits_size_le (v c) ((svWt_le_svColWt v c).trans h)
  simpa [svColBits] using this

/-- The column size bound is monotone in the weight. -/
theorem pcolBnd_mono {w w' : ℕ} (h : w ≤ w') : pcolBnd PT LB w ≤ pcolBnd PT LB w' := by
  unfold pcolBnd
  have := Nat.mul_le_mul_left M.blocks (Nat.add_le_add_right (peBnd_mono (PT := PT) (LB := LB) h) 1)
  omega

/-- The strip value size bound is monotone in the weight. -/
theorem svBnd_mono {w w' : ℕ} (h : w ≤ w') : svBnd PT LB w ≤ svBnd PT LB w' := by
  unfold svBnd
  have h1 := peBnd_mono (PT := PT) (LB := LB) h
  have := Nat.mul_le_mul_left PT.n (Nat.add_le_add_right h1 1)
  omega

/-- The probe column size bound is monotone in the weight. -/
theorem pcBnd_mono {w w' : ℕ} (h : w ≤ w') : pcBnd PT LB w ≤ pcBnd PT LB w' := by
  unfold pcBnd
  have h1 := pcolBnd_mono (PT := PT) (LB := LB) h
  have h2 := peBnd_mono (PT := PT) (LB := LB) h
  have := Nat.mul_le_mul_left M.blocks (Nat.add_le_add_right (svBnd_mono (PT := PT) (LB := LB) h) 1)
  omega

/-- **The size of a column of the probe walk is linear in its weight.** -/
theorem pcBits_size_le (x : PC PT) {w : ℕ} (h : pcWt PT LB x ≤ w) : (pcBits PT LB).size x ≤ pcBnd PT LB w := by
  rw [pcBits_size]
  have h0 : pcolWt PT LB (fun _ : Fin M.blocks => (none : PT.Entry)) = 0 :=
    Nat.eq_zero_of_le_zero (pcolWt_le fun _ => le_rfl)
  have hu : svColWt PT LB (undefVal PT) = 0 := by
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun c _ => ?_)
    simp [svWt, undefVal, peWt, stabWt]
  have hz : plWt PT LB (none : PT.LEntry) = 0 := rfl
  have htag : ∀ t : ℕ, t ≤ 3 → Nat.size t ≤ Nat.size 3 := fun t ht => Nat.size_le_size ht
  cases x with
  | col y =>
      simp only [pcFields, pctBits, prodBitEncoding_size, natBitEncoding_size_eq_natSize, pcBnd]
      have h1 := pcolBits_size_le y (show pcolWt PT LB y ≤ w from h)
      have h2 := plBits_size_le (PT := PT) (LB := LB) (none : PT.LEntry)
      have h3 := svColBits_size_le (undefVal PT) (show svColWt PT LB (undefVal PT) ≤ w by omega)
      rw [hz] at h2
      have h4 := peBnd_mono (PT := PT) (LB := LB) (Nat.zero_le w)
      have h5 := htag 0 (by omega)
      omega
  | loc a =>
      simp only [pcFields, pctBits, prodBitEncoding_size, natBitEncoding_size_eq_natSize, pcBnd]
      have h1 := pcolBits_size_le (fun _ : Fin M.blocks => (none : PT.Entry))
        (show pcolWt PT LB (fun _ : Fin M.blocks => (none : PT.Entry)) ≤ w by omega)
      have h2 := (plBits_size_le a).trans (peBnd_mono (show plWt PT LB a ≤ w from h))
      have h3 := svColBits_size_le (undefVal PT) (show svColWt PT LB (undefVal PT) ≤ w by omega)
      have h5 := htag 1 (by omega)
      omega
  | strip v =>
      simp only [pcFields, pctBits, prodBitEncoding_size, natBitEncoding_size_eq_natSize, pcBnd]
      have h1 := pcolBits_size_le (fun _ : Fin M.blocks => (none : PT.Entry))
        (show pcolWt PT LB (fun _ : Fin M.blocks => (none : PT.Entry)) ≤ w by omega)
      have h2 := plBits_size_le (PT := PT) (LB := LB) (none : PT.LEntry)
      rw [hz] at h2
      have h4 := peBnd_mono (PT := PT) (LB := LB) (Nat.zero_le w)
      have h3 := svColBits_size_le v (show svColWt PT LB v ≤ w from h)
      have h5 := htag 2 (by omega)
      omega
  | pass =>
      simp only [pcFields, pctBits, prodBitEncoding_size, natBitEncoding_size_eq_natSize, pcBnd]
      have h1 := pcolBits_size_le (fun _ : Fin M.blocks => (none : PT.Entry))
        (show pcolWt PT LB (fun _ : Fin M.blocks => (none : PT.Entry)) ≤ w by omega)
      have h2 := plBits_size_le (PT := PT) (LB := LB) (none : PT.LEntry)
      rw [hz] at h2
      have h4 := peBnd_mono (PT := PT) (LB := LB) (Nat.zero_le w)
      have h3 := svColBits_size_le (undefVal PT) (show svColWt PT LB (undefVal PT) ≤ w by omega)
      have h5 := htag 3 le_rfl
      omega

/-- The weight of an entry is at most its encoding size. -/
theorem peWt_le_size (x : PT.Entry) : peWt PT LB x ≤ (peBits PT LB).size x := by
  rcases x with _ | _ | ⟨g, r⟩
  · simp [peWt]
  · simp [peWt]
  · have := LB.wt_le g
    simp only [peBits, optionBitEncoding_size_some, prodBitEncoding_size, peWt]
    omega

/-- The weight of a lifted entry is at most its encoding size. -/
theorem plWt_le_size (x : PT.LEntry) : plWt PT LB x ≤ (plBits PT LB).size x := by
  rcases x with _ | _ | ⟨g, a⟩
  · simp [plWt]
  · simp [plWt]
  · have := LB.wt_le g
    simp only [plBits, optionBitEncoding_size_some, prodBitEncoding_size, plWt]
    omega

/-- The weight of a column is at most its encoding size. -/
theorem pcolWt_le_size (x : Fin M.blocks → PT.Entry) : pcolWt PT LB x ≤ (pcolBits PT LB).size x :=
  pcolWt_le fun c => (peWt_le_size (x c)).trans
    (finitePiBitEncoding_entry_size_le (fun _ : Fin M.blocks => peBits PT LB) x c)

/-- The weight of a strip value is at most its encoding size. -/
theorem svWt_le_size (v : StripVal PT) : svWt PT LB v ≤ (svBits PT LB).size v := by
  obtain ⟨c, e₁, e₂, t⟩ := v
  have h1 := peWt_le_size (PT := PT) (LB := LB) e₁
  have h2 := peWt_le_size (PT := PT) (LB := LB) e₂
  have h3 : stabWt PT LB t ≤ (stabBits PT LB).size t := Finset.sup_le fun r _ => (peWt_le_size (t r)).trans
    (finitePiBitEncoding_entry_size_le (fun _ : Fin PT.n => peBits PT LB) t r)
  simp only [svWt, svBits, prodBitEncoding_size]
  omega

/-- The weight of a column of strip values is at most its encoding size. -/
theorem svColWt_le_size (v : Fin M.blocks → StripVal PT) : svColWt PT LB v ≤ (svColBits PT LB).size v :=
  Finset.sup_le fun c _ => (svWt_le_size (v c)).trans
    (finitePiBitEncoding_entry_size_le (fun _ : Fin M.blocks => svBits PT LB) v c)

/-- **The weight of a column of the probe walk is at most its size.** -/
theorem pcWt_le_size (x : PC PT) : pcWt PT LB x ≤ (pcBits PT LB).size x := by
  rw [pcBits_size]
  cases x with
  | col y =>
      have := pcolWt_le_size (PT := PT) (LB := LB) y
      simp only [pcFields, pcWt, pctBits, prodBitEncoding_size]
      omega
  | loc a =>
      have := plWt_le_size (PT := PT) (LB := LB) a
      simp only [pcFields, pcWt, pctBits, prodBitEncoding_size]
      omega
  | strip v =>
      have := svColWt_le_size (PT := PT) (LB := LB) v
      simp only [pcFields, pcWt, pctBits, prodBitEncoding_size]
      omega
  | pass => simp [pcWt]

end Sizes

end SymPlGH.Evaluation.Odd.Record.EvenProg
