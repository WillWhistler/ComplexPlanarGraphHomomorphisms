module

public import SymPlGH.Paper.Section44WithinBoundsInv
public import SymPlGH.Paper.Section44WithinBoundsMatsComp
public import SymPlGH.Decision.Compile.Bal.OddPal.ColsSpan

/-!
# A computable bound on the shapes within the bounds of Theorem 44.4

A certificate `(s, g, w)` of the sorted odd branch that is valid, within the printed rows 13 to 26 of
Table 45.bounds (`PrintedRowsCert`) and within rule (VB1) of Section 41.4 (`WithinVB1`) has size
`tyNorm s + tyNorm g` at most `withinBnd c w` (`norm_le_withinBnd`), a computable function of the code and the
certificate of Lemma 45.1. The bound is read off in stages, each list bounded through the earlier ones:

1. the numbers that a row bounds, the matrices (`matsN0`, `slotSizeB`), the tables of slots, the words of
   exchangeable wires, the grading part and the layout without its rows (`stageOne`);
2. the rows of the layout, among the rows that validity asks for (`reqRowKeys`);
3. the generators of the whole category, among those of the plain calculus (`sharpItems`) and of the layout
   (`origGens`), and the header of the layout;
4. the queries (`reqQueryKeys`) and the further identities (`reqIdsAll`), which read the shape only through the
   earlier data (`Section44WithinBoundsInv`).

Each list of at most `k` members of a list `A` has size at most `k (|A| + 1)`, and the size of a computed list `A`
is bounded by the largest value over the enumerated values of the earlier stage (`maxEnum`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language

/-! ### Small facts -/

/-- Two distinct members of a list of length two are all its members. -/
theorem mem_two_of_ne {α : Type} {l : List α} {a b : α} (hl : l.length = 2) (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b)
    {x : α} (hx : x ∈ l) : x = a ∨ x = b := by
  match l, hl with
  | [p, q], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hx
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hx with rfl | rfl <;> simp_all

/-- (VB2) bounds the number of terms by one more than the square of the size. -/
theorem le_of_vb2Slots {size count : ℕ} (h : vb2Slots size count) : count ≤ 1 + size ^ 2 := by
  unfold vb2Slots at h
  by_cases hs : size = 0
  · have := h.2 hs; omega
  · simp only [hs, ↓reduceIte] at h; omega

/-- A word of exchangeable wires has size at most `6 k + 1` at `k` wires. -/
theorem tyNorm_le_of_symTok {t : List ℕ} (h : SymTok t) : tyNorm (.list .nat) t ≤ 6 * wires t + 1 := by
  obtain ⟨L, rfl⟩ : ∃ L, t = encW (SymPlGH.Decision.Spaces.Pair.wmap Bool.toNat (canonL L)) := ⟨_, h⟩
  have hw : wires (encW (SymPlGH.Decision.Spaces.Pair.wmap Bool.toNat (canonL L))) = L.length :=
    wlen_decW_encW_canonL L
  rw [hw]
  exact tyNorm_encW_canonL L

theorem vb4Sum_mono {d d' : ℕ} (h : d ≤ d') (lam : ℕ) : vb4Sum d lam ≤ vb4Sum d' lam := by
  unfold vb4Sum
  exact List.sum_le_sum fun j _ => Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h) j

theorem mem_allLets {fac : List ℕ} {a : LetC} (h : a ∈ allLets fac) : a.1 < fac.length := by
  unfold allLets at h
  obtain ⟨i, hi, ha⟩ := List.mem_flatMap.1 h
  rw [List.mem_range] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> exact hi

/-- A member of a list is its entry at some index below the length. -/
theorem exists_getD_of_mem {α : Type} {l : List α} {x : α} (d : α) (h : x ∈ l) :
    ∃ i, i < l.length ∧ l.getD i d = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
  exact ⟨i, hi, by rw [List.getD_eq_getElem]⟩

/-! ### The base quantities -/

section Base

variable (c : SheetCode) (w : PrimCert)

/-- `ν_num`: the dimension of the reference and the number of components. -/
def bNu : ℕ := nuNum w.n
/-- The cyclic factors (row 20). -/
def bF : ℕ := bNu w ^ 2
/-- The order of a finite factor (row 20). -/
def bFo : ℕ := lCut w.n (printedPeriod w) ^ (bNu w ^ 2)
/-- The letters of the shape: the two exchangeable letters and the remainders (rows 15, 16). -/
def bDl : ℕ := nRem w.n + 2
/-- The dimension of a letter of the shape (rows 15, 16). -/
def bDm : ℕ := dEx w.n + dRem w.n
/-- The size of the rule list of factors within row 20. -/
def bRA : ℕ := maxEnum (.list .nat) (fun fac => tyNorm (.list ruleCT) (allRules fac)) (bF w * (bFo w + 1))
/-- The carried wires: three for each ordered pair of components. -/
def bAns : ℕ := 3 * bNu w ^ 2
/-- The outer letters. -/
def bO : ℕ := 2 + 4 * bF w + bRA w + 2 * bAns w + 2 * bNu w
/-- The dimension of an outer letter (rows 18, 21, 24, (PC2) and the carried objects). -/
def bOD : ℕ := dLeg w.n + dGrade w.n (printedPeriod w) + dRel w.n (printedPeriod w) + dCarried w.n + dConn w.n
/-- The size of a letter code. -/
def bLS : ℕ := bNu w + bDm w + bOD w
/-- The codes of the letter table. -/
def bNO : ℕ := bDl w + bO w
/-- The summands of a wrap (VB2). -/
def bWS : ℕ := 1 + bLS w ^ 6
/-- The summands of a presented object of one letter (VB2). -/
def bPS : ℕ := 1 + (bLS w + 1) ^ 2
/-- The wraps. -/
def bWn : ℕ := 2 * bF w * (bDl w + 1)
/-- The slots of the grading part. -/
def bGS : ℕ := 8 * bF w + bWn w * bWS w + bRA w * (bPS w + 3) + bAns w * (bPS w + 3) + bNu w
/-- The matrices (VB1). -/
def bM : ℕ := matsN0 c w + bNu w + 2 * bNu w * bO w + bGS w + bWn w
/-- The size of a unit column of the reference. -/
def bUC : ℕ := maxEnum (.prod .nat .nat) (fun p => tyNorm (.list (.list Prog.numT)) (unitCol p.1 p.2)) (2 * bNu w)
/-- The size of the literal constants of the code. -/
def bLit : ℕ := tyNorm (.list (.list (.list Prog.numT))) (litConsts c w)
/-- The length of the strings of the listed maps and further tensors (row 26). -/
def bLL : ℕ := lenListed w.n (printedPeriod w)

end Base

/-! ### Stage one: the shape without its generators, queries and further identities -/

section StageShape

variable {s : Shape} {n M : ℕ}

/-- A list of slots of a shape with at most `M` matrices. -/
theorem tyNorm_slots_le {l : List ℕ} {k : ℕ} (hl : l.length ≤ k) (h : ∀ x ∈ l, x < M) :
    tyNorm (.list .nat) l ≤ k * (M + 1) :=
  tyNorm_list_le_mul hl fun x hx => (h x hx).le

/-- A table of slots. -/
theorem tyNorm_table_le {t : List (List ℕ)} {r cl : ℕ} {r' cl' : ℕ} (hr : r ≤ r') (hc : cl ≤ cl')
    (h : TableIn (List.range M) r cl t) : tyNorm (.list (.list .nat)) t ≤ r' * (cl' * (M + 1) + 1) := by
  refine tyNorm_list_le_mul (h.1.le.trans hr) fun row hrow => ?_
  obtain ⟨hl, hx⟩ := h.2 row hrow
  exact tyNorm_slots_le (hl.le.trans hc) fun x hx' => List.mem_range.1 (hx x hx')

/-- The letters of the shape number at most `n_rem + 2`. -/
theorem dims_length_le (hrem : s.nrem ≤ nRem n) (hsym : s.nsym ≤ 2) : s.dims.length ≤ nRem n + 2 := by
  unfold Shape.nrem at hrem
  omega

/-- The dimension of a letter of the shape is at most `d_ex + d_rem`. -/
theorem shape_dim_le_printed (hex : ∀ i < s.nsym, s.dim i ≤ dEx n)
    (hrd : ∀ l < s.nrem, s.dim (s.nsym + l) ≤ dRem n) (i : ℕ) : s.dim i ≤ dEx n + dRem n := by
  by_cases h1 : i < s.nsym
  · exact (hex i h1).trans (Nat.le_add_right _ _)
  · by_cases h2 : i < s.dims.length
    · have hl : i - s.nsym < s.nrem := by unfold Shape.nrem; omega
      have := hrd (i - s.nsym) hl
      rw [show s.nsym + (i - s.nsym) = i by omega] at this
      exact this.trans (Nat.le_add_left _ _)
    · have : s.dim i = 0 := by
        unfold Shape.dim
        rw [List.getD_eq_default _ _ (by omega)]
      omega

theorem tyNorm_dims_le (hrem : s.nrem ≤ nRem n) (hsym : s.nsym ≤ 2) (hex : ∀ i < s.nsym, s.dim i ≤ dEx n)
    (hrd : ∀ l < s.nrem, s.dim (s.nsym + l) ≤ dRem n) :
    tyNorm (.list .nat) s.dims ≤ (nRem n + 2) * (dEx n + dRem n + 1) := by
  refine tyNorm_list_le_mul (dims_length_le hrem hsym) fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem 0 hx
  exact shape_dim_le_printed hex hrd i

/-- The largest dimension of an exchangeable letter. -/
theorem exDimOf_le {d : ℕ} (hex : ∀ i < s.nsym, s.dim i ≤ d) : exDimOf s ≤ d := by
  unfold exDimOf
  have : ∀ y ∈ (List.range s.nsym).map s.dim, y ≤ d := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    exact hex i (List.mem_range.1 hi)
  clear hex
  generalize (List.range s.nsym).map s.dim = l at this
  induction l with
  | nil => exact Nat.zero_le _
  | cons y l ih =>
    rw [List.foldr_cons]
    exact max_le (this y List.mem_cons_self) (ih fun z hz => this z (List.mem_cons_of_mem _ hz))

/-- **The matrices.** -/
theorem tyNorm_mats_le {SB UC LC : ℕ} (hlen : s.mats.length ≤ M)
    (hent : ∀ m ∈ s.mats, m.1 ≤ SB ∧ m.2.1 ≤ SB ∧ (m.2.2 = none ∨ (∃ i < s.kdim, m.2.2 = some (unitCol s.kdim i)) ∨
      ∃ lit, m.2.2 = some lit ∧ tyNorm (.list (.list Prog.numT)) lit ≤ LC))
    (huc : ∀ i < s.kdim, tyNorm (.list (.list Prog.numT)) (unitCol s.kdim i) ≤ UC) :
    tyNorm (.list Prog.slotT) s.mats ≤ M * (2 * SB + UC + LC + 1 + 1) := by
  refine tyNorm_list_le_mul (m := 2 * SB + UC + LC + 1) hlen fun (m : ℕ × ℕ × Option (List (List NumC))) hm => ?_
  obtain ⟨h1, h2, h3⟩ := hent m hm
  rcases m with ⟨a, b, o⟩
  show a + (b + Option.elim o 0 fun y => tyNorm (.list (.list Prog.numT)) y + 1) ≤ _
  simp only at h1 h2 h3
  rcases h3 with rfl | ⟨i, hi, rfl⟩ | ⟨lit, rfl, hl⟩
  · simp only [Option.elim]; omega
  · simp only [Option.elim]; have := huc i hi; omega
  · simp only [Option.elim]; omega

/-- **The listed maps.** -/
theorem tyNorm_bmaps_le {R L : ℕ} (hlen : s.bmaps.length ≤ R) (hmats : s.mats.length ≤ M) (hrem : s.nrem ≤ nRem n)
    (hb : ∀ b ∈ s.bmaps, b.1 ≤ s.nrem ∧ b.2.1 ≤ s.nrem ∧ b.2.2.2 < s.mats.length)
    (hw : ∀ b ∈ s.bmaps, SymTok b.2.2.1 ∧ wires b.2.2.1 ≤ L) :
    tyNorm (.list Prog.bmT) s.bmaps ≤ R * (2 * nRem n + (6 * L + 1) + M + 1) := by
  refine tyNorm_list_le_mul (m := 2 * nRem n + (6 * L + 1) + M) hlen fun (b : ℕ × ℕ × List ℕ × ℕ) hbm => ?_
  obtain ⟨h1, h2, h3⟩ := hb b hbm
  obtain ⟨h4, h5⟩ := hw b hbm
  have h6 := tyNorm_le_of_symTok h4
  show b.1 + (b.2.1 + (tyNorm (.list .nat) b.2.2.1 + b.2.2.2)) ≤ _
  omega

/-- **The comparisons.** -/
theorem tyNorm_eblocks_le {B L : ℕ} (hmats : s.mats.length ≤ M) (hrem : s.nrem ≤ nRem n)
    (he : s.eblocks.length ≤ s.nrem + 1 ∧ ∀ row ∈ s.eblocks, row.length ≤ s.nrem ∧
      ∀ blk ∈ row, ∀ x ∈ blk, x.1 ≤ s.nrem ∧ x.2.2 < s.mats.length)
    (hblk : ∀ row ∈ s.eblocks, ∀ blk ∈ row, blk.length ≤ B)
    (hw : ∀ row ∈ s.eblocks, ∀ blk ∈ row, ∀ x ∈ blk, SymTok x.2.1 ∧ wires x.2.1 ≤ L) :
    tyNorm (.list (.list (.list Prog.eblT))) s.eblocks ≤
      (nRem n + 1) * (nRem n * (B * (nRem n + (6 * L + 1) + M + 1) + 1) + 1) := by
  refine tyNorm_list_le_mul (he.1.trans (by omega)) fun row hrow => ?_
  refine tyNorm_list_le_mul ((he.2 row hrow).1.trans hrem) fun blk hb => ?_
  refine tyNorm_list_le_mul (m := nRem n + (6 * L + 1) + M) (hblk row hrow blk hb) fun (x : ℕ × List ℕ × ℕ) hx => ?_
  obtain ⟨h1, h2⟩ := (he.2 row hrow).2 blk hb x hx
  obtain ⟨h4, h5⟩ := hw row hrow blk hb x hx
  have h6 := tyNorm_le_of_symTok h4
  show x.1 + (tyNorm (.list .nat) x.2.1 + x.2.2) ≤ _
  omega

/-- **The further tensors.** -/
theorem tyNorm_symGens_le {G L : ℕ} (hlen : s.symGens.length ≤ G) (hmats : s.mats.length ≤ M)
    (ht : ∀ t ∈ s.symGens, t.2.2 < s.mats.length ∧ SymTok t.1 ∧ SymTok t.2.1)
    (hw : ∀ t ∈ s.symGens, wires t.1 + wires t.2.1 ≤ L) :
    tyNorm (.list Prog.genT) s.symGens ≤ G * (6 * L + 2 + M + 1) := by
  refine tyNorm_list_le_mul (m := 6 * L + 2 + M) hlen fun (t : List ℕ × List ℕ × ℕ) htm => ?_
  obtain ⟨h1, h2, h3⟩ := ht t htm
  have h4 := tyNorm_le_of_symTok h2
  have h5 := tyNorm_le_of_symTok h3
  have h6 := hw t htm
  show tyNorm (.list .nat) t.1 + (tyNorm (.list .nat) t.2.1 + t.2.2) ≤ _
  omega

end StageShape

/-! ### Stage one: the grading part -/

section StageGraded

variable {s : Shape} {g : GPart}

/-- A sum of values, each at most `b`, over at most `k` members. -/
theorem wb_sum_map_le {α : Type} {l : List α} (f : α → ℕ) {k b : ℕ} (hl : l.length ≤ k) (h : ∀ x ∈ l, f x ≤ b) :
    (l.map f).sum ≤ k * b := by
  have h1 : (l.map f).sum ≤ (l.map fun _ => b).sum := List.sum_le_sum fun x hx => h x hx
  have h2 : (l.map fun _ => b).sum = l.length * b := by simp [List.map_const', List.sum_replicate]
  rw [h2] at h1
  exact h1.trans (Nat.mul_le_mul_right _ hl)

/-- **The dimensions of the outer letters** (rows 18, 21, 24, (PC2) and the carried objects). -/
theorem outer_size_le {n ℓ dZ : ℕ} (hO : OuterRows n ℓ g) (hP : ProofBounds dZ g) :
    ∀ o ∈ g.outer, o.1 ≤ dLeg n + dGrade n ℓ + dRel n ℓ + dZ + dConn n := by
  intro o ho
  obtain ⟨i, hi, rfl⟩ := exists_getD_of_mem (0, [], []) ho
  by_cases h1 : i < 2
  · have := hO.leg_le i hi h1; omega
  by_cases h2 : i < 2 + 4 * g.fac.length
  · have := hO.grade_le i hi (by omega) h2; omega
  by_cases h3 : i < 2 + 4 * g.fac.length + (allRules g.fac).length
  · have := hO.rel_le i hi (by omega) h3; omega
  by_cases h4 : i < 2 + 4 * g.fac.length + (allRules g.fac).length + outerN g
  · have := hP.carriedDim_le i hi (by omega) h4; omega
  by_cases h5 : i < 2 + (4 * g.fac.length + (allRules g.fac).length + 2 * outerN g)
  · have := hO.carried_le i hi (by omega) h5; omega
  · have := hO.conn_le i hi (by omega); omega

/-- **The size of a letter code.** -/
theorem letterSize_le_printed {K D OD : ℕ} (hk : s.kdim ≤ K) (hd : ∀ i, s.dim i ≤ D) (ho : ∀ o ∈ g.outer, o.1 ≤ OD)
    (c : ℕ) : letterSize s g c ≤ K + D + OD := by
  unfold letterSize
  split_ifs with h
  · unfold Shape.cdim
    split_ifs
    · omega
    · have := hd (c - 1); omega
  · by_cases hc : c - s.dims.length - 1 < g.outer.length
    · rw [List.getD_eq_getElem _ _ hc]
      have := ho _ (List.getElem_mem hc); omega
    · rw [List.getD_eq_default _ _ (by omega)]; omega

/-- The size of a conjugate presented by a wrap. -/
theorem wrapSize_le {LS : ℕ} (hl : ∀ c, letterSize s g c ≤ LS) (hc : ∀ c, s.cdim c ≤ LS) (wr : WrapC) :
    wrapSize s g wr ≤ LS ^ 3 := by
  unfold wrapSize
  have h1 := hl ((g.lets.getD wr.1 ((0, false), (0, 0), (0, 0, 0), 0)).2.1.1)
  have h2 := hl ((g.lets.getD wr.1 ((0, false), (0, 0), (0, 0, 0), 0)).2.1.2)
  have h3 := hc wr.2.1
  calc _ ≤ LS * LS * LS := Nat.mul_le_mul (Nat.mul_le_mul h1 h3) h2
    _ = LS ^ 3 := by ring

/-- The size of a presented object of at most one letter. -/
theorem presSize_le_of_single {LS : ℕ} (hl : ∀ c, letterSize s g c ≤ LS) {p : PresC} (hp : p.1.length ≤ 1) :
    presSize s g p ≤ LS + 1 := by
  unfold presSize
  rcases p with ⟨_ | ⟨c, _ | ⟨d, l⟩⟩, ss⟩
  · simp
  · have := hl c; simp; omega
  · simp at hp

/-- A summand of a presentation: a word of at most `L` letters of codes at most `D`, and a slot. -/
theorem tyNorm_sum_le {x : SumC} {L D M : ℕ} (hl : x.1.length ≤ L) (hc : ∀ c ∈ x.1, c ≤ D) (hs : x.2 < M) :
    tyNorm sumCT x ≤ L * (D + 1) + M := by
  have := tyNorm_list_le_mul (a := .nat) hl hc
  show tyNorm (.list .nat) x.1 + x.2 ≤ _
  omega

/-- The summands of a presentation. -/
theorem tyNorm_sums_le {l : List SumC} {k L D M : ℕ} (hk : l.length ≤ k) (hl : ∀ x ∈ l, x.1.length ≤ L)
    (hc : ∀ x ∈ l, ∀ c ∈ x.1, c ≤ D) (hs : ∀ x ∈ l, x.2 < M) :
    tyNorm (.list sumCT) l ≤ k * (L * (D + 1) + M + 1) :=
  tyNorm_list_le_mul hk fun x hx => tyNorm_sum_le (hl x hx) (hc x hx) (hs x hx)

/-- A presented object of at most one letter. -/
theorem tyNorm_pres_le {p : PresC} {k L D NO M : ℕ} (h1 : p.1.length ≤ 1) (hco : ∀ c ∈ p.1, c ≤ NO)
    (hk : p.2.length ≤ k) (hl : ∀ x ∈ p.2, x.1.length ≤ L) (hc : ∀ x ∈ p.2, ∀ c ∈ x.1, c ≤ D)
    (hs : ∀ x ∈ p.2, x.2 < M) : tyNorm presCT p ≤ (NO + 1) + k * (L * (D + 1) + M + 1) := by
  have e1 := tyNorm_list_le_mul (a := .nat) h1 hco
  have e2 := tyNorm_sums_le hk hl hc hs
  show tyNorm (.list .nat) p.1 + tyNorm (.list sumCT) p.2 ≤ _
  omega

/-- The label exponents of a carried wire. -/
theorem tyNorm_exps_le (a : AnsC) : tyNorm (.list .int) a.2.1 = gradeLen a + a.2.1.length := by
  unfold gradeLen
  rw [tyNorm_list]
  generalize a.2.1 = l
  induction l with
  | nil => rfl
  | cons z l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    show z.natAbs + 1 + _ = _
    omega

end StageGraded

/-! ### What validity gives -/

section Valid

variable {c : SheetCode} {w : PrimCert} {s : Shape} {g : GPart}

/-- **The checks of a valid certificate**: the checks of the branch and the test of the grading part, at the
completion. -/
theorem valid_parts (hv : oddSpecP.valid c (oddSpecP.fill (s, g, w)) = true) :
    oddRV oddMoreW c w s.fillUniv (fillReq s.fillUniv g) = true ∧ gpOK s.fillUniv (fillReq s.fillUniv g) = true := by
  simp only [oddSpecP, oddGSpec, gSpec, gValid, Bool.and_eq_true] at hv
  exact ⟨hv.1.1.2, hv.1.2⟩

theorem layout_fillUniv (t : Shape) : t.fillUniv.layout Cols.ColsLayout = t.layout Cols.ColsLayout := rfl

/-- **The checks of the layout**: the checks of the odd branch and the images of the cups, at the shape of the
column form. -/
theorem valid_lay (hv : oddSpecP.valid c (oddSpecP.fill (s, g, w)) = true) {lay : Cols.ColsLayout}
    (hl : s.layout Cols.ColsLayout = some lay) :
    ∃ S : Shape, OddPal.oddCheckW c w S lay = true ∧ Cols.gensOKC S lay = true := by
  have h := (valid_parts hv).1
  unfold oddRV at h
  rw [layout_fillUniv, hl] at h
  simp only [Option.elim] at h
  split_ifs at h
  · simp only [oddRVplain, Cols.colsCore, Bool.and_eq_true] at h
    exact ⟨_, h.1.1.2, h.1.1.1.1.1.2⟩
  · simp only [oddRVbrg, Cols.colsCore, Bool.and_eq_true] at h
    exact ⟨_, h.1.1.1.1.2, h.1.1.1.1.1.1.1.2⟩

/-- The cyclic datum of a certificate. -/
def ccOf (c : SheetCode) (w : PrimCert) : CycCode := (cycOf c w).getD default

theorem cycOf_eq_ccOf (c : SheetCode) (w : PrimCert) : cycOf c w = some (ccOf c w) := rfl

/-- **The cups, the tested word and the images of a valid layout.** -/
theorem lay_cups_printed (hv : oddSpecP.valid c (oddSpecP.fill (s, g, w)) = true) {lay : Cols.ColsLayout}
    (hl : s.layout Cols.ColsLayout = some lay) (hcups : lay.1.2.2.1.length = 2) (himg : lay.2.2.2.1.length = 2) :
    (∀ cu ∈ lay.1.2.2.1, cu.2.1 ≤ 1 ∧ cu.2.2 ≤ 1) ∧
    (lay.2.2.1.length = 2 * 2 ^ ((ccOf c w).1 + 1) ∧ ∀ i ∈ lay.2.2.1, i = 0) ∧
    ∀ im ∈ lay.2.2.2.1, im.2.2.1 = [] ∧ (im.2.2.2 = [0, 1] ∨ im.2.2.2 = [1, 0]) := by
  obtain ⟨S, h1, h2⟩ := valid_lay hv hl
  rw [OddPal.oddCheckW_eq, cycOf_eq_ccOf] at h1
  simp only [Option.map_some, Option.getD_some, OddPal.oddColsCheck, Bool.and_eq_true] at h1
  obtain ⟨⟨⟨_, hc⟩, _⟩, ht⟩ := h1
  simp only [OddPal.oddCupsOK, OddPal.cupListed, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨a, ha, ⟨ha1, ha2⟩, ha3⟩, ⟨b, hb, ⟨hb1, hb2⟩, hb3⟩⟩ := hc
  have hab : a ≠ b := by intro h; subst h; omega
  have hcu : ∀ cu ∈ lay.1.2.2.1, cu = a ∨ cu = b := fun cu hcu => mem_two_of_ne hcups ha hb hab hcu
  refine ⟨fun cu h => ?_, ?_, ?_⟩
  · rcases hcu cu h with rfl | rfl <;> omega
  · simp only [OddPal.oddTestedOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
    exact ht
  · obtain ⟨ga, hga, -, hga2, hga3⟩ := OddPal.cupImg_of_gens h2 a ha
    obtain ⟨gb, hgb, -, hgb2, hgb3⟩ := OddPal.cupImg_of_gens h2 b hb
    have hne : ga ≠ gb := by
      intro h; rw [h, hgb3] at hga3
      simp only [List.cons.injEq] at hga3
      omega
    intro im him
    rcases mem_two_of_ne himg hga hgb hne him with rfl | rfl
    · refine ⟨hga2, Or.inl ?_⟩; rw [hga3, ha2, ha3]
    · refine ⟨hgb2, Or.inr ?_⟩; rw [hgb3, hb2, hb3]

end Valid

/-! ### The base facts of a certificate within the bounds -/

/-- The numbers of a certificate within the bounds that the later stages read. -/
structure WBBaseFacts (c : SheetCode) (w : PrimCert) (s : Shape) (g : GPart) : Prop where
  kdim : s.kdim ≤ bNu w
  dimsLen : s.dims.length ≤ bDl w
  dim : ∀ i, s.dim i ≤ bDm w
  facLen : g.fac.length ≤ bF w
  facLe : ∀ o ∈ g.fac, o ≤ bFo w
  rulesLen : (allRules g.fac).length ≤ bRA w
  rulesLe : ∀ r ∈ allRules g.fac, tyNorm ruleCT r ≤ bRA w
  brg : g.brg.length ≤ bNu w
  ans : g.ans.length ≤ bAns w
  outerLen : g.outer.length ≤ bO w
  outerLe : ∀ o ∈ g.outer, o.1 ≤ bOD w
  letter : ∀ x, letterSize s g x ≤ bLS w
  cdim : ∀ x, s.cdim x ≤ bLS w
  nO : s.dims.length + g.outer.length ≤ bNO w
  lets : g.lets.length ≤ 2 * bF w
  wraps : g.wraps.length ≤ bWn w
  wrapTerms : ∀ wr ∈ g.wraps, wr.2.2.length ≤ bWS w
  ruleTerms : ∀ r ∈ g.rules, r.2.1.2.length ≤ bPS w
  ansTerms : ∀ a ∈ g.ans, a.2.2.1.2.length ≤ bPS w
  rules : g.rules.length ≤ bRA w
  slots : gSlotCount g ≤ bGS w
  mats : s.mats.length ≤ bM c w

theorem wbBaseFacts_of {c : SheetCode} {w : PrimCert} {s : Shape} {g : GPart} {lay lay' : Cols.ColsLayout}
    (hV : VB1At c w s g lay (dCarried w.n)) (hR : PrintedRows13to26 w.n (printedPeriod w) s lay' g) :
    WBBaseFacts c w s g := by
  have hK : s.kdim ≤ bNu w := hR.kdim_le
  have hDl : s.dims.length ≤ bDl w := dims_length_le hR.nrem_le hR.nsym_le
  have hDm : ∀ i, s.dim i ≤ bDm w := shape_dim_le_printed hR.exDim_le hR.remDim_le
  have hfl : g.fac.length ≤ bF w := hR.factors_le
  have hfn : tyNorm (.list .nat) g.fac ≤ bF w * (bFo w + 1) := tyNorm_list_le_mul hfl hR.order_le
  have hra := le_maxEnum (.list .nat) (fun fac => tyNorm (.list ruleCT) (allRules fac)) hfn
  have hRA : (allRules g.fac).length ≤ bRA w := (length_le_tyNorm (a := ruleCT) _).trans hra
  have hRA' : ∀ r ∈ allRules g.fac, tyNorm ruleCT r ≤ bRA w := fun r hr => (tyNorm_le_of_mem hr).trans hra
  have hbrg : g.brg.length ≤ bNu w := hR.components_le
  have hans : g.ans.length ≤ bAns w := by
    have := hV.ans.1
    have h2 : g.brg.length ^ 2 ≤ bNu w ^ 2 := Nat.pow_le_pow_left hbrg 2
    unfold bAns; omega
  have hO : g.outer.length ≤ bO w := by
    have h1 := hV.outer.1.length_eq
    have h2 := hV.outer.1.outerN_le
    unfold bO
    omega
  have hOD : ∀ o ∈ g.outer, o.1 ≤ bOD w := outer_size_le hV.outer.1 hV.proof
  have hcd : ∀ x, s.cdim x ≤ bLS w := by
    intro x
    unfold Shape.cdim bLS
    split_ifs
    · omega
    · have := hDm (x - 1); omega
  have hLS : ∀ x, letterSize s g x ≤ bLS w := letterSize_le_printed hK hDm hOD
  have hlets : g.lets.length ≤ 2 * bF w := hV.lets.trans (by omega)
  have hwr : g.wraps.length ≤ bWn w := by
    have := hV.wraps
    have h2 : g.lets.length * (s.dims.length + 1) ≤ 2 * bF w * (bDl w + 1) := Nat.mul_le_mul hlets (by omega)
    unfold bWn; omega
  have hws : ∀ wr ∈ g.wraps, wr.2.2.length ≤ bWS w := by
    intro wr hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
    have hd := hR.wrapDims.2 i hi
    rw [List.getD_eq_getElem _ _ hi] at hd
    have h1 := le_of_vb2Slots hd.2.1
    have h2 := hd.2.2.trans (wrapSize_le hLS hcd _)
    have h3 : wrapDim s g i ^ 2 ≤ bLS w ^ 6 :=
      calc _ ≤ (bLS w ^ 3) ^ 2 := Nat.pow_le_pow_left h2 2
        _ = bLS w ^ 6 := by ring
    unfold bWS; omega
  have hps : ∀ r ∈ g.rules, r.2.1.2.length ≤ bPS w := by
    intro r hr
    have h1 := le_of_vb2Slots (hR.ruleTerms_le r hr)
    have h2 := presSize_le_of_single hLS (hV.presLen.1 r hr).le
    have h3 := Nat.pow_le_pow_left h2 2
    unfold bPS; omega
  have hpa : ∀ a ∈ g.ans, a.2.2.1.2.length ≤ bPS w := by
    intro a ha
    have h1 := le_of_vb2Slots (hR.ansTerms_le a ha)
    have h2 := presSize_le_of_single hLS (hV.presLen.2 a ha)
    have h3 := Nat.pow_le_pow_left h2 2
    unfold bPS; omega
  have hrl : g.rules.length ≤ bRA w := hV.rules.trans hRA
  have hgs : gSlotCount g ≤ bGS w := by
    unfold gSlotCount bGS
    have e1 := wb_sum_map_le (fun wr : WrapC => wr.2.2.length) hwr hws
    have e2 := wb_sum_map_le (fun r : RulC => r.2.1.2.length + 3) hrl fun r hr => Nat.add_le_add_right (hps r hr) 3
    have e3 := wb_sum_map_le (fun a : AnsC => a.2.2.1.2.length + 3) hans fun a ha => Nat.add_le_add_right (hpa a ha) 3
    omega
  have hM : s.mats.length ≤ bM c w := by
    have h1 := hV.mats_len
    have h2 : 2 * s.kdim * g.outer.length ≤ 2 * bNu w * bO w := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hK) hO
    unfold bM; omega
  exact ⟨hK, hDl, hDm, hfl, hR.order_le, hRA, hRA', hbrg, hans, hO, hOD, hLS, hcd, by unfold bNO; omega, hlets,
    hwr, hws, hps, hpa, hrl, hgs, hM⟩

/-! ### Stage one: the bound -/

/-- **The shape without its generators of the whole category, queries and further identities.** -/
def coreA (s : Shape) : Shape := (s.withMEQ s.mats [] []).withCats []

theorem tyNorm_coreA (s : Shape) : tyNorm Prog.shapeT (coreA s) =
    tyNorm (.list .nat) s.dims + (s.nsym + (tyNorm (.list Prog.slotT) s.mats + (tyNorm (.list (.list .nat)) s.swaps +
      (tyNorm (.list (.list .nat)) s.remPass + (tyNorm (.list Prog.bmT) s.bmaps +
      (tyNorm (.list (.list (.list Prog.eblT))) s.eblocks + (tyNorm (.list Prog.genT) s.symGens +
      (0 + (0 + (0 + (s.kdim + (tyNorm (.list (.list .nat)) s.actL + tyNorm (.list (.list .nat)) s.actR)))))))))))) :=
  rfl

/-- A table of slots below a number of matrices. -/
theorem tyNorm_table_le' {t : List (List ℕ)} {L M r cl r' cl' : ℕ} (hLM : L ≤ M) (hr : r ≤ r') (hc : cl ≤ cl')
    (h : TableIn (List.range L) r cl t) : tyNorm (.list (.list .nat)) t ≤ r' * (cl' * (M + 1) + 1) := by
  refine tyNorm_list_le_mul (h.1.le.trans hr) fun row hrow => ?_
  obtain ⟨hl, hx⟩ := h.2 row hrow
  exact tyNorm_list_le_mul (hl.le.trans hc) fun x hx' => (List.mem_range.1 (hx x hx')).le.trans hLM

/-- The bound of stage one on the shape. -/
def bShape1 (c : SheetCode) (w : PrimCert) : ℕ :=
  bDl w * (bDm w + 1) + 2 + bM c w * (2 * slotSizeB c w + bUC w + bLit c w + 1 + 1) +
    2 * (2 * (bM c w + 1) + 1) + 2 * (nRem w.n * (bM c w + 1) + 1) +
    nRk w.n * (2 * nRem w.n + (6 * bLL w + 1) + bM c w + 1) +
    (nRem w.n + 1) * (nRem w.n * (2 ^ (2 * nPrime w.n) * (nRem w.n + (6 * nCmp w.n + 1) + bM c w + 1) + 1) + 1) +
    (2 + bNu w * vb4Sum (dEx w.n) (bLL w)) * (6 * bLL w + 2 + bM c w + 1) + bNu w +
    2 * ((bDl w + 1) * (bNu w * (bM c w + 1) + 1))

theorem shapeOne_le {c : SheetCode} {w : PrimCert} {s : Shape} {g : GPart} {lay lay' : Cols.ColsLayout}
    (hV : VB1At c w s g lay (dCarried w.n)) (hR : PrintedRows13to26 w.n (printedPeriod w) s lay' g)
    (hB : WBBaseFacts c w s g) : tyNorm Prog.shapeT (coreA s) ≤ bShape1 c w := by
  rw [tyNorm_coreA]
  have hM := hB.mats
  have e1 : tyNorm (.list .nat) s.dims ≤ bDl w * (bDm w + 1) :=
    tyNorm_dims_le hR.nrem_le hR.nsym_le hR.exDim_le hR.remDim_le
  have e2 : tyNorm (.list Prog.slotT) s.mats ≤ bM c w * (2 * slotSizeB c w + bUC w + bLit c w + 1 + 1) := by
    refine tyNorm_mats_le hM (fun m hm => ?_) (fun i hi => ?_)
    · obtain ⟨h1, h2, h3⟩ := hV.mats_entries m hm
      refine ⟨h1, h2, ?_⟩
      rcases h3 with h | h | ⟨lit, h, hl⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨lit, hl, tyNorm_le_of_mem h⟩)
    · have hp : tyNorm (.prod .nat .nat) ((s.kdim, i) : ℕ × ℕ) ≤ 2 * bNu w := by
        show s.kdim + i ≤ _
        have := hB.kdim; omega
      exact le_maxEnum (.prod .nat .nat) (fun p => tyNorm (.list (.list Prog.numT)) (unitCol p.1 p.2)) hp
  have e3 : tyNorm (.list (.list .nat)) s.swaps ≤ 2 * (2 * (bM c w + 1) + 1) :=
    tyNorm_table_le' hM hR.nsym_le hR.nsym_le hV.swaps
  have e4 : tyNorm (.list (.list .nat)) s.remPass ≤ 2 * (nRem w.n * (bM c w + 1) + 1) :=
    tyNorm_table_le' hM hR.nsym_le hR.nrem_le hV.remPass
  have e5 : tyNorm (.list Prog.bmT) s.bmaps ≤ nRk w.n * (2 * nRem w.n + (6 * bLL w + 1) + bM c w + 1) :=
    tyNorm_bmaps_le hR.listed_le hM hR.nrem_le hV.bmaps fun b hb => ⟨hV.symToks.1 b hb, hR.listedLen_le b hb⟩
  have e6 : tyNorm (.list (.list (.list Prog.eblT))) s.eblocks ≤
      (nRem w.n + 1) * (nRem w.n * (2 ^ (2 * nPrime w.n) * (nRem w.n + (6 * nCmp w.n + 1) + bM c w + 1) + 1) + 1) :=
    tyNorm_eblocks_le hM hR.nrem_le hV.eblocks hR.cmpTerms_le
      fun row hr blk hb x hx => ⟨hV.symToks.2 row hr blk hb x hx, hR.cmp_le row hr blk hb x hx⟩
  have hsg : s.symGens.length ≤ 2 + bNu w * vb4Sum (dEx w.n) (bLL w) := by
    have h1 := hR.further_le
    rw [← vb4Sum_eq] at h1
    have h2 : s.kdim * vb4Sum (exDimOf s) (lenListed w.n (printedPeriod w)) ≤ bNu w * vb4Sum (dEx w.n) (bLL w) :=
      Nat.mul_le_mul hB.kdim (vb4Sum_mono (exDimOf_le hR.exDim_le) _)
    have h3 : s.symGens.length ≤ (s.symGens.drop 2).length + 2 := by rw [List.length_drop]; omega
    omega
  have e7 : tyNorm (.list Prog.genT) s.symGens ≤ (2 + bNu w * vb4Sum (dEx w.n) (bLL w)) * (6 * bLL w + 2 + bM c w + 1) :=
    tyNorm_symGens_le hsg hM hV.symGens hR.furtherLen_le
  have e8 : tyNorm (.list (.list .nat)) s.actL ≤ (bDl w + 1) * (bNu w * (bM c w + 1) + 1) :=
    tyNorm_table_le' hM (by have := hB.dimsLen; omega) hB.kdim hV.actL
  have e9 : tyNorm (.list (.list .nat)) s.actR ≤ (bDl w + 1) * (bNu w * (bM c w + 1) + 1) :=
    tyNorm_table_le' hM (by have := hB.dimsLen; omega) hB.kdim hV.actR
  have hk := hB.kdim
  have hn := hR.nsym_le
  unfold bShape1
  omega

/-! ### Stage one: the grading part -/

section GSlots

variable {g : GPart} {k : ℕ}

theorem mem_gSlots_let {ℓ : GLetC} (h : ℓ ∈ g.lets) (hk : k ∈ [ℓ.2.2.1.1, ℓ.2.2.1.2.1, ℓ.2.2.1.2.2, ℓ.2.2.2]) :
    k ∈ gSlots g := by
  simp only [gSlots, List.mem_append, List.mem_flatMap]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨ℓ, h, hk⟩)))))

theorem mem_gSlots_wrap {wr : WrapC} (h : wr ∈ g.wraps) {x : SumC} (hx : x ∈ wr.2.2) : x.2 ∈ gSlots g := by
  simp only [gSlots, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨wr, h, x, hx, rfl⟩)))))

theorem mem_gSlots_rule {r : RulC} (h : r ∈ g.rules) (hk : k ∈ r.2.1.2.map Prod.snd ++ [r.2.2.1, r.2.2.2.1, r.2.2.2.2]) :
    k ∈ gSlots g := by
  simp only [gSlots, List.mem_append, List.mem_flatMap]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨r, h, by simpa only [List.mem_append] using hk⟩))))

theorem mem_gSlots_ans {a : AnsC} (h : a ∈ g.ans)
    (hk : k ∈ a.2.2.1.2.map Prod.snd ++ [a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2]) : k ∈ gSlots g := by
  simp only [gSlots, List.mem_append, List.mem_flatMap]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a, h, by simpa only [List.mem_append] using hk⟩)))

theorem mem_gSlots_brg {b : BrgC} (h : b ∈ g.brg) (hk : k ∈ [b.1, b.2.2.2]) : k ∈ gSlots g := by
  simp only [gSlots, List.mem_append, List.mem_flatMap]
  exact Or.inl (Or.inl (Or.inr ⟨b, h, hk⟩))

theorem mem_gSlots_basis (h : k ∈ g.basis) : k ∈ gSlots g := by
  simp only [gSlots, List.mem_append]
  exact Or.inl (Or.inr h)

theorem mem_gSlots_outer {o : OuterC} (h : o ∈ g.outer) (hk : k ∈ o.2.1 ++ o.2.2) : k ∈ gSlots g := by
  simp only [gSlots, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨o, h, by simpa only [List.mem_append] using hk⟩

end GSlots

theorem tyNorm_gPart (g : GPart) : tyNorm gPartT g =
    tyNorm (.list .nat) g.fac + (tyNorm (.list (.prod .nat (.prod (.list .nat) (.list .nat)))) g.outer +
      (tyNorm (.list .nat) g.basis +
      (tyNorm (.list (.prod letCT (.prod (.prod .nat .nat) (.prod (.prod .nat (.prod .nat .nat)) .nat)))) g.lets +
      (tyNorm (.list (.prod .nat (.prod .nat (.list sumCT)))) g.wraps +
      (tyNorm (.list (.prod ruleCT (.prod presCT (.prod .nat (.prod .nat .nat))))) g.rules +
      (tyNorm (.list (.prod (.list .nat) (.prod (.list .int) (.prod presCT (.prod .nat (.prod .nat .nat)))))) g.ans +
      (tyNorm (.list (.prod .nat (.prod .nat (.prod (.prod .nat .nat) .nat)))) g.brg +
      tyNorm (.list (.list (.prod .nat (.prod .nat (.list .nat))))) g.mems))))))) := rfl

/-- The facts of the grading part that validity gives. -/
structure GValid (s : Shape) (g : GPart) : Prop where
  letc : ∀ ℓ ∈ g.lets, Graded.lS ℓ ≤ s.dims.length + g.outer.length ∧ Graded.lSb ℓ ≤ s.dims.length + g.outer.length
  wle : ∀ w ∈ g.wraps, ∀ x ∈ w.2.2, ∀ c ∈ x.1, c ≤ s.dims.length
  rle : ∀ x ∈ g.rules, ∀ y ∈ x.2.1.2, ∀ c ∈ y.1, c ≤ s.dims.length
  robj : ∀ x ∈ g.rules, ∀ c ∈ x.2.1.1, c ≤ s.dims.length + g.outer.length
  ans : ∀ a ∈ g.ans, (∀ c ∈ a.1, c ≤ s.dims.length + g.outer.length) ∧
    (∀ c ∈ a.2.2.1.1, c ≤ s.dims.length + g.outer.length) ∧ ∀ x ∈ a.2.2.1.2, ∀ c ∈ x.1, c ≤ s.dims.length
  brg : ∀ b ∈ g.brg, b.2.1 < g.brg.length ∧ b.2.2.1.1 ≤ s.dims.length + g.outer.length ∧
    b.2.2.1.2 ≤ s.dims.length + g.outer.length

theorem allRules_nil : allRules [] = [] := rfl

theorem gValid_of {s : Shape} {g : GPart} (h : gpOK s.fillUniv (fillReq s.fillUniv g) = true)
    (hr : g.rules.length ≤ (allRules g.fac).length) : GValid s g := by
  obtain ⟨hc, -, -, he, hi⟩ := gp_parts h
  have C := comb_facts hc
  have hro : ∀ x ∈ g.rules, ∀ c ∈ x.2.1.1, c ≤ s.dims.length + g.outer.length := by
    by_cases hl : g.lets.length = 0
    · have hf : g.fac = [] := by
        rcases hfac : g.fac with _ | ⟨o, fac⟩
        · rfl
        · exfalso
          have hmem : ((0 : ℕ), true) ∈ validLets g.fac := by
            rw [hfac]
            simp only [validLets, List.mem_flatMap, List.mem_range, List.length_cons]
            refine ⟨0, by omega, ?_⟩
            split_ifs <;> simp
          obtain ⟨ℓ, hℓ, -⟩ := C.vlets _ hmem
          have hl' : (fillReq s.fillUniv g).lets = [] := List.length_eq_zero_iff.1 hl
          rw [hl'] at hℓ
          exact absurd hℓ List.not_mem_nil
      rw [hf, allRules_nil] at hr
      intro x hx
      rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hr)] at hx
      exact absurd hx List.not_mem_nil
    · exact (extraFacts he hl).rle
  unfold gpIn at hi
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at hi
  obtain ⟨⟨-, hans⟩, hbrg⟩ := hi
  refine ⟨fun ℓ hℓ => ⟨(C.letc ℓ hℓ).1.2, (C.letc ℓ hℓ).2.2⟩, C.wle, C.rle, hro, fun a ha => ?_, fun b hb => ?_⟩
  · have h1 := (hans a ha).1.1
    simp only [ansComb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
    exact ⟨h1.1.1.1.2, h1.1.1.2, fun x hx => (h1.1.2 x hx).2⟩
  · rcases hbrg with h0 | ⟨h1, -⟩
    · change b ∈ (fillReq s.fillUniv g).brg at hb
      rw [h0] at hb; exact absurd hb List.not_mem_nil
    · simp only [brgComb, List.all_eq_true, decide_eq_true_eq] at h1
      exact ⟨(h1 b hb).1, (h1 b hb).2.2.1, (h1 b hb).2.2.2⟩

/-- The bound of stage one on the grading part. -/
def bG (c : SheetCode) (w : PrimCert) : ℕ :=
  bF w * (bFo w + 1) + bO w * (bOD w + 2 * (bNu w * (bM c w + 1)) + 1) + bNu w * (bM c w + 1) +
    2 * bF w * (bF w + 2 * bNO w + 4 * bM c w + 1) +
    bWn w * (2 * bF w + bDl w + bWS w * (lCj w.n (printedPeriod w) * (bDl w + 1) + bM c w + 1) + 1) +
    bRA w * (bRA w + ((bNO w + 1) + bPS w * (lRel w.n (printedPeriod w) * (bDl w + 1) + bM c w + 1)) +
      3 * bM c w + 1) +
    bAns w * (4 * (bNO w + 1) + (lGw w.n (printedPeriod w) + bF w) +
      ((bNO w + 1) + bPS w * (lRel w.n (printedPeriod w) * (bDl w + 1) + bM c w + 1)) + 3 * bM c w + 1) +
    bNu w * (2 * bM c w + bNu w + 2 * bNO w + 1)

theorem gOne_le {c : SheetCode} {w : PrimCert} {s : Shape} {g : GPart} {lay lay' : Cols.ColsLayout}
    (hV : VB1At c w s g lay (dCarried w.n)) (hR : PrintedRows13to26 w.n (printedPeriod w) s lay' g)
    (hB : WBBaseFacts c w s g) (hG : GValid s g) : tyNorm gPartT g ≤ bG c w := by
  rw [tyNorm_gPart]
  have hM := hB.mats
  have hsl : ∀ k ∈ gSlots g, k < bM c w := fun k hk => (hV.slots_lt.2 k hk).trans_le hM
  have hNO := hB.nO
  have e1 : tyNorm (.list .nat) g.fac ≤ bF w * (bFo w + 1) := tyNorm_list_le_mul hB.facLen hB.facLe
  have e2 : tyNorm (.list (.prod .nat (.prod (.list .nat) (.list .nat)))) g.outer ≤
      bO w * (bOD w + 2 * (bNu w * (bM c w + 1)) + 1) := by
    refine tyNorm_list_le_mul (m := bOD w + 2 * (bNu w * (bM c w + 1))) hB.outerLen
      fun (o : ℕ × List ℕ × List ℕ) ho => ?_
    have h1 := hB.outerLe o ho
    obtain ⟨hl1, hl2⟩ := hV.outer.2 o ho
    have h2 : tyNorm (.list .nat) o.2.1 ≤ bNu w * (bM c w + 1) :=
      tyNorm_list_le_mul (hl1.le.trans hB.kdim) fun x hx => (hsl x (mem_gSlots_outer ho (List.mem_append_left _ hx))).le
    have h3 : tyNorm (.list .nat) o.2.2 ≤ bNu w * (bM c w + 1) :=
      tyNorm_list_le_mul (hl2.le.trans hB.kdim) fun x hx => (hsl x (mem_gSlots_outer ho (List.mem_append_right _ hx))).le
    show o.1 + (tyNorm (.list .nat) o.2.1 + tyNorm (.list .nat) o.2.2) ≤ _
    omega
  have e3 : tyNorm (.list .nat) g.basis ≤ bNu w * (bM c w + 1) :=
    tyNorm_list_le_mul (hV.basis.le.trans hB.kdim) fun x hx => (hsl x (mem_gSlots_basis hx)).le
  have e4 : tyNorm (.list (.prod letCT (.prod (.prod .nat .nat) (.prod (.prod .nat (.prod .nat .nat)) .nat)))) g.lets ≤
      2 * bF w * (bF w + 2 * bNO w + 4 * bM c w + 1) := by
    refine tyNorm_list_le_mul (m := bF w + 2 * bNO w + 4 * bM c w) hB.lets
      fun (ℓ : (ℕ × Bool) × (ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ) hℓ => ?_
    have h1 := mem_allLets (hV.gKeys.1 ℓ hℓ)
    have h2 := hG.letc ℓ hℓ
    have k1 := hsl _ (mem_gSlots_let (k := ℓ.2.2.1.1) hℓ (by simp))
    have k2 := hsl _ (mem_gSlots_let (k := ℓ.2.2.1.2.1) hℓ (by simp))
    have k3 := hsl _ (mem_gSlots_let (k := ℓ.2.2.1.2.2) hℓ (by simp))
    have k4 := hsl _ (mem_gSlots_let (k := ℓ.2.2.2) hℓ (by simp))
    have hf := hB.facLen
    show ℓ.1.1 + 0 + (ℓ.2.1.1 + ℓ.2.1.2 + (ℓ.2.2.1.1 + (ℓ.2.2.1.2.1 + ℓ.2.2.1.2.2) + ℓ.2.2.2)) ≤ _
    simp only [Graded.lS, Graded.lSb] at h2
    omega
  have e5 : tyNorm (.list (.prod .nat (.prod .nat (.list sumCT)))) g.wraps ≤
      bWn w * (2 * bF w + bDl w + bWS w * (lCj w.n (printedPeriod w) * (bDl w + 1) + bM c w + 1) + 1) := by
    refine tyNorm_list_le_mul (m := 2 * bF w + bDl w + bWS w * (lCj w.n (printedPeriod w) * (bDl w + 1) + bM c w + 1))
      hB.wraps fun (wr : ℕ × ℕ × List (List ℕ × ℕ)) hw => ?_
    obtain ⟨h1, h2⟩ := hV.gKeys.2.2 wr hw
    have h3 : tyNorm (.list sumCT) wr.2.2 ≤ bWS w * (lCj w.n (printedPeriod w) * (bDl w + 1) + bM c w + 1) :=
      tyNorm_sums_le (hB.wrapTerms wr hw) (fun x hx => hR.conj_le wr hw x hx)
        (fun x hx c hc => (hG.wle wr hw x hx c hc).trans hB.dimsLen) fun x hx => hsl _ (mem_gSlots_wrap hw hx)
    have hl := hB.lets
    have hd := hB.dimsLen
    show wr.1 + (wr.2.1 + tyNorm (.list sumCT) wr.2.2) ≤ _
    omega
  have hpres : ∀ (p : PresC), p.1.length ≤ 1 → (∀ c ∈ p.1, c ≤ s.dims.length + g.outer.length) →
      p.2.length ≤ bPS w → (∀ x ∈ p.2, x.1.length ≤ lRel w.n (printedPeriod w)) →
      (∀ x ∈ p.2, ∀ c ∈ x.1, c ≤ s.dims.length) → (∀ x ∈ p.2, x.2 < bM c w) →
      tyNorm presCT p ≤ (bNO w + 1) + bPS w * (lRel w.n (printedPeriod w) * (bDl w + 1) + bM c w + 1) :=
    fun p h1 h2 h3 h4 h5 h6 => tyNorm_pres_le h1 (fun c hc => (h2 c hc).trans hNO) h3 h4
      (fun x hx c hc => (h5 x hx c hc).trans hB.dimsLen) h6
  have e6 : tyNorm (.list (.prod ruleCT (.prod presCT (.prod .nat (.prod .nat .nat))))) g.rules ≤
      bRA w * (bRA w + ((bNO w + 1) + bPS w * (lRel w.n (printedPeriod w) * (bDl w + 1) + bM c w + 1)) +
        3 * bM c w + 1) := by
    refine tyNorm_list_le_mul (m := bRA w + ((bNO w + 1) + bPS w * (lRel w.n (printedPeriod w) * (bDl w + 1) +
      bM c w + 1)) + 3 * bM c w) hB.rules fun (r : RuleC × PresC × ℕ × ℕ × ℕ) hr => ?_
    have h1 := hB.rulesLe r.1 (hV.gKeys.2.1 r hr)
    have h2 := hpres r.2.1 (hV.presLen.1 r hr).le (hG.robj r hr) (hB.ruleTerms r hr) (fun x hx => hR.rel_le r hr x.1
      (List.mem_map_of_mem hx)) (hG.rle r hr) fun x hx => hsl _ (mem_gSlots_rule hr (List.mem_append_left _
        (List.mem_map_of_mem hx)))
    have k1 := hsl _ (mem_gSlots_rule (k := r.2.2.1) hr (by simp))
    have k2 := hsl _ (mem_gSlots_rule (k := r.2.2.2.1) hr (by simp))
    have k3 := hsl _ (mem_gSlots_rule (k := r.2.2.2.2) hr (by simp))
    show tyNorm ruleCT r.1 + (tyNorm presCT r.2.1 + (r.2.2.1 + (r.2.2.2.1 + r.2.2.2.2))) ≤ _
    omega
  have e7 : tyNorm (.list (.prod (.list .nat) (.prod (.list .int) (.prod presCT (.prod .nat (.prod .nat .nat))))))
      g.ans ≤ bAns w * (4 * (bNO w + 1) + (lGw w.n (printedPeriod w) + bF w) +
      ((bNO w + 1) + bPS w * (lRel w.n (printedPeriod w) * (bDl w + 1) + bM c w + 1)) + 3 * bM c w + 1) := by
    refine tyNorm_list_le_mul (m := 4 * (bNO w + 1) + (lGw w.n (printedPeriod w) + bF w) +
      ((bNO w + 1) + bPS w * (lRel w.n (printedPeriod w) * (bDl w + 1) + bM c w + 1)) + 3 * bM c w) hB.ans
      fun (a : List ℕ × List ℤ × PresC × ℕ × ℕ × ℕ) ha => ?_
    obtain ⟨ha1, ha2, ha3⟩ := hG.ans a ha
    have h1 : tyNorm (.list .nat) a.1 ≤ 4 * (bNO w + 1) :=
      tyNorm_list_le_mul (hV.ans.2 a ha).1 fun c hc => (ha1 c hc).trans hNO
    have h2 : tyNorm (.list .int) a.2.1 ≤ lGw w.n (printedPeriod w) + bF w := by
      rw [tyNorm_exps_le]
      have := hR.gradeWord_le a ha
      have := (hV.ans.2 a ha).2
      have := hB.facLen
      omega
    have h3 := hpres a.2.2.1 (hV.presLen.2 a ha) ha2 (hB.ansTerms a ha) (fun x hx => hR.carried_le a ha x.1
      (List.mem_map_of_mem hx)) ha3 fun x hx => hsl _ (mem_gSlots_ans ha (List.mem_append_left _
        (List.mem_map_of_mem hx)))
    have k1 := hsl _ (mem_gSlots_ans (k := a.2.2.2.1) ha (by simp))
    have k2 := hsl _ (mem_gSlots_ans (k := a.2.2.2.2.1) ha (by simp))
    have k3 := hsl _ (mem_gSlots_ans (k := a.2.2.2.2.2) ha (by simp))
    show tyNorm (.list .nat) a.1 + (tyNorm (.list .int) a.2.1 + (tyNorm presCT a.2.2.1 +
      (a.2.2.2.1 + (a.2.2.2.2.1 + a.2.2.2.2.2)))) ≤ _
    omega
  have e8 : tyNorm (.list (.prod .nat (.prod .nat (.prod (.prod .nat .nat) .nat)))) g.brg ≤
      bNu w * (2 * bM c w + bNu w + 2 * bNO w + 1) := by
    refine tyNorm_list_le_mul (m := 2 * bM c w + bNu w + 2 * bNO w) hB.brg fun (b : ℕ × ℕ × (ℕ × ℕ) × ℕ) hb => ?_
    obtain ⟨h1, h2, h3⟩ := hG.brg b hb
    have k1 := hsl _ (mem_gSlots_brg (k := b.1) hb (by simp))
    have k2 := hsl _ (mem_gSlots_brg (k := b.2.2.2) hb (by simp))
    have := hB.brg
    show b.1 + (b.2.1 + (b.2.2.1.1 + b.2.2.1.2 + b.2.2.2)) ≤ _
    omega
  have e9 : tyNorm (.list (.list (.prod .nat (.prod .nat (.list .nat))))) g.mems = 0 := by
    rw [hV.mems_nil]; rfl
  unfold bG
  omega

/-! ### Stage one: the layout without its rows -/

theorem tyNorm_lay (lay : Cols.ColsLayout) : tyNorm OddPal.Prog.colsLayT lay =
    lay.1.1 + (lay.1.2.1 + (tyNorm (.list (.prod .nat (.prod .nat .nat))) lay.1.2.2.1 +
      (tyNorm (.list .nat) lay.1.2.2.2.1 + tyNorm (.list (.prod (.list .nat) .nat)) lay.1.2.2.2.2))) +
    (tyNorm (.list (.prod .nat (.list .nat))) lay.2.1 + (tyNorm (.list .nat) lay.2.2.1 +
      (tyNorm (.list OddPal.Prog.imageT) lay.2.2.2.1 + tyNorm (.list OddPal.Prog.colRowT) lay.2.2.2.2))) := rfl

theorem layShape_dims_le (s : Shape) (g : GPart) :
    (layShape s g).dims.length ≤ s.dims.length + g.outer.length := by
  unfold layShape
  split_ifs
  · exact Nat.le_add_right _ _
  · rw [Shape.withOuter_dims, List.length_append, List.length_map]; rfl

theorem mem_laySlots_cup {lay : Cols.ColsLayout} {cu : ℕ × ℕ × ℕ} (h : cu ∈ lay.1.2.2.1) : cu.1 ∈ laySlots lay := by
  simp only [laySlots, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap]
  exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨cu, h, rfl⟩))))))

theorem mem_laySlots_basis {lay : Cols.ColsLayout} {k : ℕ} (h : k ∈ lay.1.2.2.2.1) : k ∈ laySlots lay := by
  simp only [laySlots, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap]
  exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))

theorem mem_laySlots_lit {lay : Cols.ColsLayout} {x : List ℕ × ℕ} (h : x ∈ lay.1.2.2.2.2) : x.2 ∈ laySlots lay := by
  simp only [laySlots, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap]
  exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, h, rfl⟩)))))

theorem mem_laySlots_col {lay : Cols.ColsLayout} {a : ℕ × List ℕ} (h : a ∈ lay.2.1) : a.1 ∈ laySlots lay := by
  simp only [laySlots, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap]
  exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr ⟨a, h, rfl⟩))))

theorem mem_laySlots_img {lay : Cols.ColsLayout} {im : Image} (h : im ∈ lay.2.2.2.1) {k : ℕ}
    (hk : k ∈ [im.1, im.2.1]) : k ∈ laySlots lay := by
  simp only [laySlots, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap]
  exact Or.inr (Or.inr (Or.inl (Or.inr ⟨im, h, by simpa using hk⟩)))

/-- The bound of stage one on the layout without its rows. -/
def bLay (c : SheetCode) (w : PrimCert) : ℕ :=
  2 * bM c w + 2 * (bM c w + 3) + bNu w * (bM c w + 1) + 2 * (bNO w + 1 + bM c w + 1) +
    (nRep w.n (printedPeriod w) + 1) * (bM c w + lRep w.n (printedPeriod w) * (bNO w + 1) + 1) +
    2 * 2 ^ ((ccOf c w).1 + 1) + 2 * (2 * bM c w + 4 + 1)

theorem layOne_le {c : SheetCode} {w : PrimCert} {s : Shape} {g : GPart} {lay : Cols.ColsLayout}
    (hv : oddSpecP.valid c (oddSpecP.fill (s, g, w)) = true) (hl : s.layout Cols.ColsLayout = some lay)
    (hV : VB1At c w s g lay (dCarried w.n)) (hB : WBBaseFacts c w s g) :
    tyNorm OddPal.Prog.colsLayT (eraseRows lay) ≤ bLay c w := by
  obtain ⟨hcu, ⟨htl, ht0⟩, him⟩ := lay_cups_printed hv hl hV.layCups hV.layImages
  rw [tyNorm_lay]
  have hM := hB.mats
  have hsl : ∀ k ∈ laySlots lay, k < bM c w := fun k hk => (hV.slots_lt.1 k hk).trans_le hM
  have hNO : (layShape s g).dims.length ≤ bNO w := (layShape_dims_le s g).trans hB.nO
  have k1 := hsl lay.1.1 List.mem_cons_self
  have k2 := hsl lay.1.2.1 (List.mem_cons_of_mem _ List.mem_cons_self)
  have e1 : tyNorm (.list (.prod .nat (.prod .nat .nat))) lay.1.2.2.1 ≤ 2 * (bM c w + 3) := by
    refine tyNorm_list_le_mul (m := bM c w + 2) hV.layCups.le fun (cu : ℕ × ℕ × ℕ) h => ?_
    have := hsl _ (mem_laySlots_cup h)
    have := hcu cu h
    show cu.1 + (cu.2.1 + cu.2.2) ≤ _
    omega
  have e2 : tyNorm (.list .nat) lay.1.2.2.2.1 ≤ bNu w * (bM c w + 1) :=
    tyNorm_list_le_mul (hV.layBasis.1.le.trans hB.kdim) fun k hk => (hsl k (mem_laySlots_basis hk)).le
  have e3 : tyNorm (.list (.prod (.list .nat) .nat)) lay.1.2.2.2.2 ≤ 2 * (bNO w + 1 + bM c w + 1) := by
    refine tyNorm_list_le_mul (m := bNO w + 1 + bM c w) hV.layLits.le fun (x : List ℕ × ℕ) h => ?_
    obtain ⟨h1, h2⟩ := hV.layWords.1 x h
    have h3 : tyNorm (.list .nat) x.1 ≤ 1 * (bNO w + 1) := tyNorm_list_le_mul h1.le fun c hc => (h2 c hc).trans hNO
    have := hsl _ (mem_laySlots_lit h)
    show tyNorm (.list .nat) x.1 + x.2 ≤ _
    omega
  have e4 : tyNorm (.list (.prod .nat (.list .nat))) lay.2.1 ≤
      (nRep w.n (printedPeriod w) + 1) * (bM c w + lRep w.n (printedPeriod w) * (bNO w + 1) + 1) := by
    refine tyNorm_list_le_mul (m := bM c w + lRep w.n (printedPeriod w) * (bNO w + 1)) hV.layCols.1
      fun (a : ℕ × List ℕ) h => ?_
    have h1 : tyNorm (.list .nat) a.2 ≤ lRep w.n (printedPeriod w) * (bNO w + 1) :=
      tyNorm_list_le_mul (hV.rep_le a h) fun c hc => (hV.layWords.2 a h c hc).trans hNO
    have := hsl _ (mem_laySlots_col h)
    show a.1 + tyNorm (.list .nat) a.2 ≤ _
    omega
  have e5 : tyNorm (.list .nat) lay.2.2.1 ≤ 2 * 2 ^ ((ccOf c w).1 + 1) := by
    have := tyNorm_list_le_mul (a := .nat) (n := 2 * 2 ^ ((ccOf c w).1 + 1)) (m := 0) htl.le fun i hi => (ht0 i hi).le
    omega
  have e6 : tyNorm (.list OddPal.Prog.imageT) lay.2.2.2.1 ≤ 2 * (2 * bM c w + 4 + 1) := by
    refine tyNorm_list_le_mul (m := 2 * bM c w + 4) hV.layImages.le fun (im : ℕ × ℕ × List ℕ × List ℕ) h => ?_
    obtain ⟨h1, h2⟩ := him im h
    have k1 := hsl _ (mem_laySlots_img (k := im.1) h (by simp))
    have k2 := hsl _ (mem_laySlots_img (k := im.2.1) h (by simp))
    have h3 : tyNorm (.list .nat) im.2.2.2 ≤ 4 := by rcases h2 with h2 | h2 <;> rw [h2] <;> decide
    have h4 : tyNorm (.list .nat) im.2.2.1 = 0 := by rw [h1]; rfl
    show im.1 + (im.2.1 + (tyNorm (.list .nat) im.2.2.1 + tyNorm (.list .nat) im.2.2.2)) ≤ _
    omega
  have e7 : tyNorm (.list OddPal.Prog.colRowT) (eraseRows lay).2.2.2.2 = 0 := rfl
  show lay.1.1 + (lay.1.2.1 + (tyNorm (.list (.prod .nat (.prod .nat .nat))) lay.1.2.2.1 +
      (tyNorm (.list .nat) lay.1.2.2.2.1 + tyNorm (.list (.prod (.list .nat) .nat)) lay.1.2.2.2.2))) +
    (tyNorm (.list (.prod .nat (.list .nat))) lay.2.1 + (tyNorm (.list .nat) lay.2.2.1 +
      (tyNorm (.list OddPal.Prog.imageT) lay.2.2.2.1 + tyNorm (.list OddPal.Prog.colRowT) (eraseRows lay).2.2.2.2))) ≤ _
  unfold bLay
  omega

/-! ### The stages -/

/-- The code type of a shape with its grading part and its layout. -/
abbrev sglT : Ty := .prod Prog.shapeT (.prod gPartT OddPal.Prog.colsLayT)

/-- The code type of a row key: the left side and the word of a row. -/
abbrev rowKeyT : Ty := .prod (.list Prog.mtokT) (.list .nat)

/-- The code type of a query key. -/
abbrev qKeyT : Ty := .prod (.list .nat) (.list .nat)

section Stages

variable (c : SheetCode) (w : PrimCert)

/-- The leaf rows of the primitive states. -/
def wbLeaves : List (List MTok × List ℕ) := OddPal.oddLeafD (ccOf c w)

/-- **Stage one.** -/
def bStage1 : ℕ := bShape1 c w + bG c w + bLay c w

/-- The largest size of the rows asked for, over the first stage. -/
def bRK : ℕ :=
  maxEnum sglT (fun σ => tyNorm (.list rowKeyT) (reqRowKeys (layShape σ.1 σ.2.1) σ.2.2 (wbLeaves c w))) (bStage1 c w)

/-- The columns. -/
def bCols : ℕ := nRep w.n (printedPeriod w) + 1

/-- The terms of a row: one for each leaf and one more. -/
def bTerms : ℕ := OddCol.oddLeafN (candInts c w) + 1

/-- **Stage two**: the rows. -/
def bStage2 : ℕ :=
  bStage1 c w + (1 + bCols w ^ 2 + 2 * bCols w + (wbLeaves c w).length) * (bRK c w + bTerms c w * (2 * bM c w + 1) + 1)

/-- The largest size of the generators of the plain calculus and of the layout, over the second stage. -/
def bGM : ℕ :=
  maxEnum sglT (fun σ => tyNorm (.list Prog.genT) (Shape.sharpItems σ.1) + tyNorm (.list Prog.genT) (origGens σ.2.2))
    (bStage2 c w)

/-- The largest number of a layout, over the second stage. -/
def bHD : ℕ := maxEnum OddPal.Prog.colsLayT (fun lay => Encodable.encode (lay : Cols.ColsLayout)) (bStage2 c w)

/-- **Stage three**: the generators of the whole category and the header. -/
def bStage3 : ℕ := bStage2 c w + bGM c w * (bGM c w + bM c w + 2 + 1) + (2 * bHD c w + 5)

/-- The largest size of the queries asked for, over the third stage. -/
def bQK : ℕ :=
  maxEnum sglT (fun σ => tyNorm (.list qKeyT) (reqQueryKeys w (Shape.fillUniv σ.1) σ.2.1 σ.2.2)) (bStage3 c w)

/-- The largest size of the identities asked for, over the third stage. -/
def bIA : ℕ := maxEnum sglT (fun σ => tyNorm (.list Prog.extraT)
  (reqIdsAll c w σ.1 σ.2.1 σ.2.2 ++ dimIdsAll (Shape.fillUniv σ.1) σ.2.1)) (bStage3 c w)

/-- **The bound on the shapes within the bounds** of Theorem 44.4 at the code `c` and the certificate `w` of
Lemma 45.1. -/
def withinBnd : ℕ := bStage3 c w + bQK c w * (bQK c w + 1) + bIA c w * (bIA c w + 1)

end Stages

theorem tyNorm_sgl (a : Shape) (b : GPart) (d : Cols.ColsLayout) :
    tyNorm sglT ((a, b, d) : Shape × GPart × Cols.ColsLayout) =
      tyNorm Prog.shapeT a + (tyNorm gPartT b + tyNorm OddPal.Prog.colsLayT d) := rfl

/-- The shape with its generators of the whole category and the further identities `e`, without its queries. -/
theorem tyNorm_withMEQ_nil (s : Shape) (e : List (List MTok × List MTok)) :
    tyNorm Prog.shapeT (s.withMEQ s.mats e []) =
      tyNorm Prog.shapeT (coreA s) + tyNorm (.list Prog.genT) s.catGens + tyNorm (.list Prog.extraT) e := by
  rw [tyNorm_coreA]
  show tyNorm (.list .nat) s.dims + (s.nsym + (tyNorm (.list Prog.slotT) s.mats + (tyNorm (.list (.list .nat)) s.swaps +
      (tyNorm (.list (.list .nat)) s.remPass + (tyNorm (.list Prog.bmT) s.bmaps +
      (tyNorm (.list (.list (.list Prog.eblT))) s.eblocks + (tyNorm (.list Prog.genT) s.symGens +
      (tyNorm (.list Prog.genT) s.catGens + (0 + (tyNorm (.list Prog.extraT) e + (s.kdim +
      (tyNorm (.list (.list .nat)) s.actL + tyNorm (.list (.list .nat)) s.actR)))))))))))) = _
  omega

theorem tyNorm_shape_split (s : Shape) : tyNorm Prog.shapeT s =
    tyNorm Prog.shapeT (s.withMEQ s.mats [] []) + tyNorm (.list Prog.queryT) s.queries +
      tyNorm (.list Prog.extraT) s.extra := by
  show tyNorm (.list .nat) s.dims + (s.nsym + (tyNorm (.list Prog.slotT) s.mats + (tyNorm (.list (.list .nat)) s.swaps +
      (tyNorm (.list (.list .nat)) s.remPass + (tyNorm (.list Prog.bmT) s.bmaps +
      (tyNorm (.list (.list (.list Prog.eblT))) s.eblocks + (tyNorm (.list Prog.genT) s.symGens +
      (tyNorm (.list Prog.genT) s.catGens + (tyNorm (.list Prog.queryT) s.queries + (tyNorm (.list Prog.extraT) s.extra +
      (s.kdim + (tyNorm (.list (.list .nat)) s.actL + tyNorm (.list (.list .nat)) s.actR)))))))))))) =
    tyNorm (.list .nat) s.dims + (s.nsym + (tyNorm (.list Prog.slotT) s.mats + (tyNorm (.list (.list .nat)) s.swaps +
      (tyNorm (.list (.list .nat)) s.remPass + (tyNorm (.list Prog.bmT) s.bmaps +
      (tyNorm (.list (.list (.list Prog.eblT))) s.eblocks + (tyNorm (.list Prog.genT) s.symGens +
      (tyNorm (.list Prog.genT) s.catGens + (0 + (0 +
      (s.kdim + (tyNorm (.list (.list .nat)) s.actL + tyNorm (.list (.list .nat)) s.actR)))))))))))) +
      tyNorm (.list Prog.queryT) s.queries + tyNorm (.list Prog.extraT) s.extra
  omega

theorem tyNorm_lay_split (lay : Cols.ColsLayout) :
    tyNorm OddPal.Prog.colsLayT lay =
      tyNorm OddPal.Prog.colsLayT (eraseRows lay) + tyNorm (.list OddPal.Prog.colRowT) lay.2.2.2.2 := by
  rw [tyNorm_lay lay]
  show _ = lay.1.1 + (lay.1.2.1 + (tyNorm (.list (.prod .nat (.prod .nat .nat))) lay.1.2.2.1 +
      (tyNorm (.list .nat) lay.1.2.2.2.1 + tyNorm (.list (.prod (.list .nat) .nat)) lay.1.2.2.2.2))) +
    (tyNorm (.list (.prod .nat (.list .nat))) lay.2.1 + (tyNorm (.list .nat) lay.2.2.1 +
      (tyNorm (.list OddPal.Prog.imageT) lay.2.2.2.1 + 0))) + _
  omega

theorem tyNorm_headerPair (n : ℕ) : tyNorm (.list Prog.extraT) [headerPair n] = 2 * n + 5 := by
  show (1 + (0 + n) + 1 + 0) + ((1 + (0 + n) + 1 + 0)) + 1 + 0 = _
  omega

/-- A word up to `olc` has at most one more than the size of the word. -/
theorem tyNorm_le_of_olc {a b : List ℕ} (h : olc a = olc b) : tyNorm (.list .nat) a ≤ tyNorm (.list .nat) b + 1 := by
  unfold olc at h
  by_cases ha : a = []
  · subst ha; show 0 ≤ _; omega
  · by_cases hb : b = []
    · subst hb
      simp only [ha, ↓reduceIte] at h
      subst h
      decide
    · simp only [ha, hb, ↓reduceIte] at h
      subst h; omega

/-! ### The bound -/

theorem reqRowKeys_coreA (s : Shape) (g : GPart) (lay : Cols.ColsLayout) (L : List (List MTok × List ℕ)) :
    reqRowKeys (layShape (coreA s) g) (eraseRows lay) L = reqRowKeys (layShape s g) lay L := by
  rw [reqRowKeys_eraseRows]
  unfold layShape
  split_ifs
  · show reqRowKeys ((s.fillUniv.withMEQ s.fillUniv.mats [] []).withCats []) lay L = _
    rw [reqRowKeys_withCats, reqRowKeys_withMEQ]
  · show reqRowKeys (((s.fillUniv.withOuter g.outer).withMEQ (s.fillUniv.withOuter g.outer).mats [] []).withCats [])
      lay L = _
    rw [reqRowKeys_withCats, reqRowKeys_withMEQ]

theorem sharpItems_coreA (s : Shape) : (coreA s).sharpItems = s.sharpItems := by
  unfold coreA
  rw [sharpItems_withCats, sharpItems_withMEQ]

/-- **A valid certificate within the bounds has size at most `withinBnd c w`** (Theorem 44.4: the list of the
valid shapes within the bounds is finite and computed from the code and the certificate of Lemma 45.1). -/
theorem norm_le_withinBnd {c : SheetCode} {w : PrimCert} {s : Shape} {g : GPart}
    (hv : oddSpecP.valid c (oddSpecP.fill (s, g, w)) = true) (hR : PrintedRowsCert (s, g, w))
    (hW : WithinVB1 (dCarried w.n) c (s, g, w)) : tyNorm Prog.shapeT s + tyNorm gPartT g ≤ withinBnd c w := by
  obtain ⟨lay, hl, hV⟩ := hW
  obtain ⟨lay', -, hr⟩ := hR
  replace hl : s.layout Cols.ColsLayout = some lay := hl
  replace hV : VB1At c w s g lay (dCarried w.n) := hV
  replace hr : PrintedRows13to26 w.n (printedPeriod w) s lay' g := hr
  have hB := wbBaseFacts_of hV hr
  have hG := gValid_of (valid_parts hv).2 hV.rules
  have hM := hB.mats
  -- stage one
  have h1 : tyNorm sglT ((coreA s, g, eraseRows lay) : Shape × GPart × Cols.ColsLayout) ≤ bStage1 c w := by
    rw [tyNorm_sgl]
    have := shapeOne_le hV hr hB
    have := gOne_le hV hr hB hG
    have := layOne_le hv hl hV hB
    unfold bStage1
    omega
  -- stage two: the rows
  have hrk : tyNorm (.list rowKeyT) (reqRowKeys (layShape s g) lay (wbLeaves c w)) ≤ bRK c w := by
    have := le_maxEnum sglT (fun σ => tyNorm (.list rowKeyT) (reqRowKeys (layShape σ.1 σ.2.1) σ.2.2 (wbLeaves c w))) h1
    simp only [reqRowKeys_coreA] at this
    exact this
  have hcols : lay.2.1.length ≤ bCols w := hV.layCols.1
  have hrows : tyNorm (.list OddPal.Prog.colRowT) lay.2.2.2.2 ≤
      (1 + bCols w ^ 2 + 2 * bCols w + (wbLeaves c w).length) * (bRK c w + bTerms c w * (2 * bM c w + 1) + 1) := by
    have hcnt : lay.2.2.2.2.length ≤ 1 + bCols w ^ 2 + 2 * bCols w + (wbLeaves c w).length := by
      have h0 := hV.layRows.1
      have h2 : lay.2.1.length ^ 2 ≤ bCols w ^ 2 := Nat.pow_le_pow_left hcols 2
      have h3 : (OddPal.oddLeafD ((cycOf c w).getD default)).length = (wbLeaves c w).length := rfl
      omega
    refine tyNorm_list_le_mul (m := bRK c w + bTerms c w * (2 * bM c w + 1)) hcnt
      fun (r : List MTok × List ℕ × List (ℕ × ℕ)) hrr => ?_
    obtain ⟨hk, ht⟩ := hV.layRowKeys r hrr
    have e1 : tyNorm rowKeyT (r.1, r.2.1) ≤ bRK c w := (tyNorm_le_of_mem hk).trans hrk
    have e2 : tyNorm (.list (.prod .nat .nat)) r.2.2 ≤ bTerms c w * (2 * bM c w + 1) := by
      refine tyNorm_list_le_mul (m := 2 * bM c w) (hV.layRows.2 r hrr).1
        fun (t : ℕ × ℕ) htt => ?_
      have k1 := ((hV.layRows.2 r hrr).2 t htt).trans_le hM
      obtain ⟨a, ha, hat⟩ := List.mem_map.1 (ht t htt)
      have k2 := (hV.slots_lt.1 _ (mem_laySlots_col ha)).trans_le hM
      rw [hat] at k2
      show t.1 + t.2 ≤ _
      omega
    show tyNorm (.list Prog.mtokT) r.1 + (tyNorm (.list .nat) r.2.1 + tyNorm (.list (.prod .nat .nat)) r.2.2) ≤ _
    have : tyNorm rowKeyT (r.1, r.2.1) = tyNorm (.list Prog.mtokT) r.1 + tyNorm (.list .nat) r.2.1 := rfl
    omega
  have h2 : tyNorm sglT ((coreA s, g, lay) : Shape × GPart × Cols.ColsLayout) ≤ bStage2 c w := by
    rw [tyNorm_sgl] at h1 ⊢
    rw [tyNorm_lay_split]
    unfold bStage2
    omega
  -- stage three: the generators of the whole category and the header
  have hgm : tyNorm (.list Prog.genT) s.sharpItems + tyNorm (.list Prog.genT) (origGens lay) ≤ bGM c w := by
    have := le_maxEnum sglT (fun σ => tyNorm (.list Prog.genT) (Shape.sharpItems σ.1) +
      tyNorm (.list Prog.genT) (origGens σ.2.2)) h2
    simp only [sharpItems_coreA] at this
    exact this
  have hcat : tyNorm (.list Prog.genT) s.catGens ≤ bGM c w * (bGM c w + bM c w + 2 + 1) := by
    have hcnt : s.catGens.length ≤ bGM c w := by
      have := hV.catGens.1
      have := length_le_tyNorm (a := Prog.genT) s.sharpItems
      have := length_le_tyNorm (a := Prog.genT) (origGens lay)
      omega
    refine tyNorm_list_le_mul (m := bGM c w + bM c w + 2) hcnt fun (e : List ℕ × List ℕ × ℕ) he => ?_
    obtain ⟨hs, hx⟩ := hV.catGens.2 e he
    have hs' := hs.trans_le hM
    show tyNorm (.list .nat) e.1 + (tyNorm (.list .nat) e.2.1 + e.2.2) ≤ _
    rcases hx with ⟨x, hxm, h1, h2⟩ | ⟨o, hom, h1, h2, h3⟩
    · have := (tyNorm_le_of_mem (a := Prog.genT) hxm).trans (Nat.le_add_right _ (tyNorm (.list Prog.genT) (origGens lay)))
      have hxx : tyNorm Prog.genT x = tyNorm (.list .nat) x.1 + (tyNorm (.list .nat) x.2.1 + x.2.2) := rfl
      rw [h1, h2]
      omega
    · have := (tyNorm_le_of_mem (a := Prog.genT) hom).trans (Nat.le_add_left _ (tyNorm (.list Prog.genT) s.sharpItems))
      have hoo : tyNorm Prog.genT o = tyNorm (.list .nat) o.1 + (tyNorm (.list .nat) o.2.1 + o.2.2) := rfl
      have k1 := tyNorm_le_of_olc h1
      have k2 := tyNorm_le_of_olc h2
      rw [h3]
      omega
  have hhd : Encodable.encode lay ≤ bHD c w := by
    have : tyNorm OddPal.Prog.colsLayT lay ≤ bStage2 c w := by rw [tyNorm_sgl] at h2; omega
    exact le_maxEnum OddPal.Prog.colsLayT (fun lay => Encodable.encode (lay : Cols.ColsLayout)) this
  obtain ⟨rest, hex, hrest⟩ := hV.header
  have h3 : tyNorm sglT ((s.withMEQ s.mats [headerPair (Encodable.encode lay)] [], g, lay) :
      Shape × GPart × Cols.ColsLayout) ≤ bStage3 c w := by
    rw [tyNorm_sgl] at h2 ⊢
    rw [tyNorm_withMEQ_nil, tyNorm_headerPair]
    unfold bStage3
    omega
  -- stage four: the queries and the further identities
  have hx1 : [headerPair (Encodable.encode lay)].take 1 = s.fillUniv.extra.take 1 := by
    show _ = s.extra.take 1
    rw [hex]; rfl
  have hqk : tyNorm (.list qKeyT) (reqQueryKeys w s.fillUniv g lay) ≤ bQK c w := by
    have := le_maxEnum sglT (fun σ => tyNorm (.list qKeyT) (reqQueryKeys w (Shape.fillUniv σ.1) σ.2.1 σ.2.2)) h3
    have e : (s.withMEQ s.mats [headerPair (Encodable.encode lay)] []).fillUniv =
        s.fillUniv.withMEQ s.fillUniv.mats [headerPair (Encodable.encode lay)] [] := rfl
    simp only [e, reqQueryKeys_withMEQ _ _ _ _ _ _ hx1] at this
    exact this
  have hia : tyNorm (.list Prog.extraT) (reqIdsAll c w s g lay ++ dimIdsAll s.fillUniv g) ≤ bIA c w := by
    have := le_maxEnum sglT (fun σ => tyNorm (.list Prog.extraT)
      (reqIdsAll c w σ.1 σ.2.1 σ.2.2 ++ dimIdsAll (Shape.fillUniv σ.1) σ.2.1)) h3
    simp only [reqIdsAll_withMEQ] at this
    exact this
  have hq : tyNorm (.list Prog.queryT) s.queries ≤ bQK c w * (bQK c w + 1) := by
    obtain ⟨hnd, hkeys⟩ := hV.queries_req
    have hcnt : s.queries.length ≤ bQK c w := by
      have h1 := length_le_of_nodup_sub hnd fun k hk => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
        exact (hkeys e he).2
      rw [List.length_map] at h1
      exact h1.trans ((length_le_tyNorm (a := qKeyT) _).trans hqk)
    refine tyNorm_list_le_mul (m := bQK c w) hcnt fun (e : List ℕ × List ℕ × List (List ℕ)) he => ?_
    have h1 := (tyNorm_le_of_mem (a := qKeyT) (hkeys e he).2).trans hqk
    have h2 := hV.queries_bare e he
    have h4 : tyNorm (.list (.list .nat)) e.2.2 = 0 := by rw [h2]; rfl
    show tyNorm (.list .nat) e.1 + (tyNorm (.list .nat) e.2.1 + tyNorm (.list (.list .nat)) e.2.2) ≤ _
    have : tyNorm qKeyT (e.1, e.2.1) = tyNorm (.list .nat) e.1 + tyNorm (.list .nat) e.2.1 := rfl
    omega
  have hrst : tyNorm (.list Prog.extraT) rest ≤ bIA c w * (bIA c w + 1) := by
    have hl := hrest.1.trans (length_le_tyNorm (a := Prog.extraT) _)
    exact tyNorm_list_le_mul (hl.trans hia) fun x hx => (tyNorm_le_of_mem (a := Prog.extraT) (hrest.2 x hx)).trans hia
  -- the sum
  have hs := tyNorm_shape_split s
  have hs0 := tyNorm_withMEQ_nil s []
  have hs1 := tyNorm_withMEQ_nil s [headerPair (Encodable.encode lay)]
  have hnil : tyNorm (.list Prog.extraT) ([] : List (List MTok × List MTok)) = 0 := rfl
  have hext : tyNorm (.list Prog.extraT) s.extra =
      tyNorm (.list Prog.extraT) [headerPair (Encodable.encode lay)] + tyNorm (.list Prog.extraT) rest := by
    rw [hex]
    rfl
  rw [tyNorm_sgl] at h3
  unfold withinBnd
  omega

end SymPlGH.Paper.PrintedRows
