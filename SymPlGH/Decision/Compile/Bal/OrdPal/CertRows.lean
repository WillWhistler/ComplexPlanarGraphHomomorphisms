module

public import SymPlGH.Decision.Compile.Bal.OrdPal.CertFacts
public import SymPlGH.Decision.Compile.Bal.OrdPal.CertDuals
public import SymPlGH.Decision.Compile.Bal.OrdPal.Assembly
public import SymPlGH.Decision.Compile.Bal.Graded.BrBase

@[expose] public section

attribute [local simp] Function.swap

/-!
# The row data of a passing ordinary certificate

See Section 43. At a passing
certificate whose further identities are `ordMore`:

* the identities of the certificate give the row-form certificate data `RowCert` for the letter map sending the
  carrier to the general letter of code `codeA` (`ord_row_cert`);
* (I1) gives the encoding `J : X → A A` with the left inverse `J⁺ = v J^†`, `v` real and nonzero (`ordJ_iso`,
  `ordJ_real`); (I3) gives `J J⁺` at `pSlot` (`ord_pSlot`) and (I2) the encoded primitive states of the palette
  at `encSlot` (`encSlot_mat`);
* the cup of the layout is the cup of `A` in the palette (`ord_cup`), a self-dual coordinate cup (`ordDu`); the
  encoded cup of `A` and `J J⁺` are physical literals (`ord_hcupA`, `ord_hP`);
* the empty, leaf, join and bend rows place the empty state, every encoded primitive state of the palette, the
  joins and the bends in the row span (`row_mem`), and the row of the self-pairing of `X` places its bent state,
  the value of `capXLhs` (`ev_capXLhs`, `capXRow_eq`), in the row span (`ord_capX`);
* the decoded readings lie in the tested span (`cert_dec`) given the span of the listed terms at the tested words
  (`OrdRowsHS`).

Hence `OrdCertRows ordMore` (`ordCertRows`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram SymPlGH.Decision.Rows
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Assembly SymPlGH.Decision.Branch
open RowsTok RowsEnc RowsCert RowsLit
open PlanarHom SymPlGH

local notation "wsD" => SymPlGH.Decision.Diagram.wsize

/-- The Boolean membership test passes only for members of the list. -/
alias mem_of_memE := SymPlGH.Decision.Compile.Bal.Graded.mem_of_memE

/-- The letter map of an ordinary layout: the carrier to the letter `xA`. -/
def ordPhi {s : Shape} (xA : s.Sym ⊕ s.Rem) : Unit ⊕ Empty → s.Sym ⊕ s.Rem :=
  Sum.elim (fun _ => xA) (fun e => e.elim)

/-- **The typing conditions of an ordinary layout** as propositions. -/
structure OrdTypedPAt (c : SheetCode) (s : Shape) (lay : RowsLayout) : Prop where
  a0 : 0 < codeA lay
  aL : codeA lay ≤ s.dims.length
  tested : lay.2.2.1 = [codeA lay, codeA lay]
  leafCodes : ∀ y ∈ lay.2.1, ∀ d ∈ y.2.2, d = codeA lay
  leafUniq : ∀ y ∈ lay.2.1, leafOf lay y.1 = y
  cat : ∀ g ∈ lay.2.2.2.2.1, ∃ e ∈ s.catGens, e.2.2 = g.1 ∧ s.canonG e.1 = s.canonG g.2.2.1 ∧
    s.canonG e.2.1 = s.canonG g.2.2.2
  cupsLen : lay.1.2.2.1.length = 1
  cupsSz : ∀ y ∈ lay.1.2.2.1, y.2 = (qOfAt pf c, qOfAt pf c)
  cupImg : ∃ g ∈ lay.2.2.2.2.1, g.2.1 = (cupA lay).1 ∧ g.2.2.1 = [] ∧ g.2.2.2 = [codeA lay, codeA lay]
  pImg : ∃ g ∈ lay.2.2.2.2.1, g.2.1 = pSlotAt pf c ∧ g.2.2.1 = [codeA lay, codeA lay] ∧
    g.2.2.2 = [codeA lay, codeA lay]
  hasX : hasRow lay (capXLhsAt pf c (cupA lay).1) = true
  rowsX : rowsTyped lay (capXLhsAt pf c (cupA lay).1) [codeA lay, codeA lay, codeA lay, codeA lay] = true
  rowsE : rowsTyped lay [(1, 1, 0)] [] = true
  hasP : ∀ k < 2 * (ordLAt pf c + 8), hasRow lay [(0, encSlotAt pf c k, 0)] = true
  rowsP : ∀ k < 2 * (ordLAt pf c + 8), rowsTyped lay [(0, encSlotAt pf c k, 0)] (palCodes lay k) = true
  rowsJ : ∀ b ∈ lay.leafSlots, ∀ d ∈ lay.leafSlots,
    rowsTyped lay (joinLhs b d) ((leafOf lay b).2.2 ++ (leafOf lay d).2.2) = true
  rowsB : ∀ d ∈ lay.leafSlots,
    rowsTyped lay (bendLhs (cupA lay).2.1 (cupA lay).2.2 (cupA lay).1 d)
      ([codeA lay] ++ (leafOf lay d).2.2 ++ [codeA lay]) = true
  hasE : hasRow lay [(1, 1, 0)] = true

/-- `OrdTypedPAt` at the period of the procedure. -/
abbrev OrdTypedP := @OrdTypedPAt codePeriod

/-- A passing typing check gives the typing facts of an ordinary certificate. -/
theorem ordTyped_specAt {c : SheetCode} {s : Shape} {lay : RowsLayout} (h : ordTypedAt pf c s lay = true) :
    OrdTypedPAt pf c s lay := by
  simp only [ordTypedAt, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
  simp only [hasImg, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    List.mem_range] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h12 h13 h14
  refine ⟨h1, h2, h3, fun y hy => (h4 y hy).1, fun y hy => (h4 y hy).2, ?_, h6, h7, ?_, ?_, h10.1, h10.2, h11,
    fun k hk => (h12 k hk).1, fun k hk => (h12 k hk).2, h13, h14, h15⟩
  · intro g hg
    obtain ⟨e, he, ⟨h1', h2'⟩, h3'⟩ := h5 g hg
    exact ⟨e, he, h1', s.canonG_eq_of_olc h2', s.canonG_eq_of_olc h3'⟩
  · obtain ⟨g, hg, ⟨h1', h2'⟩, h3'⟩ := h8
    exact ⟨g, hg, h1', h2', h3'⟩
  · obtain ⟨g, hg, ⟨h1', h2'⟩, h3'⟩ := h9
    exact ⟨g, hg, h1', h2', h3'⟩

/-- A passing row typing check gives, for every term of a listed row, a listed column and a
    generator of the right shape. -/
theorem rowsTyped_spec {lay : RowsLayout} {lhs : List MTok} {W : List ℕ} (h : rowsTyped lay lhs W = true)
    {r : List MTok × List (ℕ × ℕ)} (hr : r ∈ lay.2.2.2.2.2) (hl : r.1 = lhs) :
    ∀ t ∈ r.2, ∃ y ∈ lay.2.1, y.1 = t.2 ∧ ∃ g ∈ lay.2.2.2.2.1, g.2.1 = t.1 ∧ g.2.2.1 = y.2.2 ∧
      W = g.2.2.2 := by
  intro t ht
  simp only [rowsTyped, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  rcases h r hr with h' | h'
  · exact absurd hl h'
  · have := h' t ht
    simp only [typedTerm, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨y, hy, hyt, g, hg, ⟨hg1, hg2⟩, hg3⟩ := this
    exact ⟨y, hy, hyt, g, hg, hg1, hg2, hg3.symm⟩

/-- A row found by `hasRow` is listed with the given left side. -/
theorem hasRow_spec {lay : RowsLayout} {lhs : List MTok} (h : hasRow lay lhs = true) :
    ∃ r ∈ lay.2.2.2.2.2, r.1 = lhs := by
  simpa [hasRow] using h

/-- A passing row check lists the join of every two leaves and the bend of every leaf by every cup. -/
theorem rowsOK_spec {lay : RowsLayout} (h : rowsOK lay = true) :
    (∀ b ∈ lay.leafSlots, ∀ d ∈ lay.leafSlots, hasRow lay (joinLhs b d) = true) ∧
    (∀ e ∈ lay.1.2.2.1, ∀ d ∈ lay.leafSlots, hasRow lay (bendLhs e.2.1 e.2.2 e.1 d) = true) := by
  simp only [rowsOK, Bool.and_eq_true, List.all_eq_true] at h
  exact h

/-- When there is exactly one cup, `cupA` is that cup. -/
theorem cupA_mem {lay : RowsLayout} (h : lay.1.2.2.1.length = 1) : cupA lay ∈ lay.1.2.2.1 := by
  unfold cupA
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

/-- The literal size of a sort is the number of colours of the replica. -/
theorem qOf_eqAt (c : SheetCode) : qOfAt pf c = qRAt pf c := (card_rep _ _).symm

/-- The number `qOf c` is positive when there is at least one class. -/
theorem qOf_posAt (c : SheetCode) [NeZero (nCls c)] : 0 < qOfAt pf c :=
  pow_pos (Nat.pos_of_ne_zero (NeZero.ne _)) _

section Cert

variable {c : SheetCode} {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData} {lay : RowsLayout}

/-- When the action identities are among the identities, the action sizes hold. -/
theorem actSz_ofAt (hEx : s.Extra A) (hI : ∀ e ∈ ordIdsAt pf c s lay, e ∈ s.extra) {d : ℕ}
    (hd : actIds s d ⊆ ordIdsAt pf c s lay) : ActSz s d := by
  intro i hi
  have h1 := sizeId_sizes hEx (hI _ (hd (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩)))
  have h2 := sizeId_sizes hEx (hI _ (hd (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
    List.mem_cons_of_mem _ List.mem_cons_self⟩)))
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- The letter assigned to the carrier has the carrier code. -/
theorem ordPhi_code {xA : s.Sym ⊕ s.Rem} (hxA : mcode xA = codeA lay) (y : Unit ⊕ Empty) :
    mcode (ordPhi xA y) = codeA lay := by
  rcases y with ⟨⟩ | e
  · exact hxA
  · exact e.elim

/-- The only carrier letter is the letter of the carrier. -/
theorem carrier_ordPhi {xA x : s.Sym ⊕ s.Rem} (hx : carrier (ordPhi xA) x) : x = xA := by
  obtain ⟨_ | e, rfl⟩ := hx
  · rfl
  · exact e.elim

/-- **The row-form certificate data of a passing ordinary certificate.** -/
theorem ord_row_certAt {L : List ℝ} (hEx : s.Extra A) (hDt : Dt.Matches) (hck : M.ListedChecksAt Dt)
    (hLits : s.Lits L A) (hrows : ∀ e ∈ rowReq lay, e ∈ s.extra) (henc : ∀ e ∈ encReq s.view lay, e ∈ s.extra)
    (hbas : basisOK s.view lay = true) (hI : ∀ e ∈ ordIdsAt pf c s lay, e ∈ s.extra) (hT : OrdTypedPAt pf c s lay)
    {xA : s.Sym ⊕ s.Rem} (hxA : mcode xA = codeA lay) : RowCert M Dt lay (ordPhi xA) (sz1 (qRAt pf c)) := by
  have hlu : luId s.view lay.1.2.2.2.1 lay.1.1 (codeA lay) (jOf lay.1.2.2.2.2 (codeA lay)) ∈ s.extra :=
    hI _ (by simp [ordIdsAt])
  have hru : ruId s.view lay.1.2.2.2.1 lay.1.1 (codeA lay) (jOf lay.1.2.2.2.2 (codeA lay)) ∈ s.extra :=
    hI _ (by simp [ordIdsAt])
  have hj : sizeId (jOf lay.1.2.2.2.2 (codeA lay)) (s.cdim (codeA lay)) (qOfAt pf c) ∈ s.extra :=
    hI _ (by simp [ordIdsAt])
  have hlu0 : luId s.view lay.1.2.2.2.1 lay.1.1 0 lay.1.1 ∈ s.extra := hI _ (by simp [ordIdsAt])
  have hru0 : ruId s.view lay.1.2.2.2.1 lay.1.1 0 lay.1.1 ∈ s.extra := hI _ (by simp [ordIdsAt])
  have heta := sizeId_sizes hEx (hI _ (by simp [ordIdsAt]) : sizeId lay.1.1 s.kdim 1 ∈ s.extra)
  have hact : ActSz s (codeA lay) := actSz_ofAt pf hEx hI fun e he =>
    List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
      (List.mem_append.2 (Or.inr he)))))))
  have hact0 : ActSz s 0 := actSz_ofAt pf hEx hI fun e he =>
    List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
      (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr he)))))))))
  have hbasis : BasisOK (s := s) (A := A) lay.1.2.2.2.1 := by
    refine basis_ucol hbas hLits fun i hi => sizeId_sizes hEx (hI _ ?_)
    exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
      (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
        (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))))))))))))
  refine
    { extra := hEx
      datum := hDt
      checks := hck
      rows := hrows
      enc := henc
      sizes := ⟨kpos_of_luId hEx hlu0, fun x hx => ?_, fun x hx => ?_, hact0⟩
      eta_rows := heta.1
      eta_cols := heta.2
      basis := hbasis
      lu := fun x hx => ?_
      ru := fun x hx => ?_
      lu0 := hlu0
      ru0 := hru0
      cat := hT.cat
      lit := fun x => ?_
      leafCodes := fun y hy => ?_
      leafCols := fun y hy => colId_cols hEx (hI _ (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
        (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨y, hy, rfl⟩)))))))) }
  · rw [carrier_ordPhi hx, hxA]; exact (sizeId_sizes hEx hj).1
  · rw [carrier_ordPhi hx, hxA]; exact hact
  · rw [carrier_ordPhi hx, hxA]; exact hlu
  · rw [carrier_ordPhi hx, hxA]; exact hru
  · rw [ordPhi_code hxA, (sizeId_sizes hEx hj).2]; exact qOf_eqAt pf c
  · refine ⟨y.2.2.map fun _ => Sum.inl (), ?_⟩
    rw [List.map_map]
    conv_rhs => rw [← List.map_id y.2.2]
    refine List.map_congr_left fun d hd => ?_
    simp only [Function.comp_apply, ordPhi_code hxA, id]
    exact (hT.leafCodes y hy d hd).symm

end Cert

/-! ### The encoding `J` -/

/-- The Kronecker product with a `1 × 1` matrix is a scalar multiple. -/
private theorem fkron_one_one {r c : ℕ} {K B : FM} (hB : Boxed r c B) : fkron 1 1 r c K B = K 0 0 • B :=
  SymPlGH.Decision.Compile.fkron_one_one hB

section Enc

variable {c : SheetCode} {s : Shape} {A : ℕ → FM} {lay : RowsLayout}

/-- **(I1)**: `κ⁻¹ ⊗ (J^† J) = 1` with the sizes of `J`. -/
theorem ordJ_isoAt (hEx : s.Extra A) (hI : ∀ e ∈ ordIdsAt pf c s lay, e ∈ s.extra) :
    s.rows (jSlotAt pf c) = qOfAt pf c * qOfAt pf c ∧ s.cols (jSlotAt pf c) = qOfAt pf c ∧
      s.mat A (kSlotAt pf c) 0 0 • fmul (qOfAt pf c) (qOfAt pf c * qOfAt pf c) (qOfAt pf c)
        (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (s.mat A (jSlotAt pf c))) (s.mat A (jSlotAt pf c)) = fid (qOfAt pf c) := by
  obtain ⟨hjr, hjc⟩ := sizeId_sizes hEx
    (hI _ (by simp [ordIdsAt]) : sizeId (jSlotAt pf c) (qOfAt pf c * qOfAt pf c) (qOfAt pf c) ∈ s.extra)
  obtain ⟨hkr, hkc⟩ := sizeId_sizes hEx (hI _ (by simp [ordIdsAt]) : sizeId (kSlotAt pf c) 1 1 ∈ s.extra)
  have hid : jIsoId (qOfAt pf c) (jSlotAt pf c) ∈ s.extra := hI _ (by simp [ordIdsAt])
  have hv := ev_kron (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) (jSlotAt pf c + 1) 0)
    (ev_mul (ev_adj (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) (jSlotAt pf c) 0) 0 0)
      (ev_mat (jSlotAt pf c) 0) 0 0) 0 0
  obtain ⟨-, -, e3⟩ := extra_of_ev hEx hid hv (ev_id (qOfAt pf c) 0)
  dsimp only at e3
  have hkr' : s.rows (jSlotAt pf c + 1) = 1 := hkr
  have hkc' : s.cols (jSlotAt pf c + 1) = 1 := hkc
  rw [hkr', hkc', hjc, hjr, fbox_of_boxed (boxed_fkron _ _ _ _ _ _),
    fbox_of_boxed ((boxed_fid _).mono (Nat.one_mul _).symm (Nat.one_mul _).symm),
    fkron_one_one (boxed_fmul _ _ _ _ _)] at e3
  exact ⟨hjr, hjc, e3⟩

/-- The scalar of (I1) is real: `κ⁻¹ = (Σ_k |J_{k0}|²)⁻¹`. -/
theorem ordJ_real {q : ℕ} (hq : 0 < q) {K J : FM}
    (h : K 0 0 • fmul q (q * q) q (fadj (q * q) q J) J = fid q) : ∃ v : ℝ, v ≠ 0 ∧ K 0 0 = (v : ℂ) := by
  have h0 := congrFun (congrFun h 0) 0
  have hfm : fmul q (q * q) q (fadj (q * q) q J) J 0 0 =
      ((∑ k ∈ Finset.range (q * q), Complex.normSq (J k 0) : ℝ) : ℂ) := by
    simp only [fmul, hq, and_self, ↓reduceIte]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp only [fadj, hq, hk, and_self, ↓reduceIte]
    rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
  have hid : fid q 0 0 = 1 := by simp [fid, hq]
  simp only [Pi.smul_apply, smul_eq_mul] at h0
  rw [hfm, hid] at h0
  set r := ∑ k ∈ Finset.range (q * q), Complex.normSq (J k 0)
  have hr : (r : ℂ) ≠ 0 := right_ne_zero_of_mul_eq_one h0
  refine ⟨r⁻¹, inv_ne_zero (by exact_mod_cast hr), ?_⟩
  rw [Complex.ofReal_inv]
  exact eq_inv_of_mul_eq_one_left h0

/-- **(I3)**: the slot `pSlot` is `κ⁻¹ ⊗ (J J^†)`. -/
theorem ord_pSlotAt (hEx : s.Extra A) (hI : ∀ e ∈ ordIdsAt pf c s lay, e ∈ s.extra) :
    s.rows (pSlotAt pf c) = qOfAt pf c * qOfAt pf c ∧ s.cols (pSlotAt pf c) = qOfAt pf c * qOfAt pf c ∧
      s.mat A (pSlotAt pf c) = s.mat A (kSlotAt pf c) 0 0 • fmul (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (qOfAt pf c * qOfAt pf c)
        (s.mat A (jSlotAt pf c)) (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (s.mat A (jSlotAt pf c))) := by
  obtain ⟨hjr, hjc⟩ := sizeId_sizes hEx
    (hI _ (by simp [ordIdsAt]) : sizeId (jSlotAt pf c) (qOfAt pf c * qOfAt pf c) (qOfAt pf c) ∈ s.extra)
  obtain ⟨hkr, hkc⟩ := sizeId_sizes hEx (hI _ (by simp [ordIdsAt]) : sizeId (kSlotAt pf c) 1 1 ∈ s.extra)
  obtain ⟨hpr, hpc⟩ := sizeId_sizes hEx
    (hI _ (by simp [ordIdsAt]) : sizeId (pSlotAt pf c) (qOfAt pf c * qOfAt pf c) (qOfAt pf c * qOfAt pf c) ∈ s.extra)
  have hid : projId (jSlotAt pf c) ∈ s.extra := hI _ (by simp [ordIdsAt])
  have hw := ev_kron (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) (jSlotAt pf c + 1) 0)
    (ev_mul (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) (jSlotAt pf c) 0)
      (ev_adj (ev_mat (jSlotAt pf c) 0) 0 0) 0 0) 0 0
  obtain ⟨-, -, e3⟩ := extra_of_ev hEx hid (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols)
    (jSlotAt pf c + 2) 0) hw
  dsimp only at e3
  have hpr' : s.rows (jSlotAt pf c + 2) = qOfAt pf c * qOfAt pf c := hpr
  have hpc' : s.cols (jSlotAt pf c + 2) = qOfAt pf c * qOfAt pf c := hpc
  have hkr' : s.rows (jSlotAt pf c + 1) = 1 := hkr
  have hkc' : s.cols (jSlotAt pf c + 1) = 1 := hkc
  rw [hpr', hpc', hkr', hkc', hjr, hjc, fbox_of_boxed ((boxed_mat _).mono hpr' hpc'),
    fbox_of_boxed ((boxed_fkron _ _ _ _ _ _).mono (Nat.one_mul _) (Nat.one_mul _)),
    fkron_one_one (boxed_fmul _ _ _ _ _)] at e3
  exact ⟨hpr, hpc, e3⟩

end Enc

/-! ### The row of the self-pairing of `X` -/

section SelfPairing

/-- **The nested coordinate cup** of `n` letters of size `q` from the cup `cu` of one letter, in the shape of the
values of `nestTok`: `cup_0 = 1`, `cup_{n+1} = (1 ⊗ cup_n ⊗ 1) cu`. -/
def nestFM (q : ℕ) (cu : FM) : ℕ → FM
  | 0 => fid (q ^ 0)
  | n + 1 => fmul (q ^ (1 + (n + n) + 1)) (q ^ (1 + 0 + 1)) (q ^ 0)
      (fkron (q ^ (1 + (n + n))) (q ^ (1 + 0)) (q ^ 1) (q ^ 1)
        (fkron (q ^ 1) (q ^ 1) (q ^ (n + n)) (q ^ 0) (fid (q ^ 1)) (nestFM q cu n)) (fid (q ^ 1))) cu

/-- **The value of the row of the self-pairing of `X`** (`capXLhs`): `(1 ⊗ w^†) cup_4` for the encoded cup `w` of
`X` and the cup `cu` of a letter. -/
def capXRow (q : ℕ) (cu w : FM) : FM :=
  fmul (q ^ (4 + 0)) (q ^ (4 + 4)) (q ^ 0)
    (fkron (q ^ 4) (q ^ 4) (q ^ 0) (q ^ 4) (fid (q ^ 4)) (fadj (q ^ 4) (q ^ 0) w)) (nestFM q cu 4)

variable {mat : ℕ → FM} {rows cols : ℕ → ℕ}

/-- **The tokens of the nested coordinate cup evaluate to `nestFM`.** -/
theorem ev_nestTok {q k : ℕ} {cu : FM} (hk : rows k = q ^ (1 + 0 + 1) ∧ cols k = q ^ 0 ∧ mat k = cu) :
    ∀ n, Ev mat rows cols (nestTok q k n) (q ^ (n + n), q ^ 0, nestFM q cu n)
  | 0 => ev_congr (ev_id 1 0) (by simp [nestFM])
  | n + 1 => by
    have I1 : Ev mat rows cols [(1, q, 0)] (q ^ 1, q ^ 1, fid (q ^ 1)) := ev_congr (ev_id q 0) (by rw [pow_one])
    have E1 := ev_sizes (ev_kron I1 (ev_nestTok hk n) 0 0) (pow_add q 1 (n + n)).symm (pow_add q 1 0).symm
    have E2 := ev_sizes (ev_kron E1 I1 0 0) (pow_add q (1 + (n + n)) 1).symm (pow_add q (1 + 0) 1).symm
    have E3 : Ev mat rows cols [(0, k, 0)] (q ^ (1 + 0 + 1), q ^ 0, cu) :=
      ev_congr (ev_mat k 0) (by rw [hk.1, hk.2.1, hk.2.2])
    have E4 := ev_mul E2 E3 0 0
    have e : nestTok q k (n + 1) =
        [(1, q, 0)] ++ nestTok q k n ++ [(3, 0, 0)] ++ [(1, q, 0)] ++ [(3, 0, 0)] ++ [(0, k, 0)] ++ [(2, 0, 0)] := by
      simp [nestTok]
    rw [e]
    exact ev_sizes E4 (by rw [show 1 + (n + n) + 1 = n + 1 + (n + 1) by omega]) rfl

/-- **The left side of the row of the self-pairing of `X` evaluates to `capXRow`.** -/
theorem ev_capXLhsAt {c : SheetCode} {k : ℕ} {cu w : FM}
    (hk : rows k = qOfAt pf c ^ (1 + 0 + 1) ∧ cols k = qOfAt pf c ^ 0 ∧ mat k = cu)
    (hw : rows (encSlotAt pf c 14) = qOfAt pf c ^ 4 ∧ cols (encSlotAt pf c 14) = qOfAt pf c ^ 0 ∧ mat (encSlotAt pf c 14) = w) :
    Ev mat rows cols (capXLhsAt pf c k) (qOfAt pf c ^ (4 + 0), qOfAt pf c ^ 0, capXRow (qOfAt pf c) cu w) := by
  have I4 : Ev mat rows cols [(1, qOfAt pf c ^ 4, 0)] (qOfAt pf c ^ 4, qOfAt pf c ^ 4, fid (qOfAt pf c ^ 4)) := ev_id _ 0
  have W : Ev mat rows cols [(0, encSlotAt pf c 14, 0)] (qOfAt pf c ^ 4, qOfAt pf c ^ 0, w) :=
    ev_congr (ev_mat _ 0) (by rw [hw.1, hw.2.1, hw.2.2])
  have K := ev_sizes (ev_kron I4 (ev_adj W 0 0) 0 0) (pow_add (qOfAt pf c) 4 0).symm (pow_add (qOfAt pf c) 4 4).symm
  exact ev_mul K (ev_nestTok hk 4) 0 0

variable {Col : Type} [DecidableEq Col] [Fintype Col] [ColNum Col] [Nonempty Col]

/-- **The nested coordinate cup of the coordinate cup** is the bent identity. -/
theorem nestFM_flat : ∀ n, nestFM (Fintype.card Col)
    (flat (C := Col) (1 + 0 + 1) 0 fun y _ => pairD (fun _ : Col => (1 : ℂ)) y) n =
      OddPal.bendF Col n n (fid (Fintype.card Col ^ n))
  | 0 => (OddPal.bendF_zero ((boxed_fid _).mono rfl (pow_zero _))).symm
  | n + 1 => by rw [nestFM, nestFM_flat n, OddPal.bendF_fid_succ]

/-- **The value of the row of the self-pairing of `X` at the coordinate cup** is the bent self-pairing. -/
theorem capXRow_eq (w : FM) :
    capXRow (Fintype.card Col) (flat (C := Col) (1 + 0 + 1) 0 fun y _ => pairD (fun _ : Col => (1 : ℂ)) y) w =
      capXVal (Col := Col) w := by
  unfold capXRow
  rw [nestFM_flat]
  exact OddPal.bendF_eq_mul (boxed_fadj _ _ _)

end SelfPairing

/-! ### The encoded words of the sorts -/

/-- The letter list of the carrier word of a sign list replaces each positive sign by two carriers
    and each negative sign by one. -/
theorem wlistL_carW_wT : ∀ ss : List Bool,
    wlistL (carW (wT sortL ss)) = ss.flatMap fun b => if b then [carL, carL] else [carL]
  | [] => rfl
  | b :: ss => by
    rw [List.flatMap_cons, ← wlistL_carW_wT ss]
    cases b <;> rfl

/-- The codes of the carrier word of a sign list are its encoded codes. -/
theorem map_carW_codes {s : Shape} {xA : s.Sym ⊕ s.Rem} {a : ℕ} (hxA : mcode xA = a) :
    ∀ ss : List Bool, (ss.flatMap fun b => if b then [carL, carL] else [carL]).map (mcode ∘ ordPhi xA) =
      encCodes a ss
  | [] => rfl
  | b :: ss => by
    have ih := map_carW_codes hxA ss
    simp only [encCodes] at ih ⊢
    rw [List.flatMap_cons, List.map_append, ih, List.flatMap_cons]
    cases b <;> simp [ordPhi, hxA]

/-- **The leg map in tokens evaluates to `legJ`.** -/
theorem ev_legTok {s : Shape} {A : ℕ → FM} {q j : ℕ} (hr : s.rows j = q * q) (hc : s.cols j = q) :
    ∀ ss : List Bool, Ev (s.mat A) s.rows s.cols (legTok q j ss)
      (wsD (sz1 q) (carW (wT sortL ss)), wsD (sz2 q) (wT sortL ss), legJ q (s.mat A j) (wT sortL ss))
  | [] => ev_id 1 0
  | false :: ss => ev_kron (ev_id (mat := s.mat A) (rows := s.rows) (cols := s.cols) q 0) (ev_legTok hr hc ss) 0 0
  | true :: ss => ev_kron (ev_sizes (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) j 0) hr hc)
      (ev_legTok hr hc ss) 0 0

/-- Encoding a column from the empty word is applying the leg isometry of the target word. -/
theorem carEnc_empty_eq {q : ℕ} {J Jp σ : FM} (W : Word (Bool ⊕ Empty)) (hσ : Boxed (wsD (sz2 q) W) 1 σ) :
    carEnc q J Jp .empty W σ = fmul (wsD (sz1 q) (carW W)) (wsD (sz2 q) W) 1 (legJ q J W) σ := by
  show fmul (wsD (sz1 q) (carW W)) (wsD (sz2 q) W) 1 (legJ q J W) (fmul (wsD (sz2 q) W) 1 1 σ (fid 1)) = _
  rw [fmul_fid_right hσ]

/-- The sort list of slot `k` has length `lenI k`. -/
theorem palSorts_length (k : ℕ) : (palSorts k).length = lenI k := by
  rw [palSorts, List.length_append, List.length_reverse, srcSA_eq, tgtSA_eq, lenI_eq]

/-- **(I2)**: the encoded primitive state of the palette entry `k` is `J` on its letters `X`. -/
theorem encSlot_matAt {c : SheetCode} [NeZero (nCls c)] {s : Shape} {A : ℕ → FM} {lay : RowsLayout} {L : List ℝ}
    (hEx : s.Extra A) (hpal : palOK (ordPalAt pf c) s.view = true) (hLits : s.Lits L A)
    (hI : ∀ e ∈ ordIdsAt pf c s lay, e ∈ s.extra) {k : ℕ} (hk : k < 2 * (ordLAt pf c + 8)) (Jp : FM) :
    s.rows (encSlotAt pf c k) = wsD (sz1 (qRAt pf c)) (carW (wT sortL (palSorts k))) ∧ s.cols (encSlotAt pf c k) = 1 ∧
      s.mat A (encSlotAt pf c k) = carEnc (qRAt pf c) (s.mat A (jSlotAt pf c)) Jp .empty (wT sortL (palSorts k))
        (flat (C := ordColAt pf c) (lenI k) 0 (fun ys _ => sigmaA (ordRepAt pf c (envOf L))
          (genOf (k / 2)) (decide (k % 2 = 1)) ys [])) := by
  obtain ⟨hjr, hjc, -⟩ := ordJ_isoAt pf hEx hI
  rw [qOf_eqAt] at hjr hjc
  have h : encId (qOfAt pf c) (jSlotAt pf c) (encSlotAt pf c k) k ∈ s.extra :=
    hI _ (List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)))
  rw [qOf_eqAt] at h
  obtain ⟨hr', hc', hm'⟩ := pal_matAt pf (c := c) hpal hLits hk
  have hrk : s.rows k = wsD (sz2 (qRAt pf c)) (wT sortL (palSorts k)) := by
    rw [hr', wsize_wT (fun _ => rfl), palSorts_length]
  have hw := ev_mul (ev_legTok (A := A) hjr hjc (palSorts k))
    (ev_sizes (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) k 0) hrk rfl) 0 0
  obtain ⟨e1, e2, e3⟩ := extra_of_ev hEx h (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols)
    (encSlotAt pf c k) 0) hw
  dsimp only at e1 e2 e3
  refine ⟨e1, e2.trans hc', ?_⟩
  rw [mat_eq_fbox (k := encSlotAt pf c k) rfl rfl, e3, e1, e2, hc', fbox_of_boxed (boxed_fmul _ _ _ _ _), hm',
    carEnc_empty_eq _ ((boxed_flat _ _ _).mono (by rw [wsize_wT (fun _ => rfl), palSorts_length]) (pow_zero _))]

/-! ### Cups, caps and duals -/

/-- The cup of a palette is the cup literal of its colour word. -/
theorem cupT_eq_cupL {Col : Type} [DecidableEq Col] (P : PalData Col) (b : Bool) : cupT P b = cupL (cw P b) := by
  funext y x
  rcases y with _ | ⟨c, _ | ⟨d, _ | _⟩⟩ <;> rfl

/-- **The coordinate dual of the carrier**: self-dual with the coordinate cup of `A` in the palette. -/
def ordDuAt (c : SheetCode) [NeZero (nCls c)] (P : PalData (ordColAt pf c)) :
    LetterDuals (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))) where
  dual := id
  cup _ := ofFMOn (flat (C := ordColAt pf c) 2 0 (cupL (cw P false)))
  cap _ := ofFMOn (fadj (qRAt pf c ^ 2) (qRAt pf c ^ 0) (flat (C := ordColAt pf c) 2 0 (cupL (cw P false))))
  snake y := snake_cupFlat y rfl (cw P false) fun _ => by simp [cw]

/-- `ordDuAt` at the period of the procedure. -/
abbrev ordDu := @ordDuAt codePeriod

section Rows

variable {c : SheetCode} [NeZero (nCls c)] {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData}
  {lay : RowsLayout} {L : List ℝ} {xA : s.Sym ⊕ s.Rem}

local notation "Pr" => ordRepAt pf c (envOf L)

/-- **The cup of the layout is the cup of `A` in the palette.** -/
theorem ord_cupAt (hEx : s.Extra A) (hpal : palOK (ordPalAt pf c) s.view = true) (hLits : s.Lits L A)
    (hI : ∀ e ∈ ordIdsAt pf c s lay, e ∈ s.extra) :
    s.rows (cupA lay).1 = qRAt pf c ^ 2 ∧ s.cols (cupA lay).1 = 1 ∧
      s.mat A (cupA lay).1 = flat (C := ordColAt pf c) 2 0 (cupT Pr false) := by
  have hid : ([(0, (cupA lay).1, 0)], [(0, 12, 0)]) ∈ s.extra := hI _ (by simp [ordIdsAt])
  have hk : 12 < 2 * (ordLAt pf c + 8) := by omega
  obtain ⟨hr', hc', hm'⟩ := pal_matAt pf (c := c) hpal hLits hk
  obtain ⟨e1, e2, e3⟩ := extra_of_ev hEx hid (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) _ 0)
    (ev_mat _ 0)
  dsimp only at e1 e2 e3
  have hlen : lenI 12 = 2 := rfl
  have hg : genOf (12 / 2) = .id false := rfl
  have hadj : decide (12 % 2 = 1) = false := rfl
  refine ⟨e1.trans (hr'.trans (by rw [hlen])), e2.trans hc', ?_⟩
  rw [mat_eq_fbox (k := (cupA lay).1) rfl rfl, e3, e1, e2, ← mat_eq_fbox rfl rfl, hm', hlen, hg, hadj,
    sigmaA_id]
  rfl

/-- **The encoded cup of `A` is a physical literal**: the cup of `A` at the cup of the layout. -/
theorem ord_hcupAAt (hT : OrdTypedPAt pf c s lay) (hxA : mcode xA = codeA lay) {J Jp : FM}
    (hcup : s.mat A (cupA lay).1 = flat (C := ordColAt pf c) 2 0 (cupT Pr false)) :
    LitGen (sz1 (qRAt pf c)) (PhysBase A lay (sz1 (qRAt pf c)) (ordPhi xA)) .empty (carW (wT sortL [false, false]))
      (carEnc (qRAt pf c) J Jp .empty (wT sortL [false, false]) (flat (C := ordColAt pf c) 2 0 (cupT Pr false))) := by
  obtain ⟨g, hg, hg1, hg2, hg3⟩ := hT.cupImg
  rw [carEnc_AA ((boxed_flat 2 0 _).mono rfl (pow_zero _))]
  refine LitGen.base ⟨g, hg, Or.inl ⟨by simp [wlistL, hg2], ?_, ?_⟩⟩
  · rw [hg3, wlistL_carW_wT]; simp [ordPhi, hxA]
  · rw [hg1, hcup]
    exact (fbox_of_boxed ((boxed_flat _ _ _).mono (by show qRAt pf c ^ 2 = qRAt pf c * (qRAt pf c * 1); ring)
      (pow_zero _))).symm

/-- **`J J⁺` is a physical literal** at `pSlot`. -/
theorem ord_hPAt (hT : OrdTypedPAt pf c s lay) (hxA : mcode xA = codeA lay) {PJ : FM}
    (hp : s.rows (pSlotAt pf c) = qRAt pf c * qRAt pf c ∧ s.cols (pSlotAt pf c) = qRAt pf c * qRAt pf c ∧ s.mat A (pSlotAt pf c) = PJ) :
    LitGen (sz1 (qRAt pf c)) (PhysBase A lay (sz1 (qRAt pf c)) (ordPhi xA)) (carW (.letter (.inl true)))
      (carW (.letter (.inl true))) PJ := by
  obtain ⟨g, hg, hg1, hg2, hg3⟩ := hT.pImg
  refine LitGen.base ⟨g, hg, Or.inl ⟨?_, ?_, ?_⟩⟩
  · rw [hg2]; simp [carW, wlistL, ordPhi, hxA]
  · rw [hg3]; simp [carW, wlistL, ordPhi, hxA]
  · rw [hg1, ← hp.2.2]
    exact (fbox_of_boxed ((boxed_mat _).mono hp.1 hp.2.1)).symm

/-- **The cap of the carrier is a physical literal.** -/
theorem ord_hcapAt (hT : OrdTypedPAt pf c s lay) (hxA : mcode xA = codeA lay)
    (hcup : s.mat A (cupA lay).1 = flat (C := ordColAt pf c) 2 0 (cupT Pr false)) (y : Unit ⊕ Empty) :
    LPh (sz1 (qRAt pf c)) (PhysBase A lay (sz1 (qRAt pf c)) (ordPhi xA)) (U := .tensor (.letter y) (.letter y))
      (V := .empty) ((ordDuAt pf c Pr).cap y) := by
  rcases y with ⟨⟩ | e
  · obtain ⟨g, hg, hg1, hg2, hg3⟩ := hT.cupImg
    refine LitGen.base ⟨g, hg, Or.inr ⟨by simp [wlistL, hg2], ?_, ?_⟩⟩
    · rw [hg3]; simp [wlistL, ordPhi, hxA]
    · show toFM (ofFMOn _ : real (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c)))
          (.tensor (.letter (.inl ())) (.letter (.inl ()))) ⟶ real (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))) .empty) = _
      rw [toFM_ofFMOn, osize_real, osize_real, hg1, hcup, cupT_eq_cupL]
      simp only [SymPlGH.Decision.Diagram.wsize]
      rw [fbox_of_boxed ((boxed_fadj _ _ _).mono (pow_zero _) (by ring)),
        fbox_of_boxed ((boxed_flat _ _ _).mono (by ring) (pow_zero _))]
      congr 1; simp [sz1, sq]
  · exact e.elim

end Rows

section Rows2

variable {c : SheetCode} [NeZero (nCls c)] {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData}
  {lay : RowsLayout} {L : List ℝ} {xA : s.Sym ⊕ s.Rem}

local notation "Pr" => ordRepAt pf c (envOf L)
local notation "Lt" => letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))
local notation "Ph" => LPh (sz1 (qRAt pf c)) (PhysBase A lay (sz1 (qRAt pf c)) (ordPhi xA))
local notation "Tw" => leafWord (ordPhi xA) (lay := lay)
local notation "Uw" => leafMap (ordPhi xA) A (sz1 (qRAt pf c))

/-- **The empty row** (for Theorem 43.4): the empty state lies in the row span. -/
theorem ord_emptyAt (hC : RowCert M Dt lay (ordPhi xA) (sz1 (qRAt pf c))) (hT : OrdTypedPAt pf c s lay) :
    𝟙 (𝟙_ _) ∈ RowSpan Ph Tw Uw .empty := by
  obtain ⟨r, hr, hr1⟩ := hasRow_spec hT.hasE
  refine row_mem hC hr (fun t ht => ?_) ?_
  · obtain ⟨y, hy, hyt, g, hg, h1, h2, hW⟩ := rowsTyped_spec hT.rowsE hr hr1 t ht
    exact ⟨y, hy, hyt, g, hg, h1, h2, by rw [← hW]; rfl⟩
  · rw [hr1, toFM_id, osize_unit]
    exact ev_id 1 0

/-- **The join rows** (for Theorem 43.4): the join of two leaves lies in the row span. -/
theorem ord_joinAt (hC : RowCert M Dt lay (ordPhi xA) (sz1 (qRAt pf c))) (hT : OrdTypedPAt pf c s lay)
    (hro : rowsOK lay = true) (b d : LeafIdx lay) :
    (λ_ (𝟙_ _)).inv ≫ (Uw b ⊗ₘ Uw d) ∈ RowSpan Ph Tw Uw (.tensor (Tw b) (Tw d)) := by
  have hb : b.1.1 ∈ lay.leafSlots := List.mem_map.2 ⟨b.1, b.2, rfl⟩
  have hd : d.1.1 ∈ lay.leafSlots := List.mem_map.2 ⟨d.1, d.2, rfl⟩
  obtain ⟨r, hr, hr1⟩ := hasRow_spec ((rowsOK_spec hro).1 _ hb _ hd)
  refine row_mem hC hr (fun t ht => ?_) ?_
  · obtain ⟨y, hy, hyt, g, hg, h1, h2, hW⟩ := rowsTyped_spec (hT.rowsJ _ hb _ hd) hr hr1 t ht
    refine ⟨y, hy, hyt, g, hg, h1, h2, ?_⟩
    rw [← hW, hT.leafUniq _ b.2, hT.leafUniq _ d.2]
    simp only [wlistL, leafWord, wlistL_canonL, List.map_append]
    rw [litList_spec _ (hC.leafCodes _ b.2), litList_spec _ (hC.leafCodes _ d.2)]
  · rw [hr1]
    refine ev_congr (ev_kron (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) b.1.1 0)
      (ev_mat d.1.1 0) 0 0) ?_
    rw [toFM_comp, toFM_tensorHom, toFM_leftUnitor_inv, toFM_leafMap hC, toFM_leafMap hC, hC.leafCols _ b.2,
      hC.leafCols _ d.2, ← wsize_leafWord hC b, ← wsize_leafWord hC d]
    simp only [osize_real, osize_unit, osize_tensor, Nat.mul_one, SymPlGH.Decision.Diagram.wsize]
    rw [fmul_fid_right]
    exact (boxed_fkron _ _ _ _ _ _).mono rfl (Nat.one_mul 1)

/-- **The bend rows** (for Theorem 43.4): the bend of a leaf at the coordinate cup of the carrier lies in the row
span. -/
theorem ord_bendAt (hC : RowCert M Dt lay (ordPhi xA) (sz1 (qRAt pf c))) (hT : OrdTypedPAt pf c s lay)
    (hro : rowsOK lay = true) (hxA : mcode xA = codeA lay)
    (hcup : s.rows (cupA lay).1 = qRAt pf c ^ 2 ∧ s.cols (cupA lay).1 = 1 ∧
      s.mat A (cupA lay).1 = flat (C := ordColAt pf c) 2 0 (cupT Pr false))
    (y : Unit ⊕ Empty) (a : LeafIdx lay) :
    (ordDuAt pf c Pr).cup y ≫ Lt y ◁ ((λ_ (Lt ((ordDuAt pf c Pr).dual y))).inv ≫ Uw a ▷ Lt ((ordDuAt pf c Pr).dual y)) ∈
      RowSpan Ph Tw Uw (.tensor (.letter y) (.tensor (Tw a) (.letter ((ordDuAt pf c Pr).dual y)))) := by
  rcases y with ⟨⟩ | e
  swap; · exact e.elim
  have ha : a.1.1 ∈ lay.leafSlots := List.mem_map.2 ⟨a.1, a.2, rfl⟩
  have he := cupA_mem hT.cupsLen
  obtain ⟨r, hr, hr1⟩ := hasRow_spec ((rowsOK_spec hro).2 _ he _ ha)
  refine row_mem hC hr (fun t ht => ?_) ?_
  · obtain ⟨y, hy, hyt, g, hg, h1, h2, hW⟩ := rowsTyped_spec (hT.rowsB _ ha) hr hr1 t ht
    refine ⟨y, hy, hyt, g, hg, h1, h2, ?_⟩
    rw [← hW, hT.leafUniq _ a.2]
    simp only [ordDuAt, id, wlistL, leafWord, wlistL_canonL, List.map_append]
    rw [litList_spec _ (hC.leafCodes _ a.2)]
    simp [ordPhi_code hxA]
  · obtain ⟨hcr, hcc, hcm⟩ := hcup
    have hsz := hT.cupsSz _ he
    have hd : (cupA lay).2.1 = qRAt pf c := by
      rw [show (cupA lay).2.1 = ((cupA lay).2).1 from rfl, hsz]; exact qOf_eqAt pf c
    have hd' : (cupA lay).2.2 = qRAt pf c := by
      rw [show (cupA lay).2.2 = ((cupA lay).2).2 from rfl, hsz]; exact qOf_eqAt pf c
    rw [hr1, hd, hd']
    have K1 := ev_kron (ev_id (mat := s.mat A) (rows := s.rows) (cols := s.cols) (qRAt pf c) 0) (ev_mat a.1.1 0) 0 0
    have K2 := ev_kron K1 (ev_id (mat := s.mat A) (rows := s.rows) (cols := s.cols) (qRAt pf c) 0) 0 0
    rw [hC.leafCols _ a.2, ← wsize_leafWord hC a] at K2
    have Mx := ev_mul K2 (ev_sizes (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) (cupA lay).1 0)
      (by rw [hcr]; ring) hcc) 0 0
    refine ev_congr Mx ?_
    have hos : osize (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c)) (Sum.inl ())) = qRAt pf c := rfl
    simp only [ordDuAt, id, toFM_comp, toFM_whiskerLeft, toFM_whiskerRight, toFM_leftUnitor_inv, toFM_ofFMOn,
      toFM_leafMap hC, osize_real, osize_unit, osize_tensor, hos]
    set w := SymPlGH.Decision.Diagram.wsize (sz1 (qRAt pf c)) (leafWord (ordPhi xA) a) with hw
    rw [fmul_fid_right' (Nat.one_mul (qRAt pf c)) rfl ((boxed_fkron _ _ _ _ _ _).mono rfl (Nat.one_mul (qRAt pf c))),
      fkron_assoc' rfl (Nat.one_mul (qRAt pf c)).symm, hcm, cupT_eq_cupL,
      fbox_of_boxed ((boxed_flat _ _ _).mono (by ring) (pow_zero _))]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp only [SymPlGH.Decision.Diagram.wsize]; ring
    · exact fmul_congr_size (by ring) (by ring) rfl

/-- The palette slot of a generator lists its primitive state, the weights at their degree modulo `l`. -/
theorem gen_slotAt {Col : Type} [DecidableEq Col] (c : SheetCode) (P : PalData Col)
    (hw : ∀ n, P.w n = P.w (n % ordLAt pf c)) (g : Gen) (adj : Bool) :
    sigmaA P (genOf (slotOf (ordLAt pf c) g adj / 2)) adj = sigmaA P g adj ∧
      ((genOf (slotOf (ordLAt pf c) g adj / 2)).srcA adj).reverse ++ (genOf (slotOf (ordLAt pf c) g adj / 2)).tgtA adj =
        (g.srcA adj).reverse ++ g.tgtA adj := by
  rw [slotOf_div, genOf_genNum]
  cases g with
  | wt n =>
    refine ⟨(sigmaA_wt_modAt pf c P n (hw n) adj).symm, ?_⟩
    simp [Gen.srcA, Gen.tgtA, Gen.src, Gen.tgt, ← par_mod_ordLAt pf c n]
  | _ => exact ⟨rfl, rfl⟩

/-- **The leaf rows** (for Theorem 43.4): every encoded primitive state of the palette lies in the row span. -/
theorem ord_leafAt (hC : RowCert M Dt lay (ordPhi xA) (sz1 (qRAt pf c))) (hT : OrdTypedPAt pf c s lay) (hEx : s.Extra A)
    (hpal : palOK (ordPalAt pf c) s.view = true) (hLits : s.Lits L A) (hI : ∀ e ∈ ordIdsAt pf c s lay, e ∈ s.extra)
    (hxA : mcode xA = codeA lay) (Jp : FM) (hw : ∀ n, (Pr).w n = (Pr).w (n % ordLAt pf c)) :
    ∀ X, ∀ σ ∈ primsOn (sz1 (qRAt pf c)) (primEnc Pr (s.mat A (jSlotAt pf c)) Jp) X, σ ∈ RowSpan Ph Tw Uw X := by
  intro X σ hσ
  obtain ⟨W₂, rfl, σ₂, ⟨g, adj, rfl, rfl⟩, hσv⟩ := hσ
  have hk := slotOf_ltAt pf c g adj
  have hadjk := slotOf_mod (ordLAt pf c) g adj
  obtain ⟨hsig, hsorts⟩ := gen_slotAt pf c _ hw g adj
  have hps : palSorts (slotOf (ordLAt pf c) g adj) = (g.srcA adj).reverse ++ g.tgtA adj := by
    rw [palSorts, srcSA_eq, tgtSA_eq, hadjk, hsorts]
  have hlen : lenI (slotOf (ordLAt pf c) g adj) = (g.srcA adj).length + (g.tgtA adj).length := by
    rw [← palSorts_length, hps, List.length_append, List.length_reverse]
  obtain ⟨r, hr, hr1⟩ := hasRow_spec (hT.hasP _ hk)
  refine row_mem hC hr (fun t ht => ?_) ?_
  · obtain ⟨y, hy, hyt, g', hg', h1, h2, hW⟩ := rowsTyped_spec (hT.rowsP _ hk) hr hr1 t ht
    refine ⟨y, hy, hyt, g', hg', h1, h2, ?_⟩
    rw [← hW, wlistL_carW_wT, palCodes, hps]
    exact map_carW_codes hxA _
  · rw [hr1]
    obtain ⟨he1, he2, he3⟩ := encSlot_matAt pf hEx hpal hLits hI hk Jp
    have hflat : flat (C := ordColAt pf c) ((g.srcA adj).length + (g.tgtA adj).length) 0
        (fun ys _ => sigmaA Pr g adj ys []) =
        flat (C := ordColAt pf c) ((g.srcA adj).length + (g.tgtA adj).length) 0 (sigmaA Pr g adj) :=
      flat_congr fun y x _ hx => by rw [List.length_eq_zero_iff.1 hx]
    refine ev_congr (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) _ 0) ?_
    rw [he1, he2, he3, hσv, hps, hadjk, hsig, hlen, hflat]

/-- **The row of the self-pairing of `X`** (for Theorem 43.4): the self-pairing of `X` bent through the carrier, from
the encoded cup of `X`, lies in the row span. -/
theorem ord_capXAt (hC : RowCert M Dt lay (ordPhi xA) (sz1 (qRAt pf c))) (hT : OrdTypedPAt pf c s lay) (hEx : s.Extra A)
    (hpal : palOK (ordPalAt pf c) s.view = true) (hLits : s.Lits L A) (hI : ∀ e ∈ ordIdsAt pf c s lay, e ∈ s.extra)
    (hxA : mcode xA = codeA lay)
    (hcup : s.rows (cupA lay).1 = qRAt pf c ^ 2 ∧ s.cols (cupA lay).1 = 1 ∧
      s.mat A (cupA lay).1 = flat (C := ordColAt pf c) 2 0 (cupT Pr false)) :
    (ofFMOn (capXVal (Col := ordColAt pf c) (s.mat A (encSlotAt pf c 14))) :
      𝟙_ (Obj (fullOn (Unit ⊕ Empty) (sz1 (qRAt pf c)))) ⟶ real Lt carXX) ∈ RowSpan Ph Tw Uw carXX := by
  obtain ⟨r, hr, hr1⟩ := hasRow_spec hT.hasX
  have hb : Boxed (osize (real Lt carXX)) (osize (𝟙_ (Obj (fullOn (Unit ⊕ Empty) (sz1 (qRAt pf c))))))
      (capXVal (Col := ordColAt pf c) (s.mat A (encSlotAt pf c 14))) := by
    rw [osize_real, osize_unit, wsize_carXX]
    exact boxed_capXVal _
  refine row_mem hC hr (fun t ht => ?_) ?_
  · obtain ⟨y, hy, hyt, g, hg, h1, h2, hW⟩ := rowsTyped_spec hT.rowsX hr hr1 t ht
    refine ⟨y, hy, hyt, g, hg, h1, h2, ?_⟩
    rw [← hW]
    simp [carXX, wT, wlistL, ordPhi_code hxA]
  · rw [hr1, toFM_ofFMOn_of_boxed hb, wsize_carXX]
    obtain ⟨he1, he2, -⟩ := encSlot_matAt pf hEx hpal hLits hI (show 14 < 2 * (ordLAt pf c + 8) by omega) 0
    have hcu : flat (C := ordColAt pf c) 2 0 (cupT Pr false) =
        flat (C := ordColAt pf c) (1 + 0 + 1) 0 fun y _ => pairD (fun _ : ordColAt pf c => (1 : ℂ)) y :=
      flat_congr fun y x hy _ => by
        match y, hy with
        | [a, b], _ => simp [cupT, pairD, cw]
    have E := ev_capXLhsAt pf (mat := s.mat A) (rows := s.rows) (cols := s.cols) (c := c) (k := (cupA lay).1)
      (cu := flat (C := ordColAt pf c) (1 + 0 + 1) 0 fun y _ => pairD (fun _ : ordColAt pf c => (1 : ℂ)) y)
      (w := s.mat A (encSlotAt pf c 14))
      ⟨by rw [hcup.1, ← qOf_eqAt], by rw [hcup.2.1, pow_zero], by rw [hcup.2.2, hcu]⟩
      ⟨by rw [he1, qOf_eqAt]; exact wsize_carW_XX (Col := ordColAt pf c), by rw [he2, pow_zero], rfl⟩
    rw [qOf_eqAt, capXRow_eq] at E
    exact ev_sizes E (by rw [Nat.add_zero]) (pow_zero _)

end Rows2

/-- **The span of the listed terms at the tested words of passing ordinary certificates**
(Lemmas 43.1 and 43.2): at every passing certificate, `RowsHS` for its layout and its tested span. -/
def OrdRowsHSAt (hmore : Computable fun x : SheetCode × Shape × RowsLayout => ordMoreAt pf x.1 x.2.1 x.2.2) : Prop :=
  ∀ (q : ℕ) (P : SymPlGH.GHStatement.Presentation q) (c : SheetCode) (s : Shape) (L : List ℝ)
    (A : ℕ → FM) (M : Model s A) (Dt : M.WData),
    Denotes c (.ordinary P) → (EdgeProblem.ordinary P).IsSheet → Described c (.ordinary P) L →
    rowsValid (ordDataAt pf (ordMoreAt pf) hmore) c s = true → s.Lits L A → s.Extra A → s.ActionChecks A →
    s.SymChecks A → Dt.Matches → M.ListedChecksAt Dt → ∀ lay : RowsLayout, s.layout RowsLayout = some lay →
    RowsHS M Dt lay (testSpan M (rowsTests (ordDataAt pf (ordMoreAt pf) hmore) c s))

/-- `OrdRowsHSAt` at the period of the procedure. -/
abbrev OrdRowsHS := @OrdRowsHSAt codePeriod

/-- **The row data of passing ordinary certificates** (Theorem 43.4) from the span of the listed
terms at the tested words. -/
theorem ordCertRowsAt (hmore : Computable fun x : SheetCode × Shape × RowsLayout => ordMoreAt pf x.1 x.2.1 x.2.2)
    (hHS : OrdRowsHSAt pf hmore) : OrdCertRowsAt pf (ordMoreAt pf) hmore := by
  intro q P c s L A M Dt hd hS hD hv hLits hExtra hAct hSym hDt hck _
  classical
  obtain ⟨lay, hlay, hva⟩ : ∃ lay, s.layout RowsLayout = some lay ∧
      rowsValidAt (ordDataAt pf (ordMoreAt pf) hmore) c s lay = true := by
    unfold rowsValid at hv
    rcases h : s.layout RowsLayout with _ | lay
    · rw [h] at hv; simp at hv
    · rw [h] at hv; exact ⟨lay, rfl, hv⟩
  simp only [rowsValidAt, layoutOK, rowsCore, Bool.and_eq_true, List.all_eq_true] at hva
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpal, -⟩, hro⟩, -⟩, -⟩, hreq⟩, hbas⟩, henc⟩, -⟩, hmoreall⟩ := hva
  have hmem : ∀ e ∈ ordMoreAt pf c s lay, e ∈ s.extra := fun e he => mem_of_memE (hmoreall e he)
  by_cases ht : ordTypedAt pf c s lay = true
  swap
  · exact (not_bad hExtra (hmem _ (by simp [ordMoreAt, ht]))).elim
  have hT := ordTyped_specAt pf ht
  have hI : ∀ e ∈ ordIdsAt pf c s lay, e ∈ s.extra := fun e he =>
    hmem e (by simp only [ordMoreAt, ht, ↓reduceIte]; exact he)
  obtain ⟨xA, hxA⟩ := exists_mcode hT.a0 hT.aL
  have hC : RowCert M Dt lay (ordPhi xA) (sz1 (qRAt pf c)) :=
    ord_row_certAt pf hExtra hDt hck hLits (fun e he => mem_of_memE (hreq e he)) (fun e he => mem_of_memE (henc e he))
      hbas hI hT hxA
  -- the lift
  have Lf := Classical.choice hS
  obtain ⟨-, hr, hc, L', hL', he'⟩ := id hd
  change c.rows = q at hr
  change c.cols = q at hc
  have he : ∀ x y : Fin q, NumC.Good (envOf L') (c.entry x y) ∧
      P.field.complexEmbedding (P.interaction.table x y) = NumC.val (envOf L') (c.entry x y) :=
    fun x y => he' x y
  have hq : 0 < q := by
    obtain ⟨x, -⟩ := SymPlGH.Decision.Branch.exists_row Lf.toPeriodicLift ⟨0, Lf.order_pos⟩
    exact lt_of_le_of_lt (Nat.zero_le _) x.isLt
  have hag : ∀ x z : Fin q, NumC.Good (envOf L) (c.entry x z) ∧ NumC.Good (envOf L') (c.entry x z) ∧
      NumC.val (envOf L) (c.entry x z) = NumC.val (envOf L') (c.entry x z) ∧
      NumC.val (envOf L) (c.entry x z) ≠ 0 := by
    intro x z
    have h1 := hD.2 x z
    have h2 := he x z
    refine ⟨h1.1, h2.1, h1.2.symm.trans h2.2, ?_⟩
    rw [← h1.2]
    exact D_ne Lf.toPeriodicLift x z
  have hvd := valData_agree hr hag (hr ▸ hq)
  have hw : ∀ n, (ordRepAt pf c (envOf L)).w n = (ordRepAt pf c (envOf L)).w (n % ordLAt pf c) := by
    intro n
    show (repData fun t : Fin (ordDegAt pf c) => valData c (envOf L) (ordExpAt pf c t)).w n =
      (repData fun t : Fin (ordDegAt pf c) => valData c (envOf L) (ordExpAt pf c t)).w (n % ordLAt pf c)
    rw [hvd]
    exact repData_w_modAt pf Lf.toPeriodicLift hL' hr hc he Lf.class_eq.symm Lf.phase_eq.symm
      (fun t : Fin (ordDegAt pf c) => ordExpAt pf c t) n
  -- the encoding `J`
  obtain ⟨hjr, hjc, hiso⟩ := ordJ_isoAt pf hExtra hI
  obtain ⟨v, hv0, hkv⟩ := ordJ_real (qOf_posAt pf c) hiso
  obtain ⟨hpr, hpc, hpm⟩ := ord_pSlotAt pf hExtra hI
  rw [qOf_eqAt] at hjr hjc hiso hpr hpc hpm
  have hJ : Boxed (qRAt pf c * qRAt pf c) (qRAt pf c) (s.mat A (jSlotAt pf c)) := (boxed_mat _).mono hjr hjc
  have hJpb : Boxed (qRAt pf c) (qRAt pf c * qRAt pf c) ((v : ℂ) • fadj (qRAt pf c * qRAt pf c) (qRAt pf c) (s.mat A (jSlotAt pf c))) :=
    (boxed_fadj _ _ _).smul _
  have hpj : fmul (qRAt pf c) (qRAt pf c * qRAt pf c) (qRAt pf c) ((v : ℂ) • fadj (qRAt pf c * qRAt pf c) (qRAt pf c) (s.mat A (jSlotAt pf c)))
      (s.mat A (jSlotAt pf c)) = fid (qRAt pf c) := by
    rw [fmul_smul_left, ← hkv]; exact hiso
  have hP : s.rows (pSlotAt pf c) = qRAt pf c * qRAt pf c ∧ s.cols (pSlotAt pf c) = qRAt pf c * qRAt pf c ∧
      s.mat A (pSlotAt pf c) = fmul (qRAt pf c * qRAt pf c) (qRAt pf c) (qRAt pf c * qRAt pf c) (s.mat A (jSlotAt pf c))
        ((v : ℂ) • fadj (qRAt pf c * qRAt pf c) (qRAt pf c) (s.mat A (jSlotAt pf c))) := by
    refine ⟨hpr, hpc, ?_⟩
    rw [fmul_smul_right, ← hkv]; exact hpm
  have hcup := ord_cupAt pf (L := L) hExtra hpal hLits hI
  have hX : s.mat A (encSlotAt pf c 14) = carEnc (qRAt pf c) (s.mat A (jSlotAt pf c))
      ((v : ℂ) • fadj (qRAt pf c * qRAt pf c) (qRAt pf c) (s.mat A (jSlotAt pf c))) .empty (wT sortL [true, true])
        (flat (C := ordColAt pf c) 2 0 (cupT (ordRepAt pf c (envOf L)) true)) := by
    have h14 := (encSlot_matAt pf hExtra hpal hLits hI (show 14 < 2 * (ordLAt pf c + 8) by omega)
      ((v : ℂ) • fadj (qRAt pf c * qRAt pf c) (qRAt pf c) (s.mat A (jSlotAt pf c)))).2.2
    rw [show palSorts 14 = [true, true] from rfl, show lenI 14 = 2 from rfl,
      show genOf (14 / 2) = .id true from rfl, show decide (14 % 2 = 1) = false from rfl, sigmaA_id] at h14
    exact h14
  -- the row of the bent self-pairing of `X`
  have hcapX := ord_capXAt pf hC hT hExtra hpal hLits hI hxA hcup
  rw [hX] at hcapX
  exact ⟨s.mat A (jSlotAt pf c), (v : ℂ) • fadj (qRAt pf c * qRAt pf c) (qRAt pf c) (s.mat A (jSlotAt pf c)), v, hv0, hJ, hJpb, rfl, hpj,
    PhysBase A lay (sz1 (qRAt pf c)) (ordPhi xA), physBase_boxed A lay _ _,
    ord_hcupAAt pf hT hxA hcup.2.2, ord_hPAt pf hT hxA hP, LeafIdx lay, leafWord (ordPhi xA),
    leafMap (ordPhi xA) A (sz1 (qRAt pf c)), ordDuAt pf c (ordRepAt pf c (envOf L)),
    ord_hcapAt pf hT hxA hcup.2.2, ord_emptyAt pf hC hT, ord_leafAt pf hC hT hExtra hpal hLits hI hxA _ hw, hcapX,
    ord_joinAt pf hC hT hro, ord_bendAt pf hC hT hro hxA hcup,
    cert_dec hC (w₀ := [carL, carL]) (by simp [ordPhi_code hxA, hT.tested])
      (W₀ := carW (wT sortL [false, false])) rfl _
      (hHS q P c s L A M Dt hd hS hD hv hLits hExtra hAct hSym hDt hck lay hlay)⟩

/-- **Soundness of the ordinary branch with a nonzero odd moment** (Theorem 43.4), from the span of
the listed terms at the tested words of passing certificates. -/
theorem ordOdd_branchSound_of_HSAt
    (hmore : Computable fun x : SheetCode × Shape × RowsLayout => ordMoreAt pf x.1 x.2.1 x.2.2)
    (spec : Branch → BranchSpec) (hspec : spec .ordinaryOdd = rowsSpec (ordDataAt pf (ordMoreAt pf) hmore))
    (hHS : OrdRowsHSAt pf hmore) : BranchSound SymPlGH.Decision.Branch.branchOf spec .ordinaryOdd :=
  ordOdd_branchSound_of_rowsAt pf (ordMoreAt pf) hmore spec hspec (ordCertRowsAt pf hmore hHS)

end SymPlGH.Decision.Compile.Bal.OrdPal
