module

public import SymPlGH.Paper.Walk.Lemma
public import SymPlGH.Paper.ThreadStep.Pairing
public import SymPlGH.Hardness.Sorted.AtomCompile
public import SymPlGH.Hardness.Sorted.ThreadRecord

/-!
# The walk gives a thread history; the couplings are carried along (Lemma 29.4(iii))

* `Part.withFld`, `step_withFld`: the parts of a network with the fields of the trunks replaced;
  a step of a network stays a step.
* `History.ofSteps`: a history from the networks and the steps.
* `pairVal_eq_of_conn_new`: along the comparisons of a network, the values `R̃` of the pairs are
  equal as soon as the vertex functions of the new column vertices (the empty parts) are not
  zero.
* `History.summand_coupling`: **Lemma 29.4(iii)** on a history: if no inserted equality `E_bl`
  between `r_n` and `a_n` vanishes and the sum over its class of the product of the edges of
  every new column vertex is not zero, then each `r_n` has the summand of `a_n`, and
  `κ^{δ_0} = κ^{δ_n}` with `δ_n = s(r_n) + s(a_n)`.
* `TieInv`: along the walk, one row vertex for each row number, and the inserted equalities at
  the rows join `r_k` (row `base + k`) to `a_k`.
* `walk_history`: **the walk gives a history**: at the end of the walk of a gadget the networks
  of its steps form a thread history whose first network is the gadget (one trunk for each column
  vertex), whose last network is the threaded gadget (one part for each column vertex, with the
  edges of the vertex), whose thread rows are the new rows and whose hubs `a_n` are the rows to
  which they are attached by the inserted equalities.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.ThreadWalkHistory

open SymPlGH.Source SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Channel
open SymPlGH.Hardness.Sorted.Thread SymPlGH.Paper.ThreadStep
open scoped ComplexConjugate BigOperators

/-! ### Networks with other fields -/

section Fields

variable {ι ι' κ : Type}

/-- The part with the field of a trunk of the column `col` replaced by `F col`. -/
def Part.withFld (F : κ → ι → ℂ) : Part ι' κ → Part ι κ
  | .trunk col _ es => .trunk col (F col) es
  | .empty col fz e₁ e₂ e₃ e₄ => .empty col fz e₁ e₂ e₃ e₄

theorem hasPair_withFld (F : κ → ι → ℂ) {p : Part ι' κ} {o₁ o₂ f t : Edge}
    (h : HasPair p o₁ o₂ f t) : HasPair (Part.withFld F p) o₁ o₂ f t := by
  obtain ⟨col, h | h | h | h⟩ := h <;> subst h
  · exact ⟨col, .inl rfl⟩
  · exact ⟨col, .inr (.inl rfl)⟩
  · exact ⟨col, .inr (.inr (.inl rfl))⟩
  · exact ⟨col, .inr (.inr (.inr rfl))⟩

/-- A step of a network is a step of the network with other fields. -/
theorem step_withFld (F : κ → ι → ℂ) {N N' : List (Part ι' κ)} {f t : Edge} {r r' : ℕ}
    (h : Step N N' f t r r') :
    Step (N.map (Part.withFld F)) (N'.map (Part.withFld F)) f t r r' := by
  cases h with
  | trunk hN hf ht =>
    rename_i rest col fld es
    have hN' : (N.map (Part.withFld F)).Perm
        (.trunk col (F col) es :: rest.map (Part.withFld F)) := by
      simpa [Part.withFld] using hN.map (Part.withFld F)
    simpa [Part.withFld] using Step.trunk (r := r) (r' := r') hN' hf ht
  | empty hN hp hcol =>
    rename_i rest p col o₁ o₂
    have hN' : (N.map (Part.withFld F)).Perm (Part.withFld F p :: rest.map (Part.withFld F)) := by
      simpa using hN.map (Part.withFld F)
    have hcol' : ∃ fz e₁ e₂ e₃ e₄, Part.withFld F p = .empty col fz e₁ e₂ e₃ e₄ := by
      obtain ⟨fz, e₁, e₂, e₃, e₄, rfl⟩ := hcol
      exact ⟨fz, e₁, e₂, e₃, e₄, rfl⟩
    simpa [Part.withFld] using Step.empty (r := r) (r' := r') hN' (hasPair_withFld F hp) hcol'

theorem partEdges_withFld (F : κ → ι → ℂ) (p : Part ι' κ) :
    ThreadParts.partEdges (Part.withFld F p) = ThreadParts.partEdges p := by
  cases p <;> rfl

theorem partCol_withFld (F : κ → ι → ℂ) (p : Part ι' κ) :
    ThreadParts.partCol (Part.withFld F p) = ThreadParts.partCol p := by
  cases p <;> rfl

theorem withFld_empty_iff (F : κ → ι → ℂ) (p : Part ι' κ) :
    (∃ col fz e₁ e₂ e₃ e₄, Part.withFld F p = .empty col fz e₁ e₂ e₃ e₄) ↔
      ∃ col fz e₁ e₂ e₃ e₄, p = .empty col fz e₁ e₂ e₃ e₄ := by
  cases p with
  | trunk col fld es => simp [Part.withFld]
  | empty col fz e₁ e₂ e₃ e₄ => simp [Part.withFld]

end Fields

/-! ### The couplings are carried along a history -/

section Couplings

variable {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} {R : RatioCube lab ρ K}

/-- A history from the networks of the stages, the steps between them and the hubs, with the
fields `F` at the trunks. -/
def History.ofSteps (R : RatioCube lab ρ K) {ι' : Type} (F : κ → ι → ℂ) {h base : ℕ}
    (N : ℕ → List (Part ι' κ)) (f t : ℕ → Edge)
    (hs : ∀ m < h, Step (N m) (N (m + 1)) (f (m + 1)) (t (m + 1)) (base + m) (base + m + 1))
    (hh : ∀ m, 1 ≤ m → m < h → (t (m + 1)).1 = (f m).1) : History κ R h base :=
  ⟨fun m => (N m).map (Part.withFld F), f, t, fun m hm => step_withFld F (hs m hm), hh⟩

/-- **The comparisons at the new column vertices**: along the comparisons of a network the
values `R̃` of the pairs are equal, as soon as the vertex function of every new column vertex
(every empty part) is not zero. -/
theorem pairVal_eq_of_conn_new {ℓ : ℕ → Lab k e} {cl : κ → R.J} {N : List (Part ι κ)}
    (hv : ∀ p ∈ N, (∃ col fz e₁ e₂ e₃ e₄, p = Part.empty col fz e₁ e₂ e₃ e₄) →
      partVal R ℓ cl p ≠ 0) {P Q : ℕ × ℕ} (h : Conn N P Q) :
    pairVal ρ ℓ P = pairVal ρ ℓ Q := by
  induction h with
  | rel P Q hPQ =>
    rcases hPQ with ⟨p, hp, hc⟩ | hsw
    · cases p with
      | trunk => exact hc.elim
      | empty col fz e₁ e₂ e₃ e₄ =>
        exact pairVal_eq_of_part (hv _ hp ⟨col, fz, e₁, e₂, e₃, e₄, rfl⟩) hc
    · rw [hsw]; exact cubeT_symm ρ _ _
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The sum over its class of the product of the four edges of a new column vertex is its
vertex function times the `U`-factors of its edges; if it is not zero, neither is the vertex
function. -/
theorem partVal_ne_zero_of_partK (L : ℕ → ι) (cl : κ → R.J) {col : κ} {fz : Bool}
    {e₁ e₂ e₃ e₄ : Edge} (h : partK R L cl (.empty col fz e₁ e₂ e₃ e₄) ≠ 0) :
    partVal R (lbl (lab := lab) L) cl (.empty col fz e₁ e₂ e₃ e₄) ≠ 0 := by
  intro h0
  apply h
  have := sum_kev_four R L (cl col) e₁ e₂ e₃ e₄
  simp only [partK]
  rw [this]
  simp only [partVal] at h0
  rw [h0, mul_zero]

/-- The inserted equality `E_bl` at two rows does not vanish exactly when the rows have the same
summand. -/
theorem blockTie_ne_zero_iff (L : ℕ → ι) (r r' : ℕ) :
    Pump.blockTie lab (L r) (L r') ≠ 0 ↔ summand (lab := lab) L r = summand (lab := lab) L r' := by
  unfold Pump.blockTie summand lbl
  split_ifs with h
  · simpa using h
  · simpa using h

theorem bitAdd_comm (s₁ s₂ : Fin e → Bool) : bitAdd s₁ s₂ = bitAdd s₂ s₁ := by
  funext t; simp [bitAdd, Bool.xor_comm]

/-- **Lemma 29.4(iii) on a history.** Fix the labels `L` of all rows and the classes `cl` of the
columns. If no inserted equality `E_bl` between the thread row `r_n = base + n` and the row
`a_n` to which it is attached (the hub) vanishes, and the sum over its class of the product of
the edges of every new column vertex is not zero, then each `r_n` has the summand of `a_n`, and
`κ^{δ_n} = κ^{δ_0}` for every `n`, with `δ_n = s(r_n) + s(a_n)`. -/
theorem History.summand_coupling {h base : ℕ} (H : History κ R h base) (L : ℕ → ι)
    (cl : κ → R.J)
    (hE : ∀ n ≤ h, Pump.blockTie lab (L (base + n)) (L (H.hub' n)) ≠ 0)
    (hv : ∀ p ∈ H.N h, (∃ col fz e₁ e₂ e₃ e₄, p = Part.empty col fz e₁ e₂ e₃ e₄) →
      partK R L cl p ≠ 0) :
    ∀ n ≤ h, summand (lab := lab) L (base + n) = summand (lab := lab) L (H.hub' n) ∧
      kappaPow ρ (bitAdd (bits (lab := lab) L (base + n)) (bits (lab := lab) L (H.hub' n))) =
        kappaPow ρ (bitAdd (bits (lab := lab) L base) (bits (lab := lab) L (H.hub' 0))) := by
  have hS : ∀ n ≤ h, summand (lab := lab) L (base + n) = summand (lab := lab) L (H.hub' n) :=
    fun n hn => (blockTie_ne_zero_iff L _ _).mp (hE n hn)
  intro n hn
  refine ⟨hS n hn, ?_⟩
  have hv' : ∀ p ∈ H.N h, (∃ col fz e₁ e₂ e₃ e₄, p = Part.empty col fz e₁ e₂ e₃ e₄) →
      partVal R (lbl (lab := lab) L) cl p ≠ 0 := by
    rintro p hp ⟨col, fz, e₁, e₂, e₃, e₄, rfl⟩
    exact partVal_ne_zero_of_partK L cl (hv _ hp ⟨col, fz, e₁, e₂, e₃, e₄, rfl⟩)
  have hpv := pairVal_eq_of_conn_new hv' (H.conn_chain n hn)
  have h0 := hS 0 (Nat.zero_le _)
  simp only [add_zero] at h0
  have hn' := hS n hn
  simp only [pairVal, cubeT] at hpv
  change (if summand (lab := lab) L (H.hub' 0) = summand (lab := lab) L base then _ else _) =
    (if summand (lab := lab) L (H.hub' n) = summand (lab := lab) L (base + n) then _ else _) at hpv
  rw [ite_eq_left h0.symm, ite_eq_left hn'.symm] at hpv
  have h' := Complex.ofReal_injective hpv
  rw [frameTable_eq_kappaPow, frameTable_eq_kappaPow] at h'
  change kappaPow ρ (bitAdd (bits (lab := lab) L (H.hub' 0)) (bits (lab := lab) L base)) =
    kappaPow ρ (bitAdd (bits (lab := lab) L (H.hub' n)) (bits (lab := lab) L (base + n))) at h'
  rw [bitAdd_comm (bits (lab := lab) L (base + n)), bitAdd_comm (bits (lab := lab) L base)]
  exact h'.symm

end Couplings

/-! ### The rows and the inserted equalities along the walk -/

section Ties

open SymPlGH.Hardness.Sorted.ThreadMap SymPlGH.Hardness.Sorted.ThreadWalk
  SymPlGH.Hardness.Sorted.ThreadParts SymPlGH.Hardness.Sorted.ThreadRun

variable {D : Type} [Fintype D] [DecidableEq D] {β : Type} [DecidableEq β] {ι κ : Type}

/-- **Rows and inserted equalities at the rows** along the walk: one row vertex for each row
number; the inserted equality of the thread row `r_k` (row `base + k`) ends at the hub of the
step `k + 1`, the row `a_k`; and these are all the inserted equalities at the rows. -/
structure TieInv (base : ℕ) (T : PermutationSystem D) (row : D → Bool) (vc : D → ℕ)
    (isK : D → Bool) (rowIdx : D → ℕ) (m : ℕ) (ts : ℕ → Edge) (tieD : ℕ → D) : Prop where
  rowInj : ∀ z z', row z = true → row z' = true → rowIdx z = rowIdx z' → vc z = vc z'
  tie_spec : ∀ k < m, isK (tieD k) = false ∧ row (tieD k) = true ∧ rowIdx (tieD k) = base + k ∧
    rowIdx (T.right (tieD k)) = (ts (k + 1)).1
  tieAll : ∀ z, isK z = false → row z = true → ∃ k < m, z = tieD k ∨ z = T.right (tieD k)

variable {base r0 rEnd : ℕ} {T : PermutationSystem D} {row : D → Bool} {o : D → β} {vc : D → ℕ}
  {nx : ℕ} {isK sg : D → Bool} {rowIdx : D → ℕ} {VL : List (D × Part ι κ)} {bm : Option D}
  {d w : D} {R : List D} {m : ℕ} {Hist : ℕ → List (Part ι κ)} {fs ts : ℕ → Edge}
  {tieD : ℕ → D}

/-- **A stage** keeps the rows and the inserted equalities at the rows. -/
theorem TieInv.stage (W : WInv base r0 rEnd T row o vc nx isK sg rowIdx VL bm d (w :: R) m Hist fs ts)
    (X : TieInv base T row vc isK rowIdx m ts tieD) :
    TieInv base (stage T d bm) (newRow row) (newVc T d bm vc nx) (newK isK)
      (newRowIdx d rowIdx (base + m) (base + m + 1)) (m + 1)
      (fun k => if k ≤ m then ts k else edgeOf T rowIdx sg (tOf T d))
      (fun k => if k < m then .inl (tieD k) else nd 3 true) := by
  have I := W.inv
  have P := W.parts
  have hrd : row d = true := I.rowL d (by simp)
  have hσd : rowIdx (T.left d) = rowIdx d := W.rconst d hrd
  have htd : (edgeOf T rowIdx sg (tOf T d)).1 = rowIdx d := by
    simp only [edgeOf, tOf]; rw [I.inv]; exact hσd
  have nvOff : ∀ z, vc z ≠ vc (tOf T d) → newVc T d bm vc nx (.inl z) = vc z :=
    fun z hz => newVc_inl_of_ne P.hvc hz
  refine ⟨?_, ?_, ?_⟩
  · -- one row vertex per index
    have hrowv : ∀ a b, vc a = vc b → row a = row b := fun a b e =>
      ThreadWalk.row_of_sameCycle I.hrow ((P.hvc a b).mpr e)
    have nvRow : ∀ z, row z = true → newVc T d bm vc nx (.inl z) = vc z := by
      intro z hz
      refine nvOff z fun e => ?_
      have := hrowv _ _ e
      rw [hz, I.row_t] at this
      exact Bool.noConfusion this
    have cls : ∀ z', newRow row z' = true →
        (newRowIdx d rowIdx (base + m) (base + m + 1) z' = base + m + 1 ∧
          newVc T d bm vc nx z' = nx + 2) ∨
        (newRowIdx d rowIdx (base + m) (base + m + 1) z' = base + m ∧
          newVc T d bm vc nx z' = newVc T d bm vc nx (nd 1 true)) ∨
        (∃ z, row z = true ∧ rowIdx z ≠ base + m ∧ rowIdx z ≤ base + m ∧
          newRowIdx d rowIdx (base + m) (base + m + 1) z' = rowIdx z ∧
          newVc T d bm vc nx z' = vc z) := by
      rintro (z | ⟨i, s⟩) hr
      · simp only [newRow, Sum.elim_inl] at hr
        have hb := W.rbound z hr
        by_cases hzm : rowIdx z = base + m
        · right; left
          refine ⟨by simp [newRowIdx, hzm], ?_⟩
          rw [nvRow z hr]
          cases hbm : bm with
          | none => have := (W.first hbm).1; omega
          | some b0 =>
            have ⟨e1, _⟩ := W.thread b0 hbm
            have e2 : newVc T d (some b0) vc nx (nd 1 true) = vc b0 := by simp [newVc]
            rw [e2]
            exact X.rowInj z b0 hr (I.last b0 hbm).2.1 (hzm.trans e1.symm)
        · right; right
          exact ⟨z, hr, hzm, by omega, by simp [newRowIdx], nvRow z hr⟩
      · fin_cases i <;> cases s <;> simp [newRow] at hr
        · right; left; exact ⟨by simp [newRowIdx], by simp [newVc]⟩
        · right; left; exact ⟨by simp [newRowIdx], by simp [newVc]⟩
        · right; right
          have hd := W.rbound d hrd
          have hne : rowIdx d ≠ base + m := by
            intro e
            rcases Nat.eq_zero_or_pos m with h0 | h0
            · subst h0
              cases hbm : bm with
              | none => have := (W.first hbm).2; have := W.r0b; omega
              | some b0 => have := (W.thread b0 hbm).2; omega
            · have := W.hubd h0; omega
          refine ⟨d, hrd, hne, by omega, by simp [newRowIdx], by simp [newVc]⟩
        · right; left; exact ⟨by simp [newRowIdx], by simp [newVc]⟩
        · left; exact ⟨by simp [newRowIdx], by simp [newVc]⟩
        · left; exact ⟨by simp [newRowIdx], by simp [newVc]⟩
    intro z z' hr hr' hi
    rcases cls z hr with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨y, hy, ym, yb, a1, a2⟩ <;>
    rcases cls z' hr' with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨y', hy', ym', yb', b1, b2⟩
    · rw [a2, b2]
    · omega
    · omega
    · omega
    · rw [a2, b2]
    · omega
    · omega
    · omega
    · rw [a2, b2]; exact X.rowInj y y' hy hy' (by omega)
  · intro k hk
    by_cases hkm : k < m
    · obtain ⟨a1, a2, a3, a4⟩ := X.tie_spec k hkm
      simp only [hkm, ite_true, show k + 1 ≤ m by omega]
      refine ⟨a1, a2, by simp [newRowIdx, a3], ?_⟩
      rw [st_right_stage, withNew_right_inl]; simp [newRowIdx, a4]
    · have : k = m := by omega
      subst this
      simp only [lt_irrefl, ite_false, show ¬ (k + 1 ≤ k) by omega]
      refine ⟨by simp [newK], by simp [newRow], by simp [newRowIdx], ?_⟩
      rw [st_right_stage, withNew_right_inr, htd]; simp [newRowIdx]
  · rintro (z | ⟨i, s⟩) hk hr
    · simp only [newK, newRow, Sum.elim_inl] at hk hr
      obtain ⟨k, hk', e⟩ := X.tieAll z hk hr
      refine ⟨k, by omega, ?_⟩
      simp only [hk', ite_true, st_right_stage, withNew_right_inl]
      rcases e with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    · fin_cases i <;> cases s <;> simp [newK, newRow] at hk hr
      · refine ⟨m, by omega, .inr ?_⟩
        simp only [lt_irrefl, ite_false, st_right_stage, withNew_right_inr]; rfl
      · exact ⟨m, by omega, .inl (by simp)⟩

end Ties

/-! ### The walk gives a history -/

section Walk

open SymPlGH.Paper.Walk
open SymPlGH.Hardness.Sorted.ThreadMap (stage tOf fOf nd)
open SymPlGH.Hardness.Sorted.ThreadParts (newK newSg newVc newRowIdx edgeOf partEdges)

variable (G : Gadget)

/-- The invariant of the walk with the rows and the inserted equalities at the rows, the first
network (the gadget) and the first row. -/
def InvT (s : State G.D) : Prop :=
  ∃ (base r0i rEnd nx : ℕ) (vc rowIdx : s.D → ℕ) (VL : List (s.D × Part Unit ℕ)) (R : List s.D)
    (Hist : ℕ → List (Part Unit ℕ)) (fs ts : ℕ → Edge) (aD : List s.D) (tieD : ℕ → s.D),
    RunInv s base r0i rEnd nx vc rowIdx VL R Hist fs ts aD ∧
    TieInv base s.T s.row vc s.isK rowIdx s.steps ts tieD ∧
    Hist 0 = (trunks G).map Prod.snd ∧ rowIdx s.d0 = r0i ∧ base = nV G

theorem start_invT : InvT G (start G) := by
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, fun _ => G.d0, start_runInv G, ⟨fun _ _ _ _ h => h,
    fun k hk => absurd hk (by simp [start]), fun z hz => absurd hz (by simp [start])⟩, rfl, rfl, rfl⟩

theorem InvT.move {s : State G.D} (I : InvT G s) : InvT G s.move := by
  obtain ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, tieD, I, X, h0, hd0, hb⟩ := I
  by_cases hE : s.Ended
  · rw [move_ended hE]
    exact ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, tieD, I, X, h0, hd0, hb⟩
  · obtain ⟨w, R, rfl⟩ : ∃ w R0, R = w :: R0 := by
      cases hR : R with
      | nil => exact absurd (I.ended_iff.mpr hR) hE
      | cons w R0 => exact ⟨w, R0, rfl⟩
    by_cases hp : s.IsPass
    · have hm : s.move = s.pass := by simp [State.move, hE, hp]
      obtain ⟨I', -⟩ := I.pass_spec hp
      rw [hm]
      exact ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, tieD, I', X, h0, hd0, hb⟩
    · have hm : s.move = s.step := by simp [State.move, hE, hp]
      obtain ⟨R', VL', I', -, -⟩ := I.step_spec hp
      have X' := X.stage I.W (sg := s.sg)
      rw [hm]
      refine ⟨_, _, _, _, _, _, VL', R', _, _, _, _, _, I', X', ?_, hd0, hb⟩
      simp [h0]

theorem walk_invT (n : ℕ) : InvT G (walk G n) := by
  induction n with
  | zero => exact start_invT G
  | succ n ih => rw [walk_succ]; exact ih.move

/-- **The walk gives a history.** At the end of the walk of a gadget `G` there are the row
numbers `rowIdx` of the darts at rows, the column parts `VL` of the threaded gadget, the networks
`Hist` of the steps with their edges `fs`, `ts`, the inserted equalities `tieD` at the rows and the
last row `b0` of the thread, such that:
* the number of steps is at least one, and step `m + 1` turns the network `Hist m` into
  `Hist (m + 1)` with the thread rows `r_m = base + m` and `r_{m+1}`; the hub of step `m + 1`
  is the row at which step `m` ended (`(ts (m+1)).1 = (fs m).1`);
* `Hist 0` is the gadget (one trunk for each column vertex), and the last network is the
  threaded gadget: one part for each column vertex, at a dart of it, whose edges are the edges at
  the vertex (each read as the row number of its other end and its kind);
* the rows of `G` have the numbers below `base`, the new rows the numbers `base, …, base + steps`;
  two darts at rows have the same number exactly when they are at the same row;
* the first hub is `x₁` (the row of `d₀`), the last hub is the row at which the walk ends, which
  is `x₁` or `x₂`; the last row `r_steps` of the thread has the number `base + steps`;
* the inserted equalities at the rows are exactly those joining `r_k` to the hub of step `k + 1`,
  for `k < steps`; the last inserted equality joins `r_steps` to the row at which the walk ends. -/
theorem walk_history (n : ℕ) (hE : (walk G n).Ended) :
    ∃ (base : ℕ) (rowIdx : (walk G n).D → ℕ) (VL : List ((walk G n).D × Part Unit ℕ))
      (Hist : ℕ → List (Part Unit ℕ)) (fs ts : ℕ → Edge) (tieD : ℕ → (walk G n).D)
      (b0 : (walk G n).D),
      1 ≤ (walk G n).steps ∧
      (∀ m < (walk G n).steps, Step (Hist m) (Hist (m + 1)) (fs (m + 1)) (ts (m + 1)) (base + m)
        (base + m + 1)) ∧
      (∀ m, 1 ≤ m → m < (walk G n).steps → (ts (m + 1)).1 = (fs m).1) ∧
      Hist 0 = (trunks G).map Prod.snd ∧ Hist (walk G n).steps = VL.map Prod.snd ∧
      (∀ q ∈ VL, (walk G n).row q.1 = false) ∧
      VL.Pairwise (fun q q' => ¬ (walk G n).T.left.SameCycle q.1 q'.1) ∧
      (∀ z, (walk G n).isK z = true → (walk G n).row z = false →
        ∃ q ∈ VL, (walk G n).T.left.SameCycle z q.1) ∧
      (∀ q ∈ VL, ∃ Lz : List (walk G n).D, Lz.Nodup ∧
        (∀ z, z ∈ Lz ↔ (walk G n).isK z = true ∧ (walk G n).T.left.SameCycle z q.1) ∧
        (Lz.map (edgeOf (walk G n).T rowIdx (walk G n).sg)).Perm (partEdges q.2)) ∧
      base = nV G ∧
      (∀ z, (walk G n).row z = true →
        rowIdx z < base ∨ (base ≤ rowIdx z ∧ rowIdx z ≤ base + (walk G n).steps)) ∧
      (∀ z z', (walk G n).row z = true → (walk G n).row z' = true →
        (rowIdx z = rowIdx z' ↔ (walk G n).T.left.SameCycle z z')) ∧
      (ts 1).1 = rowIdx (walk G n).d0 ∧ (fs (walk G n).steps).1 = rowIdx (walk G n).d ∧
      ((walk G n).d = (walk G n).d0 ∨ (walk G n).d = (walk G n).d2) ∧
      (walk G n).bm = some b0 ∧ (walk G n).row b0 = true ∧
      rowIdx b0 = base + (walk G n).steps ∧
      (∀ m < (walk G n).steps, (walk G n).isK (tieD m) = false ∧ (walk G n).row (tieD m) = true ∧
        rowIdx (tieD m) = base + m ∧ rowIdx ((walk G n).T.right (tieD m)) = (ts (m + 1)).1) ∧
      (∀ z, (walk G n).isK z = false → (walk G n).row z = true →
        ∃ m < (walk G n).steps, z = tieD m ∨ z = (walk G n).T.right (tieD m)) := by
  obtain ⟨base, r0i, rEnd, nx, vc, rowIdx, VL, R, Hist, fs, ts, aD, tieD, I, X, h0, hd0, hb⟩ :=
    walk_invT G n
  generalize walk G n = s at *
  have hR : R = [] := I.ended_iff.mp hE
  subst hR
  have W := I.W
  have hm : 1 ≤ s.steps := hE.1
  obtain ⟨b0, hb0⟩ : ∃ b0, s.bm = some b0 := by
    cases hbm : s.bm with
    | none => have := (W.first hbm).1; omega
    | some b0 => exact ⟨b0, rfl⟩
  have hdE : rowIdx s.d = rEnd := by simpa using W.lastRow
  have P := W.parts
  have hsc : ∀ z z', s.row z = true → s.T.left.SameCycle z z' → rowIdx z = rowIdx z' :=
    fun z z' hz h => SymPlGH.Hardness.Sorted.ThreadRecord.rowIdx_of_sameCycle W.inv.hrow W.rconst hz h
  refine ⟨base, rowIdx, VL, Hist, fs, ts, tieD, b0, hm, W.steps, W.hubs, h0, W.cur, P.repCol,
    P.repDist.imp fun h e => h ((P.hvc _ _).mp e), fun z hk hr => ?_, fun q hq => ?_, hb,
    fun z hz => ?_, fun z z' hz hz' => ⟨fun e => (P.hvc _ _).mpr (X.rowInj z z' hz hz' e),
      hsc z z' hz⟩, ?_, ?_, hE.2, hb0, (W.inv.last b0 hb0).2.1, (W.thread b0 hb0).1,
    X.tie_spec, X.tieAll⟩
  · obtain ⟨q, hq, e⟩ := P.cover z hk hr
    exact ⟨q, hq, (P.hvc _ _).mpr e.symm⟩
  · obtain ⟨Lz, h1, h2, h3⟩ := P.edges q hq
    exact ⟨Lz, h1, fun z => by rw [h2, P.hvc], h3⟩
  · rcases W.rbound z hz with h | ⟨-, h⟩
    · exact .inl h
    · by_cases hlt : rowIdx z < base
      · exact .inl hlt
      · exact .inr ⟨by omega, h⟩
  · rw [(W.tsb 0 (by omega)).2 rfl, hd0]
  · rw [W.fsd hm]

end Walk

end SymPlGH.Paper.ThreadWalkHistory
