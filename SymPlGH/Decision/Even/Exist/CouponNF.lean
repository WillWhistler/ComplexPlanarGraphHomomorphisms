module

public import SymPlGH.Decision.Even.Exist.EntranceLaws
public import SymPlGH.Decision.Even.CertCpnMore

/-!
# The coupons of an even certificate in normal form from the owners of the replay table

Theorem 42.1 (a disk of old content has state `J(ω_B ⊗ ω_A)` where `J` is natural for both physical
wires), Lemma 14.23 (an owner node is `J (ω_B ⊗ ω_A)`, `ω_B` a vacuum of `Bank_R` or empty, `ω_A` a
vacuum of `Bank_L` or empty, `J` natural for both strands), Lemma 14.20, and Theorem 42.1, test 1, with Theorem 42.2. An
owner of the replay table in the normal form (`ReplayTable.OwnerNormalForm`) is read as a coupon of an even certificate
with one term:

* the vacuum coupons of the replay table are the flagged vacua `conj ω_M` of the bank currents, scaled by the conjugate
  scale of the placed vacuum (`replay_vacua`), so a vacuum factor of the owner is the vacuum column of the flagged current
  `(x_M, true)` of the certificate times that scale (`factorScale`), or the empty factor, or a factor read off its type,
  which vanishes;
* the map `J` of the owner, read on the whole letters and multiplied by the scales of the factors (`nfJ`), is natural
  for both strands, and contracted with the vacuum columns it gives the owner (`nf_laws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert
open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.NativeOwner
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  {I : EvenTableInputs E St Cat} {FD : I.FieldDecoderSquares} {typing : RouteTyping}

/-! ### The vacua of the replay table -/

/-- **The vacuum coupons of the replay table are the flagged vacua of the bank currents**
(Section 14): a vacuum label of
the shore `s` is the label of a current `M`, read on the dual letter of `M`. -/
theorem replay_vacua (s : Bool) {l : ℕ} (hl : l ∈ (I.replayTable FD typing).vacua s) :
    ∃ M : TableBank DL DR s, l = TableLabel.number (TableLabel.vacuum s M : TableLabel (TableBank DL DR) St Cat) ∧
      ∀ U V o, (I.replayTable FD typing).alphabet.coupon l U V o [] =
        if U = [] ∧ V = [(E.bankN s M, true)] then bankVacState E s M o else 0 := by
  obtain ⟨x, hx, rfl⟩ := (TableLabel.mem_numbersWhere _ l).mp hl
  cases x with
  | vacuum s' M =>
    simp only [TableLabel.isVacuum, beq_iff_eq] at hx
    subst hx
    refine ⟨M, rfl, fun U V o => ?_⟩
    have h6 := TableLabel.six_le_number (TableLabel.vacuum s' M : TableLabel (TableBank DL DR) St Cat)
    have e1 : TableLabel.number (TableLabel.vacuum s' M : TableLabel (TableBank DL DR) St Cat) ≠
        (I.replayTable FD typing).strip false := by
      have : (I.replayTable FD typing).strip false = 3 := rfl
      rw [this]; omega
    have e2 : TableLabel.number (TableLabel.vacuum s' M : TableLabel (TableBank DL DR) St Cat) ≠
        (I.replayTable FD typing).strip true := by
      have : (I.replayTable FD typing).strip true = 4 := rfl
      rw [this]; omega
    simp only [ReplayTable.alphabet, e1, e2, ite_false, physicalAlphabet]
    rw [ite_eq_right (by simp only [EvenTableInputs.replayTable, tablePhysicalLabels]; omega),
      ite_eq_right (by simp only [EvenTableInputs.replayTable, tablePhysicalLabels]; omega),
      ite_eq_right (by simp only [EvenTableInputs.replayTable, tablePhysicalLabels]; omega)]
    change I.tableCoupon _ U V o [] = _
    rw [EvenTableInputs.tableCoupon_number, EvenTableInputs.tableEntry_old _ _ rfl]
    simp only [and_true, oldWord, EvenTableInputs.catalogue_entry]
    cases s' <;> rfl
  | _ => simp [TableLabel.isVacuum] at hx

/-! ### The vacuum factors of an owner -/

variable (St Cat) in
open Classical in
/-- **The kind of a vacuum factor of the shore `s`**: `some none` the empty factor, `some (some M)` the vacuum coupon
of the current `M` read on its type, `none` any other factor. -/
def factorKind (ws : WordProgram) (s : Bool) (e : Expr) : Option (Option (TableBank DL DR s)) :=
  if (∃ w, e = .identity w ∧ ws.word w = []) then some none
  else if h : ∃ M : TableBank DL DR s, ∃ x y, e = .coupon (TableLabel.number
      (TableLabel.vacuum s M : TableLabel (TableBank DL DR) St Cat)) x y ∧ ws.word x = [] ∧
      ws.word y = [(E.bankN s M, true)] then some (some h.choose)
  else none

variable (St Cat) in
/-- The vacuum column of a factor in the certificate: the column of the flagged current of `M` for the vacuum of `M`,
none otherwise. -/
def factorVac (vacOf : ∀ s, TableBank DL DR s → Letter × ℕ) (ws : WordProgram) (s : Bool) (e : Expr) : NFVac :=
  match factorKind (E := E) St Cat ws s e with
  | some (some M) => some (vacOf s M)
  | _ => none

variable (St Cat) in
/-- The scale of a factor: the conjugate scale of the placed vacuum for the vacuum of `M`, one for the empty factor,
zero otherwise. -/
def factorScale (ws : WordProgram) (s : Bool) (e : Expr) : ℂ :=
  match factorKind (E := E) St Cat ws s e with
  | some (some M) => star (bankVacScale (DL := DL) (DR := DR) s M)
  | some none => 1
  | none => 0

/-- The parts `(ω_B, ω_A, J)` of an owner `J (ω_B ⊗ ω_A)`. -/
def nfParts : Expr → Expr × Expr × Expr
  | .comp (.tensor vb va) J => (vb, va, J)
  | _ => (.identity 0, .identity 0, .identity 0)

variable (St Cat) in
/-- **The term of an owner in the certificate**: the slot of its map and the vacuum columns of its factors. -/
def nfTerm (vacOf : ∀ s, TableBank DL DR s → Letter × ℕ) (ws : WordProgram) (r : Expr) (Jslot : ℕ) : NFTerm :=
  (Jslot, factorVac (E := E) St Cat vacOf ws true (nfParts r).1, factorVac (E := E) St Cat vacOf ws false (nfParts r).2.1)

variable (I FD typing) in
/-- **The map of an owner in the certificate**: its map `J`, read in `ℂ`, times a scale and the scales of its factors. -/
def nfJ (ws : WordProgram) (r : Expr) (κ : ℂ) (o i : List ℕ) : ℂ :=
  κ * factorScale (E := E) St Cat ws true (nfParts r).1 * factorScale (E := E) St Cat ws false (nfParts r).2.1 *
    E.K.complexEmbedding ((nfParts r).2.2.eval (I.replayTable FD typing).alphabet ws o i)

/-! ### The facts of the factors -/

/-- A factor of kind `none` is an identity on an empty word. -/
theorem factorKind_none_eq {ws : WordProgram} {s : Bool} {e : Expr}
    (h : factorKind (E := E) St Cat ws s e = some none) : ∃ w, e = .identity w ∧ ws.word w = [] := by
  unfold factorKind at h
  split_ifs at h with h1 h2 <;> first | exact h1 | exact absurd h (by simp)

/-- A factor of bank kind is a vacuum coupon from the empty word to the bank letter. -/
theorem factorKind_some_eq {ws : WordProgram} {s : Bool} {e : Expr} {M : TableBank DL DR s}
    (h : factorKind (E := E) St Cat ws s e = some (some M)) :
    ∃ x y, e = .coupon (TableLabel.number (TableLabel.vacuum s M : TableLabel (TableBank DL DR) St Cat)) x y ∧
      ws.word x = [] ∧ ws.word y = [(E.bankN s M, true)] := by
  unfold factorKind at h
  split_ifs at h with h1 h2 <;> first
    | (simp only [Option.some.injEq] at h; rw [← h]; exact h2.choose_spec)
    | exact absurd h (by simp)

/-- A vacuum factor that is neither empty nor a vacuum read on its type vanishes. -/
theorem factor_dead {ws : WordProgram} {s : Bool} {e : Expr} (hv : (I.replayTable FD typing).VacuumFactor ws s e)
    (hk : factorKind (E := E) St Cat ws s e = none) (m : List ℕ) :
    e.eval (I.replayTable FD typing).alphabet ws m [] = 0 := by
  rcases hv with ⟨w, rfl, hw⟩ | ⟨l, hl, x, y, rfl⟩
  · unfold factorKind at hk
    rw [ite_eq_left ⟨w, rfl, hw⟩] at hk
    exact absurd hk (by simp)
  · obtain ⟨M, rfl, hval⟩ := replay_vacua s hl
    simp only [Expr.eval]
    rw [hval]
    by_cases ht : ws.word x = [] ∧ ws.word y = [(E.bankN s M, true)]
    · exfalso
      unfold factorKind at hk
      rw [ite_eq_right (by rintro ⟨w, h, -⟩; cases h), dite_eq_left ⟨M, x, y, rfl, ht⟩] at hk
      exact absurd hk (by simp)
    · rw [ite_eq_right ht]

/-- The words of a live factor: empty, or the dual letter of the current. -/
theorem factor_tgt {ws : WordProgram} {s : Bool} {e : Expr} {k : Option (TableBank DL DR s)}
    (hk : factorKind (E := E) St Cat ws s e = some k) :
    e.tgt ws = (k.elim [] fun M => [(E.bankN s M, true)]) := by
  cases k with
  | none =>
    obtain ⟨w, rfl, hw⟩ := factorKind_none_eq hk
    exact hw
  | some M =>
    obtain ⟨x, y, rfl, -, hy⟩ := factorKind_some_eq hk
    exact hy

/-- **The certificate fill of the vacuum columns of the currents**: the flagged current of the certificate whose
vacuum column is the conjugate canonical vacuum of `M`. -/
structure VacFill (E : EvenTableLetters D DL DR C) (vacOf : ∀ s, TableBank DL DR s → Letter × ℕ) (wl : ℕ → Word) (s : Shape) (lay : EvenLayout)
    (R : EvenRoles) (A : ℕ → FM) : Prop where
  letter : ∀ sh M, (vacOf sh M).1.2 = true ∧ (vacOf sh M).1.1 < R.letters.length ∧
    wl (vacOf sh M).1.1 = [(E.bankN sh M, false)]
  col : ∀ sh M, ∀ c < R.dim (vacOf sh M).1.1, (evenAug s lay).mat A (vacOf sh M).2 c 0 = star (canonVac E sh M c)

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {R : EvenRoles} {wl : ℕ → Word}

/-- **A factor read in the certificate**: its scale times its vacuum column is the factor, read in `ℂ`. -/
theorem factor_value (W : WholeFill E wl s lay R A) {vacOf : ∀ s, TableBank DL DR s → Letter × ℕ}
    (V : VacFill E vacOf wl s lay R A) {ws : WordProgram} {sh : Bool} {e : Expr}
    (hv : (I.replayTable FD typing).VacuumFactor ws sh e) (y : List ℕ)
    (vy : Valid R.dim (vacWord (factorVac (E := E) St Cat vacOf ws sh e)) y) :
    factorScale (E := E) St Cat ws sh e *
        vacM ((evenAug s lay).mat A) (factorVac (E := E) St Cat vacOf ws sh e)
          (flatOf (dimsOf R.dim (vacWord (factorVac (E := E) St Cat vacOf ws sh e))) y) 0 =
      E.K.complexEmbedding (e.eval (I.replayTable FD typing).alphabet ws
        (expandI E.dim wl (vacWord (factorVac (E := E) St Cat vacOf ws sh e)) y) []) := by
  rcases hk : factorKind (E := E) St Cat ws sh e with _ | _ | M
  · simp only [factorVac, factorScale, hk, vacWord, Option.elim] at vy ⊢
    cases vy
    rw [factor_dead hv hk, map_zero, zero_mul]
  · simp only [factorVac, factorScale, hk, vacWord, Option.elim] at vy ⊢
    cases vy
    obtain ⟨w, rfl, hw⟩ := factorKind_none_eq hk
    simp [vacM, fid, flatOf, expandI, Expr.eval]
  · simp only [factorVac, factorScale, hk, vacWord, Option.elim] at vy ⊢
    obtain ⟨c, rfl, hc⟩ := valid_one_letter (M := (vacOf sh M).1) vy
    obtain ⟨h2, hx, hwl⟩ := V.letter sh M
    obtain ⟨x, y', rfl, hx0, hy0⟩ := factorKind_some_eq hk
    have hd : R.dim (vacOf sh M).1.1 = E.dim (E.bankN sh M) := (W.dim _ hx).trans (wholeDim_one hwl)
    have hexp : expandI E.dim wl [(vacOf sh M).1] [c] = [c] := expandI_one' hwl c
    simp only [vacM, Option.elim, flatOf_dims_single, hexp, V.col sh M c hc, Expr.eval]
    obtain ⟨M', hM', hval⟩ := replay_vacua (I := I) (FD := FD) (typing := typing) sh
      (show TableLabel.number (TableLabel.vacuum sh M : TableLabel (TableBank DL DR) St Cat) ∈
        (I.replayTable FD typing).vacua sh from (TableLabel.mem_numbersWhere _ _).mpr ⟨_, by simp [TableLabel.isVacuum], rfl⟩)
    have hMM : M' = M := by
      have := TableLabel.number_injective hM'
      simp only [TableLabel.vacuum.injEq, heq_eq_eq, true_and] at this
      exact this.symm
    subst hMM
    rw [hval, ite_eq_left ⟨hx0, hy0⟩, bankVacState_read E sh M' ⟨c, hd ▸ hc⟩]

/-! ### Expansions of words of whole letters -/

/-- Expanding a concatenated word is concatenating the expansions. -/
theorem expandW_append (C₁ C₂ : Word) : expandW wl (C₁ ++ C₂) = expandW wl C₁ ++ expandW wl C₂ := by
  induction C₁ with
  | nil => rfl
  | cons a C ih => simp only [List.cons_append, expandW, ih, List.append_assoc]

/-- Expanding a concatenated index is concatenating the expansions. -/
theorem expandI_append {dimE : ℕ → ℕ} : ∀ (C₁ C₂ : Word) (A₁ A₂ : List ℕ), A₁.length = C₁.length →
    expandI dimE wl (C₁ ++ C₂) (A₁ ++ A₂) = expandI dimE wl C₁ A₁ ++ expandI dimE wl C₂ A₂
  | [], _, [], _, _ => rfl
  | a :: C, C₂, i :: A, A₂, h => by
    simp only [List.cons_append, expandI, List.append_assoc]
    rw [expandI_append C C₂ A A₂ (by simpa using h)]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

/-- Every letter of an expanded word is an old letter. -/
theorem expandW_old (W : WholeFill E wl s lay R A) : ∀ (C : Word), ∀ a ∈ expandW wl C, a.1 ∈ E.oldLetters
  | [] => by simp [expandW]
  | c :: C => by
    intro a ha
    simp only [expandW, List.mem_append] at ha
    rcases ha with ha | ha
    · exact wholeWord_old W c a ha
    · exact expandW_old W C a ha

/-- A sum over the assignments of a word of listed whole letters is the sum over its expansion. -/
theorem sumOver_cert {M : Type} [AddCommMonoid M] (W : WholeFill E wl s lay R A) (C : Word)
    (hC : ∀ a ∈ C, a.1 < R.letters.length) (h : List ℕ → M) :
    sumOver R.dim C (fun y => h (expandI E.dim wl C y)) = sumOver E.dim (expandW wl C) h := by
  rw [sumOver_dim_congr C (fun a ha => W.dim a.1 (hC a ha))]
  exact sumOver_whole C h

/-- The zero map is natural. -/
theorem isNaturalMap_zero' {K : Type} [CommRing K] {dim : ℕ → ℕ} {n : ℕ} {h : Blocks K} (X Y : Word) :
    IsNaturalMap dim n h X Y (fun _ _ => (0 : K)) := by
  intro i j _ _ y' x _ _
  simp only [mul_zero, zero_mul]
  rw [show (fun _ : List ℕ => (0 : K)) = fun l => (0 : K) * 0 from by funext; simp, sumOver_mul_left, zero_mul,
    sumOver_mul_left, zero_mul]

/-- The dimension of a vacuum is the total dimension of its word. -/
theorem vacDim_eq (v : NFVac) : vacDim R.dim v = (dimsOf R.dim (vacWord v)).prod := by
  cases v <;> simp [vacDim, vacWord, dimsOf]

/-! ### The normal form of one owner -/

/-- A normal form whose factor scale vanishes has zero column. -/
theorem nfJ_zero {ws : WordProgram} {r : Expr} {κ : ℂ}
    (h : factorScale (E := E) St Cat ws true (nfParts r).1 * factorScale (E := E) St Cat ws false (nfParts r).2.1 = 0)
    (o i : List ℕ) : nfJ I FD typing ws r κ o i = 0 := by
  simp only [nfJ]
  rw [mul_assoc κ, h, mul_zero, zero_mul]

/-- The expansion of the word of a live factor is the word of the factor. -/
theorem factor_word {vacOf : ∀ s, TableBank DL DR s → Letter × ℕ} (V : VacFill E vacOf wl s lay R A)
    {ws : WordProgram} {sh : Bool} {e : Expr} {k : Option (TableBank DL DR sh)}
    (hk : factorKind (E := E) St Cat ws sh e = some k) :
    expandW wl (vacWord (factorVac (E := E) St Cat vacOf ws sh e)) = e.tgt ws ∧
      ∀ a ∈ vacWord (factorVac (E := E) St Cat vacOf ws sh e), a.1 < R.letters.length := by
  rw [factor_tgt hk]
  cases k with
  | none => simp [factorVac, hk, vacWord, expandW]
  | some M =>
    obtain ⟨h2, hx, hwl⟩ := V.letter sh M
    simp only [factorVac, hk, vacWord, Option.elim]
    refine ⟨?_, fun a ha => by simp only [List.mem_singleton] at ha; subst ha; exact hx⟩
    rw [expandW_one' hwl, h2]

/-- **The naturality of the map of an owner in the certificate** (Section 14): the map `J`, read on
the whole letters and
scaled, is natural for both strands; when a factor vanishes the map is zero. -/
theorem nf_nat (W : WholeFill E wl s lay R A) {vacOf : ∀ s, TableBank DL DR s → Letter × ℕ}
    (V : VacFill E vacOf wl s lay R A) {ws : WordProgram} {r : Expr} {P : Word} (hty : RecipeTyped ws r P)
    (hnf : (I.replayTable FD typing).OwnerNormalForm ws r) (κ : ℂ) {Pc : Word} {Jslot : ℕ}
    (hlet : ∀ a ∈ Pc, a.1 < R.letters.length) (hword : expandW wl Pc = P)
    (hJ : ∀ a < wdim R Pc, ∀ c < wdim R (termWord (nfTerm (E := E) St Cat vacOf ws r Jslot)),
      (evenAug s lay).mat A Jslot a c = nfJ I FD typing ws r κ (expandI E.dim wl Pc (unflat (dimsOf R.dim Pc) a))
        (expandI E.dim wl (termWord (nfTerm (E := E) St Cat vacOf ws r Jslot))
          (unflat (dimsOf R.dim (termWord (nfTerm (E := E) St Cat vacOf ws r Jslot))) c)))
    (sh : Bool) :
    IsNaturalMap R.dim lay.P (passR s lay A R sh) (termWord (nfTerm (E := E) St Cat vacOf ws r Jslot)) Pc
      (fun y x => (evenAug s lay).mat A Jslot (flatOf (dimsOf R.dim Pc) y)
        (flatOf (dimsOf R.dim (termWord (nfTerm (E := E) St Cat vacOf ws r Jslot))) x)) := by
  obtain ⟨vb, va, J, rfl, hvb, hva, hJnat⟩ := hnf
  set tw := termWord (nfTerm (E := E) St Cat vacOf ws (.comp (.tensor vb va) J) Jslot) with htw
  have hF : ∀ y x, Valid R.dim Pc y → Valid R.dim tw x →
      (evenAug s lay).mat A Jslot (flatOf (dimsOf R.dim Pc) y) (flatOf (dimsOf R.dim tw) x) =
        nfJ I FD typing ws (.comp (.tensor vb va) J) κ (expandI E.dim wl Pc y) (expandI E.dim wl tw x) := by
    intro y x vy vx
    rw [hJ _ (flat_lt_of_valid vy) _ (flat_lt_of_valid vx), unflat_flatOf (valid_forall₂ vy),
      unflat_flatOf (valid_forall₂ vx)]
  rcases hkB : factorKind (E := E) St Cat ws true vb with _ | kB
  · -- the factor `ω_B` vanishes: the map is zero
    have h0 : factorScale (E := E) St Cat ws true (nfParts (.comp (.tensor vb va) J)).1 *
        factorScale (E := E) St Cat ws false (nfParts (.comp (.tensor vb va) J)).2.1 = 0 := by
      simp [nfParts, factorScale, hkB]
    have hvB : vacWord (factorVac (E := E) St Cat vacOf ws true vb) = [] := by simp [factorVac, hkB, vacWord]
    refine certNat_of_table E wl W sh (X := tw) (Y := Pc) ?_ hlet (isNaturalMap_zero' _ _) fun y x vy vx => ?_
    · intro a ha
      simp only [htw, nfTerm, nfParts, termWord, hvB, List.nil_append] at ha
      rcases hkA : factorKind (E := E) St Cat ws false va with _ | kA
      · simp [factorVac, hkA, vacWord] at ha
      · exact (factor_word V hkA).2 a ha
    · rw [hF y x vy vx, nfJ_zero h0]
  rcases hkA : factorKind (E := E) St Cat ws false va with _ | kA
  · have h0 : factorScale (E := E) St Cat ws true (nfParts (.comp (.tensor vb va) J)).1 *
        factorScale (E := E) St Cat ws false (nfParts (.comp (.tensor vb va) J)).2.1 = 0 := by
      simp [nfParts, factorScale, hkA]
    have hvA : vacWord (factorVac (E := E) St Cat vacOf ws false va) = [] := by simp [factorVac, hkA, vacWord]
    refine certNat_of_table E wl W sh (X := tw) (Y := Pc) ?_ hlet (isNaturalMap_zero' _ _) fun y x vy vx => ?_
    · intro a ha
      simp only [htw, nfTerm, nfParts, termWord, hvA, List.append_nil] at ha
      exact (factor_word V hkB).2 a ha
    · rw [hF y x vy vx, nfJ_zero h0]
  -- both factors live
  obtain ⟨wB, lB⟩ := factor_word V hkB
  obtain ⟨wA, lA⟩ := factor_word V hkA
  obtain ⟨⟨-, -, hsrc⟩, -, htgt⟩ := hty
  have hX : ∀ a ∈ tw, a.1 < R.letters.length := by
    intro a ha
    simp only [htw, nfTerm, nfParts, termWord, List.mem_append] at ha
    exact ha.elim (lB a) (lA a)
  have hXw : expandW wl tw = J.src ws := by
    simp only [htw, nfTerm, nfParts, termWord]
    rw [expandW_append, wB, wA]
    exact hsrc
  have hYw : expandW wl Pc = J.tgt ws := hword.trans htgt.symm
  have hold : ∀ a ∈ J.src ws ++ J.tgt ws, a.1 ∈ E.oldLetters := by
    intro a ha
    rw [← hXw, ← hYw, ← expandW_append] at ha
    exact expandW_old W _ a ha
  have nat0 := IsNaturalMap.map E.K.complexEmbedding (hJnat sh)
  have nat1 : IsNaturalMap E.dim q (tableBlocksC E sh) (J.src ws) (J.tgt ws)
      (fun y x => E.K.complexEmbedding (J.eval (I.replayTable FD typing).alphabet ws y x)) :=
    IsNaturalMap.dim_congr (fun a ha => replay_dim a.1 (hold a ha)) nat0
  have nat2 := IsNaturalMap.smul (κ * factorScale (E := E) St Cat ws true vb *
    factorScale (E := E) St Cat ws false va) nat1
  rw [← hXw, ← hYw] at nat2
  refine certNat_of_table E wl W sh hX hlet nat2 fun y x vy vx => ?_
  rw [hF y x vy vx]
  rfl

/-- The sum of zero over all assignments is zero. -/
theorem sumOver_const_zero {K : Type} [CommRing K] (dim : ℕ → ℕ) (V : Word) :
    sumOver dim V (fun _ => (0 : K)) = 0 :=
  sumOver_zero_gen dim V

/-- The value of an owner in the normal form: the map contracted with the two factors. -/
theorem nf_eval {ws : WordProgram} {vb va J : Expr} {P : Word} (hty : RecipeTyped ws (.comp (.tensor vb va) J) P)
    (o : List ℕ) :
    (Expr.comp (.tensor vb va) J).eval (I.replayTable FD typing).alphabet ws o [] =
      sumOver (I.replayTable FD typing).alphabet.dim (vb.tgt ws ++ va.tgt ws) (fun m =>
        J.eval (I.replayTable FD typing).alphabet ws o m *
          (vb.eval (I.replayTable FD typing).alphabet ws (m.take (vb.tgt ws).length) [] *
            va.eval (I.replayTable FD typing).alphabet ws (m.drop (vb.tgt ws).length) [])) := by
  obtain ⟨⟨-, -, hsrc⟩, -, -⟩ := hty
  simp only [Expr.eval]
  rw [ite_eq_left hsrc]
  simp only [Expr.tgt, List.take_nil, List.drop_nil]

/-- **The contraction of the map of an owner with the vacuum columns is the owner** (Section 14), in the certificate. -/
theorem nf_dec (W : WholeFill E wl s lay R A) {vacOf : ∀ s, TableBank DL DR s → Letter × ℕ}
    (V : VacFill E vacOf wl s lay R A) {ws : WordProgram} {r : Expr} {P : Word} (hty : RecipeTyped ws r P)
    (hnf : (I.replayTable FD typing).OwnerNormalForm ws r) (κ : ℂ) {Pc : Word} {Jslot col : ℕ}
    (hcol : ∀ a < wdim R Pc, (evenAug s lay).mat A col a 0 = κ * E.K.complexEmbedding
      (r.eval (I.replayTable FD typing).alphabet ws (expandI E.dim wl Pc (unflat (dimsOf R.dim Pc) a)) []))
    (hJ : ∀ a < wdim R Pc, ∀ c < wdim R (termWord (nfTerm (E := E) St Cat vacOf ws r Jslot)),
      (evenAug s lay).mat A Jslot a c = nfJ I FD typing ws r κ (expandI E.dim wl Pc (unflat (dimsOf R.dim Pc) a))
        (expandI E.dim wl (termWord (nfTerm (E := E) St Cat vacOf ws r Jslot))
          (unflat (dimsOf R.dim (termWord (nfTerm (E := E) St Cat vacOf ws r Jslot))) c)))
    (a : ℕ) (ha : a < wdim R Pc) :
    (evenAug s lay).mat A col a 0 =
      ∑ c ∈ Finset.range (vacDim R.dim (nfTerm (E := E) St Cat vacOf ws r Jslot).2.1 *
          vacDim R.dim (nfTerm (E := E) St Cat vacOf ws r Jslot).2.2),
        (evenAug s lay).mat A Jslot a c * fkron (vacDim R.dim (nfTerm (E := E) St Cat vacOf ws r Jslot).2.1) 1
          (vacDim R.dim (nfTerm (E := E) St Cat vacOf ws r Jslot).2.2) 1
          (vacM ((evenAug s lay).mat A) (nfTerm (E := E) St Cat vacOf ws r Jslot).2.1)
          (vacM ((evenAug s lay).mat A) (nfTerm (E := E) St Cat vacOf ws r Jslot).2.2) c 0 := by
  obtain ⟨vb, va, J, rfl, hvb, hva, -⟩ := hnf
  set t := nfTerm (E := E) St Cat vacOf ws (.comp (.tensor vb va) J) Jslot with ht
  set o := expandI E.dim wl Pc (unflat (dimsOf R.dim Pc) a) with ho
  rw [hcol a ha, nf_eval hty o]
  have hprod : vacDim R.dim t.2.1 * vacDim R.dim t.2.2 = (dimsOf R.dim (termWord t)).prod :=
    (termWord_dims (dim := R.dim) t).symm
  -- the dead cases
  have dead : factorScale (E := E) St Cat ws true vb * factorScale (E := E) St Cat ws false va = 0 →
      ((∀ m, vb.eval (I.replayTable FD typing).alphabet ws m [] = 0) ∨
        ∀ m, va.eval (I.replayTable FD typing).alphabet ws m [] = 0) →
      κ * E.K.complexEmbedding (sumOver (I.replayTable FD typing).alphabet.dim (vb.tgt ws ++ va.tgt ws) (fun m =>
        J.eval (I.replayTable FD typing).alphabet ws o m *
          (vb.eval (I.replayTable FD typing).alphabet ws (m.take (vb.tgt ws).length) [] *
            va.eval (I.replayTable FD typing).alphabet ws (m.drop (vb.tgt ws).length) []))) =
      ∑ c ∈ Finset.range (vacDim R.dim t.2.1 * vacDim R.dim t.2.2),
        (evenAug s lay).mat A Jslot a c * fkron (vacDim R.dim t.2.1) 1 (vacDim R.dim t.2.2) 1
          (vacM ((evenAug s lay).mat A) t.2.1) (vacM ((evenAug s lay).mat A) t.2.2) c 0 := by
    intro h0 hz
    rw [Finset.sum_eq_zero fun c hc => by
      rw [hJ a ha c (by have h' := Finset.mem_range.1 hc; rw [hprod] at h'; exact h'),
        nfJ_zero (by simpa [nfParts] using h0), zero_mul]]
    have hz0 : ∀ m : List ℕ, J.eval (I.replayTable FD typing).alphabet ws o m *
        (vb.eval (I.replayTable FD typing).alphabet ws (m.take (vb.tgt ws).length) [] *
          va.eval (I.replayTable FD typing).alphabet ws (m.drop (vb.tgt ws).length) []) = 0 := by
      intro m
      rcases hz with h | h
      · rw [h, zero_mul, mul_zero]
      · rw [h, mul_zero, mul_zero]
    rw [sumOver_congr _ _ (g := fun _ => (0 : E.K.K)) fun m _ => hz0 m, sumOver_const_zero, map_zero, mul_zero]
  rcases hkB : factorKind (E := E) St Cat ws true vb with _ | kB
  · exact dead (by simp [factorScale, hkB]) (Or.inl (factor_dead hvb hkB))
  rcases hkA : factorKind (E := E) St Cat ws false va with _ | kA
  · exact dead (by simp [factorScale, hkA]) (Or.inr (factor_dead hva hkA))
  -- both factors live
  obtain ⟨wB, lB⟩ := factor_word V hkB
  obtain ⟨wA, lA⟩ := factor_word V hkA
  set vB := factorVac (E := E) St Cat vacOf ws true vb with hvB
  set vA := factorVac (E := E) St Cat vacOf ws false va with hvA
  have htw : termWord t = vacWord vB ++ vacWord vA := rfl
  have hdB : vacDim R.dim t.2.1 = (dimsOf R.dim (vacWord vB)).prod := vacDim_eq vB
  have hdA : vacDim R.dim t.2.2 = (dimsOf R.dim (vacWord vA)).prod := vacDim_eq vA
  -- the certificate side at one assignment of the term word
  have term : ∀ yB yA, Valid R.dim (vacWord vB) yB → Valid R.dim (vacWord vA) yA →
      (evenAug s lay).mat A Jslot a (flatOf (dimsOf R.dim (vacWord vB ++ vacWord vA)) (yB ++ yA)) *
        fkron (vacDim R.dim t.2.1) 1 (vacDim R.dim t.2.2) 1 (vacM ((evenAug s lay).mat A) t.2.1)
          (vacM ((evenAug s lay).mat A) t.2.2) (flatOf (dimsOf R.dim (vacWord vB ++ vacWord vA)) (yB ++ yA)) 0 =
      κ * E.K.complexEmbedding (J.eval (I.replayTable FD typing).alphabet ws o
          (expandI E.dim wl (vacWord vB) yB ++ expandI E.dim wl (vacWord vA) yA)) *
        (factorScale (E := E) St Cat ws true vb * vacM ((evenAug s lay).mat A) vB
          (flatOf (dimsOf R.dim (vacWord vB)) yB) 0) *
        (factorScale (E := E) St Cat ws false va * vacM ((evenAug s lay).mat A) vA
          (flatOf (dimsOf R.dim (vacWord vA)) yA) 0) := by
    intro yB yA vyB vyA
    have hval : Valid R.dim (termWord t) (yB ++ yA) := valid_append vyB vyA
    have hflat : flatOf (dimsOf R.dim (vacWord vB ++ vacWord vA)) (yB ++ yA) =
        flatOf (dimsOf R.dim (vacWord vB)) yB * (dimsOf R.dim (vacWord vA)).prod +
          flatOf (dimsOf R.dim (vacWord vA)) yA := by
      rw [dimsOf_append, flatOf_append _ _ _ _ (length_of_valid vyB)]
    have hlt := flat_lt_of_valid vyA
    have hJv := hJ a ha _ (flat_lt_of_valid hval)
    rw [unflat_flatOf (valid_forall₂ hval)] at hJv
    have hJv' : (evenAug s lay).mat A Jslot a (flatOf (dimsOf R.dim (vacWord vB ++ vacWord vA)) (yB ++ yA)) =
        nfJ I FD typing ws (.comp (.tensor vb va) J) κ o
          (expandI E.dim wl (vacWord vB) yB ++ expandI E.dim wl (vacWord vA) yA) := by
      rw [← expandI_append _ _ _ _ (valid_length vyB)]
      exact hJv
    have hK : fkron (vacDim R.dim t.2.1) 1 (vacDim R.dim t.2.2) 1 (vacM ((evenAug s lay).mat A) t.2.1)
        (vacM ((evenAug s lay).mat A) t.2.2) (flatOf (dimsOf R.dim (vacWord vB ++ vacWord vA)) (yB ++ yA)) 0 =
        vacM ((evenAug s lay).mat A) vB (flatOf (dimsOf R.dim (vacWord vB)) yB) 0 *
          vacM ((evenAug s lay).mat A) vA (flatOf (dimsOf R.dim (vacWord vA)) yA) 0 := by
      have hlt' : flatOf (dimsOf R.dim (vacWord vB ++ vacWord vA)) (yB ++ yA) <
          vacDim R.dim t.2.1 * vacDim R.dim t.2.2 := by
        rw [hprod]; exact flat_lt_of_valid hval
      simp only [fkron]
      rw [ite_eq_left ⟨hlt', by norm_num⟩, hflat, hdA, (div_mod_two hlt).1, (div_mod_two hlt).2, Nat.zero_div,
        Nat.zero_mod]
      rfl
    rw [hJv', hK]
    simp only [nfJ, nfParts]
    ring
  have rhs : ∑ c ∈ Finset.range (vacDim R.dim t.2.1 * vacDim R.dim t.2.2),
      (evenAug s lay).mat A Jslot a c * fkron (vacDim R.dim t.2.1) 1 (vacDim R.dim t.2.2) 1
        (vacM ((evenAug s lay).mat A) t.2.1) (vacM ((evenAug s lay).mat A) t.2.2) c 0 =
      sumOver R.dim (vacWord vB) (fun yB => sumOver R.dim (vacWord vA) (fun yA =>
        κ * E.K.complexEmbedding (J.eval (I.replayTable FD typing).alphabet ws o
            (expandI E.dim wl (vacWord vB) yB ++ expandI E.dim wl (vacWord vA) yA)) *
          (factorScale (E := E) St Cat ws true vb * vacM ((evenAug s lay).mat A) vB
            (flatOf (dimsOf R.dim (vacWord vB)) yB) 0) *
          (factorScale (E := E) St Cat ws false va * vacM ((evenAug s lay).mat A) vA
            (flatOf (dimsOf R.dim (vacWord vA)) yA) 0))) := by
    rw [hprod, ← sumOver_eq_flat R.dim _ (termWord t), htw, sumOver_append_word]
    exact sumOver_congr _ _ fun yB vyB => sumOver_congr _ _ fun yA vyA => term yB yA vyB vyA
  rw [rhs]
  -- the owner as a double sum over the words of the factors
  have hold : ∀ x ∈ vb.tgt ws ++ va.tgt ws, x.1 ∈ E.oldLetters := by
    intro x hx
    rw [← wB, ← wA, ← expandW_append] at hx
    exact expandW_old W _ x hx
  rw [sumOver_dim_congr _ (fun x hx => replay_dim x.1 (hold x hx)), map_sumOver, sumOver_append_word,
    ← sumOver_mul_left]
  rw [← wB, ← sumOver_cert W _ lB]
  refine sumOver_congr _ _ fun yB vyB => ?_
  rw [← wA, ← sumOver_cert W _ lA, ← sumOver_mul_left]
  refine sumOver_congr _ _ fun yA vyA => ?_
  have hlB : (expandI E.dim wl (vacWord vB) yB).length = (expandW wl (vacWord vB)).length :=
    length_expandI _ _ (valid_length vyB)
  have fB := factor_value W V hvb yB vyB
  have fA := factor_value W V hva yA vyA
  rw [← hvB] at fB
  rw [← hvA] at fA
  rw [List.take_left' hlB, List.drop_left' hlB, fB, fA]
  simp only [map_mul]
  ring

end SymPlGH.Decision.Even.Exist
