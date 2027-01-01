module

public import SymPlGH.Decision.Even.Exist.WordFill
public import SymPlGH.Decision.Even.Exist.NativeRecipes
public import SymPlGH.Decision.Even.Exist.NativeBank
public import SymPlGH.Decision.Even.Exist.CouponLaws

/-!
# The generators of an even certificate are members of its native class

Lemma 14.20, with the fills of the certificate of Theorem 42.2. A slot of
the certificate between two words of whole letters, read at the expanded coordinates as a native map of the replay table,
is a member of the native class of the remainders between the two words (`RemData.mem_nc_slot`). Hence every listed
generator kind is a member:

* the maps `J` of the coupons in normal form (`RemData.mem_nc_nf`);
* the vacua of the currents, the products and the transports of the banks (`RemData.mem_nc_vac`,
  `RemData.mem_nc_prod`, `RemData.mem_nc_trans`);
* the cups of the whole letters (`RemData.mem_nc_cup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct Matrix
open SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert
open scoped Matrix Kronecker BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable {E : EvenTableLetters D DL DR C} {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {R : EvenRoles}
  {wl : ℕ → Word}

/-- Under the whole fill the role dimensions of a word of letters are its whole dimensions. -/
theorem dimsOf_whole (W : WholeFill E wl s lay R A) {Wd : Word} (h : ∀ a ∈ Wd, a.1 < R.letters.length) :
    dimsOf R.dim Wd = dimsOf (wholeDim E.dim wl) Wd := by
  unfold dimsOf
  exact List.map_congr_left fun a ha => W.dim a.1 (h a ha)

/-- Under the whole fill an index valid for the whole dimensions is valid for the role dimensions. -/
theorem valid_whole (W : WholeFill E wl s lay R A) {Wd : Word} (h : ∀ a ∈ Wd, a.1 < R.letters.length)
    {y : List ℕ} (hy : Valid (wholeDim E.dim wl) Wd y) : Valid R.dim Wd y :=
  valid_dim_congr (fun a ha => (W.dim a.1 (h a ha)).symm) hy

namespace RemData

variable (Q : RemData E) (K : KindObjs D.residuePalette) (Mi : MirrorData D.residuePalette) {nN : ℕ}

/-- **A slot between two words of whole letters, read at the expanded coordinates as a native map, is a member of the
native class of the certificate.** -/
theorem mem_nc_slot (hQ : Q.Letters wl nN R.letters.length) (W : WholeFill E wl s lay R A) {Wd Wd' : Word}
    (hW : ∀ a ∈ Wd, a.1 < R.letters.length) (hW' : ∀ a ∈ Wd', a.1 < R.letters.length)
    {f : List ℕ → List ℕ → ℂ} (hf : NativeE E (expandW wl Wd) (expandW wl Wd') f) {k : ℕ}
    (hk : k < s.mats.length) (hrows : s.rows k = wdim R Wd') (hcols : s.cols k = wdim R Wd)
    (hM : ∀ y x, Valid R.dim Wd' y → Valid R.dim Wd x →
      (evenAug s lay).mat A k (flatOf (dimsOf R.dim Wd') y) (flatOf (dimsOf R.dim Wd) x) =
        f (expandI E.dim wl Wd' y) (expandI E.dim wl Wd x)) :
    s.mat A k ∈ ((Q.family K).nc Mi).N (remLtrs (Wd.map (pieceRem nN))) (remLtrs (Wd'.map (pieceRem nN))) := by
  have hd := dimsOf_whole W hW
  have hd' := dimsOf_whole W hW'
  refine Q.mem_nc_letters K Mi hQ hW hW' hf ?_ fun ys xs vy vx => ?_
  · have hb : Boxed (s.rows k) (s.cols k) (s.mat A k) := boxed_fbox (s.rows k) (s.cols k) (A k)
    rw [hrows, hcols, wdim, wdim, hd, hd'] at hb
    exact hb
  · rw [← hd, ← hd', ← evenAug_mat_old s lay A hk]
    exact hM ys xs (valid_whole W hW' vy) (valid_whole W hW vx)

/-! ### The maps of the coupons in normal form -/

variable {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat] {I : EvenTableInputs E St Cat}
  {FD : I.FieldDecoderSquares} {typing : RouteTyping} {vacOf : ∀ s, TableBank DL DR s → Letter × ℕ}

/-- **The map of a coupon in normal form is a member of the native class** (Lemma 14.20). -/
theorem mem_nc_nf (hQ : Q.Letters wl nN R.letters.length) (W : WholeFill E wl s lay R A)
    (V : VacFill E vacOf wl s lay R A) {ws : WordProgram}
    (hws : ∀ w < ws.length, ∀ a ∈ ws.word w, a.1 ∈ E.oldLetters) {r : Expr} (hw : r.Within ws.length)
    (hl : ∀ l ∈ r.labels, l ∈ (I.replayTable FD typing).oldLabels) {P : Word} (hty : RecipeTyped ws r P)
    (hnf : (I.replayTable FD typing).OwnerNormalForm ws r) {κ : ℂ} {cp : NFCoupon}
    (F : NFFill (I := I) (FD := FD) (typing := typing) vacOf wl s lay R A ws r P κ cp)
    (hsize : ∀ t ∈ cp.2.2, t.1 < s.mats.length ∧ s.rows t.1 = wdim R cp.1 ∧ s.cols t.1 = wdim R (termWord t)) :
    ∀ t ∈ cp.2.2, s.mat A t.1 ∈ ((Q.family K).nc Mi).N (remLtrs ((termWord t).map (pieceRem nN)))
      (remLtrs (cp.1.map (pieceRem nN))) := by
  obtain ⟨Jslot, hcp, hJ⟩ := F.slot
  intro t ht
  rw [hcp, List.mem_singleton] at ht
  subst ht
  obtain ⟨hk, hrows, hcols⟩ := hsize _ (by rw [hcp]; exact List.mem_singleton_self _)
  have hM : ∀ y x, Valid R.dim cp.1 y → Valid R.dim (termWord (nfTerm (E := E) St Cat vacOf ws r Jslot)) x →
      (evenAug s lay).mat A Jslot (flatOf (dimsOf R.dim cp.1) y)
        (flatOf (dimsOf R.dim (termWord (nfTerm (E := E) St Cat vacOf ws r Jslot))) x) =
        nfJ I FD typing ws r κ (expandI E.dim wl cp.1 y)
          (expandI E.dim wl (termWord (nfTerm (E := E) St Cat vacOf ws r Jslot)) x) := by
    intro y x vy vx
    rw [hJ _ (flat_lt_of_valid vy) _ (flat_lt_of_valid vx), unflat_flatOf (valid_forall₂ vy),
      unflat_flatOf (valid_forall₂ vx)]
  have hnf0 := hnf
  obtain ⟨vb, va, J, rfl, -, -, -⟩ := hnf0
  set tw := termWord (nfTerm (E := E) St Cat vacOf ws (.comp (.tensor vb va) J) Jslot) with htw
  have hlet : ∀ a ∈ cp.1, a.1 < R.letters.length := F.letters
  rcases hkB : factorKind (E := E) St Cat ws true vb with _ | kB
  · have h0 : factorScale (E := E) St Cat ws true (nfParts (.comp (.tensor vb va) J)).1 *
        factorScale (E := E) St Cat ws false (nfParts (.comp (.tensor vb va) J)).2.1 = 0 := by
      simp [nfParts, factorScale, hkB]
    have hvB : vacWord (factorVac (E := E) St Cat vacOf ws true vb) = [] := by simp [factorVac, hkB, vacWord]
    have hX : ∀ a ∈ tw, a.1 < R.letters.length := by
      intro a ha
      simp only [htw, nfTerm, nfParts, termWord, hvB, List.nil_append] at ha
      rcases hkA : factorKind (E := E) St Cat ws false va with _ | kA
      · simp [factorVac, hkA, vacWord] at ha
      · exact (factor_word V hkA).2 a ha
    exact Q.mem_nc_slot K Mi hQ W hX hlet (NativeE.zero _ _) hk hrows hcols fun y x vy vx =>
      (hM y x vy vx).trans (nfJ_zero h0 _ _)
  rcases hkA : factorKind (E := E) St Cat ws false va with _ | kA
  · have h0 : factorScale (E := E) St Cat ws true (nfParts (.comp (.tensor vb va) J)).1 *
        factorScale (E := E) St Cat ws false (nfParts (.comp (.tensor vb va) J)).2.1 = 0 := by
      simp [nfParts, factorScale, hkA]
    have hvA : vacWord (factorVac (E := E) St Cat vacOf ws false va) = [] := by simp [factorVac, hkA, vacWord]
    have hX : ∀ a ∈ tw, a.1 < R.letters.length := by
      intro a ha
      simp only [htw, nfTerm, nfParts, termWord, hvA, List.append_nil] at ha
      exact (factor_word V hkB).2 a ha
    exact Q.mem_nc_slot K Mi hQ W hX hlet (NativeE.zero _ _) hk hrows hcols fun y x vy vx =>
      (hM y x vy vx).trans (nfJ_zero h0 _ _)
  obtain ⟨wB, lB⟩ := factor_word V hkB
  obtain ⟨wA, lA⟩ := factor_word V hkA
  have hty' := hty
  obtain ⟨⟨-, -, hsrc⟩, -, htgt⟩ := hty'
  have hX : ∀ a ∈ tw, a.1 < R.letters.length := by
    intro a ha
    simp only [htw, nfTerm, nfParts, termWord, List.mem_append] at ha
    exact ha.elim (lB a) (lA a)
  have hXw : expandW wl tw = J.src ws := by
    simp only [htw, nfTerm, nfParts, termWord]
    rw [expandW_append, wB, wA]
    exact hsrc
  have hYw : expandW wl cp.1 = J.tgt ws := F.word.trans htgt.symm
  have hf := nativeE_nfJ I FD typing Mi ws hws hw hl hty.1 hnf κ
  change NativeE E (J.src ws) (J.tgt ws) _ at hf
  rw [← hXw, ← hYw] at hf
  exact Q.mem_nc_slot K Mi hQ W hX hlet hf hk hrows hcols hM

/-! ### The maps of the banks -/

variable {BD : BankDuals E} {B : BankRoles}

/-- The flat index of `[a₁, a₂]` with dimensions `[d₁, d₂]` is `a₁ d₂ + a₂`. -/
theorem flatOf_two (d₁ d₂ a₁ a₂ : ℕ) : flatOf [d₁, d₂] [a₁, a₂] = a₁ * d₂ + a₂ := by
  simp [flatOf]

/-- For `a₂ < d`, `(a₁ d + a₂) / d = a₁` and `(a₁ d + a₂) % d = a₂`. -/
theorem div_mod_pair {a₁ a₂ d : ℕ} (h : a₂ < d) : (a₁ * d + a₂) / d = a₁ ∧ (a₁ * d + a₂) % d = a₂ := by
  have hd : 0 < d := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt h, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

/-- Every listed bank current is the bank letter of a table bank of its shore. -/
theorem bank_of_cur (F : BankFill E BD wl s lay R B A) {m : BankCur} (hm : m ∈ B.curs) :
    ∃ M : TableBank DL DR m.1, m.2.1.1 < R.letters.length ∧ wl m.2.1.1 = [(E.bankN m.1 M, false)] ∧
      labOf wl m.2.1.1 = E.bankN m.1 M := by
  obtain ⟨hx, hwl, ⟨M, hM⟩, -⟩ := F.cur m hm
  exact ⟨M, hx, by rw [hwl, ← hM], hM.symm⟩

/-- **The vacuum of a current is a member of the native class** (Section 14 and Theorem 42.2). -/
theorem mem_nc_vac (hQ : Q.Letters wl nN R.letters.length) (W : WholeFill E wl s lay R A)
    (F : BankFill E BD wl s lay R B A) {m : BankCur} (hm : m ∈ B.curs) (hk : m.2.2.1 < s.mats.length)
    (hrows : s.rows m.2.2.1 = wdim R (curWord m)) (hcols : s.cols m.2.2.1 = 1) :
    s.mat A m.2.2.1 ∈ ((Q.family K).nc Mi).N [] (remLtrs ((curWord m).map (pieceRem nN))) := by
  obtain ⟨M, hx, hwl, hlab⟩ := bank_of_cur F hm
  have hcol := (F.cur m hm).2.2.2
  have hW' : ∀ a ∈ curWord m, a.1 < R.letters.length := by
    intro a ha
    simp only [curWord, List.mem_singleton] at ha
    rw [ha]
    exact hx
  have hf : NativeE E (expandW wl []) (expandW wl (curWord m))
      (fun y _ => vacN E m.1 (E.bankN m.1 M) m.2.1.2 (y.headD 0)) := by
    show NativeE E [] (expandW wl [m.2.1]) _
    rw [expandW_one' hwl]
    exact nativeE_vac m.1 M m.2.1.2
  refine Q.mem_nc_slot K Mi hQ W (Wd := []) (fun a ha => absurd ha List.not_mem_nil) hW' hf hk hrows
    (by rw [hcols]; rfl) fun y x vy vx => ?_
  obtain ⟨a, rfl, ha⟩ := valid_one_letter (show Valid R.dim [m.2.1] y from vy)
  have e1 : flatOf (dimsOf R.dim (curWord m)) [a] = a := flatOf_dims_single _ _ _
  have e2 : expandI E.dim wl (curWord m) [a] = [a] := expandI_one' hwl a
  rw [valid_nil_eq vx, e1, flatOf_nil_dims, hcol a ha, e2, hlab]
  rfl

/-- **The product of two currents is a member of the native class** (Section 14). -/
theorem mem_nc_prod (hQ : Q.Letters wl nN R.letters.length) (W : WholeFill E wl s lay R A)
    (F : BankFill E BD wl s lay R B A) {p : BankProd} (hp : p ∈ B.prods) (hk : p.2.2.2.1 < s.mats.length)
    (hrows : s.rows p.2.2.2.1 = wdim R (curWord (B.cur p.2.2.1)))
    (hcols : s.cols p.2.2.2.1 = wdim R (curWord (B.cur p.1) ++ curWord (B.cur p.2.1))) :
    s.mat A p.2.2.2.1 ∈ ((Q.family K).nc Mi).N
      (remLtrs ((curWord (B.cur p.1) ++ curWord (B.cur p.2.1)).map (pieceRem nN)))
      (remLtrs ((curWord (B.cur p.2.2.1)).map (pieceRem nN))) := by
  obtain ⟨h₁, h₂, h₃, hs₂, -, ho₃, hlab₃, hslot, -⟩ := F.prod p hp
  obtain ⟨M₁, hx₁, hwl₁, hlab₁⟩ := bank_of_cur F h₁
  obtain ⟨hx₂, hwl₂, hb₂, -⟩ := F.cur _ h₂
  obtain ⟨hx₃, hwl₃, -, -⟩ := F.cur _ h₃
  rw [hs₂] at hb₂
  obtain ⟨M₂, hM₂⟩ := hb₂
  have hwl₂' : wl (B.cur p.2.1).2.1.1 = [(E.bankN (B.cur p.1).1 M₂, false)] := by rw [hwl₂, ← hM₂]
  have hwl₃' : wl (B.cur p.2.2.1).2.1.1 = [(prodOutN BD (B.cur p.1).1 (E.bankN (B.cur p.1).1 M₁)
      (B.cur p.1).2.1.2 (E.bankN (B.cur p.1).1 M₂) (B.cur p.2.1).2.1.2, false)] := by
    rw [hwl₃, hlab₃, hlab₁, ← hM₂]
  have hW : ∀ a ∈ curWord (B.cur p.1) ++ curWord (B.cur p.2.1), a.1 < R.letters.length := by
    intro a ha
    simp only [curWord, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hx₁
    · exact hx₂
  have hW' : ∀ a ∈ curWord (B.cur p.2.2.1), a.1 < R.letters.length := by
    intro a ha
    simp only [curWord, List.mem_singleton] at ha
    rw [ha]
    exact hx₃
  have hf := nativeE_prodN Mi BD (B.cur p.1).1 M₁ (B.cur p.1).2.1.2 M₂ (B.cur p.2.1).2.1.2
  have hf' : NativeE E (expandW wl (curWord (B.cur p.1) ++ curWord (B.cur p.2.1))) (expandW wl (curWord (B.cur p.2.2.1)))
      (prodN BD (B.cur p.1).1 (E.bankN (B.cur p.1).1 M₁) (B.cur p.1).2.1.2 (E.bankN (B.cur p.1).1 M₂)
        (B.cur p.2.1).2.1.2) := by
    show NativeE E (expandW wl [(B.cur p.1).2.1, (B.cur p.2.1).2.1]) (expandW wl [(B.cur p.2.2.1).2.1]) _
    rw [expandW_two hwl₁ hwl₂', expandW_one' hwl₃', ho₃]
    exact hf
  refine Q.mem_nc_slot K Mi hQ W hW hW' hf' hk hrows hcols fun y x vy vx => ?_
  obtain ⟨c, rfl, hc⟩ := valid_one_letter (show Valid R.dim [(B.cur p.2.2.1).2.1] y from vy)
  obtain ⟨a₁, a₂, rfl, ha₁, ha₂⟩ := valid_two_letters (show Valid R.dim [(B.cur p.1).2.1, (B.cur p.2.1).2.1] x from vx)
  have hx : flatOf (dimsOf R.dim (curWord (B.cur p.1) ++ curWord (B.cur p.2.1))) [a₁, a₂] =
      a₁ * R.dim (B.cur p.2.1).2.1.1 + a₂ := by
    simp [curWord, dimsOf, flatOf]
  have e1 : flatOf (dimsOf R.dim (curWord (B.cur p.2.2.1))) [c] = c := flatOf_dims_single _ _ _
  have e2 : expandI E.dim wl (curWord (B.cur p.2.2.1)) [c] = [c] := expandI_one' hwl₃' c
  rw [e1, hx, hslot c hc _ (by nlinarith), (div_mod_pair ha₂).1, (div_mod_pair ha₂).2, e2]
  show _ = prodN BD _ _ _ _ _ [c] (expandI E.dim wl [(B.cur p.1).2.1, (B.cur p.2.1).2.1] [a₁, a₂])
  rw [expandI_two hwl₁ hwl₂', hlab₁, ← hM₂]

/-- **The transport of a current through a whole letter is a member of the native class** (Section 14). -/
theorem mem_nc_trans (hQ : Q.Letters wl nN R.letters.length) (W : WholeFill E wl s lay R A)
    (F : BankFill E BD wl s lay R B A) {t : BankTrans} (ht : t ∈ B.trans) (hk : t.2.2.2.1 < s.mats.length)
    (hrows : s.rows t.2.2.2.1 = wdim R (curWord (B.cur t.2.2.1) ++ [t.1]))
    (hcols : s.cols t.2.2.2.1 = wdim R ([t.1] ++ curWord (B.cur t.2.1))) :
    s.mat A t.2.2.2.1 ∈ ((Q.family K).nc Mi).N (remLtrs (([t.1] ++ curWord (B.cur t.2.1)).map (pieceRem nN)))
      (remLtrs ((curWord (B.cur t.2.2.1) ++ [t.1]).map (pieceRem nN))) := by
  obtain ⟨hy, h₁, h₂, hs₂, ho₂, hlab₂, hslot, -⟩ := F.trans t ht
  obtain ⟨M, hx₁, hwl₁, hlab₁⟩ := bank_of_cur F h₁
  obtain ⟨hx₂, hwl₂, -, -⟩ := F.cur _ h₂
  have hwl₂' : wl (B.cur t.2.2.1).2.1.1 = [(transOutN BD (wholeWord wl t.1) (B.cur t.2.1).1
      (E.bankN (B.cur t.2.1).1 M) (B.cur t.2.1).2.1.2, false)] := by
    rw [hwl₂, hlab₂, hlab₁]
  have hW : ∀ a ∈ [t.1] ++ curWord (B.cur t.2.1), a.1 < R.letters.length := by
    intro a ha
    simp only [curWord, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hy
    · exact hx₁
  have hW' : ∀ a ∈ curWord (B.cur t.2.2.1) ++ [t.1], a.1 < R.letters.length := by
    intro a ha
    simp only [curWord, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hx₂
    · exact hy
  have hold : ∀ a ∈ wholeWord wl t.1, a.1 ∈ E.oldLetters := wholeWord_old W t.1
  have hf := nativeE_transN Mi BD (wholeWord wl t.1) hold (B.cur t.2.1).1 M (B.cur t.2.1).2.1.2
  have hf' : NativeE E (expandW wl ([t.1] ++ curWord (B.cur t.2.1))) (expandW wl (curWord (B.cur t.2.2.1) ++ [t.1]))
      (transN BD (wholeWord wl t.1) (B.cur t.2.1).1 (E.bankN (B.cur t.2.1).1 M) (B.cur t.2.1).2.1.2) := by
    show NativeE E (expandW wl [t.1, (B.cur t.2.1).2.1]) (expandW wl [(B.cur t.2.2.1).2.1, t.1]) _
    rw [expandW_transIn hwl₁, expandW_transOut hwl₂' ho₂]
    exact hf
  refine Q.mem_nc_slot K Mi hQ W hW hW' hf' hk hrows hcols fun y x vy vx => ?_
  obtain ⟨a, e, rfl, ha, he⟩ := valid_two_letters (show Valid R.dim [(B.cur t.2.2.1).2.1, t.1] y from vy)
  obtain ⟨e', b, rfl, he', hb⟩ := valid_two_letters (show Valid R.dim [t.1, (B.cur t.2.1).2.1] x from vx)
  have hy' : flatOf (dimsOf R.dim (curWord (B.cur t.2.2.1) ++ [t.1])) [a, e] = a * R.dim t.1.1 + e := by
    simp [curWord, dimsOf, flatOf]
  have hx' : flatOf (dimsOf R.dim ([t.1] ++ curWord (B.cur t.2.1))) [e', b] =
      e' * R.dim (B.cur t.2.1).2.1.1 + b := by
    simp [curWord, dimsOf, flatOf]
  rw [hy', hx', hslot _ (by nlinarith) _ (by nlinarith), (div_mod_pair he).1, (div_mod_pair he).2,
    (div_mod_pair hb).1, (div_mod_pair hb).2, hlab₁]
  show _ = transN BD _ _ _ _ (expandI E.dim wl [(B.cur t.2.2.1).2.1, t.1] [a, e])
    (expandI E.dim wl [t.1, (B.cur t.2.1).2.1] [e', b])
  rw [expandI_transOut hwl₂', expandI_transIn hwl₁]

/-! ### The cups of the whole letters -/

/-- The cup condition on the whole indices of `a` and `a'` holds exactly when `a = a'`. -/
theorem cupCond_iff (x : ℕ) {a a' : ℕ} (ha : a < wholeDim E.dim wl x) (ha' : a' < wholeDim E.dim wl x) (b : Bool) :
    (wholeIdx E.dim wl (x, b) a ++ wholeIdx E.dim wl (x, !b) a').drop (wl x).length =
      ((wholeIdx E.dim wl (x, b) a ++ wholeIdx E.dim wl (x, !b) a').take (wl x).length).reverse ↔ a = a' := by
  have hl : ∀ c, (unflat (dimsOf E.dim (wl x)) c).length = (wl x).length := fun c => by
    rw [length_unflat]; simp [dimsOf]
  cases b
  · simp only [wholeIdx, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
    rw [List.drop_left' (hl a), List.take_left' (hl a)]
    constructor
    · intro h; exact (unflat_inj ha' ha (List.reverse_injective h)).symm
    · intro h; rw [h]
  · simp only [wholeIdx, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [List.drop_left' (by rw [List.length_reverse, hl a]), List.take_left' (by rw [List.length_reverse, hl a]),
      List.reverse_reverse]
    constructor
    · intro h; exact (unflat_inj ha' ha h).symm
    · intro h; rw [h]

/-- **The cup of a whole letter is a member of the native class** (Lemma 14.20, the coordinate cups). -/
theorem mem_nc_cup (hQ : Q.Letters wl nN R.letters.length) (W : WholeFill E wl s lay R A) {x : ℕ}
    (hx : x < R.letters.length) (b : Bool) {k : ℕ} (hk : k < s.mats.length)
    (hrows : s.rows k = wdim R [(x, b), (x, !b)]) (hcols : s.cols k = 1)
    (hval : ∀ a < R.dim x, ∀ a' < R.dim x, (evenAug s lay).mat A k (a * R.dim x + a') 0 = if a = a' then 1 else 0) :
    s.mat A k ∈ ((Q.family K).nc Mi).N [] (remLtrs ([(x, b), (x, !b)].map (pieceRem nN))) := by
  have hW' : ∀ a ∈ [(x, b), (x, !b)], a.1 < R.letters.length := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact hx
  have hf : NativeE E (expandW wl []) (expandW wl [(x, b), (x, !b)])
      (fun o _ => if o.drop (wl x).length = (o.take (wl x).length).reverse then 1 else 0) := by
    cases b
    · have h := NativeE.cup (E := E) (WordNode.dualWord (wl x))
      rw [dualWord_dualWord, length_dualWord''] at h
      show NativeE E [] (wl x ++ (WordNode.dualWord (wl x) ++ [])) _
      rw [List.append_nil]
      exact h
    · have h := NativeE.cup (E := E) (wl x)
      show NativeE E [] (WordNode.dualWord (wl x) ++ (wl x ++ [])) _
      rw [List.append_nil]
      exact h
  refine Q.mem_nc_slot K Mi hQ W (Wd := []) (fun a ha => absurd ha List.not_mem_nil) hW' hf hk hrows
    (by rw [hcols]; rfl) fun y z vy vz => ?_
  obtain ⟨a, a', rfl, ha, ha'⟩ := valid_two_letters vy
  rw [valid_nil_eq vz, flatOf_nil_dims]
  have hy : flatOf (dimsOf R.dim [(x, b), (x, !b)]) [a, a'] = a * R.dim x + a' := by simp [dimsOf, flatOf]
  rw [hy, hval a ha a' ha']
  have hd : R.dim x = wholeDim E.dim wl x := W.dim x hx
  rw [hd] at ha ha'
  have he : expandI E.dim wl [(x, b), (x, !b)] [a, a'] = wholeIdx E.dim wl (x, b) a ++ wholeIdx E.dim wl (x, !b) a' := by
    simp [expandI]
  show _ = if (expandI E.dim wl [(x, b), (x, !b)] [a, a']).drop (wl x).length =
      ((expandI E.dim wl [(x, b), (x, !b)] [a, a']).take (wl x).length).reverse then 1 else 0
  rw [he]
  have hc := cupCond_iff x ha ha' b
  by_cases h : a = a'
  · rw [ite_eq_left h, ite_eq_left (hc.2 h)]
  · rw [ite_eq_right h, ite_eq_right (fun e => h (hc.1 e))]

end RemData

end SymPlGH.Decision.Even.Exist
