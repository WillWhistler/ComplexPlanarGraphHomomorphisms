module

public import SymPlGH.Decision.Even.Exist.CertFrameBuild
public import SymPlGH.Decision.Even.Exist.CertFrameBlocks
public import SymPlGH.Decision.Even.Exist.EntranceDims

/-!
# The frame and the matrices of the construction at FRT

Theorem 42.2, the construction at FRT: the numbers, the words of the
letters and the matrices of the even certificate constructed from the letters of the table, its bank duals, the
entrance coupons and a choice of vertex coupons.

* The bank letters of a shore are numbered (`bankNum`, `bankLab`); a table letter of the bank of a shore has the number
  `bankIdx`, and the vacuum of a bank letter is its current in the second orientation (`vacIdx`).
* The words of the letters (`consWl`): the strings of the grades of both shores, the one-letter words of the bank
  letters of both shores, and the decoder words of the states of the vertex coupons.
* The numbers of the construction (`consNums`): the outputs of the products and transports are the bank letters of
  the products and transports of the banks, the terms are the terms of the owners, the dimensions of the letters are
  those of their words.
* The matrices (`consM`): the table, the entrance, the coupons, the banks, the cups, the pieces, the blocks and the
  completion generators.
* `cplValues_congr`: the values of the completion generators read only the Hadamard slot and the block slots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Run
open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Decision.Branch SymPlGH.NativeOwner
open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  {I : EvenTableInputs E St Cat} {FD : I.FieldDecoderSquares} {typing : RouteTyping}
  {block : ℕ → ℕ → D.presentation.field.K} {field : Bool → ℕ → ℕ → D.presentation.field.K}

namespace Construction

/-! ### The bank letters -/

variable (DL DR) in
/-- The number of bank letters of a shore. -/
abbrev nBank (s : Bool) : ℕ := Fintype.card (TableBank DL DR s)

/-- Each shore has a table bank. -/
theorem nonempty_tableBank (s : Bool) : Nonempty (TableBank DL DR s) := by
  cases s
  · exact nonempty_labelL
  · exact nonempty_labelR

/-- Each shore has a positive number of banks. -/
theorem nBank_pos (s : Bool) : 0 < nBank DL DR s := Fintype.card_pos_iff.mpr (nonempty_tableBank s)

variable (DL DR) in
/-- The bank letter of a number of a shore. -/
def bankLab (s : Bool) (m : ℕ) : TableBank DL DR s :=
  if h : m < nBank DL DR s then (Fintype.equivFin (TableBank DL DR s)).symm ⟨m, h⟩
  else Classical.choice (nonempty_tableBank s)

variable (DL DR) in
/-- The number of a bank letter of a shore. -/
def bankNum (s : Bool) (M : TableBank DL DR s) : ℕ := (Fintype.equivFin (TableBank DL DR s) M).val

omit [Nonempty (Fin q)] in
/-- The number of every bank table is below the number of bank tables. -/
theorem bankNum_lt (s : Bool) (M : TableBank DL DR s) : bankNum DL DR s M < nBank DL DR s :=
  (Fintype.equivFin _ M).isLt

/-- The bank table with the number of `M` is `M`. -/
theorem bankLab_bankNum (s : Bool) (M : TableBank DL DR s) : bankLab DL DR s (bankNum DL DR s M) = M := by
  unfold bankLab bankNum
  rw [dite_eq_left (Fintype.equivFin _ M).isLt]
  simp

variable (E) in
/-- The number of the bank letter of a table letter of the bank of a shore, zero off the bank. -/
def bankIdx (s : Bool) (x : ℕ) : ℕ := if h : ∃ M, E.bankN s M = x then bankNum DL DR s h.choose else 0

/-- Every bank index is below the number of bank tables. -/
theorem bankIdx_lt (s : Bool) (x : ℕ) : bankIdx E s x < nBank DL DR s := by
  unfold bankIdx
  split_ifs
  · exact bankNum_lt s _
  · exact nBank_pos s

/-- The bank letter of the table at the bank index of a strand bank letter is that letter. -/
theorem bankN_bankIdx {s : Bool} {x : ℕ}
    (hx : x ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) :
    E.bankN s (bankLab DL DR s (bankIdx E s x)) = x := by
  have h : ∃ M, E.bankN s M = x := hx
  unfold bankIdx
  rw [dite_eq_left h, bankLab_bankNum]
  exact h.choose_spec

/-- Every bank letter is an old letter. -/
theorem bankN_old (s : Bool) (M : TableBank DL DR s) : E.bankN s M ∈ E.oldLetters :=
  (E.mem_oldLetters _).mpr ⟨_, rfl⟩

/-- The one-letter word of a bank letter is based at the source one. -/
theorem chain_bankN (s : Bool) (M : TableBank DL DR s) : PathChain E.letterPath 1 [(E.bankN s M, false)] := by
  simp only [PathChain, EvenTableLetters.bankN, bankLetter, E.letterPath_index]
  cases s <;> exact ⟨rfl, rfl⟩

variable (DL DR) in
/-- **The vacuum of a bank letter**: its current in the second orientation. -/
def vacIdx (s : Bool) (M : TableBank DL DR s) : ℕ :=
  2 * ((if s then nBank DL DR false else 0) + bankNum DL DR s M) + 1

/-! ### The words of the letters -/

variable (E) in
/-- **The words of the letters**: the strings of the grades of the shore `L`, then of the shore `R`, the one-letter
words of the bank letters of `L`, then of `R`, the decoder words of the states of the vertex coupons of `L`, then of
`R`. -/
def consWl (ent : EntranceCoupons (I.replayTable FD typing) E.ι block field)
    (vsel : Bool → List (ℕ × ℕ × ℕ × ℂ)) (x : ℕ) : Word :=
  if x < ent.N then ent.str false (x + 1)
  else if x < 2 * ent.N then ent.str true (x - ent.N + 1)
  else if x < 2 * ent.N + nBank DL DR false then [(E.bankN false (bankLab DL DR false (x - 2 * ent.N)), false)]
  else if x < 2 * ent.N + nBank DL DR false + nBank DL DR true then
    [(E.bankN true (bankLab DL DR true (x - 2 * ent.N - nBank DL DR false)), false)]
  else if x < 2 * ent.N + nBank DL DR false + nBank DL DR true + (vsel false).length then
    ent.zword false ((vsel false).getD (x - 2 * ent.N - nBank DL DR false - nBank DL DR true) default).2.2.1
  else if x < 2 * ent.N + nBank DL DR false + nBank DL DR true + (vsel false).length + (vsel true).length then
    ent.zword true ((vsel true).getD
      (x - 2 * ent.N - nBank DL DR false - nBank DL DR true - (vsel false).length) default).2.2.1
  else []

/-! ### The numbers -/

variable (E) in
/-- **The numbers of the construction**: the outputs of the products and transports are the numbers of the bank
letters of the products and transports of the banks, the terms of the coupons are the terms of their owners, the
dimensions of the letters are those of their words. -/
def consNums (BD : BankDuals E) (ent : EntranceCoupons (I.replayTable FD typing) E.ι block field)
    (vsel : Bool → List (ℕ × ℕ × ℕ × ℂ)) (q₀ nN : ℕ) (ndim : ℕ → ℕ) (bm : ℕ → ℕ → ℕ) (bcode : ℕ → ℕ → ℕ → ℕ)
    (path : ℕ → List (Letter × ℕ)) : FrameNums where
  q := q
  q₀ := q₀
  N := ent.N
  nB := nBank DL DR
  pOut s m₁ o₁ m₂ o₂ := bankIdx E s (prodOutN BD s (E.bankN s (bankLab DL DR s m₁)) o₁ (E.bankN s (bankLab DL DR s m₂)) o₂)
  tOut a s m o := bankIdx E s (transOutN BD (wholeWord (consWl E ent vsel) a) s (E.bankN s (bankLab DL DR s m)) o)
  jnT sh j := CertFrame.termIdx (E := E) St Cat (vacIdx DL DR) ent.fixedWords (ent.jn sh j)
  edgeT := CertFrame.termIdx (E := E) St Cat (vacIdx DL DR) ent.fixedWords ent.edge
  vsel sh := (vsel sh).map fun e =>
    (e.1, e.2.1, CertFrame.termIdx (E := E) St Cat (vacIdx DL DR) ent.fixedWords (ent.vnode sh e.2.2.1))
  ldim := wholeDim E.dim (consWl E ent vsel)
  nN := nN
  ndim := ndim
  bm := bm
  bcode := bcode
  path := path

section Nums

variable {BD : BankDuals E} {ent : EntranceCoupons (I.replayTable FD typing) E.ι block field}
  {vsel : Bool → List (ℕ × ℕ × ℕ × ℂ)} {q₀ nN : ℕ} {ndim : ℕ → ℕ} {bm : ℕ → ℕ → ℕ} {bcode : ℕ → ℕ → ℕ → ℕ}
  {path : ℕ → List (Letter × ℕ)}

local notation "U" => consNums E BD ent vsel q₀ nN ndim bm bcode path

/-- The built frame has `2N` string letters, one letter per bank table and one per selected vertex. -/
theorem nL_cons : (U).nL = 2 * ent.N + (nBank DL DR false + nBank DL DR true) + (vsel false).length +
    (vsel true).length := by
  simp [FrameNums.nL, FrameNums.nBT, FrameNums.nZ, consNums]

/-- The string letter of grade `j` on a shore is numbered `j - 1`, shifted by `N` on the right
    shore. -/
theorem xs_cons (sh : Bool) (j : ℕ) : (U).xs sh j = (if sh then ent.N else 0) + (j - 1) := rfl

/-- The bank letter `m` on a shore is numbered after the string letters and the left bank. -/
theorem bankX_cons (s : Bool) (m : ℕ) : (U).bankX s m = 2 * ent.N + (if s then nBank DL DR false else 0) + m := rfl

/-- The index of a vertex of a shore is the offset after the grades, the banks and the earlier
    shore. -/
theorem zX_cons (sh : Bool) (n : ℕ) : (U).zX sh n =
    2 * ent.N + (nBank DL DR false + nBank DL DR true) + (if sh then (vsel false).length else 0) + n := by
  simp [FrameNums.zX, FrameNums.nZ, FrameNums.nBT, consNums]

/-- **Every letter is a string, a bank letter or the letter of a vertex coupon.** -/
theorem letter_cases {x : ℕ} (hx : x < (U).nL) :
    (∃ sh j, 1 ≤ j ∧ j ≤ ent.N ∧ x = (U).xs sh j) ∨ (∃ s m, m < nBank DL DR s ∧ x = (U).bankX s m) ∨
      (∃ sh n, n < (vsel sh).length ∧ x = (U).zX sh n) := by
  rw [nL_cons] at hx
  by_cases h1 : x < ent.N
  · exact Or.inl ⟨false, x + 1, by omega, by omega, by rw [xs_cons]; simp⟩
  by_cases h2 : x < 2 * ent.N
  · exact Or.inl ⟨true, x - ent.N + 1, by omega, by omega, by rw [xs_cons]; simp; omega⟩
  by_cases h3 : x < 2 * ent.N + nBank DL DR false
  · exact Or.inr (Or.inl ⟨false, x - 2 * ent.N, by omega, by rw [bankX_cons]; simp; omega⟩)
  by_cases h4 : x < 2 * ent.N + nBank DL DR false + nBank DL DR true
  · exact Or.inr (Or.inl ⟨true, x - 2 * ent.N - nBank DL DR false, by omega, by rw [bankX_cons]; simp; omega⟩)
  by_cases h5 : x < 2 * ent.N + nBank DL DR false + nBank DL DR true + (vsel false).length
  · exact Or.inr (Or.inr ⟨false, x - 2 * ent.N - nBank DL DR false - nBank DL DR true, by omega,
      by rw [zX_cons]; simp; omega⟩)
  · exact Or.inr (Or.inr ⟨true, x - 2 * ent.N - nBank DL DR false - nBank DL DR true - (vsel false).length,
      by omega, by rw [zX_cons]; simp; omega⟩)

/-- The whole word of the string letter of grade `j` is the string of grade `j`. -/
theorem wl_xs {sh : Bool} {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ ent.N) : consWl E ent vsel ((U).xs sh j) = ent.str sh j := by
  unfold FrameNums.xs consWl
  show consWl E ent vsel ((if sh then ent.N else 0) + (j - 1)) = _
  unfold consWl
  cases sh
  · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
    rw [ite_eq_left (by omega)]
    congr 1
    omega
  · simp only [ite_true]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1
    omega

/-- The whole word of the bank letter `m` is the one-letter word of the bank table. -/
theorem wl_bank {s : Bool} {m : ℕ} (hm : m < nBank DL DR s) :
    consWl E ent vsel ((U).bankX s m) = [(E.bankN s (bankLab DL DR s m), false)] := by
  show consWl E ent vsel (2 * ent.N + (if s then nBank DL DR false else 0) + m) = _
  have key : ∀ y : ℕ, y = m → [(E.bankN s (bankLab DL DR s y), false)] =
      [(E.bankN s (bankLab DL DR s m), false)] := by rintro y rfl; rfl
  unfold consWl
  cases s
  · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    exact key _ (by omega)
  · simp only [ite_true]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    exact key _ (by omega)

/-- The whole word of the vertex letter `n` is the word of its selected vertex. -/
theorem wl_z {sh : Bool} {n : ℕ} (hn : n < (vsel sh).length) :
    consWl E ent vsel ((U).zX sh n) = ent.zword sh ((vsel sh).getD n default).2.2.1 := by
  show consWl E ent vsel (2 * ent.N + (nBank DL DR false + nBank DL DR true) +
    (if sh then ((vsel false).map fun e =>
      (e.1, e.2.1, CertFrame.termIdx (E := E) St Cat (vacIdx DL DR) ent.fixedWords (ent.vnode false e.2.2.1))).length
      else 0) + n) = _
  rw [List.length_map]
  have key : ∀ y : ℕ, y = n → ent.zword sh ((vsel sh).getD y default).2.2.1 =
      ent.zword sh ((vsel sh).getD n default).2.2.1 := by rintro y rfl; rfl
  unfold consWl
  cases sh
  · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    exact key _ (by omega)
  · simp only [ite_true]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]
    exact key _ (by omega)

/-- Letters beyond `nL` have empty whole words. -/
theorem wl_out {x : ℕ} (hx : (U).nL ≤ x) : consWl E ent vsel x = [] := by
  rw [nL_cons] at hx
  unfold consWl
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

/-- The letter of a current of the frame is the bank letter of its number. -/
theorem cur_letter (i : ℕ) :
    (2 * ent.N + i / 2) = (U).bankX ((U).shoreK (i / 2)) ((U).mK (i / 2)) := by
  have h : (U).off ((U).shoreK (i / 2)) ≤ i / 2 := by
    unfold FrameNums.off FrameNums.shoreK
    by_cases h : (U).nB false ≤ i / 2 <;> simp [h]
  unfold FrameNums.bankX FrameNums.mK
  show 2 * ent.N + i / 2 = 2 * ent.N + _ + _
  omega

/-- The vacuum index of a bank table is its current index with the dual flag. -/
theorem vacIdx_eq (s : Bool) (M : TableBank DL DR s) :
    vacIdx DL DR s M = (U).curIdx s (bankNum DL DR s M) true := by
  unfold vacIdx FrameNums.curIdx FrameNums.off
  rfl

/-- **The terms of the owners are well formed**: their vacua are the vacua of bank letters. -/
theorem termOK_termIdx (ws : WordProgram) (r : Expr) :
    (U).frame.TermOK (CertFrame.termIdx (E := E) St Cat (vacIdx DL DR) ws r) := by
  refine (U).termOK_of (fun i hi => ?_) (fun i hi => ?_)
  · simp only [CertFrame.termIdx, CertFrame.kIdx] at hi
    split at hi
    · next M _ =>
      obtain rfl := (Option.some.inj hi).symm
      exact ⟨bankNum DL DR true M, bankNum_lt true M, vacIdx_eq true M⟩
    · exact absurd hi (by simp)
  · simp only [CertFrame.termIdx, CertFrame.kIdx] at hi
    split at hi
    · next M _ =>
      obtain rfl := (Option.some.inj hi).symm
      exact ⟨bankNum DL DR false M, bankNum_lt false M, vacIdx_eq false M⟩
    · exact absurd hi (by simp)

end Nums

/-! ### The matrices -/

variable (E) (BD : BankDuals E) (ent : EntranceCoupons (I.replayTable FD typing) E.ι block field) (F : CertFrame)
  (wl : ℕ → Word) (vnv : Bool → ℕ → ℕ) (vμ : Bool → ℕ → ℂ) (z : ℂ) (blkM : ℕ → ℕ → ℕ → FM)
  (gnfd : ℕ → ℕ → DL.Label × DR.Label × (List ℕ → E.K.K) × ℂ)

/-- The matrices of the construction other than the pieces. -/
def consM₀ : SlotName → FM
  | .had => CertFrame.hadM E
  | .cross => CertFrame.crossM E
  | .pass x sh o => CertFrame.passM E wl x sh o
  | .ones => fun _ _ => 1
  | .one => fun _ _ => 1
  | .zeta => fun _ _ => z
  | .edge => CertFrame.edgeM ent F
  | .edgeJ => CertFrame.nfJM I FD typing wl F ent.fixedWords ent.edge (E.K.complexEmbedding (E.ι ent.econst))⁻¹
      F.edgeW F.edgeT
  | .unit _ _ => 0
  | .rdec i => CertFrame.rdecM E wl F i
  | .vdec sh n => CertFrame.vdecM I FD typing ent sh (vnv sh n)
  | .vec sh j => CertFrame.vecM ent sh j
  | .vecT sh j => CertFrame.vecTM ent sh j
  | .jnCol sh j => CertFrame.nfColM I FD typing wl F ent.fixedWords (ent.jn sh j) 1 (F.jnW sh j)
  | .jnJ sh j => CertFrame.nfJM I FD typing wl F ent.fixedWords (ent.jn sh j) 1 (F.jnW sh j) (F.jnT sh j)
  | .vnCol sh n => CertFrame.nfColM I FD typing wl F ent.fixedWords (ent.vnode sh (vnv sh n)) (vμ sh n) (F.vnW sh n)
  | .vnJ sh n => CertFrame.nfJM I FD typing wl F ent.fixedWords (ent.vnode sh (vnv sh n)) (vμ sh n) (F.vnW sh n)
      (F.vn sh n).2.2.2
  | .vac i => CertFrame.vacM E wl F i
  | .prodR p => CertFrame.prodM E BD wl F p
  | .prodS p => CertFrame.adjM (CertFrame.prodM E BD wl F p)
  | .transB t => CertFrame.transM E BD wl F t
  | .transS t => CertFrame.adjM (CertFrame.transM E BD wl F t)
  | .piece _ => 0
  | .cup x _ => CertFrame.cupM (F.dimL x)
  | .blk c l k => blkM c l k
  | .genCol g => CertFrame.genColM E wl F gnfd g
  | .genJ g t => CertFrame.genJM E wl F gnfd g t
  | .act _ => 0

/-- **The matrices of the construction**: the table, the entrance, the coupons, the banks, the cups, the blocks, the
completion generators, and the pieces read from the others. -/
def consM : SlotName → FM
  | .piece i => CertFrame.pieceM E F wl (consM₀ E BD ent F wl vnv vμ z blkM gnfd) i
  | n => consM₀ E BD ent F wl vnv vμ z blkM gnfd n

/-- The full matrix at a decoder name is that of the base matrices. -/
theorem fullM_decName (j : ℕ) :
    F.fullM (consM E BD ent F wl vnv vμ z blkM gnfd) (F.decName j) =
      F.fullM (consM₀ E BD ent F wl vnv vμ z blkM gnfd) (F.decName j) := by
  unfold CertFrame.decName
  split_ifs <;> rfl

/-- The piece matrices of the built frame do not depend on the choice between `consM` and `consM₀`. -/
theorem pieceM_consM (i : ℕ) :
    CertFrame.pieceM E F wl (consM E BD ent F wl vnv vμ z blkM gnfd) i =
      CertFrame.pieceM E F wl (consM₀ E BD ent F wl vnv vμ z blkM gnfd) i := by
  unfold CertFrame.pieceM
  simp only [fullM_decName]

/-! ### The values of the completion generators -/

variable {E} in
/-- **The values of the completion generators read only the Hadamard slot and the block slots.** -/
theorem cplValues_congr {wl : ℕ → Word} {F : CertFrame} {ex : List (List MTok × List MTok)} {M M' : SlotName → FM}
    {gnfd : ℕ → ℕ → DL.Label × DR.Label × (List ℕ → E.K.K) × ℂ} (h : CertFrame.CplValues E wl F ex M gnfd)
    (hh : M .had = M' .had) (hb : ∀ c l k, M (.blk c l k) = M' (.blk c l k)) :
    CertFrame.CplValues E wl F ex M' gnfd := by
  intro g hg b a hb' ha'
  rw [h g hg b a hb' ha']
  refine congrFun (congrFun (gammaMat_congr ?_ ?_ (F.genRole g)) _) _
  · have e1 := F.aug_pos ex (F.agrees_self ex F.lay M) F.mem_had
    have e2 := F.aug_pos ex (F.agrees_self ex F.lay M') F.mem_had
    rw [F.pos_had] at e1 e2
    rw [e1, e2]
    show fbox _ _ (M .had) = fbox _ _ (M' .had)
    rw [hh]
  · intro c l e he
    by_cases hin : c ≤ F.nrem ∧ l < F.nrem
    · rw [F.eblk_shape ex hin.1 hin.2, List.mem_map] at he
      obtain ⟨k, hk, rfl⟩ := he
      have hk' := List.mem_range.1 hk
      rw [F.aug_pos ex (F.agrees_self ex _ M) (F.mem_blk hin.1 hin.2 hk'),
        F.aug_pos ex (F.agrees_self ex _ M') (F.mem_blk hin.1 hin.2 hk')]
      show fbox _ _ (M (.blk c l k)) = fbox _ _ (M' (.blk c l k))
      rw [hb]
    · rw [F.eblk_shape_out ex hin] at he
      exact absurd he List.not_mem_nil

end Construction

end SymPlGH.Decision.Even.Exist
