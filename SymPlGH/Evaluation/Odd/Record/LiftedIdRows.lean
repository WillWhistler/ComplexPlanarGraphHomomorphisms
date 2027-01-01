module

public import SymPlGH.Evaluation.Odd.Record.RowsEvalEq
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalWords
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLiftedRows
public import SymPlGH.Evaluation.Odd.Record.Row.RowBankLifted
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIdFold
public import SymPlGH.Even.Direct.LabelledTextLiftsProgram
public import SymPlGH.Complexity.Structured.FramedList

/-!
# The identity row at a label and a twist, letter by letter

Sections 12 and 14, at the lifts of the letters. The full row of a node at
lifts at the label `h` and the twist `s` is the composite of the full row of the identity of its input word at `(h, s)`
with its full rows at the label and the twist `1` (`fullRowOfL_split`). The row of the identity at `(h, s)` (`idRowL`)
is the row of `α_h A_s` on the lines of the selected input word, read on the moved word. It is computed letter by
letter: the identity of a concatenation is the tensor product of the identities at the unit (`unitL_id_append`), so the
row of the identity of a word is the tensor step of the row of its first letter, read at the right lift after the rest
and at the label `act 1 h`, with the row of the rest (`idRowL_cons`). Given entries of the rows of the letters and of
the empty word (chosen where the rows are represented: `rowEntry`, `idLetterE`, `idEmptyE`), the tensor steps along the
selected word (`idColL`) represent the row of the identity (`idColL_rep`), and the composite step of that entry with
entries of the rows of the node at the label and the twist `1` on the moved word represents its full row at `(h, s)`
(`wordHL_rep`). The column is a capped fold over the reversed word with one tensor step per letter, a program
(`idColLP`, `idColLP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The entry of a full row -/

namespace EvenTables

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (Tb : EvenTables M hsize Λ val)

open Classical in
/-- **The entry of a full row**: an entry representing it where there is one, else undefined. -/
def rowEntry (v : M.FullRow) : Tb.Entry :=
  if hv : ∃ x : Tb.Entry, Tb.Represents x v then hv.choose else none

/-- The entry of a full row represented by an entry represents it. -/
theorem rowEntry_rep {v : M.FullRow} (hv : ∃ x : Tb.Entry, Tb.Represents x v) :
    Tb.Represents (Tb.rowEntry v) v := by
  unfold rowEntry
  split_ifs
  exact hv.choose_spec

end EvenTables

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers}

/-! ## The identity of a concatenation -/

variable (S act) in
/-- The labels of the tensor product of the identities of two words at a right lift: the labels of the identities, the
top label of the tensor rule. -/
def idTensorLabelsL (ρ : H) (u u' : List (Fin n)) :
    Expr.Labels R.Perms readers (Expr.tensor (Expr.id (S := S) u) (Expr.id u')) :=
  (1 * act (nodeTwist T.σ u u (leftLift T.σ u' ρ)) 1, 1, 1)

/-- The tensor product of two identities carries consistent labels at every right lift. -/
theorem consistent_idTensorL (ρ : H) (u u' : List (Fin n)) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id (S := S) u) (Expr.id u')) (idTensorLabelsL T readers S act ρ u u') :=
  ⟨rfl, rfl, rfl⟩

/-- **The identity of a concatenation is the tensor product of the identities** at the unit, at every right lift. -/
theorem unitL_id_append (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (u u' : List (Fin n)) :
    T.unitL laws mat A readers hreaders ρ (Expr.id (S := S) (u ++ u')) 1 =
      T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id (S := S) u) (Expr.id u'))
        (idTensorLabelsL T readers S act ρ u u') := by
  rw [T.unitL_id (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ (u ++ u') 1 rfl,
    T.unitL_tensor hA hT ρ _ _ _ (consistent_idTensorL T readers ρ u u')]
  have h1 : atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
      (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) (leftLift T.σ u' ρ)
      (Expr.id (S := S) u) 1) = 1 :=
    T.unitL_id (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA _ u 1 rfl
  have h2 : atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
      (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) ρ
      (Expr.id (S := S) u') 1) = 1 :=
    T.unitL_id (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ u' 1 rfl
  simp only [idTensorLabelsL]
  rw [← leftLift_append, tensorConjAt_self, tensorConj_eq, h1, h2, Matrix.one_mul, onSecond_one, Matrix.mul_one]
  change 1 = (passFirstInv (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ)) (WordIdx T.dim u') *
    passFirst (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ)) (WordIdx T.dim u')).submatrix _ _
  rw [passFirstInv_mul, Matrix.submatrix_one_equiv]

variable (mat A)

/-- Full rows at lifts depend on the value at the unit only. -/
theorem fullRowOfL_congr (hsize : ∀ b, 0 < M.size b) (ρ : H) {u v : List (Fin n)} {e e' : Expr S u v}
    {ℓ : Expr.Labels R.Perms readers e} {ℓ' : Expr.Labels R.Perms readers e'}
    (he : T.unitL laws mat A readers hreaders ρ e ℓ = T.unitL laws mat A readers hreaders ρ e' ℓ') (h : R.Perms)
    (s : H) (tu tv : TSel readers) (eu : tu.letters = u) (ev : tv.letters = v) (c : Fin M.blocks) :
    W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu tv eu ev c =
      W.fullRowOfL T readers hreaders mat A hsize ρ e' ℓ' h s tu tv eu ev c := by
  unfold fullRowOfL trueRowL
  rw [he]

/-- Full rows at lifts along equal labels, twists and selected words. -/
theorem fullRowOfL_args (hsize : ∀ b, 0 < M.size b) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) {h h' : R.Perms} {s s' : H} {tu tu' tv tv' : TSel readers} (hh : h = h')
    (hs : s = s') (htu : tu = tu') (htv : tv = tv') (eu : tu.letters = u) (ev : tv.letters = v)
    (eu' : tu'.letters = u) (ev' : tv'.letters = v) (c : Fin M.blocks) :
    W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu tv eu ev c =
      W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h' s' tu' tv' eu' ev' c := by
  subst hh hs htu htv
  rfl

variable (S) in
/-- **The row of the identity of a selected word at a label and a twist** (Section 14 at lifts): the full row of the
identity of its word at `(h, s)`, read on the moved word. -/
def idRowL (hsize : ∀ b, 0 < M.size b) (ρ : H) (h : R.Perms) (s : H) (tu : TSel readers) (c : Fin M.blocks) :
    M.FullRow :=
  W.fullRowOfL T readers hreaders mat A hsize ρ (Expr.id (S := S) tu.letters) 1 h s tu
    (T.moveSel readers hreaders h (leftLift T.σ tu.letters ρ) tu) rfl (T.letters_moveSel readers hreaders h _ tu) c

/-- **The row of the identity of a word is the tensor step of its first letter with the rest** (Section 14 at lifts,
the lifted `fullRowOf_id_append`): the first letter read at the right lift after the rest, at the label `act 1 h`, and
the rest at `(h, s)`, the identity of a concatenation being the tensor product of the identities. -/
theorem idRowL_cons (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (hS : T.ActsOnSorts readers hreaders act) (ρ : H)
    (x : Σ a : Fin n, Fin (readers a)) (tu : TSel readers)
    (hline : ∀ (l : H) (a : Fin n), a ∈ TSel.letters (x :: tu) → M.isLine (T.lo l a)) (h : R.Perms) (s : H)
    (c : Fin M.blocks) :
    W.idRowL T readers hreaders S mat A hsize ρ h s (x :: tu) c =
      ∑ c₁, M.tensMap hsize c₁
        (W.idRowL T readers hreaders S mat A hsize (leftLift T.σ tu.letters ρ) (act 1 h) s [x] c₁)
        (W.idRowL T readers hreaders S mat A hsize ρ h s tu c) := by
  let co : H → Fin S.coupons → R.Perms → TSel readers → TSel readers := fun _ _ _ tw => tw
  have hout : T.outSelL readers hreaders co ρ (Expr.tensor (Expr.id (S := S) [x.1]) (Expr.id tu.letters))
      (idTensorLabelsL T readers S act ρ [x.1] tu.letters)
      (T.moveSel readers hreaders h (leftLift T.σ ([x.1] ++ tu.letters) ρ) (x :: tu)) =
      T.moveSel readers hreaders h (leftLift T.σ (TSel.letters (x :: tu)) ρ) (x :: tu) := by
    simp only [LiftedLetters.outSelL, idTensorLabelsL, Expr.top, T.moveSel_one readers hreaders]
    exact List.take_append_drop _ _
  have ev : (T.outSelL readers hreaders co ρ (Expr.tensor (Expr.id (S := S) [x.1]) (Expr.id tu.letters))
      (idTensorLabelsL T readers S act ρ [x.1] tu.letters)
      (T.moveSel readers hreaders h (leftLift T.σ ([x.1] ++ tu.letters) ρ) (x :: tu))).letters =
      [x.1] ++ tu.letters := by
    rw [hout, T.letters_moveSel readers hreaders]
    rfl
  have hlx : ∀ a ∈ [x.1], ∀ l, M.isLine (T.lo l a) :=
    fun a ha l => hline l a (by simp only [List.mem_singleton] at ha; subst ha; exact List.mem_cons_self)
  have hlt : ∀ a ∈ TSel.letters tu, ∀ l, M.isLine (T.lo l a) := fun a ha l => hline l a (List.mem_cons_of_mem _ ha)
  have key := W.fullRowOfL_tensor T readers hreaders (mat := mat) (couponOutL := co) hsize hA hT hR hS ρ
    (Expr.id (S := S) [x.1]) (Expr.id tu.letters) (idTensorLabelsL T readers S act ρ [x.1] tu.letters)
    (consistent_idTensorL T readers ρ [x.1] tu.letters) (T.keepsSelL_id (mat := mat) hA _)
    (T.keepsSelL_id (mat := mat) hA _) h s (x :: tu)
    rfl rfl rfl (T.letters_moveSel readers hreaders _ _ _) (T.letters_moveSel readers hreaders _ _ _) ev
    (fun y hy => T.lines_selWord readers hreaders hlx _ _ (by rfl) y hy)
    (fun y hy => T.lines_selWord readers hreaders hlx _ _ (by exact T.letters_moveSel readers hreaders _ _ _) y hy)
    (fun y hy => T.lines_selWord readers hreaders hlt _ _ (by exact T.letters_moveSel readers hreaders _ _ _) y hy)
    c
  have hh : (1 : R.Perms) * act (nodeTwist T.σ tu.letters tu.letters ρ) h = act 1 h := by
    rw [nodeTwist_self, one_mul]
  unfold idRowL
  rw [W.fullRowOfL_args T readers hreaders mat A hsize ρ (Expr.id (S := S) (TSel.letters (x :: tu))) 1 rfl rfl rfl
      hout.symm rfl _ rfl ev c]
  refine ((W.fullRowOfL_congr T readers hreaders mat A hsize ρ
    (unitL_id_append T readers hreaders hA hT ρ [x.1] tu.letters) h s (x :: tu) _ rfl ev c).trans key).trans
    (Finset.sum_congr rfl fun c₁ _ => congrArg₂ (M.tensMap hsize c₁) ?_ ?_)
  · refine W.fullRowOfL_args T readers hreaders mat A hsize _ _ _ ?_ ?_ rfl ?_ _ _ _ _ c₁
    · exact hh
    · rw [nodeTwist_self, one_mul]
    · exact congrArg (fun g => T.moveSel readers hreaders g (leftLift T.σ [x.1] (leftLift T.σ tu.letters ρ)) [x]) hh
  · rfl

/-! ## The entries of the letters and of the empty word -/

section Entries

variable {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)

variable (S) in
/-- **The entry of the row of the identity of a letter** (Section 14 at lifts) at a lift, a label, a twist and a
column: an entry representing it where there is one. -/
def idLetterE (l : H) (h : R.Perms) (s : H) (x : Σ a : Fin n, Fin (readers a)) (c : Fin M.blocks) : Tb.Entry :=
  Tb.rowEntry (W.idRowL T readers hreaders S mat A hsize l h s [x] c)

variable (S) in
/-- **The entry of the row of the identity of the empty word** at a lift, a label, a twist and a column: an entry
representing it where there is one. -/
def idEmptyE (ρ : H) (h : R.Perms) (s : H) (c : Fin M.blocks) : Tb.Entry :=
  Tb.rowEntry (W.idRowL T readers hreaders S mat A hsize ρ h s [] c)

/-- When the identity row of a letter is represented by some entry, it is represented by the letter entry. -/
theorem idLetterE_rep {l : H} {h : R.Perms} {s : H} {x : Σ a : Fin n, Fin (readers a)} {c : Fin M.blocks}
    (hx : ∃ e : Tb.Entry, Tb.Represents e (W.idRowL T readers hreaders S mat A hsize l h s [x] c)) :
    Tb.Represents (W.idLetterE T readers hreaders S mat A Tb l h s x c)
      (W.idRowL T readers hreaders S mat A hsize l h s [x] c) :=
  Tb.rowEntry_rep hx

/-- When the identity row of the empty word is represented by some entry, it is represented by the empty entry. -/
theorem idEmptyE_rep {ρ : H} {h : R.Perms} {s : H} {c : Fin M.blocks}
    (hx : ∃ e : Tb.Entry, Tb.Represents e (W.idRowL T readers hreaders S mat A hsize ρ h s [] c)) :
    Tb.Represents (W.idEmptyE T readers hreaders S mat A Tb ρ h s c)
      (W.idRowL T readers hreaders S mat A hsize ρ h s [] c) :=
  Tb.rowEntry_rep hx

end Entries

end WordLines

/-! ## The column of the identity of a selected word -/

namespace EvenProg

section IdColumns

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter)
open SymPlGH.Record.Direct (liftBits finTypeBits liftBitBound liftBits_size_le)

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (Tb : EvenTables M hsize Λ val) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (act : H → R.Perms → R.Perms)
  (letE : H → R.Perms → H → (Σ a : Fin n, Fin (readers a)) → Fin M.blocks → Tb.Entry)
  (emptyE : H → R.Perms → H → Fin M.blocks → Tb.Entry)

/-- **The column of the identity of a selected word at lifts** (Section 14 at lifts) at a right lift `ρ`, a label
`h` and a twist `s`: the tensor steps of the columns of its letters, each at the lift after the letters that follow
it,
the label `act 1 h` and the twist `s`, ending at the column of the empty word at `(ρ, h, s)`. -/
def idColL (ρ : H) (h : R.Perms) (s : H) : TSel readers → Fin M.blocks → Tb.Entry
  | [] => emptyE ρ h s
  | x :: tu => tensCol Tb (letE (leftLift T.σ (TSel.letters tu) ρ) (act 1 h) s x) (idColL ρ h s tu)

/-- The identity column of the empty selection is the empty entry. -/
@[simp] theorem idColL_nil (ρ : H) (h : R.Perms) (s : H) :
    idColL Tb T readers act letE emptyE ρ h s [] = emptyE ρ h s := rfl

/-- The identity column of `x :: tu` is the tensor of the letter entry of `x`, at the lift past `tu`, with the column
of `tu`. -/
@[simp] theorem idColL_cons (ρ : H) (h : R.Perms) (s : H) (x : Σ a : Fin n, Fin (readers a)) (tu : TSel readers) :
    idColL Tb T readers act letE emptyE ρ h s (x :: tu) =
      tensCol Tb (letE (leftLift T.σ (TSel.letters tu) ρ) (act 1 h) s x)
        (idColL Tb T readers act letE emptyE ρ h s tu) :=
  rfl

/-! ### The column as a fold over the reversed word -/

/-- **One letter of the column fold**: the label and the twist are kept, the lift moves past the letter, and the
column becomes the tensor step of the column of the letter at the lift with it. -/
def idColStep (st : (R.Perms × H) × H × (Fin M.blocks → Tb.Entry)) (x : Σ a : Fin n, Fin (readers a)) :
    (R.Perms × H) × H × (Fin M.blocks → Tb.Entry) :=
  (st.1, leftLift T.σ [x.1] st.2.1, tensCol Tb (letE st.2.1 (act 1 st.1.1) st.1.2 x) st.2.2)

/-- **The column fold over the reversed word** reaches the lift before the word and the column of its identity. -/
theorem foldl_idColStep (ρ : H) (h : R.Perms) (s : H) : ∀ tu : TSel readers,
    (List.reverse tu).foldl (idColStep Tb T readers act letE) ((h, s), ρ, emptyE ρ h s) =
      ((h, s), leftLift T.σ (TSel.letters tu) ρ, idColL Tb T readers act letE emptyE ρ h s tu)
  | [] => by simp
  | x :: tu => by
      rw [List.reverse_cons, List.foldl_append, foldl_idColStep ρ h s tu, List.foldl_cons, List.foldl_nil,
        idColL_cons, show TSel.letters (x :: tu) = [x.1] ++ TSel.letters tu from rfl, leftLift_append]
      rfl

variable (LB : LedgerOps Λ)

/-- **The column fold keeps the label and the twist and adds at most two to the weight of the column per letter**,
the columns of the letters being of weight at most `LK`. -/
theorem idColStep_inv {LK : ℕ} (hletW : ∀ l h s x, cw Tb LB (letE l h s x) ≤ LK) :
    ∀ (xs : List (Σ a : Fin n, Fin (readers a))) (st : (R.Perms × H) × H × (Fin M.blocks → Tb.Entry)) (m : ℕ),
      cw Tb LB st.2.2 ≤ LK + tensW Tb LB + 2 * m →
      (xs.foldl (idColStep Tb T readers act letE) st).1 = st.1 ∧
        cw Tb LB (xs.foldl (idColStep Tb T readers act letE) st).2.2 ≤ LK + tensW Tb LB + 2 * (m + xs.length)
  | [], _, _, hst => ⟨rfl, hst⟩
  | x :: xs, st, m, hst => by
      have h1 : cw Tb LB (idColStep Tb T readers act letE st x).2.2 ≤ LK + tensW Tb LB + 2 * (m + 1) := by
        have h2 := cw_tensCol Tb LB (letE st.2.1 (act 1 st.1.1) st.1.2 x) st.2.2
        have h3 := hletW st.2.1 (act 1 st.1.1) st.1.2 x
        show cw Tb LB (tensCol Tb (letE st.2.1 (act 1 st.1.1) st.1.2 x) st.2.2) ≤ _
        omega
      obtain ⟨e, hw⟩ := idColStep_inv hletW xs (idColStep Tb T readers act letE st x) (m + 1) h1
      rw [List.foldl_cons, List.length_cons]
      exact ⟨e, by omega⟩

/-- The arithmetic of the cap of the column fold. -/
theorem idColCap_arith {N B sK W KH fK E k c lS cS : ℕ} (hE : E ≤ N) (hk : k ≤ N) (hc : c ≤ W + 2 * k)
    (hl : lS ≤ KH) (hcS : cS ≤ 2 * (B * (2 * (sK * (c + 1)) + fK + 4) + 1)) :
    2 * E + 1 + (2 * lS + 1 + cS) ≤ 16 * ((B + 1) * (sK + 1) * (W + KH + fK + 8)) * (N + 1) ^ 1 := by
  set Z := W + KH + fK + 8 with hZ
  have hZN : Z * (N + 1) = Z * N + Z := by ring
  have h8N : 8 * N ≤ Z * N := Nat.mul_le_mul_right _ (by omega)
  have h1 : c + 1 ≤ Z * (N + 1) := by omega
  have h2 : sK * (c + 1) ≤ (sK + 1) * (Z * (N + 1)) := Nat.mul_le_mul (Nat.le_succ _) h1
  generalize hY : (sK + 1) * (Z * (N + 1)) = Y at h2
  have hZY : Z * (N + 1) ≤ Y := by
    rw [← hY]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have h3 : B * (2 * (sK * (c + 1)) + fK + 4) ≤ B * (3 * Y) := Nat.mul_le_mul_left _ (by omega)
  have e3 : B * (3 * Y) = 3 * (B * Y) := by ring
  have e4 : 16 * ((B + 1) * (sK + 1) * Z) * (N + 1) ^ 1 = 16 * (B * Y) + 16 * Y := by
    rw [← hY]
    ring
  rw [e4]
  omega

/-! ### The column as a program -/

variable [Fintype H]

variable (H) in
/-- The encoding of the state of the column fold: the label, the twist, the lift and the column. -/
abbrev idColStateBits : BitEncoding ((R.Perms × H) × H × (Fin M.blocks → Tb.Entry)) :=
  prodBitEncoding (prodBitEncoding permsBits (liftBits H)) (prodBitEncoding (liftBits H) (colBits Tb LB))

/-- The encoding of a letter of a selected word at lifts. -/
abbrev idColLetterBits : BitEncoding (Σ a : Fin n, Fin (readers a)) := finTypeBits (Σ a : Fin n, Fin (readers a))

omit [Group H] in
variable (H) in
/-- The encoding of the input of the column fold: the lift, the label, the twist and the selected word. -/
abbrev idColInputBits : BitEncoding ((H × R.Perms × H) × TSel readers) :=
  prodBitEncoding (prodBitEncoding (liftBits H) (prodBitEncoding (permsBits (R := R)) (liftBits H)))
    (listBitEncoding (idColLetterBits readers))

variable
  (letProgram : Program ((H × R.Perms × H) × (Σ a : Fin n, Fin (readers a))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H)))
      (idColLetterBits readers)) (colBits Tb LB))
  (emptyP : Program (H × R.Perms × H) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H))) (colBits Tb LB))

/-- **One letter of the column fold as a program** (`idColStep`), the column of the letter computed by `letProgram` at the
label `act 1 h`. -/
def idColStepProgram : Program (((R.Perms × H) × H × (Fin M.blocks → Tb.Entry)) × (Σ a : Fin n, Fin (readers a)))
    ((R.Perms × H) × H × (Fin M.blocks → Tb.Entry))
    (prodBitEncoding (idColStateBits Tb H LB) (idColLetterBits readers)) (idColStateBits Tb H LB) :=
  let X := prodBitEncoding (idColStateBits Tb H LB) (idColLetterBits readers)
  let st : Program _ ((R.Perms × H) × H × (Fin M.blocks → Tb.Entry)) X (idColStateBits Tb H LB) :=
    projectFirst _ _
  let env : Program _ (R.Perms × H) X (prodBitEncoding permsBits (liftBits H)) := (projectFirst _ _).comp st
  let hh : Program _ R.Perms X permsBits := (projectFirst _ _).comp env
  let ss : Program _ H X (liftBits H) := (projectSecond _ _).comp env
  let lc : Program _ (H × (Fin M.blocks → Tb.Entry)) X (prodBitEncoding (liftBits H) (colBits Tb LB)) :=
    (projectSecond _ _).comp st
  let l : Program _ H X (liftBits H) := (projectFirst _ _).comp lc
  let col : Program _ (Fin M.blocks → Tb.Entry) X (colBits Tb LB) := (projectSecond _ _).comp lc
  let x : Program _ (Σ a : Fin n, Fin (readers a)) X (idColLetterBits readers) := projectSecond _ _
  let ah : Program _ R.Perms X permsBits := (ofFiniteDomain permsBits permsBits (act 1)).comp hh
  let l' : Program _ H X (liftBits H) :=
    (ofFiniteDomain (prodBitEncoding (liftBits H) (idColLetterBits readers)) (liftBits H)
      fun p => leftLift T.σ [p.2.1] p.1).comp (l.fanout x)
  let lcol : Program _ (Fin M.blocks → Tb.Entry) X (colBits Tb LB) :=
    letProgram.comp ((l.fanout (ah.fanout ss)).fanout x)
  env.fanout (l'.fanout ((tensColProgram Tb LB).comp (lcol.fanout col)))

/-- The identity column step program computes one identity column step. -/
theorem idColStepProgram_run (hletP : ∀ l h s x, letProgram.run ((l, h, s), x) = letE l h s x)
    (st : (R.Perms × H) × H × (Fin M.blocks → Tb.Entry)) (x : Σ a : Fin n, Fin (readers a)) :
    (idColStepProgram Tb T readers act LB letProgram).run (st, x) = idColStep Tb T readers act letE st x := by
  simp only [idColStepProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run,
    ofFiniteDomain_run, tensColProgram_run, hletP, idColStep]

/-- Folding the identity column step program over a list is folding the identity column step. -/
theorem idColStepProgram_foldl (hletP : ∀ l h s x, letProgram.run ((l, h, s), x) = letE l h s x) :
    ∀ (xs : List (Σ a : Fin n, Fin (readers a))) (st : (R.Perms × H) × H × (Fin M.blocks → Tb.Entry)),
      xs.foldl (fun s x => (idColStepProgram Tb T readers act LB letProgram).run (s, x)) st =
        xs.foldl (idColStep Tb T readers act letE) st
  | [], _ => rfl
  | x :: xs, st => by
      rw [List.foldl_cons, idColStepProgram_run Tb T readers act letE LB letProgram hletP, idColStepProgram_foldl hletP xs,
        List.foldl_cons]

/-- The reset state of the cap of the column fold. -/
def idColReset : (R.Perms × H) × H × (Fin M.blocks → Tb.Entry) := ((1, 1), 1, fun _ => none)

variable (H) in
/-- The constant of the cap of the column fold, for columns of letters and of the empty word of weight at most `LK`. -/
def idColCap (LK : ℕ) : ℕ :=
  16 * ((M.blocks + 1) * (LB.sizeK + 1) * (LK + tensW Tb LB + liftBitBound H + finK Tb + 8))

/-- **The column of the identity of a selected word at lifts as a program** (`idColL`): a capped fold over the
reversed word with one tensor step per letter, from the column of the empty word computed by `emptyP`. -/
def idColLP (LK : ℕ) : Program ((H × R.Perms × H) × TSel readers) (Fin M.blocks → Tb.Entry)
    (idColInputBits H readers) (colBits Tb LB) :=
  let I := idColInputBits H readers
  let key : Program _ (H × R.Perms × H) I (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H))) :=
    projectFirst _ _
  let ρ : Program _ H I (liftBits H) := (projectFirst _ _).comp key
  let hs : Program _ (R.Perms × H) I (prodBitEncoding permsBits (liftBits H)) := (projectSecond _ _).comp key
  let tu : Program _ (TSel readers) I (listBitEncoding (idColLetterBits readers)) := projectSecond _ _
  let init : Program _ ((R.Perms × H) × H × (Fin M.blocks → Tb.Entry)) I (idColStateBits Tb H LB) :=
    hs.fanout (ρ.fanout (emptyP.comp key))
  let ents : Program _ (List (Σ a : Fin n, Fin (readers a))) I (listBitEncoding (idColLetterBits readers)) :=
    (reverseFramedList (idColLetterBits readers)).comp tu
  (projectSecond (liftBits H) (colBits Tb LB)).comp ((projectSecond (prodBitEncoding permsBits (liftBits H)) _).comp
    ((boundedFold (idColStateBits Tb H LB) (idColLetterBits readers) (idColStepProgram Tb T readers act LB letProgram)
      (idColReset Tb) (idColCap Tb H LB LK) 1).comp (init.fanout ents)))

/-- **The column of the identity of a selected word at lifts as a program is the column** on every input, where the
columns of the letters and of the empty word are of weight at most `LK`. -/
theorem idColLP_run (hletP : ∀ l h s x, letProgram.run ((l, h, s), x) = letE l h s x)
    (hempP : ∀ ρ h s, emptyP.run (ρ, h, s) = emptyE ρ h s) {LK : ℕ}
    (hletW : ∀ l h s x, cw Tb LB (letE l h s x) ≤ LK) (hempW : ∀ ρ h s, cw Tb LB (emptyE ρ h s) ≤ LK)
    (ρ : H) (h : R.Perms) (s : H) (tu : TSel readers) :
    (idColLP Tb T readers act LB letProgram emptyP LK).run ((ρ, h, s), tu) =
      idColL Tb T readers act letE emptyE ρ h s tu := by
  have e1 : (idColLP Tb T readers act LB letProgram emptyP LK).run ((ρ, h, s), tu) =
      ((boundedFold (idColStateBits Tb H LB) (idColLetterBits readers) (idColStepProgram Tb T readers act LB letProgram)
        (idColReset Tb) (idColCap Tb H LB LK) 1).run (((h, s), ρ, emptyE ρ h s), tu.reverse)).2.2 := by
    simp only [idColLP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      reverseFramedList_run, hempP]
  rw [e1, boundedFold_run]
  · simp only [idColStepProgram_foldl Tb T readers act letE LB letProgram hletP, foldl_idColStep]
  · intro consumed remaining hsplit
    have hst : stateAfter (idColStepProgram Tb T readers act LB letProgram).run ((h, s), ρ, emptyE ρ h s) consumed =
        consumed.foldl (idColStep Tb T readers act letE) ((h, s), ρ, emptyE ρ h s) :=
      idColStepProgram_foldl Tb T readers act letE LB letProgram hletP consumed _
    rw [hst]
    obtain ⟨henv, hw⟩ := idColStep_inv Tb T readers act letE LB hletW consumed ((h, s), ρ, emptyE ρ h s) 0
      ((hempW ρ h s).trans (by omega))
    generalize consumed.foldl (idColStep Tb T readers act letE) ((h, s), ρ, emptyE ρ h s) = st at henv hw ⊢
    obtain ⟨env, l, col⟩ := st
    change env = (h, s) at henv
    change cw Tb LB col ≤ _ at hw
    subst henv
    have hlen : consumed.length ≤ (listBitEncoding (idColLetterBits readers)).size tu.reverse := by
      have h1 := congrArg List.length hsplit
      simp only [List.length_append] at h1
      have h2 := length_le_listBitEncodingSize (idColLetterBits readers) tu.reverse
      omega
    have hl := liftBits_size_le l
    have hcol := col_size_le Tb LB col
    simp only [idColStateBits, prodBitEncoding_size]
    exact idColCap_arith (by omega) (by omega) hw hl hcol

end IdColumns

end EvenProg

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) {act : H → R.Perms → R.Perms}
  {couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)

/-! ## The columns represent the rows -/

/-- **The column of the identity of a selected word represents its row** (Section 14 at lifts): where its letters
are lines, the entries of its letters and of the empty word represent their rows, and the rows of the identities of
its suffixes are in the lines (`idRowL_cons`, `tensE_spec`). -/
theorem idColL_rep (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders)
    (hS : T.ActsOnSorts readers hreaders act)
    (letE : H → R.Perms → H → (Σ a : Fin n, Fin (readers a)) → Fin M.blocks → Tb.Entry)
    (emptyE : H → R.Perms → H → Fin M.blocks → Tb.Entry) (ρ : H) (h : R.Perms) (s : H) :
    ∀ tu : TSel readers, (∀ (l : H) (a : Fin n), a ∈ TSel.letters tu → M.isLine (T.lo l a)) →
      (∀ (l : H), ∀ x ∈ tu, ∀ c₁, Tb.Represents (letE l (act 1 h) s x c₁)
        (W.idRowL T readers hreaders S mat A hsize l (act 1 h) s [x] c₁)) →
      (∀ c, Tb.Represents (emptyE ρ h s c) (W.idRowL T readers hreaders S mat A hsize ρ h s [] c)) →
      (∀ (k : ℕ) (c : Fin M.blocks),
        InLines Tb.rep (W.idRowL T readers hreaders S mat A hsize ρ h s (List.drop k tu) c)) →
      ∀ c, Tb.Represents (EvenProg.idColL Tb T readers act letE emptyE ρ h s tu c)
        (W.idRowL T readers hreaders S mat A hsize ρ h s tu c)
  | [], _, _, hemp, _, c => hemp c
  | x :: tu, hline, hlet, hemp, hin, c => by
      have ih := idColL_rep hA hT hR hS letE emptyE ρ h s tu (fun l a ha => hline l a (List.mem_cons_of_mem _ ha))
        (fun l y hy => hlet l y (List.mem_cons_of_mem _ hy)) hemp (fun k => hin (k + 1))
      have hin0 := hin 0 c
      rw [List.drop_zero, W.idRowL_cons T readers hreaders mat A hsize hA hT hR hS ρ x tu hline h s c] at hin0
      rw [W.idRowL_cons T readers hreaders mat A hsize hA hT hR hS ρ x tu hline h s c]
      exact Tb.tensE_spec (fun c₁ => hlet _ x List.mem_cons_self c₁) (ih c) hin0

/-- **The rows of the identities of selected words of line letters are in the lines** where every bank of the full
bank vectors of the stored lists lies in the row bank of the representatives (`inLines_fullRowOfL` at the identity):
the hypothesis on the suffixes of `idColL_rep`. -/
theorem inLines_idRowL (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) {N : ℕ} (rep : Fin N → M.FullRow)
    (hrep : ∀ (g₁ : R.Perms) (t₁ : H) (g₂ : R.Perms) (t₂ : H) (x₀ z₀ x z : M.UnitIdx) (μ : L.K),
      InRowBank rep (μ • M.fullBankVecM (storedList R A g₁ t₁) (storedList R A g₂ t₂) x₀ z₀ x z))
    (ρ : H) (h : R.Perms) (s : H) (tu : TSel readers) (hline : ∀ a ∈ TSel.letters tu, ∀ l, M.isLine (T.lo l a))
    (c : Fin M.blocks) : InLines rep (W.idRowL T readers hreaders S mat A hsize ρ h s tu c) := by
  unfold idRowL
  exact W.inLines_fullRowOfL T readers hreaders (mat := mat) (couponOutL := fun _ _ _ tw => tw) hsize hA hT hR rep
    hrep ρ (Expr.id (S := S) tu.letters) 1 h s tu _ rfl _ c rfl (T.keepsSelL_id (mat := mat) hA _)
    (T.lines_selWord readers hreaders hline _ _ (T.letters_moveSel readers hreaders _ _ _)) rfl

/-- **The row of a node at lifts at a label and a twist is the composite step** (Section 14 at lifts, the label and
the twist split off by `fullRowOfL_split`) of an entry of the row of the identity of its input word at `(h, s)` with a
column of entries of its rows at the label and the twist `1` on the moved input word (`hbank`), where the row is in
the lines. -/
theorem wordHL_rep (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders)
    (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
    (hs : T.KeepsSelL readers hreaders couponOutL laws mat A act e) (h : R.Perms) (s : H) (tu : TSel readers)
    (eu : tu.letters = u) (em : (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu).letters = u)
    (ev : (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)).letters = v)
    (hlm : ∀ y ∈ T.selWord readers hreaders (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu) (leftLift T.σ u ρ),
      M.isLine y.1)
    (hlv : ∀ y ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)) (leftLift T.σ v ρ), M.isLine y.1) (c : Fin M.blocks)
    {xid : Tb.Entry} {yb : Fin M.blocks → Tb.Entry}
    (hid : Tb.Represents xid (W.idRowL T readers hreaders S mat A hsize ρ h s tu c))
    (hbank : ∀ c', Tb.Represents (yb c') (W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ 1 1
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu) _ em ev c'))
    (hin : InLines Tb.rep (W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu _ eu ev c)) :
    Tb.Represents (Tb.compE xid yb) (W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu _ eu ev c) := by
  subst eu
  rw [W.fullRowOfL_split T readers hreaders hsize hA hT hR ρ e ℓ hc hs h s tu rfl em ev hlm hlv c] at hin ⊢
  exact Tb.compE_spec hid hbank hin

end WordLines

end SymPlGH.Evaluation.Odd.Record
