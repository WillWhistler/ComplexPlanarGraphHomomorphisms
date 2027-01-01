module

public import SymPlGH.Decision.Compile.Bal.SkelExt
public import SymPlGH.Decision.Compile.Bal.EncUnitor
public import SymPlGH.Decision.Compile.Bal.ActionComplete
public import SymPlGH.Decision.Compile.Bal.OrdPal.CertFacts

/-!
# The encodings of words at a realization

Section 43 and Theorem 44.2, completeness direction. At a shape read in a bimodule
realization (`RealShape`), the token expressions of the encodings evaluate to values that depend only on the letter
lists of their words in the flat reading of the realization:

* the traces of the left regular matrices of the reference are the traces `τ(b_i)` of its basis
  (`Shape.trL_of_balData`, `RealShape.trL_eq`), so a slot `η̂` with the unit laws holds the flat unit of the
  reference (`etaV`);
* the balanced Kronecker encoding and the readings of the unitors depend only on the letter lists
  (`tensorEnc_congr`, `read_leftUnitor_congr`, `read_rightUnitor_congr`, `read_whiskerLeft_congr`);
* the values in the flat reading of the realization: the size of a letter list (`fsz`), the object of its
  right-nested word (`boW`), the balanced product of two encodings (`starV`), and the encoding of a word of codes
  from the encodings of its letters (`encV`: `η̂` on the empty word, `j c` on a letter, `j c ⋆ J_l` on `c :: l`);
* the encoding tokens of a word of codes (`encOf`) evaluate to `encV` with the size of the word and the product of
  the literal sizes, and their projection tokens to the flat projection of the word (`RealShape.encOf_ev`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Diagram SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Compile.Bal.RowsTok SymPlGH.Decision.Compile.Bal.RowsEnc
open scoped Matrix

local notation "wsD" => SymPlGH.Decision.Diagram.wsize

/-! ### The traces of the left regular matrices -/

/-- Reindexing a square matrix does not change its trace. -/
theorem trace_reindex_eq {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n) (M : Matrix m m ℂ) :
    Matrix.trace (Matrix.reindex e e M) = Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp (fun i => M i i)

namespace Shape

variable {s : Shape} {A : ℕ → FM}

/-- **The left regular matrices of a shape read from balanced data** are the left regular representation of the
basis of its reference. -/
theorem regL_of_balData (D : BalData) (hk : D.F.k = s.kdim)
    (hL : ∀ c, ∀ i < s.kdim, D.fL [c] i = fbox (s.cdim c) (s.cdim c) (s.mat A (s.actLIdx c i))) (i : Fin D.F.k) :
    s.regL A (finCongr hk i) = Matrix.reindex (finCongr hk) (finCongr hk) (D.F.regular.left (D.F.b i)) := by
  have hr0 : szL D.dimU (wflatU (canonW [0])) = s.kdim := by
    rw [show canonW [0] = leafW 0 from rfl, wflatU_leafW]; simp [szL, hk]
  have e0 : (D.bnum (canonW [0])).trans (finCongr hr0) = finCongr hk := Equiv.ext fun x => Fin.ext rfl
  have h := hL 0 (finCongr hk i) (finCongr hk i).isLt
  rw [cdim_zero] at h
  show fmat s.kdim (s.mat A (s.actLIdx 0 (finCongr hk i))) = _
  rw [← fmat_fbox, ← h, BalData.fL, BalData.flatL, dite_of (show (finCongr hk i : ℕ) < D.F.k from i.isLt),
    fmat_matE _ hr0, e0]
  rfl

/-- **The traces of the left regular matrices** of a shape read from balanced data are the traces `τ(b_i)` of the
basis of its reference. -/
theorem trL_of_balData (D : BalData) (hk : D.F.k = s.kdim)
    (hL : ∀ c, ∀ i < s.kdim, D.fL [c] i = fbox (s.cdim c) (s.cdim c) (s.mat A (s.actLIdx c i))) {i : ℕ}
    (hi : i < s.kdim) : s.trL A i = D.F.τ (D.F.b ⟨i, by rw [hk]; exact hi⟩) := by
  have e := regL_of_balData D hk hL ⟨i, by rw [hk]; exact hi⟩
  have hfin : (⟨i, hi⟩ : Fin s.kdim) = finCongr hk ⟨i, by rw [hk]; exact hi⟩ := rfl
  simp only [trL, hi, ↓reduceDIte]
  rw [hfin, e, trace_reindex_eq, trace_regular_left]

end Shape

/-! ### Values that depend only on the letter lists -/

section Flat

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : SymPlGH.MonoidalDagger C} (r : FlatCat d)

/-- **The balanced Kronecker encoding depends only on the letter lists** of the two objects. -/
theorem tensorEnc_congr {X X' Y Y' : C} (hX : r.ol X = r.ol Y) (hX' : r.ol X' = r.ol Y') (n n' : ℕ) (J J' : FM) :
    tensorEnc r X X' n n' J J' = tensorEnc r Y Y' n n' J J' := by
  simp only [tensorEnc, FlatCat.osz, r.ol_tensor, hX, hX']

end Flat

/-! ### At a realization -/

section Corner

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) {z : C} (hz : 𝟙 z = 0)

variable {G R D hz} in
/-- **The traces of the left regular matrices of a realized shape** are the traces `τ(b_i)` of the basis of the
reference of the realization. -/
theorem RealShape.trL_eq {S : Shape} {A : ℕ → FM} (h : RealShape G R D hz S A) {i : ℕ} (hi : i < S.kdim) :
    S.trL A i = F.τ (F.b ⟨i, by rw [← h.kdim]; exact hi⟩) :=
  Shape.trL_of_balData (bimBal G R D hz) h.kdim.symm (fun c _ hi' => h.fL_eq c hi') hi

/-- The flat size of a letter list of the realization. -/
abbrev fsz (l : List ℕ) : ℕ := szL (bimBal G R D hz).dimU l

/-- The object of the balanced word category of the realization on the right-nested word of a letter list. -/
abbrev boW (l : List ℕ) : BalObj (bimBal G R D hz).A := ⟨canonW l⟩

variable (F) in
/-- The flat column of the unit of the reference: the traces `τ(b_i)` of its basis. -/
def etaV : FM := fun i j => if h : i < F.k ∧ j = 0 then F.τ (F.b ⟨i, h.1⟩) else 0

/-- **The balanced product** `J ⋆ J'` of flat matrices on letter lists `l`, `l'` with `n`, `n'` columns. -/
def starV (l l' : List ℕ) (n n' : ℕ) (J J' : FM) : FM :=
  tensorEnc (bimBal G R D hz).flatCat (boW G R D hz l) (boW G R D hz l') n n' J J'

/-- **The encoding of a word of codes** from the encodings `j` and the literal sizes `n` of its letters: `η̂` on the
empty word, `j c` on a letter, `j c ⋆ J_l` on `c :: l`. -/
def encV (j : ℕ → FM) (n : ℕ → ℕ) : List ℕ → FM
  | [] => etaV F
  | [c] => j c
  | c :: c' :: l => starV G R D hz [c] (c' :: l) (n c) ((c' :: l).map n).prod (j c) (encV j n (c' :: l))

/-- The letter list of the balanced object of a nonempty letter list is that list. -/
theorem ol_boW (l : List ℕ) (hl : l ≠ []) : (bimBal G R D hz).flatCat.ol (boW G R D hz l) = l :=
  wflatU_canonW l hl

/-- The codes of letters of a shape are the codes of a list of its letters. -/
theorem exists_letters_of (s : Shape) : ∀ l : List ℕ, (∀ c ∈ l, 0 < c ∧ c ≤ s.dims.length) →
    ∃ ls : List (s.Sym ⊕ s.Rem), ls.map mcode = l
  | [], _ => ⟨[], rfl⟩
  | c :: l, h => by
    obtain ⟨x, hx⟩ := OrdPal.exists_mcode (s := s) (h c List.mem_cons_self).1 (h c List.mem_cons_self).2
    obtain ⟨ls, hls⟩ := exists_letters_of s l fun d hd => h d (List.mem_cons_of_mem _ hd)
    exact ⟨x :: ls, by simp [hx, hls]⟩

section Enc

variable {G R D hz} {S : Shape} {A : ℕ → FM} {Lc : List (ℕ × ℕ)} {j : ℕ → FM} {n : ℕ → ℕ}

/-- The literal size of a right-nested word of letters of the shape is the product of the literal sizes of their
codes. -/
theorem wsize_nLe_canonL : ∀ ls : List (S.Sym ⊕ S.Rem), (∀ x ∈ ls, S.cols (jOf Lc (mcode x)) = n (mcode x)) →
    wsD (RowsEnc.nLe (s := S) Lc) (canonL ls) = ((ls.map mcode).map n).prod
  | [], _ => rfl
  | [x], hn => by
    show RowsEnc.nLe Lc x = _
    simp [RowsEnc.nLe, hn x List.mem_cons_self]
  | x :: y :: ls, hn => by
    show RowsEnc.nLe Lc x * wsD (RowsEnc.nLe Lc) (canonL (y :: ls)) = _
    rw [wsize_nLe_canonL (y :: ls) fun z hz => hn z (List.mem_cons_of_mem _ hz)]
    simp [RowsEnc.nLe, hn x List.mem_cons_self]

variable (h : RealShape G R D hz S A)
include h

/-- **The encoding of a right-nested word in the realized model is `encV`** of its codes. -/
theorem wenc_canonL (η : FM) : ∀ ls : List (S.Sym ⊕ S.Rem), ls ≠ [] →
    (∀ x ∈ ls, S.cols (jOf Lc (mcode x)) = n (mcode x) ∧ S.mat A (jOf Lc (mcode x)) = j (mcode x)) →
      wenc h.model.r (gl h.model.R h.model.D) (RowsEnc.nLe Lc) (RowsEnc.jLe' A Lc) η (canonL ls) =
        encV G R D hz j n (ls.map mcode)
  | [], hne, _ => absurd rfl hne
  | [x], _, hx => (hx x List.mem_cons_self).2
  | x :: y :: ls, _, hx => by
    have ht : ∀ z ∈ y :: ls, S.cols (jOf Lc (mcode z)) = n (mcode z) ∧ S.mat A (jOf Lc (mcode z)) = j (mcode z) :=
      fun z hz => hx z (List.mem_cons_of_mem _ hz)
    show tensorEnc h.model.r (gl h.model.R h.model.D x) (real (gl h.model.R h.model.D) (canonL (y :: ls)))
        (RowsEnc.nLe Lc x) (wsD (RowsEnc.nLe Lc) (canonL (y :: ls))) (RowsEnc.jLe' A Lc x)
        (wenc h.model.r (gl h.model.R h.model.D) (RowsEnc.nLe Lc) (RowsEnc.jLe' A Lc) η (canonL (y :: ls))) = _
    rw [wenc_canonL η (y :: ls) (List.cons_ne_nil _ _) ht, wsize_nLe_canonL (y :: ls) fun z hz => (ht z hz).1]
    have e1 : h.model.r.ol (gl h.model.R h.model.D x) = (bimBal G R D hz).flatCat.ol (boW G R D hz [mcode x]) := by
      rw [RowsEnc.ol_gl h.model, ol_boW G R D hz _ (List.cons_ne_nil _ _)]
    have e2 : h.model.r.ol (real (gl h.model.R h.model.D) (canonL (y :: ls))) =
        (bimBal G R D hz).flatCat.ol (boW G R D hz ((y :: ls).map mcode)) := by
      rw [RowsEnc.ol_canonL h.model _ (List.cons_ne_nil _ _), ol_boW G R D hz _ (by simp)]
    rw [tensorEnc_congr h.model.r e1 e2]
    simp only [List.map_cons, encV, RowsEnc.nLe, RowsEnc.jLe', (hx x List.mem_cons_self).1,
      (hx x List.mem_cons_self).2]
    rfl

/-- **The encoding tokens of a word of codes evaluate to `encV`** at a realized shape (the empty word to `η̂`), with
the size of the word and the product of the literal sizes of its letters; the projection tokens of a nonempty word
evaluate to its flat projection. -/
theorem RealShape.encOf_ev (hk : 0 < F.k) (h0 : RowsEnc.ActSz S 0) {eta : ℕ}
    (heta : S.rows eta = S.kdim ∧ S.cols eta = 1 ∧ S.mat A eta = etaV F) {cs : List ℕ}
    (hcs : ∀ c ∈ cs, 0 < c ∧ c ≤ S.dims.length ∧ RowsEnc.ActSz S c ∧ S.rows (jOf Lc c) = S.cdim c ∧
      S.cols (jOf Lc c) = n c ∧ S.mat A (jOf Lc c) = j c) :
    Ev (S.mat A) S.rows S.cols (encOf S.view Lc eta cs).1.1 (S.csz (olc cs), (cs.map n).prod, encV G R D hz j n cs) ∧
      (cs ≠ [] → Ev (S.mat A) S.rows S.cols (encOf S.view Lc eta cs).1.2 (S.csz cs, S.csz cs, (bimBal G R D hz).fP cs))
    := by
  rcases cs with _ | ⟨c, l⟩
  · refine ⟨ev_congr (ev_mat (mat := S.mat A) (rows := S.rows) (cols := S.cols) eta 0) ?_, fun hne => absurd rfl hne⟩
    rw [heta.1, heta.2.1, heta.2.2]
    simp [olc, Shape.csz, szL, Shape.cdim, encV]
  · obtain ⟨ls, hls⟩ := exists_letters_of S (c :: l) fun d hd => ⟨(hcs d hd).1, (hcs d hd).2.1⟩
    obtain ⟨x, l', rfl⟩ := List.exists_cons_of_ne_nil (show ls ≠ [] by rintro rfl; simp at hls)
    have hP : ∀ y ∈ x :: l', 0 < mcode y ∧ mcode y ≤ S.dims.length ∧ RowsEnc.ActSz S (mcode y) ∧
        S.rows (jOf Lc (mcode y)) = S.cdim (mcode y) ∧ S.cols (jOf Lc (mcode y)) = n (mcode y) ∧
        S.mat A (jOf Lc (mcode y)) = j (mcode y) :=
      fun y hy => hcs (mcode y) (by rw [← hls]; exact List.mem_map_of_mem hy)
    have hE : RowsEnc.EncSizes (s := S) Lc (fun y => y ∈ x :: l') :=
      { kpos := by rw [h.kdim]; exact hk
        j_rows := fun y hy => (hP y hy).2.2.2.1
        act := fun y hy => (hP y hy).2.2.1
        act0 := h0 }
    obtain ⟨-, -, -, -, h5, h6⟩ :=
      RowsEnc.encOf_ok h.model eta hE l' x List.mem_cons_self (fun y hy => List.mem_cons_of_mem _ hy)
    have hin : S.Inner (c :: l) := fun d hd => le_trans (hcs d hd).2.1 (le_max_left _ _)
    have esz : szL h.model.r.dim (c :: l) = S.csz (c :: l) := (RowsRd.csz_eq h.model (c :: l) hin).symm
    have ews : wsD (RowsEnc.nLe Lc) (canonL (x :: l')) = ((c :: l).map n).prod := by
      rw [wsize_nLe_canonL (x :: l') fun y hy => (hP y hy).2.2.2.2.1, hls]
    have ewe : wenc h.model.r (gl h.model.R h.model.D) (RowsEnc.nLe Lc) (RowsEnc.jLe' A Lc) (S.mat A eta)
        (canonL (x :: l')) = encV G R D hz j n (c :: l) := by
      rw [wenc_canonL h _ (x :: l') (List.cons_ne_nil _ _) fun y hy => ⟨(hP y hy).2.2.2.2.1, (hP y hy).2.2.2.2.2⟩,
        hls]
    have eol : olc (c :: l) = c :: l := rfl
    rw [hls] at h5 h6
    refine ⟨ev_congr h6 ?_, fun _ => ev_congr h5 ?_⟩
    · rw [esz, ews, ewe, eol]
    · rw [esz]
      rfl

end Enc

end Corner

end SymPlGH.Decision.Compile.Bal
