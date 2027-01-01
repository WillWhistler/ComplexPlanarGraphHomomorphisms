module

public import SymPlGH.Decision.Compile.Bal.RowsTok
public import SymPlGH.Decision.Diagram.WordDecode

/-!
# The encodings of words of a certificate in row form

Section 43 (a range is given by an isometry `j` into a sum of words, and a map `f` by
`j_Y f j_X^*`) and the encoding clauses of `RowsSpec` (`encOf`). In a model of a
shape, a word of carrier letters is encoded by the token list `encOf`: the encoding slot `j_c` of a
single letter, and `J_{c l} = fP_{c l} (j_c ⊗ J_l)` with the balancing projection
`fP_{c l} = (P_{c, l₀} ⊗ 1)(1_c ⊗ fP_l)`, `P_{c,d} = Σ_i R_c(b_i) ⊗ L_d(b_i)`.

* `encOf_ev`: when the encoding slots have the sizes of their letters and the actions of the reference
  have the sizes of their letters, the token list `encOf` of the codes of a nonempty right-nested word
  evaluates to the word encoding `wenc` of the model (`WordDecode`), with letter encodings the
  encoding slots and literal sizes their columns; its projection tokens evaluate to the flat projection
  `fP` of the model.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.RowsEnc

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram RowsTok

/-! ### Sums of flat matrices -/

/-- The sum of `f` over `List.range k` is the sum over `Finset.range k`. -/
theorem list_sum_range (k : ℕ) (f : ℕ → FM) :
    ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- The flat Kronecker product is additive in its first factor over finite sums. -/
theorem fkron_sum_left (r₁ c₁ r₂ c₂ : ℕ) {ι : Type*} (S : Finset ι) (A : ι → FM) (B : FM) :
    fkron r₁ c₁ r₂ c₂ (∑ i ∈ S, A i) B = ∑ i ∈ S, fkron r₁ c₁ r₂ c₂ (A i) B := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [fkron_zero_left]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fkron_add_left, ih]

/-- The flat product is additive in its first factor over finite sums. -/
theorem fmul_sum_left (r n c : ℕ) {ι : Type*} (S : Finset ι) (A : ι → FM) (B : FM) :
    fmul r n c (∑ i ∈ S, A i) B = ∑ i ∈ S, fmul r n c (A i) B := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [fmul_zero_left]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fmul_add_left, ih]

/-! ### Words of the model -/

section Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A)

/-- The letter code of a general letter. -/
def mcode (x : s.Sym ⊕ s.Rem) : ℕ := s.gidx x + 1

/-- The code of a letter is nonzero. -/
theorem mcode_ne (x : s.Sym ⊕ s.Rem) : mcode x ≠ 0 := Nat.succ_ne_zero _

/-- The code of every letter is at most the number of codes. -/
theorem mcode_le (x : s.Sym ⊕ s.Rem) : mcode x ≤ s.ncode := by
  rcases x with a | l
  · exact Shape.sym_le a
  · exact Shape.rem_le l

/-- The realized letter `x` has the one-letter list of its code. -/
theorem ol_gl (x : s.Sym ⊕ s.Rem) : M.r.ol (gl M.R M.D x) = [mcode x] := by
  rcases x with a | l
  · exact M.ol_Lt _ (Nat.succ_ne_zero _)
  · exact M.ol_Lt _ (Nat.succ_ne_zero _)

/-- The realized right-nested word of a nonempty list of letters has the list of their codes as
    letter list. -/
theorem ol_canonL : ∀ l : List (s.Sym ⊕ s.Rem), l ≠ [] →
    M.r.ol (real (gl M.R M.D) (canonL l)) = l.map mcode
  | [], h => absurd rfl h
  | [x], _ => ol_gl M x
  | x :: y :: l, _ => by
    show M.r.ol (gl M.R M.D x ⊗ real (gl M.R M.D) (canonL (y :: l))) = _
    rw [M.r.ol_tensor, ol_gl, ol_canonL (y :: l) (List.cons_ne_nil _ _)]
    rfl

end Model

/-! ### The encoding tokens -/

section Enc

variable {s : Shape} {A : ℕ → FM} (M : Model s A) (L : List (ℕ × ℕ)) (eta : ℕ)

local notation "v" => s.view
local notation "ev" => Ev (s.mat A) s.rows s.cols
local notation "dm" => M.r.dim

/-- The literal size of a general letter: the columns of its encoding slot. -/
def nLe (x : s.Sym ⊕ s.Rem) : ℕ := s.cols (jOf L (mcode x))


variable (s) in
/-- The actions of the basis of the reference on the letter of code `c` have the size of that letter. -/
def ActSz (c : ℕ) : Prop :=
  ∀ i < s.kdim, s.rows (s.actLIdx c i) = s.cdim c ∧ s.cols (s.actLIdx c i) = s.cdim c ∧
    s.rows (s.actRIdx c i) = s.cdim c ∧ s.cols (s.actRIdx c i) = s.cdim c

/-- **Sizes of the encoding data**: the encoding slots have the sizes of their letters, the actions of
the reference on the reference and on the carrier letters have the sizes of their letters, and the
reference is nonzero. -/
structure EncSizes (P : (s.Sym ⊕ s.Rem) → Prop) : Prop where
  kpos : 0 < s.kdim
  j_rows : ∀ x, P x → s.rows (jOf L (mcode x)) = s.cdim (mcode x)
  act : ∀ x, P x → ActSz s (mcode x)
  act0 : ActSz s 0

variable {L} {P : (s.Sym ⊕ s.Rem) → Prop}

/-- A matrix of the shape listed with `r` rows and `c` columns equals its `r × c` box. -/
theorem mat_eq_fbox {k r c : ℕ} (hr : s.rows k = r) (hc : s.cols k = c) :
    s.mat A k = fbox r c (s.mat A k) := by
  rw [Shape.mat, hr, hc]; funext i j; simp only [fbox]; split_ifs <;> rfl

/-- Every matrix of the shape is boxed at its listed dimensions. -/
theorem boxed_mat (k : ℕ) : Boxed (s.rows k) (s.cols k) (s.mat A k) := boxed_fbox _ _ _

/-- Under the encoding sizes, the code dimension of a letter is its model dimension. -/
theorem cdimV_eq (hE : EncSizes L P) {x : s.Sym ⊕ s.Rem} (hx : P x) :
    cdimV v L (mcode x) = dm (mcode x) := by
  simp only [cdimV, mcode_ne x, ↓reduceIte]
  rw [M.dim_eq _ (mcode_le x)]
  exact hE.j_rows x hx

/-- For a code with action slot sizes, the right action of the model on `[c]` is the matrix of its
    right action slot. -/
theorem ract_eqc {c : ℕ} (hc : ActSz s c) (hcn : c ≤ s.ncode) {i : ℕ} (hi : i < s.kdim) :
    M.r.ract [c] i = s.mat A (vActR v c i) := by
  rw [M.ract_one _ hcn _ hi]
  exact (mat_eq_fbox (hc i hi).2.2.1 (hc i hi).2.2.2).symm

/-- For a code with action slot sizes, the left action of the model on `[c]` is the matrix of its
    left action slot. -/
theorem lact_eqc {c : ℕ} (hc : ActSz s c) (hcn : c ≤ s.ncode) {i : ℕ} (hi : i < s.kdim) :
    M.r.lact [c] i = s.mat A (vActL v c i) := by
  rw [M.lact_one _ hcn _ hi]
  exact (mat_eq_fbox (hc i hi).1 (hc i hi).2.1).symm

/-- The balancing projection tokens of two letter codes evaluate to `Σ_i R_c(b_i) ⊗ L_d(b_i)`. -/
theorem projTok_evc (hk : 0 < s.kdim) {c d : ℕ} (hc : ActSz s c) (hd : ActSz s d) (hcn : c ≤ s.ncode)
    (hdn : d ≤ s.ncode) :
    ev (projTok v c d) (dm c * dm d, dm c * dm d,
      ∑ i ∈ Finset.range s.kdim, fkron (dm c) (dm c) (dm d) (dm d) (M.r.ract [c] i) (M.r.lact [d] i)) := by
  unfold projTok
  rw [← list_sum_range]
  refine ev_sumTerms _ _ (by rw [Ne, List.range_eq_nil]; exact hk.ne') (fun i hi => ?_)
    (fun i _ => boxed_fkron _ _ _ _ _ _)
  have hi' := List.mem_range.1 hi
  rw [ract_eqc M hc hcn hi', lact_eqc M hd hdn hi']
  have h1 := ev_kron (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) (vActR v c i) 0)
    (ev_mat (vActL v d i) 0) 0 0
  refine ev_congr h1 ?_
  have e1 : s.rows (vActR v c i) = dm c := by rw [M.dim_eq _ hcn]; exact (hc i hi').2.2.1
  have e2 : s.cols (vActR v c i) = dm c := by rw [M.dim_eq _ hcn]; exact (hc i hi').2.2.2
  have e3 : s.rows (vActL v d i) = dm d := by rw [M.dim_eq _ hdn]; exact (hd i hi').1
  have e4 : s.cols (vActL v d i) = dm d := by rw [M.dim_eq _ hdn]; exact (hd i hi').2.1
  simp only [e1, e2, e3, e4]

/-- The projection token of two letters evaluates to the balancing projection of their tensor. -/
theorem projTok_ev (hE : EncSizes L P) {x y : s.Sym ⊕ s.Rem} (hx : P x) (hy : P y) :
    ev (projTok v (mcode x) (mcode y)) (dm (mcode x) * dm (mcode y), dm (mcode x) * dm (mcode y),
      ∑ i ∈ Finset.range s.kdim, fkron (dm (mcode x)) (dm (mcode x)) (dm (mcode y)) (dm (mcode y))
        (M.r.ract [mcode x] i) (M.r.lact [mcode y] i)) :=
  projTok_evc M hE.kpos (hE.act x hx) (hE.act y hy) (mcode_le x) (mcode_le y)

/-- The encoding of a general letter: its encoding slot. -/
def jLe' (A : ℕ → FM) (L : List (ℕ × ℕ)) (x : s.Sym ⊕ s.Rem) : FM := s.mat A (jOf L (mcode x))

/-- **The invariant of the encoding state** of the word `x l'`: its first letter, its size, the size of
its tail, its literal size, and the values of its projection and encoding tokens. -/
def EncOK (L : List (ℕ × ℕ)) (eta : ℕ) (st : EncState) (x : s.Sym ⊕ s.Rem) (l' : List (s.Sym ⊕ s.Rem)) : Prop :=
  st.2.2 = (mcode x, true) ∧ st.2.1.1 = szL dm ((x :: l').map mcode) ∧
    st.2.1.2.1 = szL dm (l'.map mcode) ∧
    st.2.1.2.2 = SymPlGH.Decision.Diagram.wsize (nLe L) (canonL (x :: l')) ∧
    ev st.1.2 (szL dm ((x :: l').map mcode), szL dm ((x :: l').map mcode), M.r.fP ((x :: l').map mcode)) ∧
    ev st.1.1 (szL dm ((x :: l').map mcode), SymPlGH.Decision.Diagram.wsize (nLe L) (canonL (x :: l')),
      wenc M.r (gl M.R M.D) (nLe L) (jLe' A L) (s.mat A eta) (canonL (x :: l')))

/-- The flat projection of a carrier letter in front of a nonempty word: `(P_{c,l₀} ⊗ 1)(1_c ⊗ fP_l)`. -/
theorem fProgram_cons_eq (x y : s.Sym ⊕ s.Rem) (l'' : List ℕ) :
    M.r.fP (mcode x :: mcode y :: l'') =
      fmul (dm (mcode x) * (dm (mcode y) * szL dm l'')) (dm (mcode x) * (dm (mcode y) * szL dm l''))
        (dm (mcode x) * (dm (mcode y) * szL dm l''))
        (fkron (dm (mcode x) * dm (mcode y)) (dm (mcode x) * dm (mcode y)) (szL dm l'') (szL dm l'')
          (∑ i ∈ Finset.range s.kdim, fkron (dm (mcode x)) (dm (mcode x)) (dm (mcode y)) (dm (mcode y))
            (M.r.ract [mcode x] i) (M.r.lact [mcode y] i)) (fid (szL dm l'')))
        (fkron (dm (mcode x)) (dm (mcode x)) (dm (mcode y) * szL dm l'') (dm (mcode y) * szL dm l'')
          (fid (dm (mcode x))) (M.r.fP (mcode y :: l''))) := by
  rw [M.fProgram_cons _ _ (List.cons_ne_nil _ _), fkron_sum_left, fmul_sum_left]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← fkron_assoc, fmul_fkron, szL_cons]
  congr 2
  rcases l'' with _ | ⟨z, l⟩
  · have hb : Boxed (dm (mcode y)) (dm (mcode y)) (M.r.lact [mcode y] i) := by
      rw [M.lact_one _ (mcode_le y) _ (Finset.mem_range.1 hi), M.dim_eq _ (mcode_le y)]
      exact boxed_fbox _ _ _
    simp only [szL_nil]
    rw [fkron_one_right hb]
  · rw [M.lact_cons _ _ (List.cons_ne_nil _ _)]

/-- The encoding of a code list with a head is one encoding step on the encoding of the tail. -/
theorem encOf_cons (c : ℕ) (w : List ℕ) :
    encOf v L eta (c :: w) = encStep v L c (encOf v L eta w) := rfl

/-- **The encoding tokens of a nonempty word evaluate to the word encoding of the model.** -/
theorem encOf_ok (hE : EncSizes L P) : ∀ (l' : List (s.Sym ⊕ s.Rem)) (x : s.Sym ⊕ s.Rem), P x →
    (∀ y ∈ l', P y) → EncOK M L eta (encOf v L eta ((x :: l').map mcode)) x l'
  | [], x, hx, _ => by
    have hc := cdimV_eq M hE hx
    refine ⟨rfl, ?_, rfl, rfl, ?_, ?_⟩
    · show cdimV v L (mcode x) = _
      rw [hc]; simp
    · refine ev_congr (ev_id (mat := s.mat A) (rows := s.rows) (cols := s.cols) (cdimV v L (mcode x)) 0) ?_
      simp [hc, M.fProgram_single]
    · refine ev_congr (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) (jOf L (mcode x)) 0) ?_
      have : s.rows (jOf L (mcode x)) = dm (mcode x) := by rw [M.dim_eq _ (mcode_le x)]; exact hE.j_rows x hx
      simp [this, nLe, jLe', canonL, wenc, SymPlGH.Decision.Diagram.wsize]
  | y :: l'', x, hx, hl => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := encOf_ok hE l'' y (hl y List.mem_cons_self)
      (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    set st := encOf v L eta ((y :: l'').map mcode) with hst
    have hc := cdimV_eq M hE hx
    have hy := hl y List.mem_cons_self
    have hne : st.2.2.2 = true := by rw [h1]
    have hstep : encOf v L eta ((x :: y :: l'').map mcode) = encStepNe v L (mcode x) st := by
      rw [List.map_cons, encOf_cons, ← hst, encStep]
      simp only [hne, ↓reduceIte]
    rw [hstep]
    have hj : s.rows (jOf L (mcode x)) = dm (mcode x) := by rw [M.dim_eq _ (mcode_le x)]; exact hE.j_rows x hx
    have hh : st.2.2.1 = mcode y := by rw [h1]
    have hT : st.2.1.2.1 = szL dm (l''.map mcode) := h3
    have E1 := ev_kron (projTok_ev M hE hx hy) (ev_id (mat := s.mat A) (rows := s.rows) (cols := s.cols)
      (szL dm (l''.map mcode)) 0) 0 0
    have E2 : Ev (s.mat A) s.rows s.cols ([(1, cdimV v L (mcode x), 0)] ++ st.1.2 ++ [(3, 0, 0)])
        (dm (mcode x) * szL dm ((y :: l'').map mcode), dm (mcode x) * szL dm ((y :: l'').map mcode),
          fkron (dm (mcode x)) (dm (mcode x)) (szL dm ((y :: l'').map mcode)) (szL dm ((y :: l'').map mcode))
            (fid (dm (mcode x))) (M.r.fP ((y :: l'').map mcode))) := by
      rw [hc]; exact ev_kron (ev_id _ 0) h5 0 0
    have e11 : dm (mcode x) * dm (mcode y) * szL dm (l''.map mcode) =
        dm (mcode x) * szL dm ((y :: l'').map mcode) := by simp [Nat.mul_assoc]
    have E1' := ev_sizes E1 e11 e11
    have FP := ev_mul E1' E2 0 0
    have etok : encFP v L (mcode x) st = (projTok v (mcode x) (mcode y) ++ [(1, szL dm (l''.map mcode), 0)] ++
        [(3, 0, 0)]) ++ ([(1, cdimV v L (mcode x), 0)] ++ st.1.2 ++ [(3, 0, 0)]) ++ [(2, 0, 0)] := by
      simp [encFP, hh, hT]
    have Ej := ev_kron (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) (jOf L (mcode x)) 0) h6 0 0
    rw [hj] at Ej
    have FJ := ev_mul FP Ej 0 0
    have hfp := fProgram_cons_eq M x y (l''.map mcode)
    refine ⟨rfl, ?_, h2, ?_, ?_, ?_⟩
    · show cdimV v L (mcode x) * st.2.1.1 = _
      rw [hc, h2]; simp
    · show ncV v L (mcode x) * st.2.1.2.2 = _
      rw [h4]; rfl
    · show Ev _ _ _ (encFP v L (mcode x) st) _
      rw [etok]
      refine ev_congr FP ?_
      simp only [List.map_cons, szL_cons] at hfp ⊢
      rw [hfp]
    · show Ev _ _ _ (encFP v L (mcode x) st ++ [(0, jOf L (mcode x), 0)] ++ st.1.1 ++ [(3, 0, 0), (2, 0, 0)]) _
      have e2 : encFP v L (mcode x) st ++ [(0, jOf L (mcode x), 0)] ++ st.1.1 ++ [(3, 0, 0), (2, 0, 0)] =
          encFP v L (mcode x) st ++ ([(0, jOf L (mcode x), 0)] ++ st.1.1 ++ [(3, 0, 0)]) ++ [(2, 0, 0)] := by
        simp
      rw [e2, etok]
      refine ev_congr FJ ?_
      have hol : M.r.ol (gl M.R M.D x ⊗ real (gl M.R M.D) (canonL (y :: l''))) = mcode x :: (y :: l'').map mcode := by
        rw [M.r.ol_tensor, ol_gl, ol_canonL M _ (List.cons_ne_nil _ _)]; rfl
      have hol1 : M.r.ol (real (gl M.R M.D) (canonL (y :: l''))) = (y :: l'').map mcode :=
        ol_canonL M _ (List.cons_ne_nil _ _)
      show _ = (_, _, tensorEnc M.r (gl M.R M.D x) (real (gl M.R M.D) (canonL (y :: l''))) (nLe L x)
        (SymPlGH.Decision.Diagram.wsize (nLe L) (canonL (y :: l''))) (jLe' A L x) _)
      simp only [tensorEnc, FlatCat.osz, hol, hol1, ol_gl]
      simp only [List.map_cons, szL_cons, szL_nil, Nat.mul_one] at hfp ⊢
      rw [← hfp]
      rfl

end Enc

end SymPlGH.Decision.Compile.Bal.RowsEnc
