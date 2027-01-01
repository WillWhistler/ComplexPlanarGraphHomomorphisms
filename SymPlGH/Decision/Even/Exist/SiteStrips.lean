module

public import SymPlGH.Decision.Even.Exist.SiteKinds
public import SymPlGH.Decision.Even.Exist.NClassBend
public import SymPlGH.Decision.Even.Exist.GenNative

@[expose] public section

attribute [local simp] Function.swap

/-!
# The strips of an even certificate are members of its native class

Section 42 (the strip of the oriented letter `x` on `A_s`: parent `A_s`, slots `[ℓ(x̄), A_s, ℓ(x)]`,
tensor `T(a·P·d + l·d + c, p) = conj P_{s,x}(a·P + p, l·d + c)`; re-rooting a strip at `l` gives the opposite strip,
since `h^{X^∨}_{lp}(c, a) = h^X_{pl}(a, c)`) and Theorem 42.2 (actualness of the pieces).

The passage slot of an oriented whole letter on the strand of a shore, holding the whole blocks, is the flat read of
the passage of the strand through the whole word of the letter, restricted to the range of the letter
(`RemData.mem_nc_pass`): the passage of the word is native for the site of the shore (`siteKinds_passage`), and the
range inclusion of the letter is the coordinate column of its whole indices. The cup of the two orientations of a
whole letter is a member (`RemData.mem_nc_cupFM`). The strip is the adjoint of the passage with its input letter bent
to the dual letter on the left (`NClass.mem_bendL`), so it is a member of the native class
(`RemData.mem_nc_strip`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct Matrix
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.NativeOwner SymPlGH.TwoSorted.FieldReaderCycle
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert
open scoped Matrix Kronecker BigOperators

/-! ### Coordinate columns -/

section Columns

variable {α β γ δ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- Right multiplication by `1 ⊗ v` for a coordinate column matrix `v` selects the column. -/
theorem mul_one_kron_sel (X : Matrix α (β × γ) ℂ) {v : Matrix γ δ ℂ} {sel : δ → γ}
    (hv : ∀ t d, v t d = if t = sel d then 1 else 0) (p : α) (i : β) (d : δ) :
    (X * ((1 : Matrix β β ℂ) ⊗ₖ v)) p (i, d) = X p (i, sel d) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single i (fun i' hi' => Fintype.sum_eq_zero _
      fun t => by rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hi', zero_mul, mul_zero]),
    Fintype.sum_eq_single (sel d) (fun t ht => by
      rw [Matrix.kroneckerMap_apply, hv, ite_eq_right ht, mul_zero, mul_zero])]
  rw [Matrix.kroneckerMap_apply, hv, ite_eq_left rfl, Matrix.one_apply_eq, one_mul, mul_one]

/-- Left multiplication by `vᴴ ⊗ 1` for a coordinate column matrix `v` selects the row. -/
theorem sel_kron_one_mul (Y : Matrix (γ × β) α ℂ) {v : Matrix γ δ ℂ} {sel : δ → γ}
    (hv : ∀ t d, v t d = if t = sel d then 1 else 0) (d : δ) (j : β) (p : α) :
    ((vᴴ ⊗ₖ (1 : Matrix β β ℂ)) * Y) (d, j) p = Y (sel d, j) p := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single (sel d) (fun t ht => Fintype.sum_eq_zero _
      fun j' => by rw [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, hv, ite_eq_right ht, star_zero,
        zero_mul, zero_mul]),
    Fintype.sum_eq_single j (fun j' hj' => by
      rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hj'), mul_zero, zero_mul])]
  rw [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, hv, ite_eq_left rfl, star_one, Matrix.one_apply_eq,
    one_mul, one_mul]

end Columns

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

/-! ### Whole blocks as word blocks -/

/-- **The whole blocks of an oriented whole letter are the blocks of the passage of its whole word** at the whole
indices (Theorem 14.1; on the dual orientation by the mate law). -/
theorem wholeBlocks_wordBlock (W : WholeFill E wl s lay R A) (sh : Bool) (x : ℕ) (o : Bool) {j i : ℕ} (hj : j < q)
    (hi : i < q) (a b : ℕ) :
    wholeBlocks E.dim wl q (tableBlocksC E sh) (x, o) j i a b =
      wordBlock q (tableBlocksC E sh) (wholeWord wl (x, o)) j i (wholeIdx E.dim wl (x, o) a)
        (wholeIdx E.dim wl (x, o) b) := by
  have hl : ∀ c, (unflat (dimsOf E.dim (wl x)) c).length = (wl x).length := fun c => by
    rw [length_unflat]; simp [dimsOf]
  cases o
  · simp only [wholeBlocks, wholeWord, wholeIdx, Bool.false_eq_true, ↓reduceIte]
  · simp only [wholeBlocks, wholeWord, wholeIdx, ↓reduceIte]
    exact (wordBlock_dualWord q (tableBlocksC E sh) (wl x)
      (fun y hy j' i' a' b' => mate_C E sh y (W.old x y hy) j' i' a' b') j i _ _ hj hi (hl a) (hl b)).symm

namespace RemData

variable (Q : RemData E) (Mi : MirrorData D.residuePalette) {nN : ℕ}

/-- **The passage slot of an oriented whole letter on the strand of a shore is a member of the native class**
(Section 14): from the site and the letter to the letter and the site. -/
theorem mem_nc_pass (hQ : Q.Letters wl nN R.letters.length) (W : WholeFill E wl s lay R A) (sh : Bool) {x : ℕ}
    (hx : x < R.letters.length) (o : Bool) {M : FM} (hbox : Boxed (R.dim x * q) (q * R.dim x) M)
    (hM : ∀ a < R.dim x, ∀ j < q, ∀ i < q, ∀ b < R.dim x,
      M (a * q + j) (i * R.dim x + b) = wholeBlocks E.dim wl q (tableBlocksC E sh) (x, o) j i a b) :
    M ∈ ((Q.family (siteKinds DL DR)).nc Mi).N [.kind (shoreKind sh), .rem (pieceRem nN (x, o) + 1)]
      [.rem (pieceRem nN (x, o) + 1), .kind (shoreKind sh)] := by
  have hhost : Q.host (pieceRem nN (x, o)) = wholeWord wl (x, o) := hQ.host x hx o
  have hszc : Q.sz (pieceRem nN (x, o)) = R.dim x := (hQ.sz x hx o).trans (W.dim x hx).symm
  obtain ⟨Y⟩ := E.exists_wordPacket (Q.host (pieceRem nN (x, o)))
    (by rw [hhost]; exact wholeWord_old W (x, o)) (by rw [hhost]; exact wholeWord_chain W (x, o) hx)
  set S := (siteKinds DL DR).obj (shoreKind sh) with hS
  obtain ⟨W', hW', hW'e⟩ := siteKinds_passage Mi sh Y
  -- the coordinate columns of the inclusion of the letter
  have hsel : ∀ b : Fin (Q.sz (pieceRem nN (x, o))), ∃ tb : WordAssign E.dim (Q.host (pieceRem nN (x, o))),
      WordAssign.toList _ tb = wholeIdx E.dim wl (x, o) b ∧
        ∀ t, Q.incl (pieceRem nN (x, o)) t b = if t = tb then 1 else 0 := by
    intro b
    have hb : b.val < wholeDim E.dim wl x := lt_of_lt_of_eq b.isLt (hQ.sz x hx o)
    have hv : Valid E.dim (Q.host (pieceRem nN (x, o))) (wholeIdx E.dim wl (x, o) b) := by
      rw [hhost]; exact valid_wholeIdx (x, o) hb
    obtain ⟨tb, htb⟩ := exists_wordAssign_of_valid hv
    refine ⟨tb, htb, fun t => ?_⟩
    show Q.vec (pieceRem nN (x, o)) (WordAssign.toList _ t) b.val = _
    rw [hQ.vec x hx o]
    by_cases ht : t = tb
    · rw [ite_eq_left (by rw [ht, htb]), ite_eq_left ht]
    · rw [ite_eq_right (fun e => ht (WordAssign.toList_injective _ (e.trans htb.symm))), ite_eq_right ht]
  choose sel hsel₁ hsel₂ using hsel
  have hWt : ((Q.incl (pieceRem nN (x, o)))ᴴ ⊗ₖ (1 : Matrix S.X S.X ℂ)) * W' *
      ((1 : Matrix S.X S.X ℂ) ⊗ₖ Q.incl (pieceRem nN (x, o))) ∈
      (S.tensor (Q.obj (pieceRem nN (x, o)))).Hom ((Q.obj (pieceRem nN (x, o))).tensor S) :=
    comp_mem (tensor_mem (one_mem S) (Q.incl_mem _))
      (comp_mem hW' (tensor_mem (adjoint_mem Mi (Q.incl_mem _)) (one_mem S)))
  have hd : (Q.family (siteKinds DL DR)).sz (.rem (pieceRem nN (x, o) + 1)) = R.dim x := hszc
  have hk : (Q.family (siteKinds DL DR)).sz (.kind (shoreKind sh)) = q := siteSz_shoreKind sh
  refine (Q.family (siteKinds DL DR)).mem_nc_two Mi (.kind (shoreKind sh)) (.rem (pieceRem nN (x, o) + 1))
    (.rem (pieceRem nN (x, o) + 1)) (.kind (shoreKind sh)) hWt (by rw [hd, hk]; exact hbox) fun a j i b => ?_
  have ha : Fin.val (n := Q.sz (pieceRem nN (x, o))) a < R.dim x := lt_of_lt_of_eq (Fin.isLt a) hszc
  have hb : Fin.val (n := Q.sz (pieceRem nN (x, o))) b < R.dim x := lt_of_lt_of_eq (Fin.isLt b) hszc
  have hval : (((Q.incl (pieceRem nN (x, o)))ᴴ ⊗ₖ (1 : Matrix S.X S.X ℂ)) * W' *
      ((1 : Matrix S.X S.X ℂ) ⊗ₖ Q.incl (pieceRem nN (x, o)))) (a, j) (i, b) = W' (sel a, j) (i, sel b) := by
    rw [mul_one_kron_sel _ (fun t d => hsel₂ d t), sel_kron_one_mul _ (fun t d => hsel₂ d t)]
  rw [hval, hW'e, hsel₁ a, hsel₁ b]
  have er : ∀ c : Fin (Q.sz (pieceRem nN (x, o))),
      ((Q.family (siteKinds DL DR)).eqv (.rem (pieceRem nN (x, o) + 1)) c : ℕ) = (c : ℕ) := fun _ => rfl
  have ek : ∀ c : S.X, ((Q.family (siteKinds DL DR)).eqv (.kind (shoreKind sh)) c : ℕ) =
      ((siteKinds DL DR).eqv (shoreKind sh) c : ℕ) := fun _ => rfl
  rw [er a, er b, ek j, ek i]
  have hj := siteKinds_eqv (DL := DL) (DR := DR) sh j
  have hi := siteKinds_eqv (DL := DL) (DR := DR) sh i
  generalize ((siteKinds DL DR).eqv (shoreKind sh) j : ℕ) = j' at hj ⊢
  generalize ((siteKinds DL DR).eqv (shoreKind sh) i : ℕ) = i' at hi ⊢
  rw [hk, hd, hM _ ha _ hj _ hi _ hb, wholeBlocks_wordBlock W sh x o hj hi, hhost]

/-- **The cup of the two orientations of a whole letter is a member of the native class**
(Section 42 and Theorem 42.2, the
coordinate cups). -/
theorem mem_nc_cupFM (hQ : Q.Letters wl nN R.letters.length) (W : WholeFill E wl s lay R A) {x : ℕ}
    (hx : x < R.letters.length) (b : Bool) {M : FM} (hbox : Boxed (R.dim x * R.dim x) 1 M)
    (hval : ∀ a < R.dim x, ∀ a' < R.dim x, M (a * R.dim x + a') 0 = if a = a' then 1 else 0) :
    M ∈ ((Q.family (siteKinds DL DR)).nc Mi).N []
      [.rem (pieceRem nN (x, b) + 1), .rem (pieceRem nN (x, !b) + 1)] := by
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
  have hd : R.dim x = wholeDim E.dim wl x := W.dim x hx
  refine Q.mem_nc_letters (siteKinds DL DR) Mi hQ (W := []) (W' := [(x, b), (x, !b)])
    (fun a ha => absurd ha List.not_mem_nil) hW' hf ?_ fun ys xs vy vx => ?_
  · have e : (dimsOf (wholeDim E.dim wl) [(x, b), (x, !b)]).prod = R.dim x * R.dim x := by
      simp [dimsOf, hd]
    have e' : (dimsOf (wholeDim E.dim wl) []).prod = 1 := rfl
    rw [e, e']
    exact hbox
  · obtain ⟨a, a', rfl, ha, ha'⟩ := valid_two_letters vy
    rw [valid_nil_eq vx, flatOf_nil_dims, SymPlGH.Decision.Even.Exist.flatOf_two (wholeDim E.dim wl) (x, b) (x, !b) a a',
      ← hd]
    rw [hval a (by rw [hd]; exact ha) a' (by rw [hd]; exact ha')]
    have he : expandI E.dim wl [(x, b), (x, !b)] [a, a'] =
        wholeIdx E.dim wl (x, b) a ++ wholeIdx E.dim wl (x, !b) a' := by simp [expandI]
    show _ = if (expandI E.dim wl [(x, b), (x, !b)] [a, a']).drop (wl x).length =
        ((expandI E.dim wl [(x, b), (x, !b)] [a, a']).take (wl x).length).reverse then 1 else 0
    rw [he]
    have hc := cupCond_iff x ha ha' b
    by_cases h : a = a'
    · rw [ite_eq_left h, ite_eq_left (hc.2 h)]
    · rw [ite_eq_right h, ite_eq_right (fun e => h (hc.1 e))]

/-- **The strip of an oriented whole letter on the strand of a shore is a member of the native class** (Section 42 and
Theorem 42.2): the adjoint of the passage of the letter, with its input letter bent through the cup to the dual letter
on the
left. -/
theorem mem_nc_strip (hQ : Q.Letters wl nN R.letters.length) (W : WholeFill E wl s lay R A) (sh : Bool) {x : ℕ}
    (hx : x < R.letters.length) (b : Bool) {M : FM} (hbox : Boxed (R.dim x * q * R.dim x) q M)
    (hM : ∀ a < R.dim x, ∀ l < q, ∀ c < R.dim x, ∀ p < q,
      M (a * q * R.dim x + l * R.dim x + c) p = star (passR s lay A R sh (x, b) p l a c)) :
    M ∈ ((Q.family (siteKinds DL DR)).nc Mi).N [.kind (shoreKind sh)]
      [.rem (pieceRem nN (x, !b) + 1), .kind (shoreKind sh), .rem (pieceRem nN (x, b) + 1)] := by
  have hP := Q.mem_nc_pass Mi hQ W sh hx b
    (M := fbox (R.dim x * q) (q * R.dim x) ((evenAug s lay).mat A (R.slot sh (x, b)))) (boxed_fbox _ _ _)
    (fun a ha j hj i hi c hc => by
      simp only [fbox, rm_lt ha hj, rm_lt hi hc, and_self, ite_true]
      exact W.pass sh b x hx j i a c hj hi ha hc)
  have hC := Q.mem_nc_cupFM Mi hQ W hx (!b)
    (M := fun i j => if j = 0 ∧ i < R.dim x * R.dim x ∧ i / R.dim x = i % R.dim x then 1 else 0)
    (fun i j h => ite_eq_right fun hc => h ⟨hc.2.1, by rw [hc.1]; exact Nat.one_pos⟩)
    (fun a ha a' ha' => by
      simp only [rm_lt ha ha', LetterFamily.rowmajor_div ha', LetterFamily.rowmajor_mod ha', true_and])
  rw [Bool.not_not] at hC
  have hdℓ : (Q.family (siteKinds DL DR)).sz (.rem (pieceRem nN (x, b) + 1)) = R.dim x :=
    (hQ.sz x hx b).trans (W.dim x hx).symm
  have hk : (Q.family (siteKinds DL DR)).sz (.kind (shoreKind sh)) = q := siteSz_shoreKind sh
  have hY : eszL (Q.family (siteKinds DL DR)).sz [.kind (shoreKind sh), .rem (pieceRem nN (x, b) + 1)] =
      q * R.dim x := by rw [LetterFamily.eszL_two, hk, hdℓ]
  have hRK : eszL (Q.family (siteKinds DL DR)).sz [.rem (pieceRem nN (x, b) + 1), .kind (shoreKind sh)] =
      R.dim x * q := by rw [LetterFamily.eszL_two, hk, hdℓ]
  have hX : eszL (Q.family (siteKinds DL DR)).sz [.kind (shoreKind sh)] = q := by
    rw [LetterFamily.eszL_one, hk]
  refine ((Q.family (siteKinds DL DR)).nc Mi).mem_bendL (ℓ := .rem (pieceRem nN (x, b) + 1))
    (ℓ' := .rem (pieceRem nN (x, !b) + 1)) (X := [.kind (shoreKind sh)])
    (Y := [.kind (shoreKind sh), .rem (pieceRem nN (x, b) + 1)]) (((Q.family (siteKinds DL DR)).nc Mi).adj hP) hC
    ((hQ.sz x hx (!b)).trans (hQ.sz x hx b).symm) ?_ ?_ ?_
  · intro a ha a' ha'
    rw [hdℓ] at ha ha' ⊢
    simp only [rm_lt ha ha', LetterFamily.rowmajor_div ha', LetterFamily.rowmajor_mod ha', true_and]
  · rw [hdℓ, hY, hX]
    exact Boxed.mono hbox (by ring) rfl
  · intro a ha y hy p hp
    rw [hdℓ] at ha
    rw [hY] at hy ⊢
    rw [hX] at hp ⊢
    rw [hRK, fadj_lt hy (rm_lt ha hp)]
    obtain ⟨l, c, hl, hc, rfl⟩ : ∃ l c, l < q ∧ c < R.dim x ∧ y = l * R.dim x + c :=
      ⟨y / R.dim x, y % R.dim x, div_lt_of_lt_mul' hy, Nat.mod_lt _ (pos_of_lt_mul_right hy),
        (Nat.div_add_mod' y _).symm⟩
    rw [show a * (q * R.dim x) + (l * R.dim x + c) = a * q * R.dim x + l * R.dim x + c by ring,
      hM a ha l hl c hc p hp, passR_whole E wl W sh (x, b) hx p l a c (by rw [W.P]; exact hp) (by rw [W.P]; exact hl) ha hc]
    simp only [fbox, rm_lt ha hp, rm_lt hl hc, and_self, ite_true]
    rw [W.pass sh b x hx p l a c hp hl ha hc]

end RemData

end SymPlGH.Decision.Even.Exist
