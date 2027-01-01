module

public import SymPlGH.Decision.Even.Exist.ComplColumns

/-!
# The generators of the completions as states on old words

Section 42: the expansion is bent to a state on `Y = Z_i X Z_k^∨`. A native map between the words of remainders
of two words of whole letters is carried by the inclusions of the remainders, which are unitary (`RemData.wincl_iso`,
`RemData.wincl_coiso`), to a native map between the expansions of the two words; bent by the coordinate cups of the
dual of its input (`NativeE.bendRight`), it is a native state on the expansion of the output followed by the dual of
the expansion of the input, which is the expansion of the output followed by the bent input (`expandW_bentW`). Its
flat read at the pair of assignments `(b, a)` is the state at the expansion of `b ++ a.reverse`
(`RemData.exists_bentState`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct Matrix
open SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert
open scoped Matrix Kronecker BigOperators

/-! ### Bent words of whole letters -/

section Whole

variable {dimE : ℕ → ℕ} {wl : ℕ → Word}

/-- The whole word of the flipped letter is the dual of the whole word. -/
theorem wholeWord_flip (a : Letter) : wholeWord wl (a.1, !a.2) = WordNode.dualWord (wholeWord wl a) := by
  obtain ⟨x, b⟩ := a
  cases b
  · rfl
  · simp [wholeWord, dualWord_dualWord]

/-- The whole index of the flipped letter is the reversed whole index. -/
theorem wholeIdx_flip (a : Letter) (i : ℕ) : wholeIdx dimE wl (a.1, !a.2) i = (wholeIdx dimE wl a i).reverse := by
  obtain ⟨x, b⟩ := a
  cases b <;> simp [wholeIdx]

/-- Bending a word with a head is bending the rest and appending the flipped head. -/
theorem bentW_cons (a : Letter) (W : Word) : bentW (a :: W) = bentW W ++ [(a.1, !a.2)] := by
  simp [bentW]

/-- **The expansion of a bent word** is the dual of the expansion. -/
theorem expandW_bentW : ∀ W : Word, expandW wl (bentW W) = WordNode.dualWord (expandW wl W)
  | [] => by simp [bentW, expandW, WordNode.dualWord]
  | a :: W => by
    rw [bentW_cons, expandW_append, expandW_bentW W]
    simp only [expandW, List.append_nil, wholeWord_flip]
    simp [WordNode.dualWord, List.reverse_append, List.map_append]

/-- **The expansion of a reversed assignment of a bent word** is the reversed expansion. -/
theorem expandI_bentW : ∀ (W : Word) (A : List ℕ), A.length = W.length →
    expandI dimE wl (bentW W) A.reverse = (expandI dimE wl W A).reverse
  | [], [], _ => by simp [bentW, expandI]
  | a :: W, i :: A, h => by
    have hA : A.length = W.length := by simpa using h
    have hl : A.reverse.length = (bentW W).length := by simp [bentW, hA]
    rw [bentW_cons, List.reverse_cons, expandI_append _ _ _ _ hl, expandI_bentW W A hA]
    simp only [expandI, List.append_nil, wholeIdx_flip, List.reverse_append]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

end Whole

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable {E : EvenTableLetters D DL DR C}

/-! ### Bending on the right -/

/-- The dual word has the length of the word. -/
theorem length_dualWord' (V : Word) : (WordNode.dualWord V).length = V.length := by
  simp [WordNode.dualWord]

/-- **A native map bent on the right is a native state** (Section 42): the map `V → W` followed by the coordinate cup of
`V` on `V ++ V^∨` is the state on `W ++ V^∨` whose entry at `w ++ v.reverse` is the entry of the map at `(w, v)`. -/
theorem NativeE.bendRight (Mi : MirrorData D.residuePalette) {V W : Word} {f : List ℕ → List ℕ → ℂ}
    (hf : NativeE E V W f) :
    NativeE E [] (W ++ WordNode.dualWord V) (fun o _ => f (o.take W.length) (o.drop W.length).reverse) := by
  have hcup := NativeE.cup (E := E) (WordNode.dualWord V)
  rw [dualWord_dualWord] at hcup
  have ht := NativeE.tensor Mi hf (NativeE.id (E := E) (WordNode.dualWord V))
  have hc := NativeE.comp hcup ht
  refine hc.congr fun o i vo vi => ?_
  have hl := length_dualWord' V
  have vo₁ : Valid E.dim W (o.take W.length) := Valid.take_append vo
  have vo₂ : Valid E.dim (WordNode.dualWord V) (o.drop W.length) := Valid.drop_append vo
  have vo₂' : Valid E.dim V (o.drop W.length).reverse := (valid_dualWord_iff V _).1 vo₂
  rw [sumOver_append_words]
  have inner : ∀ m₁, Valid E.dim V m₁ →
      sumOver E.dim (WordNode.dualWord V) (fun m₂ =>
        f (o.take W.length) ((m₁ ++ m₂).take V.length) *
          (if o.drop W.length = (m₁ ++ m₂).drop V.length then (1 : ℂ) else 0) *
        (if (m₁ ++ m₂).drop (WordNode.dualWord V).length = ((m₁ ++ m₂).take (WordNode.dualWord V).length).reverse
          then 1 else 0)) =
        (if o.drop W.length = m₁.reverse then (1 : ℂ) else 0) * f (o.take W.length) m₁ := by
    intro m₁ v₁
    have l₁ : m₁.length = V.length := (List.Forall₂.length_eq v₁).symm
    refine (sumOver_congr _ _ fun m₂ _ => ?_).trans (MagicBlocks.sumOver_delta E.dim (WordNode.dualWord V)
      (o.drop W.length) vo₂ (fun m₂ => (if m₂ = m₁.reverse then (1 : ℂ) else 0) * f (o.take W.length) m₁))
    simp only [hl, List.take_left' l₁, List.drop_left' l₁]
    split_ifs <;> ring
  refine (sumOver_congr _ _ inner).trans ?_
  have e : ∀ m₁ : List ℕ, (if o.drop W.length = m₁.reverse then (1 : ℂ) else 0) * f (o.take W.length) m₁ =
      (if (o.drop W.length).reverse = m₁ then (1 : ℂ) else 0) * f (o.take W.length) m₁ := by
    intro m₁
    congr 1
    by_cases h : o.drop W.length = m₁.reverse
    · rw [ite_eq_left h, ite_eq_left (by rw [h, List.reverse_reverse])]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [← h', List.reverse_reverse]))]
  refine (sumOver_congr _ _ fun m₁ _ => e m₁).trans ?_
  exact MagicBlocks.sumOver_delta E.dim V _ vo₂' _

namespace RemData

variable (Q : RemData E) (K : KindObjs D.residuePalette) {wl : ℕ → Word} {nN n : ℕ}

/-- **The inclusion of a word of remainders is an isometry.** -/
theorem wincl_iso : ∀ rs : List ℕ, (Q.wincl K rs)ᴴ * Q.wincl K rs = 1
  | [] => by exact flatUnitMat_iso (E := E)
  | r :: rs => by
    have ih := wincl_iso rs
    show (flatJoin E (Q.host r) (Q.hostW rs) * (Q.incl r ⊗ₖ Q.wincl K rs))ᴴ *
      (flatJoin E (Q.host r) (Q.hostW rs) * (Q.incl r ⊗ₖ Q.wincl K rs)) = 1
    have hi : (Q.incl r)ᴴ * Q.incl r = 1 := Q.iso r
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.mul_assoc,
      ← Matrix.mul_assoc (flatJoin E (Q.host r) (Q.hostW rs))ᴴ, flatJoin_iso, Matrix.one_mul,
      ← Matrix.mul_kronecker_mul, hi, ih]
    exact Matrix.one_kronecker_one

/-- **The flat read of a map between old words carried back to the words of remainders** of two words of whole
letters is the map at the expanded assignments. -/
theorem flat_winclConj (hQ : Q.Letters wl nN n) {W W' : Word} (hW : ∀ a ∈ W, a.1 < n) (hW' : ∀ a ∈ W', a.1 < n)
    (f : List ℕ → List ℕ → ℂ) {ys xs : List ℕ} (vY : Valid (wholeDim E.dim wl) W' ys)
    (vX : Valid (wholeDim E.dim wl) W xs) :
    (Q.family K).flat (remLtrs (W.map (pieceRem nN))) (remLtrs (W'.map (pieceRem nN)))
      ((Q.wincl K (W'.map (pieceRem nN)))ᴴ *
        eMat E (Q.hostW (W.map (pieceRem nN))) (Q.hostW (W'.map (pieceRem nN))) f * Q.wincl K (W.map (pieceRem nN)))
      (flatOf (dimsOf (wholeDim E.dim wl) W') ys) (flatOf (dimsOf (wholeDim E.dim wl) W) xs) =
    f (expandI E.dim wl W' ys) (expandI E.dim wl W xs) := by
  have hh := Q.hostW_letters hQ W hW
  have hh' := Q.hostW_letters hQ W' hW'
  have hsz := Q.sz_letters hQ W hW
  have hsz' := Q.sz_letters hQ W' hW'
  obtain ⟨y, hy⟩ := Q.exists_tuple K (W'.map (pieceRem nN)) ys (hsz' ▸ valid_forall₂ vY)
  obtain ⟨x, hx⟩ := Q.exists_tuple K (W.map (pieceRem nN)) xs (hsz ▸ valid_forall₂ vX)
  have ei : flatOf (dimsOf (wholeDim E.dim wl) W') ys =
      flatOf ((W'.map (pieceRem nN)).map Q.sz) (Q.tupleList K _ y) := by rw [hy, hsz']
  have ek : flatOf (dimsOf (wholeDim E.dim wl) W) xs =
      flatOf ((W.map (pieceRem nN)).map Q.sz) (Q.tupleList K _ x) := by rw [hx, hsz]
  rw [ei, ek, Q.flat_tuple K]
  have vx : Valid E.dim (Q.hostW (W.map (pieceRem nN))) (expandI E.dim wl W xs) := by
    rw [hh]; exact valid_expandI vX
  have vy : Valid E.dim (Q.hostW (W'.map (pieceRem nN))) (expandI E.dim wl W' ys) := by
    rw [hh']; exact valid_expandI vY
  have lx : (Q.tupleList K _ x).length = W.length := by rw [Q.length_tupleList, List.length_map]
  have ly : (Q.tupleList K _ y).length = W'.length := by rw [Q.length_tupleList, List.length_map]
  have inner : ∀ t' : WordAssign E.dim (Q.hostW (W'.map (pieceRem nN))),
      ∑ t : WordAssign E.dim (Q.hostW (W.map (pieceRem nN))),
        eMat E (Q.hostW (W.map (pieceRem nN))) (Q.hostW (W'.map (pieceRem nN))) f t' t *
          Q.wincl K (W.map (pieceRem nN)) t x =
        f (WordAssign.toList _ t') (expandI E.dim wl W xs) := by
    intro t'
    refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) (sum_toList_ite vx (fun l => f (WordAssign.toList _ t') l))
    rw [Q.wincl_apply K, Q.winclL_letters hQ W hW _ _ (by rw [WordAssign.length_toList, hh]) lx, hx, mul_comm]
    rfl
  have outer : ∑ t' : WordAssign E.dim (Q.hostW (W'.map (pieceRem nN))),
      star (Q.wincl K (W'.map (pieceRem nN)) t' y) * f (WordAssign.toList _ t') (expandI E.dim wl W xs) =
      f (expandI E.dim wl W' ys) (expandI E.dim wl W xs) := by
    refine Eq.trans (Finset.sum_congr rfl fun t' _ => ?_) (sum_toList_ite vy (fun l => f l (expandI E.dim wl W xs)))
    rw [Q.wincl_apply K, Q.winclL_letters hQ W' hW' _ _ (by rw [WordAssign.length_toList, hh']) ly, hy]
    split_ifs <;> simp
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, inner]
  exact outer

/-- **A native map between the words of remainders of two words of whole letters, bent to a state on an old word**
(Section 42): there is a native state on the expansion of `Z_out ++ bentW Z_in` whose entry at the expansion of
`b ++ a.reverse` is the flat read of the map at `(b, a)`. -/
theorem exists_bentState (Mi : MirrorData D.residuePalette) (hQ : Q.Letters wl nN n) {Wi Wo : Word}
    (hWi : ∀ a ∈ Wi, a.1 < n) (hWo : ∀ a ∈ Wo, a.1 < n) {Xi Xo : List ELtr} (hXi : remLtrs (Wi.map (pieceRem nN)) = Xi)
    (hXo : remLtrs (Wo.map (pieceRem nN)) = Xo)
    {Γ : Matrix (wordObj (Q.family K).obj Xo).X (wordObj (Q.family K).obj Xi).X ℂ}
    (hΓ : Γ ∈ (wordObj (Q.family K).obj Xi).Hom (wordObj (Q.family K).obj Xo)) :
    ∃ f : List ℕ → List ℕ → ℂ, NativeE E [] (expandW wl (Wo ++ bentW Wi)) f ∧
      ∀ b a, Valid (wholeDim E.dim wl) Wo b → Valid (wholeDim E.dim wl) Wi a →
        (Q.family K).flat Xi Xo Γ (flatOf (dimsOf (wholeDim E.dim wl) Wo) b)
          (flatOf (dimsOf (wholeDim E.dim wl) Wi) a) =
          f (expandI E.dim wl (Wo ++ bentW Wi) (b ++ a.reverse)) [] := by
  subst hXi hXo
  set M := Q.wincl K (Wo.map (pieceRem nN)) * Γ * (Q.wincl K (Wi.map (pieceRem nN)))ᴴ with hM
  let f₀ : List ℕ → List ℕ → ℂ := fun l' l =>
    ∑ t' : WordAssign E.dim (Q.hostW (Wo.map (pieceRem nN))), ∑ t : WordAssign E.dim (Q.hostW (Wi.map (pieceRem nN))),
      if WordAssign.toList _ t' = l' ∧ WordAssign.toList _ t = l then M t' t else 0
  have he : eMat E (Q.hostW (Wi.map (pieceRem nN))) (Q.hostW (Wo.map (pieceRem nN))) f₀ = M := by
    ext t' t
    simp only [eMat, Matrix.of_apply, f₀]
    rw [Fintype.sum_eq_single t' (fun s' hs' => Finset.sum_eq_zero fun s _ => by
      rw [ite_eq_right fun h => hs' (WordAssign.toList_injective _ h.1)]),
      Fintype.sum_eq_single t (fun s hs => by
        rw [ite_eq_right fun h => hs (WordAssign.toList_injective _ h.2)]), ite_eq_left ⟨rfl, rfl⟩]
  have hn₀ : NativeE E (Q.hostW (Wi.map (pieceRem nN))) (Q.hostW (Wo.map (pieceRem nN))) f₀ := by
    unfold NativeE
    rw [he, hM]
    exact comp_mem (adjoint_mem Mi (Q.wincl_mem K Mi _)) (comp_mem hΓ (Q.wincl_mem K Mi _))
  rw [Q.hostW_letters hQ Wi hWi, Q.hostW_letters hQ Wo hWo] at hn₀
  have hb := NativeE.bendRight Mi hn₀
  rw [← expandW_bentW, ← expandW_append] at hb
  refine ⟨_, hb, fun b a vb va => ?_⟩
  have lb : b.length = Wo.length := (List.Forall₂.length_eq vb).symm
  have la : a.length = Wi.length := (List.Forall₂.length_eq va).symm
  have hlen : (expandI E.dim wl Wo b).length = (expandW wl Wo).length := length_expandI _ _ lb
  rw [expandI_append _ _ _ _ lb, expandI_bentW _ _ la]
  simp only [List.take_left' hlen, List.drop_left' hlen, List.reverse_reverse]
  have hΓ' : Γ = (Q.wincl K (Wo.map (pieceRem nN)))ᴴ *
      eMat E (Q.hostW (Wi.map (pieceRem nN))) (Q.hostW (Wo.map (pieceRem nN))) f₀ * Q.wincl K (Wi.map (pieceRem nN)) := by
    rw [he, hM]
    simp only [← Matrix.mul_assoc]
    rw [Q.wincl_iso K, Matrix.one_mul, Matrix.mul_assoc, Q.wincl_iso K, Matrix.mul_one]
  rw [hΓ']
  exact Q.flat_winclConj K hQ hWi hWo f₀ vb va

end RemData

end SymPlGH.Decision.Even.Exist
