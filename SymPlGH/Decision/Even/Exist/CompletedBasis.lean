module

public import SymPlGH.Decision.Even.Exist.ComplFill

/-!
# The expansion of a completion generator over a basis of actual states

Section 42 (the bent state on `Y = Z_i X Z_k^∨` equals `∑_ν J_ν(ω_{B_ν} ⊗ ω_{A_ν})`), with the completion on
the occupied range, where Lemma 14.20 applies separately to these paid states, and the number of terms of a
generator (Theorem 42.2).

A native state on an old word `U` lies in the span of the actual states on `U`; a basis of this span chosen among the
actual states has at most as many elements as `U` has assignments (`card_wordAssign`), so the state is a combination
of at most `dim U` actual states, each of which is a completed coupon by Lemma 14.20 (`exists_completedExpansionB`).

For a completion generator `Γ_e = (v_n ⊗ 1_y) e† v_k†` the map is not zero: `v_k` and `v_n` are isometries, `e` is a
coisometry onto the name `H_k`, and names have positive dimension (`RemData.name_sz_pos`); so `(Γ_e v_k)† (Γ_e v_k) =
e e† = 1` on `H_k` (`BlockSys.gamma_ne_zero`). Its bent state is therefore a combination of at least one and at most
`dim U` actual terms (`BlockSys.exists_genExpansionB`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct Matrix
open SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert
open scoped Matrix Kronecker BigOperators

/-- **The number of assignments of a word** is the product of the dimensions of its letters. -/
theorem card_wordAssign (dim : ℕ → ℕ) : ∀ W : Word, Fintype.card (WordAssign dim W) = (dimsOf dim W).prod
  | [] => by
    show Fintype.card Unit = _
    simp [dimsOf]
  | x :: W => by
    show Fintype.card (Fin (dim x.1) × WordAssign dim W) = _
    rw [Fintype.card_prod, Fintype.card_fin, card_wordAssign dim W]
    simp [dimsOf]

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable {E : EvenTableLetters D DL DR C}

/-- **A native state is a combination of at most `dim U` completed coupons** (Lemma 14.20): the actual states of
the combination are chosen among a basis of the span of the actual states on the word. -/
theorem exists_completedExpansionB {U : Word} (old : ∀ a ∈ U, a.1 ∈ E.oldLetters)
    (based : PathChain E.letterPath 1 U) {f : List ℕ → List ℕ → ℂ} (hf : NativeE E [] U f) :
    ∃ (m : ℕ) (a : Fin m → DL.Label) (b : Fin m → DR.Label) (J : Fin m → List ℕ → E.K.K) (κ : Fin m → ℂ),
      m ≤ (dimsOf E.dim U).prod ∧
      (∀ i, E.ActualState (U ++ [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false (a i), false),
        (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true (b i), false)]) (J i)) ∧
      (∀ i sh, IsNaturalState E.dim q (E.pass sh) (U ++
        [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false (a i), false),
          (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true (b i), false)]) (J i)) ∧
      ∀ o, Valid E.dim U o → f o [] = ∑ i, κ i *
        ∑ x : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false (a i))),
          ∑ y : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true (b i))),
            E.K.complexEmbedding (J i (o ++ [x.val, y.val])) * E.K.complexEmbedding (E.vacStateL (a i) [x.val]) *
              E.K.complexEmbedding (E.vacStateR (b i) [y.val]) := by
  classical
  have hspan : eMat E [] U f ∈ Submodule.span ℂ {s' | ∃ e, E.ActualState U e ∧ s' = OldTable.stateVec E U e} := by
    rw [← OldTable.mem_unitHom_iff]
    exact hf
  obtain ⟨Bs, hBS, hBspan, hBli⟩ := exists_linearIndependent ℂ
    {s' : Matrix (WordAssign E.dim U) (WordAssign E.dim []) ℂ | ∃ e, E.ActualState U e ∧ s' = OldTable.stateVec E U e}
  have hBfin : Bs.Finite := hBli.set_finite_of_isNoetherian
  let inst : Fintype Bs := hBfin.fintype
  have hcard : Fintype.card Bs ≤ (dimsOf E.dim U).prod := by
    have h := hBli.fintype_card_le_finrank
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, card_wordAssign, card_wordAssign] at h
    simpa [dimsOf] using h
  have hmem : eMat E [] U f ∈ Submodule.span ℂ Bs := by rw [hBspan]; exact hspan
  obtain ⟨c, hsum⟩ := (Submodule.mem_span_iff_of_fintype).1 hmem
  set m := Fintype.card Bs
  let g : Fin m → Bs := fun i => (Fintype.equivFin Bs).symm i
  have hg : ∀ i, ∃ e, E.ActualState U e ∧ ((g i : Bs) : Matrix (WordAssign E.dim U) (WordAssign E.dim []) ℂ) =
      OldTable.stateVec E U e := fun i => hBS (g i).2
  choose e he hge using hg
  choose a b J σ hσ hact hnat hlaw using fun i => completedCoupon_of_actual old based (he i)
  refine ⟨m, a, b, J, fun i => c (g i) / E.K.complexEmbedding (σ i), hcard, hact, hnat, fun o vo => ?_⟩
  obtain ⟨t, rfl⟩ := exists_wordAssign_of_valid vo
  have hf' : f (WordAssign.toList U t) [] = eMat E [] U f t () := rfl
  have hent : eMat E [] U f t () = ∑ i, c (g i) * ((g i : Bs) : Matrix (WordAssign E.dim U) (WordAssign E.dim []) ℂ) t () := by
    rw [← hsum]
    refine (Matrix.sum_apply t () Finset.univ _).trans ?_
    rw [← (Fintype.equivFin Bs).symm.sum_comp]
    rfl
  rw [hf', hent]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hge i]
  change c (g i) * E.K.complexEmbedding (e i (WordAssign.toList U t)) = _
  have hl := congrArg E.K.complexEmbedding (hlaw i _ vo)
  simp only [map_sum, map_mul] at hl
  have hne : E.K.complexEmbedding (σ i) ≠ 0 := (map_ne_zero _).mpr (hσ i)
  rw [hl]
  field_simp

namespace RemData

variable (Q : RemData E) (K : KindObjs D.residuePalette) {wl : ℕ → Word} {nN n : ℕ}

/-- **A name has positive dimension**: its range projection is minimal, hence not zero. -/
theorem name_sz_pos (hN : Q.Names nN) {r : ℕ} (hr : r < nN) : 0 < Q.sz r := by
  by_contra h
  apply (hN.minimal r hr).ne_zero
  ext i j
  simp only [rproj, Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  exact absurd k.isLt (by omega)

/-- **The coordinates of the unit and of a name are not empty.** -/
theorem nonempty_rem (hN : Q.Names nN) {c : ℕ} (hc : c ≤ nN) : Nonempty (wordObj (Q.family K).obj [ELtr.rem c]).X := by
  have hpos : 0 < eszL (Q.family K).sz [ELtr.rem c] := by
    rw [Q.eszL_single K]
    rcases c with _ | r
    · exact Nat.one_pos
    · exact Q.name_sz_pos hN (by omega)
  exact ⟨((Q.family K).wordEqv [ELtr.rem c]).symm ⟨0, hpos⟩⟩

/-- **A native map between words of remainders whose flat read vanishes at the valid coordinates of the whole letters
is zero.** -/
theorem eq_zero_of_flat_valid (hQ : Q.Letters wl nN n) {Wi Wo : Word} (hWi : ∀ a ∈ Wi, a.1 < n)
    (hWo : ∀ a ∈ Wo, a.1 < n) {Xi Xo : List ELtr} (hXi : remLtrs (Wi.map (pieceRem nN)) = Xi)
    (hXo : remLtrs (Wo.map (pieceRem nN)) = Xo)
    {Γ : Matrix (wordObj (Q.family K).obj Xo).X (wordObj (Q.family K).obj Xi).X ℂ}
    (h : ∀ b a, Valid (wholeDim E.dim wl) Wo b → Valid (wholeDim E.dim wl) Wi a →
      (Q.family K).flat Xi Xo Γ (flatOf (dimsOf (wholeDim E.dim wl) Wo) b)
        (flatOf (dimsOf (wholeDim E.dim wl) Wi) a) = 0) : Γ = 0 := by
  subst hXi hXo
  ext y x
  have hy := Q.tupleList_valid K _ y
  have hx := Q.tupleList_valid K _ x
  rw [Q.sz_letters hQ Wo hWo] at hy
  rw [Q.sz_letters hQ Wi hWi] at hx
  have h' := h _ _ (valid_of_forall₂ hy) (valid_of_forall₂ hx)
  rw [← Q.sz_letters hQ Wo hWo, ← Q.sz_letters hQ Wi hWi, Q.flat_tuple K Γ y x] at h'
  rw [Matrix.zero_apply]
  exact h'

end RemData

namespace BlockSys

variable {Q : RemData E} {K : KindObjs D.residuePalette} {nN n : ℕ} (bs : BlockSys Q K nN n)
variable {s : Shape} {A : ℕ → FM} {R : EvenRoles} {Pr : PRoles}

/-- **A completion generator is not zero** (Section 42): `v_n`, `v_k` isometries and the block `e` a coisometry onto the
unit or a name give `(Γ_e v_k)† (Γ_e v_k) = 1` on `H_k`, a space of positive dimension. -/
theorem gamma_ne_zero (hN : Q.Names nN) {c : ℕ} (hc : c ≤ nN) {y : Letter} (hy : y.1 < n) (k : Fin (bs.m c y))
    {Wn Wk : List ELtr} {vn : Matrix (wordObj (Q.family K).obj Wn).X (wordObj (Q.family K).obj [.rem c]).X ℂ}
    (hvn : vnᴴ * vn = 1)
    {vk : Matrix (wordObj (Q.family K).obj Wk).X (wordObj (Q.family K).obj [.rem (bs.code c y k)]).X ℂ}
    (hvk : vkᴴ * vk = 1) :
    ((Q.family K).splitMat Wn [.rem (pieceRem nN y + 1)])ᴴ *
        (vn ⊗ₖ (1 : Matrix (wordObj (Q.family K).obj [.rem (pieceRem nN y + 1)]).X
          (wordObj (Q.family K).obj [.rem (pieceRem nN y + 1)]).X ℂ)) *
        (Q.family K).splitMat [.rem c] [.rem (pieceRem nN y + 1)] * (bs.eApp c y k)ᴴ * vkᴴ ≠ 0 := by
  intro h0
  set S := (Q.family K).splitMat Wn [.rem (pieceRem nN y + 1)] with hS
  set S' := (Q.family K).splitMat [.rem c] [.rem (pieceRem nN y + 1)] with hS'
  set I1 := (1 : Matrix (wordObj (Q.family K).obj [.rem (pieceRem nN y + 1)]).X
    (wordObj (Q.family K).obj [.rem (pieceRem nN y + 1)]).X ℂ) with hI1
  set X := Sᴴ * (vn ⊗ₖ I1) * S' * (bs.eApp c y k)ᴴ with hX
  have hX0 : X = 0 := by
    have h1 : X * vkᴴ * vk = 0 := by rw [h0, Matrix.zero_mul]
    rwa [Matrix.mul_assoc, hvk, Matrix.mul_one] at h1
  have hiso : Xᴴ * X = 1 := by
    have e1 : Xᴴ = bs.eApp c y k * S'ᴴ * (vnᴴ ⊗ₖ I1) * S := by
      rw [hX]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker,
        hI1, Matrix.conjTranspose_one, Matrix.mul_assoc]
    have hSS : S * Sᴴ = 1 := Q.splitMat_coiso K Wn [.rem (pieceRem nN y + 1)]
    have hS'S' : S'ᴴ * S' = 1 := Q.splitMat_iso K [.rem c] [.rem (pieceRem nN y + 1)]
    have hkr : (vnᴴ ⊗ₖ I1) * (vn ⊗ₖ I1) = 1 := by
      rw [← Matrix.mul_kronecker_mul, hvn, hI1, Matrix.mul_one, Matrix.one_kronecker_one]
    rw [e1, hX]
    calc bs.eApp c y k * S'ᴴ * (vnᴴ ⊗ₖ I1) * S * (Sᴴ * (vn ⊗ₖ I1) * S' * (bs.eApp c y k)ᴴ)
        = bs.eApp c y k * (S'ᴴ * ((vnᴴ ⊗ₖ I1) * ((S * Sᴴ) * ((vn ⊗ₖ I1) * (S' * (bs.eApp c y k)ᴴ))))) := by
          simp only [Matrix.mul_assoc]
      _ = bs.eApp c y k * (S'ᴴ * S' * (bs.eApp c y k)ᴴ) := by
          rw [hSS, Matrix.one_mul, ← Matrix.mul_assoc (vnᴴ ⊗ₖ I1), hkr, Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hS'S', Matrix.one_mul, bs.eApp_coiso hc hy k]
  rw [hX0, Matrix.mul_zero] at hiso
  obtain ⟨x⟩ := Q.nonempty_rem K hN (bs.code_le c y k)
  have hxx := congrFun (congrFun hiso x) x
  simp only [Matrix.zero_apply, Matrix.one_apply_eq] at hxx
  exact zero_ne_one hxx

/-- **The bent generator is a combination of at least one and at most `dim U` actual completed coupons** (Section 42,
Theorem 42.2 and
Lemma 14.20), each natural for both strands, on the expansion `U` of `Z_n y ++ bentW Z_k`. -/
theorem exists_genExpansionB (Mi : MirrorData D.residuePalette) {wl : ℕ → Word} {lay : EvenLayout}
    (hN : Q.Names nN) (hL : Q.Letters wl nN n) (W : WholeFill E wl s lay R A) (hl : bs.Laid s A R Pr) {Nr : NRoles}
    (hpath : ∀ k ≤ nN, bs.PathOK 0 (Nr.path k) ∧ bs.endCode (Nr.path k) = k)
    (g : (ℕ × Letter × ℕ) × NFCoupon) (hc : g.1.1 ≤ nN) (hy : g.1.2.1.1 < n) (hj : g.1.2.2 < bs.m g.1.1 g.1.2.1) :
    ∃ (m : ℕ) (a : Fin m → DL.Label) (b : Fin m → DR.Label) (J : Fin m → List ℕ → E.K.K) (κ : Fin m → ℂ),
      0 < m ∧ m ≤ (dimsOf E.dim (expandW wl (genOut Nr g ++ bentW (genIn s Pr Nr g)))).prod ∧
      (∀ i, E.ActualState (expandW wl (genOut Nr g ++ bentW (genIn s Pr Nr g)) ++
        [(E.bankN false (a i), false), (E.bankN true (b i), false)]) (J i)) ∧
      (∀ i sh, IsNaturalState E.dim q (E.pass sh) (expandW wl (genOut Nr g ++ bentW (genIn s Pr Nr g)) ++
        [(E.bankN false (a i), false), (E.bankN true (b i), false)]) (J i)) ∧
      ∀ bb aa, Valid R.dim (genOut Nr g) bb → Valid R.dim (genIn s Pr Nr g) aa →
        gammaMat s R Pr lay Nr A g (flatOf (dimsOf R.dim (genOut Nr g)) bb)
          (flatOf (dimsOf R.dim (genIn s Pr Nr g)) aa) =
          ∑ i, expTerm E (a i) (b i) (J i) (κ i)
            (expandI E.dim wl (genOut Nr g ++ bentW (genIn s Pr Nr g)) (bb ++ aa.reverse)) := by
  obtain ⟨sl, he, -⟩ := bs.stepEntry_eq hl hc hy hj
  have hge : (genEntry s Pr g).1 = bs.code g.1.1 g.1.2.1 ⟨g.1.2.2, hj⟩ := by
    show (stepEntry s Pr g.1.1 (g.1.2.1, g.1.2.2)).1 = _
    rw [he]
  obtain ⟨hokn, hendn⟩ := hpath g.1.1 hc
  obtain ⟨hokk, hendk⟩ := hpath _ (bs.code_le g.1.1 g.1.2.1 ⟨g.1.2.2, hj⟩)
  have cn := bs.exists_nameColumn Mi hl lay hokn
  rw [hendn] at cn
  obtain ⟨vn, hvn, hvni, hvMn⟩ := cn
  have ck := bs.exists_nameColumn Mi hl lay hokk
  rw [hendk] at ck
  obtain ⟨vk, hvk, hvki, hvMk⟩ := ck
  have hgam := bs.gammaMat_eq hl lay hc hy hj vn vk hvMn hvMk
  -- the native generator
  have hΓ := comp_mem (adjoint_mem Mi hvk)
    (comp_mem (adjoint_mem Mi (bs.eApp_mem g.1.1 g.1.2.1 ⟨g.1.2.2, hj⟩))
      (comp_mem ((Q.family K).splitMat_mem Mi [.rem g.1.1] [.rem (pieceRem nN g.1.2.1 + 1)])
        (comp_mem (tensor_mem hvn (one_mem (wordObj (Q.family K).obj [.rem (pieceRem nN g.1.2.1 + 1)])))
          (adjoint_mem Mi ((Q.family K).splitMat_mem Mi
            (remLtrs ((pathWord (Nr.path g.1.1)).map (pieceRem nN))) [.rem (pieceRem nN g.1.2.1 + 1)])))))
  -- the letters of the two words
  have hlo : ∀ x ∈ genOut Nr g, x.1 < n := by
    intro x hx
    simp only [genOut, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact bs.pathOK_letters _ 0 hokn x hx
    · exact hy
  have hli : ∀ x ∈ genIn s Pr Nr g, x.1 < n := by
    intro x hx
    simp only [genIn, hge] at hx
    exact bs.pathOK_letters _ 0 hokk x hx
  have hXo : remLtrs ((genOut Nr g).map (pieceRem nN)) =
      remLtrs ((pathWord (Nr.path g.1.1)).map (pieceRem nN)) ++ [.rem (pieceRem nN g.1.2.1 + 1)] := by
    simp [genOut, remLtrs]
  have hXi : remLtrs ((genIn s Pr Nr g).map (pieceRem nN)) =
      remLtrs ((pathWord (Nr.path (bs.code g.1.1 g.1.2.1 ⟨g.1.2.2, hj⟩))).map (pieceRem nN)) := by
    simp only [genIn, hge]
  obtain ⟨f, hf, hfv⟩ := Q.exists_bentState K Mi hL hli hlo hXi hXo hΓ
  -- the expansion of the bent state
  have hlen := hl.len
  have hold : ∀ x ∈ expandW wl (genOut Nr g ++ bentW (genIn s Pr Nr g)), x.1 ∈ E.oldLetters :=
    expandW_old W _
  have hletters : ∀ x ∈ genOut Nr g ++ bentW (genIn s Pr Nr g), x.1 < R.letters.length := by
    intro x hx
    rw [hlen]
    rcases List.mem_append.1 hx with hx | hx
    · exact hlo x hx
    · simp only [bentW, List.mem_map, List.mem_reverse] at hx
      obtain ⟨x', hx', rfl⟩ := hx
      exact hli x' hx'
  have hbased := expandW_chain W _ hletters
  obtain ⟨m, a, b, J, κ, hmle, hact, hnat, hexp⟩ := exists_completedExpansionB hold hbased hf
  -- at least one term: the generator is not zero
  have hpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · exfalso
      subst hm0
      refine bs.gamma_ne_zero hN hc hy ⟨g.1.2.2, hj⟩ hvni hvki
        (Q.eq_zero_of_flat_valid K hL hli hlo hXi hXo fun bb aa vb va => ?_)
      refine (hfv bb aa vb va).trans ?_
      rw [hexp _ (valid_expandI (valid_append vb (valid_bentW va)))]
      simp
    · exact hm0
  refine ⟨m, a, b, J, fun i => κ i * star (bankVacScale (DL := DL) (DR := DR) false (a i)) *
    star (bankVacScale (DL := DL) (DR := DR) true (b i)), hpos, hmle, hact, hnat, fun bb aa vb va => ?_⟩
  have hdims : ∀ X : Word, (∀ x ∈ X, x.1 < n) → dimsOf R.dim X = dimsOf (wholeDim E.dim wl) X := by
    intro X hX
    simp only [dimsOf]
    exact List.map_congr_left fun x hx => W.dim x.1 (hlen ▸ hX x hx)
  have vb' : Valid (wholeDim E.dim wl) (genOut Nr g) bb :=
    valid_of_forall₂ (hdims _ hlo ▸ valid_forall₂ vb)
  have va' : Valid (wholeDim E.dim wl) (genIn s Pr Nr g) aa :=
    valid_of_forall₂ (hdims _ hli ▸ valid_forall₂ va)
  have hv : Valid E.dim (expandW wl (genOut Nr g ++ bentW (genIn s Pr Nr g)))
      (expandI E.dim wl (genOut Nr g ++ bentW (genIn s Pr Nr g)) (bb ++ aa.reverse)) :=
    valid_expandI (valid_append vb' (valid_bentW va'))
  rw [hgam, hdims _ hlo, hdims _ hli]
  refine (hfv bb aa vb' va').trans ?_
  rw [hexp _ hv]
  exact Finset.sum_congr rfl fun i _ => expTerm_eq (a i) (b i) (J i) (κ i) _

end BlockSys

end SymPlGH.Decision.Even.Exist
