module

public import SymPlGH.Decision.Even.Exist.CouponLaws
public import SymPlGH.Decision.Even.Exist.Table

@[expose] public section

attribute [local simp] Function.swap

/-!
# The squares of the field decoders of the vertex coupons

Theorem 42.1, test 3 (for each basic decoder `k : Z → A_s` check the own equation `k_j h^Z_{ji} = [j = i]
k_i` in coordinate rows. For a decoder `l : W → A_R` the opposite equation `s_1^*(1 ⊗ l) = (l ⊗ 1)
p_L^W` is checked, and the
exchanged equation is used for `A_L`), with Lemmas 14.9 and 14.20. The decoder
of a vertex coupon of the certificate is the field decoder of its normalized vertex state, a map from the dual whole letter
`Z̄` of the input word `Z` of the decoder to the strand; the replay table states its squares in the state form on `Z`
(`ReplayTable.ownSquare`, `oppositeSquareR`, `oppositeSquareL`). On the dual letter the passage blocks are the transposed
blocks of the word, so the map form of the certificate on `Z̄` is the state form on `Z` (`decoderSquares_vn`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Branch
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
  {block : ℕ → ℕ → D.presentation.field.K} {field : Bool → ℕ → ℕ → D.presentation.field.K}

/-- The decoders of the replay table read the old coupon table. -/
theorem replay_decoder_coupon (s : Bool) {l : ℕ} (hl : l ∈ (I.replayTable FD typing).decoders s) :
    (I.replayTable FD typing).alphabet.coupon l = (I.replayTable FD typing).old.coupon l := by
  obtain ⟨-, hcopy, hP, hQ, hS, hS'⟩ := (I.replayTable FD typing).decodersApart s l hl
  rw [ReplayTable.alphabet_coupon_physical _ hS hS']
  funext U V o i
  simp only [physicalAlphabet, hcopy, hP, hQ, ↓reduceIte]

/-- The column of the field decoder of the vertex state `nv` of shore `sh`: the coupon of its decoder label on the
input word `Z` followed by the strand of the shore. -/
def fieldDecCol (ent : EntranceCoupons (I.replayTable FD typing) E.ι block field) (sh : Bool) (nv : ℕ)
    (y : List ℕ) : E.K.K :=
  (I.replayTable FD typing).old.coupon (ent.dec sh nv) []
    (ent.zword sh nv ++ [((I.replayTable FD typing).L.strand sh, false)]) y []

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {R : EvenRoles} {wl : ℕ → Word}
  {vacOf : ∀ s, TableBank DL DR s → Letter × ℕ} {Ent : EntRoles} {Cp : CpnRoles} {d : CycCode}
  {ent : EntranceCoupons (I.replayTable FD typing) E.ι block field} {xs : Bool → ℕ → ℕ}

/-- The crossing coefficients of the Hadamard slot are those of the block of the replay table. -/
theorem cross_hslot (W : WholeFill E wl s lay R A) (EF : EntFill I FD typing ent wl xs s lay R Ent A) (f c y x : ℕ) :
    crossingEntry (hadOf lay.P ((evenAug s lay).mat A R.hslot)) f c y x =
      E.K.complexEmbedding (crossingEntry E.H f c y x) := by
  have hP := W.P
  have hn : ∀ a b, natEntry (hadOf lay.P ((evenAug s lay).mat A R.hslot)) a b =
      E.K.complexEmbedding (natEntry E.H a b) := by
    intro a b
    by_cases h : a < lay.P ∧ b < lay.P
    · have h' : a < q ∧ b < q := by rw [← hP]; exact h
      have e1 : natEntry (hadOf lay.P ((evenAug s lay).mat A R.hslot)) a b =
          (evenAug s lay).mat A R.hslot a b := by
        simp [natEntry, h, hadOf]
      rw [e1, EF.hslot a h.1 b h.2]
    · have h' : ¬ (a < q ∧ b < q) := by rw [← hP]; exact h
      simp [natEntry, h, h']
  simp only [crossingEntry, hn, map_mul, map_inv₀, map_natCast, E.star_emb, hP]

/-- **The squares of the decoder of a vertex coupon** (Theorem 42.1, test 3; Lemmas 14.9 and 14.20). -/
theorem decoderSquares_vn (W : WholeFill E wl s lay R A) (EF : EntFill I FD typing ent wl xs s lay R Ent A)
    (F : CpnFill I FD typing ent vacOf wl xs s lay R Ent Cp A d) (sh : Bool) (n : ℕ)
    (hn : n < (Cp.vns sh).length) : DecoderSquares s lay A R (vnDec R ((Cp.vns sh).getD n default)) := by
  obtain ⟨nv, xz, μ, VF⟩ := F.vn sh n hn
  have hP := W.P
  obtain ⟨xz1, wlz⟩ := VF.letter
  obtain ⟨hw, hsh⟩ := VF.dec
  have hdec := ent.decMem sh nv
  have hold : ∀ a ∈ ent.zword sh nv, a.1 ∈ E.oldLetters := ent.zOld sh nv
  have hcoup := replay_decoder_coupon sh hdec
  obtain ⟨uz, huz⟩ : ∃ uz, uz = unflat (dimsOf E.dim (ent.zword sh nv)) := ⟨_, rfl⟩
  have hcol : ∀ x < lay.P, ∀ e < R.dim xz,
      (evenAug s lay).mat A (vnDec R ((Cp.vns sh).getD n default)).2.2.2 x e =
        E.K.complexEmbedding (fieldDecCol ent sh nv (uz e ++ [x])) := by
    intro x hx e he
    rw [VF.decCol x hx e he, hcoup, huz]
    rfl
  have hval : ∀ e < R.dim xz, Valid E.dim (ent.zword sh nv) (uz e) := by
    intro e he
    rw [huz, ← wlz]
    exact valid_unflat (lt_of_lt_of_eq he (W.dim _ xz1))
  -- the passage of the dual whole letter is the transposed passage of the word
  have hblock : ∀ sh' j i (e' e : ℕ), j < lay.P → i < lay.P → e' < R.dim xz → e < R.dim xz →
      wordBlock lay.P (passR s lay A R sh') [(xz, true)] j i [e'] [e] =
        E.K.complexEmbedding (wordBlock q (E.pass sh') (ent.zword sh nv) i j (uz e) (uz e')) := by
    intro sh' j i e' e hj hi he' he
    rw [wordBlock_single, ite_eq_left hj, passR_whole E wl W sh' (xz, true) xz1 j i e' e hj hi he' he, map_wordBlock]
    simp only [wholeBlocks, ite_true, wlz, huz]
    rfl
  have hsum : ∀ (f : List ℕ → ℂ), ∑ e : Fin (R.dim xz), f (uz e.val) = sumOver E.dim (ent.zword sh nv) f := by
    intro f
    have := sum_whole_cert W xz1 f
    rwa [wlz, ← huz] at this
  refine ⟨fun i j hi hj z vz => ?_, fun hs x f c hx hf hc w vw => ?_, fun hs y f c hy hf hc z vz => ?_⟩
  · -- the own square
    rw [hw] at vz ⊢
    obtain ⟨e, rfl, he⟩ := valid_one_letter (M := (xz, true)) vz
    have sq : sumOver E.dim (ent.zword sh nv) (fun z' => wordBlock q (E.pass sh) (ent.zword sh nv) i j (uz e) z' *
        fieldDecCol ent sh nv (z' ++ [j])) = if i = j then fieldDecCol ent sh nv (uz e ++ [j]) else 0 :=
      (I.replayTable FD typing).ownSquare sh _ hdec (ent.zword sh nv) hold i j (lt_of_lt_of_eq hi hP)
        (lt_of_lt_of_eq hj hP) (uz e) (hval e he)
    simp only [sumOver, flatOf_dims_single]
    rw [hsh]
    calc _ = ∑ e' : Fin (R.dim xz), E.K.complexEmbedding (wordBlock q (E.pass sh) (ent.zword sh nv) i j (uz e)
          (uz e'.val) * fieldDecCol ent sh nv (uz e'.val ++ [j])) :=
          Finset.sum_congr rfl fun e' _ => by
            rw [hcol j hj e'.val e'.isLt, hblock sh j i e'.val e hj hi e'.isLt he, map_mul]
            exact mul_comm _ _
      _ = E.K.complexEmbedding (sumOver E.dim (ent.zword sh nv) (fun z' =>
          wordBlock q (E.pass sh) (ent.zword sh nv) i j (uz e) z' * fieldDecCol ent sh nv (z' ++ [j]))) := by
          rw [map_sumOver, ← hsum]
      _ = _ := by
          rw [sq]
          by_cases h : i = j
          · subst h
            rw [ite_eq_left rfl, ite_eq_left rfl, hcol i hi e he]
          · rw [ite_eq_right h, ite_eq_right h, map_zero]
  · -- the opposite square of a decoder of `A_R`
    rw [hw] at vw ⊢
    obtain ⟨e, rfl, he⟩ := valid_one_letter (M := (xz, true)) vw
    rw [hsh] at hs
    subst hs
    have sq : ∑ y : Fin q, star (crossingEntry E.H x y.val c f) * fieldDecCol ent true nv (uz e ++ [y.val]) =
        sumOver E.dim (ent.zword true nv) (fun w' => wordBlock q (E.pass false) (ent.zword true nv) x f (uz e) w' *
          fieldDecCol ent true nv (w' ++ [c])) :=
      (I.replayTable FD typing).oppositeSquareR _ hdec (ent.zword true nv) hold x c f (lt_of_lt_of_eq hx hP)
        (lt_of_lt_of_eq hc hP) (lt_of_lt_of_eq hf hP) (uz e) (hval e he)
    simp only [sumOver, flatOf_dims_single]
    calc _ = ∑ y : Fin lay.P, E.K.complexEmbedding (star (crossingEntry E.H x y.val c f) *
          fieldDecCol ent true nv (uz e ++ [y.val])) :=
          Finset.sum_congr rfl fun y _ => by
            rw [cross_hslot W EF, hcol y.val y.isLt e he, map_mul, E.star_emb]
      _ = E.K.complexEmbedding (∑ y : Fin q, star (crossingEntry E.H x y.val c f) *
          fieldDecCol ent true nv (uz e ++ [y.val])) := by
          rw [map_sum]
          exact sum_fin_congr_dim hP (fun y => E.K.complexEmbedding (star (crossingEntry E.H x y c f) *
            fieldDecCol ent true nv (uz e ++ [y])))
      _ = ∑ e' : Fin (R.dim xz), E.K.complexEmbedding (wordBlock q (E.pass false) (ent.zword true nv) x f (uz e)
          (uz e'.val) * fieldDecCol ent true nv (uz e'.val ++ [c])) := by
          rw [sq, map_sumOver, ← hsum]
      _ = _ := Finset.sum_congr rfl fun e' _ => by
          rw [hcol c hc e'.val e'.isLt, hblock false f x e'.val e hf hx e'.isLt he, map_mul]
          exact mul_comm _ _
  · -- the opposite square of a decoder of `A_L`
    rw [hw] at vz ⊢
    obtain ⟨e, rfl, he⟩ := valid_one_letter (M := (xz, true)) vz
    rw [hsh] at hs
    subst hs
    have sq : ∑ x : Fin q, crossingEntry E.H f c y x.val * fieldDecCol ent false nv (uz e ++ [x.val]) =
        sumOver E.dim (ent.zword false nv) (fun z' => wordBlock q (E.pass true) (ent.zword false nv) y c (uz e) z' *
          fieldDecCol ent false nv (z' ++ [f])) :=
      (I.replayTable FD typing).oppositeSquareL _ hdec (ent.zword false nv) hold y f c (lt_of_lt_of_eq hy hP)
        (lt_of_lt_of_eq hf hP) (lt_of_lt_of_eq hc hP) (uz e) (hval e he)
    simp only [sumOver, flatOf_dims_single]
    calc _ = ∑ x : Fin lay.P, E.K.complexEmbedding (crossingEntry E.H f c y x.val *
          fieldDecCol ent false nv (uz e ++ [x.val])) :=
          Finset.sum_congr rfl fun x _ => by
            rw [cross_hslot W EF, hcol x.val x.isLt e he, map_mul]
      _ = E.K.complexEmbedding (∑ x : Fin q, crossingEntry E.H f c y x.val *
          fieldDecCol ent false nv (uz e ++ [x.val])) := by
          rw [map_sum]
          exact sum_fin_congr_dim hP (fun x => E.K.complexEmbedding (crossingEntry E.H f c y x *
            fieldDecCol ent false nv (uz e ++ [x])))
      _ = ∑ e' : Fin (R.dim xz), E.K.complexEmbedding (wordBlock q (E.pass true) (ent.zword false nv) y c (uz e)
          (uz e'.val) * fieldDecCol ent false nv (uz e'.val ++ [f])) := by
          rw [sq, map_sumOver, ← hsum]
      _ = _ := Finset.sum_congr rfl fun e' _ => by
          rw [hcol f hf e'.val e'.isLt, hblock true c y e'.val e hc hy e'.isLt he, map_mul]
          exact mul_comm _ _

end SymPlGH.Decision.Even.Exist
