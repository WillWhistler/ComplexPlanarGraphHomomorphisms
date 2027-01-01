module

public import SymPlGH.Decision.Even.Exist.RailNative
public import SymPlGH.Decision.Even.Exist.DecoderNative
public import SymPlGH.Decision.Even.Exist.FieldDecoders

/-!
# The field decoders of the vertex coupons are members of the native class

Section 14 (the field decoder `k_f` is built from actual maps), Lemma 14.20, Section 42 (the field, current and
constant decoders) and Theorem 42.2 (actualness of the pieces).

The field decoder of a vertex coupon of the certificate is the coupon of its decoder label on the type
`[] → Z [A_s]`, read with the input word `Z` bent to the dual whole letter `Z̄` (`VnFill.decCol`). When the field
decoders are actual (`FieldDecodersActual`), the decoders of the replay table are placed on the ranges or vanish
(`replayTable_decoderRange`); placed on the ranges they are actual at their type (`RangeMap.actualAt`), hence native
states of the old word `Z` and the site of the shore (`RailState.railState_mem`). Restricted to the range of the whole
letter of `Z` this is a member of the native class from the empty word to the letter and the kind
(`LetterFamily.mem_nc_state2`), and the letter bent through the coordinate cup gives the decoder
(`RemData.mem_nc_fieldDec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct Matrix
open SymPlGH.NativeOwner SymPlGH.TwoSorted.FieldReaderCycle
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Branch Finset
open scoped Matrix Kronecker BigOperators

namespace LetterFamily

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (F : LetterFamily R) (Mi : MirrorData R)

/-- **A native state of the objects of two letters, read flat, is a member of the native class** from the empty
word to the two-letter word. -/
theorem mem_nc_state2 (ℓ₁ ℓ₂ : ELtr) {χ : Matrix ((F.obj ℓ₁).tensor (F.obj ℓ₂)).X (unitObj R).X ℂ}
    (hχ : χ ∈ (unitObj R).Hom ((F.obj ℓ₁).tensor (F.obj ℓ₂)))
    {M : FM} (hbox : Boxed (F.sz ℓ₁ * F.sz ℓ₂) 1 M)
    (hM : ∀ a b, M ((F.eqv ℓ₁ a : ℕ) * F.sz ℓ₂ + F.eqv ℓ₂ b) 0 = χ (a, b) ()) :
    M ∈ (F.nc Mi).N [] [ℓ₁, ℓ₂] := by
  have hf : ((1 : Matrix (F.obj ℓ₁).X (F.obj ℓ₁).X ℂ) ⊗ₖ runit (F.obj ℓ₂)) * χ ∈
      (wordObj F.obj []).Hom (wordObj F.obj [ℓ₁, ℓ₂]) :=
    comp_mem hχ (tensor_mem (one_mem _) (runit_mem _))
  refine F.mem_nc_of_entries Mi hf ?_ ?_
  · rw [F.eszL_two, eszL_nil]; exact hbox
  · rintro ⟨a, b, ⟨⟩⟩ ⟨⟩
    rw [F.wordEqv_two, LetterFamily.wordEqv_nil, hM]
    simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, runit, Fintype.sum_prod_type]

end LetterFamily

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

/-- **A native state of an object and the site of a shore** is a native state of the object and the kind of the
shore, read at the coordinates of the kind. -/
theorem siteKinds_state (sh : Bool) {Y : NativeObject D.residuePalette}
    {ψ : Matrix (Y.X × Fin q) (unitObj D.residuePalette).X ℂ}
    (hψ : ψ ∈ (unitObj D.residuePalette).Hom (Y.tensor (siteObj (shoreControl DL DR sh)))) :
    ∃ ψ' : Matrix (Y.X × ((siteKinds DL DR).obj (shoreKind sh)).X) (unitObj D.residuePalette).X ℂ,
      ψ' ∈ (unitObj D.residuePalette).Hom (Y.tensor ((siteKinds DL DR).obj (shoreKind sh))) ∧
      ∀ y p, ψ' (y, p) () = ψ (y, Fin.cast (siteSz_shoreKind sh) ((siteKinds DL DR).eqv (shoreKind sh) p)) () := by
  cases sh
  · exact ⟨ψ, hψ, fun _ _ => rfl⟩
  · exact ⟨ψ, hψ, fun _ _ => rfl⟩

variable {E : EvenTableLetters D DL DR C} {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {R : EvenRoles}
  {wl : ℕ → Word} {nN : ℕ} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  {I : EvenTableInputs E St Cat} {FD : I.FieldDecoderSquares} {typing : RouteTyping}
  {block : ℕ → ℕ → D.presentation.field.K} {field : Bool → ℕ → ℕ → D.presentation.field.K}

namespace RemData

variable (Q : RemData E) (Mi : MirrorData D.residuePalette)

/-- **The field decoder of a vertex coupon is a member of the native class** (Section 14,
Lemma 14.20 and Section 42): when
the field decoders are actual, the decoder of the coupon from the dual whole letter of its input word to the kind of
its shore. -/
theorem mem_nc_fieldDec (hQ : Q.Letters wl nN R.letters.length) (W : WholeFill E wl s lay R A)
    (hfield : I.FieldDecodersActual FD typing)
    {ent : EntranceCoupons (I.replayTable FD typing) E.ι block field} {vacOf : ∀ s, TableBank DL DR s → Letter × ℕ}
    {xs : Bool → ℕ → ℕ} {Ent : EntRoles} {d : CycCode} {sh : Bool} {v : VnRole} {nv xz : ℕ} {μ : ℂ}
    (VF : VnFill I FD typing ent vacOf wl xs s lay R Ent A d sh v nv xz μ)
    (hdold : (vnDec R v).2.2.2 < s.mats.length) (hdrows : s.rows (vnDec R v).2.2.2 = q)
    (hdcols : s.cols (vnDec R v).2.2.2 = R.dim xz) :
    s.mat A (vnDec R v).2.2.2 ∈ ((Q.family (siteKinds DL DR)).nc Mi).N
      [.rem (pieceRem nN (xz, true) + 1)] [.kind (shoreKind sh)] := by
  obtain ⟨hxz, hwl⟩ := VF.letter
  have hP : lay.P = q := W.P
  have hhost : Q.host (pieceRem nN (xz, false)) = ent.zword sh nv := by
    rw [hQ.host xz hxz false, ← hwl]; rfl
  have hZ : ∀ a ∈ Q.host (pieceRem nN (xz, false)), a.1 ∈ E.oldLetters := by
    rw [hhost]; exact ent.zOld sh nv
  have hdℓ : (Q.family (siteKinds DL DR)).sz (.rem (pieceRem nN (xz, false) + 1)) = R.dim xz :=
    (hQ.sz xz hxz false).trans (W.dim xz hxz).symm
  have hdℓ' : (Q.family (siteKinds DL DR)).sz (.rem (pieceRem nN (xz, true) + 1)) = R.dim xz :=
    (hQ.sz xz hxz true).trans (W.dim xz hxz).symm
  have hk : (Q.family (siteKinds DL DR)).sz (.kind (shoreKind sh)) = q := siteSz_shoreKind sh
  have hk1 : eszL (Q.family (siteKinds DL DR)).sz [.kind (shoreKind sh)] = q := by
    rw [LetterFamily.eszL_one, hk]
  -- the coupon of the decoder on the input word and the strand
  set χ : List ℕ → ℂ := fun o => E.K.complexEmbedding ((I.replayTable FD typing).alphabet.coupon (ent.dec sh nv) []
    (ent.zword sh nv ++ [((I.replayTable FD typing).L.strand sh, false)]) o []) with hχ_def
  -- the flat state on the whole letter and the kind
  set F2 : FM := fun i j => if i < R.dim xz * q ∧ j = 0 then
    χ (unflat (dimsOf E.dim (ent.zword sh nv)) (i / q) ++ [i % q]) else 0 with hF2
  have hF2box : Boxed (R.dim xz * q) 1 F2 := fun i j h =>
    ite_eq_right fun hc => h ⟨hc.1, by rw [hc.2]; exact Nat.one_pos⟩
  have hF2N : F2 ∈ ((Q.family (siteKinds DL DR)).nc Mi).N []
      [.rem (pieceRem nN (xz, false) + 1), .kind (shoreKind sh)] := by
    rcases SymPlGH.Record.Direct.EvenTableInputs.replayTable_decoderRange I FD typing hfield sh (ent.dec sh nv) (ent.decMem sh nv) (ent.zword sh nv)
      (ent.zOld sh nv) with hrange | hzero
    · -- the decoder is placed on the ranges: an actual state of the word and the strand
      have hc := SymPlGH.Record.Direct.EvenTableInputs.replayTable_railCoords I FD typing
      have hact := RangeMap.actualAt (T := I.replayTable FD typing) hc.iso
        (U := []) (fun a ha => absurd ha List.not_mem_nil)
        (fun a ha => by
          rcases List.mem_append.mp ha with h' | h'
          · exact List.mem_append_left _ (ent.zOld sh nv a h')
          · rw [List.mem_singleton.mp h']; exact hc.strand sh) hrange (fun o i _ _ => rfl)
      rw [← hhost] at hact
      have hψ := RailState.railState_mem I FD typing sh (shoreControl DL DR sh) hZ hact
      obtain ⟨ψ', hψ', hψ'e⟩ : ∃ ψ' : Matrix (WordAssign E.dim (Q.host (pieceRem nN (xz, false))) ×
          ((siteKinds DL DR).obj (shoreKind sh)).X) (unitObj D.residuePalette).X ℂ,
          ψ' ∈ (unitObj D.residuePalette).Hom
            ((OldTable.flatObj E (Q.host (pieceRem nN (xz, false)))).tensor ((siteKinds DL DR).obj (shoreKind sh))) ∧
          ∀ y p, ψ' (y, p) () = (Matrix.of fun (p : WordAssign E.dim (Q.host (pieceRem nN (xz, false))) × Fin q)
            (_ : Unit) => E.K.complexEmbedding ((I.replayTable FD typing).alphabet.coupon (ent.dec sh nv) []
              (Q.host (pieceRem nN (xz, false)) ++ [((I.replayTable FD typing).L.strand sh, false)])
              (WordAssign.toList _ p.1 ++ [p.2.val]) []))
            (y, Fin.cast (siteSz_shoreKind sh) ((siteKinds DL DR).eqv (shoreKind sh) p)) () :=
        siteKinds_state sh hψ
      -- the coordinate columns of the inclusion of the whole letter
      have hsel : ∀ b : Fin (Q.sz (pieceRem nN (xz, false))),
          ∃ tb : WordAssign E.dim (Q.host (pieceRem nN (xz, false))),
            WordAssign.toList _ tb = wholeIdx E.dim wl (xz, false) b ∧
              ∀ t, Q.incl (pieceRem nN (xz, false)) t b = if t = tb then 1 else 0 := by
        intro b
        have hb : b.val < wholeDim E.dim wl xz := lt_of_lt_of_eq b.isLt (hQ.sz xz hxz false)
        have hv : Valid E.dim (Q.host (pieceRem nN (xz, false))) (wholeIdx E.dim wl (xz, false) b) := by
          rw [hQ.host xz hxz false]; exact valid_wholeIdx (xz, false) hb
        obtain ⟨tb, htb⟩ := exists_wordAssign_of_valid hv
        refine ⟨tb, htb, fun t => ?_⟩
        show Q.vec (pieceRem nN (xz, false)) (WordAssign.toList _ t) b.val = _
        rw [hQ.vec xz hxz false]
        by_cases ht : t = tb
        · rw [ite_eq_left (by rw [ht, htb]), ite_eq_left ht]
        · rw [ite_eq_right (fun e => ht (WordAssign.toList_injective _ (e.trans htb.symm))), ite_eq_right ht]
      choose sel hsel₁ hsel₂ using hsel
      have hrem : ((Q.incl (pieceRem nN (xz, false)))ᴴ ⊗ₖ
          (1 : Matrix ((siteKinds DL DR).obj (shoreKind sh)).X ((siteKinds DL DR).obj (shoreKind sh)).X ℂ)) * ψ' ∈
          (unitObj D.residuePalette).Hom ((Q.obj (pieceRem nN (xz, false))).tensor ((siteKinds DL DR).obj (shoreKind sh))) :=
        comp_mem hψ' (tensor_mem (adjoint_mem Mi (Q.incl_mem _)) (NativeObject.one_mem _))
      refine (Q.family (siteKinds DL DR)).mem_nc_state2 Mi (.rem (pieceRem nN (xz, false) + 1)) (.kind (shoreKind sh))
        hrem (by rw [hdℓ, hk]; exact hF2box) fun a p => ?_
      rw [sel_kron_one_mul _ (fun t b => hsel₂ b t), hψ'e]
      have ha : Fin.val (n := Q.sz (pieceRem nN (xz, false))) a < R.dim xz := lt_of_lt_of_eq (Fin.isLt a) hdℓ
      have er : ((Q.family (siteKinds DL DR)).eqv (.rem (pieceRem nN (xz, false) + 1)) a : ℕ) =
          Fin.val (n := Q.sz (pieceRem nN (xz, false))) a := rfl
      have hp := siteKinds_eqv (DL := DL) (DR := DR) sh p
      have ek : ((Q.family (siteKinds DL DR)).eqv (.kind (shoreKind sh)) p : ℕ) =
          ((siteKinds DL DR).eqv (shoreKind sh) p : ℕ) := rfl
      rw [er, ek, hk]
      simp only [hF2, rm_lt ha hp, and_self, ite_true, LetterFamily.rowmajor_div hp, LetterFamily.rowmajor_mod hp,
        Matrix.of_apply]
      rw [hsel₁ a]
      simp only [hχ_def, wholeIdx, Bool.false_eq_true, ↓reduceIte, hwl]
      rw [hhost]
      rfl
    · -- the decoder vanishes on its type
      have hz : F2 = 0 := by
        funext i j
        simp only [hF2, hχ_def, Pi.zero_apply]
        split_ifs
        · rw [replay_decoder_coupon sh (ent.decMem sh nv), hzero, map_zero]
        · rfl
      rw [hz]
      exact zero_mem _
  have hC := Q.mem_nc_cupFM Mi hQ W hxz true (M := cupFM (R.dim xz)) boxed_cupFM
    (fun a ha a' ha' => cupFM_apply ha ha')
  refine ((Q.family (siteKinds DL DR)).nc Mi).mem_bendR (X := []) hF2N hC (hdℓ'.trans hdℓ.symm)
    (fun a ha a' ha' => by rw [hdℓ] at ha ha' ⊢; exact cupFM_apply ha ha') ?_ ?_
  · rw [hk1, eszL_nil, mul_one, hdℓ, ← hdrows, ← hdcols]
    exact boxed_fbox _ _ _
  · intro a ha y hy x' hx'
    rw [eszL_nil] at hx'
    obtain rfl : x' = 0 := Nat.lt_one_iff.1 hx'
    rw [hdℓ] at ha
    rw [hk1] at hy ⊢
    rw [eszL_nil, mul_one, add_zero, ← evenAug_mat_old s lay A hdold, VF.decCol y (by rw [hP]; exact hy) a ha]
    simp only [hF2, rm_lt ha hy, and_self, ite_true, LetterFamily.rowmajor_div hy, LetterFamily.rowmajor_mod hy, hχ_def]

end RemData

end SymPlGH.Decision.Even.Exist
