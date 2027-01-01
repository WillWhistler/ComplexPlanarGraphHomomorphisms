module

public import SymPlGH.Decision.Even.Exist.EntranceOfSeed

/-!
# The entrance from the states of the seed, when the orders divide twice the number of grades

A legal placement at the half-degree `m` asks that the grades of its marks add up to `2m` modulo the residue order of
the shore. When the order divides `2N`, the residue `2m` depends on `m` modulo `N` only, so the normalized vertex states
at `N` grades still realize every legal placement (`exists_normalState_two`, `vertexStates_of_normal_two`). With this,
the inputs of the replay table and its entrance are built from the data of the seed as in `exists_entranceInput`, for
residue orders dividing `2N` (`exists_entranceInput_two`). The strings of the entrance are the strings of the seed, and
the input words of its decoders are the duals of the decoder words of the seed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH.TwoSorted

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀)

/-- Twice the grade of `m` is `2m` modulo every divisor of `2N`. -/
theorem two_mul_gradeOf_modEq (N m d : ℕ) (hm : 1 ≤ m) (hd : d ∣ 2 * N) : 2 * gradeOf N m ≡ 2 * m [MOD d] := by
  have h1 : 2 * gradeOf N m ≡ 2 * m [MOD 2 * N] :=
    Nat.ModEq.mul_left' 2 (gradeOf_modEq N m N hm (dvd_refl N))
  exact h1.of_dvd hd

/-- **Every legal placement is a normalized state, when the order divides `2N`**: the product of the marked fields of a
legal placement at the half-degree `m` is the field of a normalized state at the grade of `m`. -/
theorem exists_normalState_two (N : ℕ) (hN : 0 < N) (s : Bool) (hdvd : framedOrder D s ∣ 2 * N)
    (marks : List ℕ) (m : ℕ) (legal : framedLegal D s marks m) :
    ∃ n, n < normalCount D N s ∧ normalGrade D N s n = gradeOf N m ∧
      ∀ a, a < q → (marks.map fun k => ((framedFieldsOf D s).getD k fun _ => 0) a).prod = normalField D N s n a := by
  obtain ⟨hm, hres, a₀, ha₀, nonzero⟩ := legal
  obtain ⟨label, hgrade, hfield⟩ : ∃ label : Fin (framedFieldsOf D s).length,
      framedGrade D s label.val ≡ 2 * m [MOD framedOrder D s] ∧
      ∀ a (ha : a < q), (marks.map fun k => ((framedFieldsOf D s).getD k fun _ => 0) a).prod =
        ((framedFieldsOf D s).getD label.val fun _ => 0) a := by
    cases s
    · obtain ⟨label, hg, hf⟩ := exists_collapsed_mark D.presentation.leftFields D.residuePalette.left_grade
        D.residuePalette.leftOrder (fun w => D.exists_leftLabel_of_framedWord w) marks a₀ nonzero
      have hlen : D.presentation.leftFields.length = (framedFieldsOf D false).length :=
        (colourFields_length _).symm
      refine ⟨Fin.cast hlen label, ?_, fun a ha => ?_⟩
      · have e : framedGrade D false (Fin.cast hlen label).val = D.residuePalette.left_grade label := by
          simp [framedGrade, label.isLt]
        rw [e, hg]
        exact (Nat.mod_modEq _ _).trans hres
      · exact (hf a ha).trans (colourFields_getD _ label a ha).symm
    · obtain ⟨label, hg, hf⟩ := exists_collapsed_mark D.presentation.rightFields D.residuePalette.right_grade
        D.residuePalette.rightOrder (fun w => D.exists_rightLabel_of_framedWord w) marks a₀ nonzero
      have hlen : D.presentation.rightFields.length = (framedFieldsOf D true).length :=
        (colourFields_length _).symm
      refine ⟨Fin.cast hlen label, ?_, fun a ha => ?_⟩
      · have e : framedGrade D true (Fin.cast hlen label).val = D.residuePalette.right_grade label := by
          simp [framedGrade, label.isLt]
        rw [e, hg]
        exact (Nat.mod_modEq _ _).trans hres
      · exact (hf a ha).trans (colourFields_getD _ label a ha).symm
  have hpos := gradeOf_pos N m
  have hle := gradeOf_le N m hN
  let state : NormalState D N s := ⟨(label, ⟨gradeOf N m - 1, by omega⟩), by
    rw [show gradeOf N m - 1 + 1 = gradeOf N m by omega]
    exact hgrade.trans (two_mul_gradeOf_modEq N m _ hm hdvd).symm,
    a₀, ha₀, by rw [← hfield a₀ ha₀]; exact nonzero⟩
  let n := Fintype.equivFin (NormalState D N s) state
  have hn : n.val < normalCount D N s := n.isLt
  have hat : normalAt D N s n.val hn = state := by
    simp only [normalAt, Fin.eta, Equiv.symm_apply_apply, n]
  refine ⟨n.val, hn, ?_, fun a ha => ?_⟩
  · simp only [normalGrade, hn, dite_true, hat, state]
    omega
  · simp only [normalField, hn, dite_true, hat, state]
    exact hfield a ha

/-- **The vertex states of entrance coupons with the normalized states, when the orders divide `2N`**: coupons whose
vertex states are the normalized states of the framed datum realize every legal placement with the scalar one. -/
theorem vertexStates_of_normal_two (N : ℕ) {K' : Type} [Field K'] [StarRing K'] {T : ReplayTable K'}
    {ι : D.presentation.field.K →+* K'} {block : ℕ → ℕ → D.presentation.field.K}
    (ent : EntranceCoupons T ι block (fun s => normalField D N s)) (hq : T.q = q) (hN : ent.N = N)
    (hdvd : ∀ s, framedOrder D s ∣ 2 * N) (hcount : ∀ s, ent.fieldCount s = normalCount D N s)
    (hgrade : ∀ s n, n < normalCount D N s → ent.grade s n = normalGrade D N s n) :
    ent.VertexStates (framedFieldsOf D) (framedLegal D) := by
  intro s marks m legal
  have hNpos : 0 < N := hN ▸ ent.N_pos
  obtain ⟨n, hn, hg, hf⟩ := exists_normalState_two D N hNpos s (hdvd s) marks m legal
  refine ⟨n, (hcount s).symm ▸ hn, ?_, 1, one_ne_zero, fun a ha => ?_⟩
  · rw [hgrade s n hn, hg, hN]
  · rw [one_mul]
    exact hf a (hq ▸ ha)

end SymPlGH.Record.Direct

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.NativeOwner
open scoped BigOperators Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {E : EvenTableLetters D DL DR C} {N : ℕ}

/-- **The inputs of the replay table and its entrance from the data of the seed, when the orders divide `2N`**: as
`exists_entranceInput`, for residue orders dividing twice the number of grades. The strings of the entrance are those
of the seed, and every input word of a decoder has at most `Lz` letters when every decoder word of the seed has. -/
theorem exists_entranceInput_two (data : EntranceSeedData E N) (typing : RouteTyping)
    (hdvd : ∀ s, framedOrder D s ∣ 2 * N) {Lz : ℕ} (hdd : ∀ s m, (data.dd s m).word.length ≤ Lz) :
    ∃ (Cpl : E.CompletedCoupons (SeedCat D N))
      (FD : (EvenTableInputs.ofData E Cpl data.dd E.tableTransport).FieldDecoderSquares),
      (EvenTableInputs.ofData E Cpl data.dd E.tableTransport).FieldDecodersActual FD typing ∧
      ∃ (block : ℕ → ℕ → D.presentation.field.K) (field : Bool → ℕ → ℕ → D.presentation.field.K)
        (ent : EntranceCoupons ((EvenTableInputs.ofData E Cpl data.dd E.tableTransport).replayTable FD typing)
          E.ι block field),
        ent.N = N ∧ (∀ s j, ent.str s j = data.str s j) ∧ (∀ s n, (ent.zword s n).length ≤ Lz) ∧
          EntranceTyped ((EvenTableInputs.ofData E Cpl data.dd E.tableTransport).replayTable FD typing) ent ∧
          ent.VertexStates (framedFieldsOf D) (framedLegal D) := by
  obtain ⟨Cpl₀, a, b, σ, hword, hσ, law⟩ := E.exists_completedCoupons data.word data.old data.packet data.vector
    data.state
  choose κj hκj jnLaw using data.jnValue
  choose κv hκv vxLaw using data.vxValue
  obtain ⟨κe, hκe, edgeLaw⟩ := data.edgeValue
  let κ : SeedCat D N → E.K.K := fun c => match c with
    | .inl (s, j) => κj s j
    | .inr (.inl ⟨s, m⟩) => κv s m
    | .inr (.inr _) => κe
  have hκ : ∀ c, κ c ≠ 0 := by
    rintro (⟨s, j⟩ | ⟨s, m⟩ | ⟨⟩)
    · exact hκj s j
    · exact hκv s m
    · exact hκe
  let τ : SeedCat D N → E.K.K := fun c => (σ c * κ c)⁻¹
  have hτ : ∀ c, τ c ≠ 0 := fun c => inv_ne_zero (mul_ne_zero (hσ c) (hκ c))
  have hscale : ∀ c, τ c * σ c * κ c = 1 := fun c => by
    simp only [τ]
    rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero (hσ c) (hκ c))]
  obtain ⟨FD, actual⟩ := EvenTableInputs.ofData_decoders (rescaleCoupons Cpl₀ τ hτ) data.dd E.tableTransport typing
    data.own data.oppR data.oppL (fun FD => data.placed _ FD typing)
  refine ⟨rescaleCoupons Cpl₀ τ hτ, FD, actual, framedBlock D, fun s => normalField D N s,
    seedEntrance data Cpl₀ a b σ τ κ hτ FD typing hword law hscale jnLaw vxLaw edgeLaw, rfl, fun _ _ => rfl,
    fun s n => ?_, seedEntrance_typed data Cpl₀ a b σ τ κ hτ FD typing hword law hscale jnLaw vxLaw edgeLaw,
    vertexStates_of_normal_two D N _ rfl rfl hdvd (fun _ => rfl) (fun _ _ _ => rfl)⟩
  change (if h : n < normalCount D N s then WordNode.dualWord (data.dd s (normalAt D N s n h)).word else []).length ≤
    Lz
  split_ifs with h
  · rw [length_dualWord]
    exact hdd s _
  · simp

end SymPlGH.Decision.Even.Exist
