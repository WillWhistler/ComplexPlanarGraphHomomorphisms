module

public import SymPlGH.Decision.Even.Bound.FrameSize
public import SymPlGH.Decision.Even.Bound.InputBound
public import SymPlGH.Decision.Even.Exist.EvenCovered

/-!
# The code of the parts of an even certificate

Theorem 42.2 (every search over shapes is bounded) and Theorem 45.2 (for a bound on the
remaining shape, natural entries are enumerated up to the bound, with products for tuples, disjoint unions for
alternatives, and lists up to the bound of the preceding finite lists).

At a well-formed frame whose numbers are at most `M` every natural number and every length in the parts of the
certificate (`CertFrame.parts`), apart from the eight headers, is at most `U = slotBound M`: the slot indices by
`FrameSize.pos_le`, the sizes of the slots by `FrameSize.szOf_le`, the letters, codes, counts and word lengths by the
frame numbers. So the eight roles have size at most `U` (`size_roles`, …, `size_nRoles`) and their codes, the
headers, are at most `hdrBound U`; the parts have size at most `U + hdrBound U` and code at most `partsBound M`
(`encode_parts_le`), a primitive recursive function of `M` (`partsBound_primrec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Bound

open SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Cert SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Record.Direct SymPlGH.Decision.Branch SymPlGH.Decision.Run SymPlGH.Decision.RealTest
open RawSize

set_option synthInstance.maxSize 1024 in
/-- The coupon roles are a code type with sizes. -/
instance rawSizeCpnRoles : RawSize CpnRoles := inferInstance

/-! ### Sizes of lists and words -/

/-- A mapped list of at most `m` entries of size at most `m` has size at most `m`. -/
theorem size_map_le {α β : Type} [Encodable β] [RawSize β] {l : List α} {f : α → β} {m : ℕ}
    (hlen : l.length ≤ m) (h : ∀ a ∈ l, size (f a) ≤ m) : size (l.map f) ≤ m :=
  size_list_le (by rwa [List.length_map]) fun b hb => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact h a ha

/-- A mapped range of at most `m` entries of size at most `m` has size at most `m`. -/
theorem size_range_map_le {β : Type} [Encodable β] [RawSize β] {n : ℕ} {f : ℕ → β} {m : ℕ}
    (hlen : n ≤ m) (h : ∀ a < n, size (f a) ≤ m) : size ((List.range n).map f) ≤ m :=
  size_map_le (by rwa [List.length_range]) fun a ha => h a (List.mem_range.1 ha)

/-- A boolean has size at most every bound. -/
theorem size_bool_le (b : Bool) (m : ℕ) : size b ≤ m := Nat.zero_le m

/-- A letter with index at most `m` has size at most `m`. -/
theorem size_letter_le {a : Letter} {m : ℕ} (h : a.1 ≤ m) : size a ≤ m :=
  size_prod_le (α := ℕ) (β := Bool) h (size_bool_le _ _)

/-- A word of at most `m` letters with indices at most `m` has size at most `m`. -/
theorem size_word_le {W : Word} {m : ℕ} (hlen : W.length ≤ m) (h : ∀ a ∈ W, a.1 ≤ m) : size W ≤ m :=
  size_list_le hlen fun a ha => size_letter_le (h a ha)

/-- A natural number at most `m` has size at most `m`. -/
theorem size_nat_le {n m : ℕ} (h : n ≤ m) : size n ≤ m := h

/-- The empty list has size at most every bound. -/
theorem size_nil_le {α : Type} [Encodable α] [RawSize α] (m : ℕ) : size ([] : List α) ≤ m :=
  size_list_le (Nat.zero_le _) fun _ ha => absurd ha List.not_mem_nil

/-! ### The literal entries -/

/-- The literal one has size one. -/
theorem size_one_lit : size ((CP.int 1, CP.int 1) : NumC) = 1 := rfl

/-- The literal zero has size one. -/
theorem size_zero_lit : size ((CP.int 0, CP.int 1) : NumC) = 1 := rfl

/-- A zero or one literal has size at most one. -/
theorem size_lit_le (b : Prop) [Decidable b] :
    size (if b then ((CP.int 1, CP.int 1) : NumC) else (CP.int 0, CP.int 1)) ≤ 1 := by
  split_ifs
  · exact size_one_lit.le
  · exact size_zero_lit.le

/-- The unit column literal of length `n` has size at most `max n 1`. -/
theorem size_unitLit (n a : ℕ) : size (unitLit n a) ≤ max n 1 := by
  unfold unitLit
  refine size_range_map_le (le_max_left _ _) fun i _ => ?_
  refine size_list_le (by rw [List.length_singleton]; exact le_max_right _ _) fun x hx => ?_
  rw [List.mem_singleton.1 hx]
  exact (size_lit_le _).trans (le_max_right _ _)

/-- The identity literal of size `n` has size at most `max n 1`. -/
theorem size_idLit (n : ℕ) : size (idLit n) ≤ max n 1 := by
  unfold idLit
  refine size_range_map_le (le_max_left _ _) fun i _ => ?_
  refine size_range_map_le (le_max_left _ _) fun j _ => ?_
  exact (size_lit_le _).trans (le_max_right _ _)

/-! ### The bound of the slots -/

/-- The word bound is at most the slot bound. -/
theorem wordBound_le_slotBound (M : ℕ) : wordBound M ≤ slotBound M := by
  unfold slotBound
  nlinarith [Nat.zero_le (wordBound M), Nat.zero_le (M ^ 3), Nat.zero_le (M ^ 2), Nat.zero_le (M * wordBound M)]

/-- The polynomial `9 M³ + 4 M² + 40 M + 20` is at most the slot bound. -/
theorem poly_le_slotBound (M : ℕ) : 9 * M ^ 3 + 4 * M ^ 2 + 40 * M + 20 ≤ slotBound M := by
  unfold slotBound
  nlinarith [Nat.zero_le ((12 * M + 2) * wordBound M)]

/-- `40 M + 20` is at most the slot bound. -/
theorem lin_le_slotBound (M : ℕ) : 40 * M + 20 ≤ slotBound M := by
  have := poly_le_slotBound M
  omega

/-- Every number at most twenty is at most the slot bound. -/
theorem small_le_slotBound {k : ℕ} (M : ℕ) (hk : k ≤ 20) : k ≤ slotBound M := by
  have := lin_le_slotBound M
  omega

/-- Every size `k ≤ 20` is at most `slotBound M`. -/
theorem size_small {k : ℕ} (M : ℕ) (hk : k ≤ 20) : size k ≤ slotBound M := small_le_slotBound M hk

/-! ### Frame facts without bounds -/

section Frame

variable (F : CertFrame)

/-- Every piece tag has kind at most four and index at most the number of letters and
    decompositions. -/
theorem pieceTags_le {t : PTag} (ht : t ∈ pieceTags F.nL F.decs) : t.1 ≤ 4 ∧ t.2.2.1 ≤ F.nL + F.decs.length := by
  simp only [pieceTags, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at ht
  rcases ht with (⟨sh, -, ht⟩ | ⟨sh, -, x, hx, b, -, rfl⟩) | ⟨j, hj, rfl⟩
  · rcases ht with rfl | rfl | rfl <;> simp
  · simp only; omega
  · simp only; omega

/-- Every piece shape has kind at most two and at most three codes, each at most `2 nrem + 2`. -/
theorem pieceShape_le (t : PTag) : (pieceShape F.lay₀ F.roles F.pRoles t).1 ≤ 2 ∧
    (pieceShape F.lay₀ F.roles F.pRoles t).2.length ≤ 3 ∧
    ∀ c ∈ (pieceShape F.lay₀ F.roles F.pRoles t).2, c ≤ 2 * F.nrem + 2 := by
  obtain ⟨f, sh, x, b⟩ := t
  have hk := pRoles_kind F sh
  have hr := pRoles_rem_le F
  have hdec : ((F.roles.decoders.getD x default).2.2.1).length ≤ 1 := by
    rw [CertFrame.roles_decoders]; exact decWord_length F x
  rcases f with _ | _ | _ | _ | f
  · simp only [pieceShape]
    refine ⟨by omega, by simp, fun c hc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> omega
  · simp only [pieceShape]
    exact ⟨by omega, by simp, fun c hc => absurd hc List.not_mem_nil⟩
  · simp only [pieceShape]
    refine ⟨by omega, by simp, fun c hc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    have h1 := hr (x, !b)
    have h2 := hr (x, b)
    rcases hc with rfl | rfl | rfl <;> omega
  · simp only [pieceShape]
    refine ⟨by omega, by rw [List.length_map]; omega, fun c hc => ?_⟩
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
    have := hr a
    omega
  · simp only [pieceShape]
    refine ⟨by omega, by simp, fun c hc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rw [hc]; omega

/-- Every coupon role has at most three letters and a single term. -/
theorem cpn_all {cp : NFCoupon} (hcp : cp ∈ F.cpnRoles.all) :
    cp.1.length ≤ 3 ∧ ∃ J v, cp.2.2 = [F.term J v] := by
  simp only [CpnRoles.all, CertFrame.cpn_jns, CertFrame.cpn_vns, CertFrame.cpn_edgeNF, List.mem_append,
    List.mem_map, List.mem_range, List.mem_singleton] at hcp
  rcases hcp with (((⟨j, -, rfl⟩ | ⟨j, -, rfl⟩) | ⟨v, ⟨n, -, rfl⟩, rfl⟩) | ⟨v, ⟨n, -, rfl⟩, rfl⟩) | rfl
  · exact ⟨by simp [CertFrame.jnCp, CertFrame.jnW], _, _, rfl⟩
  · exact ⟨by simp [CertFrame.jnCp, CertFrame.jnW], _, _, rfl⟩
  · exact ⟨by simp [CertFrame.vnCp, CertFrame.vnW], _, _, rfl⟩
  · exact ⟨by simp [CertFrame.vnCp, CertFrame.vnW], _, _, rfl⟩
  · exact ⟨by simp [CertFrame.edgeCp, CertFrame.edgeW], _, _, rfl⟩

end Frame

namespace FrameSize

section Counts

variable {F : CertFrame} {M : ℕ} (h : FrameSize F M)
include h

/-- `M` is at most the slot bound. -/
theorem le_slotBound : M ≤ slotBound M := h.le_wordBound.trans (wordBound_le_slotBound M)

/-- The remainder codes of a word within the slot bound have size within the slot bound. -/
theorem size_remCodes {W : Word} (hW : W.length ≤ slotBound M) : size (remCodes F.pRoles W) ≤ slotBound M := by
  unfold remCodes
  refine size_map_le hW fun a _ => ?_
  have := pRoles_rem_le F a
  have := h.nrem_le
  have := lin_le_slotBound M
  show F.pRoles.rem a + 1 ≤ slotBound M
  omega

/-- The dimension list of the frame is within the slot bound. -/
theorem size_dims : size F.dims ≤ slotBound M := by
  have := h.nrem_le
  have := lin_le_slotBound M
  exact size_list_le (by rw [CertFrame.length_dims]; omega) fun e he => (h.dims_le e he).trans h.le_slotBound

end Counts

section Frame

variable {F : CertFrame} {M : ℕ} {d : CycCode} (FO : F.FrameOK d) (h : FrameSize F M)
include FO h

/-! ### Words and terms -/

/-- Every vacuum reference is within the slot bound. -/
theorem size_vref (o : Option ℕ) : size (F.vref o) ≤ slotBound M := by
  unfold CertFrame.vref
  refine size_option_le fun a ha => ?_
  obtain ⟨i, -, rfl⟩ := Option.mem_map.1 ha
  exact size_prod_le (size_letter_le ((h.cur_le FO i).1.trans h.le_slotBound)) (h.pos_le FO _)

/-- Every term is within the slot bound. -/
theorem size_term (J : SlotName) (v : FTerm) : size (F.term J v) ≤ slotBound M :=
  size_prod_le (h.pos_le FO _) (size_prod_le (h.size_vref FO _) (h.size_vref FO _))

/-- Every join word is within the slot bound. -/
theorem size_jnW (sh : Bool) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ F.N) : size (F.jnW sh j) ≤ slotBound M := by
  refine size_word_le (by rw [length_jnW]; exact small_le_slotBound M (by norm_num)) fun a ha => ?_
  simp only [CertFrame.jnW, List.mem_cons, List.not_mem_nil, or_false] at ha
  have hN := FO.N_pos
  rcases ha with rfl | rfl | rfl
  · exact (h.xs_le FO h1 hj).trans h.le_slotBound
  · exact (h.xs_le FO le_rfl hN).trans h.le_slotBound
  · exact (h.xs_pred_le FO h1 hj).trans h.le_slotBound

/-- Every vertex word is within the slot bound. -/
theorem size_vnW (sh : Bool) {n : ℕ} (hn : n < F.nV sh) : size (F.vnW sh n) ≤ slotBound M := by
  refine size_word_le (by rw [length_vnW]; exact small_le_slotBound M (by norm_num)) fun a ha => ?_
  simp only [CertFrame.vnW, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact (h.xs_le FO (vn_grade FO hn).1 (vn_grade FO hn).2).trans h.le_slotBound
  · exact (h.vn_le FO sh n).2.2.trans h.le_slotBound

/-- The edge word is within the slot bound. -/
theorem size_edgeW : size F.edgeW ≤ slotBound M := by
  refine size_word_le (by rw [length_edgeW]; exact small_le_slotBound M (by norm_num)) fun a ha => ?_
  simp only [CertFrame.edgeW, List.mem_cons, List.not_mem_nil, or_false] at ha
  have hN := FO.N_pos
  rcases ha with rfl | rfl
  · exact (h.xs_le FO le_rfl hN).trans h.le_slotBound
  · exact (h.xs_le FO le_rfl hN).trans h.le_slotBound

/-- Every generator word is within the slot bound. -/
theorem size_genW {g : ℕ} (hg : g < F.nG) : size (F.genW g) ≤ slotBound M := by
  have := h.length_genW FO hg
  have := lin_le_slotBound M
  exact size_word_le (by omega) fun a ha => (h.genW_letter FO hg a ha).trans h.le_slotBound

/-- Every single term list is within the slot bound. -/
theorem size_single_term (J : SlotName) (v : FTerm) : size [F.term J v] ≤ slotBound M :=
  size_list_le (by rw [List.length_singleton]; exact small_le_slotBound M (by norm_num)) fun t ht => by
    rw [List.mem_singleton.1 ht]; exact h.size_term FO _ _

/-! ### The coupons -/

/-- Every join coupon is within the slot bound. -/
theorem size_jnCp (sh : Bool) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ F.N) : size (F.jnCp sh j) ≤ slotBound M :=
  size_prod_le (h.size_jnW FO sh h1 hj) (size_prod_le (h.pos_le FO _) (h.size_single_term FO _ _))

/-- Every vertex coupon is within the slot bound. -/
theorem size_vnCp (sh : Bool) {n : ℕ} (hn : n < F.nV sh) : size (F.vnCp sh n) ≤ slotBound M := by
  have hv := h.vn_le FO sh n
  have hidx : F.vdecIdx sh n ≤ slotBound M := by
    unfold CertFrame.vdecIdx
    have := h.nC; have := h.nV false; have := h.nV sh; have := lin_le_slotBound M
    split_ifs <;> omega
  exact size_prod_le (size_prod_le (h.size_vnW FO sh hn) (size_prod_le (h.pos_le FO _)
    (h.size_single_term FO _ _))) (size_prod_le hidx (size_prod_le (hv.1.trans h.le_slotBound)
      (size_prod_le (h.pos_le FO _) (size_prod_le (h.pos_le FO _) (hv.2.1.trans h.le_slotBound)))))

/-- The edge coupon is within the slot bound. -/
theorem size_edgeCp : size F.edgeCp ≤ slotBound M :=
  size_prod_le (h.size_edgeW FO) (size_prod_le (h.pos_le FO _) (h.size_single_term FO _ _))

/-! ### The roles -/

/-- The roles are within the slot bound. -/
theorem size_roles : size F.roles ≤ slotBound M := by
  have hU := h.le_slotBound
  have hp := h.pos_le FO
  have h20 : ∀ {k : ℕ}, k ≤ 20 → k ≤ slotBound M := fun hk => small_le_slotBound M hk
  refine size_prod_le ?_ (size_prod_le ?_ (size_prod_le (hp _) (size_prod_le ?_ (size_prod_le
    (size_nil_le _) ?_))))
  · refine size_range_map_le (h.nL.trans hU) fun x hx => ?_
    exact size_prod_le ((h.ldim x hx).trans hU) (size_prod_le (hp _) (size_prod_le (hp _) (size_prod_le (hp _)
      (size_prod_le (hp _) (size_prod_le (size_small M (by norm_num)) (size_small M (by norm_num)))))))
  · have hl := h.unitDims_length
    have := lin_le_slotBound M
    refine size_map_le (by omega) fun e he => ?_
    have hd := (h.unitDims_le FO e he).trans (wordBound_le_slotBound M)
    exact size_prod_le hd (size_range_map_le hd fun a _ => hp _)
  · refine size_list_le (by simp only [List.length_cons, List.length_nil]; exact h20 (by norm_num))
      fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact hp _
  · have hD := h.nDec_le
    have := lin_le_slotBound M
    refine size_list_le (by rw [CertFrame.length_decs]; omega) fun D hD => ?_
    rcases F.mem_decs hD with rfl | rfl | ⟨i, -, rfl⟩ | ⟨sh, n, -, rfl⟩
    · exact size_prod_le (Nat.zero_le _) (size_prod_le (size_bool_le _ _) (size_prod_le (size_nil_le _) (hp _)))
    · exact size_prod_le (Nat.zero_le _) (size_prod_le (size_bool_le _ _) (size_prod_le (size_nil_le _) (hp _)))
    · refine size_prod_le (Nat.zero_le _) (size_prod_le (size_bool_le _ _) (size_prod_le ?_ (hp _)))
      refine size_word_le (by rw [List.length_singleton]; exact h20 (by norm_num)) fun a ha => ?_
      rw [List.mem_singleton.1 ha]
      exact (h.cur_le FO i).1.trans hU
    · refine size_prod_le (Nat.zero_le _) (size_prod_le (size_bool_le _ _) (size_prod_le ?_ (hp _)))
      refine size_word_le (by rw [List.length_singleton]; exact h20 (by norm_num)) fun a ha => ?_
      rw [List.mem_singleton.1 ha]
      exact (h.vn_le FO sh n).2.2.trans hU

/-- The strings of each shore are within the slot bound. -/
theorem size_strings (sh : Bool) : size (F.strings sh) ≤ slotBound M :=
  size_range_map_le (h.N.trans h.le_slotBound) fun j hj =>
    size_prod_le (size_word_le (by rw [List.length_singleton]; exact small_le_slotBound M (by norm_num))
      fun a ha => by
        rw [List.mem_singleton.1 ha]; exact (h.xs_le FO (by omega) (by omega)).trans h.le_slotBound)
      (size_prod_le (h.pos_le FO _) (h.pos_le FO _))

/-- The entrance roles are within the slot bound. -/
theorem size_entRoles : size F.entRoles ≤ slotBound M := by
  have hp := h.pos_le FO
  exact size_prod_le (hp _) (size_prod_le (size_prod_le (hp _) (hp _)) (size_prod_le
    (size_prod_le (h.size_strings FO false) (h.size_strings FO true))
    (size_prod_le (hp _) (size_prod_le (hp _) (hp _)))))

/-- The coupon roles are within the slot bound. -/
theorem size_cpnRoles : size F.cpnRoles ≤ slotBound M := by
  have hU := h.le_slotBound
  exact size_prod_le (size_prod_le
      (size_range_map_le (h.N.trans hU) fun j hj => h.size_jnCp FO false (by omega) (by omega))
      (size_range_map_le (h.N.trans hU) fun j hj => h.size_jnCp FO true (by omega) (by omega)))
    (size_prod_le (size_prod_le
      (size_range_map_le ((h.nV false).trans hU) fun n hn => h.size_vnCp FO false hn)
      (size_range_map_le ((h.nV true).trans hU) fun n hn => h.size_vnCp FO true hn))
      (h.size_edgeCp FO))

/-- The bank roles are within the slot bound. -/
theorem size_bankRoles : size F.bankRoles ≤ slotBound M := by
  have hU := h.le_slotBound
  have hp := h.pos_le FO
  refine size_prod_le ?_ (size_prod_le ?_ (size_prod_le ?_ (size_prod_le ?_
    (size_prod_le (size_prod_le (hp _) (hp _)) (size_prod_le (hp _) (hp _))))))
  · refine size_range_map_le (h.nC.trans hU) fun i _ => ?_
    have hc := h.cur_le FO i
    exact size_prod_le (size_bool_le _ _) (size_prod_le (size_letter_le (hc.1.trans hU))
      (size_prod_le (hp _) (hc.2.trans hU)))
  · refine size_range_map_le (h.nP.trans hU) fun p _ => ?_
    have hc := h.prod_le FO p
    exact size_prod_le (hc.1.trans hU) (size_prod_le (hc.2.1.trans hU) (size_prod_le (hc.2.2.trans hU)
      (size_prod_le (hp _) (hp _))))
  · refine size_range_map_le (h.nT.trans hU) fun t _ => ?_
    have hc := h.tr_le FO t
    exact size_prod_le (size_letter_le (hc.1.trans hU)) (size_prod_le (hc.2.1.trans hU)
      (size_prod_le (hc.2.2.trans hU) (size_prod_le (hp _) (hp _))))
  · refine size_range_map_le (h.nC.trans hU) fun i hi => ?_
    have := h.nC
    have := lin_le_slotBound M
    exact size_prod_le (show i ≤ slotBound M by omega) (show 2 + i ≤ slotBound M by omega)

omit FO h in
/-- The unit decoder roles are within the slot bound. -/
theorem size_udecRoles : size CertFrame.udecRoles ≤ slotBound M :=
  size_prod_le (Nat.zero_le _) (size_small M (by norm_num))

omit FO in
/-- The piece roles are within the slot bound. -/
theorem size_pRoles : size F.pRoles ≤ slotBound M := by
  have hU := h.le_slotBound
  have hr := h.nrem_le
  have hT := h.nTag_le
  have hD := h.nDec_le
  have := h.nL
  have hl := lin_le_slotBound M
  refine size_prod_le (size_small M (by norm_num)) (size_prod_le ?_ ?_)
  · refine size_range_map_le (h.nL.trans hU) fun x hx => ?_
    have h1 := pieceRem_lt_nrem F (a := (x, false)) hx
    have h2 := pieceRem_lt_nrem F (a := (x, true)) hx
    exact size_prod_le (show pieceRem F.nN (x, false) ≤ slotBound M by omega)
      (show pieceRem F.nN (x, true) ≤ slotBound M by omega)
  · have e := length_pieceTags F.nL F.decs
    rw [CertFrame.length_decs] at e
    refine size_list_le (by rw [e]; omega) fun t ht => ?_
    have ht' := pieceTags_le F ht
    rw [CertFrame.length_decs] at ht'
    exact size_prod_le (show t.1 ≤ slotBound M by omega) (size_prod_le (size_bool_le _ _)
      (size_prod_le (show t.2.2.1 ≤ slotBound M by omega) (size_bool_le _ _)))

/-- The generator roles are within the slot bound. -/
theorem size_gRoles : size F.gRoles ≤ slotBound M :=
  size_range_map_le (h.nL.trans h.le_slotBound) fun _ _ => size_prod_le (h.pos_le FO _) (h.pos_le FO _)

/-- Every path is within the slot bound. -/
theorem size_path {k : ℕ} (hk : k ≤ F.nN) : size (F.path k) ≤ slotBound M := by
  have hU := h.le_slotBound
  refine size_list_le ((h.pathLen k hk).trans hU) fun a ha => ?_
  have hx : a.1.1 < F.nL := FO.path_lt k hk a.1 (List.mem_map_of_mem ha)
  exact size_prod_le (size_letter_le (hx.le.trans (h.nL.trans hU))) ((h.pathIdx k hk a ha).trans hU)

/-- Every generator role is within the slot bound. -/
theorem size_genRole {g : ℕ} (hg : g < F.nG) : size (F.genRole g) ≤ slotBound M := by
  have hU := h.le_slotBound
  have hc := h.gen_le FO g
  refine size_prod_le (size_prod_le (hc.1.trans hU) (size_prod_le (size_letter_le (hc.2.1.trans hU))
    (hc.2.2.1.trans hU))) (size_prod_le (h.size_genW FO hg) (size_prod_le (h.pos_le FO _)
      (size_range_map_le (hc.2.2.2.trans hU) fun t _ => h.size_term FO _ _)))

/-- The node roles are within the slot bound. -/
theorem size_nRoles : size F.nRoles ≤ slotBound M := by
  have hU := h.le_slotBound
  have := h.nN
  have := lin_le_slotBound M
  exact size_prod_le (size_range_map_le (by omega) fun k hk => h.size_path FO (by omega))
    (size_range_map_le (h.nG.trans hU) fun g hg => h.size_genRole FO hg)

/-! ### The parts -/

/-- The layout is within the slot bound. -/
theorem size_lay : size F.lay ≤ slotBound M := by
  have hU := h.le_slotBound
  have hr := h.nrem_le
  have hT := h.nTag_le
  have hl := lin_le_slotBound M
  refine size_prod_le (h.nN.trans hU) (size_prod_le ?_ (size_prod_le (Nat.zero_le _) (size_prod_le ?_
    (size_prod_le (h.q₀.trans hU) (h.N.trans hU)))))
  · refine size_list_le (by simp only [List.length_cons, List.length_nil]; omega) fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact h.q.trans hU
  · refine size_range_map_le (by omega) fun i _ => ?_
    obtain ⟨h1, h2, h3⟩ := pieceShape_le F (F.pRoles.tag i)
    exact size_prod_le (size_nat_le (by omega)) (size_prod_le
      (size_list_le (by omega) fun c hc => show c ≤ slotBound M by have := h3 c hc; omega) (h.pos_le FO _))

/-- Every named literal is within the word bound. -/
theorem size_litN {n : SlotName} (hn : n ∈ F.slotNames) : size (F.litN n) ≤ wordBound M := by
  cases n with
  | unit e a =>
    exact (size_unitLit e a).trans (max_le (h.unitDims_le FO e (slotFacts_of_mem F hn)) h.one_le_wordBound)
  | act c => exact (size_idLit _).trans (max_le ((h.cdimF_le c).trans h.le_wordBound) h.one_le_wordBound)
  | _ => exact Nat.zero_le _

/-- The codes are within the slot bound. -/
theorem size_codes : size F.codes ≤ slotBound M := by
  refine size_map_le (h.length_slotNames FO) fun n hn => ?_
  obtain ⟨h1, h2⟩ := h.szOf_le FO hn
  have hW := wordBound_le_slotBound M
  exact size_prod_le (h1.trans hW) (size_prod_le (h2.trans hW) ((h.size_litN FO hn).trans hW))

/-- The encoding blocks are within the slot bound. -/
theorem size_eblocks : size F.eblocks ≤ slotBound M := by
  have hU := h.le_slotBound
  have hr := h.nrem_le
  have hl := lin_le_slotBound M
  refine size_range_map_le (by omega) fun c hc => size_range_map_le (by omega) fun l hl' =>
    size_range_map_le ((h.bm c (by omega) l hl').trans hU) fun k hk => ?_
  have hb := FO.bcode_le c (by omega) l hl' k hk
  exact size_prod_le (show F.bcode c l k ≤ slotBound M by have := h.nN; omega)
    (size_prod_le (size_list_le (by simp only [List.length_singleton]; omega)
      fun a ha => by rw [List.mem_singleton.1 ha]; exact Nat.zero_le _) (h.pos_le FO _))

/-- Every cup slot index is within the slot bound. -/
theorem cupSlot_le (a : Letter) : cupSlot F.gRoles a ≤ slotBound M := by
  unfold cupSlot
  by_cases ha : a.1 < F.nL
  · have e : F.gRoles.getD a.1 (0, 0) = (F.pos (.cup a.1 false), F.pos (.cup a.1 true)) := by
      rw [CertFrame.gRoles, List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map, List.getElem_range]
    rw [e]
    split_ifs <;> exact h.pos_le FO _
  · rw [List.getD_eq_default _ _ (by simpa [CertFrame.gRoles] using ha)]
    split_ifs <;> exact Nat.zero_le _

omit FO in
/-- The frame has at most `9M³ + 4M² + 40M + 20` category generators. -/
theorem length_catGens : F.catGens.length ≤ 9 * M ^ 3 + 4 * M ^ 2 + 40 * M + 20 := by
  have hr := h.nrem_le
  have := h.nC; have := h.nP; have := h.nT; have := h.nL; have := h.nG; have := h.N
  have hV0 := h.nV false; have hV1 := h.nV true
  have e1 : F.cpnGens.length ≤ F.cpnRoles.all.length * 1 := by
    unfold CertFrame.cpnGens
    refine flatMap_length_le fun cp hcp => ?_
    obtain ⟨-, J, v, e⟩ := cpn_all F hcp
    rw [List.length_map, e, List.length_singleton]
  have e1' : F.cpnRoles.all.length = F.N + F.N + F.nV false + F.nV true + 1 := by
    simp [CpnRoles.all, CertFrame.cpn_jns, CertFrame.cpn_vns, CertFrame.cpn_edgeNF, CertFrame.nV]
    omega
  have e2 : F.vacGens.length = F.nC := by
    simp [CertFrame.vacGens, CertFrame.bank_curs]
  have e3 : F.prodGens.length = F.nP := by
    simp [CertFrame.prodGens, CertFrame.bank_prods]
  have e4 : F.transGens.length = F.nT := by
    simp [CertFrame.transGens, CertFrame.bank_trans]
  have e5 : F.cupGens.length = F.nL * 2 := by
    simp [CertFrame.cupGens, List.length_flatMap]
  have e6 : F.blkGens.length ≤ (F.nrem + 1) * (F.nrem * M) := by
    have := flatMap_length_le (l := List.range (F.nrem + 1)) (m := F.nrem * M)
      (f := fun c => (List.range F.nrem).flatMap fun l => (List.range (F.bm c l)).map fun k =>
        (([c, l + 1], [F.bcode c l k, 0], F.pos (.blk c l k)) : List ℕ × List ℕ × ℕ))
      (fun c hc => by
        have := flatMap_length_le (l := List.range F.nrem) (m := M)
          (f := fun l => (List.range (F.bm c l)).map fun k =>
            (([c, l + 1], [F.bcode c l k, 0], F.pos (.blk c l k)) : List ℕ × List ℕ × ℕ)) (fun l hl => by
            simpa using h.bm c (by have := List.mem_range.1 hc; omega) l (List.mem_range.1 hl))
        simpa using this)
    simpa [CertFrame.blkGens] using this
  have e7 : F.complGens.length ≤ F.nG * M := by
    have := flatMap_length_le (l := F.nRoles.2) (m := M)
      (f := fun g => g.2.2.2.map fun t => (remCodes F.pRoles (termWord t), remCodes F.pRoles g.2.1, t.1))
      (fun g hg => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
        simpa [CertFrame.genRole] using h.terms i (List.mem_range.1 hi))
    have hn : F.nRoles.2.length = F.nG := by simp [CertFrame.nRoles]
    rw [hn] at this
    simpa [CertFrame.complGens] using this
  have e6' : (F.nrem + 1) * (F.nrem * M) ≤ 9 * M ^ 3 + 3 * M ^ 2 :=
    calc (F.nrem + 1) * (F.nrem * M) ≤ (3 * M + 1) * (3 * M * M) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hr)
      _ = 9 * M ^ 3 + 3 * M ^ 2 := by ring
  have e7' : F.nG * M ≤ M ^ 2 := by
    calc F.nG * M ≤ M * M := Nat.mul_le_mul_right _ h.nG
      _ = M ^ 2 := by ring
  unfold CertFrame.catGens
  simp only [List.length_append]
  omega

/-- The category generators are within the slot bound. -/
theorem size_catGens : size F.catGens ≤ slotBound M := by
  have hU := h.le_slotBound
  have hr := h.nrem_le
  have hl := lin_le_slotBound M
  have hp := h.pos_le FO
  have hrc := fun {W : Word} (hW : W.length ≤ slotBound M) => h.size_remCodes hW
  have h20 : ∀ {k : ℕ}, k ≤ 20 → k ≤ slotBound M := fun hk => small_le_slotBound M hk
  have hterm : ∀ t : NFTerm, (termWord t).length ≤ slotBound M := fun t =>
    (length_termWord t).trans (h20 (by norm_num))
  refine size_list_le (h.length_catGens.trans (poly_le_slotBound M)) fun e he => ?_
  unfold CertFrame.catGens at he
  simp only [List.mem_append] at he
  rcases he with (((((he | he) | he) | he) | he) | he) | he
  · obtain ⟨cp, hcp, he⟩ := List.mem_flatMap.1 he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    obtain ⟨hlen, J, v, ev⟩ := cpn_all F hcp
    rw [ev, List.mem_singleton] at ht
    subst ht
    exact size_prod_le (hrc (hterm _)) (size_prod_le (hrc (by omega)) (hp _))
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 he
    rw [CertFrame.bank_curs] at hm
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hm
    exact size_prod_le (size_nil_le _) (size_prod_le (hrc (by simp [curWord]; omega)) (hp _))
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 he
    rw [CertFrame.bank_prods] at hp'
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp'
    exact size_prod_le (hrc (by simp [curWord]; omega)) (size_prod_le (hrc (by simp [curWord]; omega)) (hp _))
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    rw [CertFrame.bank_trans] at ht
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ht
    exact size_prod_le (hrc (by simp [curWord]; omega)) (size_prod_le (hrc (by simp [curWord]; omega)) (hp _))
  · obtain ⟨x, -, he⟩ := List.mem_flatMap.1 he
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 he
    exact size_prod_le (size_nil_le _) (size_prod_le (hrc (by simp; omega)) (h.cupSlot_le FO _))
  · obtain ⟨c, hc, he⟩ := List.mem_flatMap.1 he
    obtain ⟨l, hl', he⟩ := List.mem_flatMap.1 he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
    have hc := List.mem_range.1 hc
    have hl' := List.mem_range.1 hl'
    have hb := FO.bcode_le c (by omega) l hl' k (List.mem_range.1 hk)
    have := h.nN
    refine size_prod_le (size_list_le (by simp; omega) fun a ha => ?_) (size_prod_le
      (size_list_le (by simp; omega) fun a ha => ?_) (hp _))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      show a ≤ slotBound M
      rcases ha with rfl | rfl <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      show a ≤ slotBound M
      rcases ha with rfl | rfl <;> omega
  · obtain ⟨g, hg, he⟩ := List.mem_flatMap.1 he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
    have hi := List.mem_range.1 hi
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht
    have := h.length_genW FO hi
    exact size_prod_le (hrc (hterm _)) (size_prod_le (hrc (by simp only [CertFrame.genRole]; omega)) (hp _))

/-- The left action table is within the slot bound. -/
theorem size_actL : size F.actL ≤ slotBound M := by
  have hr := h.nrem_le
  have hl := lin_le_slotBound M
  refine size_range_map_le (by rw [CertFrame.length_dims]; omega) fun c _ => ?_
  exact size_list_le (by simp only [List.length_singleton]; omega) fun a ha => by
    rw [List.mem_singleton.1 ha]; exact h.pos_le FO _

end Frame

end FrameSize

/-! ### The headers and the parts -/

/-- The bound of the eight headers: the code bounds of the eight roles at `U`. -/
def hdrBound (U : ℕ) : ℕ :=
  RawSize.bound EvenRoles U + RawSize.bound EntRoles U + RawSize.bound CpnRoles U + RawSize.bound BankRoles U +
    RawSize.bound UDecRoles U + RawSize.bound PRoles U + RawSize.bound GRoles U + RawSize.bound NRoles U + 8

/-- **The bound of the code of the parts** at frame numbers at most `M`. -/
def partsBound (M : ℕ) : ℕ := RawSize.bound PartsTuple (slotBound M + hdrBound (slotBound M))

namespace FrameSize

variable {F : CertFrame} {M : ℕ} {d : CycCode} (FO : F.FrameOK d) (h : FrameSize F M)
include FO h

/-- The header is within the header bound. -/
theorem size_hdr : size F.hdr ≤ hdrBound (slotBound M) := by
  have e1 := le_of_size (α := EvenRoles) (h.size_roles FO)
  have e2 := le_of_size (α := EntRoles) (h.size_entRoles FO)
  have e3 := le_of_size (α := CpnRoles) (h.size_cpnRoles FO)
  have e4 := le_of_size (α := BankRoles) (h.size_bankRoles FO)
  have e5 := le_of_size (α := UDecRoles) (size_udecRoles (M := M))
  have e6 := le_of_size (α := PRoles) h.size_pRoles
  have e7 := le_of_size (α := GRoles) (h.size_gRoles FO)
  have e8 := le_of_size (α := NRoles) (h.size_nRoles FO)
  have hl : F.hdr.length = 8 := rfl
  refine size_list_le (by rw [hl]; unfold hdrBound; omega) fun a ha => ?_
  simp only [CertFrame.hdr, List.mem_cons, List.not_mem_nil, or_false] at ha
  show a ≤ hdrBound (slotBound M)
  unfold hdrBound
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The parts of the certificate are within the slot bound plus the header bound. -/
theorem size_parts : size (partsEquiv F.parts) ≤ slotBound M + hdrBound (slotBound M) := by
  have k : ∀ {m : ℕ}, m ≤ slotBound M → m ≤ slotBound M + hdrBound (slotBound M) := fun hm =>
    hm.trans (Nat.le_add_right _ _)
  show size (F.lay, F.hdr, F.dims, F.codes, F.eblocks, F.catGens, F.actL, F.actL) ≤ _
  exact size_prod_le (k (h.size_lay FO)) (size_prod_le ((h.size_hdr FO).trans (Nat.le_add_left _ _))
    (size_prod_le (k h.size_dims) (size_prod_le (k (h.size_codes FO)) (size_prod_le (k (h.size_eblocks FO))
      (size_prod_le (k (h.size_catGens FO)) (size_prod_le (k (h.size_actL FO)) (k (h.size_actL FO))))))))

/-- **The code of the parts of an even certificate at a well-formed frame with numbers at most `M` is at most
`partsBound M`** (Section 42). -/
theorem encode_parts_le : Encodable.encode F.parts ≤ partsBound M :=
  le_of_size (h.size_parts FO)

end FrameSize

/-! ### Primitive recursion -/

/-- The function `wordBound` is primitive recursive. -/
theorem wordBound_primrec : Primrec wordBound :=
  (pow_primrec.comp Primrec.id (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
    (Primrec.const 3))).of_eq fun _ => rfl

/-- The function `slotBound` is primitive recursive. -/
theorem slotBound_primrec : Primrec slotBound := by
  have h12 : Primrec fun M : ℕ => 12 * M + 2 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 12) Primrec.id) (Primrec.const 2)
  have hcube : Primrec fun M : ℕ => 9 * M ^ 3 :=
    Primrec.nat_mul.comp (Primrec.const 9) (pow_primrec.comp Primrec.id (Primrec.const 3))
  have hsq : Primrec fun M : ℕ => 4 * M ^ 2 :=
    Primrec.nat_mul.comp (Primrec.const 4) (pow_primrec.comp Primrec.id (Primrec.const 2))
  have hlin : Primrec fun M : ℕ => 40 * M := Primrec.nat_mul.comp (Primrec.const 40) Primrec.id
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp h12 wordBound_primrec) hcube) hsq) hlin) (Primrec.const 20)).of_eq fun _ => rfl

/-- The function `hdrBound` is primitive recursive. -/
theorem hdrBound_primrec : Primrec hdrBound := by
  have s := fun (α : Type) [Encodable α] [RawSize α] => (RawSize.primrec (α := α))
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (s EvenRoles)
    (s EntRoles)) (s CpnRoles)) (s BankRoles)) (s UDecRoles)) (s PRoles)) (s GRoles)) (s NRoles))
    (Primrec.const 8)).of_eq fun _ => rfl

/-- **The bound of the code of the parts is primitive recursive.** -/
theorem partsBound_primrec : Primrec partsBound :=
  ((RawSize.primrec (α := PartsTuple)).comp (Primrec.nat_add.comp slotBound_primrec
    (hdrBound_primrec.comp slotBound_primrec))).of_eq fun _ => rfl

end SymPlGH.Decision.Even.Bound
