module

public import SymPlGH.Even.Direct.EnclosedRot
public import SymPlGH.Even.Direct.CircleCutsNF

/-!
# The enclosed strands of the pieces of a fusion

Lemma 14.23 (the transports, the splittings and the normalization of the
factors bend one-letter currents) and Lemma 14.23 (the strands are paths and circles).

A middle word whose first letters reach the source of the first arm through an identity, closed by a cap of as many
letters, and whose other letters reach the target through an identity-like arm, has no closed class
(`Expr.closedMiddle_capOpen_eq_zero`). So bending a current into a map by a cup adds no enclosed strand
(`Expr.enclosedCount_bendInE_le`, from the first middle word of a rotation), and bending one out of it by a cap adds
none when the current is one letter (`Expr.enclosedCount_bendOutE_le`, `Expr.enclosedCount_bendE_le`). The pieces the
fusion writes beside the maps of its nodes therefore enclose few strands: the transport of a factor and of the two
factors across a word none (`enclosedCount_tauOpt`, `enclosedCount_pairTransE`), the splitting of a joined factor none
(`enclosedCount_vjoinE`), prepending a factor at most three and the normalization of a list of factors at most six per
factor (`enclosedCount_vprependE_le`, `enclosedCount_vnormE_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A cap of the first letters of a middle word whose first half reaches the source closes no class**: the other
half is joined to it by the cap, and the rest of the middle word reaches the target through an identity-like arm. -/
theorem closedMiddle_capOpen_eq_zero {n c : ℕ} {L f R : SymPlGH.Record.Direct.Expr}
    (hL : ∀ k < n, Conn ws listOne tsrc L (true, k) (false, k)) (htL : tgtLen ws L = n)
    (hc : (ws.word c).length = n) (hR : ∀ i < srcLen ws R, Conn ws listOne tsrc R (false, i) (true, i))
    (hlen : n + tgtLen ws f = 2 * n + srcLen ws R) :
    closedMiddle ws listOne tsrc (.tensor L f) (.tensor (.cap c) R) = 0 := by
  have htot : tgtLen ws (.tensor L f) = n + tgtLen ws f := by simp only [tgtLen, htL]
  have hopen₁ : ∀ j < n, MidOpen ws listOne tsrc (.tensor L f) (.tensor (.cap c) R) j :=
    fun j hj => Or.inl ⟨j, Or.inl (hL j hj)⟩
  refine Nat.eq_zero_of_le_zero (closedMiddle_le ws listOne tsrc [] fun k hk _ => ?_)
  rw [htot] at hk
  by_cases h₁ : k < n
  · exact ⟨k, Relation.EqvGen.refl _, hopen₁ k h₁⟩
  by_cases h₂ : k < 2 * n
  · have hcap := conn_cap ws listOne tsrc (w := c) (i := k) (by rw [hc]; omega)
    rw [hc] at hcap
    exact ⟨2 * n - 1 - k, Relation.EqvGen.rel _ _ ⟨by rw [htot]; omega, by rw [htot]; omega, Or.inr (Or.inl hcap)⟩,
      hopen₁ _ (by omega)⟩
  · refine ⟨k, Relation.EqvGen.refl _, Or.inr ⟨k - 2 * n, Or.inr ⟨(false, k - 2 * n), (true, k - 2 * n),
      hR _ (by omega), ?_, ?_⟩⟩⟩
    · simp only [shiftPlace_false, srcLen, hc]
      congr 1
      omega
    · simp only [shiftPlace_true, tgtLen, Nat.add_zero]

/-- An identity connects its target and source ends at the same index. -/
theorem conn_identity_symm {w k : ℕ} (hk : k < (ws.word w).length) :
    Conn ws listOne tsrc (.identity w) (true, k) (false, k) :=
  ⟨rfl, hk⟩

variable {ws listOne tsrc}

/-- **Bending a current into a map by a cup adds no enclosed strand** (Section 14): the first middle word of a rotation
has no closed class. -/
theorem enclosedCount_bendInE_le {e₀ c m n : ℕ} {us : List ℕ} {g : SymPlGH.Record.Direct.Expr}
    (empty : ws.word e₀ = []) (hm : (ws.word m).length = n) (hc : (ws.word c).length = n)
    (hg : srcLen ws g = (us.flatMap ws.word).length + n) (hw : (bendInE e₀ c m us g).Within ws.length)
    (hT : (bendInE e₀ c m us g).Typed ws) :
    enclosedCount ws listOne tsrc (bendInE e₀ c m us g) ≤ enclosedCount ws listOne tsrc g := by
  unfold bendInE at hw hT ⊢
  have h := enclosedCount_comp_le ws listOne tsrc hw hT
  rw [enclosedCount_eq_zero_of_flat ws listOne tsrc (r := .tensor (idsE e₀ us) (.cup c)) ⟨flat_idsE e₀ us, trivial⟩,
    closedMiddle_rotFirst (listOne := listOne) (tsrc := tsrc) (T := g) empty hm hc hg] at h
  have h₂ := enclosedCount_tensor_le ws listOne tsrc hw.2
  rw [enclosedCount_identity] at h₂
  omega

/-- **Bending a one-letter current out of a map by a cap adds no enclosed strand** (Section 14): the cap joins the
letter of the current to the letter of its identity, which reaches the source. -/
theorem enclosedCount_bendOutE_le {e₀ c d n : ℕ} {vs : List ℕ} {f : SymPlGH.Record.Direct.Expr}
    (empty : ws.word e₀ = []) (hd : (ws.word d).length = n) (hc : (ws.word c).length = n)
    (hw : (bendOutE e₀ c d vs f).Within ws.length) (hT : (bendOutE e₀ c d vs f).Typed ws) :
    enclosedCount ws listOne tsrc (bendOutE e₀ c d vs f) ≤ enclosedCount ws listOne tsrc f := by
  unfold bendOutE at hw hT ⊢
  have h := enclosedCount_comp_le ws listOne tsrc hw hT
  have h₁ := enclosedCount_tensor_le ws listOne tsrc hw.1
  rw [enclosedCount_identity] at h₁
  rw [enclosedCount_eq_zero_of_flat ws listOne tsrc (r := .tensor (.cap c) (idsE e₀ vs)) ⟨trivial, flat_idsE e₀ vs⟩]
    at h
  have hlen := congrArg List.length hT.2.2
  simp only [tgt, src, List.length_append, ← tgtLen_eq_length, ← srcLen_eq_length] at hlen
  have hm := closedMiddle_capOpen_eq_zero ws listOne tsrc (n := n) (c := c) (L := .identity d) (f := f)
    (R := idsE e₀ vs) (fun k hk => conn_identity_symm ws listOne tsrc (by omega)) (by simp only [tgtLen, hd]) hc
    (fun i hi => by
      rw [srcLen_idsE ws e₀ empty] at hi
      exact conn_idsE ws listOne tsrc e₀ empty vs hi)
    (by
      have hdual : (WordNode.dualWord (ws.word c)).length = n := by simp [WordNode.dualWord, hc]
      omega)
  rw [hm] at h
  omega

/-- **Bending a one-letter current out of a coupon by a cap adds no enclosed strand** (Section 14): the splitting of a
current. -/
theorem enclosedCount_bendE_le {e₀ s₁ n : ℕ} {is os : List ℕ} {β : SymPlGH.Record.Direct.Expr}
    (empty : ws.word e₀ = []) (his : (is.flatMap ws.word).length = n) (hs : (ws.word s₁).length = n)
    (hw : (bendE e₀ s₁ is os β).Within ws.length) (hT : (bendE e₀ s₁ is os β).Typed ws) :
    enclosedCount ws listOne tsrc (bendE e₀ s₁ is os β) ≤ enclosedCount ws listOne tsrc β := by
  unfold bendE at hw hT ⊢
  have h := enclosedCount_comp_le ws listOne tsrc hw hT
  have h₁ := enclosedCount_tensor_le ws listOne tsrc hw.1
  rw [enclosedCount_eq_zero_of_flat ws listOne tsrc (r := idsE e₀ is) (flat_idsE e₀ is)] at h₁
  rw [enclosedCount_eq_zero_of_flat ws listOne tsrc (r := .tensor (.cap s₁) (idsE e₀ os)) ⟨trivial, flat_idsE e₀ os⟩]
    at h
  have hlen := congrArg List.length hT.2.2
  simp only [tgt, src, List.length_append, ← tgtLen_eq_length, ← srcLen_eq_length] at hlen
  have hm := closedMiddle_capOpen_eq_zero ws listOne tsrc (n := n) (c := s₁) (L := idsE e₀ is) (f := β)
    (R := idsE e₀ os)
    (fun k hk => conn_symm ws listOne tsrc _ (conn_idsE ws listOne tsrc e₀ empty is (by omega)))
    (by rw [tgtLen_idsE ws e₀ empty, his]) hs
    (fun i hi => by
      rw [srcLen_idsE ws e₀ empty] at hi
      exact conn_idsE ws listOne tsrc e₀ empty os hi)
    (by
      have e₁ : tgtLen ws (idsE e₀ is) = n := by rw [tgtLen_idsE ws e₀ empty, his]
      have hdual : (WordNode.dualWord (ws.word s₁)).length = n := by simp [WordNode.dualWord, hs]
      omega)
  rw [hm] at h
  omega

end Expr

/-! ## The pieces of the normal form -/

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {F : FuseAddrs}
  {ws : WordProgram} (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) {cross : List ℕ}

/-- The optional identity encloses no strands. -/
theorem enclosedCount_idOpt (o : Option ℕ) : Expr.enclosedCount ws listOne tsrc (X.idOpt F o) = 0 := by
  cases o <;> exact Expr.enclosedCount_identity ws listOne tsrc _

/-- The optional vacuum expression encloses no strands. -/
theorem enclosedCount_vexprE (o : Option ℕ) : Expr.enclosedCount ws listOne tsrc (X.vexprE F o) = 0 := by
  cases o
  · exact Expr.enclosedCount_identity ws listOne tsrc _
  · exact Expr.enclosedCount_coupon ws listOne tsrc _ _ _

/-- The identity of the word of a factor joins each place of one side to the same place of the other. -/
theorem conn_idOpt (o : Option ℕ) {k : ℕ} (hk : k < Expr.tgtLen ws (X.idOpt F o)) (b : Bool) :
    Expr.Conn ws listOne tsrc (X.idOpt F o) (b, k) (!b, k) := by
  cases o <;> exact ⟨rfl, hk⟩

/-- **The transport of a factor across a word encloses no strand** (Section 14): it bends a one-letter current into
the transport by a cup and the other out of it by a cap. -/
theorem enclosedCount_tauOpt (fits : T.FuseFits X F ws cross) {x : ℕ} (hx : x ∈ cross) {s : Bool} {o : Option ℕ}
    (h : T.FactorOK s o) (hw : (X.tauOpt F ws x o).Within ws.length) :
    Expr.enclosedCount ws listOne tsrc (X.tauOpt F ws x o) = 0 := by
  have hT := (X.ndn_tauOpt fits hx h).1.2.2.2
  cases o with
  | none => exact Expr.enclosedCount_identity ws listOne tsrc x
  | some ω =>
    by_cases hE : ws.word x = []
    · rw [X.tauOpt_nil hE]
      exact Expr.enclosedCount_identity ws listOne tsrc _
    rw [X.tauOpt_of_ne hE] at hw hT ⊢
    have hω := h ω rfl
    obtain ⟨oldX, basedX⟩ := fits.crossOld x hx
    obtain ⟨hω', lω'⟩ := X.transportMem s ω hω (ws.word x) oldX basedX
    have hm'' : ∀ b, ws.word (F.letter (X.transported (ws.word x) (X.vacLetter ω)) b) =
        [(X.transported (ws.word x) (X.vacLetter ω), b)] := by
      intro b
      have := fits.letter s _ hω' b
      rwa [lω'] at this
    unfold ReplayTable.tauE at hw hT ⊢
    refine Nat.eq_zero_of_le_zero ((Expr.enclosedCount_bendOutE_le fits.empty (n := 1)
      (by rw [hm'' true]; rfl) (by rw [hm'' false]; rfl) hw hT).trans ?_)
    refine (Expr.enclosedCount_bendInE_le fits.empty (n := 1) (by rw [fits.letter s ω hω true]; rfl)
      (by rw [fits.letter s ω hω false]; rfl) ?_ hw.1.2 hT.1.2).trans ?_
    · simp only [Expr.srcLen, fits.transCut x hx s ω hω, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_append, List.length_singleton]
    · exact (Expr.enclosedCount_coupon ws listOne tsrc _ _ _).le

/-- The transport of a factor joins each letter of the word at its source to the same letter at its target, by one
strand. -/
theorem conn_tauOpt (fits : T.FuseFits X F ws cross) (htr : T.TransportContinues listOne tsrc) {x : ℕ}
    (hx : x ∈ cross) {s : Bool} {o : Option ℕ} (h : T.FactorOK s o) {k : ℕ} (hk : k < (ws.word x).length) :
    Expr.Conn ws listOne tsrc (X.tauOpt F ws x o) (false, (X.vacW (X.crossF (ws.word x) o)).length + k) (true, k) := by
  have e := X.eqvGen_conn_tauOpt listOne tsrc fits htr hx h hk
  cases o with
  | none =>
    have h₀ : (X.vacW (X.crossF (ws.word x) none)).length = 0 := by simp [crossF, vacW]
    rw [h₀, Nat.zero_add]
    exact ⟨rfl, hk⟩
  | some ω =>
    have hE : ws.word x ≠ [] := by
      intro h'
      rw [h'] at hk
      simp at hk
    rw [X.tauOpt_of_ne hE] at e ⊢
    unfold ReplayTable.tauE bendOutE at e ⊢
    exact Expr.eqvGen_conn_comp ws listOne tsrc e

/-- **The middle word of the transport of the two factors has no closed class** (Section 14): the letter of the
first factor reaches the source by its identity, the letters of the word are carried to the target by the transport
of the first factor, and the letter of the second factor reaches the target by its identity. -/
theorem closedMiddle_pairTransE (fits : T.FuseFits X F ws cross) (htr : T.TransportContinues listOne tsrc) {x : ℕ}
    (hx : x ∈ cross) {fb fa : Option ℕ} (hb : T.FactorOK true fb) (ha : T.FactorOK false fa) :
    Expr.closedMiddle ws listOne tsrc (.tensor (X.idOpt F (X.crossF (ws.word x) fb)) (X.tauOpt F ws x fa))
      (.tensor (X.tauOpt F ws x fb) (X.idOpt F fa)) = 0 := by
  have hcb := (X.ndn_idOpt fits (ps := T.strandPasses)
    (X.factorOK_crossF hb (fits.crossOld x hx).1 (fits.crossOld x hx).2)).1
  have hca := (X.ndn_idOpt fits (ps := T.strandPasses) ha).1
  have hfb := (X.ndn_tauOpt fits hx hb).1
  have hfa := (X.ndn_tauOpt fits hx ha).1
  have tL₁ : Expr.tgtLen ws (X.idOpt F (X.crossF (ws.word x) fb)) = (X.vacW (X.crossF (ws.word x) fb)).length := by
    rw [Expr.tgtLen_eq_length, hcb.2.1]
  have tL₂ : Expr.tgtLen ws (X.tauOpt F ws x fa) = (ws.word x).length + (X.vacW fa).length := by
    rw [Expr.tgtLen_eq_length, hfa.2.1, List.length_append]
  have sL₃ : Expr.srcLen ws (X.tauOpt F ws x fb) = (X.vacW (X.crossF (ws.word x) fb)).length + (ws.word x).length := by
    rw [Expr.srcLen_eq_length, hfb.1, List.length_append]
  have tL₄ : Expr.tgtLen ws (X.idOpt F fa) = (X.vacW fa).length := by rw [Expr.tgtLen_eq_length, hca.2.1]
  refine Nat.eq_zero_of_le_zero (Expr.closedMiddle_le ws listOne tsrc [] fun k hk _ =>
    ⟨k, Relation.EqvGen.refl _, ?_⟩)
  simp only [Expr.tgtLen] at hk
  rw [tL₁, tL₂] at hk
  by_cases h₁ : k < (X.vacW (X.crossF (ws.word x) fb)).length
  · exact Or.inl ⟨k, Or.inl (X.conn_idOpt listOne tsrc _ (by rw [tL₁]; exact h₁) true)⟩
  by_cases h₂ : k < (X.vacW (X.crossF (ws.word x) fb)).length + (ws.word x).length
  · have hc := X.conn_tauOpt listOne tsrc fits htr hx hb (k := k - (X.vacW (X.crossF (ws.word x) fb)).length)
      (by omega)
    refine Or.inr ⟨k - (X.vacW (X.crossF (ws.word x) fb)).length, Or.inl ?_⟩
    rwa [show (X.vacW (X.crossF (ws.word x) fb)).length + (k - (X.vacW (X.crossF (ws.word x) fb)).length) = k by
      omega] at hc
  · refine Or.inr ⟨k - ((X.vacW (X.crossF (ws.word x) fb)).length + (ws.word x).length) +
      Expr.tgtLen ws (X.tauOpt F ws x fb), Or.inr ⟨(false, k - ((X.vacW (X.crossF (ws.word x) fb)).length +
        (ws.word x).length)), (true, k - ((X.vacW (X.crossF (ws.word x) fb)).length + (ws.word x).length)),
      X.conn_idOpt listOne tsrc fa (by rw [tL₄]; omega) false, ?_, rfl⟩⟩
    rw [Expr.shiftPlace_false, sL₃]
    congr 1
    omega

/-- **The transport of the two factors across a word encloses no strand** (Section 14). -/
theorem enclosedCount_pairTransE (fits : T.FuseFits X F ws cross) (htr : T.TransportContinues listOne tsrc) {x : ℕ}
    (hx : x ∈ cross) {fb fa : Option ℕ} (hb : T.FactorOK true fb) (ha : T.FactorOK false fa)
    (hw : (X.pairTransE F ws x fb fa).Within ws.length) :
    Expr.enclosedCount ws listOne tsrc (X.pairTransE F ws x fb fa) = 0 := by
  have hT := (X.ndn_pairTransE fits hx hb ha).1.2.2.2
  unfold pairTransE at hw hT ⊢
  have h := Expr.enclosedCount_comp_le ws listOne tsrc hw hT
  have h₁ := Expr.enclosedCount_tensor_le ws listOne tsrc hw.1
  have h₂ := Expr.enclosedCount_tensor_le ws listOne tsrc hw.2
  rw [X.enclosedCount_tauOpt listOne tsrc fits hx ha hw.1.2, X.enclosedCount_idOpt] at h₁
  rw [X.enclosedCount_tauOpt listOne tsrc fits hx hb hw.2.1, X.enclosedCount_idOpt] at h₂
  rw [X.closedMiddle_pairTransE listOne tsrc fits htr hx hb ha] at h
  omega

/-- **The splitting of a joined factor encloses no strand** (Section 14): it bends the one-letter product current out
of the product coupon by a cap. -/
theorem enclosedCount_vjoinE (fits : T.FuseFits X F ws cross) {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s)
    {o : Option ℕ} (h : T.FactorOK s o) (hw : (X.vjoinE F ω o).Within ws.length) :
    Expr.enclosedCount ws listOne tsrc (X.vjoinE F ω o) = 0 := by
  have hT := (X.ndn_vjoinE fits hω h).1.2.2.2
  cases o with
  | none => exact X.enclosedCount_idOpt listOne tsrc (some ω)
  | some ω₂ =>
    obtain ⟨hC, lC⟩ := X.productMem s ω₂ (h ω₂ rfl) ω hω
    have hs := fits.letter s _ hC false
    have hc' := fits.letter s _ hC true
    rw [lC] at hs hc'
    unfold vjoinE ReplayTable.currentSplitE at hw hT ⊢
    exact Nat.eq_zero_of_le_zero ((Expr.enclosedCount_bendE_le fits.empty (n := 1)
      (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hc', List.length_singleton])
      (by rw [hs]; rfl) hw hT).trans (Expr.enclosedCount_coupon ws listOne tsrc _ _ _).le)

/-- **Prepending a factor encloses at most three strands** (Section 14): the letters of the middle word of a prepending
across the other shore. -/
theorem enclosedCount_vprependE_le (fits : T.FuseFits X F ws cross) {o : Option ℕ} {s : Bool} (ho : T.FactorOK s o)
    {fb fa : Option ℕ} (hb : T.FactorOK true fb) (ha : T.FactorOK false fa)
    (hw : (X.vprependE F ws o s fb fa).Within ws.length) :
    Expr.enclosedCount ws listOne tsrc (X.vprependE F ws o s fb fa) ≤ 3 := by
  cases o with
  | none =>
    simp only [vprependE] at hw ⊢
    have h := Expr.enclosedCount_tensor_le ws listOne tsrc hw
    rw [X.enclosedCount_idOpt, X.enclosedCount_idOpt] at h
    omega
  | some ω =>
    have hω := ho ω rfl
    cases s with
    | true =>
      simp only [vprependE, ↓reduceIte] at hw ⊢
      have h := Expr.enclosedCount_tensor_le ws listOne tsrc hw
      rw [X.enclosedCount_vjoinE listOne tsrc fits hω hb hw.1, X.enclosedCount_idOpt] at h
      omega
    | false =>
      obtain ⟨G, hN, -⟩ := X.nfeeds_vprependE fits ho hb ha
      have hT := hN.1.2.2.2
      simp only [vprependE, Bool.false_eq_true, ↓reduceIte] at hw hT ⊢
      have hy := fits.crossLetter false ω hω
      have hcb := (X.ndn_idOpt fits (ps := T.strandPasses)
        (X.factorOK_crossF hb (fits.crossOld _ hy).1 (fits.crossOld _ hy).2)).1
      have hj := (X.ndn_vjoinE fits hω ha).1
      have h := Expr.enclosedCount_comp_le ws listOne tsrc hw hT
      have h₁ := Expr.enclosedCount_tensor_le ws listOne tsrc hw.1
      have h₂ := Expr.enclosedCount_tensor_le ws listOne tsrc hw.2
      rw [X.enclosedCount_idOpt, X.enclosedCount_vjoinE listOne tsrc fits hω ha hw.1.2] at h₁
      rw [X.enclosedCount_tauOpt listOne tsrc fits hy hb hw.2.1, X.enclosedCount_idOpt] at h₂
      have hm := Expr.closedMiddle_le_tgtLen ws listOne tsrc
        (.tensor (X.idOpt F (X.crossF (ws.word (F.letter (X.vacLetter ω) true)) fb)) (X.vjoinE F ω fa))
        (.tensor (X.tauOpt F ws (F.letter (X.vacLetter ω) true) fb) (X.idOpt F fa))
      have hlen : Expr.tgtLen ws (.tensor (X.idOpt F (X.crossF (ws.word (F.letter (X.vacLetter ω) true)) fb))
          (X.vjoinE F ω fa)) ≤ 3 := by
        simp only [Expr.tgtLen]
        rw [Expr.tgtLen_eq_length, Expr.tgtLen_eq_length, hcb.2.1, hj.2.1, List.length_append]
        have := X.length_vacW_le (X.crossF (ws.word (F.letter (X.vacLetter ω) true)) fb)
        have := X.length_vacW_le (some ω)
        have := X.length_vacW_le fa
        omega
      omega

/-- **The normalization of a list of factors encloses at most six strands per factor** (Section 14). -/
theorem enclosedCount_vnormE_le (fits : T.FuseFits X F ws cross) (hF : F.Below ws.length) :
    ∀ fs : List (Option ℕ × Bool), FactorsOK T fs →
      Expr.enclosedCount ws listOne tsrc (X.vnormE F ws fs) ≤ 6 * fs.length
  | [], _ => by simp [vnormE]
  | (o, s) :: fs, h => by
    have hfs : FactorsOK T fs := fun p hp => h p (List.mem_cons_of_mem _ hp)
    have ih := enclosedCount_vnormE_le fits hF fs hfs
    have hok := X.factorOK_vnormF fits fs hfs
    have ho : T.FactorOK s o := h (o, s) List.mem_cons_self
    have hw := X.within_vnormE hF ws ((o, s) :: fs)
    obtain ⟨G, hN, -⟩ := X.nfeeds_vnormE fits ((o, s) :: fs) h
    obtain ⟨G', hN', -⟩ := X.nfeeds_vprependE fits ho hok.1 hok.2
    have hT := hN.1.2.2.2
    have e : X.vnormE F ws ((o, s) :: fs) = .comp (X.vprependE F ws o s (X.vnormF F ws fs).1 (X.vnormF F ws fs).2)
        (.tensor (X.idOpt F o) (X.vnormE F ws fs)) := rfl
    rw [e] at hw hT ⊢
    have h₁ := Expr.enclosedCount_comp_le ws listOne tsrc hw hT
    have h₂ := X.enclosedCount_vprependE_le listOne tsrc fits ho hok.1 hok.2 hw.1
    have h₃ := Expr.enclosedCount_tensor_le ws listOne tsrc hw.2
    rw [X.enclosedCount_idOpt] at h₃
    have hm := Expr.closedMiddle_le_tgtLen ws listOne tsrc
      (X.vprependE F ws o s (X.vnormF F ws fs).1 (X.vnormF F ws fs).2) (.tensor (X.idOpt F o) (X.vnormE F ws fs))
    have hlen : Expr.tgtLen ws (X.vprependE F ws o s (X.vnormF F ws fs).1 (X.vnormF F ws fs).2) ≤ 3 := by
      rw [Expr.tgtLen_eq_length, hN'.1.2.1, List.length_append, List.length_append]
      have := X.length_vacW_le o
      have := X.length_vacW_le (X.vnormF F ws fs).1
      have := X.length_vacW_le (X.vnormF F ws fs).2
      omega
    simp only [List.length_cons]
    omega

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
