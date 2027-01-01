module

public import SymPlGH.Even.Direct.FuseConnBasic

/-!
# The strands through the rotation of a node of the fusion

Lemma 14.23 (a node is rotated by the snake of its first port word,
its vacua transported across the dual port word) and Lemma 14.23 (the travelling argument of a transport is continued).

When the transport is a table of list `1` continuing its travelling argument, the bent transport of a current across a
word joins each letter of the word at its source with the same letter at its target (`ReplayTable.eqvGen_conn_tauE`),
and so do the transport of a factor and the transport of the two factors of a node
(`ReplayTable.FoldedExtraction.eqvGen_conn_tauOpt`, `ReplayTable.FoldedExtraction.eqvGen_conn_pairTransE`). The
rotation of the first output word `P` of a map `J : U → P R` past its input then joins the places of its target as `J`
does, the place `j` of `J` read at `|R| + j` when it lies in `P` and at `j - |P|` otherwise (`Expr.conn_rotPastE`): the
first port word of `J` is capped against the dual word that the transport carries to the cup, whose other half is the
last output.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The place of the target of a map after the rotation of its first output word of `n` letters, the rest of the target
having `r` letters. -/
def rotIdx (n r j : ℕ) : ℕ := if j < n then r + j else j - n

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The rotation of the first output word of a map joins the places of its target as the map does** (Section 14):
for `J : U → P R` and a map `T : U' Pᵛ → Pᵛ U` joining each letter of `Pᵛ` at its source with the same letter at its
target, the snake `rotPastE` joins its target places `rotIdx |P| |R| j` and `rotIdx |P| |R| j'` when `J` joins `j` and
`j'`. -/
theorem conn_rotPastE {e₀ a a' : ℕ} {us rs : List ℕ} {T J : SymPlGH.Record.Direct.Expr} (empty : ws.word e₀ = [])
    {n : ℕ} (ha : (ws.word a).length = n) (ha' : (ws.word a').length = n)
    (hTsrc : srcLen ws T = (us.flatMap ws.word).length + n) (hTtgt : tgtLen ws T = n + srcLen ws J)
    (hJtgt : tgtLen ws J = n + (rs.flatMap ws.word).length)
    (hT : ∀ k < n, Relation.EqvGen (Conn ws listOne tsrc T) (false, (us.flatMap ws.word).length + k) (true, k))
    {j j' : ℕ} (hj : j < tgtLen ws J) (hj' : j' < tgtLen ws J)
    (h : Relation.EqvGen (Conn ws listOne tsrc J) (true, j) (true, j')) :
    Conn ws listOne tsrc (rotPastE e₀ a a' us rs T J) (true, rotIdx n (rs.flatMap ws.word).length j)
      (true, rotIdx n (rs.flatMap ws.word).length j') := by
  set u := (us.flatMap ws.word).length with hu
  set r := (rs.flatMap ws.word).length with hr
  set B : SymPlGH.Record.Direct.Expr :=
    .comp (.tensor (idsE e₀ us) (.cup a')) (.tensor T (.identity a)) with hB
  set L3 : SymPlGH.Record.Direct.Expr := .tensor (.identity a') (.tensor J (.identity a)) with hL3
  set A : SymPlGH.Record.Direct.Expr := .comp B L3 with hA
  set L4 : SymPlGH.Record.Direct.Expr := .tensor (.cap a) (.tensor (idsE e₀ rs) (.identity a)) with hL4
  have hrot : rotPastE e₀ a a' us rs T J = .comp A L4 := rfl
  rw [hrot]
  -- the strands of `J` inside the third layer, at the places `n + j`
  have hL3J : ∀ {i i' : ℕ}, Relation.EqvGen (Conn ws listOne tsrc J) (true, i) (true, i') →
      Relation.EqvGen (Conn ws listOne tsrc L3) (true, n + i) (true, n + i') := by
    intro i i' hi
    have := eqvGen_tensor_right ws listOne tsrc (f := .identity a')
      (eqvGen_tensor_left ws listOne tsrc (g := .identity a) hi)
    simp only [shiftPlace_true, tgtLen, ha'] at this
    rwa [Nat.add_comm i, Nat.add_comm i'] at this
  -- every target place of the snake reaches the place `n + j` of the third layer
  have hreach : ∀ {i : ℕ}, i < tgtLen ws J →
      Relation.EqvGen (CompStep ws listOne tsrc A L4) (2, rotIdx n r i) (1, n + i) := by
    intro i hi
    by_cases hin : i < n
    · simp only [rotIdx, hin, ↓reduceIte]
      -- the last identity of the fourth layer: target `r + i`, source `2n + r + i`
      have s₁ : Relation.EqvGen (CompStep ws listOne tsrc A L4) (2, r + i) (1, 2 * n + r + i) := by
        have hid : Relation.EqvGen (Conn ws listOne tsrc (.tensor (idsE e₀ rs) (.identity a))) (false, (rs.flatMap
            ws.word).length + i) (true, (rs.flatMap ws.word).length + i) := by
          have := eqvGen_tensor_right ws listOne tsrc (f := idsE e₀ rs) (Relation.EqvGen.rel _ _
            (conn_identity ws listOne tsrc (w := a) (i := i) (by omega)))
          simp only [shiftPlace_false, shiftPlace_true, srcLen_idsE ws e₀ empty, tgtLen_idsE ws e₀ empty] at this
          simpa only [Nat.add_comm] using this
        have := eqvGen_tensor_right ws listOne tsrc (f := .cap a) hid
        simp only [shiftPlace_false, shiftPlace_true, srcLen, tgtLen, ha] at this
        have e := Relation.EqvGen.symm _ _ (eqvGen_compSecond ws listOne tsrc (f := A) this)
        simp only [compSecond_true, compSecond_false] at e
        rw [show r + i + 0 = r + i by omega, show r + i + 2 * n = 2 * n + r + i by omega] at e
        exact e
      -- inside the first three layers: the identity of `P` down to the cup, the transport up to the cap
      have s₂ : Relation.EqvGen (CompStep ws listOne tsrc A L4) (1, 2 * n + r + i) (1, n - 1 - i) := by
        have hAc : Conn ws listOne tsrc A (true, 2 * n + r + i) (true, n - 1 - i) := by
          rw [conn_comp_iff]
          -- the third layer: the last identity, and the identity of `Pᵛ`
          have t₁ : Relation.EqvGen (CompStep ws listOne tsrc B L3) (2, 2 * n + r + i) (1, n + srcLen ws J + i) := by
            have := eqvGen_tensor_right ws listOne tsrc (f := .identity a') (eqvGen_tensor_right ws listOne tsrc
              (f := J) (Relation.EqvGen.rel _ _ (conn_identity ws listOne tsrc (w := a) (i := i) (by omega))))
            simp only [shiftPlace_false, shiftPlace_true, srcLen, tgtLen, ha', hJtgt] at this
            have e := Relation.EqvGen.symm _ _ (eqvGen_compSecond ws listOne tsrc (f := B) this)
            simp only [compSecond_true, compSecond_false] at e
            rw [show i + (n + r) + n = 2 * n + r + i by omega, show i + srcLen ws J + n = n + srcLen ws J + i by omega]
              at e
            exact e
          have t₃ : Relation.EqvGen (CompStep ws listOne tsrc B L3) (1, n - 1 - i) (2, n - 1 - i) := by
            have := eqvGen_tensor_left ws listOne tsrc (g := .tensor J (.identity a)) (Relation.EqvGen.rel _ _
              (conn_identity ws listOne tsrc (w := a') (i := n - 1 - i) (by omega)))
            exact eqvGen_compSecond ws listOne tsrc (f := B) this
          -- the first two layers: the identity of `P` to the cup, the cup, the transport
          have t₂ : Relation.EqvGen (CompStep ws listOne tsrc B L3) (1, n + srcLen ws J + i) (1, n - 1 - i) := by
            have hBc : Conn ws listOne tsrc B (true, n + srcLen ws J + i) (true, n - 1 - i) := by
              rw [conn_comp_iff]
              have q₁ : Relation.EqvGen (CompStep ws listOne tsrc (.tensor (idsE e₀ us) (.cup a'))
                  (.tensor T (.identity a))) (2, n + srcLen ws J + i) (1, u + n + i) := by
                have := eqvGen_tensor_right ws listOne tsrc (f := T) (Relation.EqvGen.rel _ _
                  (conn_identity ws listOne tsrc (w := a) (i := i) (by omega)))
                simp only [shiftPlace_false, shiftPlace_true, hTsrc, hTtgt] at this
                have e := Relation.EqvGen.symm _ _ (eqvGen_compSecond ws listOne tsrc
                  (f := .tensor (idsE e₀ us) (.cup a')) this)
                simp only [compSecond_true, compSecond_false] at e
                rw [show i + (n + srcLen ws J) = n + srcLen ws J + i by omega, show i + (u + n) = u + n + i by omega]
                  at e
                exact e
              have q₂ : Relation.EqvGen (CompStep ws listOne tsrc (.tensor (idsE e₀ us) (.cup a'))
                  (.tensor T (.identity a))) (1, u + n + i) (1, u + (n - 1 - i)) := by
                have hc := conn_cup ws listOne tsrc (w := a') (i := n + i) (by omega)
                rw [ha', show 2 * n - 1 - (n + i) = n - 1 - i by omega] at hc
                have := eqvGen_tensor_right ws listOne tsrc (f := idsE e₀ us) (Relation.EqvGen.rel _ _ hc)
                simp only [shiftPlace_true, tgtLen_idsE ws e₀ empty] at this
                have e := eqvGen_compFirst ws listOne tsrc (g := .tensor T (.identity a)) this
                simp only [compFirst_true] at e
                rw [show n + i + u = u + n + i by omega, show n - 1 - i + u = u + (n - 1 - i) by omega] at e
                exact e
              have q₃ : Relation.EqvGen (CompStep ws listOne tsrc (.tensor (idsE e₀ us) (.cup a'))
                  (.tensor T (.identity a))) (1, u + (n - 1 - i)) (2, n - 1 - i) := by
                have := eqvGen_tensor_left ws listOne tsrc (g := .identity a) (hT (n - 1 - i) (by omega))
                exact eqvGen_compSecond ws listOne tsrc (f := .tensor (idsE e₀ us) (.cup a')) this
              exact Relation.EqvGen.trans _ _ _ q₁ (Relation.EqvGen.trans _ _ _ q₂ q₃)
            exact eqvGen_compFirst ws listOne tsrc (g := L3) (Relation.EqvGen.rel _ _ hBc)
          exact Relation.EqvGen.trans _ _ _ t₁ (Relation.EqvGen.trans _ _ _ t₂ t₃)
        exact eqvGen_compFirst ws listOne tsrc (g := L4) (Relation.EqvGen.rel _ _ hAc)
      -- the cap of `P`
      have s₃ : Relation.EqvGen (CompStep ws listOne tsrc A L4) (1, n - 1 - i) (1, n + i) := by
        have hc := conn_cap ws listOne tsrc (w := a) (i := n - 1 - i) (by omega)
        rw [ha, show 2 * n - 1 - (n - 1 - i) = n + i by omega] at hc
        have := eqvGen_tensor_left ws listOne tsrc (g := .tensor (idsE e₀ rs) (.identity a))
          (Relation.EqvGen.rel _ _ hc)
        exact eqvGen_compSecond ws listOne tsrc (f := A) this
      exact Relation.EqvGen.trans _ _ _ s₁ (Relation.EqvGen.trans _ _ _ s₂ s₃)
    · simp only [rotIdx, hin, ↓reduceIte]
      have hid := eqvGen_tensor_left ws listOne tsrc (g := .identity a)
        (eqvGen_idsE ws listOne tsrc e₀ empty rs (i := i - n) (by omega))
      have := eqvGen_tensor_right ws listOne tsrc (f := .cap a) hid
      simp only [shiftPlace_false, shiftPlace_true, srcLen, tgtLen, ha] at this
      have e := Relation.EqvGen.symm _ _ (eqvGen_compSecond ws listOne tsrc (f := A) this)
      simp only [compSecond_true, compSecond_false] at e
      rw [show i - n + 0 = i - n by omega, show i - n + 2 * n = n + i by omega] at e
      exact e
  have hmid : Relation.EqvGen (CompStep ws listOne tsrc A L4) (1, n + j) (1, n + j') :=
    eqvGen_compFirst ws listOne tsrc (g := L4) (Relation.EqvGen.rel _ _
      (show Conn ws listOne tsrc A (true, n + j) (true, n + j') from
        eqvGen_compSecond ws listOne tsrc (f := B) (hL3J h)))
  rw [conn_comp_iff]
  exact Relation.EqvGen.trans _ _ _ (hreach hj) (Relation.EqvGen.trans _ _ _ hmid
    (Relation.EqvGen.symm _ _ (hreach hj')))

end Expr

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (ws : WordProgram) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- The transport is a table of list `1` whose output `j ≥ 1` continues its input `j - 1` (Lemma 14.23: the travelling
argument of a transport is a continuation). -/
def TransportContinues : Prop :=
  listOne T.transportLabel = true ∧ ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1)

/-- **The bent transport of a current across a word joins each letter of the word at its source with the same letter at
its target** (Section 14). -/
theorem eqvGen_conn_tauE (htr : T.TransportContinues listOne tsrc) {e₀ x a b c m c' m' : ℕ} {Xw : Word} {M M' : ℕ}
    (empty : ws.word e₀ = []) (hx : ws.word x = Xw) (ha : ws.word a = Xw ++ [(M, false)])
    (hb : ws.word b = (M', false) :: Xw) (hc' : ws.word c' = [(M', false)]) (hm' : ws.word m' = [(M', true)])
    {k : ℕ} (hk : k < Xw.length) :
    Relation.EqvGen (Expr.Conn ws listOne tsrc (T.tauE e₀ x a b c m c' m')) (false, 1 + k) (true, k) := by
  refine Relation.EqvGen.rel _ _ ?_
  -- the input current bent to the end of the output
  have hf : Expr.Conn ws listOne tsrc (bendInE e₀ c m [x] (.coupon T.transportLabel a b)) (false, k) (true, k + 1) := by
    rw [bendInE, Expr.conn_comp_iff]
    have s₁ : Relation.EqvGen (Expr.CompStep ws listOne tsrc (.tensor (idsE e₀ [x]) (.cup c))
        (.tensor (.coupon T.transportLabel a b) (.identity m))) (0, k) (1, k) := by
      have := Expr.eqvGen_tensor_left ws listOne tsrc (g := .cup c)
        (Expr.eqvGen_idsE ws listOne tsrc e₀ empty [x] (i := k) (by simp [hx, hk]))
      exact Expr.eqvGen_compFirst ws listOne tsrc this
    have s₂ : Relation.EqvGen (Expr.CompStep ws listOne tsrc (.tensor (idsE e₀ [x]) (.cup c))
        (.tensor (.coupon T.transportLabel a b) (.identity m))) (1, k) (2, k + 1) := by
      have hco : Expr.Conn ws listOne tsrc (.coupon T.transportLabel a b) (true, k + 1) (false, k) :=
        Expr.conn_coupon_input ws listOne tsrc htr.1 (by rw [hb]; simp [hk])
          (by rw [htr.2]; simp) (by rw [ha]; simp; omega)
      have := Expr.eqvGen_tensor_left ws listOne tsrc (g := .identity m)
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hco))
      exact Expr.eqvGen_compSecond ws listOne tsrc this
    exact Relation.EqvGen.trans _ _ _ s₁ s₂
  rw [tauE, bendOutE, Expr.conn_comp_iff]
  have s₁ : Relation.EqvGen (Expr.CompStep ws listOne tsrc
      (.tensor (.identity m') (bendInE e₀ c m [x] (.coupon T.transportLabel a b)))
      (.tensor (.cap c') (idsE e₀ [x, m]))) (0, 1 + k) (1, k + 2) := by
    have := Expr.eqvGen_tensor_right ws listOne tsrc (f := .identity m') (Relation.EqvGen.rel _ _ hf)
    simp only [Expr.shiftPlace_false, Expr.shiftPlace_true, Expr.srcLen, Expr.tgtLen, hm', List.length_singleton]
      at this
    have e := Expr.eqvGen_compFirst ws listOne tsrc (g := .tensor (.cap c') (idsE e₀ [x, m])) this
    simp only [Expr.compFirst_false, Expr.compFirst_true] at e
    rwa [show k + 1 + 1 = k + 2 by omega, show k + 1 = 1 + k by omega] at e
  have s₂ : Relation.EqvGen (Expr.CompStep ws listOne tsrc
      (.tensor (.identity m') (bendInE e₀ c m [x] (.coupon T.transportLabel a b)))
      (.tensor (.cap c') (idsE e₀ [x, m]))) (1, k + 2) (2, k) := by
    have := Expr.eqvGen_tensor_right ws listOne tsrc (f := .cap c')
      (Expr.eqvGen_idsE ws listOne tsrc e₀ empty [x, m] (i := k) (by simp [hx]; omega))
    simp only [Expr.shiftPlace_false, Expr.shiftPlace_true, Expr.srcLen, Expr.tgtLen, hc', List.length_singleton]
      at this
    have e := Expr.eqvGen_compSecond ws listOne tsrc
      (f := .tensor (.identity m') (bendInE e₀ c m [x] (.coupon T.transportLabel a b))) this
    simp only [Expr.compSecond_false, Expr.compSecond_true] at e
    rwa [show k + 2 * 1 = k + 2 by omega, Nat.add_zero] at e
  exact Relation.EqvGen.trans _ _ _ s₁ s₂

end ReplayTable

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {F : FuseAddrs}
  {ws : WordProgram} (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) {cross : List ℕ}

/-- **The transport of a factor across a word joins each letter of the word at its source with the same letter at its
target** (Section 14). -/
theorem eqvGen_conn_tauOpt (fits : T.FuseFits X F ws cross) (htr : T.TransportContinues listOne tsrc) {x : ℕ}
    (hx : x ∈ cross) {s : Bool} {o : Option ℕ} (h : T.FactorOK s o) {k : ℕ} (hk : k < (ws.word x).length) :
    Relation.EqvGen (Expr.Conn ws listOne tsrc (X.tauOpt F ws x o))
      (false, (X.vacW (X.crossF (ws.word x) o)).length + k) (true, k) := by
  obtain ⟨oldX, basedX⟩ := fits.crossOld x hx
  cases o with
  | none =>
    have e : X.crossF (ws.word x) none = none := by simp [crossF]
    simp only [tauOpt, e, vacW, List.length_nil, Nat.zero_add]
    exact Relation.EqvGen.rel _ _ (Expr.conn_identity ws listOne tsrc hk)
  | some ω =>
    have hω := h ω rfl
    by_cases hE : ws.word x = []
    · rw [hE] at hk
      exact absurd hk (Nat.not_lt_zero _)
    rw [X.tauOpt_of_ne hE]
    obtain ⟨hω', lω'⟩ := X.transportMem s ω hω (ws.word x) oldX basedX
    have hm' : ∀ b, ws.word (F.letter (X.transported (ws.word x) (X.vacLetter ω)) b) =
        [(X.transported (ws.word x) (X.vacLetter ω), b)] := by
      intro b
      have := fits.letter s _ hω' b
      rwa [lω'] at this
    simp only [X.crossF_of_ne hE, Option.map_some, vacW, List.length_singleton]
    exact T.eqvGen_conn_tauE ws listOne tsrc htr fits.empty rfl (fits.transCut x hx s ω hω)
      (fits.transWord x hx s ω hω) (hm' false) (hm' true) hk

/-- **The transport of the two factors of a node across a word joins each letter of the word at its source with the
same letter at its target** (Section 14). -/
theorem eqvGen_conn_pairTransE (fits : T.FuseFits X F ws cross) (htr : T.TransportContinues listOne tsrc) {x : ℕ}
    (hx : x ∈ cross) {fb fa : Option ℕ} (hb : T.FactorOK true fb) (ha : T.FactorOK false fa) {k : ℕ}
    (hk : k < (ws.word x).length) :
    Relation.EqvGen (Expr.Conn ws listOne tsrc (X.pairTransE F ws x fb fa))
      (false, (X.vacW (X.crossF (ws.word x) fb)).length + (X.vacW (X.crossF (ws.word x) fa)).length + k)
      (true, k) := by
  refine Relation.EqvGen.rel _ _ ?_
  rw [pairTransE, Expr.conn_comp_iff]
  have hcb := (X.ndn_idOpt fits (ps := T.strandPasses) (s := true)
    (X.factorOK_crossF hb (fits.crossOld x hx).1 (fits.crossOld x hx).2)).1
  have hfb := (X.ndn_tauOpt fits hx hb).1
  have hfa := (X.ndn_tauOpt fits hx ha).1
  have s₁ : Relation.EqvGen (Expr.CompStep ws listOne tsrc
      (.tensor (X.idOpt F (X.crossF (ws.word x) fb)) (X.tauOpt F ws x fa))
      (.tensor (X.tauOpt F ws x fb) (X.idOpt F fa)))
      (0, (X.vacW (X.crossF (ws.word x) fb)).length + (X.vacW (X.crossF (ws.word x) fa)).length + k)
      (1, (X.vacW (X.crossF (ws.word x) fb)).length + k) := by
    have := Expr.eqvGen_tensor_right ws listOne tsrc (f := X.idOpt F (X.crossF (ws.word x) fb))
      (X.eqvGen_conn_tauOpt listOne tsrc fits htr hx ha hk)
    simp only [Expr.shiftPlace_false, Expr.shiftPlace_true, Expr.srcLen_eq_length, Expr.tgtLen_eq_length, hcb.1,
      hcb.2.1] at this
    have e := Expr.eqvGen_compFirst ws listOne tsrc (g := .tensor (X.tauOpt F ws x fb) (X.idOpt F fa)) this
    simp only [Expr.compFirst_false, Expr.compFirst_true] at e
    rwa [show (X.vacW (X.crossF (ws.word x) fa)).length + k + (X.vacW (X.crossF (ws.word x) fb)).length =
        (X.vacW (X.crossF (ws.word x) fb)).length + (X.vacW (X.crossF (ws.word x) fa)).length + k by omega,
      show k + (X.vacW (X.crossF (ws.word x) fb)).length = (X.vacW (X.crossF (ws.word x) fb)).length + k by omega]
      at e
  have s₂ : Relation.EqvGen (Expr.CompStep ws listOne tsrc
      (.tensor (X.idOpt F (X.crossF (ws.word x) fb)) (X.tauOpt F ws x fa))
      (.tensor (X.tauOpt F ws x fb) (X.idOpt F fa)))
      (1, (X.vacW (X.crossF (ws.word x) fb)).length + k) (2, k) := by
    have := Expr.eqvGen_tensor_left ws listOne tsrc (g := X.idOpt F fa)
      (X.eqvGen_conn_tauOpt listOne tsrc fits htr hx hb hk)
    exact Expr.eqvGen_compSecond ws listOne tsrc this
  exact Relation.EqvGen.trans _ _ _ s₁ s₂

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
