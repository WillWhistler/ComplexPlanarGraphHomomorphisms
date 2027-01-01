module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomCapPeel
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomCapPlace
public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixRecord
public import SymPlGH.Evaluation.Odd.Record.Cap.CapVerticesFold
public import SymPlGH.Evaluation.Odd.Record.CapsUse
public import SymPlGH.Evaluation.Odd.Record.Whole.WholePrefixLaws
public import SymPlGH.Evaluation.Odd.Record.HullCapTerms

@[expose] public section

attribute [local simp] Function.swap

/-!
# The placed density of every cap of a natural cap system keeps the trace of the cut cup density

Lemma 15.23 (a cap system closes two adjacent letters by a cap coupon, then continues;
the block densities are marginals of the actual whole density, pairing `u u^*` with the input of the group and the
identity elsewhere; on matching supports the cup and its adjoint give the positive projection up to a
scalar), Lemma 15.16 (`cap_(b^v) = cup_b^*`), Lemma 15.17.

For a natural cap system `C` of letter caps on a word of pieces `U`, read by its readers, `v = Θ_U C^*` and
`D = v v^*`; let `e` be an atom with `Tr(e D) ≠ 0`.

* The cup of a cap step is the physical cap after the cup of the rest: `v = J v'`, `J = Θ_L ⊗ σ ⊗ Θ_R` the physical cap
  of the cap closed first (`readerCup_capStep`), the cap at the label `1` being the adjoint of the genuine cup.
* At `e` the cap closed first returns to the atom `k` reached before it, with a nonzero self-conjugate Gram `a₀`
  (`capData_of_ocut`), and `Tr(e D) = a₀ Tr(e D')`.
* The placement of a state at the two positions of the cap closed first is the state between units
  (`placeDR_ocomp_padMask_eq`); at the positions of a later cap it is the exterior placement, with the unit on the cap
  (`placeDR_ocomp_gap_eq`).
* So by induction on the cap steps (`placedMaskTrace_capSystem`): for every cap `n`, at positions `[i, j]` of `U` on the
  pieces `b a`, the word before `i` reaches from `e` an atom `k` to which the cap returns with a nonzero Gram `a₀`, and
  every state at the positions equal to the transport along `U.take i` of the normalized density of the cap at `k`,
  placed with the units elsewhere, keeps the trace: `Tr((act_U Q)^† e D) = Tr(e D)`. The cap closed first gives it by
  `J J^† = a₀ act(z̃)`; a later cap by `J act(y) = act(ι y) J`, both traces being multiplied by `a₀`, the prefixes of
  the original and of the surviving word reaching the same atom and transporting alike
  (`trm_transportPath_gapTake`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open HullProduct

/-! ### The positions of the caps of a cap step -/

section CapPositions

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- **The caps of a cap step on the positions of its word**: the cap closed first at the positions after `l`, then the
caps of the rest on the positions of its word moved past the gap. -/
theorem capVertices_step_range {l r : List (Fin n)} (k : Fin S.coupons) (hk : S.output k = [])
    (rest : Expr S (l ++ [] ++ r) []) (hrest : IsCapSystem rest)
    (ℓ : Expr.Labels G readers (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
      (hk ▸ Expr.coupon k : Expr S (S.input k) [])) (Expr.id r)) rest)) :
    ∃ x₀ : CapVertex S G, capVertices (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
        (hk ▸ Expr.coupon k : Expr S (S.input k) [])) (Expr.id r)) rest) ℓ
        (List.range (l ++ S.input k ++ r).length) =
      x₀ :: (capVertices rest ℓ.2.2 (List.range (l ++ [] ++ r).length)).map
        (CapFold.mapPos fun q => if q < l.length then q else q + (S.input k).length) ∧
      x₀.positions = ((List.range (l ++ S.input k ++ r).length).drop l.length).take (S.input k).length := by
  refine ⟨⟨k, [ℓ.1, ℓ.2.1.1, ℓ.2.1.2.1.1, ℓ.2.1.2.1.2.1, ℓ.2.1.2.2, CapFold.castLabel k hk ℓ.2.1.2.1.2.2],
    ((List.range (l ++ S.input k ++ r).length).drop l.length).take (S.input k).length⟩, ?_, rfl⟩
  have hN : (l ++ S.input k ++ r).length - (S.input k).length = (l ++ [] ++ r).length := by
    simp only [List.length_append, List.length_nil]
    omega
  rw [CapFold.capVertices_step k hk rest ℓ, CapFold.range_take_drop _ _ _ (by simp only [List.length_append]; omega),
    hN, CapFold.capVertices_map _ hrest]

/-- The two positions after `l` of a word of length at least `l + 2`. -/
theorem take_two_drop_range (l N : ℕ) (h : l + 2 ≤ N) : ((List.range N).drop l).take 2 = [l, l + 1] := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_range, List.length_cons, List.length_nil]
    omega
  · intro i h1 h2
    simp only [List.length_cons, List.length_nil] at h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_range]
    match i, h2 with
    | 0, _ => rfl
    | 1, _ => rfl

end CapPositions

/-! ### Words with a gap -/

section Gap

variable {α : Type}

/-- **The letter at a moved position of a word with a gap** is the letter of the word without the gap. -/
theorem getElem?_gap (Lw B Rw : List α) (i : ℕ) :
    (Lw ++ B ++ Rw)[if i < Lw.length then i else i + B.length]? = (Lw ++ Rw)[i]? := by
  split_ifs with h
  · rw [List.append_assoc, List.getElem?_append_left h, List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by simp only [List.length_append]; omega),
      List.getElem?_append_right (by omega)]
    congr 1
    simp only [List.length_append]
    omega

/-- The prefix before a position before the gap is the prefix of the word without the gap. -/
theorem take_gap_left (Lw B Rw : List α) {i : ℕ} (h : i < Lw.length) :
    (Lw ++ B ++ Rw).take i = (Lw ++ Rw).take i := by
  rw [List.append_assoc, List.take_append_of_le_length h.le, List.take_append_of_le_length h.le]

/-- The prefix before a moved position after the gap is the prefix of the word without the gap with the gap
inserted. -/
theorem take_gap_right (Lw B Rw : List α) {i : ℕ} (h : Lw.length ≤ i) :
    (Lw ++ B ++ Rw).take (i + B.length) = Lw ++ B ++ Rw.take (i - Lw.length) ∧
      (Lw ++ Rw).take i = Lw ++ Rw.take (i - Lw.length) := by
  constructor
  · rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega), List.take_append,
      List.take_of_length_le (by omega), List.append_assoc]
    congr 3
    omega
  · rw [List.take_append, List.take_of_length_le h]

/-- **The mask of two adjacent positions** is the mask of the middle word of length two. -/
theorem maskOf_adjacent (l r : ℕ) : maskOf (l + 2 + r) [l, l + 1] = RecordDatum.WholeLifts.padMask l 2 r := by
  apply List.ext_getElem
  · simp [maskOf, RecordDatum.WholeLifts.padMask]
    omega
  · intro q h1 h2
    simp only [maskOf, List.getElem_map, List.getElem_range, RecordDatum.WholeLifts.padMask]
    by_cases hq : q < l
    · rw [List.getElem_append_left (by simp only [List.length_append, List.length_replicate]; omega),
        List.getElem_append_left (by simp only [List.length_replicate]; omega), List.getElem_replicate]
      simp
      omega
    · by_cases hq2 : q < l + 2
      · rw [List.getElem_append_left (by simp only [List.length_append, List.length_replicate]; omega),
          List.getElem_append_right (by simp only [List.length_replicate]; omega), List.getElem_replicate]
        simp
        omega
      · rw [List.getElem_append_right (by simp only [List.length_append, List.length_replicate]; omega),
          List.getElem_replicate]
        simp
        omega

/-- Membership in positions moved past a gap of length two after `l`. -/
theorem mem_map_gap (l : ℕ) (P : List ℕ) (q : ℕ) :
    q ∈ P.map (fun q => if q < l then q else q + 2) ↔ (q < l ∧ q ∈ P) ∨ (l + 2 ≤ q ∧ q - 2 ∈ P) := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    split_ifs with h
    · exact Or.inl ⟨h, hx⟩
    · exact Or.inr ⟨by omega, by rwa [Nat.add_sub_cancel]⟩
  · rintro (⟨h, hq⟩ | ⟨h, hq⟩)
    · exact ⟨q, hq, by simp [h]⟩
    · exact ⟨q - 2, hq, by split_ifs <;> omega⟩

/-- **The mask of positions moved past a gap of length two** is the mask of the positions, with two false sites
inserted at the gap. -/
theorem maskOf_gap (l r : ℕ) (P : List ℕ) :
    maskOf (l + 2 + r) (P.map fun q => if q < l then q else q + 2) =
      (maskOf (l + r) P).take l ++ List.replicate 2 false ++ (maskOf (l + r) P).drop l := by
  apply List.ext_getElem
  · simp only [maskOf, List.length_map, List.length_range, List.length_append, List.length_take,
      List.length_replicate, List.length_drop]
    omega
  · intro q h1 h2
    simp only [maskOf, List.length_map, List.length_range] at h1
    simp only [maskOf, List.getElem_map, List.getElem_range]
    by_cases hq : q < l
    · rw [List.getElem_append_left (by simp only [List.length_append, List.length_replicate, List.length_take,
          List.length_map, List.length_range]; omega),
        List.getElem_append_left (by simp only [List.length_take, List.length_map, List.length_range]; omega),
        List.getElem_take, List.getElem_map, List.getElem_range]
      congr 1
      rw [eq_iff_iff, mem_map_gap]
      constructor
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact h
        · omega
      · exact fun h => Or.inl ⟨hq, h⟩
    · by_cases hq2 : q < l + 2
      · rw [List.getElem_append_left (by simp only [List.length_append, List.length_replicate, List.length_take,
            List.length_map, List.length_range]; omega),
          List.getElem_append_right (by simp only [List.length_take, List.length_map, List.length_range]; omega),
          List.getElem_replicate]
        rw [decide_eq_false_iff_not, mem_map_gap]
        omega
      · rw [List.getElem_append_right (by simp only [List.length_append, List.length_replicate, List.length_take,
            List.length_map, List.length_range]; omega), List.getElem_drop, List.getElem_map, List.getElem_range]
        simp only [List.length_append, List.length_take, List.length_map, List.length_range,
          List.length_replicate, Nat.min_eq_left (Nat.le_add_right l r)]
        rw [show l + (q - (l + 2)) = q - 2 by omega]
        congr 1
        rw [eq_iff_iff, mem_map_gap]
        constructor
        · rintro (⟨h, -⟩ | ⟨-, h⟩)
          · omega
          · exact h
        · exact fun h => Or.inr ⟨by omega, h⟩

end Gap

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace WholeLifts

variable {W : R.WholeLifts laws}

/-! ### The data of a cap at an atom from the nonvanishing of the density -/

section CapData

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} (hrb : ∀ a, R.OBimod laws (rd a))

include hrb in
/-- **The cut of the physical cap** at an atom whose path along the pieces before the cap reaches `k`: the cap state cut
at `k` (`e Y_L = Y_L k`). -/
theorem ocut_capJ_of_trm (b a : Fin p) (hba : base a = R.dual (base b)) (Lw Rw : List (Fin p)) {e k : W.Atom}
    (hek : W.trm rd e Lw = some k) :
    ocut R e.1 (capJ laws rd b a hba Lw Rw) = ocast R (by simp) (by simp)
      (otensor laws (otensor laws (readerWord laws rd Lw) (ocut R k.1 (capState laws rd b a hba)))
        (readerWord laws rd Rw)) := by
  unfold capJ
  rw [ocut_ocast, ← otensor_ocut_left laws e.2.1.1, ← otensor_ocut_left laws e.2.1.1,
    W.trm_some rd e Lw k hek, otensor_rcut_left laws k.2.1.1 _ _ (obimod_capState hrb b a hba).1]

include hrb in
/-- **The cap state vanishes at an atom from which the cap does not return to it** (distinct atoms are orthogonal). -/
theorem ocut_capState_eq_zero_of_ne (b a : Fin p) (hba : base a = R.dual (base b)) {k k' : W.Atom}
    (hk : W.trm rd k [b, a] = some k') (hne : ¬k' = k) : ocut R k.1 (capState laws rd b a hba) = 0 := by
  have e1 : ocut R k.1 (capState laws rd b a hba) = rcut laws k'.1 (capState laws rd b a hba) := by
    unfold capState
    rw [ocut_ocomp, W.trm_some rd k [b, a] k' hk, rcut_ocomp k'.2.1.1 _ _ (obimod_capCup b a hba)]
  have e2 : ocut R k.1 (capState laws rd b a hba) = ocut R k'.1 (capState laws rd b a hba) := by
    rw [e1, rcut_eq_ocut_of_state k'.2.1.1 (obimod_capState hrb b a hba)]
  have horth : R.prod k.1 k'.1 = 0 :=
    (W.atom_orth k.2 k'.2).resolve_left fun h' => hne (Subtype.ext h'.symm)
  rw [← k.2.2.2.1, ← ocut_ocut laws, e2, ocut_ocut laws, horth]
  ext p q
  simp [ocut, leftMul_zero]

include hrb in
/-- **The Gram of the genuine cup at an atom is self-conjugate.** -/
theorem conj_gram (b a : Fin p) (hba : base a = R.dual (base b)) (k : W.Atom) {a₀ : L.K}
    (hgram : ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      a₀ • ocut R k.1 (oid laws [])) : R.conj a₀ = a₀ := by
  have hσ := obimod_capState hrb b a hba
  have hG : R.OBimod laws (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) :=
    obimod_ocomp (obimod_oadj laws hσ) hσ
  have hsa : oadj laws (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba) := by
    rw [oadj_ocomp, oadj_oadj laws _ hσ.1]
  have h := congrArg (oadj laws) hgram
  rw [oadj_ocut laws k.2.1.1 _ hG.2.1, k.2.2.1, hsa, hgram, oadj_smul,
    oadj_ocut laws k.2.1.1 _ (obimod_oid laws []).2.1, k.2.2.1, oadj_oid] at h
  exact (smul_left_injective L.K (VerificationInput.ocut_oid_nil_ne_zero laws k.2.2.2.2.1) h).symm

include hrb in
/-- **The data of the cap of a physical cap at an atom from the nonvanishing of a conjugated density**
(Section 15): when `e (J X J^†) ≠ 0`, the pieces before the cap reach from `e` an atom `k` to which the cap returns
(else the cap state vanishes at `k`), and the Gram of the cup at `k` is a nonzero self-conjugate multiple `a₀`. -/
theorem capData_of_ocut (hW : W.Laws) (hRd : W.ReaderLaws rd) (hsplit : W.Split)
    (hreach : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
    (b a : Fin p) (hba : base a = R.dual (base b)) (Lw Rw : List (Fin p)) (e : W.Atom)
    (X : R.OMap ((Lw ++ Rw).map base) ((Lw ++ Rw).map base))
    (hX : ocut R e.1 (ocomp laws (ocomp laws (capJ laws rd b a hba Lw Rw) X)
      (oadj laws (capJ laws rd b a hba Lw Rw))) ≠ 0) :
    ∃ (k : W.Atom) (a₀ : L.K), W.trm rd e Lw = some k ∧ W.trm rd k [b, a] = some k ∧ a₀ ≠ 0 ∧
      R.conj a₀ = a₀ ∧
      ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
        a₀ • ocut R k.1 (oid laws []) := by
  have hJ0 : ocut R e.1 (capJ laws rd b a hba Lw Rw) ≠ 0 := fun h => hX (by
    rw [ocut_ocomp, ocut_ocomp, h, ocomp_zero_left, ocomp_zero_left])
  cases hek : W.trm rd e Lw with
  | none =>
    refine absurd ?_ hJ0
    unfold capJ
    rw [ocut_ocast, ← otensor_ocut_left laws e.2.1.1, ← otensor_ocut_left laws e.2.1.1,
      ocut_readerWord_of_trm_none hrb hreach e Lw hek, otensor_zero_left, otensor_zero_left, ocast_zero]
  | some k =>
    have hσ : ocut R k.1 (capState laws rd b a hba) ≠ 0 := fun h => hJ0 (by
      rw [ocut_capJ_of_trm hrb b a hba Lw Rw hek, h, otensor_zero_right, otensor_zero_left, ocast_zero])
    cases hret : W.trm rd k [b, a] with
    | none =>
      refine absurd ?_ hσ
      unfold capState
      rw [ocut_ocomp, ocut_readerWord_of_trm_none hrb hreach k [b, a] hret, ocomp_zero_left]
    | some k' =>
      by_cases hkk : k' = k
      · subst hkk
        obtain ⟨a₀, hgram, r, hr, har⟩ := exists_capState_gram_pos hW hRd hrb hsplit b a hba k' hσ
        have ha₀ : a₀ ≠ 0 := by
          rintro rfl
          rw [map_zero] at har
          exact hr.ne' (Complex.ofReal_eq_zero.mp har.symm)
        exact ⟨k', a₀, rfl, hret, ha₀, conj_gram hrb b a hba k' hgram, hgram⟩
      · exact absurd (ocut_capState_eq_zero_of_ne hrb b a hba hret hkk) hσ

variable {Ch : W.LocalCharts rd}

include hrb in
/-- **The prefixes of the word with a successful cap and of the word without it agree** (Lemma 15.17): at a position
of the word without the cap moved past the cap, the prefixes before it reach the same atom from `e` and transport every
neutral map at that atom alike, a deleted cap having identity transport. -/
theorem trm_transportPath_gapTake (hW : W.Laws) (hRd : W.ReaderLaws rd) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hT : TransportFacts Ch) (Lw Rw : List (Fin p)) (b a : Fin p) (hba : base a = R.dual (base b)) (e k : W.Atom)
    (hek : W.trm rd e Lw = some k) (hret : W.trm rd k [b, a] = some k) (a₀ : L.K) (ha₀ : a₀ ≠ 0)
    (hgram : ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      a₀ • ocut R k.1 (oid laws [])) (i : ℕ) :
    W.trm rd e ((Lw ++ [b, a] ++ Rw).take (if i < Lw.length then i else i + 2)) = W.trm rd e ((Lw ++ Rw).take i) ∧
      ∀ {k' : W.Atom}, W.trm rd e ((Lw ++ Rw).take i) = some k' → ∀ {U U' : List W.T}
        {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralMap f → ocut R k'.1 f = f →
          W.transportPath Ch ((Lw ++ [b, a] ++ Rw).take (if i < Lw.length then i else i + 2)) f =
            W.transportPath Ch ((Lw ++ Rw).take i) f := by
  split_ifs with h
  · rw [take_gap_left Lw [b, a] Rw h]
    exact ⟨rfl, fun {_} _ {_ _} {_} _ _ => rfl⟩
  · obtain ⟨h1, h2⟩ := take_gap_right Lw [b, a] Rw (i := i) (by omega)
    rw [show i + 2 = i + [b, a].length from rfl, h1, h2]
    exact trm_transportPath_deleteCap hW hRd hrb hri hT Lw (Rw.take (i - Lw.length)) b a hba e k hek hret a₀ ha₀
      hgram

end CapData

/-! ### The placements at the positions of a cap -/

section Placement

variable {G' : VGens R} (ty : Fin G'.pieces → W.T)

/-- A map heterogeneously equal to a bimodule map is one. -/
theorem obimod_of_heq {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {f : R.OMap u v}
    {g : R.OMap u' v'} (h : HEq f g) (hg : R.OBimod laws g) : R.OBimod laws f := by
  subst hu hv
  obtain rfl := eq_of_heq h
  exact hg

/-- **A state placed at two adjacent positions** is the state between the units of the outer words. -/
theorem placeDR_ocomp_padMask_eq (hW : W.Laws) (Lw Rw : List (Fin G'.pieces)) (b a : Fin G'.pieces) (m : List Bool)
    (hm : m = padMask Lw.length 2 Rw.length)
    {s : R.OMap [] (W.wword ((maskW G' (Lw ++ [b, a] ++ Rw) m).map ty))}
    {s₀ : R.OMap [] (W.wword ([b, a].map ty))} (hss : HEq s s₀) (hs₀ : R.OBimod laws s₀)
    (hQ : ocomp laws (W.projWord ([b, a].map ty)) s₀ = s₀) :
    ocomp laws ((Diag.placeDR G' ty (Lw ++ [b, a] ++ Rw) m).phys R.unit) s = W.placeMidP ty Lw [b, a] Rw s₀ := by
  subst hm
  exact eq_of_heq ((heq_placeDR_padMask_ocomp G' ty hW Lw [b, a] Rw hss hs₀ hQ).trans (heq_ocast _ _ _).symm)

/-- **A state placed away from the two positions of a cap** is the exterior placement, with the unit on the cap, of
the state placed on the word without the cap. -/
theorem placeDR_ocomp_gap_eq (hW : W.Laws) (Lw Rw : List (Fin G'.pieces)) (b a : Fin G'.pieces)
    (mL mR : List Bool) (hL : mL.length = Lw.length) (m m' : List Bool)
    (hm : m = mL ++ List.replicate [b, a].length false ++ mR) (hm' : m' = mL ++ mR)
    {s : R.OMap [] (W.wword ((maskW G' (Lw ++ [b, a] ++ Rw) m).map ty))}
    {s' : R.OMap [] (W.wword ((maskW G' (Lw ++ Rw) m').map ty))} (hss : HEq s s') :
    ocomp laws ((Diag.placeDR G' ty (Lw ++ [b, a] ++ Rw) m).phys R.unit) s =
      W.placeExtP ty Lw [b, a] Rw (ocomp laws ((Diag.placeDR G' ty (Lw ++ Rw) m').phys R.unit) s') := by
  subst hm hm'
  have h1 := heq_placeDR_insert G' ty hW Lw mL hL [b, a] Rw mR
  have hv : W.wword ((maskW G' (Lw ++ [b, a] ++ Rw) (mL ++ List.replicate [b, a].length false ++ mR)).map ty) =
      W.wword ((maskW G' (Lw ++ Rw) (mL ++ mR)).map ty) := by
    rw [maskW_insert G' Lw mL hL [b, a] Rw mR, maskW_append_eq G' Lw mL hL]
  apply eq_of_heq
  refine (heq_ocomp rfl hv (by simp [wword]) h1 hss).trans ?_
  rw [← ocomp_assoc, placeExtP_def]
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  unfold placeExt
  refine heq_ocomp rfl (by simp [wword]) (by simp [wword]) (heq_ocast _ _ _).symm ?_
  exact (heq_ocomp rfl rfl (by simp [wword]) (heq_ocast _ _ _) HEq.rfl).trans (heq_ocast _ _ _).symm

end Placement

/-! ### The traces of the placed states against the conjugated densities -/

section Peel

variable {G' : VGens R} {rd : R.PieceReaders G'.base} {Ch : W.LocalCharts rd}

variable (W Ch G') in
/-- **The trace of a state placed at a mask against a cut density**: `Tr((act_U Q)^† e D)` for the placement `Q` of `s`
at the mask `m` with the units elsewhere, cut by `e`. -/
def placedMaskTrace (e : W.Atom) (U : List (Fin G'.pieces)) (m : List Bool)
    (s : R.OMap [] (W.wword ((maskW G' U m).map Ch.ty))) (D : R.OMap (U.map G'.base) (U.map G'.base)) : L.K :=
  Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws
    (oadj laws (W.act Ch U (ocut R e.1 (ocomp laws ((Diag.placeDR G' Ch.ty U m).phys R.unit) s))))
    (ocut R e.1 D)))

variable (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a))
  (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake)

include hW hC hRd hrb hri hra snake in
/-- **The placed transported density of the cap keeps the trace of the conjugated density** (Section 15): at the two
positions of a genuine cap, the transport along `Lw` of the normalized density of the cap, placed with the units
elsewhere, keeps `Tr(e (J X J^†))`, by `J J^† = a₀ act(z̃)`. -/
theorem placedMaskTrace_mid (Lw Rw : List (Fin G'.pieces)) (b a : Fin G'.pieces)
    (hba : G'.base a = R.dual (G'.base b)) (e k : W.Atom) (hek : W.trm rd e Lw = some k) (a₀ : L.K) (ha₀ : a₀ ≠ 0)
    (ha₀c : R.conj a₀ = a₀)
    (hgram : ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      a₀ • ocut R k.1 (oid laws []))
    (X : R.OMap ((Lw ++ Rw).map G'.base) ((Lw ++ Rw).map G'.base))
    (hX : ocomp laws (readerWord laws rd (Lw ++ Rw)) X = X) (m : List Bool) (hm : m = padMask Lw.length 2 Rw.length)
    (s : R.OMap [] (W.wword ((maskW G' (Lw ++ [b, a] ++ Rw) m).map Ch.ty)))
    (hs : HEq s (W.transportPath Ch (U := []) Lw (W.capDensity Ch b a hba k a₀))) :
    W.placedMaskTrace G' Ch e (Lw ++ [b, a] ++ Rw) m s
        (ocomp laws (ocomp laws (capJ laws rd b a hba Lw Rw) X) (oadj laws (capJ laws rd b a hba Lw Rw))) =
      Matrix.trace (atUnit (R.regAlgebra laws) (ocut R e.1 (ocomp laws (ocomp laws (capJ laws rd b a hba Lw Rw) X)
        (oadj laws (capJ laws rd b a hba Lw Rw))))) := by
  have hT := transportFacts_of hW hC hRd hrb hri hra snake
  have hw3 := w3Facts_of hW hC hRd hrb hri hra snake
  have hz := capDensity_neutral hW hRd hrb hri hra hw3 b a hba k a₀
  obtain ⟨hzN, hze, -⟩ := hT.spec Lw hek hz (capDensity_ocut Ch b a hba k a₀)
  have hPm := placeDR_ocomp_padMask_eq Ch.ty hW Lw Rw b a m hm hs hzN.1 (projWord_ocomp_of_neutral hW hzN)
  have hMN := neutralAt_placeMidP hW Ch.ty Lw [b, a] Rw (e := e) ⟨hzN, hze⟩
  unfold placedMaskTrace
  rw [hPm, act_ocut hW hC _ e.2.1.1]
  refine trace_mid_capJ_conj hrb hri hra b a hba e k Lw Rw hek a₀ ha₀ ha₀c hgram X hX _
    (obimod_ocut e.2.1.1 (obimod_act hW hC _ hMN.1.1)) ?_
  rw [capJ_capJ_adj hW hC hRd hrb hri hra snake hw3 b a hba e k Lw Rw hek a₀ ha₀, ocut_ocut laws, e.2.2.2.1]

include hW hC hRd hrb hri hra snake in
/-- **Peeling a cap multiplies the trace of a state placed away from it by the Gram** (Section 15): for a state
placed at a mask with false sites at the two positions of a genuine cap, `Tr((act Q)^† e (J X J^†)) = a₀ Tr((act Q')^†
e X)`, `Q'` the placement of the state on the word without the cap, by `J act(y) = act(ι y) J`. -/
theorem placedMaskTrace_ext (Lw Rw : List (Fin G'.pieces)) (b a : Fin G'.pieces)
    (hba : G'.base a = R.dual (G'.base b)) (e k : W.Atom) (hek : W.trm rd e Lw = some k) (a₀ : L.K)
    (hgram : ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      a₀ • ocut R k.1 (oid laws []))
    (X : R.OMap ((Lw ++ Rw).map G'.base) ((Lw ++ Rw).map G'.base))
    (hX : ocomp laws (readerWord laws rd (Lw ++ Rw)) X = X) (mL mR : List Bool) (hL : mL.length = Lw.length)
    (m m' : List Bool) (hm : m = mL ++ List.replicate 2 false ++ mR) (hm' : m' = mL ++ mR)
    (s : R.OMap [] (W.wword ((maskW G' (Lw ++ [b, a] ++ Rw) m).map Ch.ty)))
    (s' : R.OMap [] (W.wword ((maskW G' (Lw ++ Rw) m').map Ch.ty))) (hss : HEq s s') (hs' : R.OBimod laws s') :
    W.placedMaskTrace G' Ch e (Lw ++ [b, a] ++ Rw) m s
        (ocomp laws (ocomp laws (capJ laws rd b a hba Lw Rw) X) (oadj laws (capJ laws rd b a hba Lw Rw))) =
      a₀ * W.placedMaskTrace G' Ch e (Lw ++ Rw) m' s' X := by
  have hw3 := w3Facts_of hW hC hRd hrb hri hra snake
  have hJ := obimod_capJ hrb b a hba Lw Rw
  have hy : R.OBimod laws (ocomp laws ((Diag.placeDR G' Ch.ty (Lw ++ Rw) m').phys R.unit) s') :=
    obimod_ocomp (obimod_phys hW readingGens_laws (R.isCentral_unit laws) _) hs'
  unfold placedMaskTrace
  rw [placeDR_ocomp_gap_eq Ch.ty hW Lw Rw b a mL mR hL m m' hm hm' hss, act_ocut hW hC _ e.2.1.1,
    act_ocut hW hC _ e.2.1.1]
  refine trace_act_capJ_conj hrb hri hra b a hba e k Lw Rw hek a₀ hgram X hX _ _ ?_
  rw [← ocut_ocomp, capJ_act hW hRd hrb hri hw3 b a hba Lw Rw hy, ocomp_ocut_right laws e.2.1.1 _ _ hJ.1 hJ.2.1]

end Peel

/-! ### The cup state of a cap step read by its readers -/

section Cup

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

variable (laws rd) in
/-- **The cut-free density of a cap system on a word of pieces read by its readers**: `v v^*` for `v = Θ_U C^*`. -/
abbrev cupDensityOn (U : List (Fin p)) {w : List (Fin R.letters)} (hU : U.map base = w)
    (cs : Expr R.signature w []) (ℓ : Expr.Labels R.Perms R.readerCount cs) : R.OMap (U.map base) (U.map base) :=
  ocomp laws (ocomp laws (readerWord laws rd U) (ocast R rfl hU.symm (cupOf laws cs ℓ)))
    (oadj laws (ocomp laws (readerWord laws rd U) (ocast R rfl hU.symm (cupOf laws cs ℓ))))

variable (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj laws (rd a) = rd a) (hp : R.PivotalBends')

include hrb hra in
/-- **The physical cap is the readers after the opened genuine cup**: `J = Θ_U (1_L ⊗ κ^† ⊗ 1_R)`. -/
theorem capJ_eq_readerWord_midOp (b a : Fin p) (hba : base a = R.dual (base b)) (Lw Rw : List (Fin p)) :
    capJ laws rd b a hba Lw Rw = ocomp laws (readerWord laws rd (Lw ++ [b, a] ++ Rw))
      (ocast R (by simp) (by simp) (midOp laws (Lw.map base) (capCup laws b a hba) (Rw.map base))) := by
  have hJ : R.LeftLinear (capJ laws rd b a hba Lw Rw) := (obimod_capJ hrb b a hba Lw Rw).1
  have h := congrArg (oadj laws) (oadj_capJ hrb hra b a hba Lw Rw)
  rw [oadj_oadj laws _ hJ, oadj_ocomp, oadj_readerWord_of hrb hra, ← ocast_oadj] at h
  rw [h]
  congr 2
  exact (oadj_gapIns (laws := laws) (Lw.map base) (Rw.map base) (oadj laws (capCup laws b a hba))).trans
    (congrArg _ (oadj_oadj laws _ (obimod_capCup (laws := laws) b a hba).1))

/-- The term of an expression vanishes when its value at the unit does. -/
theorem termOf_eq_zero_of_termX {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (g : Expr.Labels R.Perms R.readerCount c) (h : R.termX laws c g = 0) : termOf R laws c g = 0 := by
  have h1 : termOf R laws c g = leftExtend (R.regAlgebra laws) (R.termX laws c g) :=
    R.eq_leftExtend_atUnit laws (R.term_leftLinear laws c g)
  rw [h1, h]
  exact R.leftExtend_zero laws

/-- Inserting a map into the gap between the words `l` and `r` is the middle operation on `f`. -/
theorem gapIns_eq_midOp (l r : List (Fin R.letters)) {u v : List (Fin R.letters)} (f : R.OMap u v) :
    gapIns laws l r f = midOp laws l f r :=
  rfl

/-- The trace at the unit of the zero map. -/
theorem trace_atUnit_zero (u : List (Fin R.letters)) :
    Matrix.trace (atUnit (R.regAlgebra laws) (0 : R.OMap u u)) = 0 := by
  have h : atUnit (R.regAlgebra laws) (0 : R.OMap u u) = 0 := by
    ext p q
    simp [atUnit]
  rw [h, Matrix.trace_zero]

include hrb hri hra hp in
/-- **The cup of a natural letter-cap step read by its readers is the physical cap after the cup of the rest**
(Lemmas 15.16 and 15.23): `Θ_U C^* = J (Θ_{U'} C'^*)`, the cap at its label being the adjoint of the genuine cup of the
pieces `b a`, unless the cup state vanishes. -/
theorem readerCup_capStep {l r : List (Fin R.letters)} (k : Fin R.signature.coupons) (hk : R.signature.output k = [])
    (hPk : R.IsLetterCap k) (rest : Expr R.signature (l ++ [] ++ r) [])
    (hXn : ∀ lab, R.termX laws (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) lab ≠ 0 →
      R.topLabel (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) lab = 1)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
      (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) rest))
    (Lw Rw : List (Fin p)) (b a : Fin p) (hba : base a = R.dual (base b))
    (hl : Lw.map base = l) (hr : Rw.map base = r) (hm : [b, a].map base = R.signature.input k)
    (hU : (Lw ++ [b, a] ++ Rw).map base = l ++ R.signature.input k ++ r) (hU' : (Lw ++ Rw).map base = l ++ [] ++ r) :
    ocomp laws (readerWord laws rd (Lw ++ [b, a] ++ Rw)) (ocast R rfl hU.symm (cupOf laws (Expr.comp
        (Expr.tensor (Expr.tensor (Expr.id l) (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []))
          (Expr.id r)) rest) ℓ)) = 0 ∨
      ocomp laws (readerWord laws rd (Lw ++ [b, a] ++ Rw)) (ocast R rfl hU.symm (cupOf laws (Expr.comp
          (Expr.tensor (Expr.tensor (Expr.id l) (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []))
            (Expr.id r)) rest) ℓ)) =
        ocomp laws (capJ laws rd b a hba Lw Rw)
          (ocomp laws (readerWord laws rd (Lw ++ Rw)) (ocast R rfl hU'.symm (cupOf laws rest ℓ.2.2))) := by
  by_cases hc : R.ConsistentNode laws (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
      (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) rest) ℓ
  · rw [cupOf_cap_of _ rest ℓ hc]
    by_cases hX0 : R.termX laws (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) ℓ.2.1.2.1.2.2 = 0
    · left
      rw [termOf_eq_zero_of_termX _ _ hX0, oadj_zero]
      have h0 : gapIns laws l r (0 : R.OMap [] (R.signature.input k)) = 0 := by
        unfold gapIns
        rw [otensor_zero_right, otensor_zero_left]
      rw [h0, ocomp_zero_left, ocast_zero, ocomp_zero_right]
    · right
      have hin : R.signature.input k = [R.dual (R.capLetterOf k hPk), R.capLetterOf k hPk] :=
        signature_cap_input k (not_lt_coupons_of_isLetterCap hPk) (not_lt_cups_of_isLetterCap hPk)
      have hxa : base a = R.capLetterOf k hPk := by
        have h' := congrArg (fun z : List (Fin R.letters) => z[1]?) (hm.trans hin)
        simpa using h'
      -- the cap at its label is the adjoint of the genuine cup
      have hT : HEq (termOf R laws (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])
          ℓ.2.1.2.1.2.2) (oadj laws (capCup laws b a hba)) := by
        refine (termOf_letterCap_heq k hPk hk hXn _ (hXn _ hX0)).trans ?_
        rw [← hxa]
        exact (oadj_capCup_heq hp b a hba).symm
      have hκ : HEq (oadj laws (termOf R laws (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])
          ℓ.2.1.2.1.2.2)) (capCup laws b a hba) := by
        refine (heq_oadj hm.symm rfl hT).trans ?_
        rw [oadj_oadj laws _ (obimod_capCup (laws := laws) b a hba).1]
      have hM : ocast R hU'.symm hU.symm (midOp laws l (oadj laws (termOf R laws
          (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) ℓ.2.1.2.1.2.2)) r) =
          ocast R (by simp) (by simp) (midOp laws (Lw.map base) (capCup laws b a hba) (Rw.map base)) :=
        ocast_eq_ocast_of_heq _ _ _ _ (heq_midOp hl.symm rfl hm.symm hr.symm hκ)
      rw [gapIns_eq_midOp, ocast_ocomp laws rfl hU'.symm hU.symm, hM, ocomp_assoc,
        ← capJ_eq_readerWord_midOp hrb hra b a hba Lw Rw,
        ocomp_assoc, capJ_readerWord hrb hri b a hba Lw Rw]
  · left
    rw [cupOf_eq_zero _ ℓ hc, ocast_zero, ocomp_zero_right]

end Cup

/-! ### The induction on the cap steps -/

section Core

variable {G' : VGens R} {rd : R.PieceReaders G'.base} {Ch : W.LocalCharts rd}
  (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a))
  (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake)
  (hsplit : W.Split) (hp : R.PivotalBends')
  (hreach : ∀ (a : Fin G'.pieces) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)

include hW hC hRd hrb hri hra snake hsplit hp hreach in
/-- **The placed density of every cap keeps the trace of the cut cup density** (Section 15): for a
natural cap system of letter caps on a word of pieces `U` and an atom `e` at which the cut density `e D` of its cup
state read by the readers has nonzero trace, every cap of the system lies at two positions `i < j` of `U` on pieces
`b a`, the word before `i` reaches from `e` an atom `k` to which the cap returns with a nonzero Gram `a₀`, and every
bimodule state at the positions equal to the transport along `U.take i` of the normalized density of the cap at `k`,
placed with the units elsewhere and cut by `e`, keeps the trace of `e D`. -/
theorem placedMaskTrace_capSystem :
    ∀ {w : List (Fin R.letters)} {cs : Expr R.signature w []}, R.CapsUse R.IsLetterCap cs → R.CapsNatural laws cs →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount cs) (U : List (Fin G'.pieces)) (hU : U.map G'.base = w)
        (e : W.Atom), Matrix.trace (atUnit (R.regAlgebra laws) (ocut R e.1 (cupDensityOn laws rd U hU cs ℓ))) ≠ 0 →
      ∀ (n : ℕ) (x : CapVertex R.signature R.Perms), (capVertices cs ℓ (List.range w.length))[n]? = some x →
        ∃ (i j : ℕ) (b a : Fin G'.pieces) (hba : G'.base a = R.dual (G'.base b)) (k : W.Atom) (a₀ : L.K),
          x.positions = [i, j] ∧ i < j ∧ U[i]? = some b ∧ U[j]? = some a ∧ W.trm rd e (U.take i) = some k ∧
          W.trm rd k [b, a] = some k ∧ a₀ ≠ 0 ∧
          ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
            a₀ • ocut R k.1 (oid laws []) ∧
          ∀ s : R.OMap [] (W.wword ((maskW G' U (maskOf U.length [i, j])).map Ch.ty)), R.OBimod laws s →
            HEq s (W.transportPath Ch (U := []) (U.take i) (W.capDensity Ch b a hba k a₀)) →
            W.placedMaskTrace G' Ch e U (maskOf U.length [i, j]) s (cupDensityOn laws rd U hU cs ℓ) =
              Matrix.trace (atUnit (R.regAlgebra laws) (ocut R e.1 (cupDensityOn laws rd U hU cs ℓ))) := by
  intro w cs hcap
  induction hcap with
  | done =>
    intro _ ℓ _ _ _ _ n x hx
    have e0 : capVertices (Expr.id [] : Expr R.signature [] []) ℓ (List.range ([] : List (Fin R.letters)).length) =
      [] := rfl
    rw [e0] at hx
    simp at hx
  | @cap l r k hk rest hPk hrest ih =>
    intro hnat ℓ U hU e hD n x hx
    have hT := transportFacts_of hW hC hRd hrb hri hra snake
    have hw3 := w3Facts_of hW hC hRd hrb hri hra snake
    have hin : R.signature.input k = [R.dual (R.capLetterOf k hPk), R.capLetterOf k hPk] :=
      signature_cap_input k (not_lt_coupons_of_isLetterCap hPk) (not_lt_cups_of_isLetterCap hPk)
    have hin2 : (R.signature.input k).length = 2 := by rw [hin]; rfl
    -- the pieces of the cap closed first
    have hUw' : U.map G'.base = l ++ ([R.dual (R.capLetterOf k hPk), R.capLetterOf k hPk] ++ r) := by
      rw [hU, hin, List.append_assoc]
    obtain ⟨Lw, U₁, hU1, hl, hU₁⟩ := List.map_eq_append_iff.mp hUw'
    obtain ⟨B, Rw, hU2, hB', hr⟩ := List.map_eq_append_iff.mp hU₁
    obtain ⟨b, B₁, hB1, hbx, hB₁⟩ := List.map_eq_cons_iff.mp hB'
    obtain ⟨a, B₂, hB2, hax, hB₂⟩ := List.map_eq_cons_iff.mp hB₁
    obtain rfl : B₂ = [] := List.map_eq_nil_iff.mp hB₂
    have hUe : U = Lw ++ [b, a] ++ Rw := by rw [hU1, hU2, hB1, hB2, List.append_assoc]
    subst hUe
    have hba : G'.base a = R.dual (G'.base b) := by rw [hbx, hax, hp.1]
    have hm : [b, a].map G'.base = R.signature.input k := by rw [hin]; simp [hbx, hax]
    have hU' : (Lw ++ Rw).map G'.base = l ++ [] ++ r := by simp [hl, hr]
    have hlen : Lw.length = l.length := by rw [← hl, List.length_map]
    have hrest' : IsCapSystem rest := hrest.is_cap_system
    -- the density of the rest
    have hX : ocomp laws (readerWord laws rd (Lw ++ Rw)) (cupDensityOn laws rd (Lw ++ Rw) hU' rest ℓ.2.2) =
        cupDensityOn laws rd (Lw ++ Rw) hU' rest ℓ.2.2 := by
      unfold cupDensityOn
      rw [ocomp_assoc, ocomp_assoc, readerWord_idem_of laws hrb hri]
    rcases readerCup_capStep hrb hri hra hp k hk hPk rest hnat.1.2 ℓ Lw Rw b a hba hl hr hm hU hU' with h0 | hv
    · refine absurd ?_ hD
      unfold cupDensityOn
      rw [h0, ocomp_zero_left, ocut_zero, trace_atUnit_zero]
    have hDX : cupDensityOn laws rd (Lw ++ [b, a] ++ Rw) hU _ ℓ =
        ocomp laws (ocomp laws (capJ laws rd b a hba Lw Rw) (cupDensityOn laws rd (Lw ++ Rw) hU' rest ℓ.2.2))
          (oadj laws (capJ laws rd b a hba Lw Rw)) := by
      unfold cupDensityOn
      rw [hv, oadj_ocomp, oadj_ocomp]
      simp only [ocomp_assoc]
    rw [hDX] at hD ⊢
    have hD0 : ocut R e.1 (ocomp laws (ocomp laws (capJ laws rd b a hba Lw Rw)
        (cupDensityOn laws rd (Lw ++ Rw) hU' rest ℓ.2.2)) (oadj laws (capJ laws rd b a hba Lw Rw))) ≠ 0 :=
      fun h => hD (by rw [h, trace_atUnit_zero])
    obtain ⟨k₀, a₀, hek, hret, ha₀, ha₀c, hgram⟩ :=
      capData_of_ocut hrb hW hRd hsplit hreach b a hba Lw Rw e _ hD0
    have htr := trace_ocut_capJ_conj hrb hri hra b a hba e k₀ Lw Rw hek a₀ hgram _ hX
    have hD' : Matrix.trace (atUnit (R.regAlgebra laws)
        (ocut R e.1 (cupDensityOn laws rd (Lw ++ Rw) hU' rest ℓ.2.2))) ≠ 0 :=
      fun h => hD (by rw [htr, h, mul_zero])
    -- the caps of the step
    obtain ⟨x₀, hcv, hx₀⟩ := capVertices_step_range (G := R.Perms) (readers := R.readerCount) k hk rest hrest' ℓ
    rw [hcv] at hx
    have hULen : (Lw ++ [b, a] ++ Rw).length = Lw.length + 2 + Rw.length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
    have hU'Len : (Lw ++ Rw).length = Lw.length + Rw.length := List.length_append
    cases n with
    | zero =>
      obtain rfl : x₀ = x := Option.some.inj hx
      have hwlen : (l ++ R.signature.input k ++ r).length = Lw.length + 2 + Rw.length := by
        rw [← hU, List.length_map, hULen]
      have htake : (Lw ++ [b, a] ++ Rw).take Lw.length = Lw := by
        rw [List.append_assoc, List.take_left' rfl]
      refine ⟨Lw.length, Lw.length + 1, b, a, hba, k₀, a₀, ?_, by omega, by simp, by simp, by rw [htake]; exact hek,
        hret, ha₀, hgram, fun s _ hs => ?_⟩
      · rw [hx₀, hin2, hwlen, ← hlen]
        exact take_two_drop_range _ _ (by omega)
      · rw [htake] at hs
        exact placedMaskTrace_mid hW hC hRd hrb hri hra snake Lw Rw b a hba e k₀ hek a₀ ha₀ ha₀c hgram _ hX _
          (by rw [hULen]; exact maskOf_adjacent _ _) s hs
    | succ n =>
      rw [List.getElem?_cons_succ, List.getElem?_map] at hx
      obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨i', j', b', a', hba', k', a₀', hpos', hij', hb', ha', hek', hret', ha₀', hgram', htr'⟩ :=
        ih hnat.2 ℓ.2.2 (Lw ++ Rw) hU' e hD' n x' (by simpa using hx')
      have hgi := trm_transportPath_gapTake hrb hW hRd hri hT (Ch := Ch) Lw Rw b a hba e k₀ hek hret a₀ ha₀ hgram i'
      set g : ℕ → ℕ := fun q => if q < Lw.length then q else q + 2 with hg
      have hpos : (CapFold.mapPos (fun q => if q < l.length then q else q + (R.signature.input k).length)
          x').positions = [g i', g j'] := by
        simp only [CapFold.mapPos, hpos', hin2, ← hlen, List.map_cons, List.map_nil, hg]
      refine ⟨g i', g j', b', a', hba', k', a₀', hpos, ?_, ?_, ?_, hgi.1.trans hek', hret', ha₀', hgram',
        fun s hsb hs => ?_⟩
      · simp only [hg]
        split_ifs <;> omega
      · rw [← hb']
        exact getElem?_gap Lw [b, a] Rw i'
      · rw [← ha']
        exact getElem?_gap Lw [b, a] Rw j'
      · -- the mask of the moved positions
        have hmask : maskOf (Lw ++ [b, a] ++ Rw).length [g i', g j'] =
            (maskOf (Lw ++ Rw).length [i', j']).take Lw.length ++ List.replicate 2 false ++
              (maskOf (Lw ++ Rw).length [i', j']).drop Lw.length := by
          rw [hULen, hU'Len]
          exact maskOf_gap Lw.length Rw.length [i', j']
        have hL : ((maskOf (Lw ++ Rw).length [i', j']).take Lw.length).length = Lw.length := by
          simp only [List.length_take, maskOf, List.length_map, List.length_range, List.length_append]
          omega
        have hmw : maskW G' (Lw ++ [b, a] ++ Rw) (maskOf (Lw ++ [b, a] ++ Rw).length [g i', g j']) =
            maskW G' (Lw ++ Rw) (maskOf (Lw ++ Rw).length [i', j']) := by
          rw [hmask]
          refine (maskW_insert G' Lw _ hL [b, a] Rw _).trans ?_
          rw [← maskW_append_eq G' Lw _ hL, List.take_append_drop]
        have hty : W.wword ((maskW G' (Lw ++ [b, a] ++ Rw) (maskOf (Lw ++ [b, a] ++ Rw).length [g i', g j'])).map
            Ch.ty) = W.wword ((maskW G' (Lw ++ Rw) (maskOf (Lw ++ Rw).length [i', j'])).map Ch.ty) := by
          rw [hmw]
        have hz := capDensity_neutral hW hRd hrb hri hra hw3 b' a' hba' k' a₀'
        have htp := hgi.2 hek' (U := []) hz (capDensity_ocut Ch b' a' hba' k' a₀')
        have hs' : HEq (ocast R rfl hty s) (W.transportPath Ch (U := []) ((Lw ++ Rw).take i')
            (W.capDensity Ch b' a' hba' k' a₀')) := (heq_ocast _ _ _).trans (hs.trans (heq_of_eq htp))
        have h1 := htr' (ocast R rfl hty s) (obimod_ocast _ _ hsb) hs'
        rw [placedMaskTrace_ext hW hC hRd hrb hri hra snake Lw Rw b a hba e k₀ hek a₀ hgram _ hX _ _ hL _ _ hmask
          (List.take_append_drop _ _).symm s (ocast R rfl hty s) (heq_ocast _ _ _).symm (obimod_ocast _ _ hsb), h1,
          htr]

end Core

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
