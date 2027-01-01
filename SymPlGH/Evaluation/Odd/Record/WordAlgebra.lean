module

public import SymPlGH.Evaluation.Odd.Record.WordOpCoords
public import SymPlGH.Evaluation.Odd.Record.PhaseActionVer

/-!
# The product of the neutral algebra of a word, and the curl and the three-cycle of a letter

Lemma 15.24 (the product of neutral algebras by their supplied crossings in a fixed order convention; the curl
`θ` and the three-cycle state `F₃`) and Lemma 15.17.

At a member `C` of the phase calculation over an abstract action, on words of read pieces:
* `PhaseComp.NMor.ω_moveLeft`: the letter `a` carried left past a word moves the coordinate with the Koszul sign
  (`moveIdx`, `moveExp`);
* `PhaseComp.NMor.ω_wordMul`, `ω_wordMul_eq`: the product of the neutral algebra of a word reads as `mulVal`, the
  word product site matrix `wordMulMat`;
* the coproduct, the positive cup and cap, the curl `θ_a = (I ⊗ ev)(c ⊗ I)(I ⊗ coev)` and the three-cycle state
  `F₃ = (I ⊗ θ ⊗ I)(Δ ⊗ I) Δ η` of a letter algebra (`PhaseComp.NMor.comul`, …, `PhaseComp.NMor.threeCycle`), with
  `ω(θ_a) = (-1)^p` (`ω_curl`), `ω(F₃) = ∑ (-1)^{|j|+|k|} E_{ij} ⊗ E_{jk} ⊗ E_{ki}` (`ω_threeCycle`) and its graded
  reading the three-cycle operator (`gradedReading_threeCycle`).

The verification data is one member (`VerificationData.phaseComp`): its letter carried left and its word product
(`VerificationData.NMor.moveLeft`, `NMor.wordMul`) are those of the member (`NMor.moveLeft_eq`, `NMor.wordMul_eq`), and
their readings are the readings at the member; operator coordinates are multiplicative on words of live pieces
(`opCoords_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj siteSwap siteMul siteUnit WordSiteIdx SiteIdx
  siteParity sgn)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (moveIdx moveExp mulVal wordMulMat siteKron_cons_apply siteKron_two_apply
  siteAppendEquiv_symm_cons siteAppendEquiv_symm_nil moveIdx_append sum_wordSiteIdx_cons sum_wordSiteIdx_nil
  sum_wordSiteIdx_three sum_wordSiteIdx_two)

variable {S : VerShared R laws} {A : PhaseAction S} (C : PhaseComp A)

/-! ## Words of read pieces -/

/-- The empty word is live. -/
theorem liveWord_nil : C.LiveWord [] := fun _ h => absurd h List.not_mem_nil

/-- A word `a :: U` is live exactly when `a` and `U` are. -/
theorem liveWord_cons_iff (a : Fin S.pieces) (U : List (Fin S.pieces)) :
    C.LiveWord (a :: U) ↔ C.Live a ∧ C.LiveWord U := by
  simp [LiveWord]

/-- A one-piece word is live exactly when the piece is. -/
theorem liveWord_singleton_iff (a : Fin S.pieces) : C.LiveWord [a] ↔ C.Live a := by
  simp [LiveWord]

/-- A concatenation is live exactly when both parts are. -/
theorem liveWord_append_iff (U W : List (Fin S.pieces)) : C.LiveWord (U ++ W) ↔ C.LiveWord U ∧ C.LiveWord W := by
  simp only [LiveWord, List.mem_append]
  exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
    fun h p hp => hp.elim (h.1 p) (h.2 p)⟩

variable {C}

/-- Live words are closed under concatenation. -/
theorem LiveWord.append {U W : List (Fin S.pieces)} (hU : C.LiveWord U) (hW : C.LiveWord W) :
    C.LiveWord (U ++ W) :=
  (C.liveWord_append_iff U W).2 ⟨hU, hW⟩

/-- The left part of a live concatenation is live. -/
theorem LiveWord.left {U W : List (Fin S.pieces)} (h : C.LiveWord (U ++ W)) : C.LiveWord U :=
  ((C.liveWord_append_iff U W).1 h).1

/-- The right part of a live concatenation is live. -/
theorem LiveWord.right {U W : List (Fin S.pieces)} (h : C.LiveWord (U ++ W)) : C.LiveWord W :=
  ((C.liveWord_append_iff U W).1 h).2

/-- A word of one read piece is a word of read pieces. -/
theorem liveWord_single {a : Fin S.pieces} (ha : C.Live a) : C.LiveWord [a] := (C.liveWord_singleton_iff a).2 ha

/-! ## The letter carried left and the word product in the fibre -/

/-- The fibre of moving `a` to the left across `b :: U` is the signed indicator of the moved
indices. -/
theorem NMor.ω_moveLeft_cons (a b : Fin S.pieces) (U W : List (Fin S.pieces)) (ha : C.Live a) (hb : C.Live b)
    (hUW : C.LiveWord (U ++ W))
    (IH : ∀ (row : WordSiteIdx (pieceSites S.spin S.parity) (a :: (U ++ W)))
      (col : WordSiteIdx (pieceSites S.spin S.parity) (U ++ a :: W)),
      (NMor.moveLeft C a U W).ω row col =
        if row = moveIdx a U W col then sgn ℂ (moveExp a U W col) else 0)
    (r₁ : SiteIdx (pieceSites S.spin S.parity) a) (r₂ : SiteIdx (pieceSites S.spin S.parity) b)
    (r₃ : WordSiteIdx (pieceSites S.spin S.parity) (U ++ W))
    (c : SiteIdx (pieceSites S.spin S.parity) b)
    (rest : WordSiteIdx (pieceSites S.spin S.parity) (U ++ a :: W)) :
    (NMor.moveLeft C a (b :: U) W).ω (r₁, r₂, r₃) (c, rest) =
      if ((r₁, r₂, r₃) : WordSiteIdx (pieceSites S.spin S.parity) (a :: (b :: U ++ W))) =
          moveIdx a (b :: U) W (c, rest) then
        sgn ℂ (moveExp a (b :: U) W (c, rest)) else 0 := by
  have h : (NMor.moveLeft C a (b :: U) W).ω (r₁, r₂, r₃) (c, rest) =
      ∑ m₁, ∑ m₂, ∑ m₃, (siteSwap (S := pieceSites S.spin S.parity) b a (r₁, (r₂, ())) (m₁, (m₂, ())) *
        (1 : Matrix (WordSiteIdx (pieceSites S.spin S.parity) (U ++ W))
          (WordSiteIdx (pieceSites S.spin S.parity) (U ++ W)) ℂ) r₃ m₃) *
      ((1 : Matrix (WordSiteIdx (pieceSites S.spin S.parity) [b])
          (WordSiteIdx (pieceSites S.spin S.parity) [b]) ℂ) (m₁, ()) (c, ()) *
        (NMor.moveLeft C a U W).ω (m₂, m₃) rest) := by
    simp only [NMor.moveLeft, NMor.ω_comp, NMor.ω_tensor, NMor.ω_id _ hUW, NMor.ω_id _ (liveWord_single hb),
      NMor.ω_symm b a hb ha]
    rw [Matrix.mul_apply]
    refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun m₁ _ => ?_)
    exact (Fintype.sum_prod_type _).trans
      (Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun m₃ _ => rfl)
  rw [h]
  rw [Finset.sum_eq_single c (fun m₁ _ hm => by simp [Matrix.one_apply, hm]) (by simp)]
  rw [Finset.sum_eq_single r₁ (fun m₂ _ hm => by simp [siteSwap, Ne.symm hm]) (by simp)]
  rw [Finset.sum_eq_single r₃ (fun m₃ _ hm => by simp [Ne.symm hm]) (by simp)]
  rw [IH]
  simp only [siteSwap, Matrix.of_apply, Matrix.one_apply, moveIdx, moveExp, sgn_add, true_and,
    ite_true, one_mul, mul_one]
  by_cases h₂ : r₂ = c
  · subst h₂
    by_cases h₁ : (r₁, r₃) = moveIdx a U W rest
    · have e₁ : r₁ = (moveIdx a U W rest).1 := by rw [← h₁]
      have e₃ : r₃ = (moveIdx a U W rest).2 := by rw [← h₁]
      simp only [ite_true, e₁, e₃]
    · simp only [h₁, ite_false, mul_zero]
      split_ifs with e
      · exfalso
        apply h₁
        have e₁ : r₁ = (moveIdx a U W rest).1 := congrArg Prod.fst e
        have e₃ : r₃ = (moveIdx a U W rest).2 := congrArg (fun q => q.2.2) e
        rw [e₁, e₃]
      · rfl
  · simp [h₂]

/-- **The moved letter in the fibre**: on live pieces, `ω(moveLeft)` sends the coordinate `(u, x, w)` to `(x, u, w)`
with the sign `(-1)^{|x| |u|}`. -/
theorem NMor.ω_moveLeft (a : Fin S.pieces) (ha : C.Live a) :
    ∀ (U W : List (Fin S.pieces)), C.LiveWord U → C.LiveWord W →
      ∀ (row : WordSiteIdx (pieceSites S.spin S.parity) (a :: (U ++ W)))
      (col : WordSiteIdx (pieceSites S.spin S.parity) (U ++ a :: W)),
      (NMor.moveLeft C a U W).ω row col =
        if row = moveIdx a U W col then sgn ℂ (moveExp a U W col) else 0
  | [], W, _, hW, row, col => by
    have h : (NMor.moveLeft C a [] W).ω =
        (1 : Matrix (WordSiteIdx (pieceSites S.spin S.parity) (a :: W))
          (WordSiteIdx (pieceSites S.spin S.parity) (a :: W)) ℂ) :=
      NMor.ω_id (a :: W) ((C.liveWord_cons_iff a W).2 ⟨ha, hW⟩)
    rw [h, Matrix.one_apply]
    simp only [moveIdx, moveExp]
    split_ifs <;> simp_all [sgn]
  | b :: U, W, hU, hW, ⟨r₁, r₂, r₃⟩, ⟨c, rest⟩ =>
    NMor.ω_moveLeft_cons a b U W ha ((C.liveWord_cons_iff b U).1 hU).1
      (LiveWord.append ((C.liveWord_cons_iff b U).1 hU).2 hW)
      (NMor.ω_moveLeft a ha U W ((C.liveWord_cons_iff b U).1 hU).2 hW) r₁ r₂ r₃ c rest


/-- If the fibre of the word product of `U` is given by the multiplication values of `U`, the fibre
    of the word product of `a :: U` is given by the multiplication values of `a :: U`. -/
theorem NMor.ω_wordMul_cons (a : Fin S.pieces) (U : List (Fin S.pieces)) (ha : C.Live a) (hU : C.LiveWord U)
    (IH : ∀ z x y : WordSiteIdx (pieceSites S.spin S.parity) U,
      (NMor.wordMul C U).ω z ((Overlap.siteAppendEquiv (pieceSites S.spin S.parity) U U).symm (x, y)) =
        mulVal U z x y)
    (z₁ : SiteIdx (pieceSites S.spin S.parity) a) (zr : WordSiteIdx (pieceSites S.spin S.parity) U)
    (x₁ : SiteIdx (pieceSites S.spin S.parity) a) (xr : WordSiteIdx (pieceSites S.spin S.parity) U)
    (y₁ : SiteIdx (pieceSites S.spin S.parity) a) (yr : WordSiteIdx (pieceSites S.spin S.parity) U) :
    (NMor.wordMul C (a :: U)).ω (z₁, zr)
        ((Overlap.siteAppendEquiv (pieceSites S.spin S.parity) (a :: U) (a :: U)).symm ((x₁, xr), (y₁, yr))) =
      mulVal (a :: U) (z₁, zr) (x₁, xr) (y₁, yr) := by
  rw [siteAppendEquiv_symm_cons]
  obtain ⟨hm₁, hm₂⟩ := moveIdx_append a U U xr y₁ yr
  set rest := (Overlap.siteAppendEquiv (pieceSites S.spin S.parity) U (a :: U)).symm (xr, (y₁, yr))
    with hrest
  have h : (NMor.wordMul C (a :: U)).ω (z₁, zr) (x₁, rest) =
      ∑ m₁, ∑ m₂, ∑ m₃,
        (Overlap.siteMul (S := pieceSites S.spin S.parity) a (z₁, ()) (m₁, (m₂, ())) *
          (NMor.wordMul C U).ω zr m₃) *
        ((1 : Matrix (WordSiteIdx (pieceSites S.spin S.parity) [a])
            (WordSiteIdx (pieceSites S.spin S.parity) [a]) ℂ) (m₁, ()) (x₁, ()) *
          (NMor.moveLeft C a U U).ω (m₂, m₃) rest) := by
    simp only [NMor.wordMul, NMor.ω_comp, NMor.ω_tensor, NMor.ω_id _ (liveWord_single ha), NMor.ω_mul a ha]
    rw [Matrix.mul_apply]
    refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun m₁ _ => ?_)
    exact (Fintype.sum_prod_type _).trans
      (Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun m₃ _ => rfl)
  rw [h]
  rw [Finset.sum_eq_single x₁ (fun m₁ _ hm => by simp [hm]) (by simp)]
  rw [Finset.sum_eq_single y₁ (fun m₂ _ hm => by simp [NMor.ω_moveLeft a ha U U hU hU, hm₁, hm]) (by simp)]
  rw [Finset.sum_eq_single ((Overlap.siteAppendEquiv (pieceSites S.spin S.parity) U U).symm (xr, yr))
    (fun m₃ _ hm => by simp [NMor.ω_moveLeft a ha U U hU hU, hm₁, hm]) (by simp)]
  rw [NMor.ω_moveLeft a ha U U hU hU, hm₁, hm₂, IH]
  simp only [Matrix.one_apply, ite_true, one_mul, mulVal, Overlap.siteMul, Matrix.of_apply]
  have hz : (z₁ = (x₁.1, y₁.2)) ↔ (z₁.1 = x₁.1 ∧ z₁.2 = y₁.2) := Prod.ext_iff
  simp only [hz]
  split_ifs <;> ring

/-- **The word product in the fibre**: on a word of live pieces, `ω(wordMul)` at a split coordinate `(x, y)` is
`mulVal`. -/
theorem NMor.ω_wordMul :
    ∀ (U : List (Fin S.pieces)), C.LiveWord U → ∀ (z x y : WordSiteIdx (pieceSites S.spin S.parity) U),
      (NMor.wordMul C U).ω z ((Overlap.siteAppendEquiv (pieceSites S.spin S.parity) U U).symm (x, y)) =
        mulVal U z x y
  | [], _, z, x, y => by
    have h : (NMor.wordMul C []).ω =
        (1 : Matrix (WordSiteIdx (pieceSites S.spin S.parity) [])
          (WordSiteIdx (pieceSites S.spin S.parity) []) ℂ) := NMor.ω_id [] C.liveWord_nil
    rw [h]
    rfl
  | a :: U, hU, ⟨z₁, zr⟩, ⟨x₁, xr⟩, ⟨y₁, yr⟩ =>
    NMor.ω_wordMul_cons a U ((C.liveWord_cons_iff a U).1 hU).1 ((C.liveWord_cons_iff a U).1 hU).2
      (NMor.ω_wordMul U ((C.liveWord_cons_iff a U).1 hU).2) z₁ zr x₁ xr y₁ yr

/-- **The word product in the fibre is the word product site matrix** on a word of live pieces. -/
theorem NMor.ω_wordMul_eq (U : List (Fin S.pieces)) (hU : C.LiveWord U) : (NMor.wordMul C U).ω = wordMulMat U := by
  ext z c
  obtain ⟨⟨x, y⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites S.spin S.parity) U U).symm.surjective c
  rw [NMor.ω_wordMul U hU]
  simp only [wordMulMat, Matrix.of_apply, Equiv.apply_symm_apply]

/-! ## The curl and the three-cycle of a letter algebra -/

variable (C)

/-- The coproduct `Δ_a = μ_a^*` of a letter algebra. -/
def NMor.comul (a : Fin S.pieces) : C.NMor [a] [a, a] := (NMor.mul C a).adj

/-- The positive cup `Δ_a η_a : 1 → H_a H_a`. -/
def NMor.coev (a : Fin S.pieces) : C.NMor [] [a, a] := (NMor.comul C a).comp (NMor.unit C a)

/-- The positive cap `η_a^* μ_a : H_a H_a → 1`. -/
def NMor.ev (a : Fin S.pieces) : C.NMor [a, a] [] := (NMor.unit C a).adj.comp (NMor.mul C a)

/-- `I ⊗ ev_a : H_a H_a H_a → H_a`. -/
def NMor.idEv (a : Fin S.pieces) : C.NMor [a, a, a] [a] := (NMor.id C [a]).tensor (NMor.ev C a)

/-- `c_{a,a} ⊗ I`. -/
def NMor.symmId (a : Fin S.pieces) : C.NMor [a, a, a] [a, a, a] :=
  (NMor.symm C a a).tensor (NMor.id C [a])

/-- `I ⊗ coev_a : H_a → H_a H_a H_a`. -/
def NMor.idCoev (a : Fin S.pieces) : C.NMor [a] [a, a, a] := (NMor.id C [a]).tensor (NMor.coev C a)

/-- **The curl of a letter algebra** (Lemma 15.24; `θ` is the parity of `H`, the neutral curl):
`(I ⊗ ev)(c ⊗ I)(I ⊗ coev)`. -/
def NMor.curl (a : Fin S.pieces) : C.NMor [a] [a] :=
  ((NMor.idEv C a).comp (NMor.symmId C a)).comp (NMor.idCoev C a)

/-- `Δ_a ⊗ I : H_a H_a → H_a H_a H_a`. -/
def NMor.comulId (a : Fin S.pieces) : C.NMor [a, a] [a, a, a] :=
  (NMor.comul C a).tensor (NMor.id C [a])

/-- `I ⊗ θ_a ⊗ I` on `H_a H_a H_a`. -/
def NMor.idCurlId (a : Fin S.pieces) : C.NMor [a, a, a] [a, a, a] :=
  (NMor.id C [a]).tensor ((NMor.curl C a).tensor (NMor.id C [a]))

/-- **The three-cycle state** (Lemma 15.24): `F₃ = (I ⊗ θ ⊗ I)(Δ ⊗ I) Δ η`, an
actual neutral map `1 → H_a H_a H_a`. -/
def NMor.threeCycle (a : Fin S.pieces) : C.NMor [] [a, a, a] :=
  (NMor.idCurlId C a).comp ((NMor.comulId C a).comp (NMor.coev C a))

variable {C}


/-- `ω(coev_a) = ∑ E_{ab} ⊗ E_{ba}`. -/
theorem NMor.ω_coev (a : Fin S.pieces) (ha : C.Live a) (x y : Overlap.SiteIdx (pieceSites S.spin S.parity) a) :
    (NMor.coev C a).ω (x, (y, ())) () = if x.2 = y.1 ∧ x.1 = y.2 then 1 else 0 := by
  simp only [NMor.coev, NMor.comul, NMor.ω_comp, NMor.ω_adj, NMor.ω_mul a ha, NMor.ω_unit a ha]
  rw [Matrix.mul_apply]
  simp only [siteAdj, siteMul, siteUnit, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Fintype.sum_unique]
  by_cases h1 : x.2 = y.1
  · simp only [h1, true_and, apply_ite (starRingEnd ℂ), map_one, map_zero, ite_mul, one_mul,
      zero_mul, ite_and]
    simp [Finset.sum_ite_eq']
  · simp [h1]

/-- `ω(ev_a)(E_x ⊗ E_y) = tr(E_x E_y)`. -/
theorem NMor.ω_ev (a : Fin S.pieces) (ha : C.Live a) (x y : Overlap.SiteIdx (pieceSites S.spin S.parity) a) :
    (NMor.ev C a).ω () (x, (y, ())) = if x.2 = y.1 ∧ x.1 = y.2 then 1 else 0 := by
  simp only [NMor.ev, NMor.ω_comp, NMor.ω_adj, NMor.ω_mul a ha, NMor.ω_unit a ha]
  rw [Matrix.mul_apply]
  simp only [siteAdj, siteMul, siteUnit, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Fintype.sum_unique]
  by_cases h1 : x.2 = y.1
  · simp only [h1, true_and, apply_ite (starRingEnd ℂ), map_one, map_zero, ite_mul, one_mul,
      zero_mul, ite_and]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  · simp [h1]

/-- The fibre of the identity tensored with the coevaluation is the product of Kronecker deltas. -/
theorem NMor.ω_id_tensor_coev (a : Fin S.pieces) (ha : C.Live a)
    (z y₁ y₂ y₃ : Overlap.SiteIdx (pieceSites S.spin S.parity) a) :
    (NMor.idCoev C a).ω (y₁, (y₂, (y₃, ()))) (z, ()) =
      if y₁ = z then (if y₂.2 = y₃.1 ∧ y₂.1 = y₃.2 then 1 else 0) else 0 := by
  show ((NMor.id C [a]).tensor (NMor.coev C a)).ω _ _ = _
  rw [NMor.ω_tensor, NMor.ω_id [a] (liveWord_single ha)]
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  simp [Overlap.siteAppendEquiv, Matrix.one_apply]
  rw [NMor.ω_coev a ha]

/-- The fibre of the symmetry tensored with the identity swaps the first two sites with the sign of
    their parities and keeps the third. -/
theorem NMor.ω_symm_tensor_id (a : Fin S.pieces) (ha : C.Live a)
    (y₁ y₂ y₃ u₁ u₂ u₃ : Overlap.SiteIdx (pieceSites S.spin S.parity) a) :
    (NMor.symmId C a).ω (y₁, (y₂, (y₃, ()))) (u₁, (u₂, (u₃, ()))) =
      (if y₁ = u₂ ∧ y₂ = u₁ then
        Overlap.sgn ℂ (Overlap.siteParity (pieceSites S.spin S.parity) u₁ *
          Overlap.siteParity (pieceSites S.spin S.parity) u₂) else 0) * (if y₃ = u₃ then 1 else 0) := by
  show ((NMor.symm C a a).tensor (NMor.id C [a])).ω _ _ = _
  rw [NMor.ω_tensor, NMor.ω_id [a] (liveWord_single ha), NMor.ω_symm a a ha ha]
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    siteSwap, Matrix.of_apply]
  simp [Overlap.siteAppendEquiv, Matrix.one_apply]

/-- The fibre of the identity tensored with the evaluation is the product of Kronecker deltas. -/
theorem NMor.ω_id_tensor_ev (a : Fin S.pieces) (ha : C.Live a)
    (w y₁ y₂ y₃ : Overlap.SiteIdx (pieceSites S.spin S.parity) a) :
    (NMor.idEv C a).ω (w, ()) (y₁, (y₂, (y₃, ()))) =
      if w = y₁ then (if y₂.2 = y₃.1 ∧ y₂.1 = y₃.2 then 1 else 0) else 0 := by
  show ((NMor.id C [a]).tensor (NMor.ev C a)).ω _ _ = _
  rw [NMor.ω_tensor, NMor.ω_id [a] (liveWord_single ha)]
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  simp [Overlap.siteAppendEquiv, Matrix.one_apply]
  rw [NMor.ω_ev a ha]

/-- The fibre of the evaluation composite after the symmetry is the parity sign times the pairing
    of the first and third sites, at `w = u₂`. -/
theorem NMor.ω_idEv_mul_symmId (a : Fin S.pieces) (ha : C.Live a)
    (w u₁ u₂ u₃ : Overlap.SiteIdx (pieceSites S.spin S.parity) a) :
    ((NMor.idEv C a).ω * (NMor.symmId C a).ω) (w, ()) (u₁, (u₂, (u₃, ()))) =
      if w = u₂ then
        Overlap.sgn ℂ (Overlap.siteParity (pieceSites S.spin S.parity) u₁ *
          Overlap.siteParity (pieceSites S.spin S.parity) u₂) *
        (if u₁.2 = u₃.1 ∧ u₁.1 = u₃.2 then 1 else 0) else 0 := by
  rw [Matrix.mul_apply, sum_wordSiteIdx_three]
  conv_lhs => enter [2, y₁, 2, y₂, 2, y₃]; rw [NMor.ω_id_tensor_ev a ha, NMor.ω_symm_tensor_id a ha]
  by_cases h : w = u₂
  · subst h
    rw [Finset.sum_eq_single w (fun b _ hb => by simp [Ne.symm hb]) (by simp),
      Finset.sum_eq_single u₁ (fun b _ hb => by simp [hb]) (by simp),
      Finset.sum_eq_single u₃ (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · rw [Finset.sum_eq_single w (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp [h]

/-- **The curl of a live piece is the parity** (Section 15): `ω(θ_a) = (-1)^p`. -/
theorem NMor.ω_curl (a : Fin S.pieces) (ha : C.Live a) :
    (NMor.curl C a).ω = Overlap.parityOp (S := pieceSites S.spin S.parity) [a] := by
  have h : (NMor.curl C a).ω = (NMor.idEv C a).ω * (NMor.symmId C a).ω * (NMor.idCoev C a).ω := by
    simp only [NMor.curl, NMor.ω_comp]
  rw [h]
  ext ⟨w, ⟨⟩⟩ ⟨z, ⟨⟩⟩
  rw [Matrix.mul_apply, sum_wordSiteIdx_three]
  conv_lhs => enter [2, u₁, 2, u₂, 2, u₃]; rw [NMor.ω_idEv_mul_symmId a ha, NMor.ω_id_tensor_coev a ha]
  rw [Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single w (fun b _ hb => by simp [Ne.symm hb]) (by simp),
    Finset.sum_eq_single (z.2, z.1) (fun b _ hb => ?_) (by simp)]
  · have hp : ∀ e : ZMod 2, e * e = e := by decide
    by_cases hwz : w = z
    · subst hwz
      simp [Overlap.parityOp, Overlap.wordParity, hp]
    · have hne : ¬ (w.2 = z.2 ∧ w.1 = z.1) := fun e => hwz (Prod.ext e.2 e.1)
      simp [Overlap.parityOp, hwz, hne]
  · rcases b with ⟨b₁, b₂⟩
    by_cases e : z.2 = b₁ ∧ z.1 = b₂
    · exact absurd (by rw [e.1, e.2]) hb
    · simp [e]

/-- The fibre of the coproduct of a live piece is the indicator that the inner indices agree and
    the outer indices are those of `u`. -/
theorem NMor.ω_comul (a : Fin S.pieces) (ha : C.Live a) (u y₁ y₂ : Overlap.SiteIdx (pieceSites S.spin S.parity) a) :
    (NMor.comul C a).ω (y₁, (y₂, ())) (u, ()) =
      if y₁.2 = y₂.1 ∧ u.1 = y₁.1 ∧ u.2 = y₂.2 then 1 else 0 := by
  simp only [NMor.comul, NMor.ω_adj, NMor.ω_mul a ha]
  simp only [siteAdj, siteMul, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- The fibre of the coproduct tensored with the identity is `1` exactly when the first two output
    sites split the first input site and the third output site is the second input site. -/
theorem NMor.ω_comulId (a : Fin S.pieces) (ha : C.Live a)
    (y₁ y₂ y₃ u₁ u₂ : Overlap.SiteIdx (pieceSites S.spin S.parity) a) :
    (NMor.comulId C a).ω (y₁, (y₂, (y₃, ()))) (u₁, (u₂, ())) =
      (if y₁.2 = y₂.1 ∧ u₁.1 = y₁.1 ∧ u₁.2 = y₂.2 then 1 else 0) * (if y₃ = u₂ then 1 else 0) := by
  show ((NMor.comul C a).tensor (NMor.id C [a])).ω _ _ = _
  rw [NMor.ω_tensor, NMor.ω_id [a] (liveWord_single ha)]
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  simp [Overlap.siteAppendEquiv, Matrix.one_apply]
  rw [NMor.ω_comul a ha]

/-- The fibre of the curl is diagonal, with the parity sign of the middle site. -/
theorem NMor.ω_idCurlId (a : Fin S.pieces) (ha : C.Live a)
    (y₁ y₂ y₃ u₁ u₂ u₃ : Overlap.SiteIdx (pieceSites S.spin S.parity) a) :
    (NMor.idCurlId C a).ω (y₁, (y₂, (y₃, ()))) (u₁, (u₂, (u₃, ()))) =
      if y₁ = u₁ ∧ y₂ = u₂ ∧ y₃ = u₃ then
        Overlap.sgn ℂ (Overlap.siteParity (pieceSites S.spin S.parity) u₂) else 0 := by
  show ((NMor.id C [a]).tensor ((NMor.curl C a).tensor (NMor.id C [a]))).ω _ _ = _
  rw [NMor.ω_tensor, NMor.ω_tensor, NMor.ω_id [a] (liveWord_single ha), NMor.ω_curl a ha]
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  simp only [Overlap.siteAppendEquiv, Overlap.parityOp, Matrix.one_apply, Matrix.diagonal_apply]
  by_cases h₁ : y₁ = u₁ <;> by_cases h₂ : y₂ = u₂ <;> by_cases h₃ : y₃ = u₃ <;>
    simp [h₁, h₂, h₃, Overlap.wordParity]

/-- The fibre of the coproduct after the coevaluation is `1` exactly when the three sites close up
    cyclically, and `0` otherwise. -/
theorem NMor.ω_comulId_mul_coev (a : Fin S.pieces) (ha : C.Live a)
    (u₁ u₂ u₃ : Overlap.SiteIdx (pieceSites S.spin S.parity) a) :
    ((NMor.comulId C a).ω * (NMor.coev C a).ω) (u₁, (u₂, (u₃, ()))) () =
      if u₁.2 = u₂.1 ∧ u₂.2 = u₃.1 ∧ u₃.2 = u₁.1 then 1 else 0 := by
  rw [Matrix.mul_apply, sum_wordSiteIdx_two]
  conv_lhs => enter [2, v₁, 2, v₂]; rw [NMor.ω_comulId a ha, NMor.ω_coev a ha]
  rw [Finset.sum_eq_single (u₁.1, u₂.2) (fun b _ hb => ?_) (by simp),
    Finset.sum_eq_single u₃ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  · simp only [@eq_comm _ u₃.2 u₁.1]
    by_cases h₁ : u₁.2 = u₂.1 <;> by_cases h₂ : u₂.2 = u₃.1 <;> by_cases h₃ : u₁.1 = u₃.2 <;>
      simp [h₁, h₂, h₃]
  · rcases b with ⟨b₁, b₂⟩
    by_cases e : b₁ = u₁.1 ∧ b₂ = u₂.2
    · exact absurd (by rw [e.1, e.2]) hb
    · simp only [mul_ite, mul_one, mul_zero]
      split_ifs <;> simp_all

/-- **The three-cycle state of a live piece** (Lemma 15.24): `ω(F₃) = ∑ (-1)^{|j|+|k|}
E_{ij} ⊗ E_{jk} ⊗ E_{ki}`. -/
theorem NMor.ω_threeCycle (a : Fin S.pieces) (ha : C.Live a)
    (x y z : Overlap.SiteIdx (pieceSites S.spin S.parity) a) :
    (NMor.threeCycle C a).ω (x, (y, (z, ()))) () =
      if x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1 then
        Overlap.sgn ℂ (Overlap.siteParity (pieceSites S.spin S.parity) y) else 0 := by
  have h : (NMor.threeCycle C a).ω =
      (NMor.idCurlId C a).ω * ((NMor.comulId C a).ω * (NMor.coev C a).ω) := by
    simp only [NMor.threeCycle, NMor.ω_comp]
  rw [h, Matrix.mul_apply, sum_wordSiteIdx_three]
  conv_lhs => enter [2, u₁, 2, u₂, 2, u₃]; rw [NMor.ω_idCurlId a ha, NMor.ω_comulId_mul_coev a ha]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp),
    Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp),
    Finset.sum_eq_single z (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- **Operator coordinates are multiplicative at the member**: on a word of read pieces the word product of the
neutral algebra carries the coordinates of `X` and `Y` to those of `X Y` (the product of `H_U` is composition,
Lemma 15.24). -/
theorem opCoords_mul
    (U : List (Fin S.pieces)) (hU : C.LiveWord U) (X Y : Matrix (WordIdx S.spin U) (WordIdx S.spin U) ℂ) :
    (NMor.wordMul C U).ω * siteKron (S.opCoords U X) (S.opCoords U Y) = S.opCoords U (X * Y) := by
  rw [NMor.ω_wordMul_eq U hU]
  exact VerificationData.opCoordsOf_mul U X Y

end PhaseComp

namespace VerificationData
open VerShared (opCoords)

variable (V : VerificationData R laws)

/-- **A letter carried left past a word**: `U a W → a U W`, by the cabled symmetries. -/
def NMor.moveLeft (a : Fin V.pieces) :
    ∀ U W : List (Fin V.pieces), V.NMor (U ++ a :: W) (a :: (U ++ W))
  | [], W => NMor.id V (a :: W)
  | b :: U, W => ((NMor.symm V b a).tensor (NMor.id V (U ++ W))).comp
      ((NMor.id V [b]).tensor (NMor.moveLeft a U W))

/-- **The product of the neutral algebra of a word** `U U → U`: the letters of the second factor are
carried left to their partners and multiplied letter by letter. -/
def NMor.wordMul : ∀ U : List (Fin V.pieces), V.NMor (U ++ U) U
  | [] => NMor.id V []
  | a :: U => ((NMor.mul V a).tensor (NMor.wordMul U)).comp
      ((NMor.id V [a]).tensor (NMor.moveLeft V a U U))


variable {V}

/-- The letter carried left at the verification data is the one at the verification data as a member. -/
theorem NMor.moveLeft_eq (a : Fin V.pieces) :
    ∀ U W : List (Fin V.pieces), PhaseComp.NMor.moveLeft V.phaseComp a U W = NMor.moveLeft V a U W
  | [], _ => rfl
  | b :: U, W => by
    show ((PhaseComp.NMor.symm V.phaseComp b a).tensor (PhaseComp.NMor.id V.phaseComp (U ++ W))).comp
        ((PhaseComp.NMor.id V.phaseComp [b]).tensor (PhaseComp.NMor.moveLeft V.phaseComp a U W)) = _
    rw [NMor.moveLeft_eq a U W]
    rfl

/-- The word product at the verification data is the one at the verification data as a member. -/
theorem NMor.wordMul_eq : ∀ U : List (Fin V.pieces), PhaseComp.NMor.wordMul V.phaseComp U = NMor.wordMul V U
  | [] => rfl
  | a :: U => by
    show ((PhaseComp.NMor.mul V.phaseComp a).tensor (PhaseComp.NMor.wordMul V.phaseComp U)).comp
        ((PhaseComp.NMor.id V.phaseComp [a]).tensor (PhaseComp.NMor.moveLeft V.phaseComp a U U)) = _
    rw [NMor.wordMul_eq U, NMor.moveLeft_eq a U U]
    rfl

/-- **The moved letter in the fibre** at the verification data (`PhaseComp.NMor.ω_moveLeft`). -/
theorem NMor.ω_moveLeft (a : Fin V.pieces) (ha : V.Live a) (U W : List (Fin V.pieces)) (hU : V.LiveWord U)
    (hW : V.LiveWord W) (row : WordSiteIdx (pieceSites V.spin V.parity) (a :: (U ++ W)))
    (col : WordSiteIdx (pieceSites V.spin V.parity) (U ++ a :: W)) :
    (NMor.moveLeft V a U W).ω row col = if row = moveIdx a U W col then sgn ℂ (moveExp a U W col) else 0 := by
  rw [← NMor.moveLeft_eq]
  exact PhaseComp.NMor.ω_moveLeft (C := V.phaseComp) a ha U W hU hW row col

/-- **The word product in the fibre** at the verification data (`PhaseComp.NMor.ω_wordMul`). -/
theorem NMor.ω_wordMul (U : List (Fin V.pieces)) (hU : V.LiveWord U)
    (z x y : WordSiteIdx (pieceSites V.spin V.parity) U) :
    (NMor.wordMul V U).ω z ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U U).symm (x, y)) =
      mulVal U z x y := by
  rw [← NMor.wordMul_eq]
  exact PhaseComp.NMor.ω_wordMul (C := V.phaseComp) U hU z x y

/-- **The word product in the fibre is the word product site matrix** at the verification data. -/
theorem NMor.ω_wordMul_eq (U : List (Fin V.pieces)) (hU : V.LiveWord U) : (NMor.wordMul V U).ω = wordMulMat U := by
  rw [← NMor.wordMul_eq]
  exact PhaseComp.NMor.ω_wordMul_eq (C := V.phaseComp) U hU

variable (V)

/-- The coproduct of a letter algebra at the verification data. -/
abbrev NMor.comul (a : Fin V.pieces) : V.NMor [a] [a, a] := PhaseComp.NMor.comul V.phaseComp a

/-- The positive cup at the verification data. -/
abbrev NMor.coev (a : Fin V.pieces) : V.NMor [] [a, a] := PhaseComp.NMor.coev V.phaseComp a

/-- The positive cap at the verification data. -/
abbrev NMor.ev (a : Fin V.pieces) : V.NMor [a, a] [] := PhaseComp.NMor.ev V.phaseComp a

/-- The curl of a letter algebra at the verification data. -/
abbrev NMor.curl (a : Fin V.pieces) : V.NMor [a] [a] := PhaseComp.NMor.curl V.phaseComp a

/-- The three-cycle state at the verification data. -/
abbrev NMor.threeCycle (a : Fin V.pieces) : V.NMor [] [a, a, a] := PhaseComp.NMor.threeCycle V.phaseComp a

variable {V}

/-- **The curl of a live piece is the parity** at the verification data (`PhaseComp.NMor.ω_curl`). -/
theorem NMor.ω_curl (a : Fin V.pieces) (ha : V.Live a) :
    (NMor.curl V a).ω = Overlap.parityOp (S := pieceSites V.spin V.parity) [a] :=
  PhaseComp.NMor.ω_curl (C := V.phaseComp) a ha

/-- **The three-cycle state of a live piece** at the verification data (`PhaseComp.NMor.ω_threeCycle`). -/
theorem NMor.ω_threeCycle (a : Fin V.pieces) (ha : V.Live a)
    (x y z : Overlap.SiteIdx (pieceSites V.spin V.parity) a) :
    (NMor.threeCycle V a).ω (x, (y, (z, ()))) () =
      if x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1 then
        Overlap.sgn ℂ (Overlap.siteParity (pieceSites V.spin V.parity) y) else 0 :=
  PhaseComp.NMor.ω_threeCycle (C := V.phaseComp) a ha x y z

/-- **Operator coordinates are multiplicative**: on a word of live pieces the word product of the neutral algebra
carries the coordinates of `X` and `Y` to those of `X Y` (`PhaseComp.opCoords_mul`). -/
theorem opCoords_mul (U : List (Fin V.pieces)) (hU : V.LiveWord U)
    (X Y : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ) :
    (NMor.wordMul V U).ω * siteKron (opCoords U X) (opCoords U Y) = opCoords U (X * Y) := by
  rw [← NMor.wordMul_eq]
  exact PhaseComp.opCoords_mul (C := V.phaseComp) U hU X Y

end VerificationData

end SymPlGH.Evaluation.Odd.Record
