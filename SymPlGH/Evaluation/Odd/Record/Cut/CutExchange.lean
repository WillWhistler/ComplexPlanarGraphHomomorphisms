module

public import SymPlGH.Evaluation.Odd.Record.RouteSwaps
public import SymPlGH.Evaluation.Odd.Record.RouteTransport
public import SymPlGH.Evaluation.Odd.Record.Member.MemberRead
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerAverage
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerAverageFacts

/-!
# The adjacent exchanges are multiplicative and carry the corners

Lemma 15.24 (an adjacent exchange rebrackets with the two adjacent positions as siblings; the exchange
conjugates the class subgroups and intertwines the full projections; the product of `H_T` is composition),
Lemma 15.16 (`ω` is faithful).

The exchange `swapN w j` of the letters at the positions `j, j + 1` of a word acts in the fibre by conjugation of
operator coordinates with the graded exchange of the two positions (`swapN_spec`), a unitary
(`gradedRoute_swapRoute_unitary`). The word product is composition of operators (`opCoords_mul`) and `ω` is
faithful, so:

* `swapN_comp_wordMul` (L5 (i)): **`sw ∘ m_w = m_{w'} ∘ (sw ⊗ sw)`** for the exchanged word `w'`; on elements,
  `sw (x y) = sw(x) sw(y)` for an open-end `x` (`swapN_sMul`).
* `swapN_comp_corner` (L5 (ii)): **the exchange carries the corner of a class map to the corner of the exchanged class
  map**: the graded exchange conjugates each graded place permutation of the class group into the transported one
  (`swap_conj_permOp`), and transport along the exchange of positions is a bijection of the class groups
  (`classEven_permCongr`), so it conjugates the class average into the class average (`swap_conj_classAverageOp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron)
open RecordDatum
open scoped BigOperators Kronecker

namespace VerificationData
open VerShared (RouteValid classAverageOp classPerms exists_opCoords gradedRoute gradedRoute_congr
  gradedRoute_conjTranspose gradedRoute_id gradedRoute_mul letters_of_classEven mem_classPerms opCoords permFun permOp
  permOp_eq_gradedRoute routeValid_id routeValid_permFun routeValid_swap)

/-! ## The positions routed by an exchange -/

/-- **The positions routed by the exchange at `j, j + 1`** of a word: the transposition of the two positions, the
identity when `j + 1` is not a position (as for `swapN`). -/
def swapRoute {α : Type} : List α → ℕ → ℕ → ℕ
  | w, 0 => match w with
    | _ :: _ :: _ => swapFun
    | _ => id
  | [], _ + 1 => id
  | _ :: w, j + 1 => shiftFun (swapRoute w j)

/-- The route swap is an involution. -/
theorem swapRoute_invol {α : Type} : ∀ (w : List α) (j p : ℕ), swapRoute w j (swapRoute w j p) = p
  | _ :: _ :: _, 0, p => by rcases p with _ | _ | p <;> rfl
  | [], 0, _ => rfl
  | [_], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | _ :: _, _ + 1, 0 => rfl
  | _ :: w, j + 1, p + 1 => congrArg (· + 1) (swapRoute_invol w j p)

/-- The route swap of the swapped word. -/
theorem swapRoute_swapAt {α : Type} :
    ∀ (w : List α) (j : ℕ), swapRoute (CombExt.swapAt w j) j = swapRoute w j
  | _ :: _ :: _, 0 => rfl
  | [], 0 => rfl
  | [_], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: w, j + 1 => congrArg shiftFun (swapRoute_swapAt w j)

/-- Swapping twice at `j` gives the word back. -/
theorem swapAt_swapAt {α : Type} : ∀ (w : List α) (j : ℕ), CombExt.swapAt (CombExt.swapAt w j) j = w
  | _ :: _ :: _, 0 => rfl
  | [], 0 => rfl
  | [_], 0 => rfl
  | [], _ + 1 => rfl
  | b :: w, j + 1 => congrArg (b :: ·) (swapAt_swapAt w j)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **The exchange acts in the fibre by the graded exchange of the two positions**: `swapN w j` conjugates operator
coordinates by `gradedRoute w (swapAt w j) (swapRoute w j)`. -/
theorem swapN_spec : ∀ (w : List (Fin V.pieces)) (j : ℕ),
    RouteValid w (CombExt.swapAt w j) (swapRoute w j) ∧ ConjBy (V.swapN w j) (swapRoute w j)
  | x :: y :: Q, 0 => ⟨routeValid_swap x y Q, conjBy_swap x y Q⟩
  | [], 0 => ⟨routeValid_id [] fun _ _ => rfl, conjBy_id [] fun _ _ => rfl⟩
  | [x], 0 => ⟨routeValid_id [x] fun _ _ => rfl, conjBy_id [x] fun _ _ => rfl⟩
  | [], _ + 1 => ⟨routeValid_id [] fun _ _ => rfl, conjBy_id [] fun _ _ => rfl⟩
  | b :: w, j + 1 => ⟨(swapN_spec w j).1.shift b, (swapN_spec w j).2.idTensor b⟩

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (swapAt_swapAt swapRoute swapRoute_invol swapRoute_swapAt)

/-- **The exchange of the positions `j, j + 1` is a valid routing.** -/
theorem routeValid_swapRoute : ∀ (w : List (Fin V.pieces)) (j : ℕ),
    RouteValid w (CombExt.swapAt w j) (swapRoute w j)
  | x :: y :: Q, 0 => routeValid_swap x y Q
  | [], 0 => routeValid_id [] fun _ _ => rfl
  | [x], 0 => routeValid_id [x] fun _ _ => rfl
  | [], _ + 1 => routeValid_id [] fun _ _ => rfl
  | b :: w, j + 1 => (routeValid_swapRoute w j).shift b

/-- **The graded exchange is unitary.** -/
theorem gradedRoute_swapRoute_unitary (w : List (Fin V.pieces)) (j : ℕ) :
    (gradedRoute (V := V) w (CombExt.swapAt w j) (swapRoute w j))ᴴ *
      gradedRoute (V := V) w (CombExt.swapAt w j) (swapRoute w j) = 1 := by
  have hv := routeValid_swapRoute w j
  have hv' : RouteValid (V := V) (CombExt.swapAt w j) w (swapRoute w j) := by
    have h := routeValid_swapRoute (CombExt.swapAt w j) j
    rwa [swapAt_swapAt, swapRoute_swapAt] at h
  rw [gradedRoute_conjTranspose hv hv' (fun p _ => swapRoute_invol w j p) (fun q _ => swapRoute_invol w j q),
    gradedRoute_mul hv hv']
  exact gradedRoute_id w fun p _ => swapRoute_invol w j p

/-! ## (L5 (i)) The exchange is multiplicative -/

/-- Two maps on a doubled word that agree on the tensor products of operator coordinates are equal. -/
theorem siteMatrix_ext_opCoords {w w' : List (Fin V.pieces)}
    {M₁ M₂ : SiteMatrix ℂ (pieceSites V.spin V.parity) (w ++ w) w'}
    (h : ∀ X Y : Matrix (WordIdx V.spin w) (WordIdx V.spin w) ℂ,
      M₁ * siteKron (opCoords w X) (opCoords w Y) = M₂ * siteKron (opCoords w X) (opCoords w Y)) :
    M₁ = M₂ := by
  ext z c
  obtain ⟨X, hX⟩ := exists_opCoords (V := V) (U := w)
    (Matrix.of fun r (_ : Overlap.WordSiteIdx (pieceSites V.spin V.parity) []) =>
      if r = (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) w w c).1 then (1 : ℂ) else 0)
  obtain ⟨Y, hY⟩ := exists_opCoords (V := V) (U := w)
    (Matrix.of fun r (_ : Overlap.WordSiteIdx (pieceSites V.spin V.parity) []) =>
      if r = (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) w w c).2 then (1 : ℂ) else 0)
  have hcol : ∀ M : SiteMatrix ℂ (pieceSites V.spin V.parity) (w ++ w) w',
      (M * siteKron (opCoords w X) (opCoords w Y)) z () = M z c := by
    intro M
    rw [← hX, ← hY, Matrix.mul_apply, Finset.sum_eq_single c]
    · simp [siteKron]
    · intro k _ hk
      have hne : Overlap.siteAppendEquiv (pieceSites V.spin V.parity) w w k ≠
          Overlap.siteAppendEquiv (pieceSites V.spin V.parity) w w c :=
        fun e => hk ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) w w).injective e)
      simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply]
      by_cases h1 : (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) w w k).1 =
          (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) w w c).1
      · have h2 : (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) w w k).2 ≠
            (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) w w c).2 := fun e => hne (Prod.ext h1 e)
        simp [h2]
      · simp [h1]
    · simp
  rw [← hcol M₁, ← hcol M₂, h X Y]

end VerShared

namespace VerificationData
open VerShared (gradedRoute_swapRoute_unitary siteMatrix_ext_opCoords)

open VerShared (RouteValid classAverageOp classPerms exists_opCoords gradedRoute gradedRoute_congr
  gradedRoute_conjTranspose gradedRoute_id gradedRoute_mul letters_of_classEven mem_classPerms opCoords permFun permOp
  permOp_eq_gradedRoute routeValid_id routeValid_permFun routeValid_swap)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **(L5 (i)) The exchange is multiplicative** (Lemma 15.24: the exchange intertwines the products): the
exchange of the letters at the positions `i, i + 1` composed with the word product is the word product of the
exchanged word composed with the tensor square of the exchange. On a word with a dead piece both sides are zero. -/
theorem swapN_comp_wordMul (w : List (Fin V.pieces)) (i : ℕ) :
    (V.swapN w i).comp (NMor.wordMul V w) =
      (NMor.wordMul V (CombExt.swapAt w i)).comp ((V.swapN w i).tensor (V.swapN w i)) := by
  obtain ⟨hv, hc⟩ := swapN_spec (V := V) w i
  by_cases hw : V.LiveWord w
  swap
  · have hw' : ¬ V.LiveWord (CombExt.swapAt w i) := fun h => hw (hv.liveWord_src h)
    exact Subtype.ext ((NMor.eq_zero_of_not_liveWord_tgt _ hw').trans
      (NMor.eq_zero_of_not_liveWord_tgt _ hw').symm)
  have hw' : V.LiveWord (CombExt.swapAt w i) := hv.live_word hw
  have hu := gradedRoute_swapRoute_unitary (V := V.toShared) w i
  apply NMor.ω_injective
  rw [NMor.ω_comp, NMor.ω_comp, NMor.ω_tensor]
  refine siteMatrix_ext_opCoords fun X Y => ?_
  have hk : siteKron (V.swapN w i).ω (V.swapN w i).ω * siteKron (opCoords w X) (opCoords w Y) =
      siteKron ((V.swapN w i).ω * opCoords w X) ((V.swapN w i).ω * opCoords w Y) := by
    unfold siteKron
    rw [Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]
  have hL : (V.swapN w i).ω * (NMor.wordMul V w).ω * siteKron (opCoords w X) (opCoords w Y) =
      opCoords (CombExt.swapAt w i) (gradedRoute w (CombExt.swapAt w i) (swapRoute w i) * (X * Y) *
        (gradedRoute w (CombExt.swapAt w i) (swapRoute w i))ᴴ) := by
    rw [Matrix.mul_assoc, opCoords_mul w hw, hc hw]
  have hR : (NMor.wordMul V (CombExt.swapAt w i)).ω * siteKron (V.swapN w i).ω (V.swapN w i).ω *
      siteKron (opCoords w X) (opCoords w Y) =
      opCoords (CombExt.swapAt w i) (gradedRoute w (CombExt.swapAt w i) (swapRoute w i) * X *
        (gradedRoute w (CombExt.swapAt w i) (swapRoute w i))ᴴ *
        (gradedRoute w (CombExt.swapAt w i) (swapRoute w i) * Y *
          (gradedRoute w (CombExt.swapAt w i) (swapRoute w i))ᴴ)) := by
    rw [Matrix.mul_assoc, hk, hc hw X, hc hw Y, opCoords_mul _ hw']
  rw [hL, hR]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (gradedRoute w (CombExt.swapAt w i) (swapRoute w i))ᴴ, hu, Matrix.one_mul]

/-! ## (L5 (ii)) The exchange carries the corners -/

/-- A transposition of adjacent positions keeps positions in range. -/
theorem swap_lt {J n p : ℕ} (hJ : J + 1 < n) (hp : p < n) : Equiv.swap J (J + 1) p < n := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

/-- Transpositions commute with the successor. -/
theorem swap_succ_succ (a b p : ℕ) : Equiv.swap (a + 1) (b + 1) (p + 1) = Equiv.swap a b p + 1 := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> omega

/-- On a word where both are positions, the exchange routes the positions by the transposition of `j, j + 1`. -/
theorem swapRoute_eq_swap {α : Type} :
    ∀ (w : List α) (j : ℕ), j + 1 < w.length → ∀ p, swapRoute w j p = Equiv.swap j (j + 1) p
  | _ :: _ :: _, 0, _, 0 => by
    show (1 : ℕ) = Equiv.swap 0 1 0
    exact (Equiv.swap_apply_left 0 1).symm
  | _ :: _ :: _, 0, _, 1 => by
    show (0 : ℕ) = Equiv.swap 0 1 1
    exact (Equiv.swap_apply_right 0 1).symm
  | _ :: _ :: _, 0, _, p + 2 => by
    show p + 2 = Equiv.swap 0 1 (p + 2)
    exact (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)).symm
  | [], 0, h, _ => absurd h (by simp)
  | [_], 0, h, _ => absurd h (by simp)
  | [], _ + 1, h, _ => absurd h (by simp)
  | _ :: _, j + 1, _, 0 => by
    show (0 : ℕ) = Equiv.swap (j + 1) (j + 1 + 1) 0
    exact (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)).symm
  | _ :: w, j + 1, h, p + 1 => by
    show swapRoute w j p + 1 = _
    rw [swapRoute_eq_swap w j (by simp at h; omega) p, swap_succ_succ]

/-- **The positions of the exchanged word as positions of the word**: `i ↦ swap j (j + 1) i`. -/
def swapFin {α : Type} (w : List α) (J : ℕ) (hJ : J + 1 < w.length) :
    Fin (CombExt.swapAt w J).length ≃ Fin w.length where
  toFun i := ⟨Equiv.swap J (J + 1) i.val, swap_lt hJ (lt_of_lt_of_eq i.isLt (CombExt.length_swapAt w J))⟩
  invFun k := ⟨Equiv.swap J (J + 1) k.val, lt_of_lt_of_eq (swap_lt hJ k.isLt) (CombExt.length_swapAt w J).symm⟩
  left_inv _ := Fin.ext (Equiv.swap_apply_self _ _ _)
  right_inv _ := Fin.ext (Equiv.swap_apply_self _ _ _)

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (swapFin swapRoute_eq_swap swap_lt)

/-- The letters of the exchanged word. -/
theorem get_swapAt (w : List (Fin V.pieces)) (J : ℕ) (hJ : J + 1 < w.length)
    (i : Fin (CombExt.swapAt w J).length) : (CombExt.swapAt w J).get i = w.get (swapFin w J hJ i) := by
  have h := (routeValid_swapRoute w J).letter i.val i.isLt
  rw [swapRoute_eq_swap w J hJ,
    List.getElem?_eq_getElem (swap_lt hJ (lt_of_lt_of_eq i.isLt (CombExt.length_swapAt w J))),
    List.getElem?_eq_getElem i.isLt] at h
  exact (Option.some.inj h).symm

end VerShared

namespace VerificationData

open VerShared (RouteValid classAverageOp classPerms exists_opCoords gradedRoute gradedRoute_congr
  gradedRoute_conjTranspose gradedRoute_id gradedRoute_mul letters_of_classEven mem_classPerms opCoords permFun permOp
  permOp_eq_gradedRoute routeValid_id routeValid_permFun routeValid_swap)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- The inverse of the permutation `σ` conjugated by `φ` sends `k` to `φ (σ⁻¹ (φ⁻¹ k))`. -/
theorem permCongr_inv_apply {m n : ℕ} (φ : Fin m ≃ Fin n) (σ : Equiv.Perm (Fin m)) (k : Fin n) :
    (φ.permCongr σ)⁻¹ k = φ (σ⁻¹ (φ.symm k)) := by
  rw [Equiv.Perm.inv_eq_iff_eq, Equiv.permCongr_apply]
  simp

/-- **A permutation of the positions transported along a bijection of the positions** is even on the transported
classes when it is even on the classes. -/
theorem classEven_permCongr {m n : ℕ} {C : Type} [DecidableEq C] (φ : Fin m ≃ Fin n) {c₁ : Fin m → C}
    {c₂ : Fin n → C} (hc : ∀ i, c₂ (φ i) = c₁ i) {σ : Equiv.Perm (Fin m)} (hσ : ClassEven c₁ σ) :
    ClassEven c₂ (φ.permCongr σ) := by
  obtain ⟨h1, s1⟩ := hσ
  have hc' : ∀ k, c₂ k = c₁ (φ.symm k) := fun k => by rw [← hc, Equiv.apply_symm_apply]
  have h2 : ∀ k, c₂ (φ.permCongr σ k) = c₂ k := fun k => by
    rw [Equiv.permCongr_apply, hc, hc' k, h1]
  refine ⟨h2, fun c => ?_⟩
  let e : {i // c₁ i = c} ≃ {k // c₂ k = c} := φ.subtypeEquiv fun i => by rw [hc]
  have he : (φ.permCongr σ).subtypePerm (p := fun k => c₂ k = c) (fun k => by rw [h2 k]) =
      e.permCongr (σ.subtypePerm (p := fun i => c₁ i = c) fun i => by rw [h1 i]) := by
    refine Equiv.ext fun x => Subtype.ext ?_
    simp [e, Equiv.permCongr_apply]
  rw [he, Equiv.Perm.sign_permCongr]
  exact s1 c

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (classEven_permCongr permCongr_inv_apply swapAt_swapAt swapFin swapRoute swapRoute_eq_swap
  swapRoute_invol swapRoute_swapAt swap_lt)

/-- **The graded exchange conjugates a graded place permutation into the transported permutation.** -/
theorem swap_conj_permOp (w : List (Fin V.pieces)) (J : ℕ) (hJ : J + 1 < w.length)
    (σ : Equiv.Perm (Fin w.length)) (hσ : ∀ i, w.get (σ⁻¹ i) = w.get i) :
    gradedRoute w (CombExt.swapAt w J) (swapRoute w J) * V.permOp w σ *
        (gradedRoute w (CombExt.swapAt w J) (swapRoute w J))ᴴ =
      V.permOp (CombExt.swapAt w J) ((swapFin w J hJ).symm.permCongr σ) := by
  have hv := routeValid_swapRoute w J
  have hv' : RouteValid (V := V) (CombExt.swapAt w J) w (swapRoute w J) := by
    have h := routeValid_swapRoute (CombExt.swapAt w J) J
    rwa [swapAt_swapAt, swapRoute_swapAt] at h
  have hp := routeValid_permFun (V := V) w σ⁻¹ hσ
  have hσ' : ∀ i, (CombExt.swapAt w J).get (((swapFin w J hJ).symm.permCongr σ)⁻¹ i) =
      (CombExt.swapAt w J).get i := by
    intro i
    rw [get_swapAt (V := V) w J hJ, get_swapAt (V := V) w J hJ, permCongr_inv_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply, hσ]
  have e1 : (fun p => if h : p < w.length then (σ⁻¹ ⟨p, h⟩).val else p) = permFun w σ⁻¹ := rfl
  rw [permOp_eq_gradedRoute w σ hσ, permOp_eq_gradedRoute _ _ hσ', e1,
    gradedRoute_conjTranspose hv hv' (fun p _ => swapRoute_invol w J p) (fun q _ => swapRoute_invol w J q),
    Matrix.mul_assoc, gradedRoute_mul hv' hp, gradedRoute_mul (hv'.comp hp) hv]
  refine gradedRoute_congr _ _ fun p hp' => ?_
  have hsp : Equiv.swap J (J + 1) p < w.length :=
    swap_lt hJ (lt_of_lt_of_eq hp' (CombExt.length_swapAt w J))
  simp only [permFun, swapRoute_eq_swap w J hJ, hsp, hp', ↓reduceDIte]
  rw [permCongr_inv_apply, Equiv.symm_symm]
  rfl

/-- **The graded exchange conjugates the class average into the class average of the exchanged classes.** -/
theorem swap_conj_classAverageOp (w : List (Fin V.pieces)) (J : ℕ) (hJ : J + 1 < w.length) {C : Type}
    [DecidableEq C] (cls : Fin w.length → C) (hcls : ∀ i j, cls i = cls j → w.get i = w.get j)
    (cls' : Fin (CombExt.swapAt w J).length → C) (hcls' : ∀ i, cls' i = cls (swapFin w J hJ i)) :
    gradedRoute w (CombExt.swapAt w J) (swapRoute w J) * V.classAverageOp w cls *
        (gradedRoute w (CombExt.swapAt w J) (swapRoute w J))ᴴ =
      V.classAverageOp (CombExt.swapAt w J) cls' := by
  have hfw : ∀ i, cls' ((swapFin w J hJ).symm i) = cls i := fun i => by
    rw [hcls', Equiv.apply_symm_apply]
  have hbw : ∀ i, cls (swapFin w J hJ i) = cls' i := fun i => (hcls' i).symm
  have hcard : (V.classPerms (CombExt.swapAt w J) cls').card = (V.classPerms w cls).card := by
    refine Finset.card_nbij' (fun σ => (swapFin w J hJ).permCongr σ) (fun σ => (swapFin w J hJ).symm.permCongr σ)
      (fun σ hσ => ?_) (fun σ hσ => ?_) (fun σ _ => ?_) (fun σ _ => ?_)
    · exact (mem_classPerms _ _ _).mpr (classEven_permCongr _ hbw ((mem_classPerms _ _ _).mp hσ))
    · exact (mem_classPerms _ _ _).mpr (classEven_permCongr _ hfw ((mem_classPerms _ _ _).mp hσ))
    · ext k
      simp [Equiv.permCongr_apply]
    · ext k
      simp [Equiv.permCongr_apply]
  unfold classAverageOp
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, hcard]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  refine Finset.sum_nbij' (fun σ => (swapFin w J hJ).symm.permCongr σ) (fun σ => (swapFin w J hJ).permCongr σ)
    (fun σ hσ => ?_) (fun σ hσ => ?_) (fun σ _ => ?_) (fun σ _ => ?_) (fun σ hσ => ?_)
  · exact (mem_classPerms _ _ _).mpr (classEven_permCongr _ hfw ((mem_classPerms _ _ _).mp hσ))
  · exact (mem_classPerms _ _ _).mpr (classEven_permCongr _ hbw ((mem_classPerms _ _ _).mp hσ))
  · ext k
    simp [Equiv.permCongr_apply]
  · ext k
    simp [Equiv.permCongr_apply]
  · exact swap_conj_permOp w J hJ σ (letters_of_classEven w cls hcls ((mem_classPerms _ _ _).mp hσ))

end VerShared

namespace VerificationData
open VerShared (swap_conj_classAverageOp)

open VerShared (RouteValid classAverageOp classPerms exists_opCoords gradedRoute gradedRoute_congr
  gradedRoute_conjTranspose gradedRoute_id gradedRoute_mul letters_of_classEven mem_classPerms opCoords permFun permOp
  permOp_eq_gradedRoute routeValid_id routeValid_permFun routeValid_swap)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **(L5 (ii)) The exchange carries the corner of a class map to the corner of the exchanged class map** (Lemma 15.24:
the exchange conjugates the class subgroups and intertwines the full projections): for corners `D`, `D'` of `w`
and of the exchanged word whose fibre images are the class averages of `cls` and of `cls' = cls ∘ swap`,
`sw ∘ D = D'`. On a word with a dead piece both sides are zero. -/
theorem swapN_comp_corner (w : List (Fin V.pieces)) (J : ℕ) (hJ : J + 1 < w.length) {C : Type}
    [DecidableEq C] (cls : Fin w.length → C) (hcls : ∀ i j, cls i = cls j → w.get i = w.get j)
    (cls' : Fin (CombExt.swapAt w J).length → C) (hcls' : ∀ i, cls' i = cls (swapFin w J hJ i))
    (D : V.NMor [] w) (hD : D.ω = opCoords w (V.classAverageOp w cls))
    (D' : V.NMor [] (CombExt.swapAt w J))
    (hD' : D'.ω = opCoords (CombExt.swapAt w J) (V.classAverageOp (CombExt.swapAt w J) cls')) :
    (V.swapN w J).comp D = D' := by
  have hv := (swapN_spec (V := V) w J).1
  by_cases hw : V.LiveWord w
  swap
  · have hw' : ¬ V.LiveWord (CombExt.swapAt w J) := fun h => hw (hv.liveWord_src h)
    exact Subtype.ext ((NMor.eq_zero_of_not_liveWord_tgt _ hw').trans
      (NMor.eq_zero_of_not_liveWord_tgt _ hw').symm)
  apply NMor.ω_injective
  rw [NMor.ω_comp, hD, hD', (swapN_spec (V := V) w J).2 hw (V.classAverageOp w cls),
    swap_conj_classAverageOp w J hJ cls hcls cls' hcls']

/-- The adjacent exchange composed with the corner. -/
theorem swapN_comp_corner_heq (w : List (Fin V.pieces)) (J : ℕ) (hJ : J + 1 < w.length) {C : Type}
    [DecidableEq C] (cls : Fin w.length → C) (hcls : ∀ i j, cls i = cls j → w.get i = w.get j)
    (cls' : Fin (CombExt.swapAt w J).length → C) (hcls' : ∀ i, cls' i = cls (swapFin w J hJ i))
    (D : V.NMor [] w) (hD : D.ω = opCoords w (V.classAverageOp w cls))
    (D' : V.NMor [] (CombExt.swapAt w J))
    (hD' : D'.ω = opCoords (CombExt.swapAt w J) (V.classAverageOp (CombExt.swapAt w J) cls')) :
    HEq ((V.swapN w J).comp D) D' :=
  heq_of_eq (swapN_comp_corner w J hJ cls hcls cls' hcls' D hD D' hD')

end VerificationData

end SymPlGH.Evaluation.Odd.Record
