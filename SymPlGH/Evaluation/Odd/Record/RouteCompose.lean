module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCycleComb

/-!
# Routings with units on the rest of a word, and their composites at a cut

See Section 15.

A neutral map `ψ : W → U` *acts as the routing `f` with units on `rest`* (`ActsAsRoute ψ rest f`) when `ω(ψ)` sends
the coordinates of an operator `X` of `S_W` to those of `G (X ⊗ 1_rest) G^*`, `G` the graded routing of `W rest` onto
`U` by `f`. Such a map is determined by `rest` and the values of `f` on the positions of `U` (`ActsAsRoute.unique`,
since `ω` is faithful and every coordinate vector is the coordinate vector of an operator).

* `routeUnits_acts`: the canonical routing with units of a selection acts as the selection routing.
* `ActsAsRoute.comp`, `ActsAsRoute.idTensorWord`: composites act as the composite routing (through the tensor product
  of a routing with the identity, `gradedRoute_append'`), and the identity of a word in front shifts the routing.
* `routeUnits_cut`: **the canonical routing with units of `C D` factors at the cut** as the routing of `C W''` (the
  selected letters of `C`, then the selected letters `W''` of `D` passing as wires) followed by `1_C` tensored with
  the routing of `D` from `W''`; the routings agree position by position (`cutRoute_eq`), checked on the inverse
  routing `selInv` through the selected and the other positions of the two parts (`selIdx_val_append`,
  `restIdx_val_append`, `selIdx_val_mid`, `restIdx_val_mid`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix SiteAlphabet siteKron WordSiteIdx siteAppendEquiv sgn)
open RecordDatum
open scoped BigOperators Kronecker

/-- **The interchange law of the tensor product of site matrices** over any field: `(C ⊗ D)(A ⊗ B) = CA ⊗ DB`. -/
theorem siteKron_mul_siteKron_gen {𝕜 : Type} [Field 𝕜] {S : SiteAlphabet} {X Y Z X' Y' Z' : List (Fin S.types)}
    (A : SiteMatrix 𝕜 S X Y) (B : SiteMatrix 𝕜 S X' Y') (C : SiteMatrix 𝕜 S Y Z) (D : SiteMatrix 𝕜 S Y' Z') :
    siteKron C D * siteKron A B = siteKron (C * A) (D * B) := by
  ext z x
  simp only [Matrix.mul_apply]
  change ∑ y, C (siteAppendEquiv S Z Z' z).1 (siteAppendEquiv S Y Y' y).1 *
      D (siteAppendEquiv S Z Z' z).2 (siteAppendEquiv S Y Y' y).2 *
      (A (siteAppendEquiv S Y Y' y).1 (siteAppendEquiv S X X' x).1 *
        B (siteAppendEquiv S Y Y' y).2 (siteAppendEquiv S X X' x).2) =
    (∑ y, C (siteAppendEquiv S Z Z' z).1 y * A y (siteAppendEquiv S X X' x).1) *
      ∑ y', D (siteAppendEquiv S Z Z' z).2 y' * B y' (siteAppendEquiv S X X' x).2
  rw [← (siteAppendEquiv S Y Y').symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [Equiv.apply_symm_apply]
  ring

/-- Casting a site index of `a :: W` keeps the head and casts the tail. -/
theorem cast_cons_wordSiteIdx {S : SiteAlphabet} (a : Fin S.types) {W W' : List (Fin S.types)} (h : W = W')
    (x : WordSiteIdx S (a :: W)) :
    cast (congrArg (WordSiteIdx S) (congrArg (List.cons a) h)) x = (x.1, cast (congrArg (WordSiteIdx S) h) x.2) := by
  subst h
  rfl

/-- The coordinates of `W` read in `W ++ []` split as the coordinates of `W` and the empty coordinate. -/
theorem siteAppendEquiv_nil_cast {S : SiteAlphabet} :
    ∀ (W : List (Fin S.types)) (c : WordSiteIdx S W),
      siteAppendEquiv S W [] (cast (congrArg (WordSiteIdx S) (List.append_nil W).symm) c) = (c, ())
  | [], c => rfl
  | a :: W, c => by
    have h1 := cast_cons_wordSiteIdx a (List.append_nil W).symm c
    have h2 : cast (congrArg (WordSiteIdx S) (List.append_nil (a :: W)).symm) c =
        cast (congrArg (WordSiteIdx S) (congrArg (List.cons a) (List.append_nil W).symm)) c := rfl
    rw [h2, h1]
    have ih := siteAppendEquiv_nil_cast W c.2
    change ((c.1, (siteAppendEquiv S W [] (cast (congrArg (WordSiteIdx S) (List.append_nil W).symm) c.2)).1),
      (siteAppendEquiv S W [] (cast (congrArg (WordSiteIdx S) (List.append_nil W).symm) c.2)).2) = (c, ())
    rw [ih]

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- **An operator of `S_W` tensored with the identity of `S_rest`.** -/
def kronUnit (W rest : List (Fin V.pieces)) (X : Matrix (WordIdx V.spin W) (WordIdx V.spin W) ℂ) :
    Matrix (WordIdx V.spin (W ++ rest)) (WordIdx V.spin (W ++ rest)) ℂ :=
  (Matrix.kroneckerMap (· * ·) X (1 : Matrix (WordIdx V.spin rest) (WordIdx V.spin rest) ℂ)).submatrix
    (appendEquiv V.spin W rest) (appendEquiv V.spin W rest)

end VerShared

namespace VerificationData
open VerShared (kronUnit)

open VerShared (exists_opCoords gradedRoute gradedRoute_congr opCoords)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **A neutral map acting as a routing with units on the rest** (Lemma 15.24: the remaining inputs pass the
earlier letters by their supplied passages): when `W rest` is a word of live pieces, `ω(ψ)` sends the coordinates of
an operator `X` of `S_W` to those of `G (X ⊗ 1_rest) G^*`, `G` the graded routing of `W rest` onto `U` by `f`. -/
def ActsAsRoute {W U : List (Fin V.pieces)} (ψ : V.NMor W U) (rest : List (Fin V.pieces)) (f : ℕ → ℕ) : Prop :=
  V.LiveWord (W ++ rest) → ∀ X : Matrix (WordIdx V.spin W) (WordIdx V.spin W) ℂ,
    ψ.ω * opCoords W X =
      opCoords U (gradedRoute (W ++ rest) U f * kronUnit W rest X * (gradedRoute (W ++ rest) U f)ᴴ)

/-- Acting as a route is preserved by changing the routing function where it is not read. -/
theorem ActsAsRoute.congr {W U rest : List (Fin V.pieces)} {ψ : V.NMor W U} {f f' : ℕ → ℕ}
    (h : ActsAsRoute ψ rest f) (hff : ∀ p < U.length, f p = f' p) : ActsAsRoute ψ rest f' := by
  intro hl X
  rw [h hl X, gradedRoute_congr (W ++ rest) U hff]

/-- **A map acting as a routing with units is determined by the routing** on a word of live pieces (`ω` is
faithful; every coordinate vector is that of an operator). -/
theorem ActsAsRoute.unique {W U rest : List (Fin V.pieces)} {ψ ψ' : V.NMor W U} {f f' : ℕ → ℕ}
    (h : ActsAsRoute ψ rest f) (h' : ActsAsRoute ψ' rest f') (hl : V.LiveWord (W ++ rest))
    (hff : ∀ p < U.length, f p = f' p) : ψ = ψ' := by
  classical
  apply NMor.ω_injective
  ext z c
  obtain ⟨X, hX⟩ := exists_opCoords (V := V.toShared) (U := W)
    (Matrix.of fun (c' : WordSiteIdx (pieceSites V.spin V.parity) W)
      (_ : WordSiteIdx (pieceSites V.spin V.parity) []) => if c' = c then (1 : ℂ) else 0)
  have e : ∀ ψ₀ : V.NMor W U, ψ₀.ω z c = (ψ₀.ω * opCoords W X) z () := by
    intro ψ₀
    rw [← hX, Matrix.mul_apply]
    simp
  rw [e ψ, e ψ', h hl X, h' hl X, gradedRoute_congr (W ++ rest) U hff]

/-- The fibre of a map with its source rewritten along an equality of words. -/
theorem ω_castSrc {W W' U : List (Fin V.pieces)} (h : W = W') (f : V.NMor W' U) :
    (NMor.castSrc V h f).ω =
      f.ω.submatrix id (fun c => cast (congrArg (WordSiteIdx (pieceSites V.spin V.parity)) h) c) := by
  subst h
  rfl

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- Splitting a site index cast to `W ++ []` gives the index and the empty index. -/
theorem siteAppendEquiv_nil_castV (W : List (Fin V.pieces)) (c : WordSiteIdx (pieceSites V.spin V.parity) W) :
    siteAppendEquiv (pieceSites V.spin V.parity) W ([] : List (Fin V.pieces))
      (cast (congrArg (WordSiteIdx (pieceSites V.spin V.parity)) (List.append_nil W).symm) c) = (c, ()) :=
  siteAppendEquiv_nil_cast (S := pieceSites V.spin V.parity) W c

end VerShared

namespace VerificationData
open VerShared (kronUnit restWord routeValid_selRoute selRoute selWord)
open VerShared (RouteValid blockOp conj_shift_apply degAt degAt_append gradedRoute gradedRoute_apply gradedRoute_congr
  gradedRoute_id gradedRoute_mul idxAt idxAt_append opCoords opCoords_cons routeExp siteAppendEquiv_nil_castV
  siteKron_opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **The identity of a word of live pieces tensored with a state, on coordinate vectors**:
`ω(1_W ⊗ u) v = v ⊗ ω(u)`. -/
theorem ω_unitTensor_mul (W : List (Fin V.pieces)) (hW : V.LiveWord W) {rest : List (Fin V.pieces)}
    (u : V.NMor [] rest) (v : SiteMatrix ℂ (pieceSites V.spin V.parity) [] W) :
    (NMor.castSrc V (List.append_nil W).symm ((NMor.id V W).tensor u)).ω * v = siteKron v u.ω := by
  rw [ω_castSrc, NMor.ω_tensor, NMor.ω_id W hW]
  ext z w
  rw [Matrix.mul_apply]
  have hs : ∀ c : WordSiteIdx (pieceSites V.spin V.parity) W,
      (siteKron (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) W W) u.ω).submatrix id
        (fun c => cast (congrArg (WordSiteIdx (pieceSites V.spin V.parity)) (List.append_nil W).symm) c) z c * v c w =
      if (siteAppendEquiv (pieceSites V.spin V.parity) W rest z).1 = c then
        u.ω (siteAppendEquiv (pieceSites V.spin V.parity) W rest z).2 () * v c w else 0 := by
    intro c
    simp only [Matrix.submatrix_apply, id, siteKron, Matrix.kroneckerMap_apply]
    erw [siteAppendEquiv_nil_castV W c]
    by_cases h : (siteAppendEquiv (pieceSites V.spin V.parity) W rest z).1 = c
    · subst h
      rw [ite_eq_left rfl]
      erw [Matrix.one_apply_eq, one_mul]
    · simp only [h, ↓reduceIte, Matrix.one_apply_ne h, zero_mul]
  simp only [hs, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [mul_comm]

/-- **The units of a word read as the identity operator**, on a word of live pieces. -/
theorem ω_unitTensor_opCoords (W rest : List (Fin V.pieces)) (X : Matrix (WordIdx V.spin W) (WordIdx V.spin W) ℂ)
    (hl : V.LiveWord (W ++ rest)) :
    (NMor.castSrc V (List.append_nil W).symm ((NMor.id V W).tensor (NMor.unitWord V rest))).ω * opCoords W X =
      opCoords (W ++ rest) (kronUnit W rest X) := by
  rw [ω_unitTensor_mul W (VerComp.LiveWord.left hl), NMor.ω_unitWord_eq rest (VerComp.LiveWord.right hl),
    siteKron_opCoords W rest X 1 (fun r c h => by
    rw [Matrix.one_apply] at h
    split_ifs at h with hrc
    · rw [hrc]
    · exact absurd rfl h)]
  rfl

/-- **The canonical routing with units exists.** -/
theorem routeUnits_isSome (B : List (Fin V.pieces)) (sel : Fin B.length → Bool) :
    ∃ ψ, routeUnits (V := V) B sel = some ψ := by
  let ord : List ℕ := List.ofFn fun b : Fin B.length => selRoute B sel b
  have hord : ∀ p < B.length, ord.getD p 0 = selRoute B sel p := fun p hp => by
    simp [ord, List.getD_eq_getElem?_getD, hp]
  have hnd : ord.Nodup := List.nodup_ofFn.mpr fun a b h =>
    Fin.ext ((routeValid_selRoute B sel).inj a a.isLt b b.isLt h)
  have hv : RouteValid (selWord B sel ++ restWord B sel) B (fun p => ord.getD p 0) :=
    (routeValid_selRoute B sel).congr fun p hp => (hord p hp).symm
  obtain ⟨φ, hφ⟩ := routeMor_exists (V := V) B (selWord B sel ++ restWord B sel) ord hnd List.length_ofFn hv
  refine ⟨φ.comp (NMor.castSrc V (List.append_nil (selWord B sel)).symm
    ((NMor.id V (selWord B sel)).tensor (NMor.unitWord V (restWord B sel)))), ?_⟩
  simp only [routeUnits]
  erw [hφ]
  rfl

/-- **The canonical routing with units acts as the selection routing** (Section 15). -/
theorem routeUnits_acts (B : List (Fin V.pieces)) (sel : Fin B.length → Bool) (ψ : V.NMor (selWord B sel) B)
    (hψ : routeUnits B sel = some ψ) : ActsAsRoute ψ (restWord B sel) (selRoute B sel) := by
  simp only [routeUnits, Option.map_eq_some_iff] at hψ
  obtain ⟨φ, hφ, rfl⟩ := hψ
  have hnd : (List.ofFn fun b : Fin B.length => selRoute B sel b).Nodup := List.nodup_ofFn.mpr fun a b h =>
    Fin.ext ((routeValid_selRoute B sel).inj a a.isLt b b.isLt h)
  obtain ⟨-, -, hc, -⟩ := routeMor_spec B (selWord B sel ++ restWord B sel) _ φ hnd hφ
  have hc' : ConjBy φ (selRoute B sel) := hc.congr fun p hp => by
    simp [List.getD_eq_getElem?_getD, hp]
  intro hl X
  rw [NMor.ω_comp, Matrix.mul_assoc, ω_unitTensor_opCoords _ _ X hl, hc' hl (kronUnit _ _ X)]

/-! ## Tensor products of operators between words, and routings on concatenations -/

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (appendFun iteFalse)

/-- **The tensor product of two operators between words**, on the coordinates of the concatenations. -/
def kronW {P Q P' Q' : List (Fin V.pieces)} (A : Matrix (WordIdx V.spin P) (WordIdx V.spin Q) ℂ)
    (B : Matrix (WordIdx V.spin P') (WordIdx V.spin Q') ℂ) :
    Matrix (WordIdx V.spin (P ++ P')) (WordIdx V.spin (Q ++ Q')) ℂ :=
  (Matrix.kroneckerMap (· * ·) A B).submatrix (appendEquiv V.spin P P') (appendEquiv V.spin Q Q')

/-- The Kronecker product with the unit is the word Kronecker product with the identity. -/
theorem kronUnit_eq_kronW (W rest : List (Fin V.pieces)) (X : Matrix (WordIdx V.spin W) (WordIdx V.spin W) ℂ) :
    kronUnit W rest X = kronW X (1 : Matrix (WordIdx V.spin rest) (WordIdx V.spin rest) ℂ) := rfl

/-- Word Kronecker products are multiplicative. -/
theorem kronW_mul {P Q T P' Q' T' : List (Fin V.pieces)} (A : Matrix (WordIdx V.spin P) (WordIdx V.spin Q) ℂ)
    (B : Matrix (WordIdx V.spin P') (WordIdx V.spin Q') ℂ) (C : Matrix (WordIdx V.spin Q) (WordIdx V.spin T) ℂ)
    (D : Matrix (WordIdx V.spin Q') (WordIdx V.spin T') ℂ) :
    kronW A B * kronW C D = kronW (A * C) (B * D) := by
  unfold kronW
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

/-- The conjugate transpose of a word Kronecker product is the product of the conjugate transposes.
-/
theorem kronW_conjTranspose {P Q P' Q' : List (Fin V.pieces)} (A : Matrix (WordIdx V.spin P) (WordIdx V.spin Q) ℂ)
    (B : Matrix (WordIdx V.spin P') (WordIdx V.spin Q') ℂ) : (kronW A B)ᴴ = kronW Aᴴ Bᴴ := by
  unfold kronW
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]

/-- The Koszul exponent of a routing acting separately on two parts, the first between words of equal length. -/
theorem routeExp_append' {W U : List (Fin V.pieces)} (U' : List (Fin V.pieces)) {f g : ℕ → ℕ}
    (hf : RouteValid W U f) (y₁ : WordIdx V.spin U) (y₂ : WordIdx V.spin U') :
    routeExp (U ++ U') (appendFun U.length f g) ((appendEquiv V.spin U U').symm (y₁, y₂)) =
      routeExp U f y₁ + routeExp U' g y₂ := by
  have hl := hf.len
  unfold routeExp
  rw [List.length_append, Finset.sum_range_add]
  have e1 : ∀ p ∈ Finset.range U.length,
      (∑ p' ∈ Finset.range (U.length + U'.length),
        if p < p' ∧ appendFun U.length f g p' < appendFun U.length f g p then
          degAt ((appendEquiv V.spin U U').symm (y₁, y₂)) p *
            degAt ((appendEquiv V.spin U U').symm (y₁, y₂)) p' else 0) =
      ∑ p' ∈ Finset.range U.length, if p < p' ∧ f p' < f p then degAt y₁ p * degAt y₁ p' else 0 := by
    intro p hp
    rw [Finset.mem_range] at hp
    rw [Finset.sum_range_add]
    have hz : ∑ x ∈ Finset.range U'.length,
        (if p < U.length + x ∧ appendFun U.length f g (U.length + x) < appendFun U.length f g p then
          degAt ((appendEquiv V.spin U U').symm (y₁, y₂)) p *
            degAt ((appendEquiv V.spin U U').symm (y₁, y₂)) (U.length + x) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have := hf.lt p hp
      rw [iteFalse]
      simp only [appendFun, hp, ite_true, show ¬ (U.length + x < U.length) by omega, ite_false]
      omega
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun p' hp' => ?_
    rw [Finset.mem_range] at hp'
    simp only [appendFun, hp, hp', ite_true, degAt_append]
  have e2 : ∀ x ∈ Finset.range U'.length,
      (∑ p' ∈ Finset.range (U.length + U'.length),
        if U.length + x < p' ∧ appendFun U.length f g p' < appendFun U.length f g (U.length + x) then
          degAt ((appendEquiv V.spin U U').symm (y₁, y₂)) (U.length + x) *
            degAt ((appendEquiv V.spin U U').symm (y₁, y₂)) p' else 0) =
      ∑ x' ∈ Finset.range U'.length, if x < x' ∧ g x' < g x then degAt y₂ x * degAt y₂ x' else 0 := by
    intro x _
    rw [Finset.sum_range_add]
    have hz : ∑ p' ∈ Finset.range U.length,
        (if U.length + x < p' ∧ appendFun U.length f g p' < appendFun U.length f g (U.length + x) then
          degAt ((appendEquiv V.spin U U').symm (y₁, y₂)) (U.length + x) *
            degAt ((appendEquiv V.spin U U').symm (y₁, y₂)) p' else 0) = 0 := by
      refine Finset.sum_eq_zero fun p' hp' => ?_
      rw [Finset.mem_range] at hp'
      rw [iteFalse]
      omega
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun x' _ => ?_
    simp only [appendFun, show ¬ (U.length + x < U.length) by omega,
      show ¬ (U.length + x' < U.length) by omega, ite_false, degAt_append, Nat.add_sub_cancel_left,
      Nat.add_lt_add_iff_left]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]

/-- **A routing acting separately on two parts is the tensor product of the two routings**, the first between words
of equal length. -/
theorem gradedRoute_append' {W U : List (Fin V.pieces)} (W' U' : List (Fin V.pieces)) {f g : ℕ → ℕ}
    (hf : RouteValid W U f) :
    gradedRoute (W ++ W') (U ++ U') (appendFun U.length f g) =
      kronW (gradedRoute W U f) (gradedRoute W' U' g) := by
  have hl := hf.len
  ext y x
  obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (appendEquiv V.spin U U').symm.surjective y
  obtain ⟨⟨x₁, x₂⟩, rfl⟩ := (appendEquiv V.spin W W').symm.surjective x
  simp only [kronW, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply,
    gradedRoute_apply, routeExp_append' U' hf y₁ y₂, sgn_add]
  have hcond : (∀ p < (U ++ U').length, idxAt ((appendEquiv V.spin U U').symm (y₁, y₂)) p =
      idxAt ((appendEquiv V.spin W W').symm (x₁, x₂)) (appendFun U.length f g p)) ↔
      (∀ p < U.length, idxAt y₁ p = idxAt x₁ (f p)) ∧ (∀ p < U'.length, idxAt y₂ p = idxAt x₂ (g p)) := by
    constructor
    · intro h
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · have := h p (by simp; omega)
        simpa [idxAt_append, appendFun, hp, hf.lt p hp] using this
      · have := h (U.length + p) (by simp; omega)
        simpa [idxAt_append, appendFun, hl] using this
    · rintro ⟨h₁, h₂⟩ p hp
      simp only [List.length_append] at hp
      by_cases hpA : p < U.length
      · simp [idxAt_append, appendFun, hpA, hf.lt p hpA, h₁ p hpA]
      · simp only [idxAt_append, appendFun, hpA, ite_false, hl, show ¬ (U.length + g (p - U.length) < U.length)
          by omega, Nat.add_sub_cancel_left]
        exact h₂ _ (by omega)
  simp only [hcond]
  by_cases h₁ : ∀ p < U.length, idxAt y₁ p = idxAt x₁ (f p) <;>
    by_cases h₂ : ∀ p < U'.length, idxAt y₂ p = idxAt x₂ (g p) <;> split_ifs <;> simp_all

/-- A routing on the first part of a word between words of equal length, the identity on the rest. -/
theorem routeValid_appendFun' {W U : List (Fin V.pieces)} (C : List (Fin V.pieces)) {f : ℕ → ℕ}
    (hf : RouteValid W U f) : RouteValid (W ++ C) (U ++ C) (appendFun U.length f (fun q => q)) where
  len := by simp [hf.len]
  lt p hp := by
    have hl := hf.len
    have hp' : p < U.length + C.length := by simpa using hp
    by_cases h : p < U.length
    · have := hf.lt p h
      simp only [appendFun, h, ite_true, List.length_append]
      omega
    · simp only [appendFun, h, ite_false, List.length_append]
      omega
  inj p hp p' hp' e := by
    have hl := hf.len
    by_cases h : p < U.length <;> by_cases h' : p' < U.length
    · simp only [appendFun, h, h', ite_true] at e
      exact hf.inj p h p' h' e
    · have := hf.lt p h
      simp only [appendFun, h, h', ite_true, ite_false] at e
      omega
    · have := hf.lt p' h'
      simp only [appendFun, h, h', ite_true, ite_false] at e
      omega
    · simp only [appendFun, h, h', ite_false] at e
      omega
  letter p hp := by
    have hl := hf.len
    by_cases h : p < U.length
    · simp only [appendFun, h, ite_true]
      rw [List.getElem?_append_left (hf.lt p h), List.getElem?_append_left h, hf.letter p h]
    · simp only [appendFun, h, ite_false]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      congr 1
      omega

/-- A graded routing with its source word rewritten along an equality of words. -/
theorem gradedRoute_castSrc {A A' U : List (Fin V.pieces)} (h : A = A') (f : ℕ → ℕ) :
    gradedRoute A U f = (gradedRoute A' U f).submatrix id (Equiv.cast (congrArg (WordIdx V.spin) h)) := by
  subst h
  rfl

/-- **The units on two words are the units on their concatenation**, along the reassociation of the coordinates. -/
theorem kronUnit_assoc (W r₁ r₂ : List (Fin V.pieces)) (X : Matrix (WordIdx V.spin W) (WordIdx V.spin W) ℂ) :
    kronUnit (W ++ r₁) r₂ (kronUnit W r₁ X) =
      (kronUnit W (r₁ ++ r₂) X).submatrix (Equiv.cast (congrArg (WordIdx V.spin) (List.append_assoc W r₁ r₂)))
        (Equiv.cast (congrArg (WordIdx V.spin) (List.append_assoc W r₁ r₂))) := by
  ext a b
  obtain ⟨⟨a', a₃⟩, rfl⟩ := (appendEquiv V.spin (W ++ r₁) r₂).symm.surjective a
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := (appendEquiv V.spin W r₁).symm.surjective a'
  obtain ⟨⟨b', b₃⟩, rfl⟩ := (appendEquiv V.spin (W ++ r₁) r₂).symm.surjective b
  obtain ⟨⟨b₁, b₂⟩, rfl⟩ := (appendEquiv V.spin W r₁).symm.surjective b'
  simp only [kronUnit, Matrix.submatrix_apply, Equiv.cast_apply, RecordDatum.cast_assoc_back,
    Equiv.apply_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq,
    EmbeddingLike.apply_eq_iff_eq]
  by_cases h2 : a₂ = b₂ <;> by_cases h3 : a₃ = b₃ <;> simp [h2, h3]

/-- **A conjugation by a routing does not see the bracketing of the source word.** -/
theorem conj_kronUnit_assoc (W r₁ r₂ U : List (Fin V.pieces)) (f : ℕ → ℕ)
    (X : Matrix (WordIdx V.spin W) (WordIdx V.spin W) ℂ) :
    gradedRoute ((W ++ r₁) ++ r₂) U f * kronUnit (W ++ r₁) r₂ (kronUnit W r₁ X) *
        (gradedRoute ((W ++ r₁) ++ r₂) U f)ᴴ =
      gradedRoute (W ++ (r₁ ++ r₂)) U f * kronUnit W (r₁ ++ r₂) X * (gradedRoute (W ++ (r₁ ++ r₂)) U f)ᴴ := by
  rw [gradedRoute_castSrc (List.append_assoc W r₁ r₂), kronUnit_assoc, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

end VerShared

namespace VerificationData
open VerShared (conj_kronUnit_assoc gradedRoute_append' kronUnit kronUnit_eq_kronW kronW kronW_conjTranspose kronW_mul
  routeValid_appendFun')

open VerShared (RouteValid blockOp conj_shift_apply degAt degAt_append gradedRoute gradedRoute_apply gradedRoute_congr
  gradedRoute_id gradedRoute_mul idxAt idxAt_append opCoords opCoords_cons routeExp siteAppendEquiv_nil_castV
  siteKron_opCoords)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **Composites of maps acting as routings act as the composite routing** (Section 15). -/
theorem ActsAsRoute.comp {W M U r₁ r₂ : List (Fin V.pieces)} {ψ₁ : V.NMor W M} {ψ₂ : V.NMor M U}
    {f₁ f₂ : ℕ → ℕ} (hv₁ : RouteValid (W ++ r₁) M f₁) (hv₂ : RouteValid (M ++ r₂) U f₂)
    (h₁ : ActsAsRoute ψ₁ r₁ f₁) (h₂ : ActsAsRoute ψ₂ r₂ f₂) :
    ActsAsRoute (ψ₂.comp ψ₁) (r₁ ++ r₂) (fun p => appendFun M.length f₁ (fun q => q) (f₂ p)) := by
  intro hl X
  have hl₁ : V.LiveWord (W ++ r₁) := fun p hp => hl p (by
    simp only [List.mem_append] at hp ⊢
    tauto)
  have hr₂ : V.LiveWord r₂ := fun p hp => hl p (by simp [hp])
  rw [NMor.ω_comp, Matrix.mul_assoc, h₁ hl₁ X, h₂ (VerComp.LiveWord.append (hv₁.live_word hl₁) hr₂)]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have hG₁ : kronW (gradedRoute (W ++ r₁) M f₁) (1 : Matrix (WordIdx V.spin r₂) (WordIdx V.spin r₂) ℂ) =
      gradedRoute ((W ++ r₁) ++ r₂) (M ++ r₂) (appendFun M.length f₁ (fun q => q)) := by
    rw [gradedRoute_append' r₂ r₂ hv₁, gradedRoute_id r₂ (f := fun q => q) (fun _ _ => rfl)]
  have hk : kronUnit M r₂ (gradedRoute (W ++ r₁) M f₁ * kronUnit W r₁ X * (gradedRoute (W ++ r₁) M f₁)ᴴ) =
      gradedRoute ((W ++ r₁) ++ r₂) (M ++ r₂) (appendFun M.length f₁ (fun q => q)) *
        kronUnit (W ++ r₁) r₂ (kronUnit W r₁ X) *
        (gradedRoute ((W ++ r₁) ++ r₂) (M ++ r₂) (appendFun M.length f₁ (fun q => q)))ᴴ := by
    rw [← hG₁, kronW_conjTranspose, Matrix.conjTranspose_one, kronUnit_eq_kronW, kronUnit_eq_kronW,
      kronUnit_eq_kronW, kronW_mul, kronW_mul, Matrix.mul_one, Matrix.mul_one]
  have hv₁' := routeValid_appendFun' r₂ hv₁
  rw [hk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, gradedRoute_mul hv₁' hv₂, Matrix.mul_assoc,
    ← Matrix.conjTranspose_mul, gradedRoute_mul hv₁' hv₂, conj_kronUnit_assoc]

/-- Acting as a route is preserved by casting the source. -/
theorem ActsAsRoute.castSrc {W W' U rest : List (Fin V.pieces)} (h : W = W') {ψ : V.NMor W' U} {f : ℕ → ℕ}
    (hψ : ActsAsRoute ψ rest f) : ActsAsRoute (NMor.castSrc V h ψ) rest f := by
  subst h
  exact hψ

/-- **Determination along an equality of the rests.** -/
theorem ActsAsRoute.unique' {W U rest rest' : List (Fin V.pieces)} {ψ ψ' : V.NMor W U} {f f' : ℕ → ℕ}
    (h : ActsAsRoute ψ rest f) (h' : ActsAsRoute ψ' rest' f') (hr : rest = rest') (hl : V.LiveWord (W ++ rest))
    (hff : ∀ p < U.length, f p = f' p) : ψ = ψ' := by
  subst hr
  exact h.unique h' hl hff

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- The block operator of a Kronecker product with the unit is the Kronecker product of the block
operator. -/
theorem blockOp_kronUnit (u : Fin V.pieces) (W rest : List (Fin V.pieces))
    (X : Matrix (WordIdx V.spin ([u] ++ W)) (WordIdx V.spin ([u] ++ W)) ℂ) (a b : Fin (V.spin u)) :
    blockOp (W := W ++ rest) (kronUnit ([u] ++ W) rest X) a b = kronUnit W rest (blockOp X a b) := by
  ext r c
  rfl

end VerShared

namespace VerificationData
open VerShared (blockOp_kronUnit kronUnit)

open VerShared (RouteValid blockOp conj_shift_apply degAt degAt_append gradedRoute gradedRoute_apply gradedRoute_congr
  gradedRoute_id gradedRoute_mul idxAt idxAt_append opCoords opCoords_cons routeExp siteAppendEquiv_nil_castV
  siteKron_opCoords)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **A map acting as a routing, tensored with the identity of a letter in front.** -/
theorem ActsAsRoute.idTensor (u : Fin V.pieces) {W U rest : List (Fin V.pieces)} {ψ : V.NMor W U} {f : ℕ → ℕ}
    (hc : ActsAsRoute ψ rest f) : ActsAsRoute ((NMor.id V [u]).tensor ψ) rest (shiftFun f) := by
  intro hl X
  have hu : V.Live u := hl u (by simp)
  have hWr : V.LiveWord (W ++ rest) := fun p hp => hl p (by
    simp only [List.mem_append, List.mem_singleton] at hp ⊢
    tauto)
  have key : ∀ (z₁ : Overlap.SiteIdx (pieceSites V.spin V.parity) u)
      (zr : WordSiteIdx (pieceSites V.spin V.parity) U)
      (u₀ : WordSiteIdx (pieceSites V.spin V.parity) []),
      (((NMor.id V [u]).tensor ψ).ω * opCoords ([u] ++ W) X)
          ((z₁, zr) : WordSiteIdx (pieceSites V.spin V.parity) ([u] ++ U)) u₀ =
        opCoords ([u] ++ U) (gradedRoute (([u] ++ W) ++ rest) ([u] ++ U) (shiftFun f) *
          kronUnit ([u] ++ W) rest X * (gradedRoute (([u] ++ W) ++ rest) ([u] ++ U) (shiftFun f))ᴴ) (z₁, zr) u₀ := by
    intro z₁ zr u₀
    have hL : (((NMor.id V [u]).tensor ψ).ω * opCoords ([u] ++ W) X)
        ((z₁, zr) : WordSiteIdx (pieceSites V.spin V.parity) ([u] ++ U)) u₀ =
        sgn ℂ (V.parity u z₁.2.val * Overlap.wordParity (pieceSites V.spin V.parity) zr) *
          (ψ.ω * opCoords W (blockOp X z₁.1 z₁.2)) zr () := by
      rw [Matrix.mul_apply, NMor.ω_tensor, NMor.ω_id [u] (liveWord_single hu)]
      refine (Fintype.sum_prod_type _).trans ?_
      rw [Finset.sum_eq_single z₁]
      · rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun cr _ => ?_
        rw [siteKron_cons_apply, Matrix.one_apply_eq, one_mul, opCoords_cons, ← mul_assoc,
          NMor.ω_even_entry, mul_assoc]
      · intro c₁ _ hc₁
        refine Finset.sum_eq_zero fun cr _ => ?_
        rw [siteKron_cons_apply, Matrix.one_apply_ne (fun e => hc₁ (congrArg Prod.fst e).symm),
          zero_mul, zero_mul]
      · simp
    have hR : opCoords ([u] ++ U) (gradedRoute (([u] ++ W) ++ rest) ([u] ++ U) (shiftFun f) *
          kronUnit ([u] ++ W) rest X * (gradedRoute (([u] ++ W) ++ rest) ([u] ++ U) (shiftFun f))ᴴ)
          ((z₁, zr) : WordSiteIdx (pieceSites V.spin V.parity) ([u] ++ U)) u₀ =
        sgn ℂ (V.parity u z₁.2.val * Overlap.wordParity (pieceSites V.spin V.parity) zr) *
          opCoords U (gradedRoute (W ++ rest) U f * kronUnit W rest (blockOp X z₁.1 z₁.2) *
            (gradedRoute (W ++ rest) U f)ᴴ) zr () := by
      rw [opCoords_cons]
      congr 2
      ext r c
      rw [← blockOp_kronUnit u W rest X z₁.1 z₁.2]
      exact conj_shift_apply u (W ++ rest) U f (kronUnit ([u] ++ W) rest X) z₁.1 z₁.2 r c
    exact hL.trans ((congrArg _ (congrFun (congrFun (hc hWr _) zr) ())).trans hR.symm)
  ext z u₀
  exact key z.1 z.2 u₀

/-- **A map acting as a routing, tensored with the identity of a word in front.** -/
theorem ActsAsRoute.idTensorWord : ∀ (A : List (Fin V.pieces)) {W U rest : List (Fin V.pieces)} {ψ : V.NMor W U}
    {f : ℕ → ℕ}, ActsAsRoute ψ rest f →
      ActsAsRoute ((NMor.id V A).tensor ψ) rest (appendFun A.length (fun p => p) f)
  | [], W, U, rest, ψ, f, hc => by
    have hfun : ∀ p, appendFun ([] : List (Fin V.pieces)).length (fun p => p) f p = f p := fun p => by
      simp [appendFun]
    intro hl X
    have h := hc hl X
    rw [NMor.ω_id_nil_tensor, gradedRoute_congr (([] ++ W) ++ rest) ([] ++ U) (fun p _ => hfun p)]
    exact h
  | u :: A, W, U, rest, ψ, f, hc => by
    have hc' := ActsAsRoute.idTensorWord A hc
    have hfun : ∀ p, shiftFun (appendFun A.length (fun p => p) f) p =
        appendFun (u :: A).length (fun p => p) f p := fun p => by
      rcases p with _ | p
      · simp [shiftFun, appendFun]
      · simp only [shiftFun, appendFun, List.length_cons, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
        split_ifs <;> omega
    intro hl X
    have h := ((hc'.idTensor u).congr (fun p _ => hfun p)) hl X
    rw [NMor.ω_id_cons_tensor]
    exact h

/-! ## Selections on a concatenation -/

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- A position of the first part of a concatenation. -/
def inlPos (C D : List (Fin V.pieces)) (i : Fin C.length) : Fin (C ++ D).length :=
  ⟨i.val, by rw [List.length_append]; omega⟩

/-- A position of the second part of a concatenation. -/
def inrPos (C D : List (Fin V.pieces)) (j : Fin D.length) : Fin (C ++ D).length :=
  ⟨C.length + j.val, by rw [List.length_append]; omega⟩

/-- The selection restricted to the first part. -/
def selLt (C D : List (Fin V.pieces)) (sel : Fin (C ++ D).length → Bool) : Fin C.length → Bool :=
  fun i => sel (inlPos C D i)

/-- The selection restricted to the second part. -/
def selRt (C D : List (Fin V.pieces)) (sel : Fin (C ++ D).length → Bool) : Fin D.length → Bool :=
  fun j => sel (inrPos C D j)

/-- **The selection of the first part followed by the wires leaving it**: the selected positions of `C`, then all
positions of the selected letters `W''` of `D`. -/
def selMid (C D : List (Fin V.pieces)) (sel : Fin (C ++ D).length → Bool) :
    Fin (C ++ selWord D (selRt C D sel)).length → Bool :=
  fun q => if h : q.val < C.length then selLt C D sel ⟨q.val, h⟩ else true

/-- A selection read on natural positions (`false` beyond the word). -/
def selAtNat (B : List (Fin V.pieces)) (P : Fin B.length → Bool) (i : ℕ) : Bool :=
  if h : i < B.length then P ⟨i, h⟩ else false

/-- The values of the selected indices are the selected positions. -/
theorem selIdx_val (B : List (Fin V.pieces)) (P : Fin B.length → Bool) :
    (selIdx B P).map Fin.val = (List.range B.length).filter (selAtNat B P) := by
  have h1 : selIdx B P = (List.finRange B.length).filter (fun i => selAtNat B P i.val) :=
    List.filter_congr fun i _ => by simp [selAtNat, i.isLt]
  rw [h1, ← List.map_coe_finRange, List.filter_map]
  rfl

/-- The values of the remaining indices are the unselected positions. -/
theorem restIdx_val (B : List (Fin V.pieces)) (P : Fin B.length → Bool) :
    (restIdx B P).map Fin.val = (List.range B.length).filter (fun i => !selAtNat B P i) := by
  have h1 : restIdx B P = (List.finRange B.length).filter (fun i => !selAtNat B P i.val) :=
    List.filter_congr fun i _ => by simp [selAtNat, i.isLt]
  rw [h1, ← List.map_coe_finRange, List.filter_map]
  rfl

/-- Selection on `C ++ D` at a position of `C` is selection on `C`. -/
theorem selNat_append_left (C D : List (Fin V.pieces)) (sel : Fin (C ++ D).length → Bool) (i : ℕ)
    (hi : i < C.length) : selAtNat (C ++ D) sel i = selAtNat C (selLt C D sel) i := by
  simp only [selAtNat, hi, dite_true, selLt, inlPos]
  rw [dite_eq_left (by rw [List.length_append]; omega)]

/-- Selection on `C ++ D` at a position of `D` is selection on `D`. -/
theorem selNat_append_right (C D : List (Fin V.pieces)) (sel : Fin (C ++ D).length → Bool) (j : ℕ)
    (hj : j < D.length) : selAtNat (C ++ D) sel (C.length + j) = selAtNat D (selRt C D sel) j := by
  simp only [selAtNat, hj, dite_true, selRt, inrPos]
  rw [dite_eq_left (by rw [List.length_append]; omega)]

/-- **The selected positions of a concatenation**: those of the first part, then those of the second shifted. -/
theorem selIdx_val_append (C D : List (Fin V.pieces)) (sel : Fin (C ++ D).length → Bool) :
    (selIdx (C ++ D) sel).map Fin.val =
      (selIdx C (selLt C D sel)).map Fin.val ++ ((selIdx D (selRt C D sel)).map Fin.val).map (C.length + ·) := by
  rw [selIdx_val, selIdx_val, selIdx_val, List.length_append, List.range_add, List.filter_append, List.filter_map]
  congr 1
  · exact List.filter_congr fun i hi => selNat_append_left C D sel i (List.mem_range.mp hi)
  · congr 1
    exact List.filter_congr fun j hj => selNat_append_right C D sel j (List.mem_range.mp hj)

/-- **The other positions of a concatenation**: those of the first part, then those of the second shifted. -/
theorem restIdx_val_append (C D : List (Fin V.pieces)) (sel : Fin (C ++ D).length → Bool) :
    (restIdx (C ++ D) sel).map Fin.val =
      (restIdx C (selLt C D sel)).map Fin.val ++ ((restIdx D (selRt C D sel)).map Fin.val).map (C.length + ·) := by
  rw [restIdx_val, restIdx_val, restIdx_val, List.length_append, List.range_add, List.filter_append, List.filter_map]
  congr 1
  · exact List.filter_congr fun i hi => by rw [selNat_append_left C D sel i (List.mem_range.mp hi)]
  · congr 1
    exact List.filter_congr fun j hj => by
      simp only [Function.comp_apply]
      rw [selNat_append_right C D sel j (List.mem_range.mp hj)]

/-- The middle selection at a position of `C` is the selection on `C`. -/
theorem selNat_mid_left (C D : List (Fin V.pieces)) (sel : Fin (C ++ D).length → Bool) (i : ℕ)
    (hi : i < C.length) : selAtNat (C ++ selWord D (selRt C D sel)) (selMid C D sel) i = selAtNat C (selLt C D sel) i := by
  simp only [selAtNat, hi, dite_true, selMid]
  rw [dite_eq_left (by rw [List.length_append]; omega)]

/-- The middle selection selects every position of the selected word of `D`. -/
theorem selNat_mid_right (C D : List (Fin V.pieces)) (sel : Fin (C ++ D).length → Bool) (j : ℕ)
    (hj : j < (selWord D (selRt C D sel)).length) :
    selAtNat (C ++ selWord D (selRt C D sel)) (selMid C D sel) (C.length + j) = true := by
  simp only [selAtNat, selMid]
  rw [dite_eq_left (by rw [List.length_append]; omega), dite_eq_right (by omega)]

/-- The selected positions of the first part followed by the leaving wires. -/
theorem selIdx_val_mid (C D : List (Fin V.pieces)) (sel : Fin (C ++ D).length → Bool) :
    (selIdx (C ++ selWord D (selRt C D sel)) (selMid C D sel)).map Fin.val =
      (selIdx C (selLt C D sel)).map Fin.val ++ (List.range (selWord D (selRt C D sel)).length).map (C.length + ·) := by
  rw [selIdx_val, selIdx_val, List.length_append, List.range_add, List.filter_append, List.filter_map]
  congr 1
  · exact List.filter_congr fun i hi => selNat_mid_left C D sel i (List.mem_range.mp hi)
  · congr 1
    rw [List.filter_eq_self]
    intro j hj
    exact selNat_mid_right C D sel j (List.mem_range.mp hj)

/-- The other positions of the first part followed by the leaving wires are those of the first part. -/
theorem restIdx_val_mid (C D : List (Fin V.pieces)) (sel : Fin (C ++ D).length → Bool) :
    (restIdx (C ++ selWord D (selRt C D sel)) (selMid C D sel)).map Fin.val =
      (restIdx C (selLt C D sel)).map Fin.val := by
  rw [restIdx_val, restIdx_val, List.length_append, List.range_add, List.filter_append, List.filter_map]
  have h2 : List.filter ((fun i => !selAtNat (C ++ selWord D (selRt C D sel)) (selMid C D sel) i) ∘
      (fun x => C.length + x)) (List.range (selWord D (selRt C D sel)).length) = [] := by
    rw [List.filter_eq_nil_iff]
    intro j hj
    simp only [Function.comp_apply, selNat_mid_right C D sel j (List.mem_range.mp hj), Bool.not_true]
    exact Bool.false_ne_true
  rw [h2, List.map_nil, List.append_nil]
  exact List.filter_congr fun i hi => by rw [selNat_mid_left C D sel i (List.mem_range.mp hi)]

end VerShared

namespace VerificationData

open VerShared (RouteValid blockOp conj_shift_apply degAt degAt_append gradedRoute gradedRoute_apply gradedRoute_congr
  gradedRoute_id gradedRoute_mul idxAt idxAt_append opCoords opCoords_cons routeExp siteAppendEquiv_nil_castV
  siteKron_opCoords)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- Lists of elements of `Fin n` with equal values are equal. -/
theorem list_eq_of_map_val {n : ℕ} {l l' : List (Fin n)} (h : l.map Fin.val = l'.map Fin.val) : l = l' :=
  (List.map_injective_iff.mpr Fin.val_injective) h

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (appendFun list_eq_of_map_val)

/-- **The selected letters of a concatenation.** -/
theorem selWord_append (C D : List (Fin V.pieces)) (sel : Fin (C ++ D).length → Bool) :
    selWord (C ++ D) sel = selWord C (selLt C D sel) ++ selWord D (selRt C D sel) := by
  have hL : selIdx (C ++ D) sel =
      (selIdx C (selLt C D sel)).map (inlPos C D) ++ (selIdx D (selRt C D sel)).map (inrPos C D) := by
    apply list_eq_of_map_val
    rw [selIdx_val_append, List.map_append, List.map_map, List.map_map, List.map_map]
    rfl
  simp only [selWord, hL, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, inlPos, List.get_eq_getElem]
    exact List.getElem_append_left i.isLt
  · refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, inrPos, List.get_eq_getElem]
    rw [List.getElem_append_right (by omega)]
    simp

/-- **The other letters of a concatenation.** -/
theorem restWord_append (C D : List (Fin V.pieces)) (sel : Fin (C ++ D).length → Bool) :
    restWord (C ++ D) sel = restWord C (selLt C D sel) ++ restWord D (selRt C D sel) := by
  have hL : restIdx (C ++ D) sel =
      (restIdx C (selLt C D sel)).map (inlPos C D) ++ (restIdx D (selRt C D sel)).map (inrPos C D) := by
    apply list_eq_of_map_val
    rw [restIdx_val_append, List.map_append, List.map_map, List.map_map, List.map_map]
    rfl
  simp only [restWord, hL, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, inlPos, List.get_eq_getElem]
    exact List.getElem_append_left i.isLt
  · refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, inrPos, List.get_eq_getElem]
    rw [List.getElem_append_right (by omega)]
    simp

/-- **The selected letters of the first part followed by the leaving wires.** -/
theorem selWord_mid (C D : List (Fin V.pieces)) (sel : Fin (C ++ D).length → Bool) :
    selWord (C ++ selWord D (selRt C D sel)) (selMid C D sel) = selWord C (selLt C D sel) ++ selWord D (selRt C D sel) := by
  have hL : selIdx (C ++ selWord D (selRt C D sel)) (selMid C D sel) =
      (selIdx C (selLt C D sel)).map (inlPos C (selWord D (selRt C D sel))) ++
        (List.finRange (selWord D (selRt C D sel)).length).map (inrPos C (selWord D (selRt C D sel))) := by
    apply list_eq_of_map_val
    rw [selIdx_val_mid, List.map_append, List.map_map, List.map_map, ← List.map_coe_finRange, List.map_map]
    rfl
  simp only [selWord, hL, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, inlPos, List.get_eq_getElem]
    exact List.getElem_append_left i.isLt
  · have h : List.map ((C ++ selWord D (selRt C D sel)).get ∘ inrPos C (selWord D (selRt C D sel)))
        (List.finRange (selWord D (selRt C D sel)).length) =
        List.map (selWord D (selRt C D sel)).get (List.finRange (selWord D (selRt C D sel)).length) := by
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply, inrPos, List.get_eq_getElem]
      rw [List.getElem_append_right (by omega)]
      simp
    rw [h, ← List.ofFn_eq_map, List.ofFn_get]

/-- **The other letters of the first part followed by the leaving wires.** -/
theorem restWord_mid (C D : List (Fin V.pieces)) (sel : Fin (C ++ D).length → Bool) :
    restWord (C ++ selWord D (selRt C D sel)) (selMid C D sel) = restWord C (selLt C D sel) := by
  have hL : restIdx (C ++ selWord D (selRt C D sel)) (selMid C D sel) =
      (restIdx C (selLt C D sel)).map (inlPos C (selWord D (selRt C D sel))) := by
    apply list_eq_of_map_val
    rw [restIdx_val_mid, List.map_map]
    rfl
  simp only [restWord, hL, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, inlPos, List.get_eq_getElem]
  exact List.getElem_append_left i.isLt

/-- The selected word of `C ++ D` is the selected word of `C` followed by the selected part of `D`,
selected in the middle. -/
theorem selWord_cut (C D : List (Fin V.pieces)) (sel : Fin (C ++ D).length → Bool) :
    selWord (C ++ D) sel = selWord (C ++ selWord D (selRt C D sel)) (selMid C D sel) := by
  rw [selWord_append, selWord_mid]

/-- The remaining word of `C ++ D` is the middle remainder followed by the remainder of `D`. -/
theorem restWord_cut (C D : List (Fin V.pieces)) (sel : Fin (C ++ D).length → Bool) :
    restWord (C ++ D) sel = restWord (C ++ selWord D (selRt C D sel)) (selMid C D sel) ++ restWord D (selRt C D sel) := by
  rw [restWord_append, restWord_mid]

/-! ## The canonical routing with units factors at a cut -/

/-- The inverse selection at a selected position is the position of the `q`-th selected index. -/
theorem selInv_sel (B : List (Fin V.pieces)) (P : Fin B.length → Bool) (q : ℕ)
    (hq : q < ((selIdx B P).map Fin.val).length) : selInv B P q = ((selIdx B P).map Fin.val)[q] := by
  have hq' : q < (selIdx B P).length := by simpa using hq
  unfold selInv
  rw [dite_eq_left hq']
  simp

/-- The inverse selection at a remaining position is the position of the corresponding remaining
index. -/
theorem selInv_rest (B : List (Fin V.pieces)) (P : Fin B.length → Bool) (q : ℕ)
    (h1 : ((selIdx B P).map Fin.val).length ≤ q)
    (h2 : q - ((selIdx B P).map Fin.val).length < ((restIdx B P).map Fin.val).length) :
    selInv B P q = ((restIdx B P).map Fin.val)[q - ((selIdx B P).map Fin.val).length] := by
  have h1' : (selIdx B P).length ≤ q := by simpa using h1
  have h2' : q - (selIdx B P).length < (restIdx B P).length := by simpa using h2
  unfold selInv
  rw [dite_eq_right (by omega), dite_eq_left h2']
  simp

/-- The selection route inverts the inverse selection. -/
theorem selRoute_selInv' (B : List (Fin V.pieces)) (P : Fin B.length → Bool) (q : ℕ) (hq : q < B.length) :
    selRoute B P (selInv B P q) = q :=
  selRoute_selInv B P q (by simp only [List.length_append, List.length_map, selIdx_length_add]; exact hq)

/-- **The composite routing at a cut inverts the selection routing** (Section 15): carrying the selected letters of
`C D` first into `C W''` (the selected letters of `D` passing as the wires `W''`), then `W''` into `D`, sends the
position `selInv q` of `C D` to `q`. -/
theorem cutRoute_selInv (C D : List (Fin V.pieces)) (sel : Fin (C ++ D).length → Bool) (q : ℕ)
    (hq : q < (C ++ D).length) :
    appendFun (C ++ selWord D (selRt C D sel)).length (selRoute (C ++ selWord D (selRt C D sel)) (selMid C D sel))
        (fun q => q) (appendFun C.length (fun p => p) (selRoute D (selRt C D sel)) (selInv (C ++ D) sel q)) = q := by
  have hS := selIdx_val_append C D sel
  have hR := restIdx_val_append C D sel
  have hSm := selIdx_val_mid C D sel
  have hRm := restIdx_val_mid C D sel
  have hC := selIdx_length_add C (selLt C D sel)
  have hD := selIdx_length_add D (selRt C D sel)
  have hW : (selWord D (selRt C D sel)).length = (selIdx D (selRt C D sel)).length := List.length_map _
  have hCD : (C ++ D).length = C.length + D.length := List.length_append
  have hCW : (C ++ selWord D (selRt C D sel)).length = C.length + (selIdx D (selRt C D sel)).length := by
    rw [List.length_append, hW]
  have hlenS : ((selIdx (C ++ D) sel).map Fin.val).length =
      (selIdx C (selLt C D sel)).length + (selIdx D (selRt C D sel)).length := by rw [hS]; simp
  have hlenR : ((restIdx (C ++ D) sel).map Fin.val).length =
      (restIdx C (selLt C D sel)).length + (restIdx D (selRt C D sel)).length := by rw [hR]; simp
  have hlenSm : ((selIdx (C ++ selWord D (selRt C D sel)) (selMid C D sel)).map Fin.val).length =
      (selIdx C (selLt C D sel)).length + (selIdx D (selRt C D sel)).length := by rw [hSm, hW]; simp
  have hlenRm : ((restIdx (C ++ selWord D (selRt C D sel)) (selMid C D sel)).map Fin.val).length =
      (restIdx C (selLt C D sel)).length := by rw [hRm]; simp
  have hmid : ∀ q' < C.length + (selIdx D (selRt C D sel)).length,
      selRoute (C ++ selWord D (selRt C D sel)) (selMid C D sel)
        (selInv (C ++ selWord D (selRt C D sel)) (selMid C D sel) q') = q' := fun q' hq' =>
    selRoute_selInv' _ _ q' (by rw [hCW]; exact hq')
  have hDr : ∀ q' < D.length, selRoute D (selRt C D sel) (selInv D (selRt C D sel) q') = q' := fun q' hq' =>
    selRoute_selInv' _ _ q' hq'
  have hk₁C : (selIdx C (selLt C D sel)).length ≤ C.length := by omega
  by_cases h1 : q < (selIdx C (selLt C D sel)).length + (selIdx D (selRt C D sel)).length
  · rw [selInv_sel (C ++ D) sel q (by rw [hlenS]; exact h1)]
    by_cases h2 : q < (selIdx C (selLt C D sel)).length
    · -- a selected position of `C`
      have e1 : ((selIdx (C ++ D) sel).map Fin.val)[q]'(by rw [hlenS]; exact h1) =
          ((selIdx C (selLt C D sel)).map Fin.val)[q]'(by simpa using h2) := by
        rw [List.getElem_of_eq hS, List.getElem_append_left]
      have e2 : selInv (C ++ selWord D (selRt C D sel)) (selMid C D sel) q =
          ((selIdx C (selLt C D sel)).map Fin.val)[q]'(by simpa using h2) := by
        rw [selInv_sel _ _ q (by rw [hlenSm]; exact h1), List.getElem_of_eq hSm, List.getElem_append_left]
      have hlt : ((selIdx C (selLt C D sel)).map Fin.val)[q]'(by simpa using h2) < C.length := by
        rw [List.getElem_map]
        exact Fin.isLt _
      rw [e1, ← e2]
      rw [← e2] at hlt
      have ha : appendFun C.length (fun p => p) (selRoute D (selRt C D sel))
          (selInv (C ++ selWord D (selRt C D sel)) (selMid C D sel) q) =
          selInv (C ++ selWord D (selRt C D sel)) (selMid C D sel) q := by
        simp only [appendFun, hlt, ite_true]
      rw [ha]
      simp only [appendFun, show selInv (C ++ selWord D (selRt C D sel)) (selMid C D sel) q <
        (C ++ selWord D (selRt C D sel)).length by rw [hCW]; omega, ite_true]
      exact hmid q (by omega)
    · -- a selected position of `D`
      have hq₂ : q - (selIdx C (selLt C D sel)).length < (selIdx D (selRt C D sel)).length := by omega
      have e1 : ((selIdx (C ++ D) sel).map Fin.val)[q]'(by rw [hlenS]; exact h1) =
          C.length + selInv D (selRt C D sel) (q - (selIdx C (selLt C D sel)).length) := by
        rw [List.getElem_of_eq hS, List.getElem_append_right (by simpa using h2), List.getElem_map,
          selInv_sel D _ _ (by simpa using hq₂)]
        simp
      have e2 : selInv (C ++ selWord D (selRt C D sel)) (selMid C D sel) q =
          C.length + (q - (selIdx C (selLt C D sel)).length) := by
        rw [selInv_sel _ _ q (by rw [hlenSm]; exact h1), List.getElem_of_eq hSm,
          List.getElem_append_right (by simpa using h2), List.getElem_map, List.getElem_range]
        simp
      have hdlt : selInv D (selRt C D sel) (q - (selIdx C (selLt C D sel)).length) < D.length := by
        have := selInv_lt D (selRt C D sel) (q - (selIdx C (selLt C D sel)).length)
          (by simp only [List.length_append, List.length_map]; omega)
        exact this
      rw [e1]
      simp only [appendFun, show ¬ (C.length + selInv D (selRt C D sel) (q - (selIdx C (selLt C D sel)).length) <
        C.length) by omega, ite_false, Nat.add_sub_cancel_left]
      rw [hDr _ (by omega), ite_eq_left (show C.length + (q - (selIdx C (selLt C D sel)).length) <
        (C ++ selWord D (selRt C D sel)).length by rw [hCW]; omega), ← e2]
      exact hmid q (by omega)
  · have hqR : q - ((selIdx (C ++ D) sel).map Fin.val).length < ((restIdx (C ++ D) sel).map Fin.val).length := by
      rw [hlenS, hlenR]; omega
    rw [selInv_rest (C ++ D) sel q (by rw [hlenS]; omega) hqR]
    by_cases h2 : q - ((selIdx C (selLt C D sel)).length + (selIdx D (selRt C D sel)).length) <
        (restIdx C (selLt C D sel)).length
    · -- another position of `C`
      have e1 : ((restIdx (C ++ D) sel).map Fin.val)[q - ((selIdx (C ++ D) sel).map Fin.val).length]'hqR =
          ((restIdx C (selLt C D sel)).map Fin.val)[q - ((selIdx C (selLt C D sel)).length +
            (selIdx D (selRt C D sel)).length)]'(by simpa using h2) := by
        rw [List.getElem_of_eq hR, List.getElem_append_left (by simp only [List.length_map, hlenS]; exact h2)]
        simp only [hlenS]
      have e2 : selInv (C ++ selWord D (selRt C D sel)) (selMid C D sel) q =
          ((restIdx C (selLt C D sel)).map Fin.val)[q - ((selIdx C (selLt C D sel)).length +
            (selIdx D (selRt C D sel)).length)]'(by simpa using h2) := by
        rw [selInv_rest _ _ q (by rw [hlenSm]; omega) (by rw [hlenSm, hlenRm]; exact h2),
          List.getElem_of_eq hRm]
        simp only [hlenSm]
      have hlt : ((restIdx C (selLt C D sel)).map Fin.val)[q - ((selIdx C (selLt C D sel)).length +
          (selIdx D (selRt C D sel)).length)]'(by simpa using h2) < C.length := by
        rw [List.getElem_map]
        exact Fin.isLt _
      rw [e1, ← e2]
      rw [← e2] at hlt
      have ha : appendFun C.length (fun p => p) (selRoute D (selRt C D sel))
          (selInv (C ++ selWord D (selRt C D sel)) (selMid C D sel) q) =
          selInv (C ++ selWord D (selRt C D sel)) (selMid C D sel) q := by
        simp only [appendFun, hlt, ite_true]
      rw [ha]
      simp only [appendFun, show selInv (C ++ selWord D (selRt C D sel)) (selMid C D sel) q <
        (C ++ selWord D (selRt C D sel)).length by rw [hCW]; omega, ite_true]
      exact hmid q (by omega)
    · -- another position of `D`
      have hq₄ : q - ((selIdx C (selLt C D sel)).length + (selIdx D (selRt C D sel)).length) -
          (restIdx C (selLt C D sel)).length < (restIdx D (selRt C D sel)).length := by omega
      have e1 : ((restIdx (C ++ D) sel).map Fin.val)[q - ((selIdx (C ++ D) sel).map Fin.val).length]'hqR =
          C.length + selInv D (selRt C D sel) ((selIdx D (selRt C D sel)).length +
            (q - ((selIdx C (selLt C D sel)).length + (selIdx D (selRt C D sel)).length) -
              (restIdx C (selLt C D sel)).length)) := by
        rw [List.getElem_of_eq hR, List.getElem_append_right (by simp only [List.length_map, hlenS]; omega),
          List.getElem_map, selInv_rest D _ _ (by simp) (by simpa using hq₄)]
        simp only [List.length_map, hlenS, Nat.add_sub_cancel_left]
      have hdlt : selInv D (selRt C D sel) ((selIdx D (selRt C D sel)).length +
          (q - ((selIdx C (selLt C D sel)).length + (selIdx D (selRt C D sel)).length) -
            (restIdx C (selLt C D sel)).length)) < D.length :=
        selInv_lt D (selRt C D sel) _ (by simp only [List.length_append, List.length_map]; omega)
      rw [e1]
      simp only [appendFun, show ¬ (C.length + selInv D (selRt C D sel) ((selIdx D (selRt C D sel)).length +
          (q - ((selIdx C (selLt C D sel)).length + (selIdx D (selRt C D sel)).length) -
            (restIdx C (selLt C D sel)).length)) < C.length) by omega, ite_false, Nat.add_sub_cancel_left]
      rw [hDr _ (by omega)]
      rw [ite_eq_right (show ¬ (C.length + ((selIdx D (selRt C D sel)).length +
          (q - ((selIdx C (selLt C D sel)).length + (selIdx D (selRt C D sel)).length) -
            (restIdx C (selLt C D sel)).length)) < (C ++ selWord D (selRt C D sel)).length) by rw [hCW]; omega)]
      rw [hCW]
      omega

/-- **The composite routing at a cut is the selection routing.** -/
theorem cutRoute_eq (C D : List (Fin V.pieces)) (sel : Fin (C ++ D).length → Bool) (p : ℕ)
    (hp : p < (C ++ D).length) :
    appendFun (C ++ selWord D (selRt C D sel)).length (selRoute (C ++ selWord D (selRt C D sel)) (selMid C D sel))
        (fun q => q) (appendFun C.length (fun p => p) (selRoute D (selRt C D sel)) p) = selRoute (C ++ D) sel p := by
  have h := cutRoute_selInv C D sel (selRoute (C ++ D) sel p)
    (by have := selRoute_lt (C ++ D) sel p hp; simpa [selIdx_length_add] using this)
  rwa [selInv_selRoute (C ++ D) sel p hp] at h

end VerShared

namespace VerificationData
open VerShared (cutRoute_eq restWord restWord_cut routeValid_appendId routeValid_selRoute selMid selRoute selRt selWord
  selWord_cut)

open VerShared (RouteValid blockOp conj_shift_apply degAt degAt_append gradedRoute gradedRoute_apply gradedRoute_congr
  gradedRoute_id gradedRoute_mul idxAt idxAt_append opCoords opCoords_cons routeExp siteAppendEquiv_nil_castV
  siteKron_opCoords)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **The canonical routing with units factors at a cut** (Lemma 15.24: both compatible end supports are kept): the
routing of `C D` from its selected letters is the routing of `C W''` from the selected letters of `C` followed by the
wires `W''` (the selected letters of `D`), then the identity of `C` with the routing of `D` from `W''`. -/
theorem routeUnits_cut (C D : List (Fin V.pieces)) (sel : Fin (C ++ D).length → Bool)
    (ψ : V.NMor (selWord (C ++ D) sel) (C ++ D))
    (ψ₁ : V.NMor (selWord (C ++ selWord D (selRt C D sel)) (selMid C D sel)) (C ++ selWord D (selRt C D sel)))
    (ψ₂ : V.NMor (selWord D (selRt C D sel)) D) (h : routeUnits (C ++ D) sel = some ψ)
    (h₁ : routeUnits (C ++ selWord D (selRt C D sel)) (selMid C D sel) = some ψ₁)
    (h₂ : routeUnits D (selRt C D sel) = some ψ₂) :
    ψ = NMor.castSrc V (selWord_cut C D sel) (((NMor.id V C).tensor ψ₂).comp ψ₁) := by
  by_cases hCD : V.LiveWord (C ++ D)
  swap
  · exact NMor.eq_of_not_liveWord_tgt _ _ hCD
  have a := routeUnits_acts _ _ ψ h
  have a₁ := routeUnits_acts _ _ ψ₁ h₁
  have a₂ := (routeUnits_acts D _ ψ₂ h₂).idTensorWord C
  have hv₁ := routeValid_selRoute (C ++ selWord D (selRt C D sel)) (selMid C D sel)
  have hv₂ : RouteValid ((C ++ selWord D (selRt C D sel)) ++ restWord D (selRt C D sel)) (C ++ D)
      (appendFun C.length (fun p => p) (selRoute D (selRt C D sel))) :=
    (routeValid_appendId C (routeValid_selRoute D (selRt C D sel))).castSrc (List.append_assoc _ _ _)
  have ac := (ActsAsRoute.comp hv₁ hv₂ a₁ a₂).castSrc (selWord_cut C D sel)
  exact a.unique' ac (restWord_cut C D sel) ((routeValid_selRoute (C ++ D) sel).liveWord_src hCD)
    fun p hp => (cutRoute_eq C D sel p hp).symm

end VerificationData

end SymPlGH.Evaluation.Odd.Record
