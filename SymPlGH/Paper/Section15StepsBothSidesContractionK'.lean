module

public import SymPlGH.Paper.Section15DualLegTransport
public import SymPlGH.Paper.Section15StepsContractionBothOrders
public import SymPlGH.Paper.Section15StepsLiftsJunctionsAtPlaceGen

/-!
# Lemma 15.42 (8a) and the junctions at the place, at the strings of the dual leg

A string `T` of the charts with the dual leg in the place of the leg (`dualLegCharts`) is the string `T.map not` of
the shore, read in the coordinates of `T`. The cap of the two letters `Vᵛ V` of these charts is the cap `[x = y]` of
the two letters `V Vᵛ` of the shore, and the concatenation of two strings is the concatenation of the strings with
the letters exchanged. Hence the contraction at the place `ε_{S,S'}` of the dual leg is the contraction `ε'` in the
order `V`, `Vᵛ` of the shore at the strings with the letters exchanged (`capConcatTo_dualLeg`), and (8a) for the
passages of the fine classes at the strings of the dual leg is (8a) in the order `V`, `Vᵛ` at the shore
(Lemma 15.42); so are the junctions at the place (Lemma 15.38, 7g).

* `strConcatTo_swapLegs`, `capJunction_swapLegs`, `capConcatTo_dualLeg`;
* `capConcatPasses_dualLeg`, `passesJunctionsAtPlace_dualLeg`, `junctionCutGen_dualLeg`,
  `returning_junctionCut_placeK'`;
* `Corner.contractionAtPlaceK'`, `Corner.bothSides_passesJunctionsAtPlaceK'`.

Paper: Lemma 15.17(a); Lemma 15.38; Lemma 15.42.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Strings

variable {q : ℕ}

theorem strType_listCast_cons {V W : List Bool} (h : V = W) (b : Bool) (p : strType q (b :: V)) :
    Equiv.cast (congrArg (strType q) (congrArg (b :: ·) h)) p = (p.1, Equiv.cast (congrArg (strType q) h) p.2) := by
  subst h; rfl

theorem strAppendEquiv_mapEquiv (f : Bool → Bool) (T T' : List Bool) (h : T.map f ++ T'.map f = (T ++ T').map f)
    (x : strType q (T ++ T')) :
    strAppendEquiv (T.map f) (T'.map f) (Equiv.cast (congrArg (strType q) h.symm) (strMapEquiv f (T ++ T') x)) =
      Prod.map (strMapEquiv f T) (strMapEquiv f T') (strAppendEquiv T T' x) := by
  induction T with
  | nil => rfl
  | cons b T ih =>
    have h' : T.map f ++ T'.map f = (T ++ T').map f := by simp
    have e := strType_listCast_cons (q := q) h'.symm (f b) (strMapEquiv f (b :: T ++ T') x)
    change strAppendEquiv (f b :: T.map f) (T'.map f)
      (Equiv.cast (congrArg (strType q) (congrArg (f b :: ·) h'.symm)) (strMapEquiv f (b :: T ++ T') x)) = _
    rw [e]
    have ih' := ih h' x.2
    change ((x.1, (strAppendEquiv (T.map f) (T'.map f) (Equiv.cast (congrArg (strType q) h'.symm)
      (strMapEquiv f (T ++ T') x.2))).1), (strAppendEquiv (T.map f) (T'.map f) (Equiv.cast (congrArg (strType q) h'.symm)
      (strMapEquiv f (T ++ T') x.2))).2) = _
    rw [ih']
    rfl

end Strings


section Concat

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

theorem map_not_append_eq {S S' U : List Bool} (h : S ++ S' = U) : S.map not ++ S'.map not = U.map not := by
  subst h; simp

/-- **The concatenation of two strings of the exchanged charts is the concatenation of the strings with the letters
exchanged**, read in the coordinates of the strings. -/
theorem strConcatTo_swapLegs (S S' U : List Bool) (h : S ++ S' = U) :
    strConcatTo K.swapLegs sort S S' U h =
      (strConcatTo K sort (S.map not) (S'.map not) (U.map not) (map_not_append_eq h)).submatrix
        (strListEquiv sort U) (Prod.map (strListEquiv sort S) (strListEquiv sort S')) := by
  subst h
  ext p r
  have hy := strAppendEquiv_mapEquiv (q := q) not S S' (map_not_append_eq rfl) p.2
  have hf := framePassage_relabel sort (strMapEquiv not S) ((K.strCarrier (S.map not))) (K.swapLegs.strCarrier S)
    (K.swapLegs_strCarrier_pass S)
  simp only [strConcatTo, Matrix.submatrix_apply, Matrix.of_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map_fst, Prod.map_snd, id_eq, Equiv.cast_refl, Equiv.refl_apply, hy, Matrix.conjTranspose_apply, hf,
    passRelabel_apply]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  simp only [(strMapEquiv not S').injective.eq_iff]
  congr 1

end Concat


section Casts

variable {q : ℕ} {G D : Type} [Fintype G] [DecidableEq G] [Fintype D] [DecidableEq D]

/-- The coordinates of `𝒩 ⊗ V` in those of `𝒩 ⊗ W`, for equal strings `V = W`. -/
abbrev strListCast {V W : List Bool} (h : V = W) : G × strType q V ≃ G × strType q W :=
  Equiv.prodCongr (Equiv.refl G) (Equiv.cast (congrArg (strType q) h))

/-- A family of passages at equal strings, read in the coordinates of one another. -/
theorem passRelabel_listCast (c : ∀ T : List Bool, Matrix ((G × strType q T) × D) (D × (G × strType q T)) ℂ)
    {V W : List Bool} (h : V = W) : c V = passRelabel (strListCast h) (c W) := by
  subst h; rfl

/-- A family of maps at equal strings, read in the coordinates of one another. -/
theorem submatrix_listCast (f : ∀ T : List Bool, Matrix (G × strType q T) (G × strType q T) ℂ)
    {V W : List Bool} (h : V = W) : f V = (f W).submatrix (strListCast h) (strListCast h) := by
  subst h; rfl

theorem passRelabel_trans_eq {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
    [DecidableEq Z] (e : Z ≃ Y) (e' : Y ≃ X) (c : Matrix (X × D) (D × X) ℂ) :
    passRelabel e (passRelabel e' c) = passRelabel (e.trans e') c := rfl

theorem successiveCarrierPassage_relabel_pair {X X' Y Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y'] (e : Y ≃ X) (e' : Y' ≃ X')
    (c : Matrix (X × D) (D × X) ℂ) (c' : Matrix (X' × D) (D × X') ℂ) :
    successiveCarrierPassage (passRelabel e c) (passRelabel e' c') =
      passRelabel (Equiv.prodCongr e e') (successiveCarrierPassage c c') := by
  ext ⟨⟨y, y'⟩, a⟩ ⟨b, ⟨z, z'⟩⟩
  rfl

theorem kron_submatrix_prodCongr {X X' Y Y' : Type} (A : Matrix X X ℂ) (B : Matrix X' X' ℂ) (e : Y ≃ X)
    (e' : Y' ≃ X') :
    A.submatrix e e ⊗ₖ B.submatrix e' e' = (A ⊗ₖ B).submatrix (Equiv.prodCongr e e') (Equiv.prodCongr e e') := by
  ext ⟨y, y'⟩ ⟨z, z'⟩
  rfl

end Casts

section ConcatCast

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

/-- The concatenation onto equal strings, read in the coordinates of one another. -/
theorem strConcatTo_listCast {S₁ S₁' S₂ U U' : List Bool} (hS : S₁ = S₁') (hU : U = U') (h : S₁ ++ S₂ = U)
    (h' : S₁' ++ S₂ = U') :
    strConcatTo K sort S₁ S₂ U h = (strConcatTo K sort S₁' S₂ U' h').submatrix (strListCast hU)
      (Equiv.prodCongr (strListCast hS) (Equiv.refl _)) := by
  subst hS hU; rfl

end ConcatCast

/-! ### The contraction and the junctions at the strings of the dual leg -/

section DualLeg

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool)
  (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

theorem map_not_append_false (S : List Bool) : (S ++ [false]).map not = S.map not ++ [true] := by simp

theorem map_not_cap_middle (S S' : List Bool) :
    (S ++ (false :: true :: S')).map not = S.map not ++ ([true, !true] ++ S'.map not) := by simp

/-- **The cap of the two middle letters `Vᵛ V` of the exchanged charts is the cap of the two middle letters `V Vᵛ`
of the shore**, read in the coordinates of the strings. -/
theorem capJunction_swapLegs (S S' : List Bool) :
    capJunction M sort S S' (S ++ S') rfl =
      (uncutCap M sort (S.map not) (S'.map not) true).submatrix
        ((strListEquiv sort (S ++ S')).trans (strListCast (map_not_append_eq (rfl : S ++ S' = S ++ S')).symm))
        ((strListEquiv sort (S ++ (false :: true :: S'))).trans (strListCast (map_not_cap_middle S S'))) := by
  ext ⟨g, a⟩ ⟨g', x⟩
  have ha := strAppendEquiv_mapEquiv (q := q) not S S' (map_not_append_eq rfl) a
  have hx : strAppendEquiv (S.map not) ([true, !true] ++ S'.map not)
      (Equiv.cast (congrArg (strType q) (map_not_cap_middle S S')) (strMapEquiv not (S ++ (false :: true :: S')) x)) =
      Prod.map (strMapEquiv not S) (strMapEquiv not (false :: true :: S')) (strAppendEquiv S (false :: true :: S') x) :=
    strAppendEquiv_mapEquiv (q := q) not S (false :: true :: S') (map_not_append_eq rfl) x
  simp only [capJunction, uncutCap, Matrix.submatrix_apply, Matrix.of_apply, Equiv.trans_apply,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_fst, Prod.map_snd, id_eq, Equiv.cast_refl, Equiv.refl_apply]
  simp only [ha, hx]
  obtain ⟨⟨y₁, c₁, c₂, y₂⟩, rfl⟩ := (strAppendEquiv S (false :: true :: S')).symm.surjective x
  obtain ⟨⟨z₁, z₂⟩, rfl⟩ := (strAppendEquiv S S').symm.surjective a
  have e1 : strMapEquiv (q := q) not (false :: true :: S') (c₁, c₂, y₂) = (c₁, c₂, strMapEquiv not S' y₂) := rfl
  have e3 : capLetters (q := q) S' (c₁, c₂, y₂) = (c₁, c₂, y₂) := rfl
  simp only [Equiv.apply_symm_apply, Prod.map_fst, Prod.map_snd, e1, e3]
  by_cases h1 : g = g' <;> by_cases h2 : z₁ = y₁ <;> by_cases h3 : c₁ = c₂ <;> by_cases h4 : z₂ = y₂ <;>
    simp [h1, h2, h3, h4]
  all_goals first
    | (split_ifs with hA hB <;> first | rfl | exact absurd rfl hA | exact absurd rfl hB)
    | (intro h hh; first | exact h3 h | exact h4 ((strMapEquiv not S').injective hh))


/-- The coordinates of `𝒩 ⊗ S S'` for the exchanged charts, in those of `𝒩 ⊗ (S.map not) (S'.map not)`. -/
abbrev appendListEquiv (S S' : List Bool) : G × strType q (S ++ S') ≃ G × strType q (S.map not ++ S'.map not) :=
  (strListEquiv sort (S ++ S')).trans (strListCast (map_not_append_eq (rfl : S ++ S' = S ++ S')).symm)

/-- The coordinates of `𝒩 ⊗ S Vᵛ` for the exchanged charts, in those of `𝒩 ⊗ (S.map not) V`. -/
abbrev capLeftListEquiv (S : List Bool) : G × strType q (S ++ [false]) ≃ G × strType q (S.map not ++ [true]) :=
  (strListEquiv sort (S ++ [false])).trans (strListCast (map_not_append_false S))

/-- The coordinates of `𝒩 ⊗ S Vᵛ V S'` for the exchanged charts, in those of the shore. -/
abbrev capMidListEquiv (S S' : List Bool) :
    G × strType q (S ++ (false :: true :: S')) ≃ G × strType q (S.map not ++ ([true, !true] ++ S'.map not)) :=
  (strListEquiv sort (S ++ (false :: true :: S'))).trans (strListCast (map_not_cap_middle S S'))

/-- **The contraction at the place of the exchanged charts is the contraction at the place in the order `V`, `Vᵛ`
of the shore** (Lemma 15.17(a), `J′`; Lemma 15.42): `ε_{S,S'}` for the dual leg is `ε'_{S̄,S̄'}` for the shore, the
letters exchanged, read in the coordinates of the strings. -/
theorem capConcatTo_dualLeg (S S' : List Bool) :
    capConcatTo M (dualLegCharts M) sort pc S S' (S ++ S') rfl =
      (capConcatVV M sort pc (S.map not) (S'.map not)).submatrix (appendListEquiv M sort S S')
        (Equiv.prodCongr (capLeftListEquiv M sort S) (strListEquiv sort (true :: S'))) := by
  have hA : returning (dualLegCharts M) sort pc (S ++ S') =
      (returning (shoreKindCharts M) sort pc (S.map not ++ S'.map not)).submatrix (appendListEquiv M sort S S')
        (appendListEquiv M sort S S') := by
    rw [dualLegCharts, KindCharts.swapLegs_returning,
      submatrix_listCast (fun T => returning (shoreKindCharts M) sort pc T) (map_not_append_eq rfl).symm,
      Matrix.submatrix_submatrix]
    rfl
  have hB := capJunction_swapLegs M sort S S'
  have hC : strConcatTo (dualLegCharts M) sort (S ++ [false]) (true :: S') (S ++ (false :: true :: S'))
      (append_cap_junction S S') =
      (strConcatTo (shoreKindCharts M) sort (S.map not ++ [true]) (false :: S'.map not)
        (S.map not ++ ([true, !true] ++ S'.map not)) (append_capVV_junction _ _)).submatrix
        (capMidListEquiv M sort S S')
        (Equiv.prodCongr (capLeftListEquiv M sort S) (strListEquiv sort (true :: S'))) := by
    rw [dualLegCharts, strConcatTo_swapLegs,
      strConcatTo_listCast (shoreKindCharts M) sort (S₂ := (true :: S').map not) (map_not_append_false S)
        (map_not_cap_middle S S') _
        (append_capVV_junction _ _), Matrix.submatrix_submatrix]
    rfl
  have hD : returning (dualLegCharts M) sort pc (S ++ [false]) ⊗ₖ returning (dualLegCharts M) sort pc (true :: S') =
      (returning (shoreKindCharts M) sort pc (S.map not ++ [true]) ⊗ₖ
        returning (shoreKindCharts M) sort pc (false :: S'.map not)).submatrix
        (Equiv.prodCongr (capLeftListEquiv M sort S) (strListEquiv sort (true :: S')))
        (Equiv.prodCongr (capLeftListEquiv M sort S) (strListEquiv sort (true :: S'))) := by
    rw [dualLegCharts, KindCharts.swapLegs_returning, KindCharts.swapLegs_returning,
      submatrix_listCast (fun T => returning (shoreKindCharts M) sort pc T) (map_not_append_false S),
      Matrix.submatrix_submatrix, ← kron_submatrix_prodCongr]
    rfl
  unfold capConcatTo capConcatVV
  rw [← Matrix.submatrix_mul_equiv _ _ _
      (Equiv.prodCongr (capLeftListEquiv M sort S) (strListEquiv sort (true :: S'))) _,
    ← Matrix.submatrix_mul_equiv _ _ _ (capMidListEquiv M sort S S') _,
    ← Matrix.submatrix_mul_equiv _ _ _ (appendListEquiv M sort S S') _, hA, hB, hC, hD]

/-- **(8a) at the strings of the dual leg, from (8a) in the order `V`, `Vᵛ` at the shore**: a family of passages of
the shore that commutes with `ε'` gives, at the strings with the letters exchanged, a family that commutes with the
contraction `ε` of the exchanged charts. -/
theorem capConcatPasses_dualLeg {Dw : Type} [Fintype Dw] [DecidableEq Dw]
    (c : ∀ T : List Bool, Matrix ((G × strType q T) × Dw) (Dw × (G × strType q T)) ℂ)
    (hc : CapConcatVVPasses M sort pc c) :
    CapConcatPasses M (dualLegCharts M) sort pc (fun T => passRelabel (strListEquiv sort T) (c (T.map not))) := by
  intro S S' U h hS hS'
  subst h
  have h0 := hc (S.map not) (S'.map not) (by simpa using hS) (by simpa using hS')
  rw [passesHostMap_iff_commutesPass] at h0 ⊢
  have h1 := CommutesPass.passRelabel
    (Equiv.prodCongr (capLeftListEquiv M sort S) (strListEquiv sort (true :: S'))) (appendListEquiv M sort S S') h0
  have p1 : passRelabel (strListEquiv sort (S ++ [false])) (c ((S ++ [false]).map not)) =
      passRelabel (capLeftListEquiv M sort S) (c (S.map not ++ [true])) := by
    rw [passRelabel_listCast c (map_not_append_false S)]; rfl
  have p3 : passRelabel (strListEquiv sort (S ++ S')) (c ((S ++ S').map not)) =
      passRelabel (appendListEquiv M sort S S') (c (S.map not ++ S'.map not)) := by
    rw [passRelabel_listCast c (map_not_append_eq (rfl : S ++ S' = S ++ S')).symm]; rfl
  show CommutesPass (successiveCarrierPassage (passRelabel (strListEquiv sort (S ++ [false])) (c ((S ++ [false]).map not)))
    (passRelabel (strListEquiv sort (true :: S')) (c (false :: S'.map not))))
    (passRelabel (strListEquiv sort (S ++ S')) (c ((S ++ S').map not)))
    (capConcatTo M (dualLegCharts M) sort pc S S' (S ++ S') rfl)
  rw [p1, p3, successiveCarrierPassage_relabel_pair, capConcatTo_dualLeg]
  exact h1

/-- The passages of a side through a string of the exchanged charts are those of the shore through the string with
the letters exchanged. -/
theorem finePassOfGen_swapLegs {d : FineCodeData M.X charts.right charts.left} {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (T.map not)) (b : Bool) :
    finePassOfGen (W.swapLegs (shoreKindCharts M)) b = passRelabel (strListEquiv sort T) (finePassOf W b) := by
  cases b <;> rfl

/-- **The concatenation cut by the place at the junction, for the exchanged charts**, is that of the shore at the
strings with the letters exchanged, read in the coordinates of the strings. -/
theorem junctionCutGen_dualLeg (T T' : List Bool) :
    junctionCutGen M (dualLegCharts M) sort pc T T' =
      (strConcatTo (shoreKindCharts M) sort (T.map not) (T'.map not) ((T ++ T').map not) (map_not_append_eq rfl) *
        (returning (shoreKindCharts M) sort pc (T.map not) ⊗ₖ returning (shoreKindCharts M) sort pc (T'.map not))).submatrix
        (strListEquiv sort (T ++ T')) (Equiv.prodCongr (strListEquiv sort T) (strListEquiv sort T')) := by
  unfold junctionCutGen strConcat
  rw [dualLegCharts, strConcatTo_swapLegs, KindCharts.swapLegs_returning, KindCharts.swapLegs_returning,
    kron_submatrix_prodCongr, ← Matrix.submatrix_mul_equiv _ _ _
      (Equiv.prodCongr (strListEquiv sort T) (strListEquiv sort T'))]
  rfl

/-- **The concatenation of two strings of the dual leg cut by an idempotent place lands in the string returning to
it** (Lemma 15.38, a junction at the place, for the dual leg). -/
theorem returning_junctionCut_idemK' (hp : (shoreFamily M).frameProd sort pc pc = pc) (T T' : List Bool) :
    returning (dualLegCharts M) sort pc (T ++ T') * junctionCutGen M (dualLegCharts M) sort pc T T' =
      junctionCutGen M (dualLegCharts M) sort pc T T' := by
  rw [junctionCutGen_dualLeg, dualLegCharts, KindCharts.swapLegs_returning, Matrix.submatrix_mul_equiv,
    returning_junctionTo M sort pc hp (T.map not) (T'.map not) ((T ++ T').map not) (map_not_append_eq rfl)]

/-- **The concatenation of two strings of the dual leg cut by a place lands in the string returning to it**
(Lemma 15.38, a junction at the place, for the dual leg): `(T T')^c ε (T^c ⊗ T'^c) = ε (T^c ⊗ T'^c)`. -/
theorem returning_junctionCut_placeK' (hpc : IsPlace M sort pc) (T T' : List Bool) :
    returning (dualLegCharts M) sort pc (T ++ T') * (strConcat (dualLegCharts M) sort T T' *
        (returning (dualLegCharts M) sort pc T ⊗ₖ returning (dualLegCharts M) sort pc T')) =
      strConcat (dualLegCharts M) sort T T' *
        (returning (dualLegCharts M) sort pc T ⊗ₖ returning (dualLegCharts M) sort pc T') :=
  returning_junctionCut_idemK' M sort pc (isPlace_letterFacts M sort pc hpc).1 T T'

/-- **The passages at the strings of the dual leg pass the junctions at the place**, if those of the shore do. -/
theorem passesJunctionsAtPlace_dualLeg {d : FineCodeData M.X charts.right charts.left}
    (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T)
    (hJ : PassesJunctionsAtPlace M sort pc FPc) :
    PassesJunctionsAtPlaceGen M (dualLegCharts M) sort pc
      (fun T => (FPc (T.map not)).swapLegs (shoreKindCharts M)) := by
  intro b T T'
  have h0 := junctionTo_commutes M sort pc FPc hJ b (T.map not) (T'.map not) ((T ++ T').map not)
    (map_not_append_eq rfl)
  have h1 := CommutesPass.passRelabel (Equiv.prodCongr (strListEquiv sort T) (strListEquiv sort T'))
    (strListEquiv sort (T ++ T')) h0
  have hjc := junctionCutGen_dualLeg M sort pc T T'
  show CommutesPass (successiveCarrierPassage (finePassOfGen ((FPc (T.map not)).swapLegs (shoreKindCharts M)) b)
      (finePassOfGen ((FPc (T'.map not)).swapLegs (shoreKindCharts M)) b))
    (finePassOfGen ((FPc ((T ++ T').map not)).swapLegs (shoreKindCharts M)) b) (junctionCutGen M (dualLegCharts M) sort pc T T')
  rw [finePassOfGen_swapLegs, finePassOfGen_swapLegs, finePassOfGen_swapLegs, successiveCarrierPassage_relabel_pair, hjc]
  exact h1

end DualLeg


section Concrete

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)

namespace Corner

include xfer roots conj keep positive d in
/-- **Lemma 15.42 (8a) at the strings of the dual leg** (Lemma 15.17(a), `J′`): for nonempty strings `S`, `S'` and a
place `c`, the contraction `ε_{S,S'}` of the charts with the dual leg in the place of the leg, the cap of the two
letters `Vᵛ V` of these charts in the middle, commutes with the passages of the fine classes of both sides (rows
`b = false`, columns `b = true`) at the strings of the dual leg. -/
theorem contractionAtPlaceK' {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (b : Bool) :
    CapConcatPasses M (dualLegCharts M) sort pc
      (fun T => finePassOfGen (bothSidesFPK' M xfer roots conj keep positive d sort hpc T) b) := by
  have h := capConcatPasses_dualLeg M sort pc
    (fun T => finePassOf (bothSidesFP M xfer roots conj keep positive d sort hpc T) b)
    (contractionAtPlace M xfer roots conj keep positive d sort hpc b).2
  have e : (fun T => finePassOfGen (bothSidesFPK' M xfer roots conj keep positive d sort hpc T) b) =
      fun T => passRelabel (strListEquiv sort T)
        (finePassOf (bothSidesFP M xfer roots conj keep positive d sort hpc (T.map not)) b) := by
    funext T
    exact finePassOfGen_swapLegs M sort pc _ b
  rw [e]
  exact h

include xfer roots conj keep positive d in
/-- **The passages at the strings of the dual leg pass the junctions at the place** (Lemma 15.38, 7g, for the dual
leg; Lemma 15.17(a), `J′`). -/
theorem bothSides_passesJunctionsAtPlaceK' {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) :
    PassesJunctionsAtPlaceGen M (dualLegCharts M) sort pc (bothSidesFPK' M xfer roots conj keep positive d sort hpc) :=
  passesJunctionsAtPlace_dualLeg M sort pc _ (bothSides_passesJunctionsAtPlace M xfer roots conj keep positive d sort hpc)

end Corner

end Concrete

end SymPlGH.Paper.Section15Steps
