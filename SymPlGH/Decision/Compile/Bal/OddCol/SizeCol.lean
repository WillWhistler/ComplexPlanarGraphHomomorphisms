module

public import SymPlGH.Decision.Compile.Bal.OddCol.SumSupply
public import SymPlGH.Decision.Compile.Bal.OddCol.SizeGP
public import SymPlGH.Decision.Compile.Bal.Graded.SumCard
public import SymPlGH.Decision.Bounded.SkelSize

/-!
# The number of the slots of the column part and of the decoding

Theorem 45.2 with Sections 43 and 44 and Theorem 44.4: a skeleton of the odd branch is completed by the column part of
the column table and the decoding slots before
the slots of the graded table, which start after the index `N₀`. The number of these slots is bounded before the
skeleton is known, so that `N₀` can be fixed:

* the column part has the basis columns, six slots, the columns and `M` coefficients for every row of the column
  form (`length_colPre`): at most `colPreB`;
* the decoding slots are, for every column, pair of end indices and inner indices of the cut paths of the column word
  and of the tested word with equal irreducible strings, one slot per summand of the source or target of the bent
  normal form and block of the encoding of its word (`length_decTl_le`): the inner index lists of a path through `m`
  letters number at most `(nI + 1)^m` (`length_idxLists_le`), the bent normal forms have at most `ansCardB` summands
  (`card_ans_le`, from the wraps of the grading letters, the objects of the rules and of the input letters and the
  strings of the input letters), and a word of `ℓ` codes has at most `(B³ + 1)^ℓ` encoding blocks at a skeleton within
  `B`;
* hence (`hN_of_sizes`, hypothesis `hN` of `skelSupply_completion`) the skeleton and the two parts fit below
  `N₀ = B + colB`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents Matrix
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Branch SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Bridges.fin

universe u v

/-! ### The inner index lists and the bent normal forms -/

section Tab

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs)

/-- The number of bridge indices is `nI`. -/
theorem card_brI : Fintype.card T.br.I = T.nI := by
  rw [← Fintype.card_fin T.nI]
  exact (Fintype.card_congr T.eI).symm

/-- The enumeration `idxLists m` has at most `(nI + 1)^m` entries. -/
theorem length_idxLists_le : ∀ m : ℕ, (T.idxLists m).length ≤ (T.nI + 1) ^ m
  | 0 => by simp [idxLists]
  | 1 => by simp [idxLists]
  | m + 2 => by
    have ih := length_idxLists_le (m + 1)
    have e : (T.idxLists (m + 2)).length = Fintype.card T.br.I * (T.idxLists (m + 1)).length := by
      simp only [idxLists]
      rw [List.length_flatMap]
      simp only [List.length_map]
      rw [List.map_const', List.sum_replicate, smul_eq_mul, Finset.length_toList, Finset.card_univ]
    rw [e, card_brI]
    calc T.nI * (T.idxLists (m + 1)).length ≤ (T.nI + 1) * (T.nI + 1) ^ (m + 1) :=
          Nat.mul_le_mul (Nat.le_succ _) ih
      _ = (T.nI + 1) ^ (m + 2) := by ring

/-- Every member of `idxLists m` has length `m - 1`. -/
theorem length_of_mem_idxLists : ∀ {m : ℕ} {p : List T.br.I}, p ∈ T.idxLists m → p.length = m - 1
  | 0, p, h => by simp only [idxLists, List.mem_singleton] at h; subst h; rfl
  | 1, p, h => by simp only [idxLists, List.mem_singleton] at h; subst h; rfl
  | m + 2, p, h => by
    simp only [idxLists, List.mem_flatMap, List.mem_map] at h
    obtain ⟨j, -, p', hp', rfl⟩ := h
    have := length_of_mem_idxLists hp'
    simp only [List.length_cons]
    omega

/-- **The bound on the summands of the bent normal forms** at words of at most `d + 4` input letters, from `N` summands
of at most `W` leaves of the wraps and presented objects and strings of at most `S` letters. -/
def ansCardB (N W S d : ℕ) : ℕ :=
  nobjK N W S (d + 4) ^ (d + 4) * (N * N ^ (W * (S * (d + 4) * W ^ (S * (d + 4))))) ^ redB (S * (d + 4)) *
    N ^ (S * (d + 4) * W ^ (S * (d + 4)))

/-- **The summands of the source and the target of the bent normal forms** at words of at most `d + 4` input letters
number at most `ansCardB` (for Theorem 44.4): the presented objects of the words of input letters, the objects of the
complete reductions and the presentation of `V V̄` of the common string. -/
theorem card_ans_le {es es' : List T.inp.ι} (P : T.AnsPaths es es') {N W S d : ℕ} (hN : 1 ≤ N) (hW : 1 ≤ W)
    (hU : ∀ a, CardLe N (T.gc.ltr a).W.unit.obj) (hL : ∀ a l, CardLe N ((T.gc.ltr a).W.letter l).obj)
    (hB : ∀ r h, CardLe N (T.gc.Rs.B r h)) (hA : ∀ z, CardLe N (T.inp.A z))
    (hUl : ∀ a, LeavesLe W (T.gc.ltr a).W.unit.obj) (hLl : ∀ a l, LeavesLe W ((T.gc.ltr a).W.letter l).obj)
    (hBl : ∀ r h, LeavesLe W (T.gc.Rs.B r h)) (hAl : ∀ z, LeavesLe W (T.inp.A z)) (hv : ∀ z, (T.inp.v z).length ≤ S)
    (hes : es.length ≤ d + 4) (hes' : es'.length ≤ d + 4) :
    Fintype.card (T.ansSrc P).ι ≤ ansCardB N W S d ∧ Fintype.card (T.ansTgt P).ι ≤ ansCardB N W S d := by
  set Ls := S * (d + 4) with hLs
  set K := nobjK N W S (d + 4) with hK
  set X := N * N ^ (W * (Ls * W ^ Ls)) with hX
  have hK1 : 1 ≤ K := Nat.mul_le_mul hN (Nat.one_le_pow _ _ hN)
  have hX1 : 1 ≤ X := Nat.mul_le_mul hN (Nat.one_le_pow _ _ hN)
  have hs : (nstr T.gc T.inp (inWord T.gc T.inp es)).length ≤ Ls :=
    (length_nstr_inWord T.gc T.inp hv es).trans (Nat.mul_le_mul_left S hes)
  have hs' : (nstr T.gc T.inp (inWord T.gc T.inp es')).length ≤ Ls :=
    (length_nstr_inWord T.gc T.inp hv es').trans (Nat.mul_le_mul_left S hes')
  have hNo : ∀ {es₀ : List T.inp.ι}, es₀.length ≤ d + 4 →
      Fintype.card (GradRd.flatNobj T.gc T.inp es₀).obj.ι ≤ K ^ (d + 4) := fun {es₀} h₀ =>
    (cardLe_flatNobj T.gc T.inp hN hW hU hL hUl hLl hA hAl hv es₀ h₀).trans (Nat.pow_le_pow_right hK1 h₀)
  have hPa : ∀ {w : List (GLetter T.gc.Φ.n)} (Pw : SPath T.gc.Φ w), w.length ≤ Ls →
      Fintype.card (GradRd.flatPath T.gc.Rs Pw).obj.ι ≤ X ^ redB Ls := fun {w} Pw hw => by
    have h := cardLe_flatPath T.gc.ltr T.gc.Rs hN hW hU hL hUl hLl hB hBl Pw
    have h1 : pathSteps Pw ≤ redB Ls := (pathSteps_le Pw).trans (redB_mono hw)
    have h2 : N * N ^ (W * (w.length * W ^ w.length)) ≤ X :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (Nat.mul_le_mul_left _ (Nat.mul_le_mul hw
        (Nat.pow_le_pow_right hW hw))))
    exact h.trans ((Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right hX1 h1))
  have hPv : Fintype.card (GradRd.flatPv T.gc.ltr P.PM.last).obj.ι ≤ N ^ (Ls * W ^ Ls) := by
    have h := cardLe_flatPv T.gc.ltr hN hW hU hL hUl hLl P.PM.last
    have hl : P.PM.last.length ≤ Ls := (length_last_le P.PM).trans hs
    exact h.trans (Nat.pow_le_pow_right hN (Nat.mul_le_mul hl (Nat.pow_le_pow_right hW hl)))
  have hN1 : 1 ≤ N ^ (Ls * W ^ Ls) := Nat.one_le_pow _ _ hN
  refine ⟨?_, ?_⟩
  · show Fintype.card ((GradRd.flatNobj T.gc T.inp es).obj.ι × (GradRd.flatPath T.gc.Rs P.PM).obj.ι) ≤ _
    rw [Fintype.card_prod]
    calc _ ≤ K ^ (d + 4) * X ^ redB Ls := Nat.mul_le_mul (hNo hes) (hPa P.PM hs)
      _ ≤ K ^ (d + 4) * X ^ redB Ls * N ^ (Ls * W ^ Ls) := Nat.le_mul_of_pos_right _ hN1
  · show Fintype.card (((GradRd.flatNobj T.gc T.inp es').obj.ι × (GradRd.flatPath T.gc.Rs P.PL).obj.ι) ×
        (GradRd.flatPv T.gc.ltr P.PM.last).obj.ι) ≤ _
    rw [Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hNo hes') (hPa P.PL hs')) hPv

variable (hz : 𝟙 z = 0) (hci : T.CutIns) {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot} {s₀ : Shape}
  {A₀ : ℕ → FM} (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) {tl₀ : List DSlot}
  {ex₀ : List (List MTok × List MTok)} {bas : List ℕ}
  (hb₀ : RowsEnc.BasisOK (s := s₀.extend tl₀ ex₀) (A := s₀.extendA A₀ tl₀) bas)

/-- The number of decoding slots at a pair of cut paths is at most `2 * Na * (E + 1) ^ Wa`. -/
theorem length_decTlAt_le {Na Wa E : ℕ} (hE : s₀.eall.length ≤ E) (rℓ : ℕ) (Mℓ cv : FM)
    (lx ly : List (Option (Bool ⊕ Empty))) (i k : T.br.I) (p q : List T.br.I)
    (hA : ∀ h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 =
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2,
      Fintype.card (T.ansSrc (T.ansPaths h)).ι ≤ Na ∧ Fintype.card (T.ansTgt (T.ansPaths h)).ι ≤ Na ∧
        (∀ u, wleaves ((T.ansSrc (T.ansPaths h)).P u) ≤ Wa) ∧ ∀ v, wleaves ((T.ansTgt (T.ansPaths h)).P v) ≤ Wa) :
    (T.decTlAt hz hci hF hk hb₀ rℓ Mℓ cv lx ly i k p q).length ≤ 2 * Na * (E + 1) ^ Wa := by
  unfold decTlAt
  split_ifs with h
  · obtain ⟨hcS, hcT, hlS, hlT⟩ := hA h
    have hblk : ∀ (Q : PObj (genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))))
        (r : Q.ι), wleaves (Q.P r) ≤ Wa →
        (encBlocks s₀ bas ((extData G R D hz O).flatCat.ol (real (gl (extR G R D z O) (extD G R D z O))
          (Q.P r)))).length ≤ (E + 1) ^ Wa := fun Q r hr => by
      refine (RowsRd.encBlocks_length_le s₀ bas _).trans ?_
      rw [ol_extData_len hz]
      exact (Nat.pow_le_pow_left (Nat.succ_le_succ hE) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
    rw [List.length_append]
    have h1 := length_flatMap_le (Finset.univ : Finset (T.ansTgt (T.ansPaths h)).ι).toList (fun v =>
      (encBlocks s₀ bas ((extData G R D hz O).flatCat.ol (real (gl (extR G R D z O) (extD G R D z O))
        ((T.ansTgt (T.ansPaths h)).P v)))).map (T.decFacL hz hci hF hk hb₀ rℓ Mℓ ly i k q (T.ansPaths h) v))
      (M := (E + 1) ^ Wa) fun v _ => by rw [List.length_map]; exact hblk _ v (hlT v)
    have h2 := length_flatMap_le (Finset.univ : Finset (T.ansSrc (T.ansPaths h)).ι).toList (fun u =>
      (encBlocks s₀ bas ((extData G R D hz O).flatCat.ol (real (gl (extR G R D z O) (extD G R D z O))
        ((T.ansSrc (T.ansPaths h)).P u)))).map (T.decFacR hz hci hF hk hb₀ cv lx i k p (T.ansPaths h) u))
      (M := (E + 1) ^ Wa) fun u _ => by rw [List.length_map]; exact hblk _ u (hlS u)
    rw [Finset.length_toList, Finset.card_univ] at h1 h2
    have m1 := Nat.mul_le_mul_right ((E + 1) ^ Wa) hcT
    have m2 := Nat.mul_le_mul_right ((E + 1) ^ Wa) hcS
    have e : 2 * Na * (E + 1) ^ Wa = Na * (E + 1) ^ Wa + Na * (E + 1) ^ Wa := by ring
    omega
  · exact Nat.zero_le _

/-- **The number of the decoding slots** of the columns `cols` and the tested word `yw`, when the cut paths of the
column words and of the tested word have at most `U` letters, the bent normal forms at equal irreducible strings
have at most `Na` summands of at most `Wa` leaves, and the encoding blocks are formed at a skeleton of at most `E`
entries of its decompositions. -/
theorem length_decTl_le {Na Wa E U : ℕ} (hE : s₀.eall.length ≤ E) (rℓ : ℕ) (Mℓ : FM) (cv : ℕ → FM)
    (cols : List (ℕ × List ℕ)) (yw : List ℕ)
    (hU : ∀ y ∈ cols, (Cut.flatW (rnest (carrierWord G R D z y.2))).length ≤ U)
    (hUw : (Cut.flatW (rnest (carrierWord G R D z yw))).length ≤ U)
    (hA : ∀ y ∈ cols, ∀ (i k : T.br.I) (p q : List T.br.I),
      p.length = (Cut.flatW (rnest (carrierWord G R D z y.2))).length - 1 →
      q.length = (Cut.flatW (rnest (carrierWord G R D z yw))).length - 1 →
      ∀ h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest (carrierWord G R D z y.2))) i k p).map hci.ιc))).map
          (FactorsC.cl T.gc.Φ))).2 =
        (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
          ((GradRd.cutLsI T.br (Cut.flatW (rnest (carrierWord G R D z yw))) i k q).map hci.ιc))).map
            (FactorsC.cl T.gc.Φ))).2,
      Fintype.card (T.ansSrc (T.ansPaths h)).ι ≤ Na ∧ Fintype.card (T.ansTgt (T.ansPaths h)).ι ≤ Na ∧
        (∀ u, wleaves ((T.ansSrc (T.ansPaths h)).P u) ≤ Wa) ∧ ∀ v, wleaves ((T.ansTgt (T.ansPaths h)).P v) ≤ Wa) :
    (T.decTl hz hci hF hk hb₀ rℓ Mℓ cv cols yw).length ≤
      cols.length * (T.nI * T.nI * ((T.nI + 1) ^ U * ((T.nI + 1) ^ U * (2 * Na * (E + 1) ^ Wa)))) := by
  unfold decTl
  refine length_flatMap_le _ _ fun y hy => ?_
  have hc : (Finset.univ : Finset (T.br.I × T.br.I)).toList.length = T.nI * T.nI := by
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod, card_brI]
  refine (length_flatMap_le _ _ (M := (T.nI + 1) ^ U * ((T.nI + 1) ^ U * (2 * Na * (E + 1) ^ Wa)))
    fun ik _ => ?_).trans (by rw [hc])
  refine (length_flatMap_le _ _ (M := (T.nI + 1) ^ U * (2 * Na * (E + 1) ^ Wa)) fun p hp => ?_).trans
    (Nat.mul_le_mul_right _ ((T.length_idxLists_le _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (hU y hy))))
  refine (length_flatMap_le _ _ (M := 2 * Na * (E + 1) ^ Wa) fun q hq => ?_).trans
    (Nat.mul_le_mul_right _ ((T.length_idxLists_le _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hUw)))
  exact T.length_decTlAt_le hz hci hF hk hb₀ hE rℓ Mℓ (cv y.1) _ _ ik.1 ik.2 p q
    (hA y hy ik.1 ik.2 p q (T.length_of_mem_idxLists hp) (T.length_of_mem_idxLists hq))

end GradTab

end Tab

/-! ### The slots of the column part and the decoding slots at a completion -/

/-- The number of row descriptions is `1 + nc² + 2 nc + nL`. -/
theorem length_rowDs (nc nL : ℕ) : (rowDs nc nL).length = 1 + nc * nc + 2 * nc + nL := by
  unfold rowDs
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range]
  rw [length_flatMap_eqLen _ (c := nc) (fun a => by simp), length_flatMap_eqLen _ (c := nc) (fun a => by simp)]
  simp only [List.length_range, List.length_cons, List.length_nil]

/-- **The bound on the slots of the column part**: `k` basis columns, six slots, `nc` columns and `M` coefficients for
each of the `1 + nc² + 2 nc + nL` rows. -/
def colPreB (k nc nL M : ℕ) : ℕ := k + 6 + nc + (1 + nc * nc + 2 * nc + nL) * M

/-- The bound on the column slots is monotone in all its arguments. -/
theorem colPreB_mono {k k' nc nc' nL nL' M M' : ℕ} (hk : k ≤ k') (hc : nc ≤ nc') (hL : nL ≤ nL') (hM : M ≤ M') :
    colPreB k nc nL M ≤ colPreB k' nc' nL' M' := by
  unfold colPreB
  have h1 := Nat.mul_le_mul hc hc
  have h2 : (1 + nc * nc + 2 * nc + nL) * M ≤ (1 + nc' * nc' + 2 * nc' + nL') * M' := Nat.mul_le_mul (by omega) hM
  omega

/-- **The bound on the decoding slots**: for `nc` columns, `nI` bridge indices, cut paths of at most `U` letters,
bent normal forms of at most `Na` summands of at most `Wa` leaves, and a skeleton within `B`. -/
def decPartB (nc nI U Na Wa B : ℕ) : ℕ :=
  nc * (nI * nI * ((nI + 1) ^ U * ((nI + 1) ^ U * (2 * Na * (B * B * B + 1) ^ Wa))))

section GenColTl

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C} {r : FlatCat d} {eta : FM} {cc : CycCode} [NeZero cc.2.2.1] {cL : Bool → ℕ}
  {iota : OddSort (2 ^ (cc.1 + 1)) → FM}

/-- **The number of the slots of the column part of a column table**: the basis columns, six slots, the columns and
`M` coefficients for every row of the column form. -/
theorem length_colTl_colPreB (T : FlatTab r eta cc cL iota) (k : ℕ) (t : ℕ → ℂ) :
    (T.colTl k t).length = colPreB k T.cols.length (oddLeafD cc).length T.M := by
  rw [T.length_colTl]
  show k + 6 + T.cols.length + (rowDs T.cols.length (oddLeafD cc).length).length * T.M = _
  rw [length_rowDs]
  rfl

end GenColTl

section Supply

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (symMoveGens e R D (listedGens Gs)))
  (inp : GradedInputs (symMoveGens e R D (listedGens Gs)) gc) [Fintype inp.ι]
  {x : OddInts} {c : SheetCode} {w : PrimCert} (I : OddColumnInputs x c w Od G₀)
  (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
    (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))
  (hz : 𝟙 z = 0)
  (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))).length)
  (RT : I.RealTable)
  (T : GradTab (tcSymReal Od G₀ e) R D z
    (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))) Gs)
  (hci : T.CutIns)
  (hk : 0 < F.k) (N₀ : ℕ) {prm : PairInts} {bnd : SkelInts → ℕ}

local notation "OO" => natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))
local notation "LL" => ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl
local notation "CT" => CarrierLetters.flatTab RT (LL) hk
local notation "CW" => carrierWord (tcSymReal Od G₀ e) R D z
local notation "LAY" => colLayOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀

/-- The column table has one column for each representative, plus one. -/
theorem length_colsCT : (CT).cols.length = RT.reps.length + 1 := by
  show ((LL).colsOf RT).length = _
  unfold CarrierLetters.colsOf
  rw [List.length_cons, List.length_map]

/-- The number of column slots is the column slot bound at the reference dimension, columns, leaves
    and size. -/
theorem length_colPre (s₀ : Shape) (A₀ : ℕ → FM) :
    (colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀).length =
      colPreB s₀.kdim (CT).cols.length (oddLeafD I.cc).length (CT).M :=
  length_colTl_colPreB (CT) s₀.kdim (s₀.trL A₀)

/-- **The slots of the column part number at most `colPreB`** (for Theorem 44.4): at a skeleton of reference
dimension `F.k ≤ kB`, at most `tabN + 1` columns, `mB + 1` terms per row and at most `G1` generators of the palette. -/
theorem length_colPre_le {kB mB G1 : ℕ} (hkB : F.k ≤ kB) (hm : I.m ≤ mB) (hg : (oddGens I.cc).length ≤ G1)
    (s₀ : Shape) (A₀ : ℕ → FM) (hks : s₀.kdim = F.k) :
    (colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀).length ≤
      colPreB kB (I.tabN + 1) (2 * G1 + 2 * x.2.1) (mB + 1) := by
  have e₀ := length_colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀
  have h1 : (CT).cols.length ≤ I.tabN + 1 := by
    rw [length_colsCT]
    exact Nat.succ_le_succ RT.len_le
  have h2 : (oddLeafD I.cc).length ≤ 2 * G1 + 2 * x.2.1 := by
    rw [length_oddLeafD (cc := I.cc), ← I.period_eq]
    omega
  have h3 : (CT).M ≤ mB + 1 := Nat.succ_le_succ hm
  have h0 : s₀.kdim ≤ kB := hks ▸ hkB
  exact e₀.le.trans (colPreB_mono h0 h1 h2 h3)

/-- **The decoding slots number at most `decPartB`** (for Theorem 44.4): at a skeleton within `B`, when the
cut paths of the column words and of the tested word have at most `U` letters and the bent normal forms at equal
irreducible strings have at most `Na` summands of at most `Wa` leaves. -/
theorem length_decPart_le {U Na Wa nI : ℕ} (hnI : T.nI ≤ nI) (s₀ : Shape) (A₀ : ℕ → FM)
    (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀)
    (hU : ∀ y ∈ (LAY s₀).2.1, (Cut.flatW (rnest (CW y.2))).length ≤ U)
    (hUw : (Cut.flatW (rnest (CW (LAY s₀).toRows.2.2.1))).length ≤ U)
    (hA : ∀ y ∈ (LAY s₀).2.1, ∀ (i k : T.br.I) (p q : List T.br.I),
      p.length = (Cut.flatW (rnest (CW y.2))).length - 1 →
      q.length = (Cut.flatW (rnest (CW (LAY s₀).toRows.2.2.1))).length - 1 →
      ∀ h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest (CW y.2))) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 =
        (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
          ((GradRd.cutLsI T.br (Cut.flatW (rnest (CW (LAY s₀).toRows.2.2.1))) i k q).map hci.ιc))).map
            (FactorsC.cl T.gc.Φ))).2,
      Fintype.card (T.ansSrc (T.ansPaths h)).ι ≤ Na ∧ Fintype.card (T.ansTgt (T.ansPaths h)).ι ≤ Na ∧
        (∀ u, wleaves ((T.ansSrc (T.ansPaths h)).P u) ≤ Wa) ∧ ∀ v, wleaves ((T.ansTgt (T.ansPaths h)).P v) ≤ Wa) :
    (decPart Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF).length ≤
      decPartB (I.tabN + 1) nI U Na Wa (bnd prm.skel) := by
  obtain ⟨-, -, -, -, -, hE⟩ := strip_bounds hF.bound
  have h := T.length_decTl_le hz hci hF hk (basisOK_colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀) hE
    (litQ I.cc * litQ I.cc) (CT).dec (colVal Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀) (LAY s₀).2.1
    (LAY s₀).toRows.2.2.1 hU hUw hA
  refine h.trans ?_
  have hc : (LAY s₀).2.1.length ≤ I.tabN + 1 := by
    show (layColsC s₀.mats.length s₀.kdim (CT).cols).length ≤ _
    unfold layColsC
    rw [List.length_map, List.length_zipIdx, length_colsCT]
    exact Nat.succ_le_succ RT.len_le
  unfold decPartB
  have e1 : T.nI * T.nI ≤ nI * nI := Nat.mul_le_mul hnI hnI
  have e2 : (T.nI + 1) ^ U ≤ (nI + 1) ^ U := Nat.pow_le_pow_left (Nat.succ_le_succ hnI) _
  exact Nat.mul_le_mul hc (Nat.mul_le_mul e1 (Nat.mul_le_mul e2 (Nat.mul_le_mul e2 le_rfl)))

/-- **Hypothesis `hN` of the completion** (Theorems 44.4 and 45.2): the skeleton, the column
part and the decoding slots fit below `N₀` as soon as `B + colPreB + decPartB ≤ N₀` for the index bound `B` of the
skeleton. -/
theorem hN_of_sizes {kB mB G1 U Na Wa nI : ℕ} (hkB : F.k ≤ kB) (hm : I.m ≤ mB) (hg : (oddGens I.cc).length ≤ G1)
    (hnI : T.nI ≤ nI)
    (hU : ∀ s₀ : Shape, ∀ y ∈ (LAY s₀).2.1, (Cut.flatW (rnest (CW y.2))).length ≤ U)
    (hUw : ∀ s₀ : Shape, (Cut.flatW (rnest (CW (LAY s₀).toRows.2.2.1))).length ≤ U)
    (hA : ∀ s₀ : Shape, ∀ y ∈ (LAY s₀).2.1, ∀ (i k : T.br.I) (p q : List T.br.I),
      p.length = (Cut.flatW (rnest (CW y.2))).length - 1 →
      q.length = (Cut.flatW (rnest (CW (LAY s₀).toRows.2.2.1))).length - 1 →
      ∀ h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest (CW y.2))) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 =
        (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
          ((GradRd.cutLsI T.br (Cut.flatW (rnest (CW (LAY s₀).toRows.2.2.1))) i k q).map hci.ιc))).map
            (FactorsC.cl T.gc.Φ))).2,
      Fintype.card (T.ansSrc (T.ansPaths h)).ι ≤ Na ∧ Fintype.card (T.ansTgt (T.ansPaths h)).ι ≤ Na ∧
        (∀ u, wleaves ((T.ansSrc (T.ansPaths h)).P u) ≤ Wa) ∧ ∀ v, wleaves ((T.ansTgt (T.ansPaths h)).P v) ≤ Wa)
    (hN₀ : bnd prm.skel + colPreB kB (I.tabN + 1) (2 * G1 + 2 * x.2.1) (mB + 1) +
      decPartB (I.tabN + 1) nI U Na Wa (bnd prm.skel) ≤ N₀) :
    ∀ (s₀ : Shape) (A₀ : ℕ → FM)
      (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀),
      s₀.mats.length + (colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀ ++
        decPart Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF).length ≤ N₀ := by
  intro s₀ A₀ hF
  obtain ⟨hmats, -⟩ := strip_bounds hF.bound
  have h1 := length_colPre_le Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk hkB hm hg s₀ A₀ hF.kdim
  have h2 := length_decPart_le Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ hnI s₀ A₀ hF (hU s₀) (hUw s₀)
    (hA s₀)
  rw [List.length_append]
  omega

end Supply

end SymPlGH.Decision.Compile.Bal.OddCol
