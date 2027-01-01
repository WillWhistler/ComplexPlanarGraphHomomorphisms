module

public import SymPlGH.Decision.Bounded.Stab
public import SymPlGH.Decision.Compile.Bal.Univ.JointProof
public import SymPlGH.Decision.Bounded.Notation

/-!
# Jointly faithful ordinary readings from the simple units of the unit

Lemma 43.1: the endomorphisms of the unit in `𝒮` form a
commutative matrix star algebra on `K`. Its minimal projections act equally from both sides of every object by
naturality with the unit. Restriction to each summand is monoidal and the at most `k` restrictions together are
faithful. … Each summand is rigid with simple unit. Theorem 13.32 applies on each of its simple
components. The exchanged cups give ordinary
coordinates with standard cups, with dimension from `0` to `p` by the permutation Gram bound there. Thus there are at
most `k` ordinary readings which jointly detect equality (Theorem 13.32).

Let `K` be a `ℂ`-linear monoidal dagger category with faithful positive functionals and finite-dimensional Hom
spaces, with central letters `D` and conjugate cups `r, s` exchanged by the half-braiding, whose states on nonempty
words span at most `p ^ wlen` dimensions. The cut of a map of words to the corner of a unit
projection `o` (`Pair.cnMap`) carries the value of every diagram to its value in the corner (`cnMap_evalW`), so at a
simple unit the ordinary fibre of the corner (`Pair.exists_cornerFibre`) gives a reading of the maps of `K` carrying
diagram values to ordinary values, which kills exactly the maps killed by `o` and is unchanged by the left action of
`o` and annihilated by that of an orthogonal projection (`exists_cornerRead`). The unit is an orthogonal sum of at
most `dim End(𝟙)` simple units (`Pair.exists_simpleUnits`), and their readings together are jointly faithful
(`exists_jointRead`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Bounded

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres
open SymPlGH.IdempotentCompletion

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K]
variable {dK : MonoidalDagger K} {Dk : Bool → K} (Zk : CentralLetters Dk dK)
variable {r : 𝟙_ K ⟶ Dk false ⊗ Dk true} {s : 𝟙_ K ⟶ Dk true ⊗ Dk false}

section Cut

variable {o : 𝟙_ K ⟶ 𝟙_ K} [ho : Fact (UnitProj dK o)]

open scoped Notation.κ

/-- **The cut to the corner carries the value of a diagram to its value in the corner.** -/
theorem cnMap_evalW {G' : Word Bool → Word Bool → Type} (ev : ∀ {X Y}, G' X Y → (real Dk X ⟶ real Dk Y))
    {X Y : Word Bool} (Dg : Diagram (Std G') X Y) :
    κ (evalW Zk r s ev Dg) =
      evalW (cmpLetters o (rangeLetters dK Zk)) (ccup o (rngState dK r)) (ccup o (rngState dK s))
        (fun g => κ (ev g)) Dg := by
  induction Dg with
  | gen x =>
    cases x with
    | given g => rfl
    | coev b => cases b <;> exact cnMap_state Zk _
    | ev b => cases b <;> exact (cnMap_adjoint Zk _).trans (congrArg _ (cnMap_state Zk _))
    | flip a b => exact cnMap_hb Zk a b
  | id X => exact cnMap_id Zk X
  | assoc X Y W => exact cnMap_assoc Zk X Y W
  | unitL X => exact cnMap_leftUnitor Zk X
  | unitR X => exact cnMap_rightUnitor Zk X
  | comp f g ihf ihg => exact (cnMap_comp Zk _ _).trans (by rw [ihf, ihg]; rfl)
  | tensor f g ihf ihg => exact (cnMap_tensor Zk _ _).trans (by rw [ihf, ihg]; rfl)
  | adjoint f ih => exact (cnMap_adjoint Zk _).trans (by rw [ih]; rfl)

variable (o) in
/-- The cut to the corner as a linear map. -/
def cnLin (B B' : Word Bool) :
    (real Dk B ⟶ real Dk B') →ₗ[ℂ] (real (cnL dK Dk o) B ⟶ real (cnL dK Dk o) B') where
  toFun g := κ g
  map_add' f g := Corner.hom_ext' (by
    change cnU dK Dk o (f + g) = cnU dK Dk o f + cnU dK Dk o g
    simp only [cnU, Preadditive.add_comp, Preadditive.comp_add])
  map_smul' c f := Corner.hom_ext' (by
    change cnU dK Dk o (c • f) = c • cnU dK Dk o f
    simp only [cnU, Linear.smul_comp, Linear.comp_smul])

/-- **The left action of a projection orthogonal to `o` is cut to zero.** -/
theorem cnMap_lact_of_comp_eq_zero {f : 𝟙_ K ⟶ 𝟙_ K} (hf : f ≫ o = 0) {B B' : Word Bool}
    (y : real Dk B ⟶ real Dk B') : κ (lact f (real Dk B) ≫ y) = 0 := by
  apply Corner.hom_ext'
  change cnU dK Dk o (lact f (real Dk B) ≫ y) = 0
  unfold cnU
  have h1 : lact f (real Dk B) ≫ y ≫ (cnIso dK Dk o B').inv = (y ≫ (cnIso dK Dk o B').inv) ≫
      lact f ((real (cnL dK Dk o) B').obj.obj.X) := lact_natural f _
  have h0 : lact (0 : 𝟙_ K ⟶ 𝟙_ K) ((real (cnL dK Dk o) B').obj.obj.X) = 0 := by simp [lact]
  simp only [Category.assoc] at h1 ⊢
  rw [reassoc_of% h1, lact_comp, hf, h0]
  simp

/-- **The left action of `o` is cut to the identity.** -/
theorem cnMap_lact_self {B B' : Word Bool} (y : real Dk B ⟶ real Dk B') :
    κ (lact o (real Dk B) ≫ y) = κ y := by
  apply Corner.hom_ext'
  change cnU dK Dk o (lact o (real Dk B) ≫ y) = cnU dK Dk o y
  unfold cnU
  have h1 : lact o (real Dk B) ≫ y ≫ (cnIso dK Dk o B').inv = (y ≫ (cnIso dK Dk o B').inv) ≫
      lact o ((real (cnL dK Dk o) B').obj.obj.X) := lact_natural o _
  simp only [Category.assoc] at h1 ⊢
  rw [reassoc_of% h1, lact_comp, ho.out.idem]

end Cut

/-- **The ordinary reading of one simple-unit corner** (for Lemma 43.8): a dimension at most `p` and a linear reading
of the maps between words, carrying every diagram value to its ordinary value, vanishing only on maps killed by
`o`, unchanged by the left action of `o` and annihilated by the left action of a projection orthogonal to `o`. -/
theorem exists_cornerRead (rows : ∀ X : K, dK.toComplexDagger.RowState X)
    (fin : ∀ X Y : K, FiniteDimensional ℂ (X ⟶ Y)) (hc : ConjugateCups K dK Dk r s)
    (hex : s ≫ Zk.hb true (Dk false) = r) {o : 𝟙_ K ⟶ 𝟙_ K} (hs : SimpleUnit dK o) {p : ℕ}
    (hK : ∀ w : Word Bool, NoEmpty w → Module.finrank ℂ (𝟙_ K ⟶ real Dk w) ≤ p ^ wlen w) :
    ∃ (n : ℕ) (rd : ∀ U V : Word Bool, (real Dk U ⟶ real Dk V) →ₗ[ℂ] Word.Mat (fun _ => n) U V), n ≤ p ∧
      (∀ U V (f : real Dk U ⟶ real Dk V), rd U V f = 0 → f ≫ lact o (real Dk V) = 0) ∧
      (∀ {G' : Word Bool → Word Bool → Type} (ev : ∀ {X Y}, G' X Y → (real Dk X ⟶ real Dk Y))
        {X Y : Word Bool} (Dg : Diagram (Std G') X Y),
        rd X Y (evalW Zk r s ev Dg) = (ordinary n G' (fun g => rd _ _ (ev g))).read' Dg) ∧
      (∀ f : 𝟙_ K ⟶ 𝟙_ K, f ≫ o = 0 → ∀ U V (y : real Dk U ⟶ real Dk V), rd U V (lact f (real Dk U) ≫ y) = 0) ∧
      (∀ U V (y : real Dk U ⟶ real Dk V), rd U V (lact o (real Dk U) ≫ y) = rd U V y) := by
  have : Fact (UnitProj dK o) := ⟨hs.proj⟩
  obtain ⟨φ⟩ := exists_cornerFibre Zk rows fin hc hex hs hK
  have hn : symDim φ ≤ p := by
    let _ := symWordsSymmetric (cmpLetters o (rangeLetters dK Zk))
    exact φ.n_le
  refine ⟨symDim φ, fun U V => (wordRead φ U V).comp (cnLin Zk o U V), hn, ?_, ?_, ?_, ?_⟩
  · intro U V f hf
    have h0 : cnMap (dK := dK) (o := o) (Zk := Zk) f = 0 :=
      wordRead_injective φ U V (hf.trans (map_zero _).symm)
    exact comp_lact_of_cnMap_eq_zero Zk f h0
  · intro G' ev X Y Dg
    change wordRead φ X Y (cnMap (dK := dK) (o := o) (Zk := Zk) (evalW Zk r s ev Dg)) = _
    rw [cnMap_evalW Zk ev Dg]
    exact wordRead_evalW φ _ Dg
  · intro f hf U V y
    change wordRead φ U V (cnMap (dK := dK) (o := o) (Zk := Zk) (lact f (real Dk U) ≫ y)) = 0
    rw [cnMap_lact_of_comp_eq_zero Zk hf y, map_zero]
  · intro U V y
    change wordRead φ U V (cnMap (dK := dK) (o := o) (Zk := Zk) (lact o (real Dk U) ≫ y)) =
      wordRead φ U V (cnMap (dK := dK) (o := o) (Zk := Zk) y)
    rw [cnMap_lact_self Zk y]

/-- A word without empty subwords has positive length. -/
theorem wlen_pos_of_noEmpty {L : Type} : ∀ {w : Word L}, NoEmpty w → 0 < wlen w
  | .empty, h => (h : False).elim
  | .letter _, _ => Nat.one_pos
  | .tensor X Y, h => by
    have := wlen_pos_of_noEmpty (w := X) h.1
    show 0 < wlen X + wlen Y
    omega

/-- **At most `dim End(𝟙)` jointly faithful ordinary readings** (Lemma 43.1, ordinary fibres and their sizes): the
readings of the corners of the simple units of the unit. -/
theorem exists_jointRead (rows : ∀ X : K, dK.toComplexDagger.RowState X)
    (fin : ∀ X Y : K, FiniteDimensional ℂ (X ⟶ Y)) (hc : ConjugateCups K dK Dk r s)
    (hex : s ≫ Zk.hb true (Dk false) = r) {p : ℕ}
    (hK : ∀ w : Word Bool, 0 < wlen w → Module.finrank ℂ (𝟙_ K ⟶ real Dk w) ≤ p ^ wlen w) :
    ∃ J : JointRead Zk r s p, J.a ≤ Module.finrank ℂ (𝟙_ K ⟶ 𝟙_ K) := by
  classical
  obtain ⟨a, o, hs, horth, hsum, hle⟩ := exists_simpleUnits rows fin
  choose n rd hn hinj hev hcut hself using fun i =>
    exists_cornerRead Zk rows fin hc hex (hs i) fun w hw => hK w (wlen_pos_of_noEmpty hw)
  refine ⟨⟨a, n, hn, rd, ?_, fun i _ ev _ _ Dg => hev i ev Dg, o, ?_⟩, hle⟩
  · intro U V f hf
    have hz : ∀ i, f ≫ lact (o i) (real Dk V) = 0 := fun i => hinj i U V f (hf i)
    calc f = f ≫ lact (∑ i, o i) (real Dk V) := by rw [hsum]; simp [lact]
      _ = ∑ i, f ≫ lact (o i) (real Dk V) := by
          rw [SymPlGH.Decision.Compile.Bal.Model.lactK_sum, Preadditive.comp_sum]
      _ = 0 := Finset.sum_eq_zero fun i _ => hz i
  · intro i j U V y
    split_ifs with h
    · subst h
      exact hself i U V y
    · exact hcut j (o i) (horth i j h) U V y

end SymPlGH.Decision.Bounded
