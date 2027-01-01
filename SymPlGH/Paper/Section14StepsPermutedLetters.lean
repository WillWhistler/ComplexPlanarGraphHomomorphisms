module

public import SymPlGH.Paper.Section14StepsPermutedStrings
public import SymPlGH.Paper.Section14StepsNumberedMultiplicities

/-!
# Numbered strings of wires passed with permutations, and their duals (Lemma 14.38(b), (c))

A numbered letter (`PermLetter`): a wire `X` that the family passes with a permutation `π` (Step P),
a projection `Θ` on `N ⊗ X` commuting with both actions, the right action through the passage
`P_{NX}` of the list wire, and its matching `λ`.

* `perm_string_multiplicity` (**Lemma 14.38(b)**): the multiplicity of `(γ, γ'')` in the string of two
  projections is `∑_{γ'} m(γ, γ') m'(γ', γ'')`;
* `PermLetter.concat`: the string of two letters, with the composed matching;
* `PermLetter.dual`: the dual letter, the mate `Θ^∨` on `N ⊗ X^∨`, the family passing `X^∨` with
  `π⁻¹`, with the inverse matching (Lemma 14.33);
* `permString_matching`, `dualPermString_matching` (**Lemma 14.38(c)**): a pure numbered string has the
  composite of the matchings of its letters, and its dual, the string of the duals of its letters in
  the reverse order, has the inverse bijection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsPermutedLetters

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsFamilyNumbering SymPlGH.Paper.StepsSingleParts
open SymPlGH.Paper.StepsNumberedStrings SymPlGH.Paper.StepsStringsFamily
open SymPlGH.Paper.StepsNumberedMultiplicities SymPlGH.Paper.StepsDualParts SymPlGH.Paper.StepsDualCarrier
open SymPlGH.Paper.StepsPermuted SymPlGH.Paper.StepsPermutedParts SymPlGH.Paper.StepsPermutedStrings
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))

/-! ### The multiplicities of a string -/

section Mult

variable {π π' : Equiv.Perm σ} {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  (K : PermPasses F π Y) (K' : PermPasses F π' Y')
  (eX : ∀ s, F.X s ≃ F.X (π s)) (eX' : ∀ s, F.X s ≃ F.X (π' s)) (eXs : ∀ s, F.X s ≃ F.X ((π' * π) s))

/-- **Lemma 14.38(b) for wires passed with permutations**: for projections `T` on `N ⊗ Y` and `Θ` on
`N ⊗ Y'` commuting with both actions, the string `(T ⊗ 1) P_Y⁻¹ (1 ⊗ Θ) P_Y` on `N ⊗ Y ⊗ Y'` commutes
with both actions through the passage of the list wire through the string, is a projection, and the
multiplicity of `(b, c)` in it is `∑_d m_T(b, d) m_Θ(d, c)`. -/
theorem perm_string_multiplicity (W : Wedderburn (famAlg R)) (T : Matrix (Fin k × Y) (Fin k × Y) ℂ)
    (hT : (famAlg R).Commutes (K.Pn sort R full eX) (K.Pn sort R full eX) T) (Tidem : T * T = T)
    (Θ : Matrix (Fin k × Y') (Fin k × Y') ℂ)
    (hΘ : (famAlg R).Commutes (K'.Pn sort R full eX') (K'.Pn sort R full eX') Θ) (Θidem : Θ * Θ = Θ) :
    (famAlg R).Commutes ((stringPasses K K').Pn sort R full eXs) ((stringPasses K K').Pn sort R full eXs)
        (reNg (T ⊗ₖ (1 : Matrix Y' Y' ℂ)) * strTg (K.Pn sort R full eX) Θ) ∧
      reNg (T ⊗ₖ (1 : Matrix Y' Y' ℂ)) * strTg (K.Pn sort R full eX) Θ *
          (reNg (T ⊗ₖ (1 : Matrix Y' Y' ℂ)) * strTg (K.Pn sort R full eX) Θ) =
        reNg (T ⊗ₖ (1 : Matrix Y' Y' ℂ)) * strTg (K.Pn sort R full eX) Θ ∧
      ∀ b c, pairMult (famAlg R) W ((stringPasses K K').Pn sort R full eXs)
        (LinearMap.range (reNg (T ⊗ₖ (1 : Matrix Y' Y' ℂ)) * strTg (K.Pn sort R full eX) Θ).mulVecLin) b c =
          ∑ d, pairMult (famAlg R) W (K.Pn sort R full eX) (LinearMap.range T.mulVecLin) b d *
            pairMult (famAlg R) W (K'.Pn sort R full eX') (LinearMap.range Θ.mulVecLin) d c := by
  set L := K.permPass sort R full eX
  set L' := K'.permPass sort R full eX'
  set LS := (stringPasses K K').permPass sort R full eXs
  have iso := LS.iso
  have co := LS.coiso
  have hρ : ∀ w, (famAlg R).InNum w → (famAlg R).ract LS.Pn w = rhoPass (famAlg R) LS.Pn w :=
    fun w _ => listPass_ract_eq_rho R LS w
  change (famAlg R).Commutes ((stringPasses K K').Pn sort R full eXs) _ _ ∧ _ ∧ _
  change ((stringPasses K K').Pn sort R full eXs)ᴴ * (stringPasses K K').Pn sort R full eXs = _ at iso
  change (stringPasses K K').Pn sort R full eXs * ((stringPasses K K').Pn sort R full eXs)ᴴ = _ at co
  change ∀ w, (famAlg R).InNum w → (famAlg R).ract ((stringPasses K K').Pn sort R full eXs) w =
    rhoPass (famAlg R) ((stringPasses K K').Pn sort R full eXs) w at hρ
  rw [stringPasses_Pn sort R full K K' eX eX' eXs] at iso co hρ ⊢
  exact string_multiplicity W (K.Pn sort R full eX) (K'.Pn sort R full eX') L.iso L.coiso L'.iso L'.coiso
    iso co (fun w _ => listPass_ract_eq_rho R L w) (fun w _ => listPass_ract_eq_rho R L' w) hρ T hT Tidem
    Θ hΘ Θidem

end Mult

/-! ### Numbered letters -/

/-- **A numbered letter of wires passed with permutations**: a wire `X` that the family passes with
`π`, a projection `Θ` on `N ⊗ X` commuting with both actions, and its matching `λ`. -/
structure PermLetter (W : Wedderburn (famAlg R)) where
  π : Equiv.Perm σ
  X : Type
  [fX : Fintype X]
  [dX : DecidableEq X]
  K : PermPasses F π X
  eX : ∀ s, F.X s ≃ F.X (π s)
  Θ : Matrix (Fin k × X) (Fin k × X) ℂ
  comm : (famAlg R).Commutes (K.Pn sort R full eX) (K.Pn sort R full eX) Θ
  idem : Θ * Θ = Θ
  lam : W.B ≃ W.B
  mult : ∀ b c, pairMult (famAlg R) W (K.Pn sort R full eX) (LinearMap.range Θ.mulVecLin) b c =
    if c = lam b then 1 else 0

attribute [instance] PermLetter.fX PermLetter.dX

variable {R full} {W : Wedderburn (famAlg R)}

/-- The labels of `L_s` and of `L_{π⁻¹(s)}` correspond. -/
def invX {π : Equiv.Perm σ} (eX : ∀ s, F.X s ≃ F.X (π s)) (s : σ) : F.X s ≃ F.X (π⁻¹ s) :=
  (Equiv.cast (congrArg F.X (by simp : s = π (π⁻¹ s)))).trans (eX (π⁻¹ s)).symm

/-- The labels of `L_s` and of `L_{π' π (s)}` correspond. -/
def strX {π π' : Equiv.Perm σ} (eX : ∀ s, F.X s ≃ F.X (π s)) (eX' : ∀ s, F.X s ≃ F.X (π' s)) (s : σ) :
    F.X s ≃ F.X ((π' * π) s) :=
  (eX s).trans (eX' (π s))

/-- **The string of two letters** (Lemma 14.38(b)): the family passes `X X'` with `π' π`, the projection
is `(Θ ⊗ 1) P_X⁻¹ (1 ⊗ Θ') P_X`, and the matching is `λ' ∘ λ`. -/
def PermLetter.concat (l m : PermLetter R full W) : PermLetter R full W where
  π := m.π * l.π
  X := l.X × m.X
  K := stringPasses l.K m.K
  eX := strX l.eX m.eX
  Θ := reNg (l.Θ ⊗ₖ (1 : Matrix m.X m.X ℂ)) * strTg (l.K.Pn sort R full l.eX) m.Θ
  comm := (perm_string_multiplicity R full l.K m.K l.eX m.eX (strX l.eX m.eX) W l.Θ l.comm l.idem m.Θ m.comm m.idem).1
  idem := (perm_string_multiplicity R full l.K m.K l.eX m.eX (strX l.eX m.eX) W l.Θ l.comm l.idem m.Θ m.comm m.idem).2.1
  lam := l.lam.trans m.lam
  mult := fun b c => by
    rw [string_mult_bij _ _ _ (perm_string_multiplicity R full l.K m.K l.eX m.eX (strX l.eX m.eX) W l.Θ l.comm l.idem m.Θ
      m.comm m.idem).2.2 m.lam m.mult b c, l.mult]
    simp only [Equiv.trans_apply, Equiv.symm_apply_eq]
    congr

/-- **The dual letter** (Lemma 14.33): the family passes the dual `X^∨` with `π⁻¹` by the mates, and the
mate `Θ^∨` has the inverse matching. -/
def PermLetter.dual (l : PermLetter R full W) : PermLetter R full W where
  π := l.π⁻¹
  X := l.X
  K := dualPasses l.K
  eX := invX l.eX
  Θ := cupMate (famAlg R) (l.K.Pn sort R full l.eX) l.Θ
  comm := (perm_dual_matching R l.K full l.eX (invX l.eX) W l.comm l.idem l.lam l.mult).1
  idem := cupMate_idem (l.K.permPass sort R full l.eX).proj (l.K.permPass sort R full l.eX).iso
    (l.K.permPass sort R full l.eX).coiso (l.K.permPass sort R full l.eX).unit (fam_unit_inNum R)
    (fun _ hx => theta_rho (fun w _ => listPass_ract_eq_rho R (l.K.permPass sort R full l.eX) w) l.comm hx)
    l.comm.1.1 l.idem
  lam := l.lam.symm
  mult := (perm_dual_matching R l.K full l.eX (invX l.eX) W l.comm l.idem l.lam l.mult).2

/-- **The string of a nonempty list of letters** `l, m₁, …, m_r`: `l (m₁ (⋯ m_r))`. -/
def permString : PermLetter R full W → List (PermLetter R full W) → PermLetter R full W
  | l, [] => l
  | l, m :: rest => l.concat (permString m rest)

/-- The composite of the matchings of the letters, the first letter applied first. -/
def permCompMatching : PermLetter R full W → List (PermLetter R full W) → W.B ≃ W.B
  | l, [] => l.lam
  | l, m :: rest => l.lam.trans (permCompMatching m rest)

theorem permString_lam (l : PermLetter R full W) (L : List (PermLetter R full W)) :
    (permString l L).lam = permCompMatching l L := by
  induction L generalizing l with
  | nil => rfl
  | cons m rest ih => simp only [permString, permCompMatching, PermLetter.concat, ih]

/-- **The dual of a string**: the string of the duals of its letters in the reverse order. -/
def dualPermString (l : PermLetter R full W) (L : List (PermLetter R full W)) : PermLetter R full W :=
  match (l :: L).reverse.map PermLetter.dual with
  | [] => l.dual
  | d :: ds => permString d ds

theorem permCompMatching_append (l : PermLetter R full W) (L : List (PermLetter R full W))
    (m : PermLetter R full W) :
    permCompMatching l (L ++ [m]) = (permCompMatching l L).trans m.lam := by
  induction L generalizing l with
  | nil => rfl
  | cons a rest ih => simp only [List.cons_append, permCompMatching, ih, Equiv.trans_assoc]

theorem permCompMatching_dual_reverse : ∀ (l : PermLetter R full W) (L : List (PermLetter R full W)),
    ∀ d ds, (l :: L).reverse.map PermLetter.dual = d :: ds →
      permCompMatching d ds = (permCompMatching l L).symm
  | l, [], d, ds, h => by
      simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | l, m :: rest, d, ds, h => by
      have e : (l :: m :: rest).reverse.map PermLetter.dual =
          (m :: rest).reverse.map PermLetter.dual ++ [l.dual] := by
        simp [List.reverse_cons]
      rw [e] at h
      obtain ⟨d', ds', h'⟩ : ∃ d' ds', (m :: rest).reverse.map PermLetter.dual = d' :: ds' := by
        cases hh : (m :: rest).reverse.map (PermLetter.dual (R := R) (full := full) (W := W)) with
        | nil => simp at hh
        | cons d' ds' => exact ⟨d', ds', rfl⟩
      rw [h', List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [permCompMatching_append, permCompMatching_dual_reverse m rest d' ds' h']
      simp only [permCompMatching]
      ext b
      simp [PermLetter.dual]

theorem dualPermString_lam (l : PermLetter R full W) (L : List (PermLetter R full W)) :
    (dualPermString l L).lam = (permCompMatching l L).symm := by
  unfold dualPermString
  split
  · rename_i h; simp at h
  · rename_i d ds h
    rw [permString_lam, permCompMatching_dual_reverse l L d ds h]

/-- **Lemma 14.38(c), the string**: a pure numbered string, the string of the letters `l, m₁, …, m_r`,
has the composite of their matchings. -/
theorem permString_matching (l : PermLetter R full W) (L : List (PermLetter R full W)) (b c : W.B) :
    pairMult (famAlg R) W ((permString l L).K.Pn sort R full (permString l L).eX)
      (LinearMap.range (permString l L).Θ.mulVecLin) b c =
        if c = permCompMatching l L b then 1 else 0 := by
  rw [(permString l L).mult, permString_lam]

/-- **Lemma 14.38(c), the dual**: the dual of a pure numbered string, the string of the duals of its
letters in the reverse order, each with the number of its letter, has the inverse bijection. -/
theorem dualPermString_matching (l : PermLetter R full W) (L : List (PermLetter R full W)) (c b : W.B) :
    pairMult (famAlg R) W ((dualPermString l L).K.Pn sort R full (dualPermString l L).eX)
      (LinearMap.range (dualPermString l L).Θ.mulVecLin) c b =
        if b = (permCompMatching l L).symm c then 1 else 0 := by
  rw [(dualPermString l L).mult, dualPermString_lam]

end SymPlGH.Paper.StepsPermutedLetters
