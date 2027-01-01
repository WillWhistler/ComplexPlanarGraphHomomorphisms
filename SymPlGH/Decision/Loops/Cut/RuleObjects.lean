module

public import SymPlGH.Decision.Loops.Cut.GradingSharp
public import SymPlGH.Decision.Spaces.Graded.GChecks

/-!
# Objects of bounded chain length at a simple unit as chain rows (Section 44)

Theorem 44.4 (conversely an object supported at `o` with chain length at most `b` embeds in a sum of
alphabet words ...; rules and input letters ... The middle column consists of cut paths of trivial formal label in
the loop group. Each use takes the derivation of the count map and the neutral bound): an object of
the corner of the natural
category at `o_a` whose underlying range has chain length at most `b` embeds isometrically in a sum of uncut chain
words
of length at most `b` restricted to `o_a` at both ends (`chainRow_of_CL`), since it is absorbed by `o_a` on both
sides.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Compile.Bal

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {g : LoopGraph} (Od : OddDetectorData d)
  {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (oN i)} {o_orth : ∀ i j, i ≠ j → oN i ≫ oN j = 0}
  {o_sum : ∑ i, oN i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, oN i ≫ z (g.part (cls i)) = oN i}
  {U : Bool → NaturalCat Od.Xs} {k ℓ : ℕ} (a : Fin m) [Fact (UnitProj (naturalDagger Od.Xs) (oN a))]
  (F : CutFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k ℓ)
  (sums : HasOrthSums (naturalDagger Od.Xs))

include F sums in
/-- **An object of the corner at `o_a` of chain length at most `b` is a chain row of length `b`** (Section 44): it
embeds isometrically in a sum of uncut chain words of length at most `b`, and it is absorbed by `o_a` on both sides,
so the embedding factors through the restrictions of these words to `o_a` at both ends. -/
theorem chainRow_of_CL (Q : Corner (naturalDagger Od.Xs) (oN a)) {b : ℕ}
    (hCL : (F.chainLengths sums).CL Q.obj b) :
    ChainRow Od a (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) Q) b := by
  set S := oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U with hSdef
  obtain ⟨ws', hws', hR⟩ := F.CL_uncut sums hCL
  have hl : lact (unitK (naturalDagger Od.Xs) (oN a)) Q.obj = 𝟙 _ := lact_corner Q
  have hr : ract (unitK (naturalDagger Od.Xs) (oN a)) Q.obj = 𝟙 _ := ract_corner Q
  have hR2 : RowIso (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)) Q.obj
      (fun w' => cmpRange (oN a) (S.uncut w')) ws' :=
    RowIso.factor (fun w' => cmpι (oN a) (S.uncut w')) (fun w' f => by
      rw [cmpι_proj]
      unfold cproj
      rw [← Category.assoc, ← lact_natural, hl, Category.id_comp, ← ract_natural, hr, Category.id_comp]) hR
  exact ⟨ws', hws', (RowIso.to_corner Q.property (fun w' => (cmp (oN a) (uncutW Od w')).property) hR2).incl⟩

include F sums in
/-- Chain length moves back along an isometry. -/
theorem CL_of_isometry {A B : TargetRanges (naturalDagger Od.Xs)} {e : A ⟶ B}
    (he : IsIsometry (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)) e) {b : ℕ}
    (h : (F.chainLengths sums).CL B b) : (F.chainLengths sums).CL A b := by
  obtain ⟨Ws, hWs, hR⟩ := (F.CL_iff sums).1 h
  exact (F.CL_iff sums).2 ⟨Ws, hWs, RowIso.comp he hR⟩

/-! ### Products of cut paths at `o_a` -/

section Strings

variable {ι : Type} (Xp : ι → List (Tok m Od.Γ)) (P Pb : ι → Corner (naturalDagger Od.Xs) (oN a))

/-- The reversed product of corner objects (the conjugate of a product of grading letters). -/
def cornerRev : List ι → Corner (naturalDagger Od.Xs) (oN a)
  | [] => 𝟙_ _
  | x :: v => cornerRev v ⊗ Pb x

variable {Od a Xp P Pb}

end Strings

/-! ### The strands of strings of grading letters at `o_a` -/

section Strands

variable {κ : Type} {Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN a)))}
  {Dl : Bool → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN a)))}
  {G : ∀ X Y : Word (Bool ⊕ κ),
    Set (real (gl (aR Od a Rm) (aD Od a Dl)) X ⟶ real (gl (aR Od a Rm) (aD Od a Dl)) Y)}
  {Φ : Factors} (ltr : GLetter Φ.n → GLetS (d := DaggerKaroubi.monoidalDagger
    (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))) G)
  {P Pb : GLetter Φ.n → Corner (naturalDagger Od.Xs) (oN a)}

variable {Od a ltr}

end Strands

end SymPlGH.Decision.Loops.Cut
