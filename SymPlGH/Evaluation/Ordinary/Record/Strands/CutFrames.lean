module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GaugeTags
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardPorts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PureCups
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PureCupTuples

/-!
# The frames at the cut

Lemma 17.27 (a line). Take a gauge of the regular fibre in which the families of the tags are diagonal
(`GaugeTags`), each tag of `A` rank one at a pair of labels (the product is the identity on its corner) and
a typed `X` with one projection index. The frames at the cut put a coordinate on an index tuple that its cup partner
carries with the strands reversed (`cutTup`): a line on the zero tuple; `A` on the key of its left label and its tag on
the first strand and the key of its right label and the partner tag on the second, the partner tags an involution
(`ιA`); a typed `X` on its number with its labels in the order of the upward `X` on the multiplicity strand, and zero on
the other strands; any other letter on its tuple of the gauge. These are graded frames on supports with the grades of
the gauge (`cutFr`). The coordinates carry their tags in them (`cutTagCoords`), they are on index tuples (`cutFr_B`),
and the grade and the tuple of a coordinate determine it at its labels (`cut_htotL`); either strand of `A` with the
left label determines it (`cut_hAstrand`). When every coordinate has a cup partner (of the partner tag on `A`, of the
same number on a typed `X`), the lines step back by their duals and the frames of `X` reverse their transitions, the
supports are dual under the reversal of the strands (`cut_hspDual`); when the cup of every letter is the matching of the
cup partners in the coordinates of the gauge, the pure cups have their form in these frames (`cut_pureCupForm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Cut

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {n : ℕ} [NeZero n] {d : ℕ} (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (gg : FibreGauge R)
  (σ' : Fin T.letters → ι)
  {Gy : Option ι → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
  {M : Option ι → ℕ} (grOf : ∀ y, Gy y → G) (tagged : Option ι → Prop)
  (fam : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y)
  (mult : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin (M y))
  (tagIx : ∀ x : Fin T.letters, Fin d → Gy (someL σ' x))
  (enc : ∀ x : Fin T.letters, J₀ × J₀ × Gy (someL σ' x) × Fin (M (someL σ' x)) ↪ Fin n)
  (encA : ∀ x : Fin T.letters, J₀ × Gy (someL σ' x) ↪ Fin n) {K : ℕ} (encX : J₀ × J₀ × Fin K ↪ Fin n)
  (hK : ∀ y, M y ≤ K) (ιA : ∀ y, Gy y → Gy y)
  (ptX : ∀ x : Fin T.letters, Fin d →
    Matrix (Fin (pdim (P.gauge gg).fibre (someL σ') x)) (Fin (pdim (P.gauge gg).fibre (someL σ') x)) ℂ)

/-- **The index tuple of a coordinate at the cut**: the zero tuple on a line; on `A` the key of its left label and its
tag on the first strand and the key of its right label and the partner tag on the second; on a typed `X` its number
with its labels in the order of the upward `X` on the multiplicity strand and zero on the other strands; on any other
letter its tuple of the gauge. -/
def cutTup (x : Fin T.letters) (l l' : J₀) (i : (P.gauge gg).fibre.Idx (.letter (someL σ' x)) l l')
    (j : Fin (sOf ρ x)) : Fin n :=
  match letterOf ρ x with
  | some (.line _ _) => 0
  | some .even => if j.val = 0 then encA x (l, fam _ l l' i) else encA x (l', ιA _ (fam _ l l' i))
  | some (.odd b) => if j.val = multIdx b then
      encX ((if b then l' else l), (if b then l else l'), Fin.castLE (hK _) (mult _ l l' i)) else 0
  | none => enc x (l, l', fam _ l l' i, mult _ l l' i)

omit [DecidableEq G] in
/-- **The grade and the tuple of a coordinate at the cut determine it at its labels**: on `A` through the tag on its
first strand, the tags of `A` rank one; on a typed `X` through its number, `X` having one projection index (`hXone`); on
a line by its labels; elsewhere through the gauge. -/
theorem cutTup_inj (H : GaugeTags ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx)
    (hMA : M (someL σ' (ρ.letter .even)) = 1)
    (hXone : ∀ (b : Bool) (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter (.odd b)))) l l'),
      fam _ l l' i = fam _ l l' j)
    (x : Fin T.letters) (l l' : J₀) (i j : (P.gauge gg).fibre.Idx (.letter (someL σ' x)) l l')
    (_ : gaugeGr ρ trXL P gg σ' grOf fam x l l' i = gaugeGr ρ trXL P gg σ' grOf fam x l l' j)
    (ht : cutTup ρ P gg σ' fam mult enc encA encX hK ιA x l l' i =
      cutTup ρ P gg σ' fam mult enc encA encX hK ιA x l l' j) : i = j := by
  rcases h : letterOf ρ x with _ | y
  · have e := congrFun ht ⟨0, sOf_pos ρ x⟩
    simp only [cutTup, h] at e
    have e' := (enc x).injective e
    simp only [Prod.mk.injEq, true_and] at e'
    exact H.mult _ l l' i j e'.1 e'.2
  · cases y with
    | line r b =>
      obtain rfl := letterOf_eq_some ρ h
      have hc : Fintype.card ((P.gauge gg).fibre.Idx
          (.letter (someL σ' (ρ.letter (CompiledLetter.ofLine (r, b))))) l l') ≤ 1 := by
        rw [H.lines (r, b)]
        split <;> omega
      exact (Fintype.card_le_one_iff_subsingleton.mp hc).elim i j
    | even =>
      obtain rfl := letterOf_eq_some ρ h
      have e := congrFun ht ⟨0, sOf_pos ρ _⟩
      simp only [cutTup, letterOf_letter, ↓reduceIte] at e
      have e' := (encA _).injective e
      simp only [Prod.mk.injEq, true_and] at e'
      have hsub : Subsingleton (Fin (M (someL σ' (ρ.letter .even)))) := by
        rw [hMA]
        infer_instance
      exact H.mult _ l l' i j e' (Subsingleton.elim _ _)
    | odd b =>
      obtain rfl := letterOf_eq_some ρ h
      have hb : multIdx b < sOf ρ (ρ.letter (.odd b)) := by
        rw [sOf_odd]
        unfold multIdx
        split <;> omega
      have e := congrFun ht ⟨multIdx b, hb⟩
      simp only [cutTup, letterOf_letter, ↓reduceIte] at e
      have e' := encX.injective e
      simp only [Prod.mk.injEq, true_and] at e'
      exact H.mult _ l l' i j (hXone b l l' i j) (Fin.castLE_injective _ e')

/-- **The frames at the cut**: every coordinate on its tuple at the cut (`cutTup`), graded by `gaugeGr`. -/
def cutFr (H : GaugeTags ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx)
    (hMA : M (someL σ' (ρ.letter .even)) = 1)
    (hXone : ∀ (b : Bool) (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter (.odd b)))) l l'),
      fam _ l l' i = fam _ l l' j) :
    GradedFramesOn (P.gauge gg).fibre (someL σ') G n (sOf ρ) :=
  tupleFramesOn (P.gauge gg).fibre (someL σ') (sOf ρ) (gaugeGr ρ trXL P gg σ' grOf fam)
    (cutTup ρ P gg σ' fam mult enc encA encX hK ιA)
    (cutTup_inj ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc encA encX hK ιA H hMA hXone)
    (gaugeFr ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc H).det (sOf_pos ρ)

variable (H : GaugeTags ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx)
  (hMA : M (someL σ' (ρ.letter .even)) = 1)
  (hXone : ∀ (b : Bool) (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter (.odd b)))) l l'),
    fam _ l l' i = fam _ l l' j)

set_option hygiene false in
local notation "CFr" =>
  (cutFr ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc encA encX hK ιA H hMA hXone)

set_option hygiene false in
local notation "CTup" => (cutTup ρ P gg σ' fam mult enc encA encX hK ιA)

end Cut

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
