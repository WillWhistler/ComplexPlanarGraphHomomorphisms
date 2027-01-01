module

public import SymPlGH.Paper.Section14LeafF8OrbitAll
public import SymPlGH.Even.Direct.Route.RouteOpenInputs

/-!
# The permutations of the copies by the letters of the route, for `F₈` (Section 14)

The letters of the table permute the copies `D_v` of the class code (`routePerm`, the permutation of the variants by
the letter, which the twist of the typed datum reads through the copy reorders). For `F₈`, on the copies of the
orbit `{c₁, c₃}`: a letter of a carrier of odd half-degree, in either orientation, exchanges `c₁` and `c₃`; every
other letter fixes both.

* `routePerm_sourceVariant_odd`: a letter of a carrier of odd half-degree sends the variant of a source `u` to the
  variant of every source `w ≡ u + 2` (modulo `4`);
* `routePerm_sourceVariant_fix`: every other letter fixes the variant of every source.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LeafF8

open SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.CopyPartition SymPlGH.Record.Direct

section RoutePerm

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))

/-- A letter is a letter of a carrier of odd half-degree. -/
def IsOddCarrier (x : Letter) : Prop :=
  ∃ tag : RightCarryLabel period phasePeriod,
    keyAt (tableLetterIndex D DL DR) (defaultKey D DL DR C) x.1 = .inl (.inl tag) ∧ tag.power.val % 2 = 1

include fourier in
/-- **A letter of a carrier of odd half-degree exchanges `c₁` and `c₃`**: in either orientation it sends the variant
of a source `u` to the variant of every source `w ≡ u + 2` modulo `4`. -/
theorem routePerm_sourceVariant_odd (x : Letter) (hx : IsOddCarrier (DL := DL) (C := C) x)
    (u w : NativeSourceUnit period phasePeriod) (hw : w.val.val % 4 = (u.val.val + 2) % 4) :
    routePerm X x (sourceVariant D DL DR C u) = sourceVariant D DL DR C w := by
  obtain ⟨tag, hkey, hk⟩ := hx
  have h8 : 8 ∣ period := eight_dvd_of_torsion D fourier (C.torsion 1 1)
  have h8' : 8 ∣ phasePeriod := eight_dvd_of_torsion D fourier (C.phaseTorsion 1 1)
  have hs := odd_of_coprime h8' tag.start.property
  have huo := odd_of_coprime h8' u.property
  have law : tag.start.val.val % 4 = (2 * tag.power.val + tag.finish.val.val) % 4 :=
    (tag.property).of_dvd ((by norm_num : 4 ∣ 8).trans h8)
  have hsf := carryVariantPerm_sourceVariant D DL DR C X.fixed X.finite tag
  have hodd := carryVariantPerm_odd D DL DR C X.fixed X.finite fourier tag hk
  have eqm := sourceVariant_eq_of_mod D DL DR C fourier
  -- the permutation sends `u` to `w`
  have fwd : ∀ u w : NativeSourceUnit period phasePeriod, w.val.val % 4 = (u.val.val + 2) % 4 →
      carryVariantPerm D DL DR C X.fixed X.finite tag (sourceVariant D DL DR C u) = sourceVariant D DL DR C w := by
    intro u w hw
    have huo := odd_of_coprime h8' u.property
    by_cases hu : u.val.val % 4 = tag.start.val.val % 4
    · rw [eqm u tag.start hu, hsf, eqm tag.finish w (by omega)]
    · rw [hodd u (by omega), eqm tag.start w (by omega)]
  unfold routePerm tablePerm
  rw [hkey]
  dsimp only
  split_ifs
  · rw [Equiv.Perm.inv_eq_iff_eq, fwd w u (by omega)]
  · exact fwd u w hw

include fourier in
/-- **Every other letter fixes `c₁` and `c₃`**: a letter of a carrier of even half-degree, and every letter that is no
carrier, fixes the variant of every source. -/
theorem routePerm_sourceVariant_fix (x : Letter) (hx : ¬ IsOddCarrier (DL := DL) (C := C) x)
    (u : NativeSourceUnit period phasePeriod) :
    routePerm X x (sourceVariant D DL DR C u) = sourceVariant D DL DR C u := by
  unfold routePerm tablePerm
  generalize hk : keyAt (tableLetterIndex D DL DR) (defaultKey D DL DR C) x.1 = k
  rcases k with (tag | _ | _) | _
  · have heven : tag.power.val % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one tag.power.val with h | h
      · exact h
      · exact (hx ⟨tag, hk, h⟩).elim
    have fix := carryVariantPerm_even D DL DR C X.fixed X.finite fourier tag heven u
    dsimp only
    split_ifs
    · rw [Equiv.Perm.inv_eq_iff_eq, fix]
    · exact fix
  all_goals rfl

end RoutePerm

end SymPlGH.Paper.LeafF8
