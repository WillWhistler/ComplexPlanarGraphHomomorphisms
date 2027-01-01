module

public import SymPlGH.Problem.Marked.MarkedSuccessiveProbeRead

/-!
# The full supported read of the actual mixed probe cable

Numbered coefficients determine the surrounding table because
unlisted host assignments have the wrong shore. The probe
remains in its supplied supported chart throughout the read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH SymPlGH.CopyPartition
open scoped Matrix Classical Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Fintype D]
  {host : Fin a → Bool} {probe : Fin b → Bool}

local notation "Colour" => Fin l ⊕ Fin r

/-- A complete numbering and the exact read on that numbering give
all coefficients of the actual supported passage. -/
theorem wholeProbeChart_of_numbered
    (pins : I ↪ (Fin a → Colour)) (J : Matrix (Fin b → Colour) D ℂ)
    (complete : ∀ p, (∀ i, shoreSide (p i) = host i) → p ∈ Set.range pins)
    (G : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0)
    (M : Matrix (I×D) (D×I) ℂ) (embed : P.field.K →+* ℂ) (s : P.field.K)
    (read : ∀ u x : I, ∀ p q : Fin b → Colour,
      embed (G.table (Fin.append (pins u) q) (Fin.append p (pins x))) =
        embed s * (J * probeHostSlice M u x * Jᴴ) q p) :
    G.table.map embed = embed s • (orderedProductChart (physicalPinChart pins) J * M *
      (orderedProductChart J (physicalPinChart pins))ᴴ) := by
  let U := orderedProductChart (physicalPinChart pins) J
  let V := orderedProductChart J (physicalPinChart pins)
  ext y x
  obtain ⟨⟨siteOut,q⟩,rfl⟩ := (Fin.appendEquiv a b).surjective y
  obtain ⟨⟨p,siteIn⟩,rfl⟩ := (Fin.appendEquiv b a).surjective x
  change embed (G.table (Fin.append siteOut q) (Fin.append p siteIn)) =
    embed s * (U*M*Vᴴ) (Fin.append siteOut q) (Fin.append p siteIn)
  by_cases out : siteOut ∈ Set.range pins
  · obtain ⟨u,rfl⟩ := out
    by_cases input : siteIn ∈ Set.range pins
    · obtain ⟨x,rfl⟩ := input
      exact (read u x p q).trans (congrArg (embed s * ·) (orderedProbeChart_read pins J M u x p q).symm)
    · have wrong : ¬ ∀ i, shoreSide (Fin.append p siteIn i) = Fin.append probe host i := by
        intro fits
        apply input
        apply complete
        intro j
        simpa only [Fin.append_right] using fits (Fin.natAdd b j)
      have zero (k : D×I) : V (Fin.append p siteIn) k = 0 := by
        rcases k with ⟨j,i⟩
        change (J ⊗ₖ physicalPinChart pins) ((Fin.appendEquiv b a).symm ((Fin.appendEquiv b a) (p,siteIn))) (j,i) = _
        rw [Equiv.symm_apply_apply,Matrix.kronecker_apply]
        simp [physicalPinChart,show siteIn ≠ pins i from fun eq => input ⟨i,eq.symm⟩]
      rw [G.table_eq_zero_of_wrong_input _ _ wrong, map_zero,Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply,zero,star_zero,mul_zero,Finset.sum_const_zero]
  · have wrong : ¬ ∀ i, shoreSide (Fin.append siteOut q i) = Fin.append host probe i := by
      intro fits
      apply out
      apply complete
      intro j
      simpa only [Fin.append_left] using fits (Fin.castAdd b j)
    have zero (k : I×D) : U (Fin.append siteOut q) k = 0 := by
      rcases k with ⟨i,j⟩
      change (physicalPinChart pins ⊗ₖ J) ((Fin.appendEquiv a b).symm ((Fin.appendEquiv a b) (siteOut,q))) (i,j) = _
      rw [Equiv.symm_apply_apply,Matrix.kronecker_apply]
      simp [physicalPinChart,show siteOut ≠ pins i from fun eq => out ⟨i,eq.symm⟩]
    rw [G.table_eq_zero_of_wrong_output _ _ wrong,map_zero]
    simp only [Matrix.mul_apply,zero,zero_mul,Finset.sum_const_zero,mul_zero]

variable {side : Bool} (colour : I ↪ (Fin l ⊕ Fin r)) (J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ)
  [DecidableEq D]

local notation "site" => (fun _ : Fin 1 => side)
local notation "hostWord" => neutralChannelWord side
local notation "S" => physicalPinChart (singleHostNumbering colour)
local notation "K" => physicalPinChart (physicalChannelNumbering colour)
local notation "Jdual" => reverseDualProbeChart J

omit [Fintype I] [DecidableEq I] in
private theorem singleHostNumbering_pair (u v : I) :
    Fin.append (singleHostNumbering colour u) (singleHostNumbering colour v) = physicalChannelNumbering colour (u,v) := by
  funext i
  fin_cases i <;> rfl

private theorem recast_probe_host_word {u v : Fin 2 → Bool} (same : u = v)
    (G : MarkedRectangularOperator R (Fin.append probe u) (Fin.append u probe) 0 0) :
    ∃ H : MarkedRectangularOperator R (Fin.append probe v) (Fin.append v probe) 0 0, H.table = G.table := by
  subst v
  exact ⟨G,rfl⟩

omit [Fintype I] [Fintype D] [DecidableEq D] in
/-- A native identity on the complete one-site numbering has
both straight reads on all assignments of the physical cut. -/
theorem singleHostIdentity_bothReads
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (wire : MarkedRectangularOperator R site site 0 0) (t : P.field.K)
    (identity : ∀ i j : I, wire.table (singleHostNumbering colour i) (singleHostNumbering colour j) =
      if i = j then t else 0) :
    (∀ i (x : Fin 1 → Colour), wire.table (singleHostNumbering colour i) x =
      if x = singleHostNumbering colour i then t else 0) ∧
    (∀ i (x : Fin 1 → Colour), wire.table x (singleHostNumbering colour i) =
      if x = singleHostNumbering colour i then t else 0) := by
  let pins := singleHostNumbering colour
  have completePins (x : Fin 1 → Colour) (typed : ∀ j, shoreSide (x j) = side) : x ∈ Set.range pins := by
    obtain ⟨i,entry⟩ := complete (x 0) (typed 0)
    refine ⟨i,funext fun j => ?_⟩
    rw [Fin.eq_zero j]
    exact entry
  have outside (x : Fin 1 → Colour) (bad : x ∉ Set.range pins) :
      ¬ ∀ j, shoreSide (x j) = site j := fun fit => bad (completePins x fit)
  constructor
  · intro i x
    by_cases mem : x ∈ Set.range pins
    · obtain ⟨j,rfl⟩ := mem
      rw [identity]
      by_cases eq : i = j
      · subst j
        simp [pins]
      · rw [ite_eq_right eq,ite_eq_right (fun h => eq (pins.injective h).symm)]
    · rw [wire.table_eq_zero_of_wrong_input _ _ (outside x mem),ite_eq_right (fun h => mem ⟨i,h.symm⟩)]
  · intro i x
    by_cases mem : x ∈ Set.range pins
    · obtain ⟨j,rfl⟩ := mem
      rw [identity]
      by_cases eq : j = i
      · subst j
        simp [pins]
      · rw [ite_eq_right eq,ite_eq_right (fun h => eq (pins.injective h))]
    · rw [wire.table_eq_zero_of_wrong_output _ _ (outside x mem),ite_eq_right (fun h => mem ⟨i,h.symm⟩)]

/-- Compose the two actual passages, using the full genuine dual
chart for the second passage. This supplies the whole mixed
passage with its exact source field multiplier. -/
theorem exists_placedMixedProbe
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (jIso : Jᴴ*J = 1) (A B : Matrix (I×D) (D×I) ℂ)
    (wire : MarkedRectangularOperator R site site 0 0)
    (G : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe) 0 0)
    (H : MarkedRectangularOperator R (Fin.append (probe ∘ Fin.rev) site)
      (Fin.append site (probe ∘ Fin.rev)) 0 0)
    (embed : P.field.K →+* ℂ) (t sA sB : P.field.K)
    (wireOut : ∀ i (x : Fin 1 → Colour), wire.table (singleHostNumbering colour i) x =
      if x = singleHostNumbering colour i then t else 0)
    (wireIn : ∀ i (x : Fin 1 → Colour), wire.table x (singleHostNumbering colour i) =
      if x = singleHostNumbering colour i then t else 0)
    (readA : G.table.map embed = embed sA • (orderedProductChart S J * A * (orderedProductChart J S)ᴴ))
    (readB : H.table.map embed = embed sB • (orderedProductChart S Jdual * B * (orderedProductChart Jdual S)ᴴ)) :
    ∃ L : MarkedRectangularOperator R (Fin.append probe hostWord) (Fin.append hostWord probe) 0 0,
      L.table.map embed = embed (t^2 * sA * sB) •
        (orderedProductChart K J * mixedProbePassage A B * (orderedProductChart J K)ᴴ) := by
  obtain ⟨Q,entry⟩ := exists_placedMixedProbe_onHost colour J jIso A B wire G H embed t sA sB wireOut wireIn readA readB
  have word : Fin.append site site = hostWord := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨L,table⟩ := recast_probe_host_word word Q
  refine ⟨L,wholeProbeChart_of_numbered (physicalChannelNumbering colour) J
    (physicalChannelNumbering_complete colour complete) L _ embed _ ?_⟩
  rintro ⟨u,v⟩ ⟨x,y⟩ p q
  rw [table,← singleHostNumbering_pair colour,← singleHostNumbering_pair colour]
  exact entry u v x y p q

end SymPlGH.TwoSorted.MarkedRectangularOperator
