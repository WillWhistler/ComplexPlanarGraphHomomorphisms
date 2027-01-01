module

public import SymPlGH.Problem.Marked.MarkedChargedMixedProbe

/-!
# Read and place the cable of a charged old word

The charged successive placement reads the complete mixed passage
on every numbered host assignment, exactly as for a neutral probe;
the numbered read determines the whole table. The turned rail of a
charged one-site passage is its dual on the reversed word, and the
two rails give the whole two-rail cable carrying the probe currents
at input and output (Section 14, the cable `C_X`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH SymPlGH.CopyPartition
open scoped Matrix Classical Kronecker

section Read

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "Colour" => Fin l ⊕ Fin r

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D]

omit [Fintype I] [DecidableEq I] in
private theorem mixedProbeSlice_productCharged [DecidableEq D]
    (A B : Matrix (I×D) (D×I) ℂ) (u v x y : I) :
    probeHostSlice (mixedProbePassage A B) (u,v) (x,y) =
      probeHostSlice (oppositeProbePassage B) v y * probeHostSlice A u x := by
  ext j i
  change mixedProbePassage A B ((u,v),j) (i,(x,y)) = _
  rw [mixedProbePassage_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  change A (u,k) (i,x) * B (y,k) (j,v) = B (y,k) (j,v) * A (u,k) (i,x)
  exact mul_comm _ _

omit [Fintype D] in
private theorem reverseDualProbeChart_readCharged
    (J : Matrix (Fin b → Colour) D ℂ) (p : Fin b → Colour) (i : D) :
    reverseDualProbeChart J (p ∘ Fin.rev) i = star (J p i) := by
  change star (J ((p ∘ Fin.rev) ∘ Fin.rev) i) = _
  have same : (p ∘ Fin.rev) ∘ Fin.rev = p := by
    funext k
    simp only [Function.comp_apply,Fin.rev_rev]
  rw [same]

omit [Fintype I] [DecidableEq I] in
private theorem turn_probe_host_slice_charged
    (J : Matrix (Fin b → Colour) D ℂ) (B : Matrix (I×D) (D×I) ℂ)
    (v y : I) (p q : Fin b → Colour) :
    (reverseDualProbeChart J * probeHostSlice B y v * (reverseDualProbeChart J)ᴴ) (p ∘ Fin.rev) (q ∘ Fin.rev) =
      (J * probeHostSlice (oppositeProbePassage B) v y * Jᴴ) q p := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul,probeHostSlice,Matrix.of_apply,
    reverseDualProbeChart_readCharged,star_star,oppositeProbePassage,Matrix.submatrix_apply,Equiv.prodComm_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change _ = J q j * B (y,i) (j,v) * star (J p i)
  ring


variable {side : Bool} {probe : Fin b → Bool} [DecidableEq D]

local notation "site" => (fun _ : Fin 1 => side)
local notation "host" => Fin.append site site

variable (colour : I ↪ (Fin l ⊕ Fin r)) (J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ)

local notation "sitePins" => singleHostNumbering colour
local notation "S" => physicalPinChart (singleHostNumbering colour)
local notation "Jdual" => reverseDualProbeChart J

/-- The actual dual turn followed by the physical series seam
reads the complete mixed coefficient on every numbered host
assignment. The two straight rails contribute their squares. -/
theorem exists_placedChargedMixedProbe_onHost
    (jIso : Jᴴ*J = 1) (A B : Matrix (I×D) (D×I) ℂ)
    (e : Fin b → R.PortCurrent)
    (wire : MarkedRectangularOperator R site site 0 0)
    (G : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe)
      (Fin.append e 0) (Fin.append 0 e))
    (H : MarkedRectangularOperator R (Fin.append (probe ∘ Fin.rev) site)
      (Fin.append site (probe ∘ Fin.rev)) (Fin.append (fun i => -(e i.rev)) 0)
      (Fin.append 0 (fun i => -(e i.rev))))
    (embed : P.field.K →+* ℂ) (t sA sB : P.field.K)
    (wireOut : ∀ i (x : Fin 1 → Colour), wire.table (sitePins i) x = if x = sitePins i then t else 0)
    (wireIn : ∀ i (x : Fin 1 → Colour), wire.table x (sitePins i) = if x = sitePins i then t else 0)
    (readA : G.table.map embed = embed sA •
      (orderedProductChart S J * A * (orderedProductChart J S)ᴴ))
    (readB : H.table.map embed = embed sB •
      (orderedProductChart S Jdual * B * (orderedProductChart Jdual S)ᴴ)) :
    ∃ L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe)
        (Fin.append e 0) (Fin.append 0 e),
      ∀ u v x y : I, ∀ p q : Fin b → Colour,
        embed (L.table (Fin.append (Fin.append (sitePins u) (sitePins v)) q)
          (Fin.append p (Fin.append (sitePins x) (sitePins y)))) =
      embed (t^2 * sA * sB) * (J * probeHostSlice (mixedProbePassage A B) (u,v) (x,y) * Jᴴ) q p := by
  obtain ⟨O₀,turned₀⟩ := exists_chargedOppositeProbePlacement (fun i => -(e i.rev)) H
  have twice : (fun i => -((fun i => -(e i.rev)) i.rev)) = e := by
    funext i
    simp only [Fin.rev_rev,neg_neg]
  let O := O₀.castWordsAndCurrents rfl rfl (by rw [twice]) (by rw [twice])
  have turned (x u : Fin 1 → Colour) (p q : Fin b → Colour) :
      O.table (Fin.append u q) (Fin.append p x) =
        H.table (Fin.append x (p ∘ Fin.rev)) (Fin.append (q ∘ Fin.rev) u) := by
    rw [table_castWordsAndCurrents,turned₀]
  refine ⟨placedChargedSuccessiveProbe e wire G O,?_⟩
  intro u v x y p q
  let X := probeHostSlice A u x
  let Y := probeHostSlice (oppositeProbePassage B) v y
  have aEntry (k : Fin b → Colour) : embed (G.table (Fin.append (sitePins u) k) (Fin.append p (sitePins x))) =
      embed sA * (J*X*Jᴴ) k p := by
    have read := congrArg (fun T : Matrix (Fin (1+b) → Colour) (Fin (b+1) → Colour) ℂ =>
      T (Fin.append (sitePins u) k) (Fin.append p (sitePins x))) readA
    exact read.trans (congrArg (embed sA * ·) (orderedProbeChart_read sitePins J A u x p k))
  have bEntry (k : Fin b → Colour) : embed (O.table (Fin.append (sitePins v) q) (Fin.append k (sitePins y))) =
      embed sB * (J*Y*Jᴴ) q k := by
    rw [turned]
    have read := congrArg (fun T : Matrix (Fin (1+b) → Colour) (Fin (b+1) → Colour) ℂ =>
      T (Fin.append (sitePins y) (k ∘ Fin.rev)) (Fin.append (q ∘ Fin.rev) (sitePins v))) readB
    refine read.trans ?_
    rw [Matrix.smul_apply,smul_eq_mul,orderedProbeChart_read,turn_probe_host_slice_charged]
  rw [placedChargedSuccessiveProbe_table]
  simp only [wireOut,wireIn,map_sum,map_mul]
  rw [Finset.sum_eq_single (sitePins u)]
  · simp only [ite_true]
    have collapsed (k : Fin b → Colour) :
        (∑ j : Fin 1 → Colour,
          (embed t * embed (O.table (Fin.append (sitePins v) q) (Fin.append k j))) *
            (embed (G.table (Fin.append (sitePins u) k) (Fin.append p (sitePins x))) *
              embed (if j = sitePins y then t else 0))) =
        (embed t * (embed sB * (J*Y*Jᴴ) q k)) * ((embed sA * (J*X*Jᴴ) k p) * embed t) := by
      rw [Finset.sum_eq_single (sitePins y)]
      · simp only [ite_true,aEntry,bEntry]
      · intro j _ off
        simp [off]
      · simp
    simp only [collapsed]
    have fused : (J*Y*Jᴴ) * (J*X*Jᴴ) = J*(Y*X)*Jᴴ := by
      calc
        _ = J*Y*(Jᴴ*J)*X*Jᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [jIso,Matrix.mul_one,Matrix.mul_assoc J]
    have total : (∑ k, (J*Y*Jᴴ) q k * (J*X*Jᴴ) k p) =
        (J * probeHostSlice (mixedProbePassage A B) (u,v) (x,y) * Jᴴ) q p := by
      rw [← Matrix.mul_apply,fused,mixedProbeSlice_productCharged]
    rw [← total, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [map_pow]
    ring
  · intro i _ off
    simp [off]
  · simp

end Read

section Whole

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Fintype D]
  {host : Fin a → Bool} {probe : Fin b → Bool}

local notation "Colour" => Fin l ⊕ Fin r

/-- A complete numbering and the exact read on that numbering give
all coefficients of the actual supported passage, whatever its
port currents. -/
theorem wholeProbeChart_of_numberedCharged
    (pins : I ↪ (Fin a → Colour)) (J : Matrix (Fin b → Colour) D ℂ)
    (complete : ∀ p, (∀ i, shoreSide (p i) = host i) → p ∈ Set.range pins)
    {p₀ : Fin (b+a) → R.PortCurrent} {q₀ : Fin (a+b) → R.PortCurrent}
    (G : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) p₀ q₀)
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

end Whole

section Placed

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] {probe : Fin b → Bool}

local notation "Colour" => Fin l ⊕ Fin r

variable {side : Bool} (colour : I ↪ (Fin l ⊕ Fin r)) (J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ)
  [DecidableEq D]

local notation "site" => (fun _ : Fin 1 => side)
local notation "hostWord" => neutralChannelWord side
local notation "S" => physicalPinChart (singleHostNumbering colour)
local notation "K" => physicalPinChart (physicalChannelNumbering colour)
local notation "Jdual" => reverseDualProbeChart J

omit [Fintype I] [DecidableEq I] in
private theorem singleHostNumbering_pairCharged (u v : I) :
    Fin.append (singleHostNumbering colour u) (singleHostNumbering colour v) = physicalChannelNumbering colour (u,v) := by
  funext i
  fin_cases i <;> rfl

private theorem recast_charged_probe_host_word {u v : Fin 2 → Bool} (same : u = v)
    {p₀ : Fin (b+2) → R.PortCurrent} {q₀ : Fin (2+b) → R.PortCurrent}
    (G : MarkedRectangularOperator R (Fin.append probe u) (Fin.append u probe) p₀ q₀) :
    ∃ H : MarkedRectangularOperator R (Fin.append probe v) (Fin.append v probe) p₀ q₀, H.table = G.table := by
  subst v
  exact ⟨G,rfl⟩

/-- Compose the two actual passages, using the full genuine dual
chart for the second passage. This supplies the whole mixed
passage with its exact source field multiplier. -/
theorem exists_placedChargedMixedProbe
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (jIso : Jᴴ*J = 1) (A B : Matrix (I×D) (D×I) ℂ)
    (e : Fin b → R.PortCurrent)
    (wire : MarkedRectangularOperator R site site 0 0)
    (G : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe)
      (Fin.append e 0) (Fin.append 0 e))
    (H : MarkedRectangularOperator R (Fin.append (probe ∘ Fin.rev) site)
      (Fin.append site (probe ∘ Fin.rev)) (Fin.append (fun i => -(e i.rev)) 0)
      (Fin.append 0 (fun i => -(e i.rev))))
    (embed : P.field.K →+* ℂ) (t sA sB : P.field.K)
    (wireOut : ∀ i (x : Fin 1 → Colour), wire.table (singleHostNumbering colour i) x =
      if x = singleHostNumbering colour i then t else 0)
    (wireIn : ∀ i (x : Fin 1 → Colour), wire.table x (singleHostNumbering colour i) =
      if x = singleHostNumbering colour i then t else 0)
    (readA : G.table.map embed = embed sA • (orderedProductChart S J * A * (orderedProductChart J S)ᴴ))
    (readB : H.table.map embed = embed sB • (orderedProductChart S Jdual * B * (orderedProductChart Jdual S)ᴴ)) :
    ∃ L : MarkedRectangularOperator R (Fin.append probe hostWord) (Fin.append hostWord probe)
        (Fin.append e 0) (Fin.append 0 e),
      L.table.map embed = embed (t^2 * sA * sB) •
        (orderedProductChart K J * mixedProbePassage A B * (orderedProductChart J K)ᴴ) := by
  obtain ⟨Q,entry⟩ := exists_placedChargedMixedProbe_onHost colour J jIso A B e wire G H embed t sA sB wireOut wireIn readA readB
  have word : Fin.append site site = hostWord := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨L,table⟩ := recast_charged_probe_host_word word Q
  refine ⟨L,wholeProbeChart_of_numberedCharged (physicalChannelNumbering colour) J
    (physicalChannelNumbering_complete colour complete) L _ embed _ ?_⟩
  rintro ⟨u,v⟩ ⟨x,y⟩ p q
  rw [table,← singleHostNumbering_pairCharged colour,← singleHostNumbering_pairCharged colour]
  exact entry u v x y p q

end Placed

section Cable

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {side : Bool} {probe : Fin b → Bool}
  (colour : I ↪ (Fin l ⊕ Fin r))

local notation "Colour" => Fin l ⊕ Fin r
local notation "site" => (fun _ : Fin 1 => side)
local notation "host" => neutralChannelWord side
local notation "S" => physicalPinChart (singleHostNumbering colour)
local notation "K" => physicalPinChart (physicalChannelNumbering colour)

omit [DecidableEq I] [DecidableEq D] in
/-- The same placed one-site passage supplies its reverse
dual chart, with the same field multiplier. No state of the
old carrier is inserted. -/
theorem exists_turnedChargedOldCarrierPassage
    (J : Matrix (Fin b → Colour) D ℂ) (A : Matrix (I × D) (D × I) ℂ) (e : Fin b → R.PortCurrent)
    (G : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe)
      (Fin.append e 0) (Fin.append 0 e))
    (embed : P.field.K →+* ℂ) (s : P.field.K)
    (read : G.table.map embed =
      embed s • (orderedProductChart S J * A * (orderedProductChart J S)ᴴ)) :
    ∃ H : MarkedRectangularOperator R
        (Fin.append (probe ∘ Fin.rev) site) (Fin.append site (probe ∘ Fin.rev))
        (Fin.append (fun i => -(e i.rev)) 0) (Fin.append 0 (fun i => -(e i.rev))),
      H.table.map embed =
        embed s • (orderedProductChart S (reverseDualProbeChart J) * oppositeProbePassage A *
          (orderedProductChart (reverseDualProbeChart J) S)ᴴ) := by
  let dual := probe ∘ Fin.rev
  have twice : dual ∘ Fin.rev = probe := by
    funext i
    simp only [dual, Function.comp_apply, Fin.rev_rev]
  let G' : MarkedRectangularOperator R
      (Fin.append (dual ∘ Fin.rev) site) (Fin.append site (dual ∘ Fin.rev))
      (Fin.append e 0) (Fin.append 0 e) :=
    G.castWordsAndCurrents (by rw [twice]) (by rw [twice]) rfl rfl
  have sameTable : G'.table = G.table := table_castWordsAndCurrents _ _ _ _ _
  obtain ⟨H,turned⟩ := exists_chargedOppositeProbePlacement e G'
  have turnedRead (u x : Fin 1 → Colour) (p q : Fin b → Colour) :
      H.table (Fin.append u q) (Fin.append p x) =
        G.table (Fin.append x (p ∘ Fin.rev)) (Fin.append (q ∘ Fin.rev) u) := by
    rw [turned,sameTable]
  let out (y : Fin (1+b) → Colour) : Fin (b+1) → Colour :=
    let a := (Fin.appendEquiv 1 b).symm y
    Fin.append (a.2 ∘ Fin.rev) a.1
  let inp (y : Fin (b+1) → Colour) : Fin (1+b) → Colour :=
    let a := (Fin.appendEquiv b 1).symm y
    Fin.append a.2 (a.1 ∘ Fin.rev)
  let U := orderedProductChart S J
  let V := orderedProductChart J S
  have sReal (x : Fin 1 → Colour) (i : I) : star (S x i) = S x i := by
    by_cases hx : x = singleHostNumbering colour i <;> simp [physicalPinChart, hx]
  have left : Vᴴᵀ.submatrix out (Equiv.prodComm I D) =
      orderedProductChart S (reverseDualProbeChart J) := by
    ext y ⟨i,j⟩
    obtain ⟨⟨u,q⟩,rfl⟩ := (Fin.appendEquiv 1 b).surjective y
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, out,
      Equiv.symm_apply_apply, Equiv.prodComm_apply]
    change star (V (Fin.append (q ∘ Fin.rev) u) (j,i)) =
      orderedProductChart S (reverseDualProbeChart J) (Fin.append u q) (i,j)
    change star ((J ⊗ₖ S) ((Fin.appendEquiv b 1).symm
      ((Fin.appendEquiv b 1) (q ∘ Fin.rev,u))) (j,i)) =
      (S ⊗ₖ reverseDualProbeChart J) ((Fin.appendEquiv 1 b).symm
        ((Fin.appendEquiv 1 b) (u,q))) (i,j)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.kronecker_apply, Matrix.kronecker_apply]
    change star (J (q ∘ Fin.rev) j * S u i) = S u i * star (J (q ∘ Fin.rev) j)
    rw [star_mul, sReal, mul_comm]
  have right : Uᵀ.submatrix (Equiv.prodComm D I) inp =
      (orderedProductChart (reverseDualProbeChart J) S)ᴴ := by
    ext ⟨j,i⟩ y
    obtain ⟨⟨p,x⟩,rfl⟩ := (Fin.appendEquiv b 1).surjective y
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, inp,
      Equiv.symm_apply_apply, Equiv.prodComm_apply]
    change U (Fin.append x (p ∘ Fin.rev)) (i,j) =
      star (orderedProductChart (reverseDualProbeChart J) S (Fin.append p x) (j,i))
    change (S ⊗ₖ J) ((Fin.appendEquiv 1 b).symm ((Fin.appendEquiv 1 b) (x,p ∘ Fin.rev))) (i,j) =
      star ((reverseDualProbeChart J ⊗ₖ S) ((Fin.appendEquiv b 1).symm
        ((Fin.appendEquiv b 1) (p,x))) (j,i))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.kronecker_apply, Matrix.kronecker_apply]
    change S x i * J (p ∘ Fin.rev) j = star (star (J (p ∘ Fin.rev) j) * S x i)
    rw [star_mul, star_star, sReal, mul_comm]
  have diagram : H.table.map embed = ((G.table.map embed)ᵀ).submatrix out inp := by
    ext y z
    obtain ⟨⟨u,q⟩,rfl⟩ := (Fin.appendEquiv 1 b).surjective y
    obtain ⟨⟨p,x⟩,rfl⟩ := (Fin.appendEquiv b 1).surjective z
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.transpose_apply, out, inp,
      Equiv.symm_apply_apply]
    change embed (H.table (Fin.append u q) (Fin.append p x)) =
      embed (G.table (Fin.append x (p ∘ Fin.rev)) (Fin.append (q ∘ Fin.rev) u))
    rw [turnedRead]
  have moved : ((U * A * Vᴴ)ᵀ).submatrix out inp =
      orderedProductChart S (reverseDualProbeChart J) * oppositeProbePassage A *
        (orderedProductChart (reverseDualProbeChart J) S)ᴴ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mul_assoc,
      ← Matrix.submatrix_mul_equiv _ _ out (Equiv.prodComm D I) inp,
      ← Matrix.submatrix_mul_equiv _ _ out (Equiv.prodComm I D) (Equiv.prodComm D I), left, right]
    rfl
  refine ⟨H, ?_⟩
  rw [diagram, read]
  change embed s • (((U * A * Vᴴ)ᵀ).submatrix out inp) = _
  rw [moved]

/-- Place both rails of the old carrier using its actual
one-site passage and the two straight host wires. -/
theorem exists_placedChargedOldCarrierCable
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (J : Matrix (Fin b → Colour) D ℂ) (jIso : Jᴴ * J = 1)
    (A : Matrix (I × D) (D × I) ℂ) (e : Fin b → R.PortCurrent)
    (wire : MarkedRectangularOperator R site site 0 0)
    (G : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe)
      (Fin.append e 0) (Fin.append 0 e))
    (embed : P.field.K →+* ℂ) (t s : P.field.K)
    (identity : ∀ i j : I, wire.table (singleHostNumbering colour i) (singleHostNumbering colour j) =
      if i = j then t else 0)
    (read : G.table.map embed =
      embed s • (orderedProductChart S J * A * (orderedProductChart J S)ᴴ)) :
    ∃ L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe)
        (Fin.append e 0) (Fin.append 0 e),
      L.table.map embed = embed (t^2 * s * s) •
        (orderedProductChart K J * mixedProbePassage A (oppositeProbePassage A) *
          (orderedProductChart J K)ᴴ) := by
  obtain ⟨H,readH⟩ := exists_turnedChargedOldCarrierPassage colour J A e G embed s read
  obtain ⟨wireOut,wireIn⟩ := singleHostIdentity_bothReads colour complete wire t identity
  exact exists_placedChargedMixedProbe colour J complete jIso A (oppositeProbePassage A) e
    wire G H embed t s s wireOut wireIn read readH

end Cable

section ConjugateCharts

variable {l r a b : ℕ} {P : Presentation l r}

private theorem orderedProductChart_starCharged {X Y : Type}
    (F : Matrix (Fin a → Fin l ⊕ Fin r) X ℂ) (G : Matrix (Fin b → Fin l ⊕ Fin r) Y ℂ) :
    (orderedProductChart F G).map (starRingEnd ℂ) =
      orderedProductChart (F.map (starRingEnd ℂ)) (G.map (starRingEnd ℂ)) := by
  ext p ⟨i,j⟩
  let assignments := (Fin.appendEquiv a b).symm p
  change (starRingEnd ℂ) (F assignments.1 i * G assignments.2 j) =
    (starRingEnd ℂ) (F assignments.1 i) * (starRingEnd ℂ) (G assignments.2 j)
  exact map_mul _ _ _

private theorem physicalPinChart_starCharged {X Y : Type} [DecidableEq Y] (pins : X ↪ Y) :
    (physicalPinChart pins).map (starRingEnd ℂ) = physicalPinChart pins := by
  ext x y
  by_cases same : x = pins y <;> simp [physicalPinChart,same]

end ConjugateCharts

section Conjugate

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {a : ℕ}
  {I D : Type} [Fintype I] [Fintype D] [DecidableEq D] {side : Bool} {probe : Fin b → Bool}
  (colour : I ↪ (Fin l ⊕ Fin r)) (J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ)

local notation "host" => neutralChannelWord side
local notation "K" => physicalPinChart (physicalChannelNumbering colour)
local notation "Jbar" => Matrix.map J (starRingEnd ℂ)

/-- Starting with the mixed passage and supported probe identity of a
charged probe word, their literal mirrors give the chart and scalars
used in the normalized native Choi twirl; the mirrors carry the
negated probe currents. -/
theorem exists_conjugatedChargedMixedProbeResources
    (jIso : Jᴴ*J = 1) (A B : Matrix (I×D) (D×I) ℂ)
    (e₀ : Fin b → R.PortCurrent)
    (L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe)
      (Fin.append e₀ 0) (Fin.append 0 e₀))
    (E : MarkedRectangularOperator R probe probe e₀ e₀)
    (mirror : MarkedMirrorPlacement R) (embed : P.field.K →+* ℂ)
    (conjugate : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conjugate (P.block x y))
    (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conjugate (P.leftFields.get m x))
    (right : ∀ m x, P.rightFields.get (mirror.rightLabel m) x = conjugate (P.rightFields.get m x))
    (e s : P.field.K) (eLive : e ≠ 0) (sLive : s ≠ 0)
    (readE : E.table.map embed = embed e • (J*Jᴴ))
    (readL : L.table.map embed = embed s •
      (orderedProductChart K J * mixedProbePassage A B * (orderedProductChart J K)ᴴ)) :
    Jbarᴴ*Jbar = 1 ∧ conjugate e ≠ 0 ∧ conjugate s ≠ 0 ∧
    ∃ (L' : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe)
        (Fin.append (-e₀) 0) (Fin.append 0 (-e₀)))
      (E' : MarkedRectangularOperator R probe probe (-e₀) (-e₀)),
      E'.table.map embed = embed (conjugate e) • (Jbar*Jbarᴴ) ∧
      L'.table.map embed = embed (conjugate s) •
        (orderedProductChart K Jbar * (mixedProbePassage A B).map (starRingEnd ℂ) *
          (orderedProductChart Jbar K)ᴴ) := by
  let starMap := starRingEnd ℂ
  have commutes (X : Type) (Y : Type) (M : Matrix X Y ℂ) :
      Mᴴ.map starMap = (M.map starMap)ᴴ := Matrix.conjTranspose_map starMap (fun _ => rfl)
  have scaled {X Y : Type} (x : ℂ) (M : Matrix X Y ℂ) :
      (x • M).map starMap = star x • M.map starMap := by
    ext u v
    exact map_mul starMap _ _
  have jBarIso := congrArg (fun M : Matrix D D ℂ => M.map starMap) jIso
  rw [Matrix.map_mul,commutes,Matrix.map_one _ (map_zero _) (map_one _)] at jBarIso
  have negIn : -(Fin.append e₀ (0 : Fin 2 → R.PortCurrent)) = Fin.append (-e₀) 0 := by
    rw [neg_append_currents,neg_zero]
  have negOut : -(Fin.append (0 : Fin 2 → R.PortCurrent) e₀) = Fin.append 0 (-e₀) := by
    rw [neg_append_currents,neg_zero]
  let L' := (L.conjugate mirror).castWordsAndCurrents rfl rfl negIn negOut
  have hL : L'.table.map embed = (L.table.map embed).map (starRingEnd ℂ) := by
    rw [table_castWordsAndCurrents,L.table_conjugate mirror conjugate edge left right]
    ext x y
    exact compatible _
  let E' := E.conjugate mirror
  have hE : E'.table.map embed = (E.table.map embed).map (starRingEnd ℂ) := by
    rw [E.table_conjugate mirror conjugate edge left right]
    ext x y
    exact compatible _
  refine ⟨jBarIso,(map_ne_zero conjugate).mpr eLive,(map_ne_zero conjugate).mpr sLive,L',E',?_,?_⟩
  · rw [hE,readE,scaled,Matrix.map_mul,commutes,compatible]
  · rw [hL,readL,scaled,Matrix.map_mul,Matrix.map_mul,commutes,compatible,
      orderedProductChart_starCharged,orderedProductChart_starCharged,physicalPinChart_starCharged]

end Conjugate

end SymPlGH.TwoSorted.MarkedRectangularOperator
