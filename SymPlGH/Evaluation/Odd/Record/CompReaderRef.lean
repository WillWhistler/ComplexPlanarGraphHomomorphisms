module

public import SymPlGH.Evaluation.Odd.Record.CompReaderParts
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCodeFlips

/-!
# The crossings into a comparison code keep its reference copy (Lemma 15.17)

Lemma 15.17 (the c copy is put on the c summand of the middle; the input `c` goes into the
output `c`; the mixed point flips: the copied points cross the
codes literally), Section 15.

A code `J` realized in an opened word `O_L ⊗ O_R ⊗ T` whose points are pairs `(a, l)` of a point `a` of the one-slot
algebra and a label `l`, each point supported on the coordinates of its `a` (`hA`), has the reference copy
`ι l = (ρ, l)` at the pair `ρ` of the copied points. Every passage `C` through the opened word that sends no other
point of the pins onto `ρ` (`KeepsRow`) restricts to a crossing into `J` sending no point off the reference copy onto
it (`restrict_keep`), so the crossing is read at the reference copy by its own restriction
(`ref_sum_of_keep`, the form `href` of `PairReaderParts`). Both kinds of passages keep the copied pins:

* an outer code passes the pins by its crossings with the outer codes, which carry the copied points by the point
  flips (`keepsRow_of_pointFlips`, `oldCable_keepsRow`);
* a new code passes the pins by the inverses of the passages of the outer codes through it, and the copied point
  crosses it literally when the block of the passage of its code at the copied point fixes the range of the code
  (`oldMix_block_of_fix`, `keepsRow_adjoint_of_flip`, `cable_keepsRow`).

So the crossings of all the codes of the opened family into a comparison code keep its reference copy
(`openedNewCodes_href`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Keep

variable {X Y U : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]

/-- A passage **keeps the rows of a set of coordinates** when its blocks send no coordinate outside the set into the
set. -/
def KeepsRow (C : Matrix (X × U) (U × X) ℂ) (g : X → Prop) : Prop :=
  ∀ u i x x', g x → ¬ g x' → passageBlock C u i x x' = 0

/-- Keeping a row is invariant under an equivalent predicate. -/
theorem KeepsRow.of_iff {C : Matrix (X × U) (U × X) ℂ} {g g' : X → Prop} (h : KeepsRow C g) (e : ∀ x, g x ↔ g' x) :
    KeepsRow C g' :=
  fun u i x x' hx hx' => h u i x x' ((e x).2 hx) (fun h' => hx' ((e x').1 h'))

/-- The successive passage keeps the rows of the first factor kept by the first passage. -/
theorem keepsRow_successive_left {A : Matrix (X × U) (U × X) ℂ} (B : Matrix (Y × U) (U × Y) ℂ) {g : X → Prop}
    (h : KeepsRow A g) : KeepsRow (successiveCarrierPassage A B) (fun p => g p.1) := by
  intro u i x x' hx hx'
  rw [passageBlock_successiveCarrierPassage, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Matrix.kroneckerMap_apply, h k i x.1 x'.1 hx hx', zero_mul]

/-- The successive passage keeps the products of the rows kept by the two passages. -/
theorem keepsRow_successive {A : Matrix (X × U) (U × X) ℂ} {B : Matrix (Y × U) (U × Y) ℂ} {g : X → Prop}
    {g' : Y → Prop} (h : KeepsRow A g) (h' : KeepsRow B g') :
    KeepsRow (successiveCarrierPassage A B) (fun p => g p.1 ∧ g' p.2) := by
  intro u i x x' hx hx'
  rw [passageBlock_successiveCarrierPassage, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Matrix.kroneckerMap_apply]
  by_cases h₁ : g x'.1
  · have h₂ : ¬ g' x'.2 := fun h₂ => hx' ⟨h₁, h₂⟩
    rw [h' u k x.2 x'.2 hx.2 h₂, mul_zero]
  · rw [h k i x.1 x'.1 hx.1 h₁, zero_mul]

/-- **A point carrying the point flips is kept by the crossings into its line.** -/
theorem keepsRow_of_pointFlips {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {s : σ} {p : F.X s}
    (flips : F.PointFlips s p) (t : σ) : KeepsRow (F.cross t s) (· = p) := by
  intro u i x x' hx hx'
  subst hx
  change F.cross t s (x, u) (i, x') = 0
  rw [flips t u (i, x')]
  have hne : ¬ (i, x') = (u, x) := fun h' => hx' (Prod.ext_iff.mp h').2
  rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]

/-- **The inverse of a passage crossed literally by a point keeps that point.** -/
theorem keepsRow_adjoint_of_flip {K Z : Type} [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z]
    {C : Matrix (K × Z) (Z × K) ℂ} {r : Z} (hflip : ∀ x, passageBlock C x r = if x = r then 1 else 0) :
    KeepsRow Cᴴ (· = r) := by
  intro u i x x' hx hx'
  subst hx
  change star (C (i, x') (x, u)) = 0
  have e := congrFun (congrFun (hflip x') i) u
  change C (i, x') (x, u) = _ at e
  rw [e, ite_eq_right_iff.mpr (fun h => absurd h hx'), Matrix.zero_apply, star_zero]

end Keep

section Restrict

variable {A W H Λ : Type} [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W] [Fintype H] [DecidableEq H]
  [Fintype Λ] [DecidableEq Λ]

/-- **A restriction of a matrix keeping the rows of a pin keeps the points of that pin**: for points supported on
the coordinates of their pins, no point off the pin `r` is sent onto a point at `r`. -/
theorem restrict_keep (J : Matrix (A × W) H ℂ) (e : H ≃ A × Λ) (hA : ∀ a w x, a ≠ (e x).1 → J (a, w) x = 0)
    (r : A) (B : Matrix (A × W) (A × W) ℂ) (hB : ∀ x x', x.1 = r → x'.1 ≠ r → B x x' = 0) (x' y : H)
    (hx : (e x').1 = r) (hy : (e y).1 ≠ r) : (Jᴴ * B * J) x' y = 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun w' _ => Finset.sum_eq_zero fun w _ => ?_
  by_cases hw : w.1 = r
  · by_cases hw' : w'.1 = r
    · have hJ : J w' y = 0 := by
        obtain ⟨a, v⟩ := w'
        exact hA a v y (fun h => hy (h ▸ hw'))
      rw [hJ, mul_zero]
    · rw [hB w w' hw hw', mul_zero, zero_mul]
  · have hJ : J w x' = 0 := by
      obtain ⟨a, v⟩ := w
      exact hA a v x' (fun h => hw (h.trans hx))
    rw [hJ, star_zero, zero_mul, zero_mul]

/-- **A crossing keeping the reference copy is read there by its own restriction** (the form `href` of
`PairReaderParts`): at the reference points `ι l = e⁻¹ (r, l)`. -/
theorem ref_sum_of_keep {U : Type} [Fintype U] [DecidableEq U] (J : Matrix (A × W) H ℂ) (e : H ≃ A × Λ)
    (hA : ∀ a w x, a ≠ (e x).1 → J (a, w) x = 0) (r : A) (Lc : Matrix (H × U) (U × H) ℂ)
    (B : U → U → Matrix (A × W) (A × W) ℂ) (hL : ∀ u i, passageBlock Lc u i = Jᴴ * B u i * J)
    (hB : ∀ u i x x', x.1 = r → x'.1 ≠ r → B u i x x' = 0) (l' : Λ) (u i : U) (y : H) :
    Lc (e.symm (r, l'), u) (i, y) =
      ∑ l, if y = e.symm (r, l) then Lc (e.symm (r, l'), u) (i, e.symm (r, l)) else 0 := by
  by_cases hy : (e y).1 = r
  · have hy' : y = e.symm (r, (e y).2) := by
      rw [← hy]
      exact (e.symm_apply_apply y).symm
    rw [Finset.sum_eq_single (e y).2]
    · rw [ite_eq_left_iff.mpr (fun h => absurd hy' h), ← hy']
    · intro l _ hl
      exact ite_eq_right_iff.mpr fun h => absurd (by rw [h, e.apply_symm_apply] : (e y).2 = l).symm hl
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have h0 : Lc (e.symm (r, l'), u) (i, y) = 0 := by
      change passageBlock Lc u i (e.symm (r, l')) y = 0
      rw [hL]
      exact restrict_keep J e hA r (B u i) (hB u i) _ y (by rw [e.apply_symm_apply]) hy
    rw [h0]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    exact ite_eq_right_iff.mpr fun h => absurd (by rw [h, e.apply_symm_apply] : (e y).1 = r) hy

end Restrict

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- **The passage of an outer code through an opened word keeps the copied pins** (the point flips). -/
theorem oldCable_keepsRow (r : ∀ s, S.outer.X s) (flips : ∀ s, S.outer.PointFlips s (r s)) (o : Bool)
    (w : List (Fin (Charged.dLetters period))) :
    KeepsRow (oldCable S o w) (fun x : openedIdx S w => x.1 = (r false, r true)) := by
  have hpin : KeepsRow ((pinCarrier S).pass o) (fun p : oneSlotPt S => p.1 = r false ∧ p.2 = r true) :=
    keepsRow_successive (keepsRow_of_pointFlips S.outer (flips false) o)
      (keepsRow_of_pointFlips S.outer (flips true) o)
  exact (keepsRow_successive_left ((oldWordCarrier S w).pass o) hpin).of_iff fun x => by
    rw [Prod.ext_iff]

/-- **The passage of a new code through an opened word keeps the copied pins** when the copied points cross the code
literally. -/
theorem cable_keepsRow (O : OpenedCode S) (r : ∀ s, S.outer.X s)
    (hflip : ∀ o x, passageBlock (oldMix S O.code O.word O.emb o) x (r o) = if x = r o then 1 else 0)
    (w : List (Fin (Charged.dLetters period))) :
    KeepsRow (O.cable w) (fun x : openedIdx S w => x.1 = (r false, r true)) := by
  have hpin : KeepsRow (successiveCarrierPassage (oldMix S O.code O.word O.emb false)ᴴ
      (oldMix S O.code O.word O.emb true)ᴴ) (fun p : oneSlotPt S => p.1 = r false ∧ p.2 = r true) :=
    keepsRow_successive (keepsRow_adjoint_of_flip (hflip false)) (keepsRow_adjoint_of_flip (hflip true))
  exact (keepsRow_successive_left (O.wordCable w) hpin).of_iff fun x => by
    rw [Prod.ext_iff]

/-- **The crossings of all the codes of the opened family into a comparison code keep its reference copy**
(Lemma 15.17): its points `(a, l)` supported on the coordinates of their pins `a`, the reference copy at the
pair of the copied points, carried by the point flips and crossing every new code literally. -/
theorem openedNewCodes_href {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
    (J : τ) {Λ : Type} [Fintype Λ] [DecidableEq Λ] (e : (Dt J).code.H ≃ oneSlotPt S × Λ)
    (hA : ∀ a w x, a ≠ (e x).1 → (Dt J).emb (a, w) x = 0) (r : ∀ s, S.outer.X s)
    (flips : ∀ s, S.outer.PointFlips s (r s))
    (hflip : ∀ t o x, passageBlock (oldMix S (Dt t).code (Dt t).word (Dt t).emb o) x (r o) =
      if x = r o then 1 else 0)
    (t : Bool ⊕ τ) (l' : Λ) (u : ((openedNewCodes Dt L).family.code t).H)
    (i : ((openedNewCodes Dt L).family.code t).H) (y : (Dt J).code.H) :
    (openedNewCodes Dt L).family.T t (Sum.inr J) (e.symm ((r false, r true), l'), u) (i, y) =
      ∑ l, if y = e.symm ((r false, r true), l) then
        (openedNewCodes Dt L).family.T t (Sum.inr J) (e.symm ((r false, r true), l'), u)
          (i, e.symm ((r false, r true), l)) else 0 := by
  rcases t with o | t
  · exact ref_sum_of_keep (Dt J).emb e hA (r false, r true) (oldMix S (Dt J).code (Dt J).word (Dt J).emb o)
      (fun u i => passageBlock (oldCable S o (Dt J).word) u i)
      (fun u i => passageBlock_oldMix S (Dt J).code (Dt J).word (Dt J).emb o u i)
      (fun u i x x' hx hx' => oldCable_keepsRow r flips o (Dt J).word u i x x' hx hx') l' u i y
  · exact ref_sum_of_keep (Dt J).emb e hA (r false, r true) (newCross (Dt t) (Dt J))
      (fun u i => passageBlock ((Dt t).cable (Dt J).word) u i) (fun u i => rfl)
      (fun u i x x' hx hx' => cable_keepsRow (Dt t) r (hflip t) (Dt J).word u i x x' hx hx') l' u i y

end SymPlGH.Evaluation.Odd.Record
